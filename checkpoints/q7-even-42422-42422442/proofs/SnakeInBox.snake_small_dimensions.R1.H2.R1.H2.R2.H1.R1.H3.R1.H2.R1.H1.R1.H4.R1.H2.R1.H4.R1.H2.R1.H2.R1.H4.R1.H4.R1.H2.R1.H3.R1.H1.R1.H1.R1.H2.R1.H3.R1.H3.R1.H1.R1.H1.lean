import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s37257 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16846315707) (lf 14966587448) (lf 57349)) (node (lf 972861642219094152) (lf 138549068587038) (lf 9002749779680795328532) (lf 972861642219094152)) (node (lf 69823216705567) (lf 102258474024988) (lf 69823216705567) (lf 69823216705567)) (node (lf 14564368537) (lf 123158187999296) (lf 14564368537) (lf 14564368537))) (node (node (lf 40133852274697) (lf 3490065) (lf 1071972721200316458) (lf 40133852274697)) (node (lf 125906229502117) (lf 1144021519816441908) (lf 1071984265401319528) (lf 125906229502117)) (node (lf 57729259987013) (lf 1008919572671741980) (lf 57729259987013) (lf 57729259987013)) (node (lf 876647) (lf 7527136373262611120182) (lf 876647) (lf 876647))) (node (node (lf 43432789794823) (lf 3522881) (lf 127557509677160) (lf 43432789794823)) (node (lf 62126769446953) (lf 7379409277394614468624) (lf 1071954575231909938) (lf 62126769446953)) (node (lf 121510062301325) (lf 16912842792) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175145161) (lf 8265069198701746569292) (lf 16175145161) (lf 16175145161))) (node (node (lf 10134659219) (lf 3383707) (lf 7674701293364533772296) (lf 10134659219)) (node (lf 34638441930791) (lf 1008889885857480728) (lf 34638441930791) (lf 34638441930791)) (node (lf 132505178546321) (lf 14228488276) (lf 132505178546321) (lf 132505178546321)) (node (lf 16174948529) (lf 950367282910494732) (lf 16174948529) (lf 16174948529)))) (node (node (node (lf 1335435) (lf 17114783935) (lf 1004393987374891044) (lf 1335435)) (node (lf 1946329101) (lf 1409187) (lf 1071938082557493268) (lf 1946329101)) (node (lf 1144019871287656606) (lf 12482723868) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1810643) (lf 123159127523406) (lf 1810643) (lf 1810643))) (node (node (lf 900803497552822404) (lf 3440927) (lf 1071972721602969648) (lf 900803497552822404)) (node (lf 1035927981061849222) (lf 900827140743299136) (lf 1098968476816965668) (lf 1035927981061849222)) (node (lf 128106595147913) (lf 1008893184392364062) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925283) (lf 7527136375461634375738) (lf 1925283) (lf 1925283))) (node (node (lf 927828394321764486) (lf 3391829) (lf 6493893499862860808200) (lf 927828394321764486)) (node (lf 1466419) (lf 123154966773776) (lf 1044949470007853136) (lf 1466419)) (node (lf 131405666967755) (lf 864791188308672552) (lf 131405666967755) (lf 131405666967755)) (node (lf 1639371844329750604) (lf 950337595827666952) (lf 1639371844329750604) (lf 1639371844329750604))) (node (node (lf 83418980840616371454885892) (lf 138548129062928) (lf 801728703997820940) (lf 83418980840616371454885892)) (node (lf 35737953558581) (lf 116558433779736) (lf 35737953558581) (lf 35737953558581)) (node (lf 64327672045589) (lf 918834391085056054) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724904574675183108148) (lf 950350790370050062) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 9463472261) (lf 1974465) (lf 122606553235492) (lf 9463472261)) (node (lf 8191210140627843104910) (lf 12885426211) (lf 93469226237994) (lf 8191210140627843104910)) (node (lf 1663171) (lf 1144013269854748700) (lf 1663171) (lf 1663171)) (node (lf 6510321749) (lf 7600878312461798129716) (lf 6510321749) (lf 6510321749))) (node (node (lf 11476885643) (lf 3244331) (lf 116012436029496) (lf 11476885643)) (node (lf 57728185999397) (lf 138551888470088) (lf 7674638261661448142890) (lf 57728185999397)) (node (lf 1663051) (lf 1135006072747491358) (lf 1663051) (lf 1663051)) (node (lf 16443580645) (lf 8855446063959214129210) (lf 16443580645) (lf 16443580645))) (node (node (lf 10035389090457605734408) (lf 3228003) (lf 87970057912328) (lf 10035389090457605734408)) (node (lf 8929043885775664726162) (lf 9371810759746200797200) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750412361) (lf 954868679756480552) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773485263) (lf 950363984107126792) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 2080579607) (lf 13086556188) (lf 792721504877281294) (lf 2080579607)) (node (lf 8254906427) (lf 7600896311467144855576) (lf 8254906427) (lf 8254906427)) (node (lf 729111) (lf 102266661453876) (lf 729111) (lf 729111)) (node (lf 134705544077493) (lf 1071979316391034894) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 4764852231) (lf 3178761) (lf 950356289807319082) (lf 4764852231)) (node (lf 1008911880453030032) (lf 16107044899) (lf 104464342564920) (lf 1008911880453030032)) (node (lf 125908377182341) (lf 918839882200645660) (lf 125908377182341) (lf 125908377182341)) (node (lf 778271) (lf 9371810779537410097204) (lf 778271) (lf 778271))) (node (node (lf 112711552835723) (lf 3211577) (lf 1071979319612260414) (lf 112711552835723)) (node (lf 1053944578930204834) (lf 138554572562544) (lf 8781505959779352690736) (lf 1053944578930204834)) (node (lf 59928820162629) (lf 8265006123018195828766) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911047) (lf 8855392024062220468288) (lf 16040911047) (lf 16040911047))) (node (node (lf 114910844559501) (lf 3441009) (lf 6567833598545164107784) (lf 114910844559501)) (node (lf 3557072917) (lf 1143997876691763224) (lf 3557072917) (lf 3557072917)) (node (lf 114912858317001) (lf 1144027563506122792) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129722695729) (lf 1004384090159480844) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1253401) (lf 16912769052) (lf 8781587005880947834894) (lf 1253401)) (node (lf 4362559517) (lf 9371954879332323426328) (lf 4362559517) (lf 4362559517)) (node (lf 2023647) (lf 131953610063926) (lf 2023647) (lf 2023647)) (node (lf 2007257) (lf 1044951121959649300) (lf 2007257) (lf 2007257))))) (node (node (node (node (lf 155659) (lf 16980549853) (lf 116011631378500) (lf 155659)) (node (lf 1946378259) (lf 1144021518340046878) (lf 8781442893991406600212) (lf 1946378259)) (node (lf 106115691405495) (lf 113254932480028) (lf 106115691405495) (lf 106115691405495)) (node (lf 1777865) (lf 112163608428616) (lf 1777865) (lf 1777865))) (node (node (lf 79791760605864921497911300) (lf 3178773) (lf 1004400585250062384) (lf 79791760605864921497911300)) (node (lf 1026919682161262724) (lf 954870335600754742) (lf 7674593222366639472676) (lf 1026919682161262724)) (node (lf 57729259970569) (lf 138553498271772) (lf 57729259970569) (lf 57729259970569)) (node (lf 106994141370981130044981282) (lf 1135012671427969078) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9961593097067773902854) (lf 3260741) (lf 1099005866588143720) (lf 9961593097067773902854)) (node (lf 1369155863667154984) (lf 927820693310341136) (lf 1071961172301299768) (lf 1369155863667154984)) (node (lf 936861435992506508) (lf 12885426216) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7315742763) (lf 1135030265090670668) (lf 7315742763) (lf 7315742763))) (node (node (lf 12013756563) (lf 3539327) (lf 8781587002582412951560) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 810742501127651352) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8855446076609906933904) (lf 17047060606) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 7852679219) (lf 1044951121422778380) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 7158066364012550996100) (lf 2089213) (lf 950357388916310052) (lf 7158066364012550996100)) (node (lf 10551960965571011592206) (lf 12080021539) (lf 90170691354660) (lf 10551960965571011592206)) (node (lf 4362592305) (lf 13825064988) (lf 4362592305) (lf 4362592305)) (node (lf 1827027) (lf 123159530176596) (lf 1827027) (lf 1827027))) (node (node (lf 1006739467) (lf 3178789) (lf 122607492333618) (lf 1006739467)) (node (lf 22542605918217) (lf 1008911880586788928) (lf 9003056033251550101540) (lf 22542605918217)) (node (lf 128107668906181) (lf 98966650126366) (lf 128107668906181) (lf 128107668906181)) (node (lf 8929278100447367282850) (lf 1135012671696404538) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 26939175854093) (lf 3359067) (lf 720657313366704136) (lf 26939175854093)) (node (lf 92487031301390908245950482) (lf 6863008529720864587792) (lf 9003083092232709718120) (lf 92487031301390908245950482)) (node (lf 131405532717199) (lf 1144014369366392872) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826572574827) (lf 122606285029384) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 99516071190661) (lf 878288798956634136) (lf 1044923083876270092) (lf 99516071190661)) (node (lf 35737953558553) (lf 139648178307096) (lf 35737953558553) (lf 35737953558553)) (node (lf 102762974726248130400632852) (lf 1080963977670688822) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662517) (lf 950356287928270862) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 1004399485067329574) (lf 10000375941)) (node (lf 106113677910169) (lf 13423108168) (lf 801737501433020464) (lf 106113677910169)) (node (lf 46734412128261) (lf 918834384642424860) (lf 46734412128261) (lf 46734412128261)) (node (lf 6241820701) (lf 7527109350565335220276) (lf 6241820701) (lf 6241820701))) (node (node (lf 42333143932939) (lf 3178801) (lf 14160855096) (lf 42333143932939)) (node (lf 57727649128457) (lf 138552156905548) (lf 801737494453698608) (lf 57727649128457)) (node (lf 99740291179273090748661770) (lf 1135007172259135518) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16443547813) (lf 7527172407557188288576) (lf 16443547813) (lf 16443547813))) (node (node (lf 114908697059469) (lf 3342697) (lf 738665109437841416) (lf 114908697059469)) (node (lf 3825639475) (lf 83565568294936) (lf 3825639475) (lf 3825639475)) (node (lf 53331750412305) (lf 1144019866924613672) (lf 53331750412305) (lf 53331750412305)) (node (lf 1080995317913796814) (lf 950373879711924232) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 2080563207) (lf 1597468) (lf 936836692953399310) (lf 2080563207)) (node (lf 105015911276715) (lf 1135009370879770648) (lf 105015911276715) (lf 105015911276715)) (node (lf 581655) (lf 116560312827956) (lf 581655) (lf 581655)) (node (lf 2023667) (lf 950349691261059092) (lf 2023667) (lf 2023667)))) (node (node (node (lf 13355786375) (lf 3195149) (lf 116009885696042) (lf 13355786375)) (node (lf 417827) (lf 2064419) (lf 10738303032) (lf 417827)) (node (lf 8412670170696942895236) (lf 1080969471201902620) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1826975) (lf 8855392017465150701620) (lf 1826975) (lf 1826975))) (node (node (lf 112711552835717) (lf 3195197) (lf 1044951125180874820) (lf 112711552835717)) (node (lf 97318390292645) (lf 1144046259834699888) (lf 8781587024572645507120) (lf 97318390292645)) (node (lf 59928551661581) (lf 1135020366398865438) (lf 59928551661581) (lf 59928551661581)) (node (lf 9076870068535266164902) (lf 1135030264285364288) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 114910844690577) (lf 3178869) (lf 8560081958509419560968) (lf 114910844690577)) (node (lf 134702322573477) (lf 6862900447727854010392) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085573321) (lf 1080987063388209192) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577312605488510795824) (lf 950350790235832332) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10330573028832560988180) (lf 107212987236382) (lf 801728704534691860) (lf 10330573028832560988180)) (node (lf 173727132631092) (lf 86864103194652) (lf 173727132631092) (lf 173727132631092)) (node (lf 2023575) (lf 109963645616186) (lf 2023575) (lf 2023575)) (node (lf 8523833459) (lf 1098994317488193556) (lf 8523833459) (lf 8523833459))))) (node (node (node (node (lf 1204357) (lf 14093884496544902398014) (lf 127557510103144) (lf 1204357)) (node (lf 3959676955) (lf 102265520603176) (lf 1044916484390191124) (lf 3959676955)) (node (lf 105015911309471) (lf 16911761436) (lf 105015911309471) (lf 105015911309471)) (node (lf 1007709) (lf 131954818023496) (lf 1007709) (lf 1007709))) (node (node (lf 110511187370119) (lf 3408153) (lf 950367285326413872) (lf 110511187370119)) (node (lf 10847144912192706764834) (lf 918836583665713187) (lf 7674638258362913259556) (lf 10847144912192706764834)) (node (lf 99135754491495030974873608) (lf 10603528222) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1876163) (lf 1135019268497834038) (lf 1876163) (lf 1876163))) (node (node (lf 113809185431687) (lf 3424585) (lf 134155384815724) (lf 113809185431687)) (node (lf 106114751766673) (lf 1143993478645350416) (lf 114356457701432) (lf 106114751766673)) (node (lf 1695823) (lf 16107044904) (lf 1695823) (lf 1695823)) (node (lf 16846282987) (lf 1135030265627541588) (lf 16846282987) (lf 16846282987))) (node (node (lf 46730922074131) (lf 79169333821456) (lf 720654015100207116) (lf 46730922074131)) (node (lf 135801968418983) (lf 954857689203769368) (lf 135801968418983) (lf 135801968418983)) (node (lf 679955) (lf 900818893063913524) (lf 679955) (lf 679955)) (node (lf 16443662515) (lf 1071972719187050508) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 2483101701) (lf 2089185) (lf 950363985986175012) (lf 2483101701)) (node (lf 86441664369572064459407374) (lf 12214255651) (lf 792724804620124198) (lf 86441664369572064459407374)) (node (lf 106115691323553) (lf 2064412) (lf 106115691323553) (lf 106115691323553)) (node (lf 1728715) (lf 131956428636256) (lf 1728715) (lf 1728715))) (node (node (lf 5033517067) (lf 3309861) (lf 1044951123972915250) (lf 5033517067)) (node (lf 57727649128487) (lf 138551351337024) (lf 8781442903887011250214) (lf 57727649128487)) (node (lf 119311039013001) (lf 109961766567966) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047258181) (lf 7600977394952135344186) (lf 7047258181) (lf 7047258181))) (node (node (lf 44533509398543) (lf 3375457) (lf 738678308946083848) (lf 44533509398543)) (node (lf 133602945179827) (lf 7527109330774125920272) (lf 133602945179827) (lf 133602945179827)) (node (lf 8781650092566125297806) (lf 954865381221548072) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826438291535) (lf 950352988990685192) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 810731505810817156) (lf 13087473688) (lf 936825693676175372) (lf 810731505810817156)) (node (lf 31339638497305) (lf 6863008534118911098904) (lf 31339638497305) (lf 31339638497305)) (node (lf 121510330671253) (lf 1080976072298594380) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980549845) (lf 122605076414478) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 13221666949) (lf 3252619) (lf 1004407181648838694) (lf 13221666949)) (node (lf 106113677861009) (lf 13691805772) (lf 936845490254381104) (lf 106113677861009)) (node (lf 117111747322053) (lf 1144014369366392860) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980386013) (lf 9371783757939645825076) (lf 16980386013) (lf 16980386013))) (node (node (lf 9887580933094851559428) (lf 3309873) (lf 134154579509304) (lf 9887580933094851559428)) (node (lf 1342130966965346338) (lf 1080980471888609364) (lf 855780690384846896) (lf 1342130966965346338)) (node (lf 15772278987) (lf 7822257243650597011486) (lf 15772278987) (lf 15772278987)) (node (lf 7047274535) (lf 8855337980866691924032) (lf 7047274535) (lf 7047274535))) (node (node (lf 97317584773263) (lf 3260781) (lf 6494001586253917896712) (lf 97317584773263)) (node (lf 3557187621) (lf 837753097467166744) (lf 3557187621) (lf 3557187621)) (node (lf 44535388905489) (lf 1008918473160097832) (lf 44535388905489) (lf 44535388905489)) (node (lf 1974385) (lf 1044957718224109576) (lf 1974385) (lf 1974385))) (node (node (lf 10268893319) (lf 107215269134364) (lf 7674638246268285353998) (lf 10268893319)) (node (lf 138001260109995) (lf 8265006119719660945432) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827033) (lf 139650057355316) (lf 1827033) (lf 1827033)) (node (lf 17114783987) (lf 950356288330924052) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 11208417415) (lf 3326221) (lf 950367284923760682) (lf 11208417415)) (node (lf 1466531) (lf 17046986878) (lf 104464342941758) (lf 1466531)) (node (lf 13893181639) (lf 954873077803057180) (lf 13893181639) (lf 13893181639)) (node (lf 1585320401457348696) (lf 1144052855897833524) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 918828891447050372) (lf 3326269) (lf 1098994320709419076) (lf 918828891447050372)) (node (lf 792728653582860428) (lf 1134990678644949008) (lf 1071953475720282160) (lf 792728653582860428)) (node (lf 100344827885064449117683724) (lf 1135030262003662878) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 108807456308923179341512744) (lf 7600977402648716738632) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7674638256168252850316) (lf 3342709) (lf 7674647250169005228040) (lf 7674638256168252850316)) (node (lf 134152566751396) (lf 8855148807692109463576) (lf 134152566751396) (lf 134152566751396)) (node (lf 132505178595473) (lf 139654889193512) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192074449) (lf 950356287794053132) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 84122774184073) (lf 819744752982736926) (lf 1044923084413141012) (lf 84122774184073)) (node (lf 35738356244535) (lf 927828389891653660) (lf 35738356244535) (lf 35738356244535)) (node (lf 5973385289) (lf 123157785346106) (lf 5973385289) (lf 5973385289)) (node (lf 13946306040905086091322) (lf 122606687879206) (lf 13946306040905086091322) (lf 13946306040905086091322))))) (node (node (node (node (lf 1204359) (lf 17114816759) (lf 130856850292846) (lf 1204359)) (node (lf 12550627475) (lf 16911982632) (lf 8781587009179482718228) (lf 12550627475)) (node (lf 864796144299327646) (lf 116559775957020) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 614427) (lf 123158993305676) (lf 614427) (lf 614427))) (node (node (lf 110511187435657) (lf 3391773) (lf 1044951123838697520) (lf 110511187435657)) (node (lf 127005875298439) (lf 138550948683834) (lf 9002812838871671652388) (lf 127005875298439)) (node (lf 128106595147973) (lf 864777994169024542) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892547) (lf 1135030263614275638) (lf 1892547) (lf 1892547))) (node (node (lf 711647915559436422) (lf 3359055) (lf 630578718380752904) (lf 711647915559436422)) (node (lf 105564995944592) (lf 102264245534736) (lf 1099005860212703288) (lf 105564995944592)) (node (lf 100948774286038799349235726) (lf 900818886352863272) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15772246187) (lf 1144052859924365424) (lf 15772246187) (lf 15772246187))) (node (node (lf 46732801155093) (lf 864780748316999696) (lf 7674485122781442850828) (lf 46732801155093)) (node (lf 1107989974220161174) (lf 98966247473176) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1728659) (lf 1080962878159061044) (lf 1728659) (lf 1728659)) (node (lf 9224480056519836713138) (lf 116009215311886) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 4630618117) (lf 2072769) (lf 1004417077119418404) (lf 4630618117)) (node (lf 88521357582479) (lf 12482723875) (lf 91270203408422) (lf 88521357582479)) (node (lf 106115624206496) (lf 864790088797028380) (lf 106115624206496) (lf 106115624206496)) (node (lf 1663131) (lf 139654083887216) (lf 1663131) (lf 1663131))) (node (node (lf 13624254603) (lf 3227943) (lf 116011227922488) (lf 13624254603)) (node (lf 31339370061861) (lf 927851487487967304) (lf 1071947978161717286) (lf 31339370061861)) (node (lf 8560226109437932765320) (lf 123155906297886) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315693605) (lf 1135020368277913658) (lf 7315693605) (lf 7315693605))) (node (node (lf 44533509398537) (lf 3490145) (lf 801728703729385480) (lf 44533509398537)) (node (lf 133603213631667) (lf 7527136352371890192400) (lf 133603213631667) (lf 133603213631667)) (node (lf 44535523156041) (lf 1144016568389681192) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192090831) (lf 950357387037261832) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 954862087049461892) (lf 1080971123154092056) (lf 8560226075896518934540) (lf 954862087049461892)) (node (lf 11511056563710483300376) (lf 9371765728147973521432) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 9003002018649834406036) (lf 1144030865128407124) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443416757) (lf 1004417075643023374) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1006706695) (lf 3350935) (lf 122606687453222) (lf 1006706695)) (node (lf 864779649745617040) (lf 15033172003) (lf 1098975076840013872) (lf 864779649745617040)) (node (lf 117111478853765) (lf 1008908577555300380) (lf 117111478853765) (lf 117111478853765)) (node (lf 1135030266232471756) (lf 7822284277342989189172) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 9887797112474035109892) (lf 3309875) (lf 1044951124778221630) (lf 9887797112474035109892)) (node (lf 102815948431499) (lf 138553499082848) (lf 96764271460400) (lf 102815948431499)) (node (lf 1679437) (lf 7379562407478526738462) (lf 1679437) (lf 1679437)) (node (lf 16577798375) (lf 9371864829330008408128) (lf 16577798375) (lf 16577798375))) (node (node (lf 97316510998665) (lf 3285391) (lf 8781397851398063046664) (lf 97316510998665)) (node (lf 3825639445) (lf 927825091356753944) (lf 3825639445) (lf 3825639445)) (node (lf 62128917192777) (lf 954876376337989672) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913489) (lf 1098994316682887176) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10671546503) (lf 116561319460892) (lf 936826793187803150) (lf 10671546503)) (node (lf 1126004372998013082) (lf 1135023664531144728) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1728711) (lf 112162400469046) (lf 1728711) (lf 1728711)) (node (lf 16577781943) (lf 122605479067668) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 40134925950983) (lf 3293455) (lf 1044951123436044330) (lf 40134925950983)) (node (lf 10773348921001831055364) (lf 864790095440904244) (lf 1044949473497514064) (lf 10773348921001831055364)) (node (lf 13893165191) (lf 954875276826345500) (lf 13893165191) (lf 13893165191)) (node (lf 8302034753247350751392) (lf 7822257256844736544822) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 17043571204103) (lf 3408193) (lf 122609506025552) (lf 17043571204103)) (node (lf 95119165653132) (lf 837748699420655632) (lf 1071954575231483954) (lf 95119165653132)) (node (lf 114912724082829) (lf 98967589650472) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638257865) (lf 8855365006862502707272) (lf 15638257865) (lf 15638257865))) (node (node (lf 3422724115) (lf 3219847) (lf 1044909887320424456) (lf 3422724115)) (node (lf 1499191) (lf 819738698689347608) (lf 1499191) (lf 1499191)) (node (lf 123709085556881) (lf 12886310976) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507191877809) (lf 116007872430092) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 119307817394313) (lf 918841536971112478) (lf 6567779561946705330196) (lf 119307817394313)) (node (lf 69823350956087) (lf 138549068546076) (lf 69823350956087) (lf 69823350956087)) (node (lf 5973286937) (lf 109964048269376) (lf 5973286937) (lf 5973286937)) (node (lf 16980598971) (lf 122607358967856) (lf 16980598971) (lf 16980598971)))))) (node (node (node (node (node (lf 90117) (lf 16846250171) (lf 104464342736958) (lf 90117)) (node (lf 972865490711134344) (lf 138549405138974) (lf 792714902036152340) (lf 972865490711134344)) (node (lf 69823216672799) (lf 105557411561500) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101272265) (lf 131954281152576) (lf 15101272265) (lf 15101272265))) (node (node (lf 40134926016521) (lf 3522833) (lf 1071979318270083114) (lf 40134926016521)) (node (lf 810742502000967812) (lf 878307492667850806) (lf 130852622024812) (lf 810742502000967812)) (node (lf 57729796874309) (lf 1080980466318344220) (lf 57729796874309) (lf 57729796874309)) (node (lf 942183) (lf 7600923349557583544374) (lf 942183) (lf 942183))) (node (node (lf 9961376916589078724614) (lf 3547567) (lf 127558314983528) (lf 9961376916589078724614)) (node (lf 62125695639569) (lf 9664004112) (lf 882809985133166648) (lf 62125695639569)) (node (lf 121509793800333) (lf 12080021544) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080992019110461640) (lf 8855365009061525962828) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10403094675) (lf 3441023) (lf 7674728314962298044424) (lf 10403094675)) (node (lf 31339772698647) (lf 138548665974808) (lf 31339772698647) (lf 31339772698647)) (node (lf 8855446076609906966728) (lf 15033794656) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1085498367650955440) (lf 1004410478438940684) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 1597579) (lf 17114718399) (lf 950352990869733412) (lf 1597579)) (node (lf 10478164980977407000588) (lf 98967590559796) (lf 747687708834709540) (lf 10478164980977407000588)) (node (lf 1144019321196298398) (lf 12885426204) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1810635) (lf 131955220676686) (lf 1810635) (lf 1810635))) (node (node (lf 900803498022609030) (lf 3473695) (lf 1071979318672736304) (lf 900803498022609030)) (node (lf 1035927981061849222) (lf 918841539252813888) (lf 8560226089090658467876) (lf 1035927981061849222)) (node (lf 119311039013061) (lf 138549068627998) (lf 119311039013061) (lf 119311039013061)) (node (lf 1990851) (lf 7600923351756606799930) (lf 1990851) (lf 1990851))) (node (node (lf 927828394254614662) (lf 3424597) (lf 639585917635510280) (lf 927828394254614662)) (node (lf 32439284441139) (lf 131951059927056) (lf 8781695128555888640080) (lf 32439284441139)) (node (lf 114912858267791) (lf 927841584031383592) (lf 114912858267791) (lf 114912858267791)) (node (lf 1639370194860933196) (lf 1004380791356112904) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 99516071190675) (lf 138548129325072) (lf 87970325921804) (lf 99516071190675)) (node (lf 31339772813353) (lf 123155503644696) (lf 31339772813353) (lf 31339772813353)) (node (lf 64327135043605) (lf 927841590339813430) (lf 64327135043605) (lf 64327135043605)) (node (lf 1675403389523623988) (lf 1004393985898496014) (lf 1675403389523623988) (lf 1675403389523623988)))) (node (node (node (lf 10000343173) (lf 1843393) (lf 1071979317867429924) (lf 10000343173)) (node (lf 8191210140627843072142) (lf 12886237248) (lf 855777398426681386) (lf 8191210140627843072142)) (node (lf 1613893) (lf 837769590141796380) (lf 1613893) (lf 1613893)) (node (lf 6510321741) (lf 7822239241346715402292) (lf 6510321741) (lf 6510321741))) (node (node (lf 13624500363) (lf 3260715) (lf 122609505796152) (lf 13624500363)) (node (lf 57727112224777) (lf 927853686511222860) (lf 8781442906086034505770) (lf 57727112224777)) (node (lf 5302231115) (lf 6863008537417445982238) (lf 5302231115) (lf 5302231115)) (node (lf 15638241477) (lf 1135030263882711098) (lf 15638241477) (lf 15638241477))) (node (node (lf 79724190736521) (lf 3309923) (lf 1071944681372106760) (lf 79724190736521)) (node (lf 8929061900174174208146) (lf 1135030261064138768) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 62127843434569) (lf 1008911876090232872) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203773452495) (lf 1004407179635572744) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1677910023) (lf 11543273500) (lf 801728704132038670) (lf 1677910023)) (node (lf 3959840811) (lf 7822257240352062128152) (lf 3959840811) (lf 3959840811)) (node (lf 680007) (lf 105565196386356) (lf 680007) (lf 680007)) (node (lf 9298262528114529304756) (lf 1098994317085540366) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 9597689991) (lf 3227913) (lf 1004399485335765034) (lf 9597689991)) (node (lf 303139) (lf 16107462768) (lf 107762877497400) (lf 303139)) (node (lf 8412670172896167502018) (lf 927847081589604380) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1843423) (lf 1135017069340327988) (lf 1843423) (lf 1843423))) (node (node (lf 95117487743109) (lf 3227961) (lf 1098994320306765886) (lf 95117487743109)) (node (lf 1053936882281627786) (lf 138554572144707) (lf 8560172052492199690288) (lf 1053936882281627786)) (node (lf 44535388872717) (lf 8265042151815214858270) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911015) (lf 1135023667215499328) (lf 16040911015) (lf 16040911015))) (node (node (lf 97317584773257) (lf 3457393) (lf 792708304966385672) (lf 97317584773257)) (node (lf 7852171301) (lf 711652306692849688) (lf 7852171301) (lf 7852171301)) (node (lf 123709085573325) (lf 1080980466318344232) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129722499121) (lf 116009215295500) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 31337759285257) (lf 16913031196) (lf 738678309751390228) (lf 31337759285257)) (node (lf 3959857181) (lf 1135039057694162968) (lf 3959857181) (lf 3959857181)) (node (lf 1826967) (lf 16912924726) (lf 1826967) (lf 1826967)) (node (lf 1908953) (lf 116008409726996) (lf 1908953) (lf 1908953))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139105000128732) (lf 122608701145156) (lf 77978150488493595035746308)) (node (lf 1946378251) (lf 1335336) (lf 801722101290909716) (lf 1946378251)) (node (lf 106115691405471) (lf 116553870016540) (lf 106115691405471) (lf 106115691405471)) (node (lf 14564270233) (lf 113263120072776) (lf 14564270233) (lf 14564270233))) (node (node (lf 79791760605869319544422404) (lf 3227925) (lf 116010288349232) (lf 79791760605869319544422404)) (node (lf 8412526040113556504708) (lf 1008913531129298998) (lf 8560036937906308562980) (lf 8412526040113556504708)) (node (lf 57729796874249) (lf 1144037459110920220) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892581) (lf 9371810780636921724982) (lf 1892581) (lf 1892581))) (node (node (lf 87420906365067) (lf 3293509) (lf 130856044576876) (lf 87420906365067)) (node (lf 1369155862660448272) (lf 954842291477217296) (lf 936856480001851448) (lf 1369155862660448272)) (node (lf 990906280989769868) (lf 13825065000) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8255299691) (lf 1135039061183823948) (lf 8255299691) (lf 8255299691))) (node (node (lf 7748434236364146507923) (lf 107212047613968) (lf 9002947931467330224136) (lf 7748434236364146507923)) (node (lf 105015642841255) (lf 819749700382408728) (lf 105015642841255) (lf 105015642841255)) (node (lf 8855446076609772716176) (lf 819754099771097140) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7986896947) (lf 1044957718492545036) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 1089541) (lf 17114833137) (lf 1004400584444756004) (lf 1089541)) (node (lf 10551960982613777399830) (lf 12080930868) (lf 936838893184614436) (lf 10551960982613777399830)) (node (lf 35738356228145) (lf 14227767324) (lf 35738356228145) (lf 35738356228145)) (node (lf 1827019) (lf 131955623329876) (lf 1827019) (lf 1827019))) (node (node (lf 2885787659) (lf 3195173) (lf 950363986925699122) (lf 2885787659)) (node (lf 57727112241189) (lf 1008913531800387648) (lf 792724797640802342) (lf 57727112241189)) (node (lf 119310502109321) (lf 100066161770526) (lf 119310502109321) (lf 119310502109321)) (node (lf 1876069) (lf 7527172404258653405242) (lf 1876069) (lf 1876069))) (node (node (lf 44531361898509) (lf 3391835) (lf 666607515399782408) (lf 44531361898509)) (node (lf 92487031319405306755432466) (lf 7084369458605781860368) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 131405532684431) (lf 864793387331960872) (lf 131405532684431) (lf 131405532684431)) (node (lf 69826572574823) (lf 950349690455752712) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117108257235077) (lf 94568939978776) (lf 7674611223571009454092) (lf 117108257235077)) (node (lf 31339772715033) (lf 6862999526919656341528) (lf 31339772715033) (lf 31339772715033)) (node (lf 134704738771141) (lf 1144014372453990454) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664576181) (lf 1004399483456716814) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 11074117765) (lf 3195139) (lf 950357389050527782) (lf 11074117765)) (node (lf 123705863954585) (lf 13423370312) (lf 96767761121328) (lf 123705863954585)) (node (lf 97926681079912863791333380) (lf 927841584031383580) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6241755165) (lf 8264979113515059462196) (lf 6241755165) (lf 6241755165))) (node (node (lf 15944059559941) (lf 3211569) (lf 14966161464) (lf 15944059559941)) (node (lf 57728185999369) (lf 1144026468625399884) (lf 8560090987698906873904) (lf 57728185999369)) (node (lf 13893214411) (lf 9371765731446508404766) (lf 13893214411) (lf 13893214411)) (node (lf 15369543845) (lf 7600959383852160712768) (lf 15369543845) (lf 15369543845))) (node (node (lf 88520417992841) (lf 3178861) (lf 7674584199774221926408) (lf 88520417992841)) (node (lf 31339638579237) (lf 94568200765464) (lf 31339638579237) (lf 31339638579237)) (node (lf 62127843434513) (lf 918844280247222312) (lf 62127843434513) (lf 62127843434513)) (node (lf 1144046262788374734) (lf 936823495659749384) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 3691241495) (lf 100066497314844) (lf 1044923084010487822) (lf 3691241495)) (node (lf 105015911211163) (lf 9371783742546483036184) (lf 105015911211163) (lf 105015911211163)) (node (lf 974871) (lf 123157382692916) (lf 974871) (lf 974871)) (node (lf 2089207) (lf 950350790772703252) (lf 2089207) (lf 2089207)))) (node (node (node (lf 10134610055) (lf 3244301) (lf 122606955462698) (lf 10134610055)) (node (lf 1351843) (lf 2064547) (lf 130852622024760) (lf 1351843)) (node (lf 8412670172895966150788) (lf 138551350525980) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1843297) (lf 1135030263480057908) (lf 1843297) (lf 1843297))) (node (node (lf 774698310208405636) (lf 3244349) (lf 116011630952516) (lf 774698310208405636)) (node (lf 97318390292621) (lf 139654889758846) (lf 1044931877821808688) (lf 97318390292621)) (node (lf 59929625468941) (lf 8265096195010743402526) (lf 59929625468941) (lf 59929625468941)) (node (lf 1908841) (lf 9371954901322555981888) (lf 1908841) (lf 1908841))) (node (node (lf 6493974569610265067656) (lf 3195253) (lf 792708308456046600) (lf 6493974569610265067656)) (node (lf 134702322573461) (lf 7526983234382605828120) (lf 134702322573461) (lf 134702322573461)) (node (lf 132505178595529) (lf 138553498271784) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312605488242360368) (lf 1004393985764278284) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10330573028832560988168) (lf 107213927727134) (lf 87970862792724) (lf 10330573028832560988168)) (node (lf 173726729928732) (lf 10603446300) (lf 173726729928732) (lf 173726729928732)) (node (lf 9076798002143725928598) (lf 112162668904506) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523833451) (lf 116009483894820) (lf 8523833451) (lf 8523833451))))) (node (node (node (node (lf 1335429) (lf 14093884496544365527102) (lf 127558315409512) (lf 1335429)) (node (lf 10671579283) (lf 116561319460904) (lf 1098959680723943444) (lf 10671579283)) (node (lf 140200551866551) (lf 139646432772124) (lf 140200551866551) (lf 140200551866551)) (node (lf 761883) (lf 16913072200) (lf 761883) (lf 761883))) (node (node (lf 84122371432581) (lf 3424537) (lf 1004410480854859824) (lf 84122371432581)) (node (lf 10847144904496058220550) (lf 1008908582051905594) (lf 8560081973902582349860) (lf 10847144904496058220550)) (node (lf 99135754527527676485877768) (lf 810734797835272222) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1876131) (lf 1135020368009478198) (lf 1876131) (lf 1876131))) (node (node (lf 113810124972175) (lf 3342667) (lf 5239505895649074839560) (lf 113810124972175)) (node (lf 132504104607917) (lf 11543904272) (lf 1071971067906097208) (lf 132504104607917)) (node (lf 61028331806735) (lf 2064424) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943819) (lf 1144052858045317204) (lf 16040943819) (lf 16040943819))) (node (node (lf 46731190509587) (lf 9663963152) (lf 6272532573176966791180) (lf 46731190509587)) (node (lf 135802505322663) (lf 1008900884732313624) (lf 135802505322663) (lf 135802505322663)) (node (lf 1745107) (lf 918833291573428276) (lf 1745107) (lf 1745107)) (node (lf 16846348531) (lf 1071979316256817164) (lf 16846348531) (lf 16846348531)))) (node (node (node (lf 4630585349) (lf 2089153) (lf 1004407181514620964) (lf 4630585349)) (node (lf 88521357615255) (lf 12215148598) (lf 91270202982438) (lf 88521357615255)) (node (lf 12953575601) (lf 17046683676) (lf 12953575601) (lf 12953575601)) (node (lf 2056403) (lf 16913268832) (lf 2056403) (lf 2056403))) (node (node (lf 9597722763) (lf 3326245) (lf 1044957721042681906) (lf 9597722763)) (node (lf 31338833174537) (lf 138551552901184) (lf 801731996895559718) (lf 31338833174537)) (node (lf 128107132035209) (lf 112160789856286) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047258149) (lf 8265060181606887161914) (lf 7047258149) (lf 7047258149))) (node (node (lf 26939175837705) (lf 3408225) (lf 747685508200841224) (lf 26939175837705)) (node (lf 102816485367955) (lf 8264979093723850162192) (lf 102816485367955) (lf 102816485367955)) (node (lf 8781650092566125265038) (lf 1008908577555300392) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13503584177088541573222) (lf 1004396184519131144) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 954846693886673028) (lf 837759151089598488) (lf 76973062160396) (lf 954846693886673028)) (node (lf 35737953443865) (lf 7084369463003828371480) (lf 35737953443865) (lf 35737953443865)) (node (lf 134704470204565) (lf 1008922876307046484) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549813) (lf 1004407180038225934) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 13221798021) (lf 3285391) (lf 950367284655325222) (lf 13221798021)) (node (lf 123705863905425) (lf 13825761358) (lf 1044931881311469616) (lf 123705863905425)) (node (lf 125907840344261) (lf 864793387331960860) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832804045) (lf 7379562419573154644020) (lf 14832804045) (lf 14832804045))) (node (node (lf 81000833945388945089052676) (lf 3162419) (lf 134155384815672) (lf 81000833945388945089052676)) (node (lf 1342130965958639626) (lf 138552693776468) (lf 882802288551723056) (lf 1342130965958639626)) (node (lf 13893197963) (lf 8264979101420431556638) (lf 13893197963) (lf 13893197963)) (node (lf 7449927719) (lf 1135017070145634368) (lf 7449927719) (lf 7449927719))) (node (node (lf 114909770817679) (lf 3309933) (lf 747672308692598792) (lf 114909770817679)) (node (lf 3557187605) (lf 864774695634042904) (lf 3557187605) (lf 3557187605)) (node (lf 62128917192781) (lf 1080976068271767592) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946281) (lf 116007604420616) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12282175639) (lf 109964249595932) (lf 8781442890692871716878) (lf 12282175639)) (node (lf 855786745484361882) (lf 8265042148516679974936) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1777863) (lf 102266795671606) (lf 1777863) (lf 1777863)) (node (lf 16577880247) (lf 1004399483859370004) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13356032135) (lf 3162383) (lf 1004410480452206634) (lf 13356032135)) (node (lf 1351717) (lf 17047249022) (lf 1098982773421408318) (lf 1351717)) (node (lf 15503794375) (lf 1008916274136809500) (lf 15503794375) (lf 15503794375)) (node (lf 1585320401457348688) (lf 7084387493895012302902) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1171471) (lf 3162431) (lf 1044951125986181200) (lf 1171471)) (node (lf 96768634470564) (lf 79167521783824) (lf 855781789896474674) (lf 96768634470564)) (node (lf 100344827939109294114947084) (lf 1135039058096816158) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13282128667113555558440) (lf 8265060189303468556360) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7674638256168252850312) (lf 3252619) (lf 855758700152291336) (lf 7674638256168252850312)) (node (lf 134152566751380) (lf 1134993977716752408) (lf 134152566751380) (lf 134152566751380)) (node (lf 123709085556937) (lf 12081004596) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192074417) (lf 1004399483322499084) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 88520954929289) (lf 878301993499017246) (lf 87970863218708) (lf 88520954929289)) (node (lf 35738356244511) (lf 954849988058529820) (lf 35738356244511) (lf 35738356244511)) (node (lf 5973385241) (lf 131953878499386) (lf 5973385241) (lf 5973385241)) (node (lf 17114833147) (lf 116009886548010) (lf 17114833147) (lf 17114833147))))) (node (node (node (node (lf 1335431) (lf 17114816751) (lf 134154579869812) (lf 1335431)) (node (lf 12550627467) (lf 16913031208) (lf 1044916484659019796) (lf 12550627467)) (node (lf 1144019871287689398) (lf 131952938975260) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1007643) (lf 16913104972) (lf 1007643) (lf 1007643))) (node (node (lf 684626317392527492) (lf 3440925) (lf 1044957720908464176) (lf 684626317392527492)) (node (lf 100066766635142) (lf 138550947897402) (lf 936838887815708708) (lf 100066766635142)) (node (lf 110514274869385) (lf 918821190502776862) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892515) (lf 9371954895824997842998) (lf 1892515) (lf 1892515))) (node (node (lf 7600770206283894702214) (lf 3457359) (lf 7010393326728413020168) (lf 7600770206283894702214)) (node (lf 131954281685164) (lf 105562780467216) (lf 130849266565176) (lf 131954281685164)) (node (lf 100949364644900102929465358) (lf 1080962874132037672) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1126030764498567338) (lf 116010288668720) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 46731190509573) (lf 878307490117713936) (lf 8781289767206029213708) (lf 46731190509573)) (node (lf 1107986125593821334) (lf 100065759117336) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1744981) (lf 138550546104372) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 122606285078542) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2483200005) (lf 16980517057) (lf 1044951123033391140) (lf 2483200005)) (node (lf 105014166282383) (lf 12483584058) (lf 1071947981517602854) (lf 105014166282383)) (node (lf 565315) (lf 900818886352863260) (lf 565315) (lf 565315)) (node (lf 2056347) (lf 17047715966) (lf 2056347) (lf 2056347))) (node (node (lf 10403045515) (lf 3326247) (lf 122608297689144) (lf 10403045515)) (node (lf 26940786647049) (lf 954873085252239432) (lf 8560226090190170095654) (lf 26940786647049)) (node (lf 8560262138234951729288) (lf 131951999451166) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7852564549) (lf 8265096210403906191418) (lf 7852564549) (lf 7852564549))) (node (node (lf 10035389073414974177288) (lf 3514795) (lf 87970057486344) (lf 10035389073414974177288)) (node (lf 133603213598867) (lf 7600923328666862616592) (lf 133603213598867) (lf 133603213598867)) (node (lf 53331750412365) (lf 900825483422728232) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203907735783) (lf 1004400582565707784) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 954862087250813060) (lf 138551552573464) (lf 8781587004781436207116) (lf 954862087250813060)) (node (lf 1531963) (lf 7084387477402337886232) (lf 1531963) (lf 1531963)) (node (lf 9002984002601856041108) (lf 1080987067414872160) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664461525) (lf 1044951121556996110) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 2617319431) (lf 3416479) (lf 1071972720931880998) (lf 2617319431)) (node (lf 1008894837821472912) (lf 15033720928) (lf 97867272749106) (lf 1008894837821472912)) (node (lf 125908377247941) (lf 138550947823644) (lf 125908377247941) (lf 125908377247941)) (node (lf 794719) (lf 8265006135112823734324) (lf 794719) (lf 794719))) (node (node (lf 9887797112474236461060) (lf 3359031) (lf 1044957721847988286) (lf 9887797112474236461060)) (node (lf 129205167038635) (lf 1144037461594194016) (lf 1071953475719856176) (lf 129205167038635)) (node (lf 59928551710789) (lf 7527136360068471586846) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257863) (lf 8265069192104676802624) (lf 15638257863) (lf 15638257863))) (node (node (lf 114908697043081) (lf 3342703) (lf 6494019600652427411464) (lf 114908697043081)) (node (lf 7852204085) (lf 954846689523630104) (lf 7852204085) (lf 7852204085)) (node (lf 53331750363153) (lf 1008919572671741992) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856913457) (lf 950337596096102412) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12282224791) (lf 123156241842204) (lf 1098956382189060110) (lf 12282224791)) (node (lf 1126002723126591642) (lf 9371900836136794882072) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2023635) (lf 113261912113206) (lf 2023635) (lf 2023635)) (node (lf 2023669) (lf 950363984912433172) (lf 2023669) (lf 2023669)))) (node (node (node (lf 13745036271621) (lf 3375377) (lf 1044957720505810986) (lf 13745036271621)) (node (lf 88255274414891845003001860) (lf 900818892459933748) (lf 114359947591760) (lf 88255274414891845003001860)) (node (lf 15503777927) (lf 1008918473160097820) (lf 15503777927) (lf 15503777927)) (node (lf 843877) (lf 8264979114614571089974) (lf 843877) (lf 843877))) (node (node (lf 43431850270727) (lf 3440961) (lf 1071972723750453328) (lf 43431850270727)) (node (lf 96768634421388) (lf 138548129005584) (lf 1098976173398360114) (lf 96768634421388)) (node (lf 112713566560397) (lf 105564659515432) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175145189) (lf 8855446071655795523656) (lf 16175145189) (lf 16175145189))) (node (node (lf 3422740499) (lf 3244411) (lf 74774038904840) (lf 3422740499)) (node (lf 34638441930803) (lf 837753097467265048) (lf 34638441930803) (lf 34638441930803)) (node (lf 132505178579089) (lf 13423181896) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175145169) (lf 122604942196748) (lf 16175145169) (lf 16175145169))) (node (node (lf 720660063086346376) (lf 954870333990141982) (lf 738671706507608084) (lf 720660063086346376)) (node (lf 69823350956063) (lf 327708) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101272277) (lf 112163071557696) (lf 15101272277) (lf 15101272277)) (node (lf 17114816755) (lf 116010423418930) (lf 17114816755) (lf 17114816755)))))) (node (node (node (node (node (lf 90119) (lf 9372081034555501134010) (lf 116011228725310) (lf 90119)) (node (lf 972865490711117960) (lf 138549068849182) (lf 8560081965106489327636) (lf 972865490711117960)) (node (lf 11732696719620923932726) (lf 109955994943516) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1843417) (lf 16913006656) (lf 1843417) (lf 1843417))) (node (node (lf 40134926082057) (lf 3391763) (lf 1098994318964588586) (lf 40134926082057)) (node (lf 1026919682631049378) (lf 900827140072210486) (lf 6494001601647080685604) (lf 1026919682631049378)) (node (lf 44535120437257) (lf 138552692867100) (lf 44535120437257) (lf 44535120437257)) (node (lf 942187) (lf 7822284278442500816950) (lf 942187) (lf 942187))) (node (node (lf 81605370651179753903570950) (lf 3178821) (lf 1071984268823871592) (lf 81605370651179753903570950)) (node (lf 62126769446929) (lf 837748699420753936) (lf 936853181466918968) (lf 62126769446929)) (node (lf 990906280989769924) (lf 12214255656) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1925227) (lf 1135023668020805708) (lf 1925227) (lf 1925227))) (node (node (lf 12013707411) (lf 3473791) (lf 8560226073697495678984) (lf 12013707411)) (node (lf 65424767508519) (lf 1143997876691861528) (lf 65424767508519) (lf 65424767508519)) (node (lf 8265082710607389065360) (lf 16107536496) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1990771) (lf 950373879980359692) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1335443) (lf 140204578889919) (lf 1004396186398179364) (lf 1335443)) (node (lf 1302559) (lf 107214464712756) (lf 792723705108496420) (lf 1302559)) (node (lf 1581121) (lf 13422362652) (lf 1581121) (lf 1581121)) (node (lf 2056413) (lf 16913121358) (lf 2056413) (lf 2056413))) (node (node (lf 900803498022609028) (lf 3490079) (lf 1098994319367241776) (lf 900803498022609028)) (node (lf 26940786663461) (lf 927847087293972544) (lf 1044925280752042020) (lf 26940786663461)) (node (lf 128107132035269) (lf 1144001175226744862) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990819) (lf 7822284280641524072506) (lf 1990819) (lf 1990819))) (node (node (lf 1187857) (lf 3359063) (lf 7010402333927667777544) (lf 1187857)) (node (lf 92484965266054652776169490) (lf 16912613392) (lf 1071971067906326608) (lf 92484965266054652776169490)) (node (lf 131405666967695) (lf 1008906378532012072) (lf 131405666967695) (lf 131405666967695)) (node (lf 1639371844329701452) (lf 950340894362599432) (lf 1639371844329701452) (lf 1639371844329701452))) (node (node (lf 117108257235091) (lf 1144021517400522768) (lf 855771899526365196) (lf 117108257235091)) (node (lf 31339772813337) (lf 131951596797976) (lf 31339772813337) (lf 31339772813337)) (node (lf 102762974726248130400632900) (lf 954863188104085558) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16980549875) (lf 950352989393338382) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 11074084997) (lf 1144052859925168320) (lf 950352991003951142) (lf 11074084997)) (node (lf 8191210140077751713934) (lf 12885450816) (lf 936842191719497770) (lf 8191210140077751713934)) (node (lf 46734412161093) (lf 864791188308672540) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510321693) (lf 1135007173735530548) (lf 6510321693) (lf 6510321693))) (node (node (lf 7453250302387237781643) (lf 3309867) (lf 127557509644344) (lf 7453250302387237781643)) (node (lf 31339370061833) (lf 1080976073842098252) (lf 7674728333653995716650) (lf 31339370061833)) (node (lf 7181279307) (lf 7084369466302363254814) (lf 7181279307) (lf 7181279307)) (node (lf 15638241445) (lf 1135039059975864378) (lf 15638241445) (lf 15638241445))) (node (node (lf 88520417992845) (lf 3211625) (lf 6125057697579801018376) (lf 88520417992845)) (node (lf 8929061901273685835922) (lf 1135039057157292048) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 44535523123217) (lf 1080969471201902632) (lf 44535523123217) (lf 44535523123217)) (node (lf 9372026984762366017742) (lf 950367282642059272) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3691192343) (lf 1335324) (lf 87970460139534) (lf 3691192343)) (node (lf 3959775259) (lf 8264979098121896673304) (lf 3959775259) (lf 3959775259)) (node (lf 778263) (lf 112162266251316) (lf 778263) (lf 778263)) (node (lf 2023543) (lf 116009215361044) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10134560903) (lf 3293449) (lf 950357389318963242) (lf 10134560903)) (node (lf 319523) (lf 16107044931) (lf 114359947362360) (lf 319523)) (node (lf 7822338331541218279556) (lf 954868679756480540) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1827023) (lf 1135019268363616308) (lf 1827023) (lf 1827023))) (node (node (lf 112709673787525) (lf 3277113) (lf 1099000917376532542) (lf 112709673787525)) (node (lf 8633913990596238000266) (lf 138554572824688) (lf 8560226095687728234544) (lf 8633913990596238000266)) (node (lf 59928820162573) (lf 1135017067863932958) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577781927) (lf 9371900858127027437632) (lf 16577781927) (lf 16577781927))) (node (node (lf 114909770817673) (lf 3482023) (lf 7010555456314998652936) (lf 114909770817673)) (node (lf 7852171285) (lf 86871619387416) (lf 7852171285) (lf 7852171285)) (node (lf 132505178595533) (lf 138552692867112) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129454063665) (lf 122606285062156) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10330428896601853558792) (lf 139651063988252) (lf 765699907515662356) (lf 10330428896601853558792)) (node (lf 4362510365) (lf 9372026936926361485336) (lf 4362510365) (lf 4362510365)) (node (lf 2023623) (lf 139650191573046) (lf 2023623) (lf 2023623)) (node (lf 135256306680024) (lf 122605479493652) (lf 135256306680024) (lf 135256306680024))))) (node (node (node (node (lf 1106053) (lf 2089087) (lf 116012436684880) (lf 1106053)) (node (lf 3959660571) (lf 1597480) (lf 9002812830075578630164) (lf 3959660571)) (node (lf 106115691372703) (lf 123151745089564) (lf 106115691372703) (lf 106115691372703)) (node (lf 1777817) (lf 116561655005256) (lf 1777817) (lf 1777817))) (node (node (lf 84122371432583) (lf 3277077) (lf 122607358115888) (lf 84122371432583)) (node (lf 1368103) (lf 138551552819254) (lf 8781397866791225835556) (lf 1368103)) (node (lf 99135754527527676485877828) (lf 138554572144668) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925349) (lf 1135017069474545718) (lf 1925349) (lf 1925349))) (node (node (lf 113809185431691) (lf 3375433) (lf 130856849883244) (lf 113809185431691)) (node (lf 1369155863667154960) (lf 1008885487810969616) (lf 107759387836472) (lf 1369155863667154960)) (node (lf 990904631520952460) (lf 14227767336) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7449960523) (lf 8855446074954330406990) (lf 7449960523) (lf 7449960523))) (node (node (lf 1220629) (lf 878288798419763216) (lf 1044909887589253128) (lf 1220629)) (node (lf 105015642841239) (lf 900814493675225112) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728595) (lf 837768498280611892) (lf 1728595) (lf 1728595)) (node (lf 8255332403) (lf 116007872856076) (lf 8255332403) (lf 8255332403)))) (node (node (node (lf 872488965) (lf 17114833089) (lf 116009483042852) (lf 872488965)) (node (lf 10551960982613777399822) (lf 12080144436) (lf 1044925284241702948) (lf 10551960982613777399822)) (node (lf 4362543153) (lf 15033171996) (lf 4362543153) (lf 4362543153)) (node (lf 2056415) (lf 16913170516) (lf 2056415) (lf 2056415))) (node (node (lf 5033271307) (lf 3227941) (lf 950367285460631602) (lf 5033271307)) (node (lf 31339370061863) (lf 1080969474624847936) (lf 7674638259462424887334) (lf 31339370061863)) (node (lf 128106595131529) (lf 102265185058846) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315726437) (lf 8265042167208377647162) (lf 7315726437) (lf 7315726437))) (node (node (lf 26939175854089) (lf 3440987) (lf 7674512142180183867400) (lf 26939175854089)) (node (lf 102816619602099) (lf 1135007171319611408) (lf 102816619602099) (lf 102816619602099)) (node (lf 8781650092566125297862) (lf 918836583665713192) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856897103) (lf 1004392885984198664) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 117110136316053) (lf 10200834072) (lf 7674638245168773726220) (lf 117110136316053)) (node (lf 35737953542185) (lf 7084360455804573614104) (lf 35737953542185) (lf 35737953542185)) (node (lf 119311307415701) (lf 954873083708735560) (lf 119311307415701) (lf 119311307415701)) (node (lf 134706483601589) (lf 950357387439915022) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 116009617260582) (lf 13221601413)) (node (lf 106113677910161) (lf 13690830883) (lf 855780696961564720) (lf 106113677910161)) (node (lf 97926681115941660810297348) (lf 1008906378532012060) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101305045) (lf 8855274923874838855732) (lf 15101305045) (lf 15101305045))) (node (node (lf 42333143965709) (lf 3244337) (lf 130856044576824) (lf 42333143965709)) (node (lf 1400875) (lf 1144027565989544014) (lf 801737497943359536) (lf 1400875)) (node (lf 15772262603) (lf 7084387480700872769566) (lf 15772262603) (lf 15772262603)) (node (lf 1892455) (lf 7822320312737077985344) (lf 1892455) (lf 1892455))) (node (node (lf 97316511015049) (lf 3195245) (lf 8560027915313891016712) (lf 97316511015049)) (node (lf 31339638579221) (lf 10200776728) (lf 31339638579221) (lf 31339638579221)) (node (lf 53331750395977) (lf 1008916274136809512) (lf 53331750395977) (lf 53331750395977)) (node (lf 1144046262788341966) (lf 1004417075240370184) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 10268893331) (lf 100060054863900) (lf 1098966279539032078) (lf 10268893331)) (node (lf 138001528610987) (lf 7527136356769936703512) (lf 138001528610987) (lf 138001528610987)) (node (lf 103367511432038938879508502) (lf 131953475846196) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2023655) (lf 950352989795991572) (lf 2023655) (lf 2023655)))) (node (node (node (lf 11208351879) (lf 3260685) (lf 950363986388828202) (lf 11208351879)) (node (lf 1368227) (lf 2064451) (lf 134151156957240) (lf 1368227)) (node (lf 1630279) (lf 1144019866924613660) (lf 1630279) (lf 1630279)) (node (lf 12986944728738600517712) (lf 9371954894725486215220) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 918813498284261508) (lf 3277117) (lf 122608700719172) (lf 918813498284261508)) (node (lf 95119232770189) (lf 5829855753602429288464) (lf 8781695110963702595632) (lf 95119232770189)) (node (lf 100344827939109294114947140) (lf 8855392005370522796062) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129453998121) (lf 1135039060378517568) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7674566190327676371080) (lf 3228021) (lf 8781442887394336833544) (lf 7674566190327676371080)) (node (lf 134702322458773) (lf 7822131139562495524888) (lf 134702322458773) (lf 134702322458773)) (node (lf 114912858284177) (lf 1144037459110920232) (lf 114912858284177) (lf 114912858284177)) (node (lf 13577312604388730732592) (lf 950352989259120652) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10330573028832560971784) (lf 13087522846) (lf 855771900063236116) (lf 10330573028832560971784)) (node (lf 173727132581916) (lf 900806791724777500) (lf 173727132581916) (lf 173727132581916)) (node (lf 1777753) (lf 113262180548666) (lf 1777753) (lf 1777753)) (node (lf 8523833403) (lf 122606553661476) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 1597573) (lf 14093884494345342271550) (lf 14161281132) (lf 1597573)) (node (lf 10671579275) (lf 131954482479144) (lf 7674728321559367811092) (lf 10671579275)) (node (lf 140200551866527) (lf 1409052) (lf 140200551866527) (lf 140200551866527)) (node (lf 1007699) (lf 113263388508236) (lf 1007699) (lf 1007699))) (node (node (lf 110510650499205) (lf 3522841) (lf 950373882396278832) (lf 110510650499205)) (node (lf 88859811120682653817520134) (lf 1008913531397734458) (lf 801730897383931940) (lf 88859811120682653817520134)) (node (lf 99135754527527676485861384) (lf 819741997224230942) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925351) (lf 9371873831031705026614) (lf 1925351) (lf 1925351))) (node (node (lf 113810124955787) (lf 3375437) (lf 720652915320127496) (lf 113810124955787)) (node (lf 132503030833297) (lf 98965710602256) (lf 127550597431352) (lf 132503030833297)) (node (lf 61028197556295) (lf 17046683688) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943787) (lf 1135039062526001248) (lf 16040943787) (lf 16040943787))) (node (node (lf 29139004497941) (lf 13087408144) (lf 6493893502061884063756) (lf 29139004497941)) (node (lf 855784546461073558) (lf 1080958478770372632) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1728707) (lf 954862088592457780) (lf 1728707) (lf 1728707)) (node (lf 16577880243) (lf 1098994316951322636) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1409392645) (lf 2072817) (lf 950367284521107492) (lf 1409392645)) (node (lf 88521357615247) (lf 12214362166) (lf 936839992696242214) (lf 88521357615247)) (node (lf 12953575585) (lf 819754091852234780) (lf 12953575585) (lf 12953575585)) (node (lf 1728667) (lf 139653010145376) (lf 1728667) (lf 1728667))) (node (node (lf 10403029131) (lf 3162407) (lf 116010422992946) (lf 10403029131)) (node (lf 57728185999399) (lf 1144021520621748288) (lf 936839987327336486) (lf 57728185999399)) (node (lf 8560262142083443769540) (lf 113260301500446) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7852630117) (lf 8855355991966666555450) (lf 7852630117) (lf 7852630117))) (node (node (lf 44531361882121) (lf 3440993) (lf 765699906710355976) (lf 44531361882121)) (node (lf 133603213615283) (lf 1135009370342899728) (lf 133603213615283) (lf 133603213615283)) (node (lf 8781650092016033906830) (lf 1080966172666970152) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13503521126143666995278) (lf 950356287525617672) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 954862087250813074) (lf 878307490654584856) (lf 7674701295563557027852) (lf 954862087250813074)) (node (lf 94298575369917379513745432) (lf 8264961083723387158552) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 9003002018649834406084) (lf 1080980470345105492) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443547861) (lf 950367283044712462) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 7231862348606289805445) (lf 3293443) (lf 1044951123167608870) (lf 7231862348606289805445)) (node (lf 123708011454617) (lf 13826023502) (lf 96767761547312) (lf 123708011454617)) (node (lf 112713432342661) (lf 900822184887795740) (lf 112713432342661) (lf 112713432342661)) (node (lf 16980353237) (lf 7527136372163099492404) (lf 16980353237) (lf 16980353237))) (node (node (lf 9887797105876965343236) (lf 3195187) (lf 950367286265937982) (lf 9887797105876965343236)) (node (lf 10994736881380117200906) (lf 1144030866671910996) (lf 936845484885475376) (lf 10994736881380117200906)) (node (lf 15772246155) (lf 1135009371282423838) (lf 15772246155) (lf 15772246155)) (node (lf 6912794663) (lf 8265060184905422045248) (lf 6912794663) (lf 6912794663))) (node (node (lf 114910844559503) (lf 3342701) (lf 7674593206973476683784) (lf 114910844559503)) (node (lf 7852171315) (lf 900803493189877784) (lf 7852171315) (lf 7852171315)) (node (lf 53331750395921) (lf 138552155930664) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856946257) (lf 122604674187272) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10671546515) (lf 112163272884252) (lf 801718802756026382) (lf 10671546515)) (node (lf 1126004372998078634) (lf 1135017067461279768) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2023641) (lf 105565330604086) (lf 2023641) (lf 2023641)) (node (lf 17114783975) (lf 950357387842568212) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 7305658333200028598407) (lf 3211535) (lf 950373881993625642) (lf 7305658333200028598407)) (node (lf 10773132748219717271556) (lf 819754099167117364) (lf 936856485370658884) (lf 10773132748219717271556)) (node (lf 13490512007) (lf 138551887462428) (lf 13490512007) (lf 13490512007)) (node (lf 1585320401457315920) (lf 7379535399074901999670) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 17043571204107) (lf 3350935) (lf 1044957723055947856) (lf 17043571204107)) (node (lf 792728653582860428) (lf 94567663894544) (lf 936846584397103154) (lf 792728653582860428)) (node (lf 100344827939109294114897932) (lf 1144052854421438494) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175145191) (lf 8855355999663247949896) (lf 16175145191) (lf 16175145191))) (node (node (lf 7674638256168252833928) (lf 3449251) (lf 882780298319167496) (lf 7674638256168252833928)) (node (lf 1098977826827436180) (lf 9371657641756916432920) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 132505178579145) (lf 12215222326) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194321) (lf 950357387305697292) (lf 16175194321) (lf 16175194321))) (node (node (lf 88520954912905) (lf 878307491057238046) (lf 1071944682177413140) (lf 88520954912905)) (node (lf 69823350956091) (lf 1008893184392282140) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510288969) (lf 16912957498) (lf 6510288969) (lf 6510288969)) (node (lf 16980599027) (lf 122606956314666) (lf 16980599027) (lf 16980599027))))) (node (node (node (node (lf 1597575) (lf 17114816703) (lf 134155385176180) (lf 1597575)) (node (lf 837756402512576650) (lf 139648916504616) (lf 8781695095570539806740) (lf 837756402512576650)) (node (lf 9371810785588751548574) (lf 12080021532) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 104576584825608356753915930) (lf 139651667968076) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 7379382255801213173892) (lf 3359007) (lf 116010288775216) (lf 7379382255801213173892)) (node (lf 126456052375714) (lf 138551552852026) (lf 1044925280483213348) (lf 126456052375714)) (node (lf 128107132035271) (lf 927828389891735582) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990891) (lf 1144052856032051254) (lf 1990891) (lf 1990891))) (node (node (lf 927820697673220230) (lf 3539279) (lf 7674476113383164837896) (lf 927820697673220230)) (node (lf 1080969475564863632) (lf 112159850332176) (lf 134148204101688) (lf 1080969475564863632)) (node (lf 100949364644900102929432590) (lf 138550545121320) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1639371844329750628) (lf 950336496316022792) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 46732801187861) (lf 1008913528579162128) (lf 747685508469276684) (lf 46732801187861)) (node (lf 1107989974220062870) (lf 102264782405656) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 48933972254741) (lf 1144013272942362676) (lf 48933972254741) (lf 48933972254741)) (node (lf 1675403390463279156) (lf 950349690858405902) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 4630683653) (lf 16980385985) (lf 1044957720103157796) (lf 4630683653)) (node (lf 8191075032088930599054) (lf 12482797626) (lf 792727003643379754) (lf 8191075032088930599054)) (node (lf 1614019) (lf 927840484519739420) (lf 1614019) (lf 1614019)) (node (lf 9224371956932425629850) (lf 6863008549512073887796) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 11476787339) (lf 3162411) (lf 116011630624824) (lf 11476787339)) (node (lf 57727649128485) (lf 1080973874818842696) (lf 1044926380263669798) (lf 57727649128485)) (node (lf 8560262142083443769480) (lf 16912728094) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7852564517) (lf 1135023666812846138) (lf 7852564517) (lf 7852564517))) (node (node (lf 10035389090457605750796) (lf 3539297) (lf 936836692550746120) (lf 10035389090457605750796)) (node (lf 6863008549520194945170) (lf 8855301925681393827856) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62127843434573) (lf 918839882200645672) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192058063) (lf 116007603994632) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1237015) (lf 1144021517937393688) (lf 720657313769357326) (lf 1237015)) (node (lf 4228341811) (lf 7379535382582227583000) (lf 4228341811) (lf 4228341811)) (node (lf 729159) (lf 1144037462198173792) (lf 729159) (lf 729159)) (node (lf 139104664461493) (lf 1044957718626762766) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1543626759) (lf 3547567) (lf 1071979318001647654) (lf 1543626759)) (node (lf 1008911880453079192) (lf 15033172035) (lf 855781796473192498) (lf 1008911880453079192)) (node (lf 117111747289221) (lf 1144016568389681180) (lf 117111747289221) (lf 117111747289221)) (node (lf 778319) (lf 8855301945472603127860) (lf 778319) (lf 778319))) (node (node (lf 95117487743115) (lf 3424567) (lf 116011228299326) (lf 95117487743115)) (node (lf 129204227498123) (lf 1144037463741677664) (lf 1098975073886732336) (lf 129204227498123)) (node (lf 42336231399437) (lf 7600923336363444011038) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257831) (lf 8855365002464456196160) (lf 15638257831) (lf 15638257831))) (node (node (lf 97317584773261) (lf 3375473) (lf 765686707202113544) (lf 97317584773261)) (node (lf 31339638464533) (lf 1008889885857382424) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843385361) (lf 1080977167783411752) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856716849) (lf 1004380791624548364) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12282159239) (lf 123158389325852) (lf 7674701296663068655630) (lf 12282159239)) (node (lf 9224227823600260169882) (lf 8855446045267516456984) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1728663) (lf 116560447045686) (lf 1728663) (lf 1728663)) (node (lf 2023657) (lf 950367283447365652) (lf 2023657) (lf 2023657)))) (node (node (node (lf 40134925950981) (lf 3440913) (lf 116009886122026) (lf 40134925950981)) (node (lf 10773348927598900822020) (lf 1080962877555081268) (lf 1071971071261786192) (lf 10773348927598900822020)) (node (lf 8486430125394151096454) (lf 138552155930652) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 876645) (lf 1135009372893036598) (lf 876645) (lf 876645))) (node (node (lf 43432789811215) (lf 3473729) (lf 1071979320820219984) (lf 43432789811215)) (node (lf 1450033) (lf 711647908646338576) (lf 1044932977333436466) (lf 1450033)) (node (lf 121510062301381) (lf 112161729380392) (lf 121510062301381) (lf 121510062301381)) (node (lf 132506789388489) (lf 1135030264822235208) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3422773267) (lf 3416479) (lf 1071931485487300616) (lf 3422773267)) (node (lf 31339772796967) (lf 864774695634141208) (lf 31339772796967) (lf 31339772796967)) (node (lf 132506252353737) (lf 13691617356) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175145137) (lf 950363984375562252) (lf 16175145137) (lf 16175145137))) (node (node (lf 7969714099905612644488) (lf 1008913529518686238) (lf 7674584206371291693076) (lf 7969714099905612644488)) (node (lf 34638576148511) (lf 98959536488476) (lf 34638576148511) (lf 34638576148511)) (node (lf 14564368585) (lf 113262583201856) (lf 14564368585) (lf 14564368585)) (node (lf 17114816747) (lf 122607493185586) (lf 17114816747) (lf 17114816747)))))) (node (node (node (node (node (lf 155655) (lf 16980599029) (lf 122608298491966) (lf 155655)) (node (lf 2080612379) (lf 138551552622622) (lf 792714905525813268) (lf 2080612379)) (node (lf 11732696719070832541726) (lf 112155286634524) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 15101272217) (lf 139650862661696) (lf 15101272217) (lf 15101272217))) (node (node (lf 79790579942186610048679940) (lf 3424531) (lf 950357389721616432) (lf 79790579942186610048679940)) (node (lf 1026915284114751620) (lf 918841538581725238) (lf 747687701855387684) (lf 1026915284114751620)) (node (lf 57730333745221) (lf 1144030862041055260) (lf 57730333745221) (lf 57730333745221)) (node (lf 942115) (lf 8265006136212335362102) (lf 942115) (lf 942115))) (node (node (lf 9961593089371192508422) (lf 3227973) (lf 1071984269629177960) (lf 9961593089371192508422)) (node (lf 1369129474381381648) (lf 918813493921382416) (lf 104460852903992) (lf 1369129474381381648)) (node (lf 8117504253868195217548) (lf 12482723880) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976939) (lf 8855446073854818779212) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013723795) (lf 3506559) (lf 936823496532164616) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 11543969816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8855446076609906966672) (lf 2064556) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8255348851) (lf 1004417075508805644) (lf 8255348851) (lf 8255348851)))) (node (node (node (lf 1597587) (lf 9408965512754617893054) (lf 1004399484933111844) (lf 1597587)) (node (lf 34636696838159) (lf 123156846370912) (lf 801730904363253796) (lf 34636696838159)) (node (lf 4362592313) (lf 13690830876) (lf 4362592313) (lf 4362592313)) (node (lf 1810587) (lf 139651802185806) (lf 1810587) (lf 1810587))) (node (node (lf 1138699) (lf 3522847) (lf 116010422566962) (lf 1138699)) (node (lf 31338833174565) (lf 954870336271843392) (lf 8781695104366632828964) (lf 31338833174565)) (node (lf 114912455598217) (lf 11544018974) (lf 114912455598217) (lf 114912455598217)) (node (lf 1597603) (lf 8265006138411358617658) (lf 1597603) (lf 1597603))) (node (node (lf 9346855575561) (lf 3424599) (lf 7674485120582419595272) (lf 9346855575561)) (node (lf 92487031319406406334308386) (lf 139647641436176) (lf 1071984262045859944) (lf 92487031319406406334308386)) (node (lf 113813078204559) (lf 138550679355432) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 116009215262728) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283283) (lf 89620398440472) (lf 936836692819181580) (lf 117110136283283)) (node (lf 35737953558569) (lf 16912678936) (lf 35737953558569) (lf 35737953558569)) (node (lf 102762089264516544363790356) (lf 1008906383632629814) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662549) (lf 1004396184921784334) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 13221568645) (lf 3162371) (lf 1004396186532397094) (lf 13221568645)) (node (lf 88521357598865) (lf 13087801408) (lf 1044928582776586282) (lf 88521357598865)) (node (lf 55531042086981) (lf 900819985864507420) (lf 55531042086981) (lf 55531042086981)) (node (lf 6241820749) (lf 9371765743541136310324) (lf 6241820749) (lf 6241820749))) (node (node (lf 1155085) (lf 3326251) (lf 127558314950712) (lf 1155085)) (node (lf 57728186064937) (lf 138552156643404) (lf 936842188229836842) (lf 57728186064937)) (node (lf 5167996939) (lf 7822239229252087496734) (lf 5167996939) (lf 5167996939)) (node (lf 16443547845) (lf 1144052856300486714) (lf 16443547845) (lf 16443547845))) (node (node (lf 97316511015053) (lf 3228009) (lf 6493992579054663139336) (lf 97316511015053)) (node (lf 1482805) (lf 1144052853481914384) (lf 1482805) (lf 1482805)) (node (lf 62128917192783) (lf 138551350525992) (lf 62128917192783) (lf 62128917192783)) (node (lf 1144046262788374758) (lf 936823494854443016) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 2080563219) (lf 548892) (lf 882793497424855054) (lf 2080563219)) (node (lf 8254873643) (lf 8855274908481676066840) (lf 8254873643) (lf 8254873643)) (node (lf 974919) (lf 113261777895476) (lf 974919) (lf 974919)) (node (lf 8523800631) (lf 122606285127700) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 11208302727) (lf 3178765) (lf 1004400584847409194) (lf 11208302727)) (node (lf 352291) (lf 16107724912) (lf 127554087092280) (lf 352291)) (node (lf 8412634141899923931268) (lf 1008911876090232860) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2089183) (lf 1135020367875260468) (lf 2089183) (lf 2089183))) (node (node (lf 112711552868493) (lf 3178813) (lf 950373883738456132) (lf 112711552868493)) (node (lf 1053944578863022218) (lf 1144046257687216240) (lf 936845486764720176) (lf 1053944578863022218)) (node (lf 59929625468997) (lf 1135019266887221278) (lf 59929625468997) (lf 59929625468997)) (node (lf 15503777959) (lf 8855446067257749012544) (lf 15503777959) (lf 15503777959))) (node (node (lf 114910844559497) (lf 3506545) (lf 7674638242969750470664) (lf 114910844559497)) (node (lf 99517816152213) (lf 6715326495137909162008) (lf 99517816152213) (lf 99517816152213)) (node (lf 114912858316945) (lf 1144030862041055272) (lf 114912858316945) (lf 114912858316945)) (node (lf 13577312605488510992464) (lf 1004392886252634124) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10330573011789929414664) (lf 86864103235614) (lf 792721505279934484) (lf 10330573011789929414664)) (node (lf 1423172670513905692) (lf 1144052854018785304) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 1630359) (lf 105565599039546) (lf 1630359) (lf 1630359)) (node (lf 2056315) (lf 1071972719723921428) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1138821) (lf 14093884496544902529118) (lf 122609506451536) (lf 1138821)) (node (lf 2080595987) (lf 107214597963816) (lf 936830091722686484) (lf 2080595987)) (node (lf 140200686117023) (lf 131948911853596) (lf 140200686117023) (lf 140200686117023)) (node (lf 761931) (lf 123158724870216) (lf 761931) (lf 761931))) (node (node (lf 110510650499207) (lf 3375385) (lf 1004407182319927344) (lf 110510650499207)) (node (lf 10846928731713944436742) (lf 1144021519950659638) (lf 792723698129174564) (lf 10846928731713944436742)) (node (lf 99135164195684672269221896) (lf 139654889193500) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990885) (lf 9371846809433940754486) (lf 1990885) (lf 1990885))) (node (node (lf 87420906365063) (lf 3408201) (lf 134154579509356) (lf 87420906365063)) (node (lf 11216124835161333628944) (lf 138548129103888) (lf 1044949469739221048) (lf 11216124835161333628944)) (node (lf 990906280989720716) (lf 15033172008) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 7449960491) (lf 1135030265224888398) (lf 7449960491) (lf 7449960491))) (node (node (lf 15944596496403) (lf 79167521841168) (lf 8781695088973470040072) (lf 15944596496403)) (node (lf 135802505322675) (lf 918828892184739864) (lf 135802505322675) (lf 135802505322675)) (node (lf 696403) (lf 864790096044884020) (lf 696403) (lf 696403)) (node (lf 16846332147) (lf 122604942622732) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 1409359877) (lf 2089201) (lf 122606552809508) (lf 1409359877)) (node (lf 10551960982613777367054) (lf 13087703092) (lf 1098968479770247204) (lf 10551960982613777367054)) (node (lf 1441187619047669808) (lf 16107044892) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1826971) (lf 139652204838996) (lf 1826971) (lf 1826971))) (node (node (lf 2885804043) (lf 3260709) (lf 950373882530496562) (lf 2885804043)) (node (lf 26940786663433) (lf 1080971125838446656) (lf 8560081975002093977638) (lf 26940786663433)) (node (lf 128107668971721) (lf 105563719991326) (lf 128107668971721) (lf 128107668971721)) (node (lf 7852597349) (lf 1135017069742981178) (lf 7852597349) (lf 7852597349))) (node (node (lf 44531361898505) (lf 3318163) (lf 8781316786604770230280) (lf 44531361898505)) (node (lf 100617462112403) (lf 7084387473004291375120) (lf 100617462112403) (lf 100617462112403)) (node (lf 8191291231262545068174) (lf 927843783054671912) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826572574799) (lf 950350789967396872) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117110136283269) (lf 10201096216) (lf 882782497342423052) (lf 117110136283269)) (node (lf 35737953542169) (lf 1135006072344838168) (lf 35737953542169) (lf 35737953542169)) (node (lf 134705007206597) (lf 954875282731991116) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980549861) (lf 116008006647822) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 11074183301) (lf 3227907) (lf 122606687027238) (lf 11074183301)) (node (lf 123705863954577) (lf 13691543628) (lf 882802294725836848) (lf 123705863954577)) (node (lf 97926681115943859833552900) (lf 138550679355420) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101305037) (lf 1135009372758818868) (lf 15101305037) (lf 15101305037))) (node (node (lf 42333143932933) (lf 3260721) (lf 130856849883192) (lf 42333143932933)) (node (lf 1342104577679573002) (lf 1008922877850550356) (lf 8781451916583824146480) (lf 1342104577679573002)) (node (lf 13758980235) (lf 7379535385880762466334) (lf 13758980235) (lf 13758980235)) (node (lf 7449944167) (lf 8265042170506912530496) (lf 7449944167) (lf 7449944167))) (node (node (lf 114908697059465) (lf 3244397) (lf 8781388844198808289288) (lf 114908697059465)) (node (lf 64325255864371) (lf 810731499300290584) (lf 64325255864371) (lf 64325255864371)) (node (lf 62127843418185) (lf 138551887462440) (lf 62127843418185) (lf 62127843418185)) (node (lf 1144045712696983758) (lf 1044951121154342920) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10671562903) (lf 107214597963804) (lf 7674611224670521081870) (lf 10671562903)) (node (lf 102816351084699) (lf 7822284261949826400280) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777875) (lf 16912908340) (lf 1777875) (lf 1777875)) (node (lf 2023607) (lf 1004396185324437524) (lf 2023607) (lf 2023607)))) (node (node (node (lf 13355835527) (lf 3293453) (lf 1004407181917274154) (lf 13355835527)) (node (lf 1400995) (lf 2064579) (lf 936853186835775550) (lf 1400995)) (node (lf 5302198343) (lf 927851479636181020) (lf 5302198343) (lf 5302198343)) (node (lf 12986944728738600517712) (lf 1135039059573211188) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7527046280383705464964) (lf 3309885) (lf 1071972722945146948) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 6862873421732043227152) (lf 9003056039848619868208) (lf 97318390243469)) (node (lf 100344237589254090412032012) (lf 9371900839435329765406) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13282160193960349040680) (lf 1144052856703139904) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 7674638247921714299016) (lf 3277173) (lf 801715504221143048) (lf 7674638247921714299016)) (node (lf 99517749035156) (lf 8264852997332330070040) (lf 99517749035156) (lf 99517749035156)) (node (lf 123709085573265) (lf 138554572144680) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194345) (lf 1004396184787566604) (lf 16175194345) (lf 16175194345))) (node (node (lf 88520954929301) (lf 878300893987373086) (lf 936836693356052500) (lf 88520954929301)) (node (lf 1564735) (lf 918821190502694940) (lf 1564735) (lf 1564735)) (node (lf 6510288981) (lf 116560715481146) (lf 6510288981) (lf 6510288981)) (node (lf 8255266875) (lf 116009618112550) (lf 8255266875) (lf 8255266875))))) (node (node (node (node (lf 1138823) (lf 115457101795695841518534718) (lf 14966587500) (lf 1138823)) (node (lf 12550660251) (lf 16911761443) (lf 8781532965983954173972) (lf 12550660251)) (node (lf 140200551833759) (lf 112161729380380) (lf 140200551833759) (lf 140200551833759)) (node (lf 1007691) (lf 116561923440716) (lf 1007691) (lf 1007691))) (node (node (lf 110511187370117) (lf 3375389) (lf 1004417077924724784) (lf 110511187370117)) (node (lf 10847144912192639614982) (lf 138550947823651) (lf 8781451909986754379812) (lf 10847144912192639614982)) (node (lf 114912455614661) (lf 837756396002148382) (lf 114912455614661) (lf 114912455614661)) (node (lf 1990887) (lf 1135023666544410678) (lf 1990887) (lf 1990887))) (node (node (lf 113810124955783) (lf 3391821) (lf 6493884492663606050824) (lf 113810124955783)) (node (lf 132504104607889) (lf 100065222246416) (lf 1071984262045827128) (lf 132504104607889)) (node (lf 100949364644900102929465414) (lf 864790088797028392) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846250155) (lf 1144052858850623584) (lf 16846250155) (lf 16846250155))) (node (node (lf 46731190542357) (lf 878301992559493136) (lf 7010402336126691033100) (lf 46731190542357)) (node (lf 1107989974220161190) (lf 1144008873553674264) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1990867) (lf 1008905284121002036) (lf 1990867) (lf 1990867)) (node (lf 16846315699) (lf 950340894765252622) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 2483134469) (lf 2072801) (lf 950373881590972452) (lf 2483134469)) (node (lf 105014166282395) (lf 13087719478) (lf 1044926383753330726) (lf 105014166282395)) (node (lf 12953460897) (lf 837768490630152220) (lf 12953460897) (lf 12953460897)) (node (lf 2056395) (lf 16913399920) (lf 2056395) (lf 2056395))) (node (node (lf 11476770955) (lf 3211559) (lf 1071972721737187378) (lf 11476770955)) (node (lf 57727112241161) (lf 918844288233209928) (lf 1044926379994841126) (lf 57727112241161)) (node (lf 7969930299079227113608) (lf 116558836432926) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315693637) (lf 1135019268766269498) (lf 7315693637) (lf 7315693637))) (node (node (lf 44533509398541) (lf 3473761) (lf 792721504474628104) (lf 44533509398541)) (node (lf 102816619585683) (lf 7379562399781945344016) (lf 102816619585683) (lf 102816619585683)) (node (lf 1712209) (lf 138550947823656) (lf 1712209) (lf 1712209)) (node (lf 140203907735787) (lf 1004399483054063624) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7822230218758660702340) (lf 900827138058944536) (lf 7674728317161321299980) (lf 7822230218758660702340)) (node (lf 11511056563710617616424) (lf 1135007171856482328) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 8117540287063797563540) (lf 138552693588052) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443547829) (lf 950373880114577422) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1105927) (lf 3326211) (lf 116009617686566) (lf 1105927)) (node (lf 123708011454609) (lf 14228676692) (lf 1071953479075741744) (lf 123708011454609)) (node (lf 125908377215173) (lf 918836583665713180) (lf 125908377215173) (lf 125908377215173)) (node (lf 16980353229) (lf 7600923348458071916596) (lf 16980353229) (lf 16980353229))) (node (node (lf 9887797112474236461066) (lf 3227955) (lf 1004417078864248894) (lf 9887797112474236461066)) (node (lf 10994736881380117200906) (lf 1080987068958376032) (lf 1044931877552980016) (lf 10994736881380117200906)) (node (lf 8634004080183119200394) (lf 9371783745845017919518) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040927463) (lf 1135019269168922688) (lf 16040927463) (lf 16040927463))) (node (node (lf 88520417976457) (lf 3162479) (lf 8560036922513145774088) (lf 88520417976457)) (node (lf 3825639461) (lf 918817891967795224) (lf 3825639461) (lf 3825639461)) (node (lf 62127843418129) (lf 1144026463994478632) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856946225) (lf 1071979315988381704) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12282159251) (lf 116559171977244) (lf 882783596854050830) (lf 12282159251)) (node (lf 1126004372998078618) (lf 1135019266484568088) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1777815) (lf 109963377180726) (lf 1777815) (lf 1777815)) (node (lf 17114783927) (lf 116008409301012) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1122313) (lf 3244303) (lf 1004417077522071594) (lf 1122313)) (node (lf 10773348927599102173218) (lf 837768497676632116) (lf 1044942876427747396) (lf 10773348927599102173218)) (node (lf 15503843527) (lf 1144024264971190300) (lf 15503843527) (lf 15503843527)) (node (lf 15101206689) (lf 7527109351664846848054) (lf 15101206689) (lf 15101206689))) (node (node (lf 43431850270731) (lf 3375425) (lf 116012436258896) (lf 43431850270731)) (node (lf 96768634470540) (lf 9663905808) (lf 1044932977064607794) (lf 96768634470540)) (node (lf 114912724082885) (lf 1409064) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789404873) (lf 8265069196502723313736) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1204243) (lf 3187075) (lf 936823494652919816) (lf 1204243)) (node (lf 134152566636692) (lf 10200875032) (lf 134152566636692) (lf 134152566636692)) (node (lf 114912724066449) (lf 12483657786) (lf 114912724066449) (lf 114912724066449)) (node (lf 16175194289) (lf 1004400582834143244) (lf 16175194289) (lf 16175194289))) (node (node (lf 119307817394325) (lf 900827138461597726) (lf 1098966279941685268) (lf 119307817394325)) (node (lf 35738356211743) (lf 1080950779503951900) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510288921) (lf 139650460008506) (lf 6510288921) (lf 6510288921)) (node (lf 16980599019) (lf 116010289201200) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 1204363) (lf 17114783983) (lf 950350791846445092) (lf 1204363)) (node (lf 1946378261) (lf 139651063988264) (lf 9003056024455457079316) (lf 1946378261)) (node (lf 1144019871287689374) (lf 12214255644) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1827037) (lf 116562057658446) (lf 1827037) (lf 1827037))) (node (node (lf 900799099506311300) (lf 3408159) (lf 122607358541872) (lf 900799099506311300)) (node (lf 126455045701766) (lf 900825489529700416) (lf 1071946878650089508) (lf 126455045701766)) (node (lf 114912455614601) (lf 954849988058611742) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925315) (lf 7379562422871689527354) (lf 1925315) (lf 1925315))) (node (node (lf 927828394321764490) (lf 3375445) (lf 720654014831771656) (lf 927828394321764490)) (node (lf 131954281685136) (lf 116557896908816) (lf 8560226103384309628990) (lf 131954281685136)) (node (lf 100949364644899552838074382) (lf 837769590141796392) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13429734148749317144652) (lf 1004379691844468744) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 83417800140907063963435012) (lf 1080971122617221136) (lf 792721504743063564) (lf 83417800140907063963435012)) (node (lf 9076653868811560468630) (lf 105563317338136) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51132995510293) (lf 900819992575541302) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724904574675183108148) (lf 1004392886386851854) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 4630814725) (lf 1974497) (lf 116009483468836) (lf 4630814725)) (node (lf 8191210140627843104918) (lf 13087752250) (lf 801734202898137130) (lf 8191210140627843104918)) (node (lf 1630403) (lf 138550545121308) (lf 1630403) (lf 1630403)) (node (lf 1810525) (lf 7084369478396991160372) (lf 1810525) (lf 1810525))) (node (node (lf 13624270987) (lf 3195179) (lf 122608700391480) (lf 13624270987)) (node (lf 31338833158153) (lf 138551888207944) (lf 8781695105466144456742) (lf 31338833158153)) (node (lf 8560262142083443753096) (lf 139648580960286) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 6778560549) (lf 9371900854828492554298) (lf 6778560549) (lf 6778560549))) (node (node (lf 10035389090457605750792) (lf 3162467) (lf 1044923083607834632) (lf 10035389090457605750792)) (node (lf 8929061901273753084066) (lf 1135012668877832208) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 44535523155985) (lf 927847081589604392) (lf 44535523155985) (lf 44535523155985)) (node (lf 140203907735759) (lf 122604673761288) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1677910035) (lf 107212987154460) (lf 747685508603494414) (lf 1677910035)) (node (lf 4228341803) (lf 7527109335172172431384) (lf 4228341803) (lf 4228341803)) (node (lf 974937) (lf 100067638165556) (lf 974937) (lf 974937)) (node (lf 139104664330421) (lf 122605076840462) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 2617368583) (lf 3383707) (lf 1098994318696153126) (lf 2617368583)) (node (lf 1008911880453079184) (lf 15033983072) (lf 1098976176351641650) (lf 1008911880453079184)) (node (lf 125907840311429) (lf 900825483422728220) (lf 125907840311429) (lf 125907840311429)) (node (lf 1040479) (lf 1135012671293751348) (lf 1040479) (lf 1040479))) (node (node (lf 112709673787531) (lf 3506487) (lf 1071972722542493758) (lf 112709673787531)) (node (lf 837764100167843978) (lf 138554572144675) (lf 7674701315354766327856) (lf 837764100167843978)) (node (lf 59928551710733) (lf 7822284265248361283614) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577847527) (lf 8265096213702441074752) (lf 16577847527) (lf 16577847527))) (node (node (lf 114909770817677) (lf 3408241) (lf 7674611221371986198536) (lf 114909770817677)) (node (lf 64325255864357) (lf 138548665876504) (lf 64325255864357) (lf 64325255864357)) (node (lf 62128917192721) (lf 138552290164776) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722695761) (lf 950340894631034892) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 6715326495144419672198) (lf 131954482479132) (lf 8560226076996030562318) (lf 6715326495144419672198)) (node (lf 4362559541) (lf 1135030261601009688) (lf 4362559541) (lf 4362559541)) (node (lf 1827015) (lf 123157516910646) (lf 1827015) (lf 1827015)) (node (lf 2007273) (lf 950373880517230612) (lf 2007273) (lf 2007273)))) (node (node (node (lf 22541666230281) (lf 3457297) (lf 122606955888682) (lf 22541666230281)) (node (lf 99517413499013) (lf 1144013272338382900) (lf 127554087125096) (lf 99517413499013)) (node (lf 1646665) (lf 954876376337989660) (lf 1646665) (lf 1646665)) (node (lf 942181) (lf 9371783759039157452854) (lf 942181) (lf 942181))) (node (node (lf 43432789794827) (lf 3506497) (lf 1098994321514725456) (lf 43432789794827)) (node (lf 35737416572945) (lf 86871082516496) (lf 8781695112063214223410) (lf 35737416572945)) (node (lf 114912724033677) (lf 131952938975272) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638241481) (lf 1144052857240010824) (lf 15638241481) (lf 15638241481))) (node (node (lf 82814444134824463330082835) (lf 3359103) (lf 1098953083654176776) (lf 82814444134824463330082835)) (node (lf 65424767508531) (lf 954846689523728408) (lf 65424767508531) (lf 65424767508531)) (node (lf 123709085524113) (lf 13825835086) (lf 123709085524113) (lf 123709085524113)) (node (lf 132506789224625) (lf 1004407179904008204) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 972865490711134356) (lf 1080971123556745246) (lf 8560027921910960783380) (lf 972865490711134356)) (node (lf 69823216705591) (lf 100059182333980) (lf 69823216705591) (lf 69823216705591)) (node (lf 1777877) (lf 116561118134336) (lf 1777877) (lf 1777877)) (node (lf 17114816699) (lf 14161281080) (lf 17114816699) (lf 17114816699)))))))
set_option maxRecDepth 524288 in
private def p37257 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c3cf93cf108d4f361bc82e5225a1b248c5939507064e8436284b9278e1aac9d193c123020e2c9e853af84d64f2c143868b0d1a4eba9d1d3a3272a09ac133826922be45c49e582870d161a3414e832d05c14f2e006800f053e1a5417153a3a72a4e848c1826b050a4e8c14153c1a72a0e0c13593c1001e005c143868b053d4f0617293952742460c9e0918b2796012c9e653d1a2e21e249df879f11a64f3e4bb8968a79b44b42d186bb007a10ec3d1896f10a62424227913d09b2057407653cb85ca4e549d0850ea78723ac428896d0f454f06172912d272a45dc13586c9050e0a140258369223a45c41108179077a0dec213832511a6212447383e6a77f05e41924383a72a0b948968383223a4ed61108c1487074e541c1918b1b6f1b24240c26b090136ce11080ab07ce0b3c6bec8d511cd1abe135828689cf14242748d7c8903012c1434383a2aa0b949ca826b277e0e0c8c286c527424ed21c2c8d510cd0e0e8bb86af05ca44b415a86d127861bcc23f93c70f4625bc4298909070a0e0c3cd93cb090e12048c14487887a014c365846689030b94896847f278e4e54357879b1e963d1c7a4843b088600f42438481089e1734492885f12624f048c384e70cda36dc41b8db2a7970b9489684d92796460c21d803d089d4f2e1728f49087a014c36584690ca64f262ff85b8a78f166c2d19183278b10f402986cb08d14f0e35782e5225a2514426894d12d61e8c3ce859b0b461a148c1843d00a61b2c23584d90e46461a9dfd3bf22a94f062ff85baa77f0b94896939522ee4e848c186bb0b464efc8c287a3056a1b444b5884d11c225141db86ef084a1d4418d53bf85ca4e549d0826b0d8a4ed6143804b0a1f447489682210a1d23564bb88bc8a1f460c8c3850909d2305a172c2e5230d12fe4bc88d485cb013c9ca917704d6143c88e93b5068e0d9c1b69171231609a43c486b5050e1a2c34686c5230a1e744b48849116a234c25f9155277e0c9c1dd83c322be02dc17253bf86f20a7225fc269056a0df425f53b5809e4e5467ec26b0505143e287915f009e4e549d08cfc897f12fc003832899fb031c9ca826b230614242748287272a45dc135868b0d1a1b148c28cfd056a45549d7c29f274f005c171450f81564ebc063804f272a45dc135828b0d961b248c1918b09d24e9a284c50f0c4614229d3c35b1b37366c6c986570a1d4e5613582ef05d2461c88e915f274e4e548c186cb276a0a229dec4cf0a154ede11d8258a76b4e548c186cb230e0bbc88e82e922be4e9c0558709068e4ebc89693b122e20da48c586b5231644b401a822101561c241338f4b1e8e3d249da8849117a0b541e383c5276e4eee39180d92773254c437c92f10dd4ede110843d09b213ac26f846708d618742fe89290b72217c32a864d126219cc64453b5806a088421e886712d2036426c846b2767166c3d153b1806a088421e80ab04ce0f0c0bc82d5117a2124433888901b2068426c859b08d54ebe1a3870904ce0d9c1b6917123160f0c35a878905aa22f442489690f394e56177911d05d2457c05591870e12099c35b84e9272a4ebc8b883c305aa22f4424894b0e454ebe01c843b06ce0da4896918b0442168c06c844f275b21ac9d5c973120d4e56177911d0072461c27486b708760ba48af93a701561c24133826b05121a3c364918b0e46252c4a7884910a222f448382d5089e0eec1e185a322e24e5489653a9917a0b4a9d3c0ab0e12099c13580110056014c13f804f230644b421d86b709d2088406c886710d6212442888bd120e0b5422783bb0786168c8b8918b274b1e441a153a3809e44b4025911d0056003c21d826b0d1a1aac3649187231613a42d1844f120e214443582e322be02ac11080d8a74309ac02986cb050d4e7e18e939d886244f29cdc94f273325cc45653978d7200ec13e5395830a0d0a4a0c85112821a229c9c0bd27231c54171538f8c9a17ec33c538d84ce017c149538b93022272090c5cd114225d4493411f823e005c09051ff86c60d948ff5389818618f29c3c0bb270b02fc31e53838f020c7a9c0c6630b2617ec2f5537f85620a948a653598cca4d62254c4a9093217aa9bec7150e91424e84990910bd53df67be8f7f0bd54dee1e483450d3a0b9a9bcc667084240ca9bbd36f0e89200e40188010d514dd69a3824526e7085401444bf8da20a5225cc4bf0ba612e29b8c43d0b661b1c235536f8e261c4431e536d8c1608029b5c60b04054da6499936792fa2482491c2150189226e491897511354d9632282230cde4d8e44c897d12654d8626184eea6bf134c29a48198cce17ac40c863c904b199c2f588250c794d760d682008b8b172c2e28810a6b7199423884cb0ac214ba2b4c6630ad24d662388532a6af1fe44055355899614129a9d15122c60ad48b4474d8e2a0b9a3a5c74d0d2a1d2a9a8c89d1302223a9a7c7d7083d4d363068202a697198410887ed045a0f564088205914a24ec4c341fb840a175c0fd43d387aa18ec1e953498e121c729a3c1d5042609129a2c3050aae033409e53438cc2081c99e5341842e08fa99fc43b0ab2154c225533d87ee4ce299dc65b0bde19043385339839608aa99bd189230e1d5c8b353358cb6157c2fb8674a667190c32d8555266317dc33640b5816a02e431e532f84ce0efc168532d830a0d02995c26304f1) (ReplayFast.packedGroup 6 0x242e497890aa82b4f74454541384423062a08c2ab22a9503e05b82dea81b0efc16882cf0d02001414b45038a0618f2a05c7090e45502636c86a8a7eb1d4c9fa540788ea00a2a02c0ab01b1500e21d85a308995006406841aa7ff09c434a869d27fb0a8c00c8344a65f46248c0870f265d4fee45593e506114fe61388017003e0a8c34b8344a7ef098c35e836304ed4fd6383871ca7e702a409480d0a7e322f445a82d1059e1a040028292a7df17f42f553ed80a216cc0dc53eb89521c0a9f3c6b9230d4f8e38486b90e390a8603982a0a6e31b9c2f5497180a24dc242cc85912e14f663b08308928f25cc4a353d58436086401453d384ce0efc2148db2a79f015c01453c384ce22d445e8293000a0b4a9d4c42d0611211e423800aa74704a41834cff84320f5a67dc6d70ede4f3a4b6c26506fa0c9a425c84b001525ae11d913c91a71d6c37748958e2e18f242fc973129d217621d86bb0b46113a429c5fd0b7121464bb88d2909b07ac42e88948b4318dc285450f89b2143a1e2c3e9078a234a058c0b122ed143e2cd85a309cf11ac8c142e5887a11aa142c0730bd502c62d093db00a610f41729167085a0a148c591870a1e33fc35a80b1223a4f54273915f10a61364235859b10be0d9c8b887890f4225ac4b6884d10a2232c47583e907da0ef40669181060e0c341638751266e461438a86d7279d217e2cd918b0d6a44b411093c307d9214e2d093db05ca459c21682852316461c35a80b1223a4f5442f917106ce44b411083ed11d623b4428885312da254439186850f39217e2d082e522ce10b4142918b230e143c67f86b527aa0c843c4885f129e21444b6879c90bf10f4142918b230e1ad4172916704d63d2439187250e0a1d443b09337230a1b5c35487c90f321fec3a345a185ca459c21682852316461c2878cff0d6a02c488e93d504d6460c21d803909d21684896804f05120d9c8b8878919f6112c23f885f10a6254439287510ec24cdc8c28dc58dae1c0a42fd183016244748c3828523161ad41729167085a143c67f93d50b4244b4135804f05120d9c8b8878910bd33ee142918b230e1ad49ea890910a6217e4b7879c90b72424424c95912dd1686274803908761ad411085a307da113c9d588ea8a1f02c49d08cfb009e143a273c0b105ca0b3417b93a109cd02c61729167085a4f54135804b19f60bb48af826719fe0a24058912d06ce45c41e193a3078f35f41f443c592ee239a058c2e522ce10b40258cfb050a462c8c38cff0d6a0bb48af870904ce031c7a58f471b8a166c2d185a1230610f423584d901ce1c8c4a58849117a4e8c16983bf078a0f1c05880af23021874893913d125224ac11d885f10b621ec44f813b045a2bfa6e2c2e522ce10b40258cfb05da457c6e282c7055a46148aa86dd050a462c8c386b50e12099c9ea826b0f4625a442488bd05a602bc9f491269b8b0a148c591870d6a1c24133804b27aa0b948b387a312d225ac4b68849109a214445e88cb129e0b4c1838723014e049426c80ec9a2f1c741848d01a7ca253267fd18727aa0b948b386c5050246143b082c71a36345c41d8d1c99f70b948b3842d04d60a1c3629185230e1d841638cff19f620ec68048e98606342233fc70904ce4ea2142c67f05ca0a1417693d9223a4f4c6e293d505ca459c1b68369225a45dc8b88221006a10b4134817907ce239c47488eb1092213442888d31196222c9df83090756067a9e9c3bb05ca19fc14293d905da459c13593e7017a1d3417391890d2a4fa48aa82650da637141b4917722e210b415693e327a5371688e918727aa4f6c8c1850909d237129f4c06d053d4f9e88e93d505ca459c893816f025202a458a836d225a45dc1108035085a0344186886990d24f964bc88caa7c70de41be915527bf0a6c14e80170d2a0b9a9e5c6dd23090a1633f86c927aa0b948b3826b050a0a1c1b68369001e012c896917722e24474110842d04d24f7c1f388e710924f2c469915506fa4efa9efc26b07760b7a33fc6c927aa0b948b3826b22be099c33f8285050e0db41b4804b225a45dc8b8911d085a0f0c6d9467fa2be099c36493d505ca459c135918727b21c2417b93df00964e8c14488bd11820db41b4884910a244b48bb91711192252c46b8179085a0c349df832b061204941bc837d0cfe0b1c8aa871f230a136436e80ed27c3005c15053dfa2be1b24172826b07860bdc8b8804b06d20a229d4c0ab09d21c7c4a588492751255642c8954a7a74f4c18453dd92ee22d29edc26b00a61b2c14453d5a7aa462c1ad9176a7ab0d1c13586c90512013c9ea912ca7b3461c8b3876127af1f7c8c253d586b245da273d183223a139c8c353d3919a0a4445cc85111714f4638482d0a79f208c3a353cd916a25dc46453c78d5200a414c86a900521f640ee839ca783007c16c8342a7470b441c1c709230d0b968bb82e5225a0d641c15395916e1e7e4bc88be87074e541358383275e457c9e091810f3e0a1c006829b071645c41e1939507064ebc8af93c1230209ac3cf8287001a0a7c37191890e1e0a6c1c5917100964474055837927460b9489693bf11ae214446082d4a7830e0c9d193c08f3f0b9489686c923164e541c193a10d8a12e49e386ab0d164ebc8af93a3230600f421d826b053a0a7c02b806d224e02bc9e683bf23020e2c8b881790f12)) (q (ReplayFast.packedGroup 6 0x2c48a5826305be0b8400f80bd0d3a0d149bd912706f2455402f828e863b143c9f388ad12e6253c4b584e70866143c9f388a912ee22f4058914b0342098c18e913d02a2449ca0d93cb22aa46241c593ff10461b8c3a3496b8162452c3a893e3230d03be13881a101de503c8af91870a1e03bc1af93e7115225dc45e80b12296098c384896b014e0b4a4b5c1a112de139c4b587090a1e03bc1af93e7115225dc45e80b12296098c9db496f8e1202c48a586b90a1e03bc1af93e7115a25cc4a784d90e4503be28784e7034245dc058914b04c60eec1e4915f06ae4f9c45488ad12ee25cc45e894f230e1ae438482d5014e02bc893814701de136438f8751273d25ae07791268a1f139c8bb80b122960a9c1609155078e4612077c14712d603ba273c4e70a1d257e30485ea8f43363c6c583a719f1143e8c081a122ee109c6bc44eb8dc61c549d382a2872309c43ca839127f9139e21b913c88d71f2c3f2435fa2ee02c48a5835d06be44b426f918a878f09c41c586dd053906860d0917704e202c48a582631e923d341ab83c722be0bac8c3911d0d7200dc13e88ad12e6253c475846b23121c1c9fa8723230a13642749183087a1b0c28783bb12be0fb4110913d225a061402881ef09ce1e840d684ea92bf45dc7a48f4d084a109c8c087dd0f42073c1c684188f431b0c21e84a908c6119c30080510401143e058914b078e457c8c386b908d64624131917706ae0bac88e803704fa22b44b9894f27ea4614383872309d2460c361843d09b223ac0d082711e923d34a0c83e9225a109c0c28051230244f42738467079207bc0d684a909d71e541a144df84e24f0a235c3c722be461c175911d0342078417e846b0162452c131917706ae1ae401b827d115a25cc475894f115625e4470871d0e4613ac26f87510e4e45dc058914b06ae3d2c7a38f4d0a1e460421383ed07d208341e0861d125625f44af876b05820ee2235c3c722be1c548bb80b12296098c1ab91870d720bac88e803704fa22bc4ac896f1e9a1a143bb850f2302109c235879d231511ae1e3915f230e0bac88e91770162452c13183570d7200dc13e88ad12e623ac235450f8e2a09c41e4882305ce1d1c3a580bd01861b84297446b8f2245dc058914b06ae09c41f683e904420eec89682e706d64f021e3c3c722aa45dc058914b06ae0a9c9f388a912ee22f4a06941b224e098c23582d3276602ac8c487a1223911ae058914b04c645dc153835727ce22a44bb93f1077622d4a0686810e1e0a448c4837910464e7420d43c7a2ee02c48a5835704e2098c23582c1230a1b74a0f850f224e460405783c688d745dc058914b06ae06840f093e7115222ac4bb8979117a238423582d784e202c48a58263265e0a7400c806d0d2e1b8c1a2912723120eec057870f05ad4f2e38793b688d745dc058914b06ae0de41c583b5084e46020d0c1a122be11ac8aa941d00da4cbe9e591770162452c1ab93e7115225dc45e8271053e0a6c371838b265d507e36e93e8a79745dc13880b122960b049e5829ea83b449c0d0915f015e11ac8aa91770162452c1318357283a507c9f388a912ee22f4169870f23121b8c28753e78162452c13193e6a83f02c48a5826323020efc16788c112e622b49f3541da2ee02c48a5835708d645540d0915f04c60b048c286dd0a1e46041e3c427077e0f1c167446b8342457c8bb80b122960a9ca06846b224e0d5ca0dc05f04c6506c149867b0d0209dca0b93b6a837098c45a88b712ee25e445488bf04ee19f49db540d8162452c153826323020e041ab940d12ee22a49f3d3e704ed4f866828d03065a341a235d39d08d644f29ebc06b0bd523b64ac88eca78706141b593a4a76f02bc16953b38da64f0a3d0c1470b571ddc219831e8a1f09c41c5829c88d705449db42dd8c9a16e20d0d17704e202c48a5826305d6461c88e83570d7200dc13e88ad115e25cc4ac894f111a506c9d9912d044211ac16e8345067e007c008802702ee0ddc173874d03421a3438291890b36139c38f875327ad139e26c84e909cd11ae11080b12296098c35c803722ee0d5c13e88af12b225bc456897310d609c4347869d0d461e143c882e72316003c05387a10a1e036216ec37905d6447489682210162452c13191870d7200dc8bb835704fa22b44b9886b115225dc45a827127c2003c01180a705ba4f0406c837709b213a48c186c708d6119c35485ab0d9a11cc25e86dd284245529f0c2eb223a44b4110918704e20b9c3a6868d0d3e1c148c480b12296098c35c803722ee0d5c13e88af12b225bc456897311d6253c7a48f4d07da1c8c9fa842709b213a48c2918123060e341c784a908c6166c3ef87a323154ece8bb80b12296098c8c386b905d6447401b835704fa506c4568973129e09c4a0e836b2316507c9d9537b84e20e2c1a2937b0d2e4f829d9c1850162452c13186b9006e45dc1ab827d115e25644b793b30365508613182a70521507e058914b0d72003c028918309d21c8c38282e6a83b06148c382eb223a506c058914b04c61ae401b917706ae09f4457895912de09c41a193a50d3a1e148c587a10b3606dc00782e6a83702c48a582630d7200dc8bb835704fa22b44b988eb07760f248c0842707d15066175911d04420faaa06c8b5117a5032227c43b09d2113a4b5c00d12d60462a0bc8d51151) (q (ReplayFast.packedGroup 6 0x24e63d89440915b24e445687f9042e51f41eb48ad9272360c67b8d85115a19a445e824719ee0c646ba83f916260bfc96849399272360aa2bc8f7085d514e2f994569273104410b8cf7127236161d38d749b03164c32a9452970f073c3348247047a080c0ff810b28fd24e649c88ad9aea197c5c381c507ca50e46b9818d032e1ecc4568d80927319141f78cf71b0a520c11d89389aff4d646cf49398cbe35d458987c705fe10bc47b88ff2902260449d8d7f12fe24e440a8673288a1c9c29b93591af5520e18c8cf716260bfc9254d85839e19a4123823d022635d43e38d7f290210bc1808d84a903197c47b898112fe20543978d85906a36129a9d2af05964d4aa3fc1a328bd51f619683e51ae551ee2b59358a8f3164ca2953938ffe104c10b939328e551de20083d58cbe0f52a3ac1af034e00a2a39c66903b6085c1225471831a0dcaa37c655101551b60668222a8d7132c31e53e58c7214321cbc89d12fe08ac30d8810872b0e542f4839687ab0f5411548bf917e4f9418354698c0207faa33c6250c4e0f5a9b8c66926e15196115896b92d610baa31c525023d518604c936aa8bf024c0468028924b163c22285a491b7260446d47d5930224942e647d18fa21f5435453e7a7ce10ba9bdc61b26f516e630085b8a8bb0d44914490192062402a2dc9851237259448d5459810207aaa2bc19703d14e4e9c983d8a8ab19a420a9340a8a706b42dc5451865a0dca336c5f50ab219b2a27c5970c79513636e8702a89702d401454498b92079aa23c08103cd510e3349442a88b17d42ad866ea887102c9a048ad8b2622b2a20c6550b714cde3229336a83723dc47f89811276227449c941b045550fe36281a9050d0b762c982dca87b4cdc0e0893d0456229e48188a6a877193c2bc867891bb25d446e54398c8a17dc99b81e9286f24d4449c975112550d63e687c90d514cbe3f6932f040a4dea9fec8f711fe260449d889d127208ac309867092af255c4bf47fda7fa22723fdc7fd0ff61aa2a19c6670ffe10544135431822614baa17c5930ca616e2a16c5930b7150ae22885b4a853159c2658506a65f072c9975427a4c210b4926542589821432a11c5930b69508649d8938867b061419e5351a6a207a2052c1d908ea17aa051c0a3001a0292a0ec7270ed5506e2e08670a8331ea43db86a8a81f0cb41e9540d865a0f5aa00c60d03fd449e32f9126a7fb260449851278ce224c44c0889d12fe449a9fdc60d1b1d4fc610a810b0479457e2f9858f22bd4f9e49c893b11fd4e7e320939ea7c724c49e4c98112fd4f0e3e781db27670cb41cc53a78cbe1f1c1fc8810a73f06648c1539d833a461a9c7c93126754dee32f87c7080620429b8c41103b64d0299bc5f70ce14cbe33083f3042208aa8c5c495124225f44874f478c1a3d1a8c3c6492307163c2f785a926d24cea8afc5a903d24556490897d1121449e11585cb1021447644e8981126219c27a5c92112fa227a7a3c249039e07fa6c7c1d303fd33ee2c987b526de1aa267cc7a50f5e1aa2452c93b114922664be889892df157c03b813e92d722744abc98111ed23ce0e987d70731238644e8981112d22f60e7934089ab135431e48b58cc64e3a456c65527911cce10a823e84f300fc13c450f8ca611442db44e7811222d44bb8860880f1c543a342a184da1b9c15043838f9a4dc21afc6a10d2a019c14f431d8d721c7a0d0c851115103be8bb80b1229603bc8b382b903420b5e1798cf683430d7c89382d722aa068418e88a912ee255c45a91770162452c0779167057209c41318383017a4604173874d266e1c148c486d3080e0a44399842506f250021afc2d722aa06841af831d115225dc45a91770162452c07791670572098ca0d805f22be0a4c1c186d30da246048c491850e2a33ea16bc1a1063a22a44bb88bd04e202c48a5826305ae46041c593ff27f2139c173912722be4f2c8c486e30539139e036829a85af0e0c8af84e706f20c744548977117a0b5a273d1770162452c0779167057210ac0d0835f063a1016455897911c20eda1c1d17701de459c21580b122960ae42039127080a02dc88e8129063a0e0c1834405834245dc058914b01de459c15c82710809101e0d091770162452c0779167057209c405e84058e9a4cdc9fd831c87074f9445541a18162452c077916722ee0d5c0d0918107760ae41c1915507024f821c1c38322be101c38a91770162452c077916705720c744558979119606848c0842b060e04941848751077622a44bb88f304e23d34371937d0e8e203420283790546003400b806d00e6449c2978129099603b488e44078162452c0779167063a22ac4bc88cb22ee06848c0842b05724cdc1844383a2ee03bc8b381a1230210ac1dd80b122960ae4138826307060c7445488ab12ee25e445e88f327e2232c16782d122aa0c2418380a7015e1c143718751024a449c0368747054604644068379044a101a1c1c0b122960eec13191890e1e0b444608973115a0c768bb80b1229603bc8b382b906ae4f9a0d0c3bb079245dc058914b06ae03bc8b3915f05724f9c4548977117a0e0c058914b22be098c16840efa2ee02c48a583570162452c077911d006e143c273826303420eec1e4915f04ea02ac4548977117a0e0c16a41a18a1e4f9c4548977116a068418e915e8343143c27381a104e2) (ReplayFast.packedGroup 6 0x147e32e851e8a3b197428e45178cba145a28dc65d0a3509ee131827a84eb098c13a488192762202427c973109d222e4b9888a90c725cc43148e392e6238a425c979109522ae4bc88aa922f25e44a6487f92ca21fa2e6c9750b9905fe4ba817e910b25f4442485792fa215a47ac97d122d221e4c08886899323d4264492991ea256a493c8f5129121e6497887890cb24bc43248e592b22392446c95911191a264bb8688908f25dc423487392ee21ca3f8c97b0fe11a2649f86889227250c344461d925a1872443c9290c392216495861c8b9b249c2e644c9922613220bfc88702fd215e442817e8017215c005484f909e002a9f8c7ed042251da9f4c6d1052b099414a466d8cb619b29e5c1cb0457198411553af8bee19be32d866ea74b17f4329942aa727073c11f48158cbe205222bc65508ad22f6331943a8e6719a4399433d84e20cf2372c66911790e46372839090bb00f442e535f84ce4f2a9a3c26d27d14d0613893a4a67b1b8c9be53378cca4d7a3a6c26f0e990a2e135828a851309ac1444463887a118a234c43d08d11e662cb8798831716640c542a384da0a8a16fc26f05bd19e63318678853f09b414f429d84da0a7214dc26d053516de2c985b68b77164c2dd44d78882135a232c43d08c9119e21e84668a5f1994297447d887e11f2173c26f05cd0b8613782e085c709bc17145318cca14c2296c6650a5914ce33285328a6b199429a48278cce209a8a5c0b1229545c60779170868709c41a1434584e20d121a0c27106810cfe138833ea65b09c4996533183a64d32121c669048508f6334823ca30f19a49a0423f8cd208fa120c6690481364e3018d92a2bf1044a39512784da507a88ec2e9275d36f633493469b77011c04d4db98c121c043f242458cd209126dac4730bd536ae11486190a3136a60e285f70cb607aca1b9330909b17dc426933a9b4f132c285484d909a24f26d2cd9d0051115e2c987bb08ad368e33284710bd536860ff8203034a517a6cec66927e1366e25085ea9b3310440ed83989b2f0eac0e2915e9b2b168c8524d938cc6193c2b98678920f196c1d5939290bf217c4834911819a04ea143c76b050e24426c8c6c50e05362e0e982009b03196c99b4d7f8216043c0144d73839e5152338c65b0ce12e5e196836e972b198c12588bc972719840e0822a92af255c2174b918fee1fd43544b8f8c4e18ec4054b8d92ea24425c5d43703c92e262fc81ea85070a0c6bc8b1387c235da4bfc9810cbe25fc40848d792e6235a513c7ed0cbe0ffc3e38810944719143f6820d080226ae89385c10b7e0f524b0d4250a2d24e633484710ada50c2490c445092922b6300948481cb039401445a78b1e169a141c837050522760cb915e90fb1984a3247a1922225d443e45ed88de124a2dac64b28d90a1e4ba8960850722b467b8d7905060a1c5c983b3038216d444e898111ee20a441a8dbd1b760fec6bf45b5840e198411583fb105236f21cbc5ff12710a1e14188ad1af2198432283e5050e17b42e085bf0bde17dc2fa8d7317222e3432a942b171e20a441a8b97172a0fec1cb8553130224c4339428799ee22b46bc828307ca19842da8829050e36745cb87b3065a0ecc0e08373031a50e2143c7cf07ca191410386610ff20fec3389487126226ac5c489810f660cb444e837106e608ac02781bd050e0e6c345829f1016006432a81b28b6b22b46bc82830b6a20a45cb8dab07ee521a2dac645040e19841fd8671290e24c45c58981113a4cf2141c8ad1af2081c3308cf70506289c1f28d97162620d46d38dbb074e4cf41fb830112d50a0e3068d7919ee24842f785f507ca35cc3d08d9b0f9e074c5118d951b221f942c98655127250ac0d585b5106a364c14184a5095a12a46cc855320723d3415f90c28f4324842f788ad1af20f946b986450c1a081c6d088350f4236044148db88f4319846c583f728361e826d0c9210bde33dc4568d7907ca35cc322860d040e19841fd941b106a1e846c08da51b6a367e1d38d7e8f4333dc3d08d991aff0c042174d738f661ec46ca4921915a35e46bf83e5124235cc6cdc32d1626289613583709243074c322860d0cc208943cd87b30f621ebc5128d95230e163c338818d12664fec100897d04be055c0b28099012624846c884690b4a11146cd4d7f8c8a081c330911d040e191430683e529161fe46c58d811b4a35fc4148daa9aff191433088351b5219c449a8975122224c44c0897f113a081c1fd822b045a06f42e485cb01e62054393872f1b4619946bf8d9f0bca14d4311880a9b3f1f943758d9e9aff14dc2ac8d7e9b3f199440586210cae17ac6d084711b3e5236222848ca91719843d98d8b223b447499e5489809e06ca481c37112060dca42ac00b125e21526c2c4131b09521e3228207287b1984a1e54858f7e36029c8c26f2721520e152924a8b73164c32a85b8a903086c267863ca8ff0cb41b853398cc2100c99c547d8b1e06342d44903809e0a1a456c8371159220e4818882a883463c8a782ab22b124664c0891883db1fe4a0641e583da17040f2543f912623ea49cc593127150ae2c9942a8a1f164c287496392ca258a9c9c1c5287122b641488ac9b0b0cb4479445788ae16d2429c5930caa1efc4294d838fae4e4ca1948ad9b1235e44568ca6962718343e7832d0f660dcc1b8943f0fc9)))) (q (q (ReplayFast.packedGroup 6 0xe0c15155a18bce0764297959f89a600a2acec5fd0a1d566e024804d0b6d35feac38d7f26e7561c121824103b24dcaaccc0b30239535ea6b9452ab2f17dc33855958de2249c45955938a8e25faac8c7ed12fd563e92483c32479563631b8504aa57085c12053cbaa564f2aac5c1c12a8d562623c81110a5d55d6ac483532ae956268f48361244d561e10981d5047d526e320949aa8ab084ca2a554d83825532ac2c1c112f9560e2928586ab0307144be557f808203b2abec53b2af7130c28d55798f2e0d02a4ac1d929294f062a784c308de4f029a8c1970be6081c9a8489d8c92071444e5577840e2e4aaa0c077096d08c6aa08230aaeb0d448f1535183964d449e55573a73221aa145c04f0d920a2aab8d571195610046e9557187fe100c656556f83824d445c9556d80a20b92ab5c6110ce155a640a93e30cdd12be32385a8893b12bc24e85eaaacf1b6c36c85eaaaaf19042d4518b8a9e462a5e9c5ef0be617c45e95555aaaa555aab2c6410abe25faab1c7c712ff25fc337555586aa5552ab0c1130479557e3348667084507a60e281e8aaaf555c92f555d888a169aaadc00f05c5556605782ceaaaf0d44917555586c6489aaa9c2db0d511e7e3cf88caaaa3464488f81332381553e2af8672aa9b06544be553f832a54fa6bac4031ae925fe4bf8930aa9701fc0f241bb8cae14120dac1bb002206d2aa4c555019a25caaa3c19712f93d2e3048701096903ae1158f4b0b5102b602580ea801710ec9e486490b1e08343f68223110e203c01c80ad09ba002aaa2c0bd0051002e39787290015550e6bc88391b0d5506a62851caa7f0e940f4553d816e0b8aa9dd4b7126154e62b28530aa6f110431e5535810604faa99c1bd073154c649e8883027d54be320866eaa5b1cfc296552b8ffa4cea102c205102954a6375876aaa4f132c28655258dae1b04354537b8e32030c17148df8bae175420493b2914b237c46e88a513064dea0f6c21703d9522619681ed06e60dc40c19488aa47084420087ed13555486196951f8ffe0f5aa6ec0fd29ba146aa8ec0fd0451546e357800d053d36a603f8da8aa331d0c3a086a8aa2f085408a823ca673081c99c5515840e08aaa89c47d0bd551de0e59476a9c7538c1145363a6c619c2a88d4210ce1543e0e8809eaa1b03f48e4550b8ffe209aa84c1d30405541e238852caa0b185c2795503a84219caa80c7c90f3153fe0268464a9fb17a40ff54fb8c72142aa7cc6c708d153de07e822ca9eb11bca0f54f38c8217bc2a68445293153c60888028a937526c2d454efa996202a9aac56526a953b619c87988993174c2f3820080171324005541d81e604b4a0e8534a9d71b2c17254e9a4f248d4155922aa9cf246c49b54e5839e080aa71c5c90a31538629d941ea9bf0ff410893caa9bb186411454db8886169aa6cc8990445535ea1b941aa9ab0334a5e54d3882e08faa68c6371015533e48d89851029462e22286472316169aa66c04d08cd123e5c6848ea893125424985a32891532e31b850ca99319dc13048d18fae105c413485590aa2342a3bc21128ed531e00c81b0a98b246c45154c3972218f2a3ec79b28f953063f286eb092552fe02380410a1152f6325889911ea088c30c84eea9771f4c1988798a973185c40754b7a7164f249bdd37b26711ce626887390a5952d638386ad0de21c7c4a2c91712890f461e8863ca9670fbca58c217048952be00f81b0a91f075ca4754ad817a4e42a55c5ff072e1ec40c6942303ce110c2e4848e8a534dbc29484d6a95311c429754a7899e141aa52c04708c9528e266863ca30707748c154a18382081c1145369a6d21692a4fc6450ce2081c498938b045123864708228a93b169ca4dd367126619c2a4cc5a726ce24cc3375497830608f2a4ac1d50051524e11e821708354fd69fa84baa9231bac3f2548f865e062a90ac4452429522e265852ca90b11bc28e54778fda0ff41ea547389861462a36c6190a31519633793690b5151560ea818aa88b1b8c151543b890e0dda489c855122550e607780b106e150c63618466a85707ac44989350ce950969c589310ce9507e2618516a83719149d753fd865a0e529fac5e50fc94f7ea11942d035e119a9e8c4cb0a5d4f063978516a77f213c43553b78f9e1f929d8c47109694e5e03180690a5d36a61d58da8a6ff028402180470b754de602180470b6d4dd60ee936580d217aa9a5c45b2845460e0eb80289b6717fc3ef84ad2845258632e896099f71e9c67d4dab86a64ec26d0c65d1b5526063008da092fb196ca1c497b8cb64ff24bcc65b283525de1338db292eb19a49ba49738cb64d924b2c6412305256e334937892b310049a5494d8cb6511213cc6bf04f1029633480a4929309bc9ef49438d5a4fd249fc265276d113e35b844e89d709bc275493b855e4dfa497c021278124b613493be9257099c9e8466184c64e5a116c66104590a3e132828e8ceb196c33a432984d20ca2193c269064d0cae134832a864b09a4192429384ca0a4a14bc265052d0a46132829085a7099c16942cf84ce0b3a16ac26705a90b4613382d0889710ec225444d8876113213bc26304ed09f6131827c8a33197428c45a98b1e16a22d2c58f0b4919ce32d86729023197c40842318cc208c2114c661045108be330822e9027197c409480f8cbe203a40bc65f102d) (ReplayFast.packedGroup 6 0x57c0a28fbf1f723ec43b1842d1aba210469f49598bbe17440ab815f028a3efc7dc87630a8214ec6a589591aa52c4633286671ac22c440af80e7028a35346ab4c9b8cca19a464e8afd02be039c0a28c9b1a9b14ec7dc4af382760ee448b86650bbe198c2e88d5b161a055c0af80e7028a35447dc85390a7a35346b489598e0212f209dc3b90a1e245c33286630cd204944f38af3042204ec20087ed045a229c4c489591ab6204c3978d671ad125661088401045a4e2c49881250cca198c33489590b7e356433a855f1aba359e420825e8277084433286670cc635b46b08549027634a46b3893127160efc1164d678cce198c6b690471ace19d42fb8b8520b31ee4af6413b8cce198c6b686651ac2152410885e30ba20ff4a6f88a3271621fc498813b00ee411c6b390590bee4d745c250598cce198c6b686652c023582823c5ef2a5d2bce317862d0cc6187c5798d3307b60da44058d6a95e718bc3168af307de0f646834fcf865a0f6a6acc5bf0a9219d2579caf31a6e18b430f8b0b8f66202a579c6650c5e18b430f85d107b60cb41b38369101650b46af8d271aca15240e585ef2a5e1ff411749e78cd232421dcc9170772055c4c8cb0310ab19943348c9101fa342a382c6650cd2325c07e8d2e8773143c05789170cca199c42a8425077204943cf83070e0a1a04384870f119a443445c938d20b2263e371874e8773245c2878855084a02bc1a386630cd22c0c0968f3f1eaa1c2416988c111c6096c0f083b890ab198c334825f0502198c334815f01ce0974317862d0bc6187c2e8820106da0d9c0d6880b07b655b46a3842d219642a486190bf0786138475b450f922e19943318669203a418c2878f3310aa3e9c096898f04be057c073906b20ee10b46a18d3f0a7634f24c7c62d0bc6187c2e8825104020db44058b0e90ab199431685e10bc619a430f85d1028a02cc08d806d208e41ac100836d06ce202c833839b06fa349a287d06320fe09fc33286630cd2055c0fa825f2c46038428796271f4d143e33286690a1e215457e80ff16112156332866901ea03dc64e450f884a3f3c33286630cd2187c2e8850f013e015c033904704ca2c0c09890770b1213fc3a890730b6e0c2421d803d119a279c4278c0903263562287cfcf0cca19a42e8850f2c522bf44c88b0915e6263c58581010326066c42a8306ac531994334813120ee15d425984a720f641cc3b0843b007a279c6ae562382ae3be47d3962320ee04c4b1256238cc619a412f86651082161a4f3c0fd01f6279c5f48c9f0612064c42a5063a0c6588c7e7562780c6046ab12c6650cc62c34584853b160d588e83f86630cd2097412d8425024a055c0af80e7028a3ccc83b8fa700b200bc3b1830f119a218c044847f090a121c83950638cca18b433186690c3e0db412d880b02be039c83b8d6b1abe14ec6aa501d9ffa418c1778f6e9ffb0ba41768f729feb01b41cd479f8f3e0c1a48bcf6505da0bbc7fa90171ff24004216891720323fe4800842d2c45245e38487570612232446588d5122e0b441e18ffd06d2407435a871cac471c2433386630cd2588418488c911aa0b4468a8c911a1e288c5fd56218cca199cb0fc7510e9558763719346ac3700dc13a56198cca19a405e806d0245585eb0b90c7211a0af48175617ac2e426c1609026ac2f0ae4163903cac2b0af41619162ac270dc42d9836e81a700e422593ad01a55846018932aac1f1ae4b07939b0e3d583e01b932aac1b129c243479f8f3e0b4ab05c05f0da2582618593cd0525581e05582d2a417581c90583612529581e1a9835123f558160ca83b112f9580e30382531179580607e8549284a08b2adbc46f0a82146212ac60704aa07fa781c79106813be602081432b6d3bd677c8ef50a823c0a778c5531de13bce29e85431de53bc62a385591de13be629d854d1df1576e03281f12bb557fe2ff86550f62508a39ec73d08ee14b222dc6530996159422d8504a987195ca6155fd895a1b0c0238468abdb18340d6942f2bda16ea9fac60927e9226e2d4889b0b6957ee2fa85410cdd02ee0c180bb005157e62fa8674abef16f42e4866f0ffa08aaafac1db081a093412155f38a8e1cbc4c2880f0b7e171c33794e70a2d26164c289871236508428b85bd0cdd533e39793c10f8e533aaf8c601012606ac0fe55ef8bea15644bf42e185c20b9c05b82fa92db1e244b655ed8f9e074caf5c7e5040257a602386c3095a119aaf3d28324ae1d8494040f185da012c07855e582ae059428355e385ce0bc2af0d5e1253a4a2c159914cabc3578415382bf22ad57868bc82a9256d577e4b18936ab8f195432b82e4a2a3454415e82b1059245128a8d5c705860aac8a855c7ab8e451aaeed13f246e0aa491655db80860282aecc377030a0d12aebc14702c214baaeac00d003206caae9c1f50135574600d801d0fa151962f79464ab9f220c49e55cd849208faae5c0cd0281572638a82e0ab8f0adc94255c5803e06e2ae1d4230371570602481b8ab7f146cadec60f0cdd56ee32185530cdd56e608b8115005156de05980ecab6b02dc07655b3809e014c2db55b18d321a7c3a455af8d1a1d22a9dd53b0ce1536644f80cd0c965362ad6c6170a2d56ae4c2891b2781569ea1195a7285956a6a169423030a569e02881b0ab4b189431383d8840b100c1029338ab47)) (q (ReplayFast.packedGroup 6 0x4942c2830b0eae3d5213cc70502f6256c1a389e71ada0c7471385851ab2352c184842d04c622a49ee8d691f61098e131827904ea09dc9fb803b0d66354a2c2c12502b616141854d4b82f60d1c382895b13ce35b418e8d4b1c4d215642a8fa29c4f3c8c7aa875710aa0c2a6a5c70502f60d1c4f38d590612352c1854d598cca198c3a887570eb616142c484b32205352e0bd895b1ada21546a58d57885a3ec26a5c6650cd2047c0a296191fe10c761a389e70cca19a418e85850616049409681391a9516163ae875721f10c761a3803104ea22cc4aa88b110ca242c05b89e7063a11fc6ab85851ab204940a4830b01121d5c02c8fbe9ab3199433185870ea20c24216877b218d161601886650cd2136407384ff0b0a0c2c044875700ae01646ac4585806219943318669025a161412f825b084a0784184808b0eae015c6acc11b1f7d161680b900b0d72112a18ec6650cc619a42c284d901ce16243a88309084a097c80b87070639161633286630b0a35642c14d6d82f60bf409d82f29ab71c3c1694d598ea204941854d578d661d6c367959504ed326e09280ec93cf098c46693991aad256e0bd82fd02760bea0bdc70502760d1c2ef85e10cce198c2f186690ba2356c0bd8d59115222cc9ee895512b60bac7c78f7d0d72279c7b5898f1f261c1c219842107160dbc1b88c9b0f66211264dcf8f0c56187c3a887810e3e3e1c28584e112e23e0a4f3c2eb0cca199c3348c9b1eba017c6b48f9313ce1d2c7c5831327d20de42104d6980be354264dc2eb0cca199c33480bd023e048c188831500ae10843a583791f261b4c14a495b868e1c140bd8d59115223546ad86650cd235a47bf906f193643849af895b1f6535a62198d3f8cce19a469f842082f704ec1798d5b02f61c123c5c067005105ee84786670cd205ec1bc820f084105ee3348c910cce05ec68a420f886a3fe20bdc347213e1ae413b88a910a2423c33386691ad2109420f83bb0792422419383250f161e340bd820f07a935a61a3909f0d7209dc45788e5076e42326adc62f0c5a0fbc6ad83d7065a199c3348d679a0a32442018d149ac30ff46fb4d5b8cce19a46838d15080232426acc2631aaf09e413a8277006200ec35986bd1aa71ae48818f551fca444487685b32bf9353602f82929937199433389918eee1d2a4adc147023d1c1609d8f670e0a0bcc4c8895b0bc617440ae81590406326a4add0250cca199c334811f1a9a3e7c4ad8b11083e32741df90329323199433482f30622047c4c88f9e9aa31b4c1494d4d8cca19a408f8d2f1f3d34fe588841e9a5f19943338669197e389c07e8b268f3f1c3c3cf495b8c5e18b4333866912b610841ec8d2d8cd255c264ec6650cd232b46f680fd1631326e331866904ba3fb2382c13b0e0a3d9a48bc05f0da20a4a382c2eb204e410405b86650cd21c144f390430eae245c81086d319363e7c08f8123024a015cb044c9b8cca198c02f9609024a04b40988f2d207212cc3bd8588922f279c82186652c323e7c42a8d0b122e2c0a382cc9b2c323e7c4c782eb204e410481e876110aa344458187050f05263e3328667131d326e82082eb204e40f43b086650cd2326c7cf811f028a3fb264dd021207a409c42a960a931f1c544c749178a26245a4f3c6650cce1c5436b874e922f40e4382c15f1fd904ee09d86671a2904ee09d82ed0e0a0eec48b85df0bc2199c2f186690ba2279c2008f7d086a107a586c7750e95256605e874c8e0b04ec7fe82ed122e341c316862f0e0a0f5c4ac84091a1210b47bd49598cce19a421a84208e0b18b433386690c3e0da41e4832d10163dfc6b88ca30806349a287c2070c8a088a09dc13b0a1e245c331866912b21c1412d831105ed1c1648b813b0a1e187c4ac86650c56198c12887051f0e0bdc18985870b12129c286470592b20bdc29b8f6f0cca18bc316862b0cd2187c218850b023e3dfc1ec96251eba0efc38249598cca198c334825d04be02640b281631ef63e1c7b9842d1a8634fc2a08d3a8a1f04ec4ac8f731ede245c317862d1ef610b4287836707b63ddc1e18d37107234aa287cf7b1e3e198c2f185d11ec208040f18b49170219147bd8f6f0c5e18b42f086670bc619a4586836707b63ddc28783c3192e34e45bd8d2b0bee10d4a9d83991a3d2c36317862d0cce198c3348f6104ba078c21a8b63170a2e041ec952316f5256609d8f6f122e18bc316895907b63ddc1e18d370c5a198c2f186690c3e1744405836d086e2bce100825c92b33c7c31685e30c3e17441b383691ec2202c10089591ef5143e7b7862f0c5a198c1ed8c9d1eed04ee48b862f0c5a198c177850f02762bcc5868c9b07b6422464ec3c31a652c363348663194219946ad8157161a03f47d580b32c4d2bce177813b0a1e245c332862d0cd2187c5798c9d06d2326c405815719462c3c07e8d5e993b1994317862d07b642241e187051a5e2c140af80e7212e14ec6964c9b9e6e18b42f1861f0ba20d9c1b48fd310164234100895895e70bbc09d89170cca19a47d58145023d25660f18b82877324c4823413b922e0ee409d895915e52c46317862d1f9d25665888c9b0cc619a464e895901ce097c41c8b0e92b31994317862d0bc2198c2e88959160e58943218d4d0b0a161c38087e506d2548c1ed8b049a9b19943348d4b823e3ee264ec6651612) (q (ReplayFast.packedGroup 6 0x32d471083ed14460fa21e3c13b06221b7414e829f1622019c79982bf20d6358464e90bb07860f1c8544f3386223ccc6b08c9d1e860f0c1e38f3a9e9b3d34867493f8cca199c189874b06220ba4175893f219e410c7a6c2c1057e441c83b8f56927f24fc21b8fec927f1994331893f21963dec38386b9006e09f445989550e4613642728587218524fe332866305820afc49f8067053e1b747c59103006e1c1c35c827d1166255439184d909ca161c87a493f8cca198c78f8f55006e1c1c35c827d1166255439184d909ca161c7a6483b9f623e7c16082bf1f7a41dc7914297ac4204ec3328667052e0c44189874b127e0ba441d8fc11f6241247d1493f868e04ec332866706261d2c188893f1f823ec47d3870f20ba3e8c1538f5d05de3e7a82ec42501560b4c46188ed07d20efc7cd84311f653f063328d2f2bda1cbc41c8e24927f10947e0905d21064434384893f118623b41f49019077e10c48705049854e3e7a41dd05d219e0a9c8214297a11a04ec82482b521360a5c82790a2852f58847d5904900be423409d9021084a0d1c33286670da60a5c9af901d2abe3f4c1108c33185230c4397883b185d557e824908d0c5a17842f1861f06ce0db4844839b10160df46f142979182230c45c88ed052e0fa41bc83810776557c84756218276199433480f3023e0c44b109049211a0accb11562d8e5e30a2b15c4351fe33fc41569000ac5317842f1839cac4f01b414d56258c5a1784333866929761e6419a8422ac43199433496211f56047c9a386dd2136423416596239e6e052c7fc5621ac42588c7de86dd053e019c7d882c51e45588e1638fb0ac431994334811f268e1b74a0a814b20260b1c8005415ac4250547a8562185920b14863560fa11e18bc31683d92c1351dcab856018bc2199c2f18669084234fc7c99619073555c633386691c0e35649f09570abdb19943348b23197603f471155958e0e1c7aab8d52f195e0fe4655552f87f6100c6ea54778cce19a4a3b8df707f632b2a3bc6670cd20fcc1fa8cbe9ac31994333866906220c4c64e8d2f0e96100465a8cbb0e5e0efc8414d2d8cce19a46968cbf1ac23792a0ac2c705923cfaa06d08f21760ab416282c720a3425c82853f797d630cca918c20a7c318bc316940ca71b4e3416582bf20794e367a882c11e594cbe021809ea2230b0415f8f28a1fb1e0c0b282009ec300d41108f60a1f30e2c84b50ed8dba3daa827c6650cce1dbc3a54f299e5241dc8095021ac2e4084827908d054e0afc8765021ac2e409c81782ad058a408483b8f2ca09f0a9415c82bb209e41dc79f50edac2e412483b8f36a17f019c14f5097853a0a6c36e80671ea141fe033829aa0ef019c839c6dd053d41be05e82f6a0cf04a418750638e5e342a81cc12700b2021a09dc13b202f20e4689500b844230427f2c37d17fd3f3e3e394769edf17842f18399065e0cc49e34d69824a096a652c75b0611264623f858291b350546b4413b9a123dbc46c813b018e0d1c4c882f11f2632947dfd08f085a42ea652c669194a32441fb93e09f7310a4213908c9f27199c33483c9083d3e3e2139000932326447becf7d1eed264646c813b0cca199c7f68e2713224062713d0170e0e21543a88e269edf3dbc6844ecd8bea3b32661c3fb07f20fd46614f87aae603427c1c8a910a20c9a7b7cf6f1eee236409d80c705f63df618a88549eef198c334825e9edf236409d85e10bc63fb48008427085a401c7fc8be9073634fc4c7901710aa40643a887071c4f1e04b0784e5201d2fa63338669084123665f4862f0c5a236469f83d894373fe4216900091b323646848be904fe09ac316861f05d20b644058e271ece0d9c19983c91ede3dcc50d80289ee7198c2f186690ba2097412f808d04013dbe7fc8429200d3d9e317862d0bc2199c2f1866907ae0e6c2104e278c5a23645f482db050209ac2f085d11ece1e647138f6b853e00743544f678bc21744196829d1c4f1b743f248d99a122fa41dd813b068e18bc31685e10cce178c334836906da0f6c1eb82e908420de41cd96190cc619a471390891ff23f4c7d58179064a097c01a8221015223640928f6190de0342713c42d1fb232661108bfa97d32fa469586631a86199c6a486691932288c6014be98bc2178c3348d071c4e05ec1f08be91ec20d9c1cc4f618cc6199c2e88c0d1826548c32186411822301c60587bf285d389e68383e10cce19a45f48c13265e2ffa652c6670cd20fcc1fa8ca49adb100c1ff8ccc9ab3199c3348d579bce32bc2008e069aa7016c6a84d4b88fe119c585c68d05cd279e384960692b7019c382c6e3053d09e61c0829084c702bc169417b8cce19a420f413b82f609e409d83470e0a00c413a88ab1196098a42ac62d0cce198c30f885484c718b433386630c3e098c183830b084a1d4442acb0b1089098e3328669024a04b408f8fc12c42355c184413b82f60bf409d826305e50c76092811e84c709e40bd82fd0e0a04ec1a382fb04c622ac465831d024a0c2cb108f5702ae406218ec6650cc60c7418487512c423d5c88687610ec6441c87e84b30b11161633286670e950c7621486690cca047c21283470cce098c21688a921764f7420f842105b60de4867898f0e961d3c3a886cd06160a4442a427982f61c141a386650cd2256c4f38d6d063a161408f82788b0b) (ReplayFast.packedGroup 6 0x18bc31686670cd23d741b3817b07b6586469784209ebb358409d8f5c9e473ec42168faa996b10947bb8f67050604ec0a881631f663ec47918cb51f3e0afc67b4f67850610947c78fb91eee05442138fb09e771b7414e4d3f88420f5a65ac62f0c5a3ddc0b18af306ce05ec1ed911d1ecd2fa61088b92931f1b147b942839a7e32d414180f3131d2bce33185e30cd21744579498f884a3dbc42a8f7702762fa47bd88551eee178433386630bc619a42e88f7f06d20db41cd841d04ba263c87e4be990aa3ddc09d86630bc619a42e88be907163dec7be878302ca3cec7bfc5e10ba21f927bec6670cd2263c20f4f7b8ef61b140b78f73808a1aba7b7c13b204233da4c7c62d0c5e0f6c4c78f669ebb3cb467b4cb58506109409d862f0c5a3ddc0b18cb502f60f6c7b3911d10aa1df47ae4f65865a10827aeccf71e874e347a1902e9eaf04ec67b428385063dfc2138f7a85070a0c7dc82831f7d3d367a688b09ea3139460b4283884a0a0c7bb4f4d90ca021a7a1cf3f0586431a141c16902c604941a38f4d04e600dc1418f5121ae42ec7a190db271a0164245961b1eab022443288b09ea3177c2e884bd0276109c8618f3f218e122c6bd42838152109433386630efa21143ef8037024a109409d83471ea21af413e88b110de0a0c0684f51a1ca109c8694f4d884a058c09d88551c4e1df467b8f4d271a40ba7a6c6630bc619a42e88f3b86da2bca713c62d0c3e202c79d4d3f94363d9421286670cd2400421390071a7e3e4c20f8f67223a263c7f690192222389a79dc5e10cce198c2e888450efa1f9279bc6670cc61e04422420f841e3d4415d903c841f0af41074f2d9e763cb481382bf1e6d3cb616282b91e593cee846902f05763cfa799c4b3013d3ca67c3827c9ac3052c7bb4d599fe23fe2696d0271e6e0b0c84d478581fa3e6a33fc4011ce50cc635b867e852f1b7403382a283431c241694177a8ee356209dc177052e19a4333842102760684198962a852f04ec0d0878502ee0bf4317862d0c3e5034696829707ae0da44054331853a0a6c36e8067282905de3c2862d0bc2199c33185e30cd2187c0bb8331086a4f841cc8369101638ec7198cbd1bea288c6184331827606841989001058e0b147944331827606840bb962b2c5105de3c2828104d6068409d862f0cce178c33485d11a5e05dc6b08331085a107c69f8f9320020b6416d82ed1eee3dec7998fd90316080411089c928bd3cce135862d06da07d4a5d90ed282935860d081770cc619a4216825d200105de69783790f0a0a0413f826b034204ec1a386670cd20cc420f8d3f1f260eec16c82db07d223ac46b817705323dacb1287ab1c0905de14f86990dba00a40bb832521520b1c85943318bc2178c9f083992c120cc485d82c7058a436c7a1835f21d934be2f085e3073a0e6c65acf931a7d1e160d082fd204204ea107c2c91e5906861a385e10bc6083c65a8d2f1a7e3e4c1cd898f0342423486782e905d640bc8658f7b0d721c1c01b827d1166255438e875110a906861078d2f1a7e32d42f185e11f260e6c4c7826f0cd2199c20f82db05b20eec1a381a104fe0a0417490892146427c3c2829f1ed658941b68f731ff11e161bc86990dba0a64014909b02ee250c19288d7129d06860d0820f1a5e34fc65a85e30bc23e4c1cd898f04de19a4333841f05b60b641dd837902760d1c1b783712056410c82087a90f0a1a6436e8299271a40f402189430052252c0bb885106491e1614f8f6b00ce1b049c641a1996a178c2f0820f1a5e34fc7c9839b04de19a4333841f05b60b641dd837902760d1c13982c1057e40841b7837105d606849c68f551e763c7c36e86c10d7200dc7b5827d0f0a3e0a0d0c06700860a7c34c86dd0052440c7c590b302ee1ae401b8325034209f2697ccb5041e04ec2f085e327c234bc1ce9609217640cc16082bf21b641dc7a14cb5841e04ec3338669084232d46978d612ae2109c7be90009ac342ec81982a705820afc8284d2f996a083c317862d05d20f64b048f7d200d32d6107813b0c5e18b430f9021211a423cb078ffd084e58241eb836906ce202c7e9822118d524fe45989550e3920ee3978e24878f1b8c14e42978cce19a471d8cbd0806378a107d621084a04ec1a385e10bc60a5c1e38fab2042423441d90a3041e426c1658f3700ce0a6c49f901d213e250c4a888ed07da08847fc8fd306ce10d41cc420f878e20ec851813b204258847d58297084a0d1c2f085e30dba0a7414f80671e6e24fc80e80a9005a049c64e82211fa60d9c1078398993b0fb40688b1190de23ba107c3c7041d24fe9af88c311da0fa41df83c3211e0e2c844483b878e423414b813b0dc60a7c0338f370596413c84d43c7852e09b4b10813b068e1994317862b0cce0c44189874b127e0f1c41d90cf208609fc1778b11018a441c1658f5700ce0a6c14f809b0d3200a40d1948e96231b7414f801d002e003414e86650cce1d2c136862d0c560a0438d94191ed658947b7483bac420a5c1e38347027624fc1898311084a20ec1778b111f4e3d74387905c96230c441898fc0907719943318669204a32d441d43c7868e04ec49f86650cce0c4c3a58311084a09cc41d8f4d078e34bc16082bf20f6425c5888d61193a436c1e190f9216534be33286630cd241ac65ad35f1a5e57b4461872f11da))))) (q (q (q (ReplayFast.packedGroup 6 0x5d2b34c1c103962edab33cc8518ea111463e55ed9d5e57b475b529784324a5aaf1d5e3164953fe27f94feaccb0fdc0e5887cacc70c0468956618af222d2344c68912d10b8e02580b705da0b8ab2fd639290d597671280fd1649596e3488028acb31084a3356578af605c2b2ac4cb0ace142ab29c6b304f9320e64183011815566e35f827ca6f3566c076405588b24de4acd95b300a953d629c94f4aca3176431e564f81ce1422b26c4510971592e3968912ac9313dc31e564781ce05d2b22c57f1169590e3038678891f123c49a563987ee378a727d6391c9d59061f98df4ac7f0f941ef8c5aac7b0c1458b563b9b9e0f94618563987c230fab1bc3e51b9d58d660e8197173158ce1fd8dd0a8e714eca39467f880619fab18c777063d58be860908b02623ebab15c7d91b6958a61828e30ac4b1f5c209950aac471ef43d586a8ac43153ca46496b84220fcc4b5822cac33121c179561787f62ea2b0ac71909ad583e401863cac1703e442356098e4e542a16ec5fb05b9580614082f2a80f10fca0355f390f604faaf6c4451d79578e1828e369adf43946b748fb91f610ba74dc3fb07ee3a6aaecce310602343a25fc8b7097e0caa7b2c3db1eca0f623ddc7bb10154d662b69358aba71a34af155cd80965052adbc361254156b631885349ffb1a6421f869f08823ff2acfc0b300c60462ab8c39d072a1f4c1a1555fa7922052a75c05329d555762228bc28b9b173430e553f809e0a22a90c8a508060e1aa8dd5d906e154160c28342a63b0a6c14e807107054c6614f807107314b7698e92dd0ec24c62a7ec0c305cd53de135826f05e113d61388337278d13c6278860f09e950c625294308bab17542eb8398a9e31e3c40254d381fa1462a4cc063013547ce8f9926889031b241778480a3e747cc0f19140a8ef0e2c1a25315a5b24c543ad931aa8cb1b1c02682e4a8830704a8e438f871e0e342f545d18ba218f2a1ec9851029509e08694f0a82f0b641ec54158d920a22a06c4790a694fbe73a808116514da62a6844526d219ba9f1c5310a6a11c42c5538d84d60dba872c301060a2c3a66bc3f707e639fa661ccc321ca335a990c21107e621f297cc6112a09498693083bf2481442e84e91010eb6442a95fc43f0b2a17aa953c0dd01c600a294bc333231f07340c5518b8b9e17740ff51518baa53f2888c1d100e94436138826d073543961f990e4a20f12f425b91038d860b927d8cfb11f5e17aa87ec58f0c8e22124e7c9d713b200a24e5c9cf139600a24f9c37706de1e441a249f193e227cc0144a039406281c01450f98ada52a21f8c3f507e2314287ac56f0cf2174c2eb852f0c7208f2876c6472ab943961f883f519953dae1368f6aa1b709b487650d78562582a869c6452a75433e0e2953ea19717c48c54d6d87f235b277acef11de93bce2a38ef2a18f010cae9496d858258521a7c34f12d9430e32094648b23104ca90417f8b2205fa42bc59110ad413e333904e9f171b1c7c550bb839e5732078c0b701e142ce0228cfca153076ca6941ed882207b2227c039089d428e3ca869d0d2e1d243cb8826a13f17bc3209498a11b073c8464f8f8bf63e3a145c36d0515115e2fe8456a12f1cbcad68812a11f14cc29884792b3d42361249442a113164c9f750838a8211bc28b45298c7a02fc294507b842e19a43fc86570c7941ae10b823ca0bb091c0e782031b3a517a828c4c32b6d413e2ca843f0c1a41263e585eaa0871fb4af95041948e0fc451b503da84e109c214924aa0671f1caf7502f8bf61934a11501988821a7c21f86990ade40627eccfd928820adc161928c84631cbc2018230a05715dc7df5027a61e4b9415692baa04b1fb454e501da6424b943ab9322a0331d1c2964ffd8e8e14d27f8ca671fdb1cbc5394fd9a31e4afc15492a69f7b16047df493ba2a23ef449d928b0576455a7e9c40110223f062e5822a837715ec0dd43cb879618f27d5c2e105e503ae32480ea95871f5c7d54ab9880253da55bc5371e9606ec55b853b0a9a2ae255bcac30a822ada0ddc43d088206ea7dfc43d087e026430584b69f7b45448b4929305524aba7a5c43d087e3d2a7dcc5ff0b6d3ece3068595087e1f3c7d5c1d30bd503ae0ce820701d53e9e0ed839c9f473e8c1a48351253d3e8e94b835725f13e7e5518445154d134e08684d30a5d3e4e949835725ad3e3e32685b69f1716cc2344f878dae1c443544f839b023dee9f18a2690ab04ec42a8cf69eef19cc3fe822c9edf184430d943c9ecf4f8c409485590aa4082107cf3b041d3d7603b81409eaf0da43f24d89801a003c0914d7594d629bc3544ca78dba1b14a8d48559b6e10dc42a8ca7200d0b8e7ae82e2994f04ec3338669194e36246ba840127c235da713c36707ad36de09d82831af12156141813b086635e2141cf6714360a0c212813b1c4e36dc2128f67143604ec1418f5710aa3dec7a14f67884a3ddc09d828302ae3dbc67b8f2d1ac23d9a7bfc27104de0f6a7b7c28302ba3dba7bec71b0d513dee0ac83189a5b019c04d420f841e34b27b7c4251eed21563be88549ecf585c02586af0d923dfa7aec68d0d5d3c8e2f7953a85bf02dc16f4d618d8a120265ac15704bd2f861fd8be095e712cc050428385063d9c5798f9b196a401a697d4172c3532d6212960095e73d9c1418425196a3c8c6b08af31f7e) (ReplayFast.packedGroup 6 0x9f213dc8d904f5524ea498420a533005c007809ea41b4a641b0836306a2483294cd72506a60d9494c5725a3f20d5490055958256467aa2cc017001e026a45dc7572b2921e6057935f020e21e446242d38d6609ea149c2a704f5001645d88c70526001416941e9875207a2876c5f928b1247e48f90ecae47018cacc5721839e080c82e814f2e3f084c11e50f58ade43d2b8ec1d1048e043c11e54a78132182c32984512b3a15dc02a84b7034a501c06f94a6aa1f07fca8781faaa431f1ca90571b82f2067ab8cc36b265913462688534ae2f060c10e57158e5e5be29b1c6410c86191463c48e1a6c61704470571385e6202c9ab87f705cd5c463258f0891c3081c470850eae1f19142878899126619ca888d31d2221083e107931c9eef081c7bb570d84a202640fd56ebad7204f6ae7813cadcf5b9cb754cfd85ee33f2b85c60d2e13080c0ff8063008602eab2dc26b2cb60a22b83c0452e0b1b1414457038b32164c0dc433f8f220cfab80c1cf1b3a08f40b9821328bd5bfe1b6953eadfb0164016812701115bee17d804f05120bdc3469479817a0b9a249c5c10b92124a97dc60128f109e61568278a5434a8494c835725f54a861a4835125414ace19183a325655be648c93c90a394e469c896f7802e0a7ab7acfb90f855bce01a822101a15bc605480d4addf019c05056eda51e4a741589286add7489491482c724595ba61108c16adcf5b9c15e82b924cd5b9e92982c124955b961c19512adb31f1c1c456bd839e09249b553b18ac24ec2b5cc6430aaa19caadec95d12ce2464a1086730cea183c2de8516ab43060c0d855578b26165c3e1545b8496073ca4995568b87156cade45158b861454442451d8a3a146c2e394b8a1eb044c87a824f0c46189c29785e7047924762a4934b12625b6448e451f845e08b42e485cb0c32186c28f945b102d555e0e7824b0485484e0928b3d1d9e157477351fba4260d8c8fd4b87970e084c82e5535832e55baa6ec6450ce14c661ca86970fa64c62a36c1dd073117161fd85c4a84b074c3e7910c8b8b4f249c585c4a69724649c594dca5770bfca9a4cd791464aec48d85bd0a39247633986750c1e2472309d46d1262184a3dac7b50bfe4d2a5f4d42517d1330e66b8cc2a1eb093c87a54fd8bde555a10cc2192d7953b62f796b8a7ff1f4ca7650ed8be243b238cc71929f94fe61c583c927f24ffc173400b8cbe002aa55c655295551262fc9448a83b04bca0e4231839608c244dc64911352ae60ea95a08a33100410880fd0a922ae4afb8518adc7133438d56e18f624e92b6fc3690f221f0ab05c0f52c153f4e10893c927161fb47e956dd87f61cbc7e0544f8cce513ab6dc6e3080d5b260e596c8a9a71524b6a83b88c2703f42a496d30cea184c30785bd045a5314a69491d8b822472b6cc6130ce5247607e891d0a355b5eafe804708d21b1c3f256d58a9251b22e2c22d045e186c2e256d38a9219cca368930ada31be423984b49b43152407e85f5129a11bc498851912323682b67c5470ce53f069c593c91026205430d8fc08ffb1ff43395437a86e079a8e8c337073113d619c84f4a333466409991d0ad9b16642cb8340ad970e9c21746898d121e72b54c8150b8e425aa06c79b12c93b76265940c9da35aa476e8ed0ad531564b5443ab80fe0eaa6d4c55f1b513dbe2fb81c108061f1ca9d8f6f0c260f52b64c7c707a95b1e2ff942ead8b540c4c343ab875607aaa36c919271603f4117822d0b9251b237ec6fd0dee1aa2b61c4cf01895b061828df2aa6f1654a9b555f8abe19d2765d55f12612cde59b85491d952cf659e8b370abe3b42b5fc50d0a12132c2c44b3b8ab6150459d4b3d8ab6156459e56bd866e463a9c6c27127195aee26585308b67142428585b329a15ae632085a4ad6f16642cb8344aca3132cb288534ad6b3d7410056b38996159428555398aea1e0a39ec4cb2a71116e2c986650996159439e845aa8d71994a3554e392324e2c30d861729c55ac622e85b6a857156c040942aad5f179403a54dd81fa53742e4851cad5b0c0c0419168ac1f132c2b09506a89f132c3a1944eab7b020409f451991464e2c48d89312b7a146222dc45b2c1d1ce62b284cb0e7a19942388739289e114c9aa544f8d52200ca2756ab898603f4a7155bf84525374309891912624eba95dc8a32716246c49895be891f150424795fa9dbb156476e52a3a30a4a8c15492baa6c719149b1850ead53151c765544b8bba0744a2556a79b865a961f18de6ad471cbc63156a1832e16a2b4fc013004a06c2753c3e31d4d3b762a08edcad3b0614b4dc04f03715a66498938b26862e6a7c5c0511f1557e62ac95f8ad2f156433a56958ba614bab49c6cb08d157e649895f8ad2323b44a8568f8b3218f2b46c1d308395a2e23795f912622464a70568987ca37426fbc3e11bed5446a8888fead0f0f946e6555daaba2efab42c3012cc94a5e0d19296ad070f946df40558c1606ac02a439f84e209b41cf4e4b87ca392a66bc3fb19ad577eaef876aad0330b4b3fc3e51b9559f61578d52acf70c046065679a74a2efab3bc27104de0f4ab23c5772c8d51be3df946eaceb066461d5673862a0bea99ec7d70826542c1cf933d07b959c602481b2923b24744538228a7a3159c9e8566fa7b614329ebc06f27ad1eb63d694baacdb018c014566b8af6)) (q (ReplayFast.packedGroup 6 0x954205840f174e37d471d8f8318610cf651289028647103418bc8391bc5095612a81cf049a5184191840b081a103c1f7831714e228cc51d8a49138a1f1c3f685f10c9225fc18b884314b50c5e12681cf2802063419e825528c20c8c205840d081e0fbcbc48a37147e29cc52589c90f8e1fb42f8864912fe297c87a9603107a0c5c52a433d8646166c0e7824d0816103420783ef123e1834a00825504060cf40498a0b149e5c844218a53183e0f8c6df4a5394a630746e58dd10c9217bcac84a53af6a0f8c5fd4a4f804e06e2505c1cf040641fc0498dd3147e37046839721292e0e8c94892d5256a5c141589026923f009400983230b36073c12681b928010c8e48f824d039e3674205840d081e0fbc12a8a4f0bea0c8c6ee8e2f1bde1f1c3f6897f0c8a30aa191c255049a073c6ce840b081a19a42c995f10c0207fc101931d035a069419e808d2cb6294c4c08a331476282c51597b525660c8c1d181672529294e51f89c907c628ba527d4611492292c4c08e0c923f09340e78d9d1086296c52f89811c510c5e324858f0cba28fc5398a51204a083448f42559c1e293c0e7824d28c2095418b8a531c16151c7084a538ab215047114255849a073ca308a4f2fa6294c29b840b2e02385412a8d7b0a8237b461483e32f12371a70ac1432699294e524854114a5293e29b81cf049a518420790f5022608f431c82130a5e14c42e9843f08ee41743508a4914b61d1c2a68317149e05c40738a209c1f14dc1268e0f21ea044c52d8a5f08665c02707c1cf049a51844218e0f1c42150c4208e3084ab14dc0e7824d28c23674205831102e2044c70a825529ee574c52f8a4b2c0614e452855d38c1a093429b831102e2102c0e795d303fd09561888113039e102c5298a551c42181c12a95d3970e5bea70ac53702ea024ca3097d32d26294c70589810a9a3854ae98508ad2714dc0ba809328c25f542a08a491302574eb4995d308d15f5629b853b0a82142470457d39496150452a57d1888e244abe7d5670fc95f3632b946aaf97151c3979734927308f431c8938af930714be4543f885e50fc87657c9810217e41d488fb03d5515e18283f92d52515abe3c0f3268952ee15392d68f571eaca5d57c5ad425e84344c6bb0d114b7e33b92deaf875dec3f257c1835a16ea9c7c8a3271d5b960d6979a914b072c45296d88a3f152c28f56a9a7922464397854b2d51147e1fd851d8e5e147407e851e923f130c443891ea88f17e4a2352c9850a5b9244ec3a911394a5694a82a525915efe3e785eaa6ab195c9aa57198f225c62bded2370582488a948d29125aa4ad4152929aa5235ef494882ad25115ef615382b925595eee8b19153054a4522a2ed45d24b51f6634b87d906860e620efc01d004e077c95f57b9a56e0af495557b7845224c42e0866eaf6b0c8c1d192f4971302145c45535840e17cca9a57b38bee433abd8c5f7038a0eaa22dc65308b55ebe27f94308e9f14bc3a757ad8c02508abd5c37906895b2e17f96ca9237093c9b848a387f63f0228ec8a71312228c48d80fd0e5e1472bd4d231244a0aa489b57a7a15218ec46857a584c2097c0e794b0a6a30fdc1d4935090af52542f548498fda204a343c43b0d76112c482890910921e74343878910ae211ab9ad735208d56463e39590af471d5c3b09104a9771fd4a5d54b9a972420abd0c1970b4d5e7e1fd94869d973b2c6c041c380b2070c0f3579d8622093421c43d1879e0f42b50c6492d41226e0cb85f311355e6e3dc96c6af330bf421c57978c92065c11157958caa18f2bc9c217039e091c11f57918c1a0802bc7c1cf048e41aabc6c7b32e995e2e32b9650af1318345c356ab8a7e5aaabc3c7b925f55e16ab38702827b04f433957838e26135a47dc89311f5220644088fea9df195ca7757818c1212f2bbfc5250e955bfe36496ff07a656941b4879127b65bd2bbec6c92dfd5dee2f584a104055de6138826d07295dde10b87ff082a0f62bbac68305295dcebb99289056e4a8abb9c27305864a8abb8c1cd03465002bb7c2f11af15db68278ab497172e2c338576b824e079ab32c2072cc95da6267811c87bb09c413783dcaecf165c1a144ed89da1d4c246576583a60e7410181ff00ce4cba05fc0bf02395d8e8cf8127226d5d869d680d89587199c561575f83a24d92069c4e901a53ca635c8f28a8970734a25575d906e361a9e1c41127855d6e36c956709525d662ff846892bf1c0c3e7895e81d717cc0e08207033a55bc1ad80eaa92f073c101905d029a525aadbc215047947ee8fd83652b6d5d5e1b19294aeab0d549505753830a4cb42048342aea3024404b941780524f54a0b574f848e35caba6c65726ad5d2e35488030f520cd4a805749839e092c83557478f9e0e62ba2c1d307315d0e2a98672ae834fec998804303715cfe34586dd0f861f92b9ed70b04855cee0dc8200ae73528c35456bb8ac65aea9d9c7cf27655cde039829eae6b5be4498536b83a202449b5448f8bea11bc247573381c203a4014573187c235e2b97c8230e953df62ca85970c6218cc7be572dae5a47ac1ad91f6ae5b0d641b2926c8f471aec3d1572b8d8611a2131c70904c5500e252846290b7235449547a38b46500c42d87a2a00b401c80285eaae530ef41e19242ae4f02acb92c70905a94e6e36e82a1054601c42f548d9a736) (q (ReplayFast.packedGroup 6 0x2a2e4df89a9143e07141d4954713f5287e21e8015004e17fc3299423204e287a540c4272a8d287e3298fb88ffb20bc335898510662954ad89625148e272451b8a672686151c3fe4a0f920e287a4fec4410b2a41ec34849d5832e07a24e8cd81136d1e160ca8785150126d60e080fd0a92335cadf49a58c8a081c2a480fd19ae4d2cbdb46a3823a457a348c69f0d461a643488d74933f06340cb959d15a5147632a843d002a009c28e85b68a7f14fca86499d9fda2ba24cdc247039e518228ec51d2845265eadd94e729e913b62a39047126a2e3449988f50c8217d423784c3088a13b4b45451d8f7e06c2200c57b2c9d0ee61279660842344e4523883308020ee410888391375084652a95d30772084428e89d50a9217dc33a89312792289c7e98401131a20e44b9c125002a00745468dcb081a076c3049747013a25cc07788410b11263641c8a068a33065c52b4401a2722acc4ea83b9227226d42fb821114aa1524ae9851d087a57fc5538641208e146449889f52792289c5418dcb0c122a8420089d0931717bc9b449739376020456048a7ae52497228ec9bd15ba15244f285f7087a0834a0d83e312662a0444c87850b6a25cc5658aeb018e14563d994ee8423084428a851d2d251e1621e818d032e388c56a46a78a82151c4e9949713bd14764198515842244e455a913910522aca200c43d0a821454aff8ab284230ee4ae9913914aa10f43f68401155626d44cd85f7042227d428e8a830f8e0ffc4e889852b262abc5598ab7292e57fc28a8aa08a3b19a455581db1b9640943048aa10a82274428acaa70bee10f4106819712e6427c86180c71f3e1e6ca778ab284230ee489c8401136a574c1088aaa880314544ea84010a3a20341dc95d314aa005434f80270d3221043a286a7132e26344c5899f03b6372c33485470e5e40943048b1f036616240cb92188d4f27b451b866903b657d4533902501e6151c397973514ad1456200851d13aa26544e495d314aa1fb42fb87c707fe2614ac986a7038a19741068ab7275e24c449993c9102e14543ea858f13b2093412a90028d4f3e0c4ef44018a3a574c52f8211880208442fb8b932716229c498898914aa51a499d8675156e536228ec3b913610ff61e192ce87730ee43c283fd04aa1a9a1fed5d3130a14741dc8a55141e27f428e8a0f07fa574c1dc898514aa2a2c4ce898b14462692545d4df114e262451396d315b927f64fe898d1412152442a4a0f90661e12501d2a12eae0d6c95043fd87fa0ffc5044785a2722954ae9851d0772266c3c289f5039e5db45558549130a2156b628a268f0b2aac2a483fd0c2514761dc860d2ba644e452a8023003a14744cd8a831f66372c4fa811b04be1e1228ec8410a391a9e011801d0492073c08e82428a3b0ee430695d314aa165421f86a715ae2674545854b1586372c42a8add13fa0fbc28e46a7877218341dd8a55002a009c011801d0d4e21546f08a0f132e152c1818a0313e220cc12481cf29ca090c547807701e61cbcb7c95f29407184c2008833151d215634f86a30d321a440e987cf1ed60e72353c43507de295400a8027004600743538de1132e152c309825513e11a9e35180270d3200740e98fb30f9e4fec14f839b06860d9c42a43b98d4e295489c95d3077227764208a6693b310f400a8027004600744fd95ff14052756ae98a5e930b54dc4ee8649159d1a9e52a8aa312621a9c2a38985208e5592353c6a72ba65b7c56e4985954624c4b678a548d4f2a8c49895d314aa44e41dc82510c1a5bec2a390472aca19b482186a7098626140e98dcb28c227dc51189d2930b2a148158a868d4f289c2a390470e5e1a9c336898509865af44ec89d5294e274ab5eca232e02026481596bd1072339ab80c43d157657fc56056fb90722b62b6fca552272574c41983b89547295455193c90c1a289ca348401146e372c4f6569390722baa551d5d314aa44e41dc883910662baa1dcc43d15562accaff8aa70c820ee4550902b1f7a2a8c55784c3208620a455a43b9955610f455995ff154e19041dc938b27925b7cb4989f4adbf18346e581cf1506289cbb643b9955615041dc8aa6ad27537ca918a8303a65db245ec24f1179574e89c8843148d56461fa9468aacb191494a49b7abf619cc4db85370a8e3d2c4dc55378c8a190494a504f839e413a55bca550a8214dc55b8f4b1581536621e8ad12bfe2b92a4bc5811e9551a63f6872f10254ad621e8ad52bfe2baa567c43d159d4ace39791f4959f2b64aff8acea52b10f400a8027004600744e795ff13c544e61f089c89f1f10f400a80271f1e40bc813c7b9036138463fc8e10a04b17fc3e792be9c4717fc3dc85ba9c2b1f2ca19882f2b6138363dc8e0c9c2319a410b95369c1f56c4b124e0d8c025f02705c699003a0a7a6e5c7cf0cd2076c95f4d7b840e5364a8a4a538c6618b42f54a4fab9e170a524c6552845103e36496de86470ba47b94255886a0c8c4218255081610342078a49107237d47198e3b164a378c513898728424cd45d381cf280206b461883e31b9d29264208a48864721041918a49907238da191c40f064628ce41c8e3a86470954205840d07de0c8c41c8df5164a378c71687ed0f8e17bcab24a0b906e38da48fc1292229240e89a83c3227120f60d6946884ab0954191c843107238ca12ac8390646) (ReplayFast.packedGroup 6 0x5be4828872f0a3314645254687849a291a309c669087a005401393711b964f0c8af8fb302a617fc3048a2f036226c44e48a571496065490a45498a76190c2df85c70cde539ca0f453f81e65be20efc07b14a20eac0ef8211905229ba0efca6714aa27b40ef853b0c8619cc4988a472dba29ca08dc09926d903f616382c1228d03de03d8a55132a03dc07e811b105e29ca08dc54913da184c1fd8841148d03f652a89950a9219ac21e843f0b0e1a1c108811b01fa27e44ff89f513b220a418284ed208e28244fb89370e5e182425a89632a51046e10886870cd6161c00e8023023629544ca85490d3e1a6435188290e8a47843978a090a7e2b2a351c66b13fe2b1429fc25f0a7d08463438a55132a084454e86910f9615245038613123a0fbcb0446918cd62112343c66b0b0e0074011811b14aa265434f8699107220cc3a2868701fa281a343c5491fe2478207bc0f703bf20e434840f7948e01ec0ef854114aa26542a4866b087a005434f80230d321a44aff936301da03dc1d585870e8a1a1c33989310d462b1454383f92d511a8e2a489c9019a3fc48dd4687802a008c076854915962ba44f280cd1fda46ea1d5c8350d21077e2a08a55132a1524335843d087e20cc3e5882f1052413ca19858715ca2acc56489bb0e4e0c142fb89972b7a1dac56086eb0c1212d20ddc609097503de33493711f66098203dc1bb132a29540dd866b00f603dc0ef83ab0d0e097c35189e5134a21044ce46a38376077c33580f70d0e097c4208a550f0a2472343c0f713d90eae419825e85471f1c35341df94aa03dc0ef801d0376008c08d86991f363ecc15191bf13da28dc2a491c50702184a0efc0fd13d903de4fe854080f726c403d81bb003a15040ef80230d4617dc52a85490cd626143378935112624c400a8027143e06cc0dd801d013a11042ca854103be41ec32e80f70ea216241d581c514ae163c34389d308de020487687d506fe45c2343c1c5126a224c0cb944715810eae00a80270046007454289cb151202040cb912c81ef005401381b3003a0274335802301ee378454289cb151202040cb91291082098207bc5f70a9219ac4c2866f126a224c498865d002a009c011801d038a03dc4e789d313be163c237882f0faa1f1c4f240f7838a17dc07b819715762b4487683a910822a9a07bc1c5288e07a455e8841154101ee0ef85f714aa152433586090ffa372c4c2866f126a224c03d8de1038a0eac50a407b8bee29542a4866b0a82077c3fe86091b9626a44c2866f126a224c499936712624f2434f8699037609844198745081600540138a1f036611fc220859520f6136421e89b50e5e5be407980fb01ee52c40de89e3133e2b4c4b9921703ce5a84bd9898d00f6186c34349b595aa27945478197141d26a60ef86091b961ff42a085f714aa15243358015004e008c00e8985143e19bc0d98935112626a44da89cb2f6227024dac19715125ec450949a994aa3854ad88ff123e91e163978a6683bf15040dd866b14aa00540138023003a046c4c28a1f04b606cc3c286090ffa26a44df89fb032e27ac7e387cb1c1e077a4d4c5f70a9219ac4c2866f12624e2c21e8015004e008c00e80fd136a0704b6a951d238e46f439383ef040e273c4ef85a30e5e47344f287db2a151e162fb85490cde24c49c58015004e06cc335825b003a02743c281c12a3a368410389d28f0b27dc4df89fb01021e124c6c72f0f8e203a3fec5751e951e160cb91288d4f1cbca5c41bb837615061088a3e88070fbca8a422787f2425a0ddc9c9080606ec2a081d30c1a1f3c34c822708120944a8490bf073915067d9861f03a6183421e844127f65794100422788061ff42a081bb1f66187c815843d088206341138507018e5f4cb8742278cd610f400a80270af636dc0dc95ff108906ee52a866b13fa1ff44c28541139227444999367126206ec12e8015004e287c0d9840314e6089c2a397d30a33525c5334227844e1cbc4ee42279f825be41138a57136217bcb5094d70f360d6ca288a2e837700543fe8027143e06cc52a869f0d3206ec2bd8745139229cc533872f23ea14644d841bb802a1ff40138a1f036619ac2a0898514aa1a7c34c81bb0e8a1a9c4e88933126a2264449898d0a8e47bc93e872f0f0a26f24c6c9b9131a2b42353c6a713ca277c397927c8377287c3358985037627244e88933126a226444989bb14ae26362f7820703825e5c0cb949f03ce031c079807702d9150633589fd0ffa26142018a55002a009c4df898d136e27a44d48a1f13f606cc0cb89eb292e15ec4fb854123dd27ae5048a550d3e1a643a292b313fd27a621e844120563ecc99889f70c3e01dc4f485f50a8257ec28389350af62e344ff85ed8dda17b24dbc9fd01ce27aa4c6c9fd080626dc4fe898c936f26fc33589f504ba3ecc14183e513dd100e3fe8015004e008c00e89f1080627944e5866b130a3c8c94a440393e219ac4c287fd14aa2a2c2018a8d037626da545c207151e2bac95a93cb07ee20e455a49b78cd6261421e84031bc22a34545872f2bfe2a0c9c78a888807081c20190d3296e3dbc9e585f5126226dc8159700951720e454649f18ffa27f452a8015004e008c00e8a0913e22a2c4c689f4951719ac4c283f9151640ac4fb846f0a8257ec4988a0712324f240dd909713fd1ff64fe87fd13d9)))) (q (q (ReplayFast.packedGroup 6 0xa9c01d89b9115e239406383199fe60edc212842d20c2058c17c831886d7164c2cc804306d606e2146c28d0c6a18cc2c985990bb61774190837d07360f6c4f98fcd0086281e0d981f51fe527ce2cc818d044227cc61a49b98076022c838803f116221944378001054e3cc402d86f301123fcc798848520ea1bcc063803f04e6164c1c08169147e2c7c7d284452de10e061788cf6811722cc49388b110ca000415382730b2616640458f6d006e26e41c08a071e610e062c995fd20f21b4452f8381069718c42c986210695297e31985930c42129ca7c82f914ab202c6c34a0780b61bcc1ae80871f9a07840d946f3824e1bca4dcc001054e011c0288f311f9a016c0f1835d140e1bce0998fa51fe628fc830434b8a161192045c8b3124e22c443282a70b2601343799075069641e4afe972b1e6211fc018805b011626e4525c1e1116f292c7e646f3809a164cbd784ff20f21194368838188fe1bca1a5d07d0da21d7c377403b852600ea000c00105271ae483e4001800222dc45585db0bba0a341ce834b00770a4c015803100763cc47e6829594aa3fca000c5db0bba0a341ce834b20da0e04153859314be2144454800127d20a5483c867b052600fc01890710d7f57f47984001854e164c000805b05260b4c79886bf14cf41e4afe907086970d1c1a596cd20c9297e83683810bb61774146839d054e18d431985970b320d5c1ec834520ca0ef41928327000e5dd252bc0410b2a1664059966c94ab164c2cc8a5183ea06ca525c5930b3259c2523cfd103c63cd22e8c5cf0ba10d76154803106ba078c7a68292947f10c40a8823b04be20fc18f4a378f02162a506c4e921cd280e345868d0e8d27ee27290ea93db0a0417c401d803a008c08c49258be22492293c6650bb2149c31e49c98c6214b24cad1b1132a46ca4d8ced3088a3b8a4cac4e1235d2616baa8a02925719dc2c54407880e0be2416d1fb06b20d5c1ad92008fa74d3c20c43cd851e4e5449543cb879a0f2a2e1c8450fbe202a1d5c7d3281108460c281b283bf58a4590413d842e547a040c3ab002b077c533807b08821a7c21f869914be00540408a4704221d1c4fa8a730a5a03cc089856d13da292c2e295f88103005452f807b088202044f6813d0ada43e47df80f3136217dc0e0949f139104f604089ed002a1a6434f8a5f00f6110421f8a4b0bea20cc3a389f514e614b40aa81530ace2944321953b2a4628dc51f809d881210e2040c01500f6044c537401580f6110434f843f0d32283409e80150b1614b44168746802b28344c286990d3e299c09e8a6f01e629543a38a7314be265452589c1127a220c4e4893511262e34499936712624f242af8015004e00742e18a851362027450f808114ae06cc0cb89fb225e1d6ca244a8580f619947d9908d146e289c51f45c3827e170c03b8687136129564198a0c930b2834011801d023229ba09eca67132a2a1452f899514ce157c03d843d087e182454380f31392261452a813d127a03344418a51027e1584aa04a87941a29be4fa882d905a29ba506ca5f148e299c03d8665150e295c99d8931127a4e2c48089c915123ecc51b8a0d2686367c4f683f9209e29ca544ca2f150e295c4e48015004e26c40d98261032e0c7c8f34a87887a57fc5374a858606283252ac67314bd28be5238a67060a26524a1c6ad0d9e250c4a286f0942b1de4ac147a3807a1e8a509c0371e51283e059906e941317e4a154a07805a40e230ac5ef0c2927fe2f997a09317190c4c549fd8286567a4fdc5f32d4119861b0866093f30114b7749f78c8a5c424facffd00f527c680c807a93df0bbc6b049eb818658523dac6530f6927a63a0944e93cb195c40549e38bf252aa4efd779278d16ce32a85b293bb1ffc99e49d38cca59424e8c1cb2a41273e0739672938317d4b4b467f87f619fa4dfc5552dd526f60e795f11afd26ee40093fe9373078c04549b78e12242c4a987228aa315442ae871e917f106c12a842285a31c3c45f82d0936b208cbbf41a19296253c46a93990342000c13e49a9a53a0adc943499faf5226a44cf922293530abc15697ba934b194cb58499f857248ca4cec99d133e4d4c16382c522ad267e4ce915325560b2495b499d933a267c15782b122f1267e4ce9163056e4b5a4cec2ad056a0acc8b449978fbe26364cb898d2dda0ab415a9292932f265cbdc82b905824aba4cbd287250a0b1c945498d854a0aaca5d497f8cd218f42ee823e92e709bc0078023017a4dca4a0d27b09d249d248ec6b92c2122f6af388bd0eae1d6c93f48bda4aa1d4c92947fd82e22bcc0b547f190e6219a3c2c1db2ae10c2618493cd052111f623f847c8dcb19147bb46a78816044ca9546a381ce15ec20087832bfa05ba343c60d04925392065c6490196066c111466f92821fc232ed42306da16da30ac1972935184e32a8e108a835e94a954519840e08b203dc07b03bf20dc537407b80f6297a07bc605117901ee0ef807b0a823854539407b8a8201ec07b81df14a2295429d864309861a1c30987c7287a1f1c343853b0c86197439786a30bee0714337897f126218543ea846f0a311a8e35185f50a76190c337893112324144079978f13611a8e4d88a671f7a292a309c53b0c2628da343c53b0c260fbc3518a3707f21a1a351c53b0c8654ac37289b101e617dc33789311232) (q (ReplayFast.packedGroup 6 0x4184834842d0b2616647988265036e3f340f18359175909962c985990bba173cb9d419f8b2e16641a19065033e0a2c7b682d71e620004811804b01164184b8290790592099218cc5930bb2173c25d84bd09fe53aa16bc0012046012cb83800120465054003428b8116000481180c705163cc40228cfc8517165c2cc834320ca067c03b8001204617742e7906904f63f34100822103c62d3a13dc5930b325a6a132d07900ee000481185d90b9e4f6c83884bb091234620cfc00120460d4c1aa8fcd2efa4212045c001204609ec83e82ef1eda099479886350c6618c43109069033e4214405835b01163474145836720ca0f6c69b83bd20da1bcc5878ff302d241d428584e51aa90a2e0458001204609ec0cf86210c66202c1778f6d20163f32045c001204609ec0cf908520d20d6c1328f3105de3db4016826b0c62176c2ee82b30596411483c91270dba1b147d2808b1efa049c054944d1e760a7c0068289051641b41cc842706ce32741108fcc851716ac41190f90e95067e83482651e620004811827b05de3db401685dd0b9e5df47e6820106b208840f18b4f16920da415982cb20ca411483c971b224e22347d2886d024e067a13dc2651e62000481185dd0b9e0b5c1458fcd09023db411090690402078c13d8b4885af421416b83078002408c02785db0b9e1abc36287e485af000481185931f9a4e8483885a305ae41e46b094131ed90b5e7e6800120464e8483885a304ca3cc42c985d90b9e1bac24484bb1b5909ee15982cb208a329c83c426584ca018c0009023008a053404d827b231628fc8368fcd04d6295c7b690690c6a18cc2ed85dd07b2088416b941506d241941cc837b077a310a16bc2650002408c13d8fcd04d6295c7b682210c6618844058c3084f70994031814d218e3fca132c0012046176c2e782652efa09ec4c787e484f7000481182652efa4214834804504d618d431986310b2a164c2cc862105de0314405802906b6019c13d904520fa3db48348001204618c42ed85dd0c4241c428684e91cca0d9c1cd906506fa3a42132cfa520d20004811804504d618d431885950b2616642ed85dd1f9a0b5c1778f6d018a41f40548035044200a402b8067208a0994183941506d20e6c832837d02f22ffc4e6884f056a21ac83c80d92bfa13a483843078c66164c31090851016304464282b50b46299a16bc0012046176c2e78f73131e0a4e36487e484f753ac9e284a70a15067e05496f281171dcc7be403b8b2600ea043c5a309d236ba000d069000241140439061085a0ae4045819f1156232c183906104ee449c7d24277824a04a409681311eda3cc483a804100ce3cca0cfc08720c20ae41ab829304ed022e0439061057210b41ab90790d6609dc45588cb27b241f2043c19f0116021c84086310bb209ec2138ff320da28fc3bb852f05a705a418f427b8bb218c404582731af20be4aeb80872c624202045c001208a021c840895b1e620afc018835704e618d431985970b321ddc3a5882320da0f642138275115e23940cf808b1af20d1417c8379076a07840f188b6810f000482286310bb21c9c0438225033e09ec893934720f21b34160828d20ea14b43ac811f029a0b4a146c155270509ee0cf83570002411413d90790dba1df485f829f063e3cc40068057024a00c415f8275116221947f9808902d2057423f907506961214838427b8bb218c439385351f4a067c3678ff304f64e0c18f90750ea2144c146870720f909ee36782c102c605a4169875920e9021e043827b1e620afc68a827b1e620afc3938001208a18cc2ed882708660b5c83c8f3b11a2324216bc27b1e620afc36782d30ea21d6418f907502d23fca13dc0870e4e0d5c000904504e618cc2ed8067217e41fc36e90790582345441388d107160ca464940878e4e18d431985970b32067c043906d07b2109c045834506f20b5c13d90790582342216bc3570002411431885d90a6a449c83c86b30582101413b40878e4e18c42ec808706ae0004822827304f641e416086cf05ae1cbc18c806720fe340c1c5832986de3fcc0b190c686330b04169c6b306ae3cc401882d31166249c37742d7a0f20b04685428d85821acc1ab8d5d0f0241d483e8cf704ee0c544598b0912aa249c2a886f084f7000482286dd0efa42fc79882bf20c63442043c0870a69067e21b8ff2811741b421385db0bba41941cc83bd06f639ca01dc47f0912122c83894ff20e9001e2ed85cf0fc900061ab82930002001c01d8087947e3fca01dc2a704e60b5a003c19f1eda021c00381571fe5001e01d800706fa41942cb83790b320d141dd88af11da022c830842d07d1022e153803b011641c401f8fa504f642042d58000810f0a9c01d808b20e200fc7d2827b2102017c000819f1eda22c44328f31051a021c097812d20ea3fcc83084310ef20c7a043c2a706ba292c043428d854e164c2cc812506ba021c7e681e12ce1001e0cf8f6d007622a442893dd054e001c798805b051d001e148828f0d06001c02f83291f4a41941388a56833f00ec45788e5054e09cc06389b9033e0de418c419f9fe626e4139819f0b32165c146906506820ddc021859314a1067e139803b116221bc0459071007e26e4457888d051a419447685970b320dac1db8fcd06f208841a283bb07ce0ea40cf800901b213a483e43b784e6) (ReplayFast.packedGroup 6 0x40fc875910110d657f49cc8f53057609d2148c59321e643dc81b8a1309d204cc87395fd1e9109e60638621059a0bf417b86310a16305c13c90c909ca430213cc2c719ed099619482cd05fa3f541108265215e031c3188621216a0bdc2858f5084cb0ca41a38fd500764f4c85580ab04ca5bcc43388d5216a098c7d685250eea5cba13bc2b117f5099609281291f5a3fec11d946280770ca40558347007642dc7ea8d5b0442230c47690a7085a0fb201dc2cf0156164c1b4803b1fae433486880350442356c462886f01b2136413294eb217900ee01d82771fce416c11082ad17f509de01d82cf085a0da405582cd0b26356c46288d510de232416882771f96417c82a80350442021c18480d884ef0b3c21680ab1ab6235446482d1118222e413c827f059a0d1c2cb85990da60ab4b3e82910f3e35441bc8125026e015c1a283bb12ee3f8413b8f331fbd09e601d80ab276a3f9c7eb8fcb1ab610b436988c11af222e47e28279076b10d47ed437ba1a2168c85e42cf859a0bf406382f1059e4ed47e442cf80760d1c19482cf015642dc82590291ab60a9469742cf806e0b3c45482d704ea0a9482642cf8156165c2cc93dd11aa356c866905b0572581c167868107765eac148403b865200ec2168fd7214e10b48668221006a10b405582cd05fa031c2c98d5b118a21bc06c84d906f60da4a7590d104ca42f21bdc2f118290a5635e827c80770ca405582950dba00ec7f38fe11ab6235446482d11fad00ee055834727a60dec1dd83b51ab600ec46a90b111920b4485343b58b2e16641da437b868e25da14ac329068e0a541bd83bb12ed0ed685b947721bd0dee055803b216e356c462886f2de604cc85f8f38807708841a393d3006a02ac16685970b2616641a2838b2172437c6ad88c1118a23549cc886f11920b5cb7980d905a240c409984d921b20da47a094eb21c600ec86a42958652165c2cc8fd506f60d1414a838b077e3f6a1bdc3291faa0cb414e429581563f9c6ad88d5119223049cc83291faa0b341a385931fae0b5c1688fc91fc20da47f48295010e57f47ee4329878618d40638633059a0c841ed83291fae10b417e82f72a850ca61a38221180202ac1678977118a0bfc7b0431984760972189c88b2e350c261bd9052860f0ac481d42d7806e0ae413a42d1858e329214ac42d0bba173c100829512ee3c9214ac133058a2dec16881e31fcd021e01d8443018e1b1431885930c420bf428680871ea613a414a86af1b5e013c2d18f24852b031c17b4087818e0bf417b80c70c42110c318850d0b261abc67b804f058a3f5c04390c884ef000431a86331e4a0d9c1ed8f390786341a132c5a30b26088461541b783c209920cfc1291f31022e0928129013e018c7cb403b931e01143cd8443018e000431986310c420bdc286880b0076022c38484e90d7600e405589b70e46112c4a5895308fe2354437972501aa03641df812507c23b5c1898f0b1086157421984370b1649ba045c0c70c42110c318850d000218d431985930bb617747f190c906ce0f6c83b90b50736415c1e1837d1cf239dc22284e31cea12cc87b403b8c42031c22186310a1a164c2e7818d0b4600ec1108c7909c643dc0b3877f0966028c495950e8077168c35d84e9136e113a000c08b20c2000481186350c66164c2cc85dd0c42173c0cf81b7009600ec1b6836707b641a421682d710160c2413b8295086a080c0d94295836e0004811803b00960a5216bc0012046067c01d836d060d00ee19481b7033e022c8308001204618cc310907d20d210b46bc827710160da416b87df20f20b1c3b08d45076a0c64798803b1a750ed6045906120f21d840009023009609ac2ca85930b3217642e7806700524a9c04f80e108fe519425a89430eea420213bc08b20c20004811826b0b2a16646a382c7055a0b1483c90451e62019c52b92a71f4a09dc59f437b89b253aa194cfcd0002408c0cf832906d24214212906906f60ed483885a3076f18cc2c98621101638b21dac0012046067c1b49085036e0d1c04590610b2e164c2cc94eb09b213fc83e90750d6a1d8c392894f12a2238c47683e907760d141bc83b5058e0b1435f907886f741a42c985db0b9e078c798837b20e257f43f2437b9fe606dc0f18f3102ae078484280012046012c04590610c66164c31085a31016026c6b28067055a4112194cff31f9a067c8329069084a0d1c21a906d06f60ef41e2892c8613419483485db0bba41b41cc837b077a39f20dbc3090116418483481b706520ab483b904486530c242c981b72bfa41c48348f6d033e000481185db0bba0edc7e682211816168c8428369065241921dbc00120460c240228294865341dc822839b1fc906de0009023061201142c98599140e022c830906920f20b1c0db8f6d033e000481186350c663f341108ff3000e0da483283db18020ef419443099e62022c17b830886d708841aec1e316910ca621a906c8613022c8308cf7058a41a216bd06920ca022c83085db0bba41141cd828b855a0df46904265829652620dbc08b20c241a421682f71af1067e00090230b261664b4d85990b2e18cc31a819f07b60d041bc83d908120e2c82281b71eda022c8309069085a3f341ac8221187106de045906120d210b41568001204641f40db970720f21d843688308836f0004811804b0116))) (q (ReplayFast.packedGroup 6 0x17c01d808701aa06dc1108fe71fc6067c36786ad0322251446941b7981e20d4608419f8b263f9c7f18fdd0d9e53ac9e284d908fe52d206ac2fd0ec2442a045cfe3221e168c8754087818e09cc01d805f036e021c0cf82cf0442303c04590eb01aa17742e78f53219208041ae408b89d21d5c87740878076031c310863104e61434603808b0442021c79241b7836e031c139803b0116067c167822104ca03562c98c0b09d2111487b84b31809022e02280c70c4218c4139850d0076017c60382211fce3f8c7ee8fc50d6e064401c894f12a64eac437844b08fe022c58380d5029602a47cb41b7818e188431882730a1a00ec0db8f251e8a3d4c11084e9180d06de0638273010e0b3c0db82658ef6439a0dbc0c704e60b3c274877b21ed021e06386210c6209cc286803b00be301c1108fe71fc6021c7ee86b70321021e01681331296254c9ee886f2cfa03547e580a90dba4d1c7cb403b80760abc15282fd018e18c42c98621036e3f240438f2b207e57f4286903509d20becb7441b780760ac415680c70c6218847eb90c9218a0884139850d04ee42f201dc2650076031c31885930c4206dca7593c504e6142c82a84a705923cba0dbc03b20ae09947e5803500be416c06383470c621884829850d0d6e13a40c8894f12a64eac445886f10ba417c110836927e6036c60b904b1f4204cc13f971b1e5e06dc7f742658076407c15c904c83231d5c38384e90e3d00ee01d81910dba099481d82c72059099615c82bd2189064601d90bf03223cac162902c83230ae415d8f3c807700ec0008265032209bc06386310c42088413496f704ea3d4c79e82c71e9e09cc2868f4504ef13a461342758b2a1664022878a84d30b141648275044200d40638369214e43141348179224e09cc7d790bd015201649f9843b277d09d631086331016031c3188593218a09cc28690bd21920dec2748f0484e718c42c9862129d64f14252850a84cb1b7413282c505924312132c6dd04ca3d3c1638f3c84cb1b741329101058e4322132c03b000201142ca859904de019c01480bd0dba09947dd82c71f5d099601d80010d16011435785950b3209bc033802905b2252436e819100be0bf42e7812904ca44143ab822115ee30bc3c181650b02363c4fc426582521b740c8805f05fa1d841108af7185e1e0c0b28581231627e20c8c1910dba3f841638fd6832342fc79282c51fad017e02f81911fad017e01d800104ca017ca5682fd018e0bea043c2a5060d017e132822100be021c1398f9d1f420aec37190bf1e4109ce132803b00020bf40638347015204a417d8273203e284c82b408780be099413c803b00020bf4063834704ea4fcc43593992c36021c80f427585fa3e84043c2fb04e5017e0c8872704ca09e401d800104de1c5404382a5068e09d445588cb116221bc45493dd10e6017c7d7408785fa031c7ce93f310d622e4043903b02070ac448b40878c66188404382fb14a9017e054812900be35349f980d506164e8c1478103020e1b549a184c30a7a531428b42738dc64e42132c03b000209bc38a8265032243147eb85970b2a088460a82810d521b8c13b904c84cb165c2ca86d70d8a1aa20c8c1910076000438a826f0b2e165413286e30d520a0436483c728a25722132c1910076000438a826f0b2e165413286a905021b141688cf684cb064401d800104de0d1c2ca85990dae0b4416b83bb04ca3f2c82a8273085a088401a88ef11da21bc46793f31f4202f4a56827f20ae00a43b08063061e04cc797426585ae1b5c16886cd032233dc168803b000209bc2ca859904fe0b64014826500c62fec1108fe11fc63c9421687610d5a04cc18788cd128e1bba16bc6d705a200ec000895905ae099664c8f971fc209947f142d785a23f2c82a8fa120ae10b401a82210ec24fcc434906685a30ab4163905483230bf406382fb032109ce7e5842d04420f9a132c1290ec2435a0cfcfe309d23f720c8c03b00021c5413782fd06de0ddcae4832d09d60a44043c5970b2a549201dc03b010e1dd413282fd018e0b341788191183608840cf426584ca0da416682fd018e09ca148c98d19ed06463a88265059a0bf40638191033e0da4139c6330c42202c17b8d86833f09cc043803b01560d1c7e482d7115223547f1972504c60efc7cb89b51fb506460c882fd018e0b3417893b48323031c16682fd05ee09941b4875104e6021c01d834704e202ac16682670b264f4c110842d183235e40c890e30b464e8486a41918b26088460c89c3006a0bf406386350c6216542cc8435136a067c8c580c52de62bd45a5886b02d6064402293cf109d09ce043803b059a3f5c13980c704420a443ba8c1a85230bf417b4273859a0bf406382f70ea209941398fd7010e00ec1a38593205a4f4c1108369217230644da837b1f5e53ac9e281290aee2bd2139c087007609cc7eb875101560d1c9e98221217226d47d7812914264322139c273010e00ec16682fd018e0bc43ba8c1b04423f5a13cc037006a3f22043c03b010e3f7c063862101560b3417e863105ee3f8c285870909ca1d8c60b8db10ede3f147f086ad0e3e252c46a9725077e0ed4b9840878442031c31082cd05fa0bdc318850b182e09941a3859304f20a441b494eb059e43cc87f808721cd0b3e27189fa852300d40558593052204dc27184e52de6) (q (ReplayFast.packedGroup 6 0x822466c8291c6517b608993d08a5320a45d342f585ea14a44148b0885eb166c9e188cd05e914a62cd819705ea10ae4148adc873f150c2f642f5882e20a43e581db073e199c9e182170ffe52c48c394331b0606d40a2811302a2043c085815300f6277419b8029085614a45a9937d05ea014c2844b538dc60e72294c6590a5110ae7ed8fd108563f5a5a7c3e11d892d2e1f08df095d720a44188aeb16962d945a785ef2d3253725a7c207176a0fdc5744b4b95d62d2c56b48cd833a23325a5c79f16130f845e44aeb90622bac58381970be632e46c08935112607a46554b0795d62c1c1f28cc0960f0f843cf8df495d72a044188af315d62bd69a88e9895e70f947354aeb87c21e7c6f84a8183822a04a43479f88261e7a574cb9b27962e8a572c3e119592b761f08df495af0f945d74ad5aa2e045c0144ad394a2457cbe38b1e95a3194433c4acb87c23af2564c4150a812b0e1f08eba95830f846f74abd939a37fa55dd5b505e52ade0d486cc95633ecc10549bf81e626fa555c2db21b52a8e7178e1f0e5e38aa54ec69b0d421d2254cc3b12a952a3e06689be951b18dc31c83d68b830934188840d087116fe7e989312abe17042df93f09517044c03d4a898cd250947d99788950f18343f2820120ee0e72542c6452a9d046e20080e7062a15ec0e9910d139e0bdc9e2827f0132046c0b781a306ce02f47fa802894e706a413f837694df1a840144a67a5220e0252fc0990e05295613f918293e727cc4e683e11bfd27ce4f98c2a94a3091c9b849f39bde385c4e68e2d2f1a27ca527d50311fd292e07382f485271b1414946af8d5e36dc7d94a0d853e42fc006973a940f10049ed89ce93f7580435449f987ca37224f9cdc907ca37fa4f5c7b326ad27862a396f8939b20e471649c38f365d324dcc7cb104d039606f80e4936b179ca58498f89fe0bea353c24d0d4d255e1fc83a90bee255a25fc7e9055e12fc6a9497791265eca4abc947085e1844a8846af8f9e18340e987f9065a1ecc1cd837306e21f9436e81a90d8a5d2c35782db1016189c7b2494da3a25d024a3d3a70752255a155c2ab22a525164f583ca8cbb121c32e46d3a6e21b4a2f6c5f9010a17b241dc83b1c75181e303824b039e07f2293c64f28d502fe03785d90c7a149c05f4943953227841f08ab0876b393c72f43a580965c12185c3b506162d4a1d0c3a5075e0e845bc43a59a420e945be494189ca2652495c2550485249631383da92431fe41ed48d38882234a48bc43f088214b403d48ef866633fa472d55b0d5d191e323892491c755745de48d3887e234c03d48d98b265e52469c5710a5d1e66009802503710e4e1c9838b0f32436a467c019001a06e2466d6351b9108760c4821c817702ec31e48cb8706559c4c648c38382581245bc00f2b890e662ee85db073122ce17e8139025a4662455c6dd217e4cc2453c8a72f7a48ca453c8a724ce0a9c91648a785560ad49144875a2620aac89948738dda2482436c55f2a624cd2435c3e91afa5c92434c64f2c851e7e9fe9625065a1b8c3cf4865870642fa425c86710962194b9680111e05212e43397532e321a3ca9f884a8ef3219c3bc884b09be21723bcc77910cf21a41a4886706ae0d6c913977d24bd21a692d945d06a60d548f5977d24d9219e92d835923d12196b96941510b9045608a933690c70f4cabc83d890bb2174914836123d521761ab835923c5212e425836306b648a2425d26d06ae48ba3ecc6390c4e0bbcb37479f853a0a7c3eb946c8ef31de4b968785a68200442454779809e5414379c68f05111bbe4539729077e48fa369d58703b6090c3c287d9268d1b3e6828d0707fe3452366c251012607ea35fc6530bfe508a359c5770a111aae32b96be8d071a0c15f82c525251a0e96b82bb25391a063028678841709240e7973d272508266f188291bc9042610582090212212c43a45ab87f2558a2cac3e51b811546964839a8a7b1d543ae9254842306d410883708a0f176c9b7943489d7092c0e79400827b105409e448b86d25052242c6b70072112a227c0bd023910c621881310272447a218d137025e4702015c5eb086217ac0158155028e022631886210a1500ae0a885eb02aa00ac80684e5202900ae2f5844f02a2051c0aa814d090a01440158125011221ac06d82211f8902260a8814702aa0534242802b0b2653ac092939910c63c9c24584630d164d1c044448b8b2653ac25e912701133fbc0448fea890b164c883834a8113016c1548089265611fc3558462889f05440aa85eb201a17ac218814702aa18c43108507029a12dc0a88f27201212142718e088863051c0a88f62880b195c28543e78bfe17aa1e3c941234d0f1600694c6877b039c2854279aefa09e21dac19d032a2f3a1bdc00f295d0d76b8e8da4865309ac36593c52c561aa2187d75b0e050c2e0cc8c64859f1fcc1678c3086131b0c3609422859f0b3c3f987ff05e10c1e1f18ea885e30f8c6fa42d79bc2157c59642d1949e19144a642cf8fe6373a152cb15060a3732147d45f03f909e69ed86c92de909de027970484eb0abc68942738b325d9a134d2c9073909961ad835912c906de1678a0d21ed067e35c88d90e3d035611d815304bd017e1fc8e38807700ec02f82fd018e0bec67b40878d86500a02fc0870076017c06a8fe122020884bd181b681ab) (ReplayFast.packedGroup 6 0x4cecba68931127a376448c89011a0a0c041d9897d085e06f42e483ef296203cc08994731bb5205e16887d50fea0fe45d1933b127a24046cf8b768feb065c1d481c512fa297452c89a28fab2ea40cb83a9038a25f471a47a18dc24dda2d5c3e5267624f4441855f0bde0c1432487c707f216acab487eb0fd21cac344818d04425ad23c4c7b3068e0c1432487c707f21e242f7933b0abe16ac42a9569127a186c3f387eb0fd21cac44189e5179217bc324909f2a9210ec54886888f130fe41bc87b305061834182864907c22a4c54a878913ca3acc06685571a665b2c47b88f911fa4f2444c887f274e572c30d8077175e088a3c4c7b30c661fdc3fa951b05022e44a1a97ce8e530f841f28e508e1b0f845e546e787c2392a2b4c1d1011a080a2b1c44509dd14b611084ee8a3f4cec49e890107f2367c5bd43d58cae50a20bec7b32911032e0658adc82431d24baf411fab6e00a2065ce372c6e0b443738c9d02fa38ec59283050c0a198c212870d063e032c65e8de30f9e074c196839b0c3a17643188ff70cee047c090852c823f20ec08f4121ac3a14ba07ac5570be2020c37684452b961e8424a40cb860a19241fc87c70ad2081c28f9665039652dc10283a707aa21ec44b89150e4e1ca43958a19142e357c30b87e9019604846aa80cd0aae16d49a284ef032603e407a97d08243163c2b184cb2c1e14b46a7846d0be204822b4c7c707f20de41828ca31836367ca2b88f711fa33a49e4887f102a1c9c3c48ce70aae4d14ae580f3010615a46724789ad76583c0798c3519c91c3694b83050c0a10949e18b952e92073c12584eb07de53940d480770e1a364c77c831f233e492c0668d55074e3a42386c30501e600545358e1315aa1574712813f2d5221ea08fd65d0e96047c8e946d5a8fa0dba32fc563291518762f583832e6d05f65d3963702fa0b4471d93c319ae32f20bec3bb05a2163c47d8f1917c62b8c56f8de10cbe17cc1fc87c713aa07141d4889d111e22444498b0911b64f243ea93670d760e1cb6c86d507ca1e242f9865f0c92163cbe2879d0fd625a440b88510e1a0cac0be861c9347197c2c781c50be61f1c4ea888f0faa0fe41d488db2db21b5444e83870f1222449b393c90c920f9463c93a691f723ec5d349a184220dda47dc6e705a238ec4d083051bc60fe44ea83a911f5268632f86490b1e2bc44d189a1165a17cc4ea81c5075222741fc87c719491a2699d893326ce17bc4b286890b4d33ce5f38f17150233d2500c3f91402081c9a893cb17bd306e65183a7199115460e7860d0f9e2a249fd9741133616640c2855094a7294c5118fcf1d31294e6788cc91ef64cea502c5792c9d1b9e3738adc93070f8476346e785a2327430289f113061f3c50281d3284a580c129820327f65184049808d031a38dc03b83e52eba1b9c68e8e6318363992373d3d503a60cb494b839b005242fc16c86e714a60f6a502c2d11c7628145d38cd787f6081c0cb85f32ade329e1d98d12940b32744c1891b197925360e987cf27662532090c7c70cbe4ce40e581209307378c64e898305a238ec1f28a05296e23dc50583f915c3367c6894a0593e228145708cf32f1239ba502ccbd04a6181421290f528b61d2c41d966324ae0534a72498385a238ec6f18e3705a232744c18a0126a22e9a4c1c7c707f243d441d88151306224c5d389d58be62752500c7c707f2197c324858f140228145b985f3038a22744ea83a9194b223c44883e511b64f243ea93672db20e1c40888150daa1e2438597c4993b0b4464cc4251089324e5b983b3194531e63f597c4986b157495d4c1b8dda432a60cc6ed0929305e32785631b4d2ffe2a394e896131924a29915513fd1f5e3eb84171f4d0b4641782d0960f13e4280863c95d70bcc1d282f6941b00640e6951291e70bccae682f6919b20d4584469d976a0e9c5c042d190620b4224ec49d259110ae34b869c85a30b444148e3688270bfc68842d1919a283416884250856097c58388290b362bac9fd9741030a23cc2098af4960f20a456e88291b0a378c2f786490ce224c49c58829268632f2215c2d1119a2834583842a979306341108f5d2f212c1e0e785ef0c9219c449b8963127a220c30687cb084a1054a1985410e4e03cc5e48bff0abe1dac09f86eb00ee1f94583979097ff20a45924bc9860a0c045814baf831a5e425c9c3e11d85283616888cd141a10aa583c18d28192bd621283e507692846123860d170e5394349869b04da09ac52f88a707c22842506d74f0c1a1f2c2cd882915ea2bac0e9841311e60e7419b83392e7e283257ac8291b0a5d3c575c5ef0c9219c4498938b197a4d0c6f147498c6a08f2294c62704790bd652d8b8685a320c416842d787c22f12168c52905ea0b5c41482d1160d0b5e41482d1032e17cc16b8d81150224d444981e919910b5e57a8cb885a3109413087cb0cce20a416b874903b6105cbd390a904861ccc31a80f315d614ac2f5860907c2578c7618eaf05a22cd2575c11d00da0e723a4c1970be62e4a16bc829084a09843e5841528664dc48c3952b037a1d2429281971c6625f41d4842705ae49ba3a4c415230e0764a95844f2eed0bd641882f48d3b1a743a442f595d60bd42944bad87c22e725c9cb4b16f3360449a889307c207a46e942f5832e17cc17a880d119a360449a889303d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x74c3e7832d07364ecca12860d0c660cb43e787e50df61bd43b783931efa0b6c19e4881906a32f242ac54d291918562bd8315139e10043c18701278916561688015106a38ea2b1c61d0739155e00a8835002a0424168855710aa16542b18b650f9e4cec49a8893032e18543cd8db919263394651808503c9215616880150212155c41f8cf107f62e8ca9a83b31ad51fd6042913a8f570ecc693472b87de4eca2b1d79f174d155e2b185568b2b19ac5008bb72f3e33222b1c66b19e5155e41f8f168213005441a8015107e042456e4121839e19a4a8b8ad5024200a22a8c6210c6214320efc6350489042608481cf0c1a166c0ef87cf278610448af8d99073a0ce4b9f934683bf077c1688e3b1c664cec49e8901164a378c1fc96cb1a25147e53882f5810200a20efc10903be017c28f963b00f6091c0e7860d170e500417a899b031a53cc55f451f8a3e0f94732451f80f618345638b8685eb01ec30682f483bf0054084805f03be281c6c341df80f618342cd8b8713361a4c009846908022882084c015107e005441a8add2c7604249e18de282132e9c0e283a92a8e38ca065c3a9074e2e1200ac0cb106e005202fc1132f1d00560848e312d0e0b4471c933b127a24042f780cb0c92109400a8cbb1502288ca9d8ba51be61abc6f040158196005453182d10a3e2e94bc481df1646017cb658d108a3f298453282d11c72268c0efc3e11bc207b46f941098212165428f810903be0b44b4496810aa2509400a860d07ca0b44b44855103a64cec4988649084a28b45148ca9040e58cc4d5938f0b8a5b743f587e90e4e1cac0798dc70d12063410c81ff0402097c0498165211d15462f7864907ca32a4a9d8dbe83bf04240ef8594854b073c334860d048e41742a882132ac1077e28f81cf02121834b3f933b127a220c0ef915f14a203cc2ab879b12ca06340ce8201162a0a944b745578f9e457c0e78411073a183489387e483bf032c28f810905a25a24b3f81df2d064cec49e890107ca367c68141dfa67624f444183ef07f25e4c6df8891033a270c4b241098a3e032c16881df0212155c212841f267624cc9b3889912624e2c2f787b30c9237dc2b187cf03a62a1c1f0818d195a28e451e89650b4e143c10383fb13564e3c2e295150d7600e405487eb0fd21cac0e481c71225158e1f08cad2a76374a2abc42502120b44065851f0d5e10840ef933b12624e2c3d985570ac6097c42a45638f124cec49e8901126623d449885ef068e1924ba687ab195628d45188dd9040e26ac9c785c52dba154c30b87eb0fd21c9c39580f31bb61a249ac82210ac6375a3d5c7892a76367c6484789884a0fe4a978caa8aaf32fc9a182088213042428f81cf03be4cec49b8963127a220c06587b3050618341688425002a28446fb8b1307c228ec58c83050abe1e246e987cf0f561f9437585570ed637ac393872f268a37b407993e30b57188ca6844498fea5e3a084c0cb0ff2085c7bf81ed0a3e073c0ef933b127a220c48087b30c1a0b4400a9789110204240c6979100ee5d344488449060a157c110814088932c5c6cf8b02821307b40e78225267624f4441893326ce226449885ef068e19242d3843b2e9a224444b83050abe5aa42d58a311bb24d142da84492b96016408445ab8bde192499d893326ce169c21d893127924e9c2d5861b2a92293244bc5ef267624cc9b385a7087624c49e48b1713262c743e393a70aa655a43f587e90e561a22448c42507de0fe42a08b172f8e3762440c1ed267624f444189010f6610946f28b272e9a38749a280f30a820fbcb658d1490ff1f3cba247f595165e220efc0cb0a3e0b440ef87f5169521ee3e781d3150d1abea1286ae840b1f1c10247f59c6a109452d8cb90d5e0fec6ef94b711ee367c68741df8a3e032c16881df1c69155e3d989e50c661fdcab386a9063e0a047d541df9696296c00a97891642077c0e787b303da377c1fc974d1c3203342ab887f031a21ec47c87f490ff5e4403b8d0f02822204b65487b913203341fc86490446186c9d3898912021fd6b658d0e8a3f1fd443d87f50a3e59fc540881787ca32a23fac8170196147c3fa82d117522eb43d983470c922d944d689af040e585c4d5938f15d21fac3f4872b065a51c4344481797461fd628f87f5102e2a04572481796961fd6065851f05a2205c3fa87b3050619242cd887f26762a044998cab26ce1f3cbc6832d13fe32cc1b98371088a013c65881b30c1216640eb888f8c3a0e6a43fccb907f654d41d98d0e902f38d45408cbe8a3f147c40b859587c2165240bc51f102e21ee1f28b98902f0b4428f96890b3606d40cb87f5102e1094b41915f26e203cc130811307ca5f2c6e34817884a377c8af937104c2044c0a8874b1c421cbcaec92088a3f205c5d6851f16964cec1f0893d12022c64182887b085e0ecc683487b884a09841f78855863e40f241dc3e11ba5147e16880cb102e147c3348b4b07c2374c0ed87b30f9e192499d893326ce27fc22183e1127a24042f98197084a35dc3ea8d071bd60c041d994f3085e2e2c6f483ef00ee18241ce93f50c3a188431985c28fab039ca77451f85a21f543fa83e10a3e2f1240bc0cb03da205c41d8b9b2c7a032c3d98ddf162e4cec2af974d127a376444195cb00fe341241dc0cb03da205c5cd80cb102e065c0f687b31bbe) (ReplayFast.packedGroup 6 0x4a5cb7281eb25f65e4421e86230c4a361c1b98377090e0a0430b938d2ea250d440a83c90e4e1c6a30bc9871312508448096b92d96355228fc0cb084a09849b88de303b238cc1dd851f07ca063c56b451f87760d1c0c78ba687bb4f0c6ee439387ca063c5ec41d9802a076428f861710520e4c456872887270f7441495ff087a0e4c2248728872720a41cb818d0725185e414852b87c23afa28fc1d915b907ae2ff87b9035a07ac70644bfabd21f920f5d6e52bd50766065801503d614a40ec43dd905238d20ecc015019607ac71d85ff0b2619a421287cb159250ccbbb8e3307ba17ac0e781d887bb01bc295844e83b320bcaf18425159203cc13081d91c362a3c592431b90065ce213ac7cd286a200ca5142098a76147cabe41d9882a461c0ec82170ffe0f743e59433143e1ed4329897f13d25da20f5c1eb105238ba0f5cb1f084a3c4c78889f3159220bc06695e3137d032e00a80cb03d6082407b824f21ea20dc41f860515965914326827506362bd41c4c7b927be0c249db431b9bc239f47498e911d1a0fd4ad5946884eb0f845a78eb91d6e3abc1fc94ce8413246c41b883f101a109471682091bc209d41f28e4484eb19a441f86050c9a03dc12788b52c8a164c87a874b13e21ee49ef902f0d260c2423088bd1afe05844a289ed06350826127964501ee43d441b883f07f208241f28e6f1cce3994a678e628413093c334883f0c0a193407b88b52c8a164c40689f121ea1ee432e93df205e1a4c2308d7f128a5d74b0c816105f107ae0658669002a0e240f58275041212fc30b83e10daa073c1238d9d0bda1b861f28e3c8dab0f8413a8b9c8c2f12fcaff843d04ea2034212837907c20f945d58a77048e106c4de44bf84ea0f844568b9c85af22b416b4209871209d457a838904122e9a13ac52907ca2e9c1048dce83d70054065838904ea0f841f28add1696063c6e081e10bfe14742248dd2831f360449a889312624f2446d85f70f8e0fe41d481c512ae14b4b6c93a71d960e1c0f5818f097d1126aff87b10caa17fc2c986690f9e076c9db9567221a1b0c2548b9113ca4f7a13ac01501960e24224852907ca373c9e18275038a378a13ac27507521eaa13acde31b0224d444985f703d624c446d83f912ae09d4b6c4449802a032c1c485291c650e2656089f91c5a0e240f68ddc871338b43fc82171efe11245d081c507520fe43e38e2912ae17dc6c08931126a236c449838903d60abc68640cb819620c441b8e3a8197005406586170daa38ba26bc1cf048e367433482170ff2017cb8e863d14de135a36acdf70a53195429446898df21f9230bc0cb1c7517b6a128fb313010e4e1c9870c8a3f539c33940cb905220bc0658adc8413073c123883c81970cf4065974f0a3e17b41048ad68bdb10543e5943303b6457c5a981130bab4df4bbb420995e608246c0893511265ecc6e745958a5e01ea28fce330a3e5d3c5d3451f8f9650cc3938e1b1c6e360449b89630f7217fc2a9966329221daa22dc3a90766349219ec0151c59032e07b8015067a20d426c882f13e6032c4c143938a5a0f8473f40cb842e032c0e7824700be5c74af88d9d00f6147c0128980819717fc2c9857b0cd2116c06587cf03b64dc4208915f0726052c13487012c99032e71a80cb175206546e840cb81963792296c3a92b01116e50f821727865e6c3dc818d0d7e4e942218e350c8a29c422d80cb17723a3c74a8d29010a123a065c0cb2b022ea219ec4d9002a0cf430681cf048e14b441489f3256a164c45683972bfe5b843da95f1034a4f6c2ca85d5284a41722eac425083629c46bf4595839e091c6ce8669042e294402f907b2e3a4c7427b80290d362b9c56d8acd143a1c0c5ff452d884a211426c974f13e65b9457a433d802a0cf429688291bed14b632b84d913e614a63d89356867b0cf464c8bad09b214a42968af48aaf15dcb68452d8bfe1f2cbcd818d0a5a164c33481db0c3a1f5a296cb930bee2de2294c01513e50cf664c84d9002a0cf429485ff13e514a62948415072601ec10b87ff07ba1f2ca1984d90cd214b4bbb813d26fa428c37089f30b2617ac0ec81d5292a0d04a3a89a48a5b10541c9807b042e1ffc1ee87cb28661364334859103b6277419b89f30ca6569c5a98cfa8a53039c08584cf05b2248a1c9c113136a17b219ec4d9002a27cc3ff82170cd2164c329863d26f65dda168c5d704790a66294867883930c844e8411b8daa0dc207fc32d281e0e542ea839905b60e0c7b54015802a03fc41a9636821302642c0978081ff005441f82990aae0a0c1a38595002a19242cd82d10f9e3ecc41a8109040e0fec19e9523271e4cec4d587271262185c3f587e927161714a8a80f30392071c6c380ff02361cf459a94d31d7103fe079933b126623d43938a9b152e19242cd8eb701fe3ae4a3d8eaf2bda53cc2a6852c867b20d45c9410982120a6457242d185321654084801505a20cf441a8cc30726294c73e4393840e294c9e58ec2867b042414c8595002a20d45298cd48533005441f80150aae20d494b82830c1a0424168842507261f3ca1281d3065a3ecc1cd861d0c6618d419e8d871eca0b6c16c9419053200a40d4827f06dd0e4e2ca80150212220441a83930bde434c6f14393906a38ca07fd33b126623d4324853b0e6203fc344819b0442244c2239360867b)) (q (ReplayFast.packedGroup 6 0x224c1d49665114a079402d967d005a139a076c015106e1322065c015106e0cf200ac0cb106a032c05f801501da0424414817d102e0f943d883e1040e191432a85291ca20fec4d587e71015063e254830e82fb042407685290dcd04264fc80ed85061ecc0848645031e1f3c414817d0b2617fc32a83972bfe41649db851d031a06bc0d389eb0642081c1f0838707f65e7c4d58bc713661f9c07689310b8a228cb6e89e501e61c9c5e09431211d0e1e5e583871a710c8632283e1192e2da41d985f7171625f404281bd0952333a0bec109031e20a4322842502fa32dc357852b2a4637ba0bec109031e20a4190817d2f3e2e820becbdb290e0fbc1f9817d1d7d0c864148ced19de327c5b683dd07de0fd40be8cd0831f0424414818f06420e5c0c688ad07260fec103864513561f9ca37445ba86a1a221c9c2070c8a0e4c1fb852d12f22e146cf8be4872734a45dc838787665612190c397031a22b43d98321070e0f8422d852d16d21fe41c9445b96ce32541eecd8106020ecc9f343938c8a14b45b18d9f11fe2794a10974316d50c864568397031a1e2419043879bc214b45b84321999614b45ba418f9052042432289f30642063c7154321998e33b46778c9f0aa60fe45278d9e831f19144f985530ce624c49c593431bb904263d98109105238a432a9059031e081c1f08e3507f627ac7608bc51a6607040ecc301076621f20c7c3e126ae334a084c8291c5232e474d8207115a0f7408483dd176a2f74b428b808213081c0e095d910f9032e05f80150212063c065963b0f9e109412f81d9064238b42ff87b9097e4edc6dc882f0efa028c1c3839317062f5417f8083226d0e4ebcf81c11ae23bfc1d98a08870f2d1cbcf8af086431f3c212825f196e1ee425f8db901460c845b98ca3192601fc89d432181462bb457e845b16010766212825f03b21f3c4178f1116863c5c3dc84bf07f636e45ef8d6b1dfa07041d982ff287d07663e78ceb0f7212fc6dc80a30919063eb1d80bf084a042412f801509d6147c1a383e103b220340c7820707f659a4115938b12620e4c2ff87b906421914bcf86710ce62bc42fa85550ac62f52190d669040e0fec11588a111ba224c406842517262d0c5ef8e9907521f1c87683871dfa0c849d28f091af60634b2c942c87273c441c98e96831f063c67841d98c2e20bc5f381d91e2d185e4178cf48ac74e945eb44eb817e1094084825f002a13ac28fce2d097f18343dc81ad2dca38340fd9151097d13ae08484c909d658e4a438ba689d72d0c5ef8f151d320c141d49664899302fc65e4109821258da116c57b0779042605f833d019620bc2ff842505061ee408487cf20b24edc6dc825d0efa1bec3bd841302e605d407980c70992063427588e1040e08b444f88990446361c07389f6845b081ca508be1045913ae212825d0f9e36e45b98ca319261fd467244c98f7217fcbcd94cd0b7512365b78ce31942116e04283b32275104e2c9937526fd042619e87b90196104c0d696e51c1a50ec04c870109920422224ce991f9e3b0a209c0bf019620bc719841303b22e9a209c347105e063e1f0818e87bb116c34e40cb819658ea16bc1ab1349032e19e80bf084a38cc065884520b25b943e581eb037a32f410386452c7225e4115938b126219cc16b8de10aa63a4216bce371b3e154c6aa40cb884a032c42241d9af3e521c1fb8e9c831f2dcc664818f19e9032e05f8e33197a032c5d39641290d03b633989c10aa659e45de40cb8f3e081c322965f17c62edc1fb89791b3e2e0a05fc0bf106e005406580bf15ba38b4076963b035a13aa076ce2d01da58dc41f93c3174e578c3dc902f05ba063459281d91bc60fe41d48947085e186c47c88990b6a386a0ecc4511bc60fe4be48e1281db20c471d40bf819600540ec83dd08260b5c05f8ac107c22c64aff84430f62164c0e7860d0cd203b43e785eb0fca20d423686eb095237cc1f086450abe553c49a8de9171a17d424640ed915a20ec1cb818d07c257fc22187b10c8a0f9441a8e4d0abe553c4988933279253549d386171c9102fe16b8669084a098428f85930bfe19543d883972bfe147402883e1089256a4ad3837b2d3e568400c8181047a158c3e785eb023a02fc23b87f717220b9c3da86cb01da555417c8d8c8ac70e5c0c6856307c21b822b1c3e107ca14b45d54449872e06341f095ff088617fc28e87b10892158c32e8bb11b0224cc49a8b8d112620d46f0855f29aa39dcb708e7527de278a32ec3e10c8a14b44668bc70abe553c4988933279253549d38bbf0c2f1f9c4f24563965214b4577451f85ae2c7c4f996b907c22f0c49e88830aaa20d4b6095cb00fe34c216bc6e7159e0b5c714844907c239ea16bc51f15860f8416b81c507520e5c0c683f90ac60c14a1f8947085e3ab430d88f92dc222642da8eb28ac720d4760451f87c22cca209cadd07bb076406580150a3e14a42098563163e38a44f996b9127a220c41a83e507ba390c5698e68882714a42b181cf163e38a44f996b9126224cc49e93c91132220c9d3861b0b6a20d44f9855517920c1420945638a52158c212826126e237722b1c52907f20eec58f8e2913e65ae449e89012d960f940c78b7e8a3f07640658669002a38b42c985ff1c66147c0e786171bc61f3c20885628c2f073c592963707f21f1c3dc81ad1c1a) (q (ReplayFast.packedGroup 6 0x5882373c43f157114e637385388e7700b439d45578c12155a0d0c6b903411de64e6897c89af384426b42758bb609d2194c43d065117b63e68b528bc30d1c42540f5860603d22e5c1d30bd90a96a1282a48b831664506450791563cea1c4c5e10a0d0b763e682dc8413190c10441e78bfe0e220dfc3470ef1002e41c8e371b0e002c3088b250606344a005ce371b0e002c0df8ba70c8a27ac6f141bf8c22361a005c669081a076c9e185c1174e1f3c1ce8df51c762c945348d81126a224c4999367113224c42fb8d13136a01fc4e6886d0752065c0f381c30b9606fc00549eb964a36a468949e98bde17dc5ad49ab8c1626aa2e3c7ed0b8d1f165578aad2f11171e2ac866d2bde24d43e285c7171a53024f1c5c51c0e37fcbe58dfc81cb132c2b396552b12039208fc1cf2ee2047a351c1cf0d464e4a4f0ce87002a3132302c4c90cba15ec30249dd99c200545fa49db8c4e4f924eaceef002a323a4e8c5f91861273e5118cbc9387367428e945e937f17bc76649bd84de55144ba49b58b2617fc30e49b38f7217fc9db47fb81021fea4d7c55b0aaa3b224d6c0151ba926ae0e981a9012e08023fac02f0fe90c2e0c683970615269600a8dfa921f1f3c0e9839a921b005458d45a99dda00546464517921a243c48c93670b52145a4d1c6ed16911ca63948c688b53183c2d449939db2289c740478ba21a1e2c41d4813902620543f687c71cf926260d1918e8be717cc0cb81e693070054610497f802a30724beccdf002a2fca4bccb2f002a2be228cccd9002a2fb2114c2070a3208a41f79532850f1bb4143839e92df19247034969a26e494c16192248cff19fc6b68cc487eb00541fa4957802a309a4a3c015185d149e2938122928b04c409b9112924f04d48ca43fb87f62faa491c01517f5247e00a8c24923b24748cd813523c1247609781272375246e48d91ab025e464a48dc127026a473a48ac1c10bee527a429c1a710a516562ca89da91c3050cb9145399dea3bec78385391e191b9e77886e68b2b0054554444183aa5c7a21fc43f088216521a5c4ad008e1c0c1a595db051d0c362ee820083231adc3ab81290322340418648978d8a1c963928f3a85bf0bb416f47258dba41cc03988968e431dc4470467d8e4219f439249138bd25aba47ec1572afd016e48e805b1ea902b605b82ed015923ee17780ac91f311fc2c548e18dae1cda46ecb1b002a2bda2e2c5c5185d234e03293648f570114a0a46f1808a1bc42598589013e1eac76e48cda7b61efca7548b58bfe18249e245a18c4a1682452c6252995228e31394fa848b073c12248a19a8a0054607450389f6140a44ece01002a30b244bc07112bd22562c48edd0b151c4e36b874b0e8e280c38994a91b890f9e2c983e68faf13a43eb41f983f207cc2f54891802e003c05048578cd2215a440d49504891d3e4ac87150e321d3a43ec0451a5920ee8c1839a81b7012c029850c81af035c00180da902f027c051860d2ebd200623f84668233049408c47f583c65c6a1c2c38504c51fc6174871511c91fae38a82eb2a791eae03187aa8de312cc37840d38d6e034a3f4c4a5090d1bc63b8879e8da301040ad8f32800b1b44378892700091f5e01c976108951eb601c84e907ba4eb406d47ab829e027a3cfc6d71b211e260b3858a8e7f0e14068473b8152049c06847378a4a4df2398d5d91c011ca6b518c6c87e31ca41f88c5d07f2310a394cc5318da0ffc622470d98460fd661083f518651beeb168c328dcf3bcc77b854f1e0104163f881048dc31c6444a46d58e2e2012359c24d26e11abe0c295c08d475c24121469dab52569c0eb97468d130944188809c8cbb0c5407396568c9700546fe46499c061cbc6fe4617802a379a242c8030909184612a979c8c0b52fc08780a08bf3005470245c5802a380a2b1c40d2ef219a4558452d802a370a295c0151c0d147e00a8b9e8a3b01ec08988d313e913ae0d1832f28a9139e0fa88a689ab1cbc4f044c9862a039cb35448d8c92192c70b4485aaa60f62065c0df01951096b1f8e4e8807195c28643e581ce1aca1f0c15514290f762748484875319244ff4393939a319216bc60105ad0e1e39d87370e7e01ec354433dacee5d42190c60b2ef50b7634b973e851f1a2cbad42838bc6512a10cc3150d45081603b977283d31994bc541e5aaa25d8c096891e83b320043d6417d86665152084c1a5043103b61d781e4819715ec9de40bf839e091c6ce828e802b005441f80cb01da02fc08487b120b258da084c0ed0f9e032c00a80bf03a64e0432685930c0a198c81787e506121264bc240bf802a282c06580bf0f721ec4b1b40bf8196005405f80ed021220dcb1b41099062042441b8e3b15ba0fec41b82dd205e01447c7864d0c0a198c19696632c2609ac0be938b11ee10bc6538ba682fb26ec3e78593276e0c240ec870310061aa425481dd02fa460a0ecd5670dba06f420193fc82fb4f5426a40ed802a032c07688370c9a5e1cb1b4109906e32f2076c01501da20dcb1d40ed81da081c06580150f7220c416e8837031a05f46f083f72686227c4508be31e32226444983a903d25b24b3288a503ca17e430882af044604cc084417d802a03b441b8831040e05f4b348e9d176e0fec0ec8d2682fb0fdc9a1938b11ee2b82084d343113e226410383f72d92184411182051142) (ReplayFast.packedGroup 6 0x5adc2ea9791012e01dc1bb938d0286106c32280150fca17943e48345004e36f4079973105022e4440589e52b8e12d429b8673126224f49e48883054a24444c943818fba366a106c121001618340a181cf0cd219ac7d987cf284a26ac12687b3276e1bfc37c831f1722279410697310b8618841218367111d090e55d82fa841b18343d993b70dfe50947d986f91722362c1b9887b09420e3c31085c28243002c1dd8143039e19a43228015167a19cc4988933279222649b38121049a22b43d989bf054a08340c68242841b083432280150446031c2da899313e6536ca7742a59682289c59542438c1a5e441bb8373008a027c00c83450b2e1f24baf41218cd6050c322811f002a2cf43398933108a2264005860d0f664edc82c87cf0cd200540a18b3d041a073c322866b024206340d482232e56031c355858b04861874148c6210c66202a121c31f07360d9c9488d08824318349db84eb20b250943e786691f66362c1bb887b2dae4a64022879f047600a440b889500d218c47ef90fb21ce14bc87f85a31545047e005860d0776050c0e78669002a50041018043049a1ecc121936b0522047ca8d826b0776050c005841b063e1a8c51790412499047e30681cf0406500402197710cd23ecc3e79425276e048418f811f20e62384227839b06ce5dba121c3bb054a106c30681cf040650041218063265d0a9630681cf040650043e780430cd24cbc40b80630e9109360a1869084930924414824c84ab19b42ac86ed2bbd093612483bb0286002c00a824d04d61a94a1283e314f21ecca8d424d8492002c0e782470286191400a824d04aa0f8c71f8e5d1cc2289c3e383ff0fda261caf794211ca60a9472b811312710a9682185470986411c72a96e11cb109560e782471b3a19a42e58fb3054909363068247097e2a243d987c52f122a9c4cd94e515062ad455085ef00ee0ffc2e342498016050c1dd801512860f8c3068e5f15662e1a0a1c8331082050a105c0452cb5050e12a800b0d0e3d1c021860d02860494126908d0492073c33490bb2b0e090c313863501e6018cad1809f041606e41c0807709aa06fc6d988a71a351356542855f127a220cbcc813e8417002c12481cf048603cc399868700ee3d1c021818d024a093484686690c8a20f41488439139a0bf42f7933b12ca2a3c499893d0f364d9c441951b0b4e04fc13588fb088614dc2af820b0a122b12206c75325d10e06bbe93db009e570a0a1c83902862c92148c5970f92147c40b41438016093412481cf0c8a050c148883d09aa27320a1c00b068e09240e7892b0cd2002c306824d0492073c36985690a3a36747a386870086050c0d289812cb61a4c34d826f08190a46343908d0492073c4cd8291048608f41f78213138629fc53b8a7b14ea29f43f69032852319a40e7860d049215a47a3868700865c0cad1851d1b3a050c515898082871a1c0a1814d029e044c28e81cf0492266c7a38043211a19a4335879903725c2c2e082910cb2142423493c52e561a344c694790701103652f840c8b83183434b87c90b810a460a1814d029e010cb8182911dea17b436a87190c7917b617b90b314cd0a4628585090e324f14b958a4b052117563e68db48a3f18343d487c92f8513562f78249039e20f4bb88f470d0e010c306866b1336270c2b4829b04e21a4c34d826b04de1a842348a5f02361d1c9b38933208e14dc206823d0c4e18e429885050a7110360a68143131a0e02126c56300170054005840d09aa360428f85f70499147e3358241001609849b8840d002a5a9226ac00b0a3d1036206800b9072175426a8d81126a224c00581951532344a005c00b1b9d17561208b248b8b0b6443144178f9e105a26ac839174d105e4da839c8483105c2e284d50482005435385f71b0224d444990cf10523a2220bc64b22be044c0058241059e234420b81db105e17b42ea46a789aa147a325c2410b8a135400a8829060d1716005852d09ab20cc120424d926a224c26a4241849a090428dc8350bf11036005852c849b2104120c40d049a360449a88930bee090400580151b8613568678dd4881b09042e28241049a1a446c0893112320054206915f26e203cc0a981130e96212c32585472af6135428d90fb1db2130483d440d80160904205c0152d4d093600a8b9f048320e4126800b174e17dc6c08931126a224c206821708161acc3539443048206f40798885219e37340798dd109aa371a442cd811262378444296051bca135469148859c8e1354720440d974e002c206800b110a360449a88930bee433c6e08f831ce122160058dbf07c6374a369d31d053a164c16e440d849a10343694617802a3b5a005c61713da27ac00581ed002a14a44d68dff032e241c6844617801627b44fc89eb110a185a4f8c48705f5221600a8885072e20a40c689f113fe3a2a4f8c0151f063752442c7b3110a20a400a89f11d16065c4ffc9071a9127e64f68835001619a400a81db13fe27e46f349ff8f9e164c1cb95ff136606bc0c7c6c3031d27e641489eb00161ecc00a8e07110b00546ff87ed1b0224cc9b38899041a191432d80150b1e5e5c1d48885018e110c26e94ef1bf527c600a8e851f063b924f6c00b0bf127ae005851e92fb00546bc496f91265ec2455d3332b9e21b62aa95ca80172104419800a90971d444b745f18be2)))) (q (q (ReplayFast.packedGroup 6 0x569a21ed37905f50e5632994671e060044121436fa7b65df4a0a85b700223c0ca33433d8c02194c19e85bb0356090a19ec243009a0bea19cc60127b65eb42dd946703561bcc99641098c021a2408481d3086e542420b87cf0c5a0cf4bb2401d803a27d2184c317082e1f3c30f862d0c5e1f941ce83d906122aaa18bc33926310bc613c82fa83b306b43dc84bf2f0e0ddc1b98435086e0764ad242edacee505a16ec9fd02b610fc95342a580ea0bd2134c5f7038250dcacb41d985b60f3c19a87b9089e17fc1b3828105da5b1c2dd89f1087a116c24240ff865a0e54705940f05b60b6419681d901fe0dbc1b881af034e1f044ef40ffa81e0b649f0967704fe0a048c180fe841b1024196839527c2164c3dc89b3112e0dc202fc05f1be907b62ff869c823f20e4013c9cd03da06742f7811f004e1914338820d12ca1e6c1a38269174e27342f788330c1a099420487cf10f6074c3f2839d119e41ca134c2f103d909966f1953b1c7509366fa811f144609264198e3a845310cc0e987cf0c1a21fc1ce822909be4edc21b8506845310dc9fd420d926a224c499889912624e2c103819703825284bb59796804f20e4592824901ea27342f78833041a06744b2826506c60d54ac58027049a20e4114424d84a2496c914969d23d508a65f390d3176d009e41c89cd04920834132958b01ea009c5d3420d907207b66e780f59082092407a89cd106628cc32285ef267607b4869831683db24cc9b3820d12624e2c419832d0812237c9fe87cf07a608a408d93b301e60a4c0ee89f5053e1a540f688e48493015441c8cbc841b09c4135811a83db0b6452a4121aefa1eac0fd411f80aa32f207ac83301e9009e30682510ad25094ba087cf27f6007c0088027030a20ec16e829e81eb03d441c8df481eb20e402fc05f1c750296b0785570e8d017e02a89ce8017002c12640558016050c00a82491052381a005c0f500aa092402f800b2d721554066851f1265017e02f80f50492050c00a96e11bf5015607a800b00be02940a180150492195402a8613023e06941cb411f9486085c26140f5828600546ff820d014a002c08f8143002a380c26a80f5019a155499d893712c624f4441893326ce23d449893c90bde017c23882490c8a04846e1819d095e552428e879b0c32186c6ea84f30f8e203c9ab87530eae188c547941d2b950486052800b023e050c00a8e030102135407a80cd0aaa4cec49e8883126623d449893c90bde09240e781ed1baa1f1c09094b107de204440a861b25f255243ab8bc88243002c0a184eb12f903d607a81431349047e0a180151bfe092441a80f509aa049405281430c8a00546fe8dfb0c92380c2a482a481eb135402f80a509b227cc12480f526b6195c70885ef042e050c00a8a430e72380c2af826881eb050c00a8dfd09b227cc26a8249024a0294406864501ea37543e382a50a3503d60a1801522be20d407989e280bf029402f811f01ea048400a8143135e191433989330016050c00a8dfb0492033428fc7b10a3d04862c984cb20f6092207ac20d0242017c0a180151bf2050c00a8dff1c0637ec07a8d0889d7085c3fc8f7f0f664a5c53995b889af1a6434f8747122d048600a814300be047c052800b0492195c70887f9042e51ac2ec8599024213644f98645137e073c13489d322be52c439383ef2ad21f1c6ea42698ff2085c32b946b0b32132c2e88e110c8a19c449993670016073cba6879b218616942218f7f031a1434adc80410401048626586570cd614dc2ad92130a5e2a7c9aa95b9009a369a08fc20d014a017c0a18125002a048412487f90c8a19cc4988919042e2034334866b0b12047c46c84c104d22a9454f8aad1096420a134c0a5042e09243fc866911b219543228673126601ec406800b039e050c00a874b0c9249f4aff83970886063402881a503ea53548c48dfb099e1ed427d802904ea247403783e6823f19ac02f81250b12050c00a8121014a203400581cf0cd21d2c32490fb0c1a047c3e7841104d1047e0a18015137e029400581cf0c8a047c0798dd529621f1c1f784ea823f005440689e280bf092441a80a50286002c00a805f014a203400581430c8a0054768811f154a2a7c4cc8aad2bf65e3c425853f1261047e26a82490caa029400585932bfe0e5c2958051034a135c08f452b89aa002c16b824900f6029410b8397034a0d7408f44d5901a135228fc6010b7229240c68443297913560a1800b002a029402f84d48a3b18340e7915f0f9e10441ce811712ca1e6c83987e48a3720d470144d58286005458d8249014a002c0a1978f01e61352275ced10c9255a226ac015106a278a261cb1b06bb073c123835c854b17bc33597cb0e5e151c079956907de150202fc05f163509360a1852a8493050c2fc40a5802a050c6f380a5041b050c28d412196762cda08fc143121902960528143105217e2052c0a5002a050c1f18dc2814b0924126800b041a048408f83bb0286005420d82a5031a06a40d181f52e621ecc22788ad0c1a19a418f80a50fca4fd42ed85e508864c7425e899d0a6e427c6a040a58c1a1bfc37c87dd0149113e1388a24814b073c33492bf172202941c7c621101502960e78669257e02946d18975137a566417b42a58f66002c30683bb039e19a4bc883732d6e0e04334800b039e18341dd87b306e6) (ReplayFast.packedGroup 6 0x32f41248c3100be0074128825700f609340138ba70bee434c04e820d1bc502760e08d8112624e2ca508207126a224c4998899123217dc4fb801d024a373c70d839514d229b471b81952a9a09a428781c30692033c064817f109e211c43b8861020e4f04b7e407b803a017c12b8e33186201ec00e805f04a2093401388332f3608340c68e3b174e17dc6f190d3035501ee00e805f1066095c091807b0ca6007402f82510622039c052801d00be095c719809d106601ec00e805f04a22e9c6c08931271602ec6b39577194502ee00e831101ce53dc12884350bfe164c05d87df06de083c4c640bb8f6a194c50f85ff0b2650bc35f95a7087e4f6c0c0862d1196200a04ec83300f6194c00e805f04a20c440738257013a0296204831705e207b204ec43d185901ee00e805f04ae029202fc01d062220cc21c80eb0846069408f809d108602ec0c587b9089e01ec02f8e3280f730b44d981af034e04ec07a807b002e037483787fc81eb079c31f93f680f71f3ca0386f92112460c34f874700f502ee00e8311106610e40758423034a04ec08f809d1086039ca7b80f50f9e164c2ff81af0f72287c32987b513661afc9d2870308261a5434b956702ea05ac40281dd09ee02ea075c121003a0c4407584390812047c04e818d07de2e9ca438cc90357241c65141a59066210c0d28123824630c20d2c01d062210e408f83ef108603ac0d28bdf061233c20d2c0eb003a0c4421c8409023e0fbc5d38d81290e24d46608977199103ae4218c2d023e00741888439081203aa091c05f0a0d047e419811f1862017c090c8431c65047e306801d0ad202741888843023e048c0d281bf15b204820d2c59b003a0c4421c860d0ad20fbc41981bf0242135c4fa853701e61b944ec4123813a047c00e860d0ad2166c00e8311037e4a54090c1ab034a00a4953830e823f210c052cc31004e38ca04ec01d062210e44198843014a17fc08f8c3100be141c09d979b0f7216ec1b98377090e02742c987cf13660e34254411f908638cc0528121003a0c4421c83ef037a047c5d34121803a0c442ff81d903f607fc2b48123013207340df82dd13e216ec09082fa837b00741888439081220cc22d801d062210e420480a50bfe076436681fb03fe15a4091809920fe07340df82dd05ee27c460882d90b76596c4cb418b9066210c07ac0f51c6502964218e33014a20cc42180f4828716640eb832f111d03d64e68641049a316c28d9523191d029600e83110872210c2048143014a38cc07a89e90316146a052c143003a210c05281bf10665dc4b86940103f6179c7198077139a03d42f781bd208e24d45c68c1118ea3234b338c18837b14dc77a84d709a6517a0a1c01d0622210c21c84090bc2050a075c8330879029600e8311087210244e68843014a03ac0de8bd30a3638cc0c5c9cd106603d40c541bd81d6029400e831101ce53dc21c84091066210c3069771156e07ec2b481bd01e6053c26b94270a3630c407a82071dfa3c3c78b8f151d3211bc2a18230837b039c4fa945f27aa0b64b6140eb908603ac28d418b8c82323ca9d8c4e81d7048c00e8311087227341f7884301d6050a091c01d0622039c30681fb03fe15a417b81cd05b2082c17d40a5803a0c4407394f7087227341f788331086182427996470aee023c04c84d702e24f5407980a50246509c199818b06e606f43cd87df2762110c190822f0a350c8644f936729da32241d48bde8247048c187c2d905ed0296073808f05ee283c16d8123014a4f6c17d407b80f615b448b4309a90e38ca16bd20b06ae0d641a491f884f31adc3eb4265a2de0d448a4425b8c6618b4ab38b908453310402a8e6c803b20e400e41c98c024f6cad994152f5906fe135826f2cee10cc179411fa90e32f2075c11f191203ac5ef411f823e30c20a1cc3f004e39aa084c6e105cd03fe40193d500520f5c19d8484803b344c421801c808718242ea401d9862010c00e409d9e2e1124678401d9c66007412d860d1862093408f81d9013a074c20483170612105c30f8279086e408204ec01d04b610dc4208c31049a047c00e843503b2164c306801d067212bc810833d041e26343da82d70ca61f7ca1697ad274a07bc187401da02e210c618801d0087050c719401d986200741268e32803b00746188043197a1024719839501fe047a021c843008635ac4198043003a027402a8d671706521c651409d97f6010e6f18e33106600746188055174e3604132893512de2bfa00ed017108604240e488330ac6210400e809d049a141c2758042821330b40e488411066158c00e809d09860424021c13b04523fdc9fd933100861f3c0e9860d0c3a223c40b832106ce2632084c1bf15f62fe464785bf19190276204809d021225320e4cc311c66047c0a18833097e378c65e8dcf0746219c0e48e3a87030e04bc241bf837e30da28dccf1023e2fe21ffcc1f18420ffc61945079d860f8c73542bd92d20af489882c9245913ce04a816b02ea15b46c444eb96420c0c71844c3898630ba26ad3db2b9a1432261c30315ed12be10d801f0b89116e6478bf916be3dbc627443d97d630cc60f8f6f1699099632282650bee2e9a1cacba71186373a107d07f041d008e0118394867318041b78338872b005c007801f05d90cf621e839506790af64b482bd057644fa21fd5a919fe)) (q (ReplayFast.packedGroup 6 0x24cc9b389311232195c28688a50982202c3cd94fd29da03b4b3a8b5481db420c2448b5901da30f20a4c0cb0872037c07b8c730dda303206fc0cb01ca010c029804b07aa57fc07b804f08720524091801104d6037c0d8967b18cd06c6029804b07aa032c21c81b10246195c113811f18be1ca4823846f29ce2582113c301024106c663183011811037e0728657087257fc1ea876b01be2294405879b0f661f8405f81af0e5e30f45ac939f18fd06be1148b61273e321a0a4c12312ba24649e4814918ce322c6408c732b2211bcb8a822718b203cc8af89e08293259ca10895d1232411c6438c7f18e21cbc336860f2105017e091826b06de017c5ad904716b9017e091805f024632046398c0d01be0a1a091c1231902150c63941238ab2151c63740f78086014c1f240df99161cbc64040438196039406f85770cae09ac33480e7077a048c2d08631099a0e5402189e481cb03dc42240df81ca09ac32b80e701be2294a0a880a80bf017c33a40df8cae1ecc4058b8f040a22940a4815f01be05f61ca823c823f0e4c0058ede81eb05f4a47841a81cb032c1358669278a164c1dc8653108a1ec445a96c701ea005c00f84cf01be042c10a96c320f60d7431e87e70246039429b82e903621d2c0d788910536106c08f822d04ea1cc4120805f0cea0fc47b38c3284eb45b497092b105661b3a116c439109600546198b4d0766418a08fc41b0e9610e408f92d125b60fd4425411f883610e4398824107e24c243ab930681eb032c9e283b9108a09ac1ca87b1116a194c365826b27b651bc27980810fc903ae08f80eb0ec203d20eac695099a0c42065c1d50af60c54073816f0986091c20086cb097e09ac33480cb11224f1405083950ca601a41168219899a0eac1f340cb81ce0c5420093db03b2141c0ea857b02de130c123824f0d96110c00e866908a212ac24d84ad04321c9c13a82d90196188431f84f50f3620bc3a7843d09520fc461689e90ce224c449993c926ce204c2d28c8689eb09ac38a843484eb07542bd831501ce05bc2008451011e076428386cb097e09ac17a84f504e9141e2bd80e70b42075418a816f097e100413586690cae048c20283950c6213349ed946f101608649e283a10dbe069a264c2152d8512fe025804502dd12a600a80551dd10756085810f04d6100402982f503aa194c9e286cb01ce0c5432b93db09ea076413acdb909521c541d541d584d619a428385990426075418a822d0802039c31b84cd27b61b2c0ec947911de4a5c11d84c9097e09d40d3450784d6043c08582f500a6100227ac36d081e5152279c7cd09d70bdc40541af8f6a1ee42ff81db136602044f24027804e06ba1dec3bd035d062e0c581ae81ff03fc0d744d7940a06ba211c423035d105e20b81ae845b08b40d74243848606ba269c98f035d008e01181ae85db0bb40d744c98c0a06ba261c65d035d12fe26481ae895f1f540d744a98c2a06ba242caeb035d116e47981ae889f1f640d743e587ca06ba203c407035d086610c81ae880310040d74449ae2606ba197c32f035d10fe49781ae84ff09fc0d742ef85de06ba074c0e9035d0ba617481ae85d70bac0d742db85b606ba070c0e1035d0c5618a81ae85f70bec0d74281850206ba06ec0dd035d038e07181ae85b30b640d7443d83b658aa073c0e7035d10e64a3801d1c0510deadb82f4886b0eac3f244338ca2202a1cec71505b9096e3e7832107390206040825a831702040c540ff810203fa1aec08106b9108e0409732882f02044fd4413810256e2176c08105d9103604089bc81cb0204072440981021e2a1fbc08110750f5e040885687630204440431b81020c6a05fc081017d09d6040827487570204a1a438981020e221d1c08107550e860409622872b0204a4a436f81025e22141c08105050cf6040974a8677020437e4339810213d2197c081254d0c860409182862f02047c343118102530a187c08127a90c26040937285f30204a8c42f781022e42179c0810fa10bc6040897485bb020435442578b9e177410141b1836206d40288a4884a30e841d183ad07622eca126ccdb002a2fba124c47f0e0500a604085e30bba01ac9ea9385005108c67688ecf1db6150c773422f8c1a1f9202dd0911b2a3f42018c0310552016a021c081008633e2012c7cb0f9e106a009c0250026008400d89a7284a272a10dc21b002a271210dc01d1485083ea7b81ae841b0bcc0d7420b8d1656ba102c6252b1907b6040826f2a89079e2968c1c83bb137ca828797101506ae8ac92b9057e4a320ccc1cb07ee17bc0d540ed833203b20ecc2f7035d075e9b18672838b3a9474f84451d41070e17c81ae837f1edc1498376837b0ecc2f786410ce224f4480893111b60fe40e296d9085e0abc42641af982a0054aa141ab92f6367a075c2fd01d603d20d3c49b095617aa0d2ced5002a31ea0cac6550f75062e137955282ff1d643aa92a5257a0aa48c6413b802a01547538e5a8247037c26784048243248c684411f823e4b94975875525d9047e08f875f0eb24bc208fc40d25cd03d680e875d0ec64c9a075c75b0eca4c9205dc1690cee28da052c205254650448a5409da48247940f19134803b20e400e8d8680f7492c164913a80bf17dc2fa8b54803b210441c801c804f086c16c8920803b00743088027003a017c12b8e32804f) (q (ReplayFast.packedGroup 6 0x1c852801d1fd217740668f5926da434416281e3085a2df2131cd2b060a34d2066c05b000e43c406680f10002429488786b71fd200f423f826b14ae3f0c13188c111aa4eac464844b09c243fc25991090ec2434416393a880b70bbc0664007800e016c1db4007819a03c4000804b04f609ac31985d90c42173c282801d0502202c87586b5000e0b4c19d9349129623541318fb514ae10c425b433b8ea2439419d83031a8d10c62cc85d90b9e295c1b784bb1e8a414c26184308a0b1aec06680f10002012c13d826b0c66188400e8281000e202c04585a30e120b4c2828a571f2e098c463895500be1c7427087611fbe12cc7f045058b3217642e784bb096e3c94261833b025a3e5c1b78fcb08630abc6b78d4686772c3c59f830116890b4e2cc85d90b9e0e4c25b815f086103c601780f0800f033413d826b0c66164c2cc8621003a0b8c140880b05a60e4c58f8505067612cc00345178dd23df219dc6330c62165c2ec85cf096a0cec3b7871a8727023c19742d3803a164c2ec85cf097612dc26182d30725141628282ff06063b82282cd41060a358a066c0cd076d12a664282d3802a3b8a066c27b0b9e176406684bb096e12a4169805a89530bf4254803b1f290a5e01d8f79058e0ab47c482971ed112a602d803b0a09033613d802f0c66164c310880b003a145c00a84a91dc63b5c28286330c42202c2c980151dc600ec02d80cd036e059c59f451b9f1a08847f145178c6618844058593190a09ec23f808b0a2e1414319862104f6202c0178c7d003a00ec0db805b02ce4e0a28bd0f11f2a0f7435b84e9007626dc02d850785d20002282cf5f0b463e0213dc5cf04f601142ed8293051112a67f482211f2909ee00e85cf0bb212ec3ef827b0952164c27a897f08623962254c01d0b9e176425d87df04f612a41fc84f589ea3fa41ac90d089eb0d6c1b28fd6895309ec2e785d9096e17749b684f50c66188440586770951104631a86330b2e16641ec83db08220d0227ac25d0afe096226bcc2f0602308a1c9cc830725130e3b886f71ef90b4e3bf801d05d20004169827988fe00ce7b1901520123f14055822104f100be31886210a1a136423f826b0b321774211802f01225e4400e82e300020bbc31985930b3217642ed85dd0c42173cae0836d06ce202c261803321263d141ce90bc80671adc01944c3a13a43247a9839d858a0e72019c70900be252c4a788d52756112c001803305aa0f0c79c402f85c6000400e84c30ae615d42bb84d908fe164c2cc82612ce2135c80a90091f8a3c9c35b802f0896242c4a9805e89af098480484d904d6164c2cc80450de206cc8088fc50d6200f4225890511aa15440568a57202a00041318f98898718c43108504898327345e7801516b512fe7b18fff1f8a08841ac83f8895f4834076443d8d2a1a2c21e40fd859603f2237c37708dd11de297853108ee1ddc3a3446f905a03b21b8c37101d910f62ff83e4886b461c4b98394886340247e285a3203510be469809a854b17742ec8599054910062e985d700e90feeb4782f487f325fc61c43f187f210bc47b88ff27925084ab593a687d70ecc5c443e98c865d0a1f3c5f510a9075634681d487cb086c21a43d5864e308a170c2e104190d361a687f4807f00fcacd436f84da0dba143c26f050d09c6138879105b900161588004877b1bec21c43b98c4a24921cfc12501450e762168d46868731d400a8ed28547018c0f6412382460a8c8c8813723810a8e0989594835f10c492891c9025a44f2065c0cb01620a8c0d79120864f00541fd8c328273494492a84e1249d032e0658138864b06241a1400991aa2144192832700121a1416a436f816601b417a435d861e0f6a151c2a3116602c21a5cf1d1e3e18f2186d099213618f2164c5cf06190a8e4598944850f1b5c1ce42758f9e08ba120c5212f0508c6361834a845b5df43d58200845308a411692d9259a0d34903422d845a08c41a692090ea64812118d2d70ea64b6a116d2cf0ea64b2a114c2290eae1d8490e92ff069a4c5a114d31504520d3490d875b244108a697e875b2601089e96391ab09d24b120bbc177200d079e3cb8804814311fc05041bd890645da0d8c2b922d106be098812b222d032e09780ca8273466409c892682931a0c0a482c3251d05261648682824749448d381292391048600a8c50823f1f2ca8540f78bee2fa2076c01d03cd039600e812081bf0fac00a83e8819722cc8cc8127235902fe9dc872280bf1adca05404392420f642088f0280170074021805309ae09ac0218011009e032c05f80f701ca014caff804b07aa10e402f8015001608c408f8bd11dd63b3c76d8bd3032e11bc3978d43073e145c3cd84ae80bf032c0728043087203dc02995ff00960f54091805f023e319c6368c6318be411cbe5846f126203cc48c93c90546425c622915f0e19017e06f86eb01960394021805300960f54aff80f7009e10e4091826b002202fc113814901da1ecc02f8931127a24649e48901035e06c42eb85e90fc906c60d88c0518ee31bc63883b3037a56442178c470e5631520d8c6ed1812304c237872f290a564484b80f3296630020d7c9a316a902fe30680be81db06c41ea8123035e2d845ac8b5b0e5e03b20d8cc3b0dda2ff20d7c123095e1e6c0d7939f18fe31c4605872f050d03b682389351126) (ReplayFast.packedGroup 6 0xbe31086350b2600149e286330c621434405801d05d200041ed802e81130f0c62b402f8b2600149e28089002a3b5c75489b1005d02262c98005278a599c62d802f878642b2004c5d90bb6145a002c0090fbe0024002859329d618c4059802f080a1eccae6402f8012001436585970b261f0c1a3840f0bb2173c05984bd00a653ac13586350c6616642ed85dd003a00bc0448a57072602b421180e100020f6c0488409014e16a441f9539070e098420d89d5047a40f433f9004814f029c85880cd22010226002859329d60224059c0090b260014a7585730aee129c27f85dd01660db49b6801d04c23ffc79390111ec63f14165836a816700142cc93ed000a00742c994eb0ae615dc25384ff0bba4db413084be814f029c3b0876521ed029e84a875f213900be2c994eb0c621884177850a8013164c00294eb0c662794003c01d13a1001623f86350c6600bc13d8347000a0d9c00e80070166029c07880f92122421c07d84e91ee20b8c00083db07863aa469b80df074e002447340fb9dae005463e40f988fe00bc13d8347000a0d9c00380b3014e03c400e80f905c6000407d8d47002a304207dc01d058e0b142168ed7019a42b48588f3909c212cc85740f9885a3b5c6a382c7058a03e47c090e91e8a12cc0db40f989c213a47c28f8909663c72078c01d211642f485380cd00020b8c7bc84e91dae355400a82ff0f5903361e180df10b6239a059c63304f600141b6838e814f001c84e827b000a43242168367014e176c2ee839b003a0db42e787e50df242fc7a982c51a11029e003827b003a00141b3909d219242d421680a70516415a053c5d90b9e3cec83f84ba80af0b340ec400784f60a0400e800506ce0db4027802f08fe09ac31a86330bb6177431082ef05d200041ed880b000e029c1cd8057219242d47c6905707860df473b8d1f036e0acc2598f52814f164c2cc85d90b9e1b747be895b0ee60c7c79d84b702d254240d940578bb617741cd803300c200ec7ba80571ed10186856905300af0f0c1be8e7c80673de401d90bc800f17642e784b50976059c00e9382800b09ec00e80070bba00cc9b6800506d20d1c31a863300c203c4240800107b6422c7e890871e6a291c1e18bbb16f600541d38057069901862ee803326da0014017806105d2422c7e89091213a3dc452384e904422d5a030c63504f6007400385dd00664db42e785d9096e00141b4863300020f6c030827902d25322030d08b1fa2421c7b88a47078608845a8405d8786088402d4033800a09ec0038369068e00bc23f801d0066000417480f121163f448489087213a3dc4110803509d20f746038c6112120ecc446971a806711fc13d8007000a01141b4879b068e00bc13586350c66163413382cd07b600cc2408a5721163f4478d9091210e42747d48179007a10ec1e186b7015e5c9446088d72756213c496832b089a112c030805d06fe1e342cf859d09b6173410f805a806718cc31a82cd07b600741a3847f03b202cc7ba8f791ebe3e047c683c3007a016c00a821f1d4200cc053816312f1029e2c9801d002a3a942cc889b1776024417a80a710d5016e00e805a816718d431982cd07b600741a380ab01663f7487590bd215a088401a870907860b546298c0111820ecc18940b38c6a18cc16683db003a0d1c01c803b0a363f8c86490b50786016e6298c0107660e9cb8d80578012222201dc6b709d226dc1ee400584f6001c1b4834708fe09ac31a86330b32015c02d800107b600ec52b8393000a12cc13d8001003a0da401780b3078642b485a8fad215e429c2708131085a2ce2059c27b05fa0074319863506d20f6c0178de7085a42f4860962f219213845984005803a00147f08fd71faa0f0c066400584d6295c05980f9215a42c485a904b0d621c243b0800481f300742ec85db0bba173c1e180f91f7603347d840f987860074aac88c111ae22e449680f9019a040c82640f9a18a0df482a40b3803a09ac52b80450b321764033887d05ea078407c90e9218a42c47dd843b007a10b41e180b3165d03e607c90ad216a429c35887090ec210b41638d1681f300742ec85db0bba173c1e18979019a42f47d8843b007a02ca066c42d058e34aa059c179014e007413395591182235c445884f125a5c6c07c80fb06f200546668ea3288a045201dc6330c6a09ec003836900b60f6c00080570076164c2ed85dd1eea3de47af83c3085a00747528c531a56065c14b82c717760e6c7c4809120e5016e02b827b0076001c36480f11ef23d7c7c68f81007a11fc2cb85d90b9e1adc02d84b51f0a0a1c2708f910896217c45d405b803a10b42598f890ec20b1c4508c030b0215f46a18f6300aa097a02bc27b007618d431986310bba18849b6805701e23de47af834b058a10b40f1801d16f9015e319863504f6001c1b483db000217749b6803b0c62188402b8f751ef23d7c1a583c3058a078c5bd405784f6000413f801d0c6618d4003836907b6173c2ec84b709761b2413585990986016c06680b306de0bd402b812d05a6007482690a7055e0f0c1318b0485a70b142168d450f660cea096cf391ea63cf479783c3055a0df41e640cd84f6001c2e785d9096e17749b6836900b6033400e94c8819b000400e86330c6a0f6c7cc8f271ff604b41e1897880b700740af8f271ffe1ecc1ce400780b6))))) (q (q (q (ReplayFast.packedGroup 6 0x12e600e8eda89530074633448d803a211220fc01d083d122600e8dfa89030074700444d803a2e7a225c01d195d108600e8420883b007420e443b803a381a218c93b01c900aeaee82c300551096aea846e88371824bac441984da4c74190861c882300746fe40058b2600149e2440f881e48bc1b291e2881f0d8c1b091f6881302641c543f58f1e1e5c1b943f385660b1495643e189720e2a1eed265260a28fc8ec43cd9b260e2a1dbd2df24990ed6265950707150ec63278680873b2634072439b82060e6600a8c30872700744c18de684a30074128438f803a237207bc3f301ed0e2e48f801d1bf1098600e82608207007408140418082011417d4387803a318c2a58c6886ff007465a437d803a37521a0c1d3039a0d021bcc01d1c090a160e8828486e307340d1820086df007444e436b803a308a1a6c01d08310d2e985931109d226521a1d37d03850cee0e682f486570fd46ab431f81ce0aaa189d313262e1d7c98d42d385a6070a0bfcfd902fe0292183c47b0bd601c437442f98eee5cba16ac36106b24a6a021c7f9042e010a169c0e704f10b263aa917a856f070c073820d0557007441a831e852f57f4bcd95e8851710541d8427b85ce0bcca194279803a0c7a138c47f1f15099e3608270838b0ed421281c484c707444698200829326141b840098012098a08ac1490229098eaf0826305564522131c2c31351095e8bd917509d24462128c4d717f50936055802d0e7e5c9a120c39520d5087e27c824080170974005826083c7097442e41c5860e31aa0dcc6970d1e06de17b89e483670d141a082d904fe0bd20d2c8a32d85065e19982f482f3442cbd190990ea6428209dc3672d3904c6a758d93278904b64ca84e312824c32004d5e10582002208ad17912da452207cc0f90cf9040e7008055184503ee35b84e90e3e03e69dc80d681e30aa48be40cd8d864faa060c1832b8102ee17988268167073cb4640ad93ba154c12640a780721adc27493ba811703049c4408980e601c4bdf931c80c34d5c0ee405f84d609bc106405d97e2152c5fb403d882209ca019c807100900be04180b080570adc9114009856a0b2c8a240018b2600044e682ef0002164c0048837095100262c98005278a000401786310c42143470b80090c5217642ed85dd0b9e162c2c1802b0a6a1e7c2ee85cf0bb2176c31480050b264f1400086310c42143470b8009005e162c01581690f12095c2c1853504d6165c14987e505f221143d984c1036a47cc80484e91ec500be2c986310c42143470b8781001306dc7c08f8d09c23e12000c5930b3200bc019802f0b2600149e286330c621884000836910160bbc286801d00123e047ee822118fa06dc05d900880130d0cb3384450c2d0006177803d0b2600149e286310c42143431a805d0f3618cc017840f0d92165c41c883700be022c35b82730b320d04414883508721f7c1dd826b05d200041ec84110e120e2c004872700c21c8c0d2894b129e23549d59725000602bc055933f1eb60f847c24061800a0184222808881173f741ac90bc8113005428c8c77271e31ca030c593000a4f140308c5f273a3b3a030c44513163e047ee822118cd017e4bf8e531caa262c72d405d89ea03b201ec02f0b2600149e290c9007a022c207836905de3f8c1ac88390a360fe201ec5930b3200ce0278367037100be01782ef0a0e42d48648f8d0b2600149e290eb0c62188428686350c66176416683c307b600740e2842721ba405405d8a3f036e14bc87b8eab1d62120c2a191010efa3ad2017c6310c42164c00293c505de143431a863300ba447400083db005e5df44058033015600f438490ad217a0f0c1a482d500b735f406f403da23a017c00040338b2600149e280a6805f447400086330c6a0f6c31886210b2600149e2850d005e00cc01e8f80806700742c98005278a00cc0308fdd215a42f401a805a80c31c2435b803909d202fca0240338b2600149e2801504423f747ea83c3038900be88e8001005e1b243108635003a18cc1ed86310b2600149e2850d0c5217642ed85dd0b9e0d1c3d59557282a08b441a8829106e00343ef803304a20e64382831f083e00ac11e813b0a6a05a41de853921f5017602e86310c42164c00293c505de143431a863305d200041ed808910160184053cf811eea0f0caf64089809e164c2cc836d03710186319863505d20f6c00085db0bba0e6c31886210b2600149e2850d1016017c03090bc80bf00e4274801d0c2e5014438895500bd017631886210b2600149e282ef0a1a18d431980a7005e1b243d58323068e00041ed80891f023f7485690bd006a017202dc3c300b5022600e803d09d2176c2ee839b015a3f5c8538221011102b6056801504423a047e5837d1fa902b66038c61074e312201ec01d0b263de47af8f75007a0f0c0e2801500b5029e31886210b2600149e282ef0a1a18d431982c905d200041ed80a71f023de47af8f7506960f0c0f188e2814f0bbc31886210b2600149e2850d005e1e6c31a863305d20f6c00085db0bba0e6c05380ad1fba3d140f190bc815b0ba4000801d09d200ec2c980ad180e31846248085074e3cf2056c015091a065c7408d971a79029e310801d059218c42c98005278a143405384e916ae00545e640a7a15a3d1482990bd07860acc5bd4033a17a3cf486284890065) (ReplayFast.packedGroup 6 0x42c21b458b82160bd22c4c6c708d1161e23a85ea843f259410f879b088653ba2bfc0e70a1111f629486f508f915f623885328af712fc238838a8af30e2c88184b6824b11c4297409f824a027a2bbc12511f112f609284bc8137049404d438f824a161a08ec1250239097e092825e84f3049413c4261824a098212cc12504b105d60ba838e82db05b41c7417182e20e3a0b9c173071d15b62b6838e8a8315041c74095812a0e3a2abc557071d023e047838e881310241c740e781ce0e3a2b9c57b071d15c62bc838e8acf159c1c7456f8ae20e3a23fc56f071d054e0a9838e82bf057c1c7416982d20e3a0aec15d071d05160a2838e82ab05541c7416182c20e3a0a3c147071d05460a8838e82c7058c1c7414f829e0e3a0b2c165071d059e0b3838e82b7056c1c7424f849e0e3a087c10f071d0446088838e8227044c1c7410b82160e3a06ec0dd071d038e071838e82af055c1c7408d811a0e3a123c247071d024e049838e821b04341c7414b82960e3a0a6c14d071d0c5618a838e86730f2419c427b84de09ea0d9c26f03650c462ef87a08517168c188402b80ee00aa109c217051503d610980f4843f17bc10f40338f1e00ca21ac26f0869075635081d482ef01342db401d803a05da04fc47f013d12f623f858888c711fc231446988fe11a2232c47f08c90e2e25e838a896b12d41c544b7896e0e2a22cc459071515862b0838a8ad715ac1c544a5894a0e2a253c4a707151146228838a88ab11541c5456d8aee0e2a2a0c56d0715025604a838a893f127c1c5449b89360e2a24cc4990715125e24b838a8a531c041c544e78dee0e2a229c4530715138e37c838a894312841c544db8dfe0e2a256c4ad071512ce259838a8947128c1c544b189620e2a255c4ab0715023e047838a812302441c54097812e0e2a26bc5fd071511d623a838a88e711cc1c544bf8c120e2a257c21b05b9121e26b80151891119e25f80151895048609084da88af138c00a89c68653001419441438a0a050a15ec77b057910ce4148006885f20a421d43c58a52001a1dec37105e90dee2ec95ac83570e2c2bf838e81e306ac078914f05664a7a078c2a701e10226044829e865f15f41c542d58cae162a155c57307150a46148911b02564492148c12f026a465a121d1dd236a049c8c041c980a61b2cae3880b090e0724365826b0b7d03ae3c180ea839309ac36594eb00a6571c24385fd0391032e065816f82de0e3a0e4c7b109e61f920d3d4eb090e17f402986cb2b8e09ac41a87b1105220dc27985c10fc906561de843882b33084051c3df06d5026602380a301321b2ca7595c7115a0722084c2d502120d5c8fe4099808e02644b886c7072e0b92084c2d5241d026614880a3013204240f883768213028c0238099115a119425580910a0a57a40d380e50a0a1f3cad184e706ed026605180470212026412180990555042605194a50caa16e403081488147011c2d480a302120b9434786c7036a0654a2c81b502b210fc2574195832a0cbc47e816305f50656abf81c3032a0984197c40f01d906565c786630ca210cc9ab8540821316a40ca81590caa028c3d8880b26ae18b43fb82e7021218244484195814636ec1e28396821319542c98b8f285a0dec08440a38b52011c1978467294a06543fc804708ce1a3444880a305ce0562197c5a9008e0cbc17287bd13410cbea3787f90fe61fdc31b87bf10a6115c2c9849b0956129c28285a92bd2011c217808f02b209bc151832f05ee14bc17d83150e964edc1d589490dd110be3fb8047085e006c6dd442f875610ba2d4c487008e1b2cae394eb2bd223342fe880b0fee0f922d2c5a5087108ce11985a88b83146c2dfc6f905ed16ee41a84388b6f13fc17245b588361f922d4c235046e0bc20efc5dd03bd169637680e48a87150c20845a384d609bc15b44c38986151c254459f8802244c3f2459d88420cb420f425384a60e3a0d8c60b071503feb3b80fe822b039407ec11501fa1a0c0d8914c8b2b1b6c36b85328b1b49ec93e875724a103ae0758438837706ec1c5421f8c82527205cc0b9043d10466148015082111ae235848c877b0ef400a8520897712ec1c544b98972005464045758aea0e2a29fc3050a7d162e3f9880a824705c4091838e8b070d3428e83f683cb26e4246416b82d607941c745818f9612322b4c5d706424e6a2b1c1cf086d155e2c0838a886f110421b429586c60a522a4c2b301c91506319810889bf5c1c13b820088e311c41c544c18c060e2a19cc2db05b20ce21adc4c1002a2fc21a5c045217e2194345850505110d261ad834906b24ca497f84df243904b6096834a873f255c2444159841a05640e1424b88fe0e7a0bdc24b2c85007600e817a86570074195400b803a002a056c01d015902ce00e80b282ef00740bb41e3803a078a29fc01d11d1102e00e840a87f300741fc40f5803a03d229cc01d13b9009600e80248a5b00742ca43d5803a0f52185c01d061514ae00e87288a4300744254319803a0c6228fc01d0e19071600e81c48a3b00743e940d5803a0352146c01d0519146e00e85c28a330074a494517803a34fa283c01d1ec9141600e8db689eb007479b425f803a097a271c01d1489138600e8a4084bb007412e4259803a096226dc01d1d15135e00e8e808987007463144c1803a337225fc01d1d05)) (q (ReplayFast.packedGroup 6 0x169ca7984e90a821da4219852080ab00540f0836f00aa19146c0825d12624e2c072801d08962454079807f087209e404284890aa600c40b38161036609a41109114836707841b7805504ba3604498938b01ca0054225891501e601fc21c801d04f2021424485530382081c17e893712c624cc9b3889903662af41d497972a8e13a4165876c83670dbc02a80150896521c1e284330655021600a80550896245407980e7036601dc042856d02d906ce00a80550896230c07681c11b0224d4449864504d217cc0c6979b157901fe00a80550896081c00e82fd062a1ddc03f94411156104439e8488835f15b42b84191887214dc2ae857d0a9610420b9c291048505ae2ad84b8827311cc1c540a387c6028a036c6d7049100c69328031115223540b580e500da00ec915924505820a9c93c923512b6449c93e935f239100c601d922b006249d409c803e82d7039401d922b227a0afc932409987621232018c03b00da0264106877d006201b401d82d280630264361806d007648ac806900f2bd244f410681c324f60134400877d0e4a09e40184123877e0e4a08cc47511a60e2a001c0df11d6239c9cc88d52ca6000cb924099823200ee099900f05de026401d92792e0e048c3a881370a120f1c1cf413784620a5a091c03b24f204cc3be8438807704cc072927b05de469c0369245024649d401d86ed0661048e099809901ca011493d900d24ca0ad491a895b00ce49f43a98439062a027c04d84ab0321026609982ef234e44f404c91c924ca048c93c82cb01c9048e8938549246901b6091922b026e01b489e91a70132472407282a9058648d48939278806300c491a409981e6049c0b6406d80da048c09b82fb24f6469c91580370ea209e40a691c902d622c443796f10132001a0b5c12324561ae409b91a7006e09f409cc35724c9026626c8099078d048e174813280db04dc036812305d204dc036812308721df408cd279245603941609264817b1ae449f829480db10e409c9251062a0ba43be80e524f248ac05e94e9058601b4b13913d02324dc40e9413985fa04ca09bc2eb026700740724073a6ae001a00ec073003a04cc15782c5246504ce039801d24620acc925407380e601ec0208439026604dc10681d90d8a04e40ad86d102e60c0c0328ff7070104e60b5807b0fbe04e20b5c01d247249541569268827301ec099804100e60834362843902d61b5c12484ad090a0d1c00e81af246248f49259259249e04e438486b50f461c8c8f3894b06ce2144ac7834f249106be3b19235055a49920b5c58d0a7a495c3b19282826f00746ac4133a26e00740994041803a010489b8133a2660ab489d404180e601ec02f820d090a0104362850502661dbc29487e30fba1bd40508f7d11a504ce03d8073090a141410686c50082076402f876f0a521f8c3ee86f52ee23df4469809f0b7d01ce00e807b00e6267c171816b026644dc8a081370e4206cc8a14137a22a44dc0ba8137227904ce039807b003a267c171816b035e48c48ce813302ea48e4390923b03671d5c3bd8438835f0acc157924a80e701cc0d981af290648a205bc0b7193506ce03981af003a48ca0d7c01d035e48c415c9222835f0ab4153922480e700740b980731fde3fdc1568ffe82e71f8c03d407380f65c1c2828045003a01cc0b981af1b1e0d9c48741af80f60114b8386c50a0a01cc0b9804b04da092434b86d92ace234c0f881b3035d09b603d82e3008a5c1c282807302e6012c151877b024505ce03d80a10fba234a039c07b2e0e141417180450d8a12cc09182a302e60604039417380f65c1c02282e30966048c1518173030e06be3ef837282e701ecb8385050d8a01ce03d85290701012e0d181cd03fd007603d907700f61b749a3807b02d605cc00e82b10ef60e94362804b0dba10e41248303097e150406e850504da01cc3ee81ae856301ec00e82b1057605cc7fb8ff90ef6225a00ec07b0dba0074912924b057e42fc89b42bba24e01ea00ec01d041906be2b4849c80e73c9c1628ffe803b0bec0d7807b224e1b7479d90bf053e0074170817300e201cc34682bd12be3c9c15d8fea835f01ec16d86dd217e449c0b980b7053e0af40d786c100e23cec00384490c3e18843e787e30c3906be36e90bf1ed6165c796872482e706bc0b942b1a0ee01ea0e9c35f05cd064683f81d3069501ee03d925324960b2c89b82b52462019c38288bd029f10e407dc835000d01eeb7385e1085a0b1c158876100f648cc03383830e0a10e4075926b029e056c2b98707238a468cb06926301f600540c84383adce10b4163807b008a0ac491980671ffe400404d809f03620e0c21682c7056248cc85f807a885b1784b739267085a0b14156913f246e019c14f80450dc622f40759281087212c40a7815b0ae6472c8d4960d032249da258c6e301d6019c80890130136027c25883838706074c83f45e1a4d20b1c93f45df8dde0f4c1c945dd81ce0c542b9825d02e917562388541096d17462ba87828b9f11c42b5952c8ab312d404c838a89270c842c343eb810a27042ac86ed126a2e34449849307d5049626581248b9b011c23245cb8efa09e22e3c8d30bd6027c24d45c58f0209e22e1c4710a8214ca2e0c55707c116fe06e82f48b7318346c5457181ce05d2129c2530ae221a2202c0e7080916de11091b68b53) (q (ReplayFast.packedGroup 6 0x72c0e380e507f20624033803d105210e418188370fbe06d42b0819b03660bac7c941cb802a071c1fc818900ce00f432b856d01ce159c13882fb0a1a1c6454682f9105206547d141c7807a005416b83f8836b06543a58fa28367195c25e82712a4d06060c082f4833b06c430084688313019c0c4974d05be4f6ca774189802a00f44c283f882b34f6c4c24067802a019c0ac4179802a0daa06dd2ef06aa4b2a033c01500ce0adc01e86572efa57349ed845b0a1a113c3c083f901ca132c49084390dda20a43ef8195161a0d24908835325ed019e15b803d0cae019cba689210c721352033c3930aea15842b6803d00ce0b544f285ab0fee00541fc8657056e036c21c80e505124f6c181868b08061d1417783df0a560ff496140678aea15b403380e9027709e40ec4067a82a0ada01ec03d097e00540ce8807007a15b441b813b056e05e40da818905d60fe43d886af03662c1cb66827301d21e4421f821b066e108c23a83c904b60ce403386c1097506d609d82fb007a15d413c856c82f320dc09d82b7033a201c01e85750ac2115436384f7092e129c3ed81792d9a0ce41394179802a20a43c882b7087e195c10d83d702f206d41e4858507aa065487041b5802a195c0ee833f0b72078c1fc41798c7a0f4410e413b836a04ec0bc819d0d9200f42ba85610ada1e4410d862b09ee133416e847310521f6c3ef874b0bd612ec1838341008a026a0dac19d0cae13520bcc6570c620014286413b802a0674403803d0aea10e42b0856d106e0bbc1fc81890f6204ec41487df03662c1c3a58178836719a42f1825f2802286c1858fc6831303a4070821b0c6a18bc0c48f0308461f3c249403d833a195c01e863903124d041e784d5056d00f60ce803d0ff21fdc3f98032807b067401e87b1002a0fe40ce827109ee1b1c41b84690022014c02393411e060adc26985b903c60f2483d828d03bd00f60ce87b1106a067441b8657007a06d40c297190d5e04ec28682fb099612f40b49740807b00541fc819d106e195c3d781b30c625b34139850d01ce03a419c803d04be3f141ac8ffe836706743ef8829106a10e40d98791106e5f3425e81c703961d2c45e800b068208b20e5c4bd02d22c340ca80e503364a020e3c01501ce0fe417d816910b906ce3f0819c835f0984099419d802a05661fc974d02b1066e37685ba832747fc90f8361255100560808014819f025c067418b8bce07cc1c5411bab460a84048838a820f1d2c0754103849e19e431181130a5e179c14c4101906e001a077c2790039033e04882f481931d4413c409383a202349a64085aee20bd40d4809303f501fe3d98b8e80fb10240d740798f6606e44f2951b0fee0a0404083e480ab07442c340418082039200ac0150902040c2258055157a0f141c98a230201015600a8055089a183400a84810206112c1038079091201fc2cd8055089a001c042818d0192033c1be8d8f04be05940b18409012615fc03e82fa819f17bc00a81068193005424081030896081c03c8489000e02140c9819b031a032403f933b12624e2c2f78055089a138422b837f01ce363c1be81cb29be527c06f960b11cd021699d893311321914042822281934cec49988990c8a06741118007010b031c10f407f802a040c240933b12620154226844b00fe097c042843b296e4cc41be4085802a033a03fc01500aa1134306801506f20054240810300aa113403c84890bde112c073821f031a046a03ec6cb08d101e602a8015089a120403c85370aaa154c2a6853b081210e40d8841108e214a41c5407981ca032403f8077002a120432281030ce624cc9b388990896081c32d8055089a138422b8085157a17bc03c81b100fa088c4b285a709ba43f43c3800701de062a08dcd8b0235062e2f780150b72046e1be8107a1a610ba077c007002a021455e89650c8a19cc49993670bde169c35d879b1132112c1038223018e24c4077840b105210eca5b837d04ea26ec26d84e304ee062c0e140ef800e005422583470f3a20a442c843b11e2288c06f407d802a021455e844b031a362c0d9837c80f317bc3228673126a2e34499936711ea01f403c94f3088a191c110819309e24d8427786b5098a131c427894f10ee1c7408386ed293e17242f840c980fe00542408645020619cc49889192716112c103825f2d56020c018801d082215ac13c407f802a120432281030ce624f4441807f04be21b417e801c80ff005424086450ce624cc9b38055089a01fc0428abd0bde03248b880ef0162452c1a8811b01d9032600a8481020601542268085157a00c426c840906fe1734a7984450b6d01fe00a84810c8a0154226807f0872155c2b78411091e11140428abc80ff00542408645020619cc49a8b8d1266226402a844d0896021403f8abd0a1e17bc0c681b306fa032443981b0836717bc00a90d3020310ec067c82906f103266c581651b1d01fe06480cf0c8a19cc49b896312664d9c49889192716081c32d801509c2115c110807f02ca021455e858f0bde25942d394f3088e110c26e84e90362150444384110f0e538c08081b3038e1d9ca7086eb08da12ea0e3c70b0e5e1cb433741b387821fbc11595f7038e592ca0f4085878a102c456800680ff088400a801d05fa059c894807f157a0f140d6840a80ff1914339893712c624cc9b380150bde) (ReplayFast.packedGroup 6 0x10e16680c7038602ac05388c510de036427480b5077e0e4c1b4848b2dfe0044021867704bd02d61b493db2605029e16680c703860da40534037859a031c0e1836903b202ac01b80a7ae4e01ce1dd8784806f049c09a83ef07ba0da401688c510de0364274803700af4f6c931403786d24f6c01b404980720b3406381d9000601241e1839304860f4c001812707de04d42e283dc80930b3406381d900ae012418a8439014e01cc97a40a7859a031c0ec816924b501ce3af87df25ed0126093804880af0b341e9812325e5012692d8a3f23a900e60018039059a01241c995a500e50126055802d2e4e231443780d909d2090c0938135059a031c0e181d907de015c1ee86b5014e012401b40a7859a031c0e1804924c500e638480ab014e0b3406381c303b2000c01683bf13ce2314437822b01b2136405a80b90072475a05cca3f0072498a05ac7090156029c16680c7038600e49814057824e476c51f926c806f05a451f812723ad000e02b800322fe00dc17482ef22f6457488c87090156029c8ba80b922de02d401a912b06ce4f6a05cc3550786037c6be9726816b015c01b82ef223245ec174915d0e12000c8bf80ab014e45d402dc6b50093001c38481a709b21c8c9dc8228807307240034037a2f600dc8ae80bf0ea2000c8bf914906c61af40d09348806f02fc3a8800322fe452402b82eb22f6446401b80bd0e0e1ddc8be4003800e015c8bd800305de0ba4364911922ba02ac38480a722ea069c029815906d20db48b78dab2255000e8bd80c122f23cfc79e914901a245740e182b7100e202405a805b0ea61d7c8be9177017218f400183bb078645bc3d987a50649000e01c800306c2326c024912a80b703048bc86ad00ae10e49a48781129e016c9cc89710cc244aa068d17b2292015c1759119006e030405f87510f021ddc8bb805b22fa1394383819f068e0d840ac8971225502fe05f80568183015c3be80bf84f200e2057d691040d016e8bb917922ea120c1f0405781ca458c01c803f85fe05e201cd17b0072458c01f8057087100e601c917702d244ea01cc03922ba45ec174803f08721d543af917d018245e202bc7570ec245f40699178807f1d4402b917b007e03e488c405780ae45ec01f911909b2139412b91770d96014c400855680af0c5417d803f8072457417580e705c6458c8bd9149022a030435c917d0eae1c1c21c8057000e1c744a793990cc244ac02d82db007e4fe48b9882b044100fe8a48265029200fc4b8917480b700e48ae917b05d6458c1718115018245f43ab870722921ae4003871d12a223b402b86dd04de099c0768207074210a40a493f922e5015ebdd80e4807300e402b916301a645e408a805b01ce45ec3b08439000e069c3ba9175037a170202dc2cd03b2015e02b91790fbe015c8bc917b062a00e4166805b0386057489d405b8dae1c244f786c52232092405580a722ea014c25280bf2b8e001a02bd17b0e120c5421c82cd0ebe45dc0aa8161224644640e180af00ae029c8ba93db068e0d9c8b783c300b65c9202bd17b062a10e43af917702aa448c0578161223244ac1c296f2807345f401c917702560b340ec9163059a45ec02b8251028a44ea02bd17d007245dc3ae870f118e2554494913b028a448c28987350cf61c7201cc03904e6015a01cd17d059a0c540aa81610872448c1289119015e231443780d101ae00dc01c84d9229245d43f4917b0ea645e2095c315059210e2060d14922f61ae406986d70fd61c5488c803704ce09f445788ed0182448c4ac83bb01bd030606987eb223200dc8bd86b904fa22c4437877301e602a410f812b0182036426c825728621294361808700a215dc143864d0bfe1e9ca164267a2920d8c132826722fd034e13480d304da09ce0af913a84db09a43b884390a7e458a134d16304da45da069d163223245ec0ec82fb01a609a48bb40d38d8a1b5c3b88737224604a405482730fd245d412480d284e704a4124856c84db45ec134c7630ede10e205fc5cb22fe45dc8bd86b504d2452436289ef0fe244648ae84e50e1202fc06b4269a2ee45fc8bd82692232139401b80d72ae60a52134c773028e1c4c40d825b9016001a128d12322ba4d7c8be424d87e6459a010c0210239005600a84c28487005412640a7802a029a07cc01501f108c600a825080bb005402e4013802a004a116c01507a9034e00a80d28457005439d4229802a5012111c01507fd088600a851e843f00545094207802a0fb2068c01501a1036600a80d881af005406b41f3802a307a0efc01513ad077600a8b4c83a7005461941cb802a30aa0e3c01517d506d624684bf103106ce26085fb08d106260ac800682d715140b54159906a00f2084c0150872157c1c3865f095103068bb812723b1019e1308030807b00541fc803d1052195c10d8067018216cc2848da7116e233c9ed805105ea06140da40c1802a019c1fc803d0cae03044f2806102b20812060c01500ce03a4b8183f91052195c3d888072b9a1abc060946b0369019e00a80e507f200f441b88290872195c03385090b42369c9ed851b0e96042426183ad032a0c4a033c03d00ce57349ed820513c9019e00a83f9007a20a415b882d05d61f7c07596db073900f600a803d00ce06241fc80e5106a10e40d982e92efa1eac41487df04525b6c4ce41b3802a)))) (q (q (ReplayFast.packedGroup 6 0x124014826b00de17a40e881cd08461684252822e80df11443658053033a001403781b5093211aa037c6cb00a60674282800504d606e40ea832900f101ae3658053033a09ac03584ff06e201ec211406b80ae00cc02486cb00a60674282800500d6074402a82012efa27942c0406b8a0a09ac1b882f5099e18f410a806704be07ecbbe825a80cf15b445140578d96014c01bd6e508d100ce02486cb00a60674282800504d600cc01b8469035a015c0fd83710402108c17a81cf0116097c18a81d8806f00cc02986cb033a00a4282800504d615d401b87770ede019c1c581d90bce11d407385030406018e119825e806f15d402980490d96067403582ef0efa142c26780628067014c365819d006e01bc23485750b420bbc019806b8a521742019c0530aea168417782e30d960674014826b10361dbc388806b027200cc0dc841680df06b40fd8201039e097a035c63b00a60124365819d00521414002826b0e22206c0f394f1100a262497d879308d215d402a84230b41019e17189590195018e135838b009711d41de40498cae001a020c55f1c6500e63658053033a012c033402980a61b2c002826b007200a4020819d00920bbc17480630c46189c1dc86532b4a0d9c196846904f24a5c282931d00d6031403980cf1226098a035ca3f03fe073c28385cf0639018e02482e900824a5c3658053033a00a401c8505000a09aca4082f500ce0744031883f04be085c1ed836906ce4bec1008469019d018e024827900510126020826b00a64a5c0028505007201ac17a86cb033a00a4024806f03b20b6c03183ab00a901be072843906064a5c033826b00a60bd427f807b03ea033c14b806e80f71b2c029819d0a0a0014031805508ea1f741c5406f8aba1bb4972404980824a5c024806700d7038416c81d880cf1b2c029819d04d60bd40e88203019e20f42344049907e014c02092970d96067401480390a0a0014135825f042e140c0ec82db05b20bd402484fd2c910126282826b00920eac4694049809208ec0654049839e085c71382008083012402080290072141402986cb000a09ac072806300ce01a432783cd0366520412c821728d618f426684fb019604741d593d680d3098400e4067855606ba031c0530d9601aa024c02900720bbc1748279107e014c365804908d2194cb59878102d6019a024c57511460232020c0290072141402980050496026c25384ad09560194031811900820bbc17488a307b20f6c1968279107e09844108518808300a412584a700a6026c0318125095a005c03b826b008210e407283030092084c0ca874b03224ba2024c04904b20f32024cd6900f60392020c26b107e01246b48040809309841204029809201a418a8029029604ca014c02901ce014c0248069062a076416c8573107e00e4135817500de0bd418c88ee80df00a40248069107e043c2ee40298072039c0248069107e0c542b9805303b200a416d88a30a0a1b2c002826b0812067494b807d03da091c03793d707160bcc27383a305ba1e5428b402980a61b2c13584690ca602840ce9297035a0a8c0148200814302840ba831904ba23bc11c810f0819028603180a0809300e402986cb0092029e2b6806b88d251bc003405780a61b2c0ce81d126b90126073805304d601ac0b8816f009220fc45181d900ae0b6412e8213001501ae07380390a0a014c365826b062a0ba402488a307b20f6c039816d065a01ac327865308d211d4053825d082a002a053c0530d960014053406b91460f6c196833504d6014c03985050d96001418d847b00d6029e0ce911080d7228c0b6806b0016093c283406baeee20c412e40698092039c01c8069014e228c01c8049014e02ac0a892970d96014c0ce80e70a0a001413581d905b607b403582f327ad02ae073817505d2228c1ed836703f5029e94b86cb00a60674135856d09fa054c2348029035a07f2034c0e500d205540a9801c80d3039c4518068811f0eac2f54069809200e4029800504d601a4035808f07b20d74199858b0b39023e07382e905b207b40ba88ef001608ec293406b8a0a014c365800504d6043c03581110a0e0ba416d8107051e0cf2034c04901ce00e428280530d9600141358069021e01ac037808d05d20b6c0ba82f304ba06cc2f5408d811a0f6a034c00500720124029826b00d20d74046c3692e9a001a034c0e705d20b640f68175066623bc09e8527063101260728049029a052c00e405781ce00e428280530d9600141358409252e023423482ed05ea01cc32980c30795012628280390092039c02b80a7026e014c365826b00d201cc19182d901d60bd441188ee80e70d74b61819680d3141400280530d9609ac047806500d211a432982190c79015e0b2816702650126072804902ca059c00e4049814e039c282813704d60014029803900ae194c0398049020d029e07388a280e7159ca3584cb272e0c3a02bc0e70072014c365800504d611a4afe856d011e0c3c0248107182e5f34246404981ce09ac0b1814d05d2141cb618240808715b42d040398ff2001a01bc0e70ae61682016c1b109820972001c039059a031c0e1800300920da40168073048500b616680c703860da4055802d026a049c01b80b5014e010c462886f01b213a402b40b5859a031c0e181d901560f741df9727118a21bc06c93db0259) (q (ReplayFast.packedGroup 6 0x1bb400c808708c61a2c14f95dc803304042bb800b002e004402682fb132200241cb8461003212342ff85930cca047c3a18249006900661e482d701da1ee41ba4011801209bc00f80170202002c00882f5003209040878117097900660058101002e00240088019009203b200cc2d703c60d1c9fd8f03081d004600c801100520ccc0c380ed03c618340fe802f013e056c17d4029aaea03b40148374802310d41e494548013007c00b800900220b9c346880108d25e6c1cb81c4805f004400c809f02cd0026005802f009a00243c082fa801300bc023800d003e002c004403982b21f0a004c0e505ce1a3434a8249053e0022017c01f001600bc2698d4a805f002c00b801f0f021694173868d0d2a200423482492f36010c076401f802e002c007801f007210e401780dd03860b6407286ed009203b402186c328621f7cb638468809300a41bb4043868e064c9a082d6807746a4916927f23e20d8410f402f807209e401740338f02134a00bc00b0086134c3c0800b0086134c13c803b0066002c02184d3002e09c42b3816701ca0124361907304921b5c00382d500a70654078404980a213fc0e1801704e20124345843d08d10126072937d053e3f640ca82d5000d010e01d803300a204040058465100250c42c985ad0d1600e42bb89910cca037401a82fa8073002c01c80dd062a0bea01dc05109fa16c42324033820200cc01d8041805e1e042bb403b80a200cc400868b08ca16b4a188101001600ec18a82fb02b6045201dc5931322199401a859305f6056c0448430806b10e40b380e50dda0224aee403384e2014401993570202002c27f84f709a6070c13785c50ae6059c0aa84f5091a1ffc01a830f07f500d69ab848d0f961ffc1378051006a0a942cf83cb07a21b0c08f9501050d00d6038934d136a0842019c00b00a20404019803509fe070c13782e70e9a1a3438b84690b2600ec25e946b03065c5c17a84131db900ee01980398f0200ba01ac80119362c2c0e1402f8016134c017403380a2002c01984ff02c22004585820c806709c400581c304de0b9c346869509d6001a017c2fb041a013405b40298f721622012c15f02d20bea00ac25d0061002e9ed8003034e001a002c25d0039000e080802f000610cc00540038006039c01780290a0a014c365800504d604cc18a82e9006600d420d8015004a012430e8f570b06177a012c51d0f9a0eac3e585df099a123410e828a802b0c5400a8167029a069200ac50500a61b2c002841b002a15b4234979b06ce177c012888f069900562678439002a05b201ac3150872014c13580350642133c01c80c502aa0056086803b080a0e6400a403980a61b2c31d80a7114500d62f485d707260d342ef926106d20d9c01a82970fc900ce09982e90006039c029826b00660e5410a810b2d8500ce0018133062a00a4073804104d6014c01c86cb00865df401982f5021e05f4033979b08d1010e28280430093014c002818e8087014c36585b4808317a402081551146009411f404184d6014c01283088073005c2d44033aefa0da4a2a4003807200bc13082e9005e00cc01485050006014c365841b000a09ac125809b094e234c2d087cd07561f2cb7187db036e1ddc04c40038726000c2ef926106d20d9c01ac04124e247b492191a524e600d402d4041884e0efc04e844c8007039402986cb08360e4c0028003008601044818083059601241e19247094a246a024d1c3024e4682020c0530d96106c282800504d60da41b396c708d20124020851d00af1f9424c85ea8083014c365841b04d617a41c681870fca0d1429484a5037210e4020803a809301242648394809310dc23a8075072217aa021c50504d609e4012882f27ae22fc20f81db111e050c2f58369082611f43f24003a34649a40019240807300bc0d7403385de06ba017c26b009200bc02b84a7012200cc0fa81a30072108c9de403384d6014c024802f00ae02442568409094e00cc365819d0a0a001402182ef084603ac0e685c72802018c1c4404384d6014c024802f00ae024420484a70d96067428280050086073c2e39401075608cc26685a10c79010e0178057081200cc12f802f00ae012425393bd007100de24885bd092900ce3658053006e00bc02486cb00521414002826b094e0f3424d84ad02f607e40fa87cd00660fd416e85a10e220bbc07540338a0a09ac3ed83730f2a0b74266863d0a16038410e402f80921b2c029819d005200cc017804300ae0f34155818b07161794bc8977d045d010e02986cb006e1b2c029819d0086094c002826b0556181c6c5850510625e44111841d06e207441418173270e0bd2021c83f0a0a014c00281ad00d604c2017c03301ca20fc21c825300921b2c029819d00521414002826b00860b8c17784ff10d205ec017806f00ba01ae0f7828f0fba033202ec6cb072620fc21c825301ca0c0c035802f00a606746c5805d25820efc1db881d08390176129812f00b901be31d8139071603ac3fd84710621017641f843904a6152c07283030d9609ac24c83f5062e042432f805d08ce0e9c4b5406b84d602c48b5915b0ebe1d541e1916922da45843cb8316805f1574017404380661b2c029803705561682019c06b00ae1b2c029819d04d600ccbbe837103f608040e881cf0846097c021403380d618ec31b80570066) (ReplayFast.packedGroup 6 0x53a03dc255029d0196032814e80bb01740a7406f89da053a034c9c1029d019e96e814e80bf587c0a74055860a053a023c301029d0116397814e807f153c0a7403d8aa6053a01dc55f029d00e6376814e80671dac0a7402f808e053a014c6e7005208f4015c639005500a6373843680471024019402180060e7a00bc0a301d9003e4118046801b18741f94003800e00340ac865700060c7c017850a8007003c006802901c2195c0ac84491016000c102400f8f660562006c14f000e003400780e5004200fc02f80690a0203840ac8505002e1584041882900461ecc033860d0fba11244058063052618cc040803900de4592011c10102b220a403f800f01ca005c2b086ed001a008401f806909f21404074803b21320c34011809f00aa201c08b82450c1a4edc022401782b20404006800f01ca008402f806909f2140407480e100f6005c01e803a802f06c4072802311c2024424f80cf002e158c17882330b32068c41280f480d300342e2800d01ca040403440398ea200e2012c751004902163a8824880fb1d442bb407b8ea212f203cc751132101d63a8838e80e71d440ca4071a8fe0e4a037c3bb016501b63a8823080d70d741c94067af1a0e4a013c027072501063a8804080cb1d4438940638776088202ec751080d016e835839280ab41ec1c940539ae60e4a026d15f0725012e3fc839280930cb41c940478ea21232022c3bb117d00f60ac87b309c6136c0db403b82b200340808069001200ec21c803d0dda06c425d85e50f6608ba01ec00d001e0404034805f01d2038400496ad0362012c25d403b82b20d1c00684d90ea215d4041819b22d2463417f80af0cf9008e1bf801c8037199c824400f80360bec3c0800e8037006c140818880431e0413c800c8037006c099800d04f2006c3c08132803700ec004801b01f6123428a81588037003401d825f00360084011882b0735008e006826104be002425e80070362073c33485a302b2195ca7789db0a1a091431884cd104217ac23983a08043006c006803b04be0084411881d046e07a41cd4021801a098412f800913b6091200dc03b001a098412f81cf01aa08d400d85650996148c29280210c4a18cc30688188043209c0f285db2f99006e00d882b000d006e01d80d5001a098412f8669001212f400d87ff00465ddc08e803d05b6574200dc00d008a006c01040458076003412f823501aa19a40048045114a209c05d81e50bb60752022c9590276003201ec1b1001a04742a88054807720fc00680e50cee03ba01cc0410fbe07440f8846f008a027a012d5670491003e004800f000d00460498084801b001c006800901ce15cc007d4ef0f6600f2006c04700760c5421c800d01ce1364284800f01ca1bb4003803d004a0d1c1dd85432372035c58880de801f039c28486c3008e00ec18a800d01ca01b4124803903121b742828011001e20c4029400f801e00ea023c4cb080a001a021c7df08dd01063f183808077039c014400d81ce00340144033800a039200fc36f0a8e1042006c00d02c60f34007c315086600ca006c315001a0ed400f800f10620652007c01f04a60034073800f0073002c284400f8982039401c800f09c61f7c0788425053d00e61c581391fb211d414f401f862a00cc00f83e100160034072843901ce228c0bf81c3000e199c229800d062a039c202803d004a18c426784cd0b2209ecb13931d005a05b2019c48d080a00f4017c7b30b55007e18a80e70a12114c22a85a108661234ae3851a801f194c26b84510fbe508a006c0e7001e00342288508801f0c5407383cd09820544092802f07c204e40058342801b039418a80e7001a2a7400f802f07c2002c007816d06861b8c09c85d7005a100417c82f0801f0544b0e800e805f082c2158287005e142200fc0e708aa1422006c3150b0a04942658111021a1014246881f104612fc2bd84e30fbe1d042ea86c30436002c22a80ff003e003401940358362102425b4033842211ba014c0290a1100be00581c2805711e4088852e8053002c17d4025880a002c38c81c2803f165c27184ae803342547db81291f09005e03281cf0135004609b81892bd1003620d800d08d2015419d8056801b194cbc3815903890026004800d065e06ac25284a70016039413c80fc801b039400685c50016002425384a501f900360068009094e1294008800b01ca003eaee802b10e900360728009094a129c251800b001a003c2c98f43276e4c72007c00d002200242b684a70946002c23780512ada084434595090539003600880090ada129c00586c712e2005c1728177001a003c00c81fb053e0a6c0e1869505ce4dc40f187b301d9006614f829b0d2a1a5c3e181c3172e0b9a00bc0090ada25c42ab84a5094e128c00584590b5e0e5c2c980e5022a3d0c0b0848d03861ee43ed82cf01161062008c00b02d2002425284a7022900260058009004a002c00885c509a5004608080408013007c0058009002208340e1816109fe326a008c009001601340e14009802e002c00480110d8e118c3dc885d01d90046005801708dd0026004800b0065002600480170202002c008804d003213f427b84d308be117421c80e504f21bb42b38155005203b4416815900721e3caab842b09ea0f2c0f2402986ee1f7c8e5803b015246a200cc011008e003421c800b01ca))) (q (ReplayFast.packedGroup 6 0x5a000c001000a039400581c10021001629c800b0002005402081c68003003412e8007000200c400495ff000a01b40074005800e00343e7804b0f660124038821b004e0dcc13f80e52baa0fdc002911d00d5003e00180010062002c076800f001249a49259263005205848d14017809a1044079803a800314dc000801e8023006c00e802c801b0784005c1dd0072040400581c70006091c0e7805b00a6044c019801f00be01cc03c927c80170114005836f000e073c0018247001a00040109517001257fc0ef8011002d003600c8003048e0032005c0450032002c00680070016011429c800100120084aff87788043001c0348935171a0064012802b031a03940cd803700ee07ea005c0450a72000c0058779006a0d6c000815302d203940038001001200940348935171a008c00d819b00f60084971872708da029c29a4045838e00ce00181b1048e00ca01ec541000100e6080803906de10cc0178931044a074c11680731f8100e608081dd000e000400495ff06de072c072800300021504015818d004a01a449a8b8d0a6e00e401e803700ee16e40f94043813a05e2020c0f702f100fe1f8817880430f9c010403d810205e201dc209004100d60378020805b4c840bc402ba9e60082014c4e90041009622280208047190c010401d876605e200dc04702f1006601f8020802b00f4010400f875e05e2000c1790002001c4148019001e013c00c8015000e019400e400b800e195445680ed2bfe1ec41cb800b00c2261200cc02d002b005408981c6801f00640898151001e00540448030803300b4010801902ba058c0728007002a144401f80390036008c8dc918523be016411580a90209006e01080e5007200fc00c815d02c6001c3328511008214cc2e985e70bca187400e801b26450076298803b0d8216aa00dc021007200fc8c291df014a0164174800b10f2089a00cc021001e006c00c400f802a003c0e34019804200740b680150a7214b40148019012900760038015004a007441b8538803b038c06e800f088214b417a802b02f90056010822501ca00d401f8039003a05e4003883710520054193931f084209d498787b30145007601a801d000e010c01d868d0d8216ac41484768087008401a8003003a00fc0a88030806b000c00e80070cca11c425f809b09c600b40a6810d0222051c2ea808d006a01043ef87dd043611bc02b8051030100d6003808d10520172016c00708e212fc04d85c3004720a4032401d804205e407280470006008c07180dd000e08943328837000a1834016803f008a42543ef87dd04364b541d6801d01da055c1b8943905ea0a141f9402d8c1a19942388409006a026c04c86c309c6164c32a87b104360bdc279828300ad008e17d800b0042000c11280230032001c02181748047001c41b8003044a097401184710069008e011802d009f0394022c02102f200fc023803925c900b600186c5005a052c01dc59500f900b6010803f044a097400180cb01ca01b42dc803a8047083c0018225009e0114011810104ba07d40f781f70196043408882f5030a068c07680e52efa137c036803901b5008e02280070006089401685d5106e008a022c021000e000c1128175006200fc021c02309822b42020c5d9139100ee0a8814b02a6589c12692d480671024a72402f810e0082012c021003700f40184019807e00c2009c80d00c62122007c113001e18e423f96950205003e23f811305a2040a006c0790061000e0bc8001800e20dc02a836f0076021412f866904c2073c006800f03ea000404992d52116480c0018009093e4b4c0fc87db00ce0d943d1400181421f7c020846f0002422a007c05506de00ec042825f04c20034055800f0006027c03a8471039e19a43ee85eb0126422a007c09325a90036072836f0076003437582cb0582003c04f914a801f039400682c1056a0b2c01c86eb010a098430683ad01da07841d3801304be073c334836f0076015404b8091003201d4004849f1c1a01fc49e8883027e03cc178801b0fca07e43d9800f06f5006e3e781f2803318340e786690032176c2f287cf023612d40059288803318343f287b3000d0036042826101ca18341d680ed074e097c0e7866906de00ec02a800d00ee07d400d802f03d606fc03f893d110604fc0a080f3018e00640fc802501264b92012c025094100668798043003100be01d85e50f9e1f2c090808b010e24f449b888312c604fc01980f30e4e01142998466803701dc306803b00ea000c004849f1c1a01fc49e89371106258c09f803301e61c9c29a837b0c4618dc0fc801b005e1f6c405400d810a0984072860d075a03b40f083a70026097c0e7866906de00ec02a820106e206a40d6807f126e258c0198727001a01d4001809f08e2104c1bd84db09a2023a006c0e50cd202b404180990bca1764049800c815b024c8b340ab810a183413040a78fbe16aa051c3ad01d9010e000804281431b14360846e813f000c03a800908e206ea042c0e501260072007c00f029d0096012814e80fb02140a74003800601f40a74079829e000c03c4075829e000c03a409d87d6053a039c073029d026e00185588133000c2bc40938192053a046c003034d022e0018486803f007c0a74089829e000c056406d80da053a043c3e9029d02060cc814e80ff000c0eb40418082) (q (ReplayFast.packedGroup 1 0xdbc0e9800b0bee00fc0f940018016000c1b78001007a010c072400180020dbc0178931279210cc039801303a50006000804d06de10cc001811300e6) (ReplayFast.packedGroup 0 0x8080e500160004219801b003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37257 : (runProg 6 (evenMask 217) (s37257,get4 s37257 0) p37257).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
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
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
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
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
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
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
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
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h16 h22 h23 h30 h62 h64 h78 h84 h87 h92 h118 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37257 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u109 Z3150 109),(R (R Z6256 u16 16) u92 92),(R u1 Z3 1)⟩,⟨(R Z615 u92 92),(R Z4245 u62 62),Z7200,(R Z615 u92 92)⟩,⟨Z1588,(R (R Z5077 u78 78) u84 84),Z1588,Z1588⟩,⟨(R u107 Z2272 107),(R (R Z5546 u23 23) u87 87),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z159,Z3397,Z6438,Z159⟩,⟨Z927,Z4468,(R Z7389 u16 16),Z927⟩,⟨Z1840,(R Z5173 u78 78),Z1840,Z1840⟩,⟨(R u49 Z2495 49),Z5664,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z318,Z3619,(R Z6674 u118 118),Z318⟩,⟨Z1219,Z4775,(R Z7727 u118 118),Z1219⟩,⟨Z1984,(R (R (R Z5325 u22 22) u62 62) u84 84),Z1984,Z1984⟩,⟨(R u124 Z2671 124),Z5818,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u65 Z434 65),Z3881,Z6857,(R u65 Z434 65)⟩,⟨Z1365,(R Z4947 u84 84),Z1365,Z1365⟩,⟨Z2094,(R (R (R Z5425 u22 22) u23 23) u87 87),Z2094,Z2094⟩,⟨(R u128 Z2886 128),Z6074,(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u128 Z3244 128),Z6296,(R u65 Z29 65)⟩,⟨(R u30 Z688 30),(R (R (R Z4314 u22 22) u23 23) u87 87),(R Z7287 u118 118),(R u30 Z688 30)⟩,⟨(R Z1623 u87 87),(R (R (R Z5104 u23 23) u78 78) u87 87),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 Z2314 109),(R (R Z5567 u23 23) u87 87),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3463,Z6482,(R Z191 u84 84)⟩,⟨(R Z986 u84 84),Z4556,(R Z7451 u92 92),(R Z986 u84 84)⟩,⟨Z1873,(R Z5203 u84 84),Z1873,Z1873⟩,⟨(R u113 Z2517 113),Z5709,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3708,Z6736,(R Z351 u87 87)⟩,⟨Z1254,(R (R Z4821 u23 23) u87 87),(R Z7833 u118 118),Z1254⟩,⟨Z2025,(R Z5353 u84 84),Z2025,Z2025⟩,⟨(R (R Z2758 u22 22) u62 62),Z5958,(R (R Z2758 u22 22) u62 62),(R (R Z2758 u22 22) u62 62)⟩⟩,⟨⟨Z484,(R Z4041 u62 62),(R Z6921 u16 16),Z484⟩,⟨Z1414,(R (R Z4973 u23 23) u87 87),Z1414,Z1414⟩,⟨Z2174,(R Z5446 u22 22),Z2174,Z2174⟩,⟨(R Z2971 u62 62),Z6114,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u128 (R u124 Z3308 124) 128),(R Z6336 u118 118),(R u65 Z62 65)⟩,⟨Z774,(R (R Z4381 u23 23) u87 87),(R (R Z7322 u16 16) u92 92),Z774⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5126 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 Z2330 45),Z5591,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3521,(R Z6546 u92 92),(R u65 Z237 65)⟩,⟨Z1004,(R Z4616 u62 62),Z7572,Z1004⟩,⟨Z1890,(R Z5245 u62 62),Z1890,Z1890⟩,⟨(R u113 Z2550 113),Z5743,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3769,(R (R Z6775 u16 16) u118 118),(R Z379 u16 16)⟩,⟨Z1304,Z4867,Z1304,Z1304⟩,⟨Z2054,(R Z5376 u84 84),Z2054,Z2054⟩,⟨Z2827,Z5998,Z2827,Z2827⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4128 u78 78) u84 84),(R Z7056 u16 16),(R u43 Z519 43)⟩,⟨(R u30 Z1470 30),Z5005,(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u43 Z2214 43),(R (R Z5510 u23 23) u87 87),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2992,Z6160,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3351,Z6402,(R u1 Z101 1)⟩,⟨(R Z829 u78 78),(R (R Z4405 u23 23) u87 87),(R (R Z7354 u16 16) u92 92),(R Z829 u78 78)⟩,⟨Z1777,(R Z5149 u78 78),Z1777,Z1777⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5616,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z283,Z3582,Z6620,Z283⟩,⟨(R Z1090 u87 87),(R Z4714 u62 62),Z7664,(R Z1090 u87 87)⟩,⟨Z1955,Z5272,Z1955,Z1955⟩,⟨(R u113 Z2613 113),Z5775,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z395,Z3828,Z6818,Z395⟩,⟨(R u30 Z1324 30),(R Z4920 u78 78),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2076,(R Z5402 u84 84),Z2076,Z2076⟩,⟨Z2853,Z6036,Z2853,Z2853⟩⟩,⟨⟨Z565,(R (R Z4182 u62 62) u78 78),Z7160,Z565⟩,⟨(R u30 Z1522 30),Z5050,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u107 Z2236 107),(R (R Z5528 u23 23) u87 87),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u128 (R u124 Z3090 124) 128),Z6214,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u128 Z3196 128),(R Z6266 u16 16),(R u1 Z12 1)⟩,⟨(R u45 Z625 45),Z4252,Z7235,(R u45 Z625 45)⟩,⟨Z1599,(R (R Z5081 u78 78) u84 84),Z1599,Z1599⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z5551 u23 23) u87 87),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩⟩,⟨⟨Z164,Z3412,Z6452,Z164⟩,⟨(R Z933 u84 84),Z4492,Z7405,(R Z933 u84 84)⟩,⟨Z1853,(R (R Z5185 u62 62) u78 78),Z1853,Z1853⟩,⟨(R u49 Z2505 49),(R Z5670 u62 62),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z326 u23 23),Z3637,Z6682,(R Z326 u23 23)⟩,⟨(R (R Z1223 u22 22) u23 23),(R Z4792 u84 84),(R Z7745 u92 92),(R (R Z1223 u22 22) u23 23)⟩,⟨(R Z1992 u118 118),(R (R (R Z5330 u23 23) u84 84) u87 87),(R Z1992 u118 118),(R Z1992 u118 118)⟩,⟨(R u49 Z2688 49),(R Z5830 u62 62),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3886,Z6871,(R u65 Z449 65)⟩,⟨Z1385,(R Z4953 u22 22),Z1385,Z1385⟩,⟨Z2100,(R (R (R Z5430 u22 22) u23 23) u87 87),Z2100,Z2100⟩,⟨(R u49 Z2902 49),Z6082,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u128 (R u124 Z3291 124) 128),Z6306,(R u65 Z34 65)⟩,⟨(R Z746 u16 16),(R (R Z4369 u23 23) u87 87),(R (R Z7297 u16 16) u92 92),(R Z746 u16 16)⟩,⟨(R u30 Z1627 30),(R (R (R Z5108 u23 23) u78 78) u87 87),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u109 Z2318 109),(R (R Z5572 u23 23) u87 87),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3488,(R Z6496 u92 92),(R u1 Z195 1)⟩,⟨Z992,Z4570,Z7481,Z992⟩,⟨Z1877,(R (R Z5222 u23 23) u87 87),Z1877,Z1877⟩,⟨(R u113 Z2521 113),(R Z5715 u62 62),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z356,Z3733,(R Z6748 u16 16),Z356⟩,⟨Z1278,Z4838,Z7846,Z1278⟩,⟨Z2038,(R Z5362 u84 84),Z2038,Z2038⟩,⟨Z2789,(R Z5968 u16 16),Z2789,Z2789⟩⟩,⟨⟨Z499,Z4056,(R Z6927 u16 16),Z499⟩,⟨Z1419,(R (R Z4978 u23 23) u87 87),Z1419,Z1419⟩,⟨Z2178,(R Z5450 u22 22),Z2178,Z2178⟩,⟨(R u124 Z2976 124),Z6122,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3318,Z6356,(R u65 Z66 65)⟩,⟨Z809,(R (R Z4386 u23 23) u87 87),(R Z7332 u16 16),Z809⟩,⟨Z1749,(R Z5130 u78 78),Z1749,Z1749⟩,⟨(R u45 Z2336 45),Z5600,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z256,Z3545,(R (R Z6554 u92 92) u118 118),Z256⟩,⟨Z1008,(R Z4644 u62 62),(R Z7633 u92 92),Z1008⟩,⟨Z1913,(R Z5256 u62 62),Z1913,Z1913⟩,⟨(R u113 Z2557 113),Z5753,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z383,Z3800,(R Z6783 u92 92),Z383⟩,⟨(R u30 Z1308 30),(R (R Z4905 u78 78) u84 84),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2058,(R Z5381 u84 84),Z2058,Z2058⟩,⟨(R Z2836 u87 87),Z6006,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u43 Z530 43),(R (R (R Z4136 u23 23) u78 78) u87 87),(R Z7062 u16 16),(R u43 Z530 43)⟩,⟨Z1503,(R Z5010 u62 62),Z1503,Z1503⟩,⟨(R u43 Z2223 43),(R (R Z5515 u23 23) u87 87),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z6174,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3373,(R Z6410 u92 92),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4413 u23 23) u62 62) u87 87),(R (R (R Z7358 u16 16) u92 92) u118 118),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1781,(R Z5153 u78 78),Z1781,Z1781⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5639,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z292,Z3599,Z6634,Z292⟩,⟨Z1122,Z4720,Z7675,Z1122⟩,⟨Z1962,(R Z5296 u62 62),Z1962,Z1962⟩,⟨Z2626,(R Z5781 u62 62),Z2626,Z2626⟩⟩,⟨⟨Z399,Z3842,Z6824,Z399⟩,⟨Z1342,Z4926,Z1342,Z1342⟩,⟨Z2080,(R Z5408 u84 84),Z2080,Z2080⟩,⟨(R Z2864 u64 64),Z6046,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4192 u84 84),(R Z7177 u16 16),(R Z588 u16 16)⟩,⟨(R (R u30 (R Z1541 u22 22) 30) u62 62),(R (R Z5057 u78 78) u84 84),(R (R u30 (R Z1541 u22 22) 30) u62 62),(R (R u30 (R Z1541 u22 22) 30) u62 62)⟩,⟨(R u107 Z2240 107),(R (R Z5533 u23 23) u87 87),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u45 Z3117 45),Z6226,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3234 u64 64),(R Z6274 u16 16),(R u65 Z21 65)⟩,⟨(R u45 Z634 45),(R Z4270 u84 84),(R Z7252 u92 92),(R u45 Z634 45)⟩,⟨Z1610,(R (R (R Z5086 u62 62) u78 78) u84 84),Z1610,Z1610⟩,⟨(R u45 Z2300 45),(R (R Z5555 u23 23) u87 87),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z176,Z3433,Z6466,Z176⟩,⟨(R Z958 u23 23),Z4521,Z7428,(R Z958 u23 23)⟩,⟨Z1860,(R (R (R Z5194 u23 23) u84 84) u87 87),Z1860,Z1860⟩,⟨(R u113 Z2509 113),(R Z5685 u62 62),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z333,Z3654,(R Z6696 u118 118),Z333⟩,⟨Z1241,(R Z4798 u84 84),(R (R Z7755 u92 92) u118 118),Z1241⟩,⟨Z1996,(R (R (R Z5336 u23 23) u84 84) u87 87),Z1996,Z1996⟩,⟨(R u113 Z2718 113),(R Z5855 u62 62),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z463,(R Z3987 u84 84),(R Z6885 u16 16),Z463⟩,⟨Z1401,(R Z4960 u22 22),Z1401,Z1401⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5434 u22 22),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u113 Z2928 113),Z6090,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u128 (R u124 Z3296 124) 128),Z6318,(R u1 Z38 1)⟩,⟨Z750,(R (R Z4373 u23 23) u87 87),(R Z7308 u16 16),Z750⟩,⟨Z1659,(R (R (R (R Z5113 u23 23) u62 62) u78 78) u87 87),Z1659,Z1659⟩,⟨(R u109 Z2322 109),(R (R Z5577 u23 23) u87 87),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u1 Z213 1),Z3495,Z6514,(R u1 Z213 1)⟩,⟨Z996,(R Z4582 u62 62),Z7509,Z996⟩,⟨Z1881,(R (R Z5226 u23 23) u87 87),Z1881,Z1881⟩,⟨(R u49 Z2525 49),Z5725,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z363,Z3758,(R Z6764 u16 16),Z363⟩,⟨Z1284,Z4851,Z1284,Z1284⟩,⟨Z2046,(R Z5367 u84 84),Z2046,Z2046⟩,⟨Z2804,Z5978,Z2804,Z2804⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4068 u23 23) u87 87),(R Z6995 u92 92),(R Z506 u78 78)⟩,⟨Z1427,Z4991,Z1427,Z1427⟩,⟨Z2199,(R Z5484 u22 22),Z2199,Z2199⟩,⟨(R u124 Z2984 124),(R Z6132 u92 92),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3322,Z6372,(R u65 Z70 65)⟩,⟨Z820,(R (R Z4392 u23 23) u87 87),(R Z7337 u16 16),Z820⟩,⟨Z1768,(R Z5137 u78 78),Z1768,Z1768⟩,⟨(R u109 Z2358 109),Z5607,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R Z268 u22 22),Z3550,(R Z6562 u92 92),(R Z268 u22 22)⟩,⟨(R (R Z1064 u22 22) u23 23),Z4680,(R Z7644 u92 92),(R (R Z1064 u22 22) u23 23)⟩,⟨(R u109 Z1930 109),Z5262,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2579 49),Z5757,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z387,Z3814,Z6794,Z387⟩,⟨(R u30 Z1312 30),(R Z4910 u78 78),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2062,(R Z5392 u84 84),Z2062,Z2062⟩,⟨Z2840,Z6012,Z2840,Z2840⟩⟩,⟨⟨(R u107 Z547 107),(R Z4152 u78 78),Z7112,(R u107 Z547 107)⟩,⟨Z1510,Z5016,Z1510,Z1510⟩,⟨(R u107 Z2227 107),(R (R Z5520 u23 23) u87 87),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3037 107),Z6186,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3380,Z6422,(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4418 u23 23) u87 87),(R (R Z7373 u16 16) u118 118),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1815 107),(R Z5159 u78 78),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5652 u62 62),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R Z298 u78 78),Z3604,Z6646,(R Z298 u78 78)⟩,⟨(R Z1142 u94 94),(R Z4749 u62 62),(R Z7682 u118 118),(R Z1142 u94 94)⟩,⟨Z1966,(R Z5305 u62 62),Z1966,Z1966⟩,⟨Z2651,Z5789,Z2651,Z2651⟩⟩,⟨⟨Z403,Z3849,Z6833,Z403⟩,⟨(R (R Z1355 u92 92) u94 94),Z4933,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2085,(R (R Z5417 u62 62) u84 84),Z2085,Z2085⟩,⟨Z2872,Z6054,Z2872,Z2872⟩⟩,⟨⟨Z593,Z4206,(R Z7183 u16 16),Z593⟩,⟨Z1573,(R Z5066 u78 78),Z1573,Z1573⟩,⟨(R u43 Z2244 43),(R (R Z5537 u23 23) u87 87),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3127 u62 62),(R Z6240 u16 16),(R Z3127 u62 62),(R Z3127 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 Z3238 128),(R Z6284 u16 16),(R u65 Z25 65)⟩,⟨(R u109 Z663 109),(R (R Z4307 u62 62) u84 84),Z7280,(R u109 Z663 109)⟩,⟨(R Z1619 u87 87),(R (R Z5096 u22 22) u78 78),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u45 Z2310 45),(R (R Z5561 u23 23) u87 87),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z185,Z3452,Z6474,Z185⟩,⟨Z982,(R Z4546 u62 62),Z7442,Z982⟩,⟨Z1866,(R Z5198 u84 84),Z1866,Z1866⟩,⟨(R u113 Z2513 113),(R Z5700 u62 62),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3680,(R Z6721 u92 92),(R Z347 u87 87)⟩,⟨(R (R Z1248 u84 84) u87 87),(R (R Z4815 u23 23) u87 87),(R Z7761 u92 92),(R (R Z1248 u84 84) u87 87)⟩,⟨Z2018,(R Z5343 u84 84),Z2018,Z2018⟩,⟨(R u113 Z2726 113),(R Z5871 u62 62),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z475,Z4010,Z6895,Z475⟩,⟨(R Z1409 u92 92),(R (R Z4966 u23 23) u87 87),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5439 u22 22),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2942,(R Z6106 u16 16),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u128 (R u124 Z3303 124) 128),Z6328,(R u1 Z42 1)⟩,⟨Z755,(R (R Z4377 u23 23) u87 87),(R (R Z7316 u16 16) u118 118),Z755⟩,⟨(R (R Z1672 u92 92) u94 94),(R Z5117 u78 78),(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R u109 Z2326 109),(R (R Z5583 u23 23) u87 87),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3501,(R Z6538 u92 92),(R u65 Z227 65)⟩,⟨Z1000,Z4596,(R Z7528 u92 92),Z1000⟩,⟨Z1886,(R (R Z5230 u23 23) u87 87),Z1886,Z1886⟩,⟨(R u49 Z2529 49),(R Z5736 u62 62),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z372,Z3762,(R Z6768 u16 16),Z372⟩,⟨Z1293,Z4860,Z1293,Z1293⟩,⟨Z2050,(R Z5372 u84 84),Z2050,Z2050⟩,⟨Z2816,Z5986,Z2816,Z2816⟩⟩,⟨⟨(R Z510 u78 78),Z4108,Z7022,(R Z510 u78 78)⟩,⟨(R Z1439 u60 60),Z5001,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2204,(R Z5498 u22 22),Z2204,Z2204⟩,⟨(R u124 Z2988 124),Z6148,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3328,(R Z6388 u118 118),(R u1 Z89 1)⟩,⟨(R Z824 u78 78),(R (R Z4401 u23 23) u87 87),(R Z7341 u16 16),(R Z824 u78 78)⟩,⟨Z1772,(R Z5143 u78 78),Z1772,Z1772⟩,⟨(R Z2381 u78 78),Z5611,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨(R Z272 u22 22),Z3560,Z6610,(R Z272 u22 22)⟩,⟨Z1076,(R Z4704 u62 62),(R (R Z7648 u92 92) u118 118),Z1076⟩,⟨Z1943,Z5268,Z1943,Z1943⟩,⟨(R u113 Z2603 113),Z5767,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z391,Z3823,Z6803,Z391⟩,⟨(R u30 Z1319 30),(R Z4914 u78 78),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2066,(R Z5397 u84 84),Z2066,Z2066⟩,⟨Z2846,Z6022,Z2846,Z2846⟩⟩,⟨⟨(R u107 Z556 107),(R Z4168 u78 78),(R Z7131 u92 92),(R u107 Z556 107)⟩,⟨(R Z1516 u94 94),(R Z5045 u62 62),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2232 107),(R (R Z5524 u23 23) u87 87),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3045 107),(R Z6196 u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨Z151,Z3388,Z6430,Z151⟩,⟨(R Z906 u22 22),Z4430,(R Z7383 u16 16),(R Z906 u22 22)⟩,⟨(R u107 Z1828 107),(R Z5166 u78 78),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2483,Z5657,Z2483,Z2483⟩⟩,⟨⟨Z305,Z3615,(R Z6660 u118 118),Z305⟩,⟨(R (R Z1146 u94 94) u118 118),(R Z4757 u78 78),(R Z7694 u92 92),(R (R Z1146 u94 94) u118 118)⟩,⟨Z1973,(R (R Z5314 u22 22) u84 84),Z1973,Z1973⟩,⟨(R u124 Z2662 124),Z5798,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u1 Z414 1),Z3868,(R Z6843 u92 92),(R u1 Z414 1)⟩,⟨Z1360,(R Z4940 u84 84),Z1360,Z1360⟩,⟨Z2090,(R (R (R Z5421 u22 22) u23 23) u87 87),Z2090,Z2090⟩,⟨Z2876,(R Z6062 u92 92),Z2876,Z2876⟩⟩,⟨⟨Z609,Z4224,Z7191,Z609⟩,⟨Z1579,(R (R Z5071 u62 62) u78 78),Z1579,Z1579⟩,⟨(R u43 Z2251 43),(R (R Z5542 u23 23) u87 87),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3141 109),(R Z6248 u16 16),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u109 Z3151 109),(R Z6261 u16 16),(R u1 Z4 1)⟩,⟨(R Z616 u92 92),(R Z4246 u62 62),(R Z7228 u92 92),(R Z616 u92 92)⟩,⟨Z1591,(R (R Z5078 u78 78) u84 84),Z1591,Z1591⟩,⟨(R u107 Z2273 107),(R (R Z5547 u23 23) u87 87),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z160,Z3399,Z6440,Z160⟩,⟨(R Z930 u84 84),Z4476,(R (R Z7392 u16 16) u118 118),(R Z930 u84 84)⟩,⟨Z1849,(R Z5179 u78 78),Z1849,Z1849⟩,⟨(R u49 Z2496 49),Z5665,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z321 u23 23),Z3620,(R Z6676 u118 118),(R Z321 u23 23)⟩,⟨Z1220,(R (R (R Z4785 u23 23) u84 84) u87 87),(R Z7741 u92 92),Z1220⟩,⟨Z1987,(R (R (R Z5327 u23 23) u84 84) u87 87),Z1987,Z1987⟩,⟨(R Z2677 u84 84),Z5819,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u65 Z437 65),Z3883,Z6863,(R u65 Z437 65)⟩,⟨Z1368,(R (R Z4950 u62 62) u84 84),Z1368,Z1368⟩,⟨Z2096,(R (R (R Z5426 u22 22) u23 23) u87 87),Z2096,Z2096⟩,⟨(R Z2889 u118 118),Z6076,(R Z2889 u118 118),(R Z2889 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u128 Z3246 128),Z6298,(R u65 Z30 65)⟩,⟨(R Z693 u16 16),(R Z4318 u22 22),(R Z7293 u16 16),(R Z693 u16 16)⟩,⟨(R Z1624 u87 87),(R (R (R Z5105 u23 23) u78 78) u87 87),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u109 Z2315 109),(R (R Z5568 u23 23) u87 87),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z192 u84 84),Z3464,Z6484,(R Z192 u84 84)⟩,⟨(R Z988 u87 87),Z4560,Z7474,(R Z988 u87 87)⟩,⟨Z1874,(R (R Z5206 u62 62) u84 84),Z1874,Z1874⟩,⟨(R u113 Z2518 113),Z5710,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3710,(R Z6738 u92 92),(R Z352 u87 87)⟩,⟨Z1255,(R (R Z4822 u23 23) u87 87),Z7834,Z1255⟩,⟨Z2029,(R Z5356 u84 84),Z2029,Z2029⟩,⟨(R (R Z2759 u22 22) u62 62),Z5960,(R (R Z2759 u22 22) u62 62),(R (R Z2759 u22 22) u62 62)⟩⟩,⟨⟨Z488,(R Z4043 u62 62),(R (R Z6922 u16 16) u92 92),Z488⟩,⟨Z1415,(R (R Z4974 u23 23) u87 87),Z1415,Z1415⟩,⟨Z2175,(R Z5447 u22 22),Z2175,Z2175⟩,⟨(R (R Z2972 u60 60) u62 62),Z6116,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u128 (R u124 Z3309 124) 128),Z6340,(R u65 Z63 65)⟩,⟨Z775,(R (R Z4382 u23 23) u87 87),(R Z7324 u16 16),Z775⟩,⟨Z1731,(R Z5127 u78 78),Z1731,Z1731⟩,⟨(R u45 Z2331 45),Z5592,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3522,(R Z6548 u92 92),(R u65 Z239 65)⟩,⟨Z1005,Z4624,Z7575,Z1005⟩,⟨(R u45 Z1892 45),Z5247,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2551 113),(R Z5745 u62 62),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z380,Z3773,(R Z6776 u16 16),Z380⟩,⟨Z1305,(R Z4896 u62 62),Z1305,Z1305⟩,⟨Z2055,(R Z5377 u84 84),Z2055,Z2055⟩,⟨Z2830,Z6000,Z2830,Z2830⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4131 u22 22) u78 78),(R Z7057 u16 16),(R u43 Z521 43)⟩,⟨(R u30 Z1471 30),Z5006,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u43 Z2216 43),(R (R Z5511 u23 23) u87 87),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2997,Z6162,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3353,Z6404,(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4406 u23 23) u87 87),(R (R Z7355 u16 16) u92 92),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1778,(R Z5150 u78 78),Z1778,Z1778⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5623 u62 62),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z285,Z3583,Z6622,Z285⟩,⟨(R Z1091 u87 87),(R Z4715 u62 62),Z7668,(R Z1091 u87 87)⟩,⟨Z1956,Z5280,Z1956,Z1956⟩,⟨(R u113 Z2614 113),(R Z5777 u62 62),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z396,Z3829,(R Z6819 u92 92),Z396⟩,⟨(R u30 Z1325 30),(R Z4921 u84 84),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2077,(R Z5404 u84 84),Z2077,Z2077⟩,⟨Z2856,(R Z6038 u16 16),Z2856,Z2856⟩⟩,⟨⟨Z579,(R (R Z4184 u62 62) u78 78),(R Z7173 u16 16),Z579⟩,⟨(R u30 Z1525 30),(R Z5052 u62 62),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u107 Z2237 107),(R (R (R Z5530 u23 23) u62 62) u87 87),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u128 (R u124 Z3095 124) 128),(R Z6218 u118 118),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3209 u94 94) u118 118),(R Z6268 u16 16),(R u1 Z18 1)⟩,⟨(R u45 Z627 45),(R (R (R Z4258 u23 23) u84 84) u87 87),(R Z7238 u92 92),(R u45 Z627 45)⟩,⟨Z1601,(R (R Z5082 u78 78) u84 84),Z1601,Z1601⟩,⟨(R u107 Z2277 107),(R (R Z5552 u23 23) u87 87),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z165,Z3415,(R Z6454 u92 92),Z165⟩,⟨Z934,Z4496,Z7406,Z934⟩,⟨Z1856,(R Z5186 u78 78),Z1856,Z1856⟩,⟨(R u113 Z2506 113),Z5671,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z328,Z3639,(R Z6690 u118 118),Z328⟩,⟨(R (R Z1224 u22 22) u23 23),(R Z4793 u84 84),(R Z7748 u92 92),(R (R Z1224 u22 22) u23 23)⟩,⟨(R Z1993 u118 118),(R (R (R Z5333 u23 23) u84 84) u87 87),(R Z1993 u118 118),(R Z1993 u118 118)⟩,⟨(R u49 Z2692 49),(R Z5833 u62 62),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z455,(R Z3980 u78 78),Z6872,Z455⟩,⟨Z1397,(R Z4954 u22 22),Z1397,Z1397⟩,⟨Z2101,(R Z5431 u22 22),Z2101,Z2101⟩,⟨(R u49 Z2908 49),Z6084,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨Z35,(R u128 Z3292 128),Z6308,Z35⟩,⟨(R Z747 u16 16),(R (R Z4370 u23 23) u87 87),(R Z7301 u16 16),(R Z747 u16 16)⟩,⟨Z1630,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1630,Z1630⟩,⟨(R u109 Z2319 109),(R (R Z5573 u23 23) u87 87),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3489,Z6502,(R u1 Z200 1)⟩,⟨Z993,Z4572,(R Z7502 u92 92),Z993⟩,⟨Z1878,(R (R Z5223 u23 23) u87 87),Z1878,Z1878⟩,⟨Z2522,Z5717,Z2522,Z2522⟩⟩,⟨⟨Z357,Z3735,(R Z6754 u92 92),Z357⟩,⟨Z1279,Z4839,Z1279,Z1279⟩,⟨Z2041,(R Z5363 u84 84),Z2041,Z2041⟩,⟨Z2792,Z5970,Z2792,Z2792⟩⟩,⟨⟨Z500,(R Z4062 u22 22),Z6965,Z500⟩,⟨Z1421,Z4980,Z1421,Z1421⟩,⟨Z2195,(R Z5453 u22 22),Z2195,Z2195⟩,⟨Z2979,Z6124,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3319,Z6358,(R u65 Z67 65)⟩,⟨Z810,(R (R Z4388 u23 23) u87 87),(R (R Z7333 u16 16) u92 92),Z810⟩,⟨Z1754,(R Z5131 u78 78),Z1754,Z1754⟩,⟨(R u45 Z2338 45),Z5603,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z258,Z3546,(R (R Z6556 u92 92) u118 118),Z258⟩,⟨Z1009,Z4648,Z7638,Z1009⟩,⟨(R u109 Z1918 109),Z5257,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2558 113),Z5754,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z384,Z3810,Z6787,Z384⟩,⟨Z1309,(R (R Z4906 u22 22) u78 78),Z1309,Z1309⟩,⟨Z2059,(R Z5382 u84 84),Z2059,Z2059⟩,⟨(R Z2837 u87 87),Z6007,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4142 u78 78),(R Z7063 u16 16),(R u43 Z531 43)⟩,⟨Z1506,Z5011,Z1506,Z1506⟩,⟨(R u43 Z2224 43),(R (R Z5516 u23 23) u87 87),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z6178,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3375,(R Z6412 u92 92),(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4414 u23 23) u62 62) u87 87),(R (R Z7359 u16 16) u92 92),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1782,(R (R Z5155 u62 62) u78 78),Z1782,Z1782⟩,⟨Z2435,(R Z5645 u62 62),Z2435,Z2435⟩⟩,⟨⟨(R Z294 u78 78),Z3601,(R Z6638 u118 118),(R Z294 u78 78)⟩,⟨Z1124,(R Z4732 u62 62),(R Z7678 u118 118),Z1124⟩,⟨Z1963,Z5298,Z1963,Z1963⟩,⟨Z2628,Z5782,Z2628,Z2628⟩⟩,⟨⟨Z400,Z3843,(R Z6825 u118 118),Z400⟩,⟨Z1343,Z4929,Z1343,Z1343⟩,⟨Z2081,(R (R Z5410 u62 62) u84 84),Z2081,Z2081⟩,⟨(R Z2865 u64 64),Z6048,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4196 u22 22),(R (R Z7178 u16 16) u92 92),(R Z590 u16 16)⟩,⟨(R (R u30 (R Z1544 u22 22) 30) u62 62),(R (R (R Z5059 u23 23) u78 78) u87 87),(R (R u30 (R Z1544 u22 22) 30) u62 62),(R (R u30 (R Z1544 u22 22) 30) u62 62)⟩,⟨(R u107 Z2241 107),(R (R Z5534 u23 23) u87 87),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u45 Z3119 45),(R Z6234 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3235 u64 64),(R Z6276 u16 16),(R u65 Z22 65)⟩,⟨(R u109 Z657 109),(R Z4292 u84 84),(R Z7255 u92 92),(R u109 Z657 109)⟩,⟨Z1611,(R (R Z5087 u78 78) u84 84),Z1611,Z1611⟩,⟨(R u45 Z2301 45),(R (R (R Z5557 u23 23) u62 62) u87 87),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z178,Z3434,Z6468,Z178⟩,⟨(R Z959 u23 23),Z4534,Z7429,(R Z959 u23 23)⟩,⟨Z1862,(R Z5195 u84 84),Z1862,Z1862⟩,⟨(R u113 Z2510 113),(R Z5691 u62 62),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z335,Z3670,Z6713,Z335⟩,⟨Z1242,(R (R (R Z4799 u22 22) u23 23) u87 87),(R Z7756 u92 92),Z1242⟩,⟨Z2006,(R (R (R (R Z5338 u23 23) u62 62) u84 84) u87 87),Z2006,Z2006⟩,⟨(R u113 Z2719 113),(R Z5862 u62 62),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z466,(R (R Z3993 u23 23) u87 87),Z6888,Z466⟩,⟨Z1404,(R Z4961 u22 22),Z1404,Z1404⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5435 u22 22),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2930 113),Z6092,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u128 (R u124 Z3297 124) 128),Z6320,(R u1 Z39 1)⟩,⟨Z751,(R (R Z4374 u23 23) u87 87),(R (R Z7310 u16 16) u92 92),Z751⟩,⟨(R u128 Z1660 128),(R (R (R Z5114 u23 23) u78 78) u87 87),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u109 Z2323 109),(R (R (R Z5579 u23 23) u62 62) u87 87),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3496,Z6516,(R u65 Z221 65)⟩,⟨Z997,(R Z4584 u62 62),(R Z7512 u92 92),Z997⟩,⟨Z1882,(R (R Z5227 u23 23) u87 87),Z1882,Z1882⟩,⟨(R u49 Z2526 49),Z5727,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z365,Z3759,(R Z6765 u16 16),Z365⟩,⟨Z1286,Z4854,Z1286,Z1286⟩,⟨Z2047,(R Z5368 u84 84),Z2047,Z2047⟩,⟨(R Z2809 u23 23),Z5980,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R Z507 u78 78),Z4078,(R (R Z6997 u92 92) u118 118),(R Z507 u78 78)⟩,⟨Z1430,Z4992,Z1430,Z1430⟩,⟨Z2201,(R Z5494 u22 22),Z2201,Z2201⟩,⟨(R u124 Z2985 124),Z6140,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3324,Z6374,(R u65 Z71 65)⟩,⟨Z821,(R (R Z4394 u23 23) u87 87),(R Z7338 u16 16),Z821⟩,⟨Z1769,(R Z5138 u78 78),Z1769,Z1769⟩,⟨(R u109 Z2360 109),Z5608,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z269,Z3553,(R Z6564 u92 92),Z269⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z4688 u62 62),(R Z7645 u92 92),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u109 Z1931 109),Z5263,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2588 49),(R Z5759 u62 62),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z388,Z3816,(R Z6796 u92 92),Z388⟩,⟨(R u30 Z1313 30),(R Z4911 u78 78),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2063,(R Z5393 u84 84),Z2063,Z2063⟩,⟨Z2841,(R Z6014 u118 118),Z2841,Z2841⟩⟩,⟨⟨(R u107 Z548 107),(R Z4156 u78 78),Z7115,(R u107 Z548 107)⟩,⟨(R Z1513 u94 94),Z5024,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2228 107),(R (R Z5521 u23 23) u87 87),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3041 107),Z6188,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3382,Z6424,(R u65 Z130 65)⟩,⟨Z883,(R (R Z4420 u23 23) u87 87),(R Z7375 u16 16),Z883⟩,⟨(R u107 Z1818 107),(R Z5160 u78 78),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5653,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z300,Z3606,Z6654,Z300⟩,⟨(R (R Z1143 u94 94) u118 118),(R (R Z4752 u78 78) u84 84),(R Z7689 u92 92),(R (R Z1143 u94 94) u118 118)⟩,⟨Z1967,(R Z5308 u62 62),Z1967,Z1967⟩,⟨(R Z2652 u60 60),Z5791,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z404,Z3854,(R Z6840 u92 92),Z404⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z4935 u62 62),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2086,(R (R (R Z5418 u22 22) u23 23) u87 87),Z2086,Z2086⟩,⟨Z2873,Z6056,Z2873,Z2873⟩⟩,⟨⟨Z596,Z4208,(R (R Z7184 u16 16) u118 118),Z596⟩,⟨Z1575,(R Z5067 u78 78),Z1575,Z1575⟩,⟨(R u43 Z2246 43),(R (R Z5538 u23 23) u87 87),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3134 109),(R Z6242 u16 16),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 Z3239 128),(R Z6286 u16 16),(R u65 Z26 65)⟩,⟨(R u109 Z664 109),(R (R Z4308 u62 62) u84 84),(R Z7283 u118 118),(R u109 Z664 109)⟩,⟨(R Z1620 u87 87),(R (R Z5098 u22 22) u78 78),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u45 Z2311 45),(R (R (R Z5564 u23 23) u62 62) u87 87),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3454,Z6476,(R Z188 u84 84)⟩,⟨(R (R Z983 u84 84) u87 87),(R Z4547 u62 62),(R Z7447 u92 92),(R (R Z983 u84 84) u87 87)⟩,⟨Z1867,(R Z5200 u84 84),Z1867,Z1867⟩,⟨(R u113 Z2514 113),Z5701,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z348,Z3684,Z6723,Z348⟩,⟨(R (R Z1249 u84 84) u87 87),(R (R Z4816 u23 23) u87 87),(R (R Z7763 u92 92) u118 118),(R (R Z1249 u84 84) u87 87)⟩,⟨Z2020,(R Z5348 u84 84),Z2020,Z2020⟩,⟨(R Z2731 u118 118),Z5907,(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z477,Z4012,Z6898,Z477⟩,⟨(R Z1410 u92 92),(R (R Z4967 u23 23) u87 87),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2155,(R (R Z5441 u22 22) u62 62),Z2155,Z2155⟩,⟨Z2946,(R Z6108 u16 16),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u128 Z3305 128),Z6330,(R u1 Z43 1)⟩,⟨Z758,(R (R Z4378 u23 23) u87 87),(R Z7317 u16 16),Z758⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5118 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2327 109),(R (R (R Z5586 u23 23) u62 62) u87 87),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3506,(R Z6540 u92 92),(R u65 Z231 65)⟩,⟨Z1001,Z4600,Z7552,Z1001⟩,⟨Z1887,(R (R Z5231 u23 23) u87 87),Z1887,Z1887⟩,⟨(R u49 Z2530 49),Z5738,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3763,(R (R Z6769 u16 16) u92 92),(R Z375 u16 16)⟩,⟨Z1299,Z4861,Z1299,Z1299⟩,⟨Z2051,(R Z5373 u84 84),Z2051,Z2051⟩,⟨Z2818,Z5988,Z2818,Z2818⟩⟩,⟨⟨(R Z511 u78 78),(R Z4116 u62 62),Z7024,(R Z511 u78 78)⟩,⟨Z1466,Z5002,Z1466,Z1466⟩,⟨Z2205,(R Z5499 u22 22),Z2205,Z2205⟩,⟨Z2989,Z6150,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3331,Z6390,(R u1 Z91 1)⟩,⟨(R Z825 u78 78),(R (R Z4402 u23 23) u87 87),(R (R Z7343 u16 16) u92 92),(R Z825 u78 78)⟩,⟨Z1774,(R (R Z5146 u62 62) u78 78),Z1774,Z1774⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5612,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R Z273 u22 22),Z3572,Z6612,(R Z273 u22 22)⟩,⟨Z1077,Z4706,(R Z7649 u92 92),Z1077⟩,⟨Z1949,Z5269,Z1949,Z1949⟩,⟨(R u113 Z2604 113),Z5769,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z392,Z3825,Z6806,Z392⟩,⟨(R u30 Z1320 30),(R Z4915 u78 78),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2067,(R Z5398 u84 84),Z2067,Z2067⟩,⟨Z2847,Z6030,Z2847,Z2847⟩⟩,⟨⟨(R u107 Z557 107),(R Z4170 u78 78),(R Z7135 u92 92),(R u107 Z557 107)⟩,⟨(R Z1517 u94 94),Z5046,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2233 107),(R (R Z5525 u23 23) u87 87),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u128 (R u124 Z3079 124) 128),Z6202,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩⟩,⟨⟨⟨Z152,Z3392,Z6432,Z152⟩,⟨Z907,Z4434,(R (R Z7384 u16 16) u118 118),Z907⟩,⟨(R u107 Z1830 107),(R Z5167 u78 78),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2490 49),Z5658,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z307,Z3616,Z6662,Z307⟩,⟨(R (R Z1147 u94 94) u118 118),(R (R Z4766 u62 62) u78 78),(R Z7695 u92 92),(R (R Z1147 u94 94) u118 118)⟩,⟨Z1976,(R (R Z5317 u22 22) u84 84),Z1976,Z1976⟩,⟨(R u124 Z2665 124),Z5807,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u1 Z420 1),Z3869,(R (R Z6844 u92 92) u118 118),(R u1 Z420 1)⟩,⟨Z1361,(R Z4941 u84 84),Z1361,Z1361⟩,⟨Z2091,(R (R (R Z5422 u22 22) u23 23) u87 87),Z2091,Z2091⟩,⟨(R u128 Z2883 128),(R Z6064 u92 92),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R Z612 u92 92),Z4232,(R Z7192 u92 92),(R Z612 u92 92)⟩,⟨Z1582,(R (R (R (R Z5074 u23 23) u78 78) u84 84) u87 87),Z1582,Z1582⟩,⟨(R u107 Z2269 107),(R (R Z5543 u23 23) u87 87),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3143 109),(R Z6250 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3153,(R Z6262 u16 16),(R u1 Z8 1)⟩,⟨(R Z617 u92 92),(R Z4247 u62 62),Z7233,(R Z617 u92 92)⟩,⟨(R Z1594 u23 23),(R (R Z5079 u78 78) u84 84),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R (R Z5549 u23 23) u62 62) u87 87),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩⟩,⟨⟨Z161,Z3403,Z6442,Z161⟩,⟨(R Z931 u84 84),Z4480,Z7399,(R Z931 u84 84)⟩,⟨Z1850,(R (R Z5181 u62 62) u78 78),Z1850,Z1850⟩,⟨(R u49 Z2499 49),Z5666,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z322,Z3632,Z6678,Z322⟩,⟨Z1221,(R Z4788 u84 84),(R Z7742 u92 92),Z1221⟩,⟨(R Z1990 u118 118),(R (R (R Z5328 u23 23) u84 84) u87 87),(R Z1990 u118 118),(R Z1990 u118 118)⟩,⟨Z2681,(R Z5826 u62 62),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z440 65),Z3884,Z6869,(R u65 Z440 65)⟩,⟨Z1369,(R Z4951 u84 84),Z1369,Z1369⟩,⟨Z2097,(R (R (R Z5427 u22 22) u23 23) u87 87),Z2097,Z2097⟩,⟨Z2893,Z6078,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3250,Z6300,(R u65 Z31 65)⟩,⟨Z724,(R Z4320 u22 22),(R Z7295 u16 16),Z724⟩,⟨Z1625,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1625,Z1625⟩,⟨(R u109 Z2316 109),(R (R (R Z5570 u23 23) u62 62) u87 87),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R Z193 u84 84),Z3465,Z6486,(R Z193 u84 84)⟩,⟨Z990,Z4562,(R Z7479 u118 118),Z990⟩,⟨Z1875,(R Z5207 u84 84),Z1875,Z1875⟩,⟨(R u113 Z2519 113),Z5711,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z353,Z3716,Z6740,Z353⟩,⟨Z1275,(R (R (R Z4824 u23 23) u62 62) u87 87),(R Z7837 u118 118),Z1275⟩,⟨Z2032,(R Z5358 u84 84),Z2032,Z2032⟩,⟨(R (R Z2760 u22 22) u62 62),Z5962,(R (R Z2760 u22 22) u62 62),(R (R Z2760 u22 22) u62 62)⟩⟩,⟨⟨Z489,Z4048,(R Z6924 u16 16),Z489⟩,⟨Z1416,(R (R Z4975 u23 23) u87 87),Z1416,Z1416⟩,⟨Z2176,(R Z5448 u22 22),Z2176,Z2176⟩,⟨(R u124 Z2973 124),Z6118,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u128 Z3314 128),Z6350,(R u65 Z64 65)⟩,⟨Z776,(R (R Z4383 u23 23) u87 87),(R Z7326 u16 16),Z776⟩,⟨Z1742,(R Z5128 u78 78),Z1742,Z1742⟩,⟨(R u45 Z2333 45),(R Z5596 u62 62),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z244,Z3524,(R Z6550 u92 92),Z244⟩,⟨Z1006,Z4636,Z7612,Z1006⟩,⟨(R u45 Z1898 45),Z5248,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2552 113),(R Z5748 u62 62),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z381,Z3794,Z6779,Z381⟩,⟨Z1306,(R Z4899 u62 62),Z1306,Z1306⟩,⟨Z2056,(R Z5378 u84 84),Z2056,Z2056⟩,⟨Z2834,Z6002,Z2834,Z2834⟩⟩,⟨⟨(R u43 Z522 43),(R (R (R Z4134 u23 23) u78 78) u87 87),(R (R Z7058 u16 16) u92 92),(R u43 Z522 43)⟩,⟨(R u30 Z1474 30),Z5007,(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨(R u43 Z2221 43),(R (R Z5513 u23 23) u87 87),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2999,(R Z6170 u16 16),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3357,Z6406,(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4407 u23 23) u87 87),(R (R Z7356 u16 16) u92 92),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1779,(R Z5151 u78 78),Z1779,Z1779⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5630 u62 62),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z286,Z3585,Z6624,Z286⟩,⟨Z1093,(R Z4716 u62 62),Z7673,Z1093⟩,⟨Z1959,(R Z5283 u62 62),Z1959,Z1959⟩,⟨(R u113 Z2616 113),Z5778,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z397,Z3830,Z6821,Z397⟩,⟨(R u30 Z1326 30),(R (R Z4923 u23 23) u87 87),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2078,(R (R Z5406 u62 62) u84 84),Z2078,Z2078⟩,⟨Z2859,(R Z6040 u16 16),Z2859,Z2859⟩⟩,⟨⟨(R Z586 u16 16),(R Z4188 u78 78),(R Z7175 u16 16),(R Z586 u16 16)⟩,⟨(R u30 Z1531 30),Z5053,(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u107 Z2238 107),(R (R Z5531 u23 23) u87 87),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 (R Z3102 u92 92) 124),(R Z6220 u118 118),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3211,(R Z6270 u16 16),(R u65 Z19 65)⟩,⟨(R u45 Z628 45),(R (R (R Z4260 u23 23) u84 84) u87 87),Z7246,(R u45 Z628 45)⟩,⟨Z1604,(R (R Z5083 u78 78) u84 84),Z1604,Z1604⟩,⟨(R u124 (R u107 Z2278 107) 124),(R (R Z5553 u23 23) u87 87),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩⟩,⟨⟨Z172,Z3417,(R Z6456 u92 92),Z172⟩,⟨Z936,(R Z4508 u62 62),Z7408,Z936⟩,⟨Z1858,(R (R Z5188 u62 62) u78 78),Z1858,Z1858⟩,⟨(R u113 Z2507 113),(R Z5678 u62 62),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z330,Z3652,(R Z6692 u118 118),Z330⟩,⟨(R (R Z1225 u22 22) u23 23),(R Z4794 u84 84),(R (R Z7750 u92 92) u118 118),(R (R Z1225 u22 22) u23 23)⟩,⟨(R Z1994 u118 118),(R (R (R Z5334 u23 23) u84 84) u87 87),(R Z1994 u118 118),(R Z1994 u118 118)⟩,⟨(R u49 Z2693 49),Z5843,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z459,Z3984,(R Z6874 u118 118),Z459⟩,⟨Z1398,(R Z4957 u22 22),Z1398,Z1398⟩,⟨Z2102,(R Z5432 u22 22),Z2102,Z2102⟩,⟨(R u49 Z2911 49),(R Z6086 u118 118),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u128 Z3294 128),(R Z6310 u92 92),(R u1 Z36 1)⟩,⟨(R Z748 u16 16),(R (R Z4371 u23 23) u87 87),(R Z7302 u16 16),(R Z748 u16 16)⟩,⟨(R u30 Z1636 30),(R (R (R Z5110 u23 23) u78 78) u87 87),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u109 Z2320 109),(R (R (R Z5575 u23 23) u62 62) u87 87),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3491,Z6506,(R u1 Z201 1)⟩,⟨Z994,Z4574,Z7506,Z994⟩,⟨Z1879,(R (R Z5224 u23 23) u87 87),Z1879,Z1879⟩,⟨(R u49 Z2523 49),Z5720,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z359,Z3737,Z6758,Z359⟩,⟨Z1281,(R Z4847 u62 62),Z1281,Z1281⟩,⟨Z2043,(R Z5365 u84 84),Z2043,Z2043⟩,⟨Z2793,Z5972,Z2793,Z2793⟩⟩,⟨⟨Z501,(R (R Z4065 u23 23) u87 87),Z6976,Z501⟩,⟨Z1424,Z4981,Z1424,Z1424⟩,⟨Z2196,(R Z5475 u22 22),Z2196,Z2196⟩,⟨Z2982,Z6126,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3320,(R Z6362 u92 92),(R u65 Z68 65)⟩,⟨Z811,(R (R Z4389 u23 23) u87 87),(R Z7335 u16 16),Z811⟩,⟨Z1755,(R Z5133 u78 78),Z1755,Z1755⟩,⟨(R u109 Z2356 109),Z5604,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z262,Z3547,(R Z6558 u92 92),Z262⟩,⟨Z1042,Z4670,(R Z7639 u118 118),Z1042⟩,⟨(R u109 Z1924 109),Z5258,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2575,Z5755,Z2575,Z2575⟩⟩,⟨⟨Z385,Z3811,Z6788,Z385⟩,⟨Z1310,(R (R (R Z4907 u23 23) u78 78) u87 87),Z1310,Z1310⟩,⟨Z2060,(R Z5385 u84 84),Z2060,Z2060⟩,⟨(R Z2838 u87 87),Z6008,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4143 u78 78),(R Z7066 u16 16),(R u107 Z542 107)⟩,⟨Z1507,Z5013,Z1507,Z1507⟩,⟨(R u43 Z2225 43),(R (R Z5517 u23 23) u87 87),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z6182,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3376,Z6418,(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4415 u23 23) u62 62) u87 87),(R (R Z7360 u16 16) u92 92),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1784,(R Z5156 u78 78),Z1784,Z1784⟩,⟨(R Z2456 u64 64),Z5646,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R Z295 u78 78),Z3602,(R Z6640 u118 118),(R Z295 u78 78)⟩,⟨Z1127,Z4734,Z7679,Z1127⟩,⟨Z1964,Z5299,Z1964,Z1964⟩,⟨Z2647,(R Z5784 u62 62),Z2647,Z2647⟩⟩,⟨⟨Z401,Z3845,Z6826,Z401⟩,⟨Z1353,Z4931,Z1353,Z1353⟩,⟨Z2082,(R Z5411 u84 84),Z2082,Z2082⟩,⟨(R Z2866 u64 64),Z6050,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4200 u23 23) u87 87),(R Z7180 u16 16),(R Z591 u16 16)⟩,⟨(R (R u30 (R Z1545 u22 22) 30) u62 62),(R Z5064 u78 78),(R (R u30 (R Z1545 u22 22) 30) u62 62),(R (R u30 (R Z1545 u22 22) 30) u62 62)⟩,⟨Z2242,(R (R Z5535 u23 23) u87 87),Z2242,Z2242⟩,⟨(R u45 Z3121 45),(R Z6236 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3236 u64 64),(R (R Z6278 u16 16) u118 118),(R u65 Z23 65)⟩,⟨(R u109 Z659 109),(R Z4300 u84 84),Z7272,(R u109 Z659 109)⟩,⟨Z1614,(R (R (R (R Z5088 u22 22) u23 23) u78 78) u87 87),Z1614,Z1614⟩,⟨(R u45 Z2307 45),(R (R Z5559 u23 23) u87 87),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z180,Z3439,Z6470,Z180⟩,⟨Z960,Z4536,(R Z7434 u92 92),Z960⟩,⟨Z1863,(R Z5196 u84 84),Z1863,Z1863⟩,⟨(R u113 Z2511 113),Z5692,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z341,Z3671,(R Z6715 u16 16),Z341⟩,⟨Z1243,(R (R Z4813 u23 23) u87 87),(R (R Z7759 u92 92) u118 118),Z1243⟩,⟨Z2008,(R (R (R Z5339 u23 23) u84 84) u87 87),Z2008,Z2008⟩,⟨(R u113 Z2720 113),(R Z5864 u62 62),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z471,(R (R Z3996 u23 23) u87 87),Z6889,Z471⟩,⟨(R Z1407 u92 92),(R Z4962 u22 22),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5437 u22 22),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2934 113),Z6094,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u128 (R u124 Z3301 124) 128),Z6322,(R u1 Z40 1)⟩,⟨Z752,(R (R Z4375 u23 23) u87 87),(R Z7314 u16 16),Z752⟩,⟨(R u128 Z1661 128),(R Z5115 u78 78),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u109 Z2324 109),(R (R Z5580 u23 23) u87 87),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3498,(R Z6518 u118 118),(R u65 Z225 65)⟩,⟨Z998,Z4588,(R Z7525 u92 92),Z998⟩,⟨Z1884,(R (R Z5228 u23 23) u87 87),Z1884,Z1884⟩,⟨(R u49 Z2527 49),Z5728,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z366,Z3760,(R Z6766 u16 16),Z366⟩,⟨Z1287,(R Z4857 u62 62),Z1287,Z1287⟩,⟨Z2048,(R Z5369 u84 84),Z2048,Z2048⟩,⟨(R Z2810 u23 23),Z5982,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z508 u78 78),Z4084,Z7010,(R Z508 u78 78)⟩,⟨Z1434,Z4997,Z1434,Z1434⟩,⟨Z2202,(R Z5495 u22 22),Z2202,Z2202⟩,⟨(R u124 Z2986 124),Z6142,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨Z87,Z3325,Z6382,Z87⟩,⟨Z822,(R (R Z4396 u23 23) u87 87),(R (R Z7339 u16 16) u118 118),Z822⟩,⟨Z1770,(R Z5139 u78 78),Z1770,Z1770⟩,⟨(R u109 Z2361 109),Z5609,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R Z270 u22 22),Z3555,Z6602,(R Z270 u22 22)⟩,⟨(R Z1067 u22 22),Z4692,(R Z7646 u92 92),(R Z1067 u22 22)⟩,⟨(R u109 Z1936 109),(R Z5266 u62 62),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2591 49),Z5763,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z389,Z3817,Z6800,Z389⟩,⟨(R u30 Z1314 30),(R Z4912 u78 78),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2064,(R (R Z5395 u62 62) u84 84),Z2064,Z2064⟩,⟨Z2843,(R Z6016 u118 118),Z2843,Z2843⟩⟩,⟨⟨(R u107 Z551 107),(R Z4160 u78 78),(R Z7118 u92 92),(R u107 Z551 107)⟩,⟨(R Z1514 u94 94),(R Z5027 u62 62),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2229 107),(R (R Z5522 u23 23) u87 87),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3042 107),Z6190,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨Z139,Z3384,Z6426,Z139⟩,⟨(R Z904 u22 22),Z4422,(R Z7377 u16 16),(R Z904 u22 22)⟩,⟨(R u107 Z1819 107),(R (R Z5163 u62 62) u78 78),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5654,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z302,Z3613,Z6656,Z302⟩,⟨(R Z1144 u118 118),(R (R Z4753 u22 22) u78 78),(R Z7691 u92 92),(R Z1144 u118 118)⟩,⟨Z1969,(R Z5312 u62 62),Z1969,Z1969⟩,⟨(R u124 Z2659 124),Z5792,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z405,Z3861,(R Z6841 u92 92),Z405⟩,⟨(R Z1358 u94 94),Z4936,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2087,(R (R (R Z5419 u22 22) u23 23) u87 87),Z2087,Z2087⟩,⟨(R u128 Z2874 128),Z6058,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z602,Z4216,(R Z7185 u16 16),Z602⟩,⟨Z1576,(R Z5068 u78 78),Z1576,Z1576⟩,⟨(R u43 Z2247 43),(R (R (R Z5540 u23 23) u62 62) u87 87),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3137 109),(R Z6244 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 Z3241 128),(R Z6288 u16 16),(R u65 Z27 65)⟩,⟨(R Z665 u78 78),(R Z4310 u84 84),Z7284,(R Z665 u78 78)⟩,⟨Z1621,(R (R (R Z5102 u23 23) u78 78) u87 87),Z1621,Z1621⟩,⟨(R u45 Z2312 45),(R (R Z5565 u23 23) u87 87),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z189,Z3460,(R Z6478 u118 118),Z189⟩,⟨(R (R Z984 u84 84) u87 87),(R Z4548 u62 62),(R Z7448 u92 92),(R (R Z984 u84 84) u87 87)⟩,⟨Z1869,(R Z5201 u84 84),Z1869,Z1869⟩,⟨(R u113 Z2515 113),(R Z5707 u62 62),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3688,Z6725,(R Z349 u87 87)⟩,⟨(R Z1251 u87 87),(R (R Z4818 u23 23) u87 87),(R (R Z7764 u92 92) u118 118),(R Z1251 u87 87)⟩,⟨Z2021,(R (R Z5350 u62 62) u84 84),Z2021,Z2021⟩,⟨(R (R Z2756 u22 22) u62 62),Z5954,(R (R Z2756 u22 22) u62 62),(R (R Z2756 u22 22) u62 62)⟩⟩,⟨⟨Z478,Z4032,(R Z6918 u16 16),Z478⟩,⟨(R Z1411 u92 92),(R (R Z4968 u23 23) u87 87),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2170,(R Z5442 u22 22),Z2170,Z2170⟩,⟨(R (R Z2968 u60 60) u62 62),Z6110,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u128 Z3306 128),Z6332,(R u1 Z44 1)⟩,⟨Z772,(R (R Z4379 u23 23) u87 87),(R Z7320 u16 16),Z772⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5120 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2328 109),Z5587,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3517,(R Z6542 u92 92),(R u65 Z232 65)⟩,⟨Z1002,Z4608,(R Z7557 u118 118),Z1002⟩,⟨Z1888,(R (R (R Z5233 u23 23) u62 62) u87 87),Z1888,Z1888⟩,⟨(R u49 Z2531 49),(R Z5741 u62 62),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3764,(R Z6773 u16 16),(R Z377 u16 16)⟩,⟨Z1301,Z4864,Z1301,Z1301⟩,⟨Z2052,(R Z5374 u84 84),Z2052,Z2052⟩,⟨Z2819,(R Z5990 u92 92),Z2819,Z2819⟩⟩,⟨⟨Z512,Z4120,(R Z7037 u16 16),Z512⟩,⟨(R u30 Z1467 30),Z5003,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u43 Z2212 43),(R Z5502 u22 22),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2990,Z6152,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3339,Z6392,(R u1 Z99 1)⟩,⟨(R Z826 u78 78),(R (R Z4403 u23 23) u87 87),(R Z7345 u16 16),(R Z826 u78 78)⟩,⟨Z1775,(R Z5147 u78 78),Z1775,Z1775⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5613,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z276,Z3575,(R Z6614 u118 118),Z276⟩,⟨Z1078,Z4708,(R Z7650 u92 92),Z1078⟩,⟨Z1950,Z5270,Z1950,Z1950⟩,⟨(R u113 Z2605 113),Z5770,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z393,Z3826,(R Z6808 u92 92),Z393⟩,⟨Z1321,(R Z4916 u78 78),Z1321,Z1321⟩,⟨Z2068,(R Z5399 u84 84),Z2068,Z2068⟩,⟨Z2850,Z6032,Z2850,Z2850⟩⟩,⟨⟨(R u107 Z558 107),(R Z4172 u78 78),Z7146,(R u107 Z558 107)⟩,⟨Z1518,Z5047,Z1518,Z1518⟩,⟨(R u107 Z2234 107),(R (R Z5526 u23 23) u87 87),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z6206,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩⟩,⟨⟨⟨Z157,Z3394,(R Z6434 u118 118),Z157⟩,⟨(R Z908 u22 22),Z4454,(R Z7385 u16 16),(R Z908 u22 22)⟩,⟨Z1833,(R (R Z5170 u62 62) u78 78),Z1833,Z1833⟩,⟨(R u49 Z2491 49),(R Z5661 u62 62),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z309,Z3617,Z6664,Z309⟩,⟨Z1201,(R Z4768 u84 84),(R Z7723 u118 118),Z1201⟩,⟨Z1980,(R (R Z5319 u22 22) u84 84),Z1980,Z1980⟩,⟨Z2666,(R Z5809 u62 62),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z423 1),Z3875,(R Z6845 u92 92),(R u1 Z423 1)⟩,⟨Z1362,(R Z4942 u84 84),Z1362,Z1362⟩,⟨Z2092,(R (R (R Z5423 u22 22) u23 23) u87 87),Z2092,Z2092⟩,⟨(R u128 Z2884 128),Z6070,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨Z613,Z4236,Z7196,Z613⟩,⟨Z1584,(R (R Z5075 u78 78) u84 84),Z1584,Z1584⟩,⟨(R u107 Z2270 107),(R (R Z5544 u23 23) u87 87),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3145 109),(R Z6252 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u128 Z3185 128),(R Z6264 u16 16),(R u1 Z9 1)⟩,⟨(R u45 Z622 45),(R Z4248 u62 62),(R Z7234 u118 118),(R u45 Z622 45)⟩,⟨(R Z1598 u23 23),(R (R Z5080 u78 78) u84 84),(R Z1598 u23 23),(R Z1598 u23 23)⟩,⟨(R u107 Z2275 107),(R (R Z5550 u23 23) u87 87),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z162,Z3405,Z6450,Z162⟩,⟨(R Z932 u84 84),Z4484,(R Z7401 u92 92),(R Z932 u84 84)⟩,⟨Z1851,(R Z5182 u78 78),Z1851,Z1851⟩,⟨(R u49 Z2503 49),Z5667,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3635,Z6680,(R Z323 u23 23)⟩,⟨(R (R Z1222 u22 22) u23 23),(R Z4791 u84 84),(R (R Z7744 u92 92) u118 118),(R (R Z1222 u22 22) u23 23)⟩,⟨Z1991,(R (R (R Z5329 u23 23) u84 84) u87 87),Z1991,Z1991⟩,⟨(R u49 Z2682 49),Z5828,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3885,(R Z6870 u118 118),(R u65 Z446 65)⟩,⟨Z1383,(R (R (R Z4952 u22 22) u23 23) u87 87),Z1383,Z1383⟩,⟨Z2099,(R (R (R (R Z5429 u22 22) u23 23) u62 62) u87 87),Z2099,Z2099⟩,⟨(R u49 Z2898 49),Z6080,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3263,Z6304,(R u65 Z32 65)⟩,⟨Z741,(R Z4350 u22 22),(R Z7296 u16 16),Z741⟩,⟨(R u30 Z1626 30),(R (R (R Z5107 u23 23) u78 78) u87 87),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u109 Z2317 109),(R (R Z5571 u23 23) u87 87),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z194,Z3467,(R Z6494 u92 92),Z194⟩,⟨Z991,Z4568,Z7480,Z991⟩,⟨Z1876,(R (R (R Z5208 u22 22) u23 23) u87 87),Z1876,Z1876⟩,⟨(R u113 Z2520 113),Z5712,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z354,Z3719,Z6742,Z354⟩,⟨Z1276,(R (R Z4825 u23 23) u87 87),(R Z7843 u118 118),Z1276⟩,⟨Z2035,(R (R Z5361 u62 62) u84 84),Z2035,Z2035⟩,⟨Z2787,(R Z5966 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z495,(R Z4050 u78 78),(R Z6926 u16 16),Z495⟩,⟨Z1418,(R (R (R Z4977 u23 23) u62 62) u87 87),Z1418,Z1418⟩,⟨Z2177,(R Z5449 u22 22),Z2177,Z2177⟩,⟨(R u124 Z2975 124),Z6120,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3317,Z6352,(R u65 Z65 65)⟩,⟨Z808,(R (R Z4384 u23 23) u87 87),(R Z7327 u16 16),Z808⟩,⟨Z1748,(R Z5129 u78 78),Z1748,Z1748⟩,⟨(R u45 Z2334 45),Z5597,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z247,Z3525,(R Z6552 u92 92),Z247⟩,⟨Z1007,(R Z4642 u62 62),(R Z7619 u118 118),Z1007⟩,⟨(R u45 Z1899 45),Z5252,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2556 113),(R Z5752 u62 62),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z382,Z3795,Z6781,Z382⟩,⟨Z1307,(R Z4903 u62 62),Z1307,Z1307⟩,⟨Z2057,(R (R Z5380 u62 62) u84 84),Z2057,Z2057⟩,⟨(R Z2835 u87 87),Z6005,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u43 Z525 43),(R (R (R Z4135 u23 23) u78 78) u87 87),(R Z7061 u16 16),(R u43 Z525 43)⟩,⟨(R u30 Z1475 30),Z5008,(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u43 Z2222 43),(R (R Z5514 u23 23) u87 87),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3018 43),(R Z6172 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3372,Z6408,(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4408 u23 23) u87 87),(R (R Z7357 u16 16) u92 92),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1780,(R Z5152 u78 78),Z1780,Z1780⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5636 u62 62),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z289,Z3598,Z6630,Z289⟩,⟨(R Z1094 u87 87),Z4718,(R Z7674 u118 118),(R Z1094 u87 87)⟩,⟨Z1960,(R Z5290 u62 62),Z1960,Z1960⟩,⟨(R u113 Z2617 113),Z5779,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z398,Z3831,Z6823,Z398⟩,⟨Z1341,Z4925,Z1341,Z1341⟩,⟨Z2079,(R Z5407 u84 84),Z2079,Z2079⟩,⟨(R Z2861 u64 64),Z6044,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4189 u84 84),(R Z7176 u16 16),(R Z587 u16 16)⟩,⟨(R u30 (R Z1540 u22 22) 30),(R Z5056 u62 62),(R u30 (R Z1540 u22 22) 30),(R u30 (R Z1540 u22 22) 30)⟩,⟨(R u107 Z2239 107),(R (R Z5532 u23 23) u87 87),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3105,Z6222,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3232 u64 64),(R Z6272 u16 16),(R u65 Z20 65)⟩,⟨(R u45 Z631 45),(R Z4268 u84 84),(R Z7251 u92 92),(R u45 Z631 45)⟩,⟨Z1608,(R (R Z5084 u78 78) u84 84),Z1608,Z1608⟩,⟨(R u45 Z2299 45),(R (R Z5554 u23 23) u87 87),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z174,Z3432,Z6464,Z174⟩,⟨(R Z957 u23 23),Z4512,(R Z7424 u92 92),(R Z957 u23 23)⟩,⟨Z1859,(R (R Z5192 u62 62) u78 78),Z1859,Z1859⟩,⟨(R u113 Z2508 113),Z5679,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z331,Z3653,(R Z6694 u118 118),Z331⟩,⟨(R Z1227 u22 22),(R (R Z4797 u62 62) u84 84),(R Z7754 u92 92),(R Z1227 u22 22)⟩,⟨(R Z1995 u118 118),(R (R (R Z5335 u23 23) u84 84) u87 87),(R Z1995 u118 118),(R Z1995 u118 118)⟩,⟨(R u49 Z2694 49),(R Z5845 u62 62),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z460,(R Z3985 u84 84),Z6875,Z460⟩,⟨Z1399,(R Z4958 u22 22),Z1399,Z1399⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5433 u22 22),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2924 113),(R Z6088 u118 118),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u128 (R u124 Z3295 124) 128),(R Z6312 u92 92),(R u1 Z37 1)⟩,⟨(R Z749 u16 16),(R (R Z4372 u23 23) u87 87),(R Z7305 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R (R Z5111 u23 23) u78 78) u87 87),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2321 109),(R (R Z5576 u23 23) u87 87),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3493,Z6510,(R u1 Z206 1)⟩,⟨Z995,Z4576,Z7507,Z995⟩,⟨Z1880,(R (R Z5225 u23 23) u87 87),Z1880,Z1880⟩,⟨(R u49 Z2524 49),(R Z5723 u62 62),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z360,Z3756,Z6761,Z360⟩,⟨Z1283,Z4849,Z1283,Z1283⟩,⟨Z2044,(R Z5366 u84 84),Z2044,Z2044⟩,⟨Z2795,Z5974,Z2795,Z2795⟩⟩,⟨⟨Z505,(R (R Z4067 u23 23) u87 87),(R Z6994 u92 92),Z505⟩,⟨Z1425,(R Z4989 u62 62),Z1425,Z1425⟩,⟨Z2198,(R Z5482 u22 22),Z2198,Z2198⟩,⟨(R u124 Z2983 124),(R Z6130 u92 92),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3321,(R Z6364 u92 92),(R u65 Z69 65)⟩,⟨Z812,(R (R Z4390 u23 23) u87 87),(R Z7336 u16 16),Z812⟩,⟨Z1756,(R (R Z5136 u62 62) u78 78),Z1756,Z1756⟩,⟨(R u109 Z2357 109),(R Z5606 u62 62),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z265,Z3548,(R Z6560 u92 92),Z265⟩,⟨(R (R Z1063 u22 22) u23 23),Z4676,Z7640,(R (R Z1063 u22 22) u23 23)⟩,⟨(R u109 Z1925 109),Z5259,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2576 49),Z5756,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z386,Z3813,Z6790,Z386⟩,⟨Z1311,(R Z4908 u78 78),Z1311,Z1311⟩,⟨Z2061,(R (R Z5388 u62 62) u84 84),Z2061,Z2061⟩,⟨(R Z2839 u87 87),Z6010,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4144 u78 78),Z7101,(R u107 Z545 107)⟩,⟨Z1509,Z5015,Z1509,Z1509⟩,⟨(R u107 Z2226 107),(R (R (R Z5519 u23 23) u62 62) u87 87),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z6184,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3378,Z6420,(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4416 u23 23) u62 62) u87 87),(R Z7371 u16 16),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u43 Z1789 43),(R Z5158 u78 78),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2457 u16 16),(R Z5648 u62 62),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z296,Z3603,Z6642,Z296⟩,⟨Z1133,Z4740,Z7680,Z1133⟩,⟨Z1965,Z5302,Z1965,Z1965⟩,⟨(R Z2650 u60 60),(R Z5788 u62 62),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z402,Z3847,(R Z6829 u92 92),Z402⟩,⟨(R (R Z1354 u92 92) u94 94),Z4932,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2084,(R (R Z5413 u62 62) u84 84),Z2084,Z2084⟩,⟨(R u128 Z2871 128),Z6052,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z592,Z4204,(R Z7182 u16 16),Z592⟩,⟨Z1572,(R Z5065 u78 78),Z1572,Z1572⟩,⟨(R u43 Z2243 43),(R (R Z5536 u23 23) u87 87),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u45 Z3125 45),(R Z6238 u16 16),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3237,(R (R Z6280 u16 16) u118 118),(R u65 Z24 65)⟩,⟨(R u109 Z660 109),(R (R Z4305 u62 62) u84 84),Z7275,(R u109 Z660 109)⟩,⟨Z1617,(R (R Z5094 u22 22) u78 78),Z1617,Z1617⟩,⟨(R u45 Z2309 45),(R (R Z5560 u23 23) u87 87),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z182,Z3451,Z6472,Z182⟩,⟨(R Z962 u23 23),(R Z4545 u62 62),Z7441,(R Z962 u23 23)⟩,⟨Z1864,(R Z5197 u84 84),Z1864,Z1864⟩,⟨(R u113 Z2512 113),(R Z5696 u62 62),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z344,Z3672,Z6719,Z344⟩,⟨Z1247,(R (R Z4814 u23 23) u87 87),(R Z7760 u92 92),Z1247⟩,⟨Z2017,(R Z5342 u84 84),Z2017,Z2017⟩,⟨(R u113 Z2725 113),(R Z5868 u62 62),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z472,Z4004,Z6893,Z472⟩,⟨(R Z1408 u92 92),(R Z4965 u22 22),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5438 u22 22),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2937 113),Z6102,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u128 (R u124 Z3302 124) 128),Z6326,(R u1 Z41 1)⟩,⟨Z753,(R (R Z4376 u23 23) u87 87),(R Z7315 u16 16),Z753⟩,⟨(R u128 Z1671 128),(R Z5116 u78 78),(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u109 Z2325 109),(R (R (R Z5582 u23 23) u62 62) u87 87),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3500,Z6522,(R u65 Z226 65)⟩,⟨Z999,Z4592,(R Z7526 u92 92),Z999⟩,⟨Z1885,(R (R Z5229 u23 23) u87 87),Z1885,Z1885⟩,⟨(R u49 Z2528 49),(R Z5730 u62 62),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z369,Z3761,(R Z6767 u16 16),Z369⟩,⟨Z1292,Z4859,Z1292,Z1292⟩,⟨Z2049,(R (R Z5371 u62 62) u84 84),Z2049,Z2049⟩,⟨Z2815,Z5984,Z2815,Z2815⟩⟩,⟨⟨Z509,Z4088,Z7016,Z509⟩,⟨(R Z1435 u60 60),(R Z5000 u62 62),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨Z2203,(R (R Z5497 u22 22) u62 62),Z2203,Z2203⟩,⟨(R u124 Z2987 124),Z6146,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨Z88,Z3327,(R Z6386 u118 118),Z88⟩,⟨Z823,(R (R Z4400 u23 23) u87 87),(R Z7340 u16 16),Z823⟩,⟨Z1771,(R Z5140 u78 78),Z1771,Z1771⟩,⟨(R u109 Z2363 109),Z5610,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R Z271 u22 22),Z3557,Z6608,(R Z271 u22 22)⟩,⟨(R Z1068 u23 23),Z4696,(R Z7647 u92 92),(R Z1068 u23 23)⟩,⟨Z1939,Z5267,Z1939,Z1939⟩,⟨(R u113 Z2602 113),(R Z5766 u62 62),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z390,Z3818,Z6801,Z390⟩,⟨(R u30 Z1318 30),(R Z4913 u78 78),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2065,(R Z5396 u84 84),Z2065,Z2065⟩,⟨Z2844,Z6020,Z2844,Z2844⟩⟩,⟨⟨(R u107 Z554 107),(R Z4166 u78 78),(R Z7130 u92 92),(R u107 Z554 107)⟩,⟨(R Z1515 u94 94),(R Z5034 u62 62),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2230 107),(R (R Z5523 u23 23) u87 87),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3044 107),(R Z6194 u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨Z141,Z3385,Z6428,Z141⟩,⟨(R Z905 u22 22),Z4426,(R Z7378 u16 16),(R Z905 u22 22)⟩,⟨(R u107 Z1827 107),(R Z5164 u78 78),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u128 Z2481 128),Z5655,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z304,Z3614,(R Z6658 u118 118),Z304⟩,⟨(R (R Z1145 u94 94) u118 118),(R (R (R Z4754 u23 23) u78 78) u87 87),(R Z7692 u92 92),(R (R Z1145 u94 94) u118 118)⟩,⟨Z1970,(R (R (R (R Z5313 u22 22) u23 23) u84 84) u87 87),Z1970,Z1970⟩,⟨Z2660,Z5797,Z2660,Z2660⟩⟩,⟨⟨Z406,Z3866,(R Z6842 u92 92),Z406⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R (R Z4938 u23 23) u84 84) u87 87),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨Z2088,(R (R (R Z5420 u22 22) u23 23) u87 87),Z2088,Z2088⟩,⟨(R u128 Z2875 128),Z6060,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨Z604,Z4220,(R Z7186 u16 16),Z604⟩,⟨Z1578,(R Z5069 u78 78),Z1578,Z1578⟩,⟨(R u43 Z2249 43),(R (R Z5541 u23 23) u87 87),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3139 109),(R Z6246 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u128 Z3242 128),Z6294,(R u65 Z28 65)⟩,⟨(R u30 Z677 30),(R Z4312 u84 84),Z7285,(R u30 Z677 30)⟩,⟨(R Z1622 u87 87),(R (R (R Z5103 u23 23) u78 78) u87 87),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u109 Z2313 109),(R (R Z5566 u23 23) u87 87),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3462,(R Z6480 u118 118),(R Z190 u84 84)⟩,⟨(R (R Z985 u84 84) u87 87),Z4554,(R Z7450 u92 92),(R (R Z985 u84 84) u87 87)⟩,⟨Z1870,(R Z5202 u84 84),Z1870,Z1870⟩,⟨(R u113 Z2516 113),Z5708,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3707,(R Z6732 u16 16),(R Z350 u87 87)⟩,⟨(R (R Z1252 u84 84) u87 87),(R (R Z4820 u23 23) u87 87),Z7803,(R (R Z1252 u84 84) u87 87)⟩,⟨Z2022,(R Z5352 u84 84),Z2022,Z2022⟩,⟨(R Z2757 u22 22),Z5956,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z480,Z4036,(R Z6920 u16 16),Z480⟩,⟨Z1412,(R (R Z4969 u23 23) u87 87),Z1412,Z1412⟩,⟨Z2173,(R Z5445 u22 22),Z2173,Z2173⟩,⟨(R Z2970 u60 60),Z6112,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u128 (R u124 Z3307 124) 128),(R Z6334 u118 118),(R u1 Z45 1)⟩,⟨Z773,(R (R Z4380 u23 23) u87 87),(R Z7321 u16 16),Z773⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5125 u62 62) u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2329,Z5588,Z2329,Z2329⟩⟩,⟨⟨(R u65 Z233 65),Z3519,(R Z6544 u92 92),(R u65 Z233 65)⟩,⟨Z1003,(R Z4614 u62 62),Z7558,Z1003⟩,⟨Z1889,(R (R Z5234 u23 23) u87 87),Z1889,Z1889⟩,⟨(R u49 Z2532 49),Z5742,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3765,(R Z6774 u16 16),(R Z378 u16 16)⟩,⟨Z1302,(R Z4866 u62 62),Z1302,Z1302⟩,⟨Z2053,(R Z5375 u84 84),Z2053,Z2053⟩,⟨Z2821,(R Z5992 u92 92),Z2821,Z2821⟩⟩,⟨⟨(R u43 Z516 43),(R Z4124 u78 78),(R Z7054 u16 16),(R u43 Z516 43)⟩,⟨(R u30 Z1468 30),Z5004,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u43 Z2213 43),(R (R Z5509 u23 23) u87 87),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2991,(R Z6156 u118 118),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3341,Z6394,(R u1 Z100 1)⟩,⟨(R Z827 u78 78),(R (R Z4404 u23 23) u87 87),(R Z7351 u16 16),(R Z827 u78 78)⟩,⟨Z1776,(R Z5148 u78 78),Z1776,Z1776⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5615 u62 62),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z277,Z3578,Z6618,Z277⟩,⟨(R Z1089 u87 87),(R Z4713 u62 62),Z7661,(R Z1089 u87 87)⟩,⟨Z1953,Z5271,Z1953,Z1953⟩,⟨(R u113 Z2612 113),Z5774,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z394,Z3827,Z6812,Z394⟩,⟨Z1322,(R (R Z4919 u62 62) u78 78),Z1322,Z1322⟩,⟨Z2069,(R (R Z5401 u62 62) u84 84),Z2069,Z2069⟩,⟨Z2852,Z6034,Z2852,Z2852⟩⟩,⟨⟨Z559,(R Z4176 u78 78),Z7158,Z559⟩,⟨(R u30 Z1520 30),(R Z5049 u62 62),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u107 Z2235 107),(R (R Z5527 u23 23) u87 87),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z6210,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩⟩,⟨⟨⟨Z158,Z3395,(R Z6436 u118 118),Z158⟩,⟨Z926,Z4466,(R (R Z7388 u16 16) u118 118),Z926⟩,⟨Z1837,(R Z5172 u78 78),Z1837,Z1837⟩,⟨(R u49 Z2492 49),Z5662,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z315,Z3618,Z6666,Z315⟩,⟨Z1218,(R (R Z4770 u23 23) u87 87),Z7724,Z1218⟩,⟨Z1982,(R (R Z5323 u22 22) u84 84),Z1982,Z1982⟩,⟨(R u124 Z2668 124),(R Z5816 u62 62),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z429,Z3880,(R Z6846 u92 92),Z429⟩,⟨Z1364,(R Z4946 u84 84),Z1364,Z1364⟩,⟨Z2093,(R (R (R Z5424 u22 22) u23 23) u87 87),Z2093,Z2093⟩,⟨Z2885,Z6072,Z2885,Z2885⟩⟩,⟨⟨(R Z614 u92 92),Z4240,Z7197,(R Z614 u92 92)⟩,⟨Z1585,(R (R Z5076 u78 78) u84 84),Z1585,Z1585⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z5545 u23 23) u87 87),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u109 Z3147 109),(R (R Z6254 u16 16) u92 92),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37257 ok37257)
