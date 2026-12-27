import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s28679 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539291) (lf 57349) (lf 57349)) (node (lf 123708011454623) (lf 8855446071655795523656) (lf 123708011454623) (lf 123708011454623)) (node (lf 15503794375) (lf 6789149498030877360148) (lf 15503794375) (lf 15503794375)) (lf 16040927463)) (node (node (lf 84122371432581) (lf 8264898028930557345808) (lf 84122371432581) (lf 84122371432581)) (node (lf 1044928033423917192) (lf 116011094556710) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8707854109071898132620) (lf 1062947379332612146) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 13503584177088541573198)) (node (node (lf 9346855575561) (lf 1245208) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339638579221) (lf 7674593206973476683784) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728659) (lf 1098969576328527910) (lf 1728659) (lf 1728659)) (lf 8523833403)) (node (node (lf 10671546515) (lf 9371846801737359360040) (lf 10671546515) (lf 10671546515)) (node (lf 105015911276699) (lf 8560036924712169029644) (lf 105015911276699) (lf 105015911276699)) (node (lf 1663131) (lf 846777896961245234) (lf 1663131) (lf 1663131)) (lf 3408159))) (node (node (node (lf 2483101701) (lf 3260777) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436549) (lf 131956428636256) (lf 125906229436549) (lf 125906229436549)) (node (lf 114912455598217) (lf 846774596413046804) (lf 114912455598217) (lf 114912455598217)) (lf 13282160193960214593576)) (node (node (lf 1006739467) (lf 139647641436176) (lf 1006739467) (lf 1006739467)) (node (lf 7315267597) (lf 116011630624816) (lf 7315267597) (lf 7315267597)) (node (lf 44535523156041) (lf 1062977066146562152) (lf 44535523156041) (lf 44535523156041)) (lf 62129856946225)) (node (node (lf 88520417992841) (lf 113259898847256) (lf 88520417992841) (lf 88520417992841)) (node (lf 99517816152213) (lf 936852085713534984) (lf 99517816152213) (lf 99517816152213)) (node (lf 729111) (lf 6789203553321033809962) (lf 729111) (lf 729111)) (lf 17114816751)) (node (node (lf 101715631349909) (lf 109963242962996) (lf 101715631349909) (lf 101715631349909)) (node (lf 1564735) (lf 1098955282677366796) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315920) (lf 1062953978281427006) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3506477))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (node (lf 1384489) (lf 116011094360078) (lf 1384489) (lf 1384489)) (node (lf 15772262603) (lf 936838893184614436) (lf 15772262603) (lf 15772262603)) (lf 7315742795)) (node (node (lf 5167521805) (lf 8265069165716397735952) (lf 5167521805) (lf 5167521805)) (node (lf 130854635782310) (lf 134155385405556) (lf 130854635782310) (lf 130854635782310)) (node (lf 62128917192777) (lf 882795691481890852) (lf 62128917192777) (lf 62128917192777)) (lf 16175177961)) (node (node (lf 12013723795) (lf 139648580960286) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 666609713886167052) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1826967) (lf 8707908131370195288106) (lf 1826967) (lf 1826967)) (lf 3195139)) (node (node (lf 3959676955) (lf 139650862661696) (lf 3959676955) (lf 3959676955)) (node (lf 1144019871287689374) (lf 8707800028486463782924) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1925349) (lf 8781713156148537688168) (lf 1925349) (lf 1925349)) (lf 3350935))) (node (node (node (lf 1122313) (lf 7526956208386795044880) (lf 1122313) (lf 1122313)) (node (lf 57727112224777) (lf 116011631378500) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912724082829) (lf 1044928582776586282) (lf 114912724082829) (lf 114912724082829)) (lf 7584194637)) (node (node (lf 9961593097067841052678) (lf 92369177608216) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 1378133375302656018) (lf 765699906710355976) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 132505178579145) (lf 1044938478649671716) (lf 132505178579145) (lf 132505178579145)) (lf 13724904574675183108148)) (node (node (lf 117108257235077) (lf 109962437656616) (lf 117108257235077) (lf 117108257235077)) (node (lf 105565532881064) (lf 1044923083876270092) (lf 105565532881064) (lf 105565532881064)) (node (lf 14564270233) (lf 114361826410544) (lf 14564270233) (lf 14564270233)) (lf 3457297)) (node (node (lf 10551960982613777367054) (lf 112162668904506) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 11953940561512800755716) (lf 765699907515662356) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 6778560549) (lf 3375437)))) (node (node (node (node (lf 155655) (lf 3440993) (lf 155655) (lf 155655)) (node (lf 123708011454609) (lf 8265069198701746569292) (lf 123708011454609) (lf 123708011454609)) (node (lf 15503777927) (lf 6789167512429386874900) (lf 15503777927) (lf 15503777927)) (lf 16577847527)) (node (node (lf 110511187370117) (lf 7527082309176361648144) (lf 110511187370117) (lf 110511187370117)) (node (lf 1342130966965346314) (lf 950360687853895722) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 61028331806735) (lf 936849888300892216) (lf 61028331806735) (lf 61028331806735)) (lf 16175194343)) (node (node (lf 44531361898505) (lf 8855274908481676066840) (lf 44531361898505) (lf 44531361898505)) (node (lf 64324987412501) (lf 8707628889501600137224) (lf 64324987412501) (lf 64324987412501)) (node (lf 12544308436063486623764) (lf 8707691956389057855526) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 16846315707)) (node (node (lf 31337759301641) (lf 8265069178910537269288) (lf 31337759301641) (lf 31337759301641)) (node (lf 102816351084699) (lf 6789167508031340363788) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305037) (lf 1098981675117740082) (lf 15101305037) (lf 15101305037)) (lf 3195173))) (node (node (node (lf 4630618117) (lf 3211631) (lf 4630618117) (lf 4630618117)) (node (lf 1026919682362613892) (lf 1004392885984198664) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 119311039013001) (lf 8707691946493453205524) (lf 119311039013001) (lf 119311039013001)) (lf 132506789388489)) (node (node (lf 10403029131) (lf 7527136352371890192400) (lf 10403029131) (lf 10403029131)) (node (lf 1351139265060569100) (lf 134154579509296) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 53331750412361) (lf 747687701318516772) (lf 53331750412361) (lf 53331750412361)) (lf 62129722695761)) (node (node (lf 114908697043081) (lf 9371954879332323426328) (lf 114908697043081) (lf 114908697043081)) (node (lf 103916265447573) (lf 7674728314962298044424) (lf 103916265447573) (lf 103916265447573)) (node (lf 974871) (lf 8560118005998136262698) (lf 974871) (lf 974871)) (lf 9408965512754617893054)) (node (node (lf 101715631349897) (lf 8855392017465150701620) (lf 101715631349897) (lf 101715631349897)) (node (lf 69823216705567) (lf 9002812825677532119052) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101305041) (lf 1062957276816310340) (lf 15101305041) (lf 15101305041)) (lf 3162419))) (node (node (node (lf 2617319431) (lf 3441021) (lf 2617319431) (lf 2617319431)) (node (lf 57727112241189) (lf 116008409235476) (lf 57727112241189) (lf 57727112241189)) (node (lf 1679437) (lf 765703206855852070) (lf 1679437) (lf 1679437)) (lf 16846266603)) (node (node (lf 112709673787525) (lf 8855446040869469945872) (lf 112709673787525) (lf 112709673787525)) (node (lf 4362477609) (lf 6272523563778688778248) (lf 4362477609) (lf 4362477609)) (node (lf 101553901350691461298487312) (lf 1098968476816900132) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 1085498367919587536)) (node (node (lf 1677893651) (lf 109961766567966) (lf 1677893651) (lf 1677893651)) (node (lf 35737953542185) (lf 7231790286609372577804) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076798002143725928598) (lf 103366038798384) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3318163)) (node (node (lf 12550627475) (lf 1671244) (lf 12550627475) (lf 12550627475)) (node (lf 175926223028272) (lf 87970460073998) (lf 175926223028272) (lf 175926223028272)) (lf 1990891) (lf 3473729))) (node (node (node (lf 40134926082057) (lf 9371630615761105649680) (lf 40134926082057) (lf 40134926082057)) (node (lf 57728185999369) (lf 950352990869733412) (lf 57728185999369) (lf 57728185999369)) (node (lf 130306155323589) (lf 97867272699952) (lf 130306155323589) (lf 130306155323589)) (lf 132507057823949)) (node (node (lf 9731956871) (lf 8855193843688383250456) (lf 9731956871) (lf 9731956871)) (node (lf 1378164162030886930) (lf 1044923083607834632) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 132505178579089) (lf 7674728330355460833316) (lf 132505178579089) (lf 132505178579089)) (lf 134706416615604)) (node (node (lf 954846693886673028) (lf 1376296) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1531963) (lf 6272631652368769122316) (lf 1531963) (lf 1531963)) (node (lf 12765696389844098957338) (lf 134153036005424) (lf 12765696389844098957338) (lf 12765696389844098957338)) (lf 3293461)) (node (node (lf 87421577519247) (lf 131953878499386) (lf 87421577519247) (lf 87421577519247)) (node (lf 112713432342661) (lf 103364831641620) (lf 112713432342661) (lf 112713432342661)) (lf 15638241445) (lf 3359055)))) (node (node (node (node (lf 1204357) (lf 3539297) (lf 1204357) (lf 1204357)) (node (lf 1008911880453079184) (lf 123158993305676) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 44535120437257) (lf 9002776801278559600660) (lf 44535120437257) (lf 44535120437257)) (lf 9076870068535266164902)) (node (node (lf 110512261177481) (lf 102264245534736) (lf 110512261177481) (lf 110512261177481)) (node (lf 3288686629) (lf 950373881993625642) (lf 3288686629) (lf 3288686629)) (node (lf 131405666967751) (lf 104466222415934) (lf 131405666967751) (lf 131405666967751)) (lf 17114718443)) (node (node (lf 44533509398541) (lf 8265042148516679974936) (lf 44533509398541) (lf 44533509398541)) (node (lf 64324987297813) (lf 936823494652854280) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406084) (lf 1098981674312433702) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 25502367860)) (node (node (lf 10330573028832560988180) (lf 102266661453876) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9224227824150620029082) (lf 8707628891700623392780) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778319) (lf 1044938479991849016) (lf 778319) (lf 778319)) (lf 3211559))) (node (node (node (lf 9463472261) (lf 3482023) (lf 9463472261) (lf 9463472261)) (node (lf 161635054714919) (lf 1004403881100640264) (lf 161635054714919) (lf 161635054714919)) (node (lf 8560226109437932765320) (lf 9003074038853966594068) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1080992019110461640)) (node (node (lf 11476787339) (lf 8265042144118633463824) (lf 11476787339) (lf 11476787339)) (node (lf 12819193999) (lf 122608701374532) (lf 12819193999) (lf 12819193999)) (node (lf 53331750412305) (lf 765702099828031524) (lf 53331750412305) (lf 53331750412305)) (lf 13577312605488510992464)) (node (node (lf 936828446616682632) (lf 7600815249972386922526) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702591025301) (lf 9002947931467330224136) (lf 134702591025301) (lf 134702591025301)) (node (lf 1777863) (lf 882808892466692138) (lf 1777863) (lf 1777863)) (lf 16175079617)) (node (node (lf 7969714099905612644488) (lf 139650057355316) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 140200686117051) (lf 855787292689154060) (lf 140200686117051) (lf 140200686117051)) (node (lf 15101206689) (lf 1071986466303623276) (lf 15101206689) (lf 15101206689)) (lf 3326259))) (node (node (node (lf 11208302727) (lf 3359103) (lf 11208302727) (lf 11208302727)) (node (lf 31338833174537) (lf 122606687879206) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928820162573) (lf 1062940782262845478) (lf 59928820162573) (lf 59928820162573)) (lf 16040943819)) (node (node (lf 112159649513604) (lf 139647641436176) (lf 112159649513604) (lf 112159649513604)) (node (lf 7583834161) (lf 8559919828922833928200) (lf 7583834161) (lf 7583834161)) (node (lf 123709085573325) (lf 9002812838871671652388) (lf 123709085573325) (lf 123709085573325)) (lf 16846332147)) (node (node (lf 46732801155093) (lf 123155906297886) (lf 46732801155093) (lf 46732801155093)) (node (lf 11511056563710483300376) (lf 747685508469276684) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 5973385241) (lf 882806686598234160) (lf 5973385241) (lf 5973385241)) (lf 3211529)) (node (node (lf 19059130388) (lf 1835104) (lf 19059130388) (lf 19059130388)) (node (lf 12953575585) (lf 738668407435853838) (lf 12953575585) (lf 12953575585)) (lf 7852597349) (lf 3178821))) (node (node (node (lf 79791760605869320014209030) (lf 86871082516496) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 101716168335497) (lf 116011094540324) (lf 101716168335497) (lf 101716168335497)) (node (lf 130306155323533) (lf 114359947362352) (lf 130306155323533) (lf 130306155323533)) (lf 130307833233612)) (node (node (lf 13892722831) (lf 7527082313574408159256) (lf 13892722831) (lf 13892722831)) (node (lf 133603213598867) (lf 6789140484234552836104) (lf 133603213598867) (lf 133603213598867)) (node (lf 8855446076609906966728) (lf 846770199574429734) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 134705476960436)) (node (node (lf 954862087250813060) (lf 9371783751342576058408) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11585104751532957843482) (lf 846766899294666764) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2056413) (lf 1062963868517138480) (lf 2056413) (lf 2056413)) (lf 3522841)) (node (node (lf 8191210140627843104910) (lf 9371954901322555981888) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 117111747289221) (lf 738671705970737172) (lf 117111747289221) (lf 117111747289221)) (lf 16443547845) (lf 3391829)))) (node (node (node (node (lf 80273610948740) (lf 3309923) (lf 80273610948740) (lf 80273610948740)) (node (lf 10773348927599102173188) (lf 123159127523406) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 110514274869385) (lf 936830091722620948) (lf 110514274869385) (lf 110514274869385)) (lf 13282160193960349040680)) (node (node (lf 7379454313395251101828) (lf 113259361976336) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7315218469) (lf 1098994318964588586) (lf 7315218469) (lf 7315218469)) (node (lf 8781650092566125297806) (lf 129754989854828) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 9372026984762366017742)) (node (node (lf 10035389090457605734408) (lf 8855355973274968883224) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 134702591025331) (lf 846777894142672904) (lf 134702591025331) (lf 134702591025331)) (node (lf 9003002017000365523092) (lf 103365501911082) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 14093884496544902529118)) (node (node (lf 84122774184073) (lf 116560312827956) (lf 84122774184073) (lf 84122774184073)) (node (lf 105565801365684) (lf 103363488645132) (lf 105565801365684) (lf 105565801365684)) (node (lf 1827023) (lf 8560226100085774745656) (lf 1827023) (lf 1827023)) (lf 3326247))) (node (node (node (lf 10000375941) (lf 3342709) (lf 10000375941) (lf 10000375941)) (node (lf 15503532199) (lf 950352989259120652) (lf 15503532199) (lf 15503532199)) (node (lf 1663051) (lf 801730904363253796) (lf 1663051) (lf 1663051)) (lf 1080992019110232232)) (node (node (lf 7453250302387237781643) (lf 8265060158517142978576) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040583335) (lf 129756533588076) (lf 16040583335) (lf 16040583335)) (node (lf 44535388905489) (lf 8707628904894762926116) (lf 44535388905489) (lf 44535388905489)) (lf 16175194349)) (node (node (lf 3422724115) (lf 102265185058846) (lf 3422724115) (lf 3422724115)) (node (lf 134702322458773) (lf 7674485122781442850828) (lf 134702322458773) (lf 134702322458773)) (node (lf 2023635) (lf 1098981674580869162) (lf 2023635) (lf 2023635)) (lf 139654084690112)) (node (node (lf 7969822190145161560200) (lf 139650460008506) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12819325087) (lf 1062952875548573708) (lf 12819325087) (lf 12819325087)) (node (lf 876647) (lf 8707908145663846449220) (lf 876647) (lf 876647)) (lf 3391803))) (node (node (node (lf 13355835527) (lf 5829855753602429288464) (lf 13355835527) (lf 13355835527)) (node (lf 26940786647049) (lf 122607493185586) (lf 26940786647049) (lf 26940786647049)) (node (lf 12249124497688531386380) (lf 828755800662409258) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 9224444023324234301610)) (node (node (lf 43432789794827) (lf 8264852997332330070040) (lf 43432789794827) (lf 43432789794827)) (node (lf 62126769446929) (lf 7674485120582419595272) (lf 62126769446929) (lf 62126769446929)) (node (lf 132505178595529) (lf 9002839860469435924516) (lf 132505178595529) (lf 132505178595529)) (lf 2007157)) (node (node (lf 99516071190675) (lf 98967321215016) (lf 99516071190675) (lf 99516071190675)) (node (lf 106115288703145) (lf 828750301762093068) (lf 106115288703145) (lf 106115288703145)) (node (lf 14564368585) (lf 1071957873766367280) (lf 14564368585) (lf 14564368585)) (lf 3162383)) (node (node (lf 1302559) (lf 8265006138411358617658) (lf 1302559) (lf 1302559)) (node (lf 12953526433) (lf 936852086116188174) (lf 12953526433) (lf 12953526433)) (lf 7315693637) (lf 3293509))) (node (node (node (lf 110510650499207) (lf 7084306408210998558736) (lf 110510650499207) (lf 110510650499207)) (node (lf 128105521160357) (lf 1098994318561935396) (lf 128105521160357) (lf 128105521160357)) (node (lf 130306960629901) (lf 134151156957232) (lf 130306960629901) (lf 130306960629901)) (lf 69826572574823)) (node (node (lf 13892706439) (lf 105563317338136) (lf 13892706439) (lf 13892706439)) (node (lf 1089973376486105234) (lf 747672308155727880) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 8855446076609772716176) (lf 103365233475622) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 2056315)) (node (node (lf 2080563207) (lf 7822320299542938452008) (lf 2080563207) (lf 2080563207)) (node (lf 103916399648923) (lf 9002749775282748817420) (lf 103916399648923) (lf 103916399648923)) (node (lf 1728715) (lf 1071984262045827120) (lf 1728715) (lf 1728715)) (lf 3473693)) (node (node (lf 106113677910169) (lf 112163608428616) (lf 106113677910169) (lf 106113677910169)) (node (lf 1026937276964839556) (lf 7231862348601457147924) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 7986815079) (lf 3359063))))) (node (node (node (node (node (lf 90117) (lf 3318163) (lf 90117) (lf 90117)) (node (lf 106113677861009) (lf 123158724870216) (lf 106113677861009) (lf 106113677861009)) (node (lf 13490512007) (lf 846767999343181844) (lf 13490512007) (lf 13490512007)) (lf 16577798375)) (node (node (lf 92918464454789) (lf 8855193839290336739344) (lf 92918464454789) (lf 92918464454789)) (node (lf 1044936279962468488) (lf 1044957720237375526) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8707854107422429315212) (lf 1098976176351641650) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13503584177088541540430)) (node (node (lf 26939175854093) (lf 7527109335172172431384) (lf 26939175854093) (lf 26939175854093)) (node (lf 64325255864371) (lf 8560036922513145774088) (lf 64325255864371) (lf 64325255864371)) (node (lf 1744981) (lf 6789203551122010554406) (lf 1744981) (lf 1744981)) (lf 17114816755)) (node (node (lf 10671546503) (lf 7600977385056530694184) (lf 10671546503) (lf 10671546503)) (node (lf 138001528610995) (lf 8707610877302113878028) (lf 138001528610995) (lf 138001528610995)) (node (lf 2056347) (lf 8707691962986127622194) (lf 2056347) (lf 2056347)) (lf 3490079))) (node (node (node (lf 4630585349) (lf 3309929) (lf 4630585349) (lf 4630585349)) (node (lf 98967322140804) (lf 139653010145376) (lf 98967322140804) (lf 98967322140804)) (node (lf 119310502109321) (lf 8707664924895688933396) (lf 119310502109321) (lf 119310502109321)) (lf 132506789404873)) (node (node (lf 2885787659) (lf 7084387473004291375120) (lf 2885787659) (lf 2885787659)) (node (lf 7315169293) (lf 122608700391472) (lf 7315169293) (lf 7315169293)) (node (lf 53331750412365) (lf 1071984265401319528) (lf 53331750412365) (lf 53331750412365)) (lf 62129856913489)) (node (node (lf 114908697059465) (lf 116558433779736) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702322573477) (lf 1044938476770623496) (lf 134702322573477) (lf 134702322573477)) (node (lf 778263) (lf 8707664936990316838954) (lf 778263) (lf 778263)) (lf 17114816703)) (node (node (lf 119307817394325) (lf 7822338320538517733428) (lf 119307817394325) (lf 119307817394325)) (node (lf 35738356244511) (lf 6789203536828359393292) (lf 35738356244511) (lf 35738356244511)) (node (lf 1585320401457315920) (lf 1098982775300456510) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3178801))) (node (node (node (lf 13221798021) (lf 3375485) (lf 13221798021) (lf 13221798021)) (node (lf 26940786663461) (lf 116009215361044) (lf 26940786663461) (lf 26940786663461)) (node (lf 13758980235) (lf 1044925284241702948) (lf 13758980235) (lf 13758980235)) (lf 7315742763)) (node (node (lf 5167521805) (lf 8855364976076177129488) (lf 5167521805) (lf 5167521805)) (node (lf 130853293572238) (lf 5239505895649074839560) (lf 130853293572238) (lf 130853293572238)) (node (lf 53331750363153) (lf 1044925280483147812) (lf 53331750363153) (lf 53331750363153)) (lf 132507057856721)) (node (node (lf 12013756563) (lf 102265185058846) (lf 12013756563) (lf 12013756563)) (node (lf 9002857884217955877012) (lf 6567707499954620760076) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2023623) (lf 9003056036550084984874) (lf 2023623) (lf 2023623)) (lf 3219847)) (node (node (lf 10671579283) (lf 1638472) (lf 10671579283) (lf 10671579283)) (node (lf 1581121) (lf 8707908114877520871436) (lf 1581121) (lf 1581121)) (lf 1990885) (lf 3375425))) (node (node (node (lf 22541666230281) (lf 7600743184681767469072) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339370061833) (lf 127558315409512) (lf 31339370061833) (lf 31339370061833)) (node (lf 130305886871749) (lf 1062942981286101034) (lf 130305886871749) (lf 130305886871749)) (lf 893029)) (node (node (lf 87420906365067) (lf 7379454317788934766616) (lf 87420906365067) (lf 87420906365067)) (node (lf 1378164162030895155) (lf 87970057420808) (lf 1378164162030895155) (lf 1378164162030895155)) (node (lf 114912724066449) (lf 1062952877159186468) (lf 114912724066449) (lf 114912724066449)) (lf 134706483601589)) (node (node (lf 117110136316053) (lf 113260972589096) (lf 117110136316053) (lf 117110136316053)) (node (lf 105565532881048) (lf 1062937482385784844) (lf 105565532881048) (lf 105565532881048)) (node (lf 1007691) (lf 127555966140464) (lf 1007691) (lf 1007691)) (lf 3522833)) (node (node (lf 88521357615247) (lf 113262180548666) (lf 88521357615247) (lf 88521357615247)) (node (lf 11953940565910847266820) (lf 87970862727188) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 15906709733) (lf 3391821)))) (node (node (node (node (lf 1161938600137375748) (lf 3473761) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 864779649745617040) (lf 8855365009061525962828) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1035941177416278150) (lf 846770198366470164) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 16040911015)) (node (node (lf 110512261111941) (lf 8264952072126085890064) (lf 110512261111941) (lf 110512261111941)) (node (lf 12550758539) (lf 116011094589482) (lf 12550758539) (lf 12550758539)) (node (lf 100949364644900102929465414) (lf 1044936279357980728) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 140203907735759)) (node (node (lf 44533509398543) (lf 102264782405656) (lf 44533509398543) (lf 44533509398543)) (node (lf 31339638464533) (lf 801715503818473480) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771093) (lf 9002839861568947552294) (lf 134704738771093) (lf 134704738771093)) (lf 16846250171)) (node (node (lf 31337759285257) (lf 8855364989270316662824) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001260109995) (lf 846770197829599244) (lf 138001260109995) (lf 138001260109995)) (node (lf 14832804045) (lf 9003074055346641010738) (lf 14832804045) (lf 14832804045)) (lf 3309861))) (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (node (lf 125356406513796) (lf 1004393985495842824) (lf 125356406513796) (lf 125356406513796)) (node (lf 128107132035209) (lf 9002839851673342902292) (lf 128107132035209) (lf 128107132035209)) (lf 132506789388457)) (node (node (lf 11476770955) (lf 8855301925681393827856) (lf 11476770955) (lf 11476770955)) (node (lf 12819194023) (lf 1098994319501459506) (lf 12819194023) (lf 12819194023)) (node (lf 62127843434569) (lf 6789149506826970382372) (lf 62127843434569) (lf 62127843434569)) (lf 62129722695729)) (node (node (lf 114909770817677) (lf 131951596797976) (lf 114909770817677) (lf 114909770817677)) (node (lf 134702859493557) (lf 8560226073697495678984) (lf 134702859493557) (lf 134702859493557)) (node (lf 103367511432038938879508502) (lf 8707691958588081111082) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17114734817)) (node (node (lf 119307817394313) (lf 116560312827956) (lf 119307817394313) (lf 119307817394313)) (node (lf 1432213955031851066) (lf 846777894411108364) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 15101304993) (lf 1044949475376562256) (lf 15101304993) (lf 15101304993)) (lf 3195187))) (node (node (node (lf 2617368583) (lf 3473789) (lf 2617368583) (lf 2617368583)) (node (lf 31339370061863) (lf 116011094409236) (lf 31339370061863) (lf 31339370061863)) (node (lf 42336231399437) (lf 91270202916902) (lf 42336231399437) (lf 42336231399437)) (lf 15906726091)) (node (node (lf 79174300680324) (lf 123154966773776) (lf 79174300680324) (lf 79174300680324)) (node (lf 3288670225) (lf 630578717843881992) (lf 3288670225) (lf 3288670225)) (node (lf 101553901350691461298454544) (lf 6789203550022498926628) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1990771)) (node (node (lf 5704425491) (lf 112160789856286) (lf 5704425491) (lf 5704425491)) (node (lf 35737953542169) (lf 8707529812508821061644) (lf 35737953542169) (lf 35737953542169)) (node (lf 1777753) (lf 1062947375842476080) (lf 1777753) (lf 1777753)) (lf 3350935)) (node (node (lf 12550627467) (lf 139651667968076) (lf 12550627467) (lf 12550627467)) (node (lf 175926222979120) (lf 103364831592462) (lf 175926222979120) (lf 175926222979120)) (lf 133056612319460) (lf 3506497))) (node (node (node (lf 79790579942186610048679940) (lf 6641539514444890226704) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101716168335525) (lf 122606552743972) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912724033677) (lf 101165807632432) (lf 114912724033677) (lf 114912724033677)) (lf 131957302051044)) (node (node (lf 113809185431687) (lf 92369177608216) (lf 113809185431687) (lf 113809185431687)) (node (lf 102816485367955) (lf 1062937482117349384) (lf 102816485367955) (lf 102816485367955)) (node (lf 123709085524113) (lf 8560172045895129923620) (lf 123709085524113) (lf 123709085524113)) (lf 134706416484532)) (node (node (lf 954862087250813074) (lf 7527109343968265453608) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 34638576115755) (lf 738667307924226060) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827037) (lf 1062953972912341040) (lf 1827037) (lf 1827037)) (lf 3326229)) (node (node (lf 105014032031887) (lf 139650460008506) (lf 105014032031887) (lf 105014032031887)) (node (lf 125908377215173) (lf 1062937482922655764) (lf 125908377215173) (lf 125908377215173)) (lf 16443613413) (lf 3408207)))) (node (node (node (node (lf 1138823) (lf 3162467) (lf 1138823) (lf 1138823)) (node (lf 1008911880453030032) (lf 131955086458956) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 57729259970569) (lf 801722100888240148) (lf 57729259970569) (lf 57729259970569)) (lf 1908841)) (node (node (lf 110512261243017) (lf 105562780467216) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288686605) (lf 1044951123436044330) (lf 3288686605) (lf 3288686605)) (node (lf 131405666967695) (lf 107764757299268) (lf 131405666967695) (lf 131405666967695)) (lf 17114718439)) (node (node (lf 44533509398537) (lf 8855337958876459368472) (lf 44533509398537) (lf 44533509398537)) (node (lf 103916265447603) (lf 1044909887320358920) (lf 103916265447603) (lf 103916265447603)) (node (lf 8117540287063797563540) (lf 8707908129171172032550) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 25502367852)) (node (node (lf 10330573028832560988168) (lf 105565196386356) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9224227824150619963546) (lf 9002776796880513089548) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1040479) (lf 1062952878501363768) (lf 1040479) (lf 1040479)) (lf 3227943))) (node (node (node (lf 10000343173) (lf 3195253) (lf 10000343173) (lf 10000343173)) (node (lf 1324114368224616454) (lf 950373879711924232) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 8560262138234951729288) (lf 747687708834709540) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1080992019110461608)) (node (node (lf 13624270987) (lf 8855337954478412857360) (lf 13624270987) (lf 13624270987)) (node (lf 16040583339) (lf 122609506680912) (lf 16040583339) (lf 16040583339)) (node (lf 62127843434513) (lf 6567806592340562624548) (lf 62127843434513) (lf 62127843434513)) (lf 13577312605488510795824)) (node (node (lf 936836693155233932) (lf 92369580261406) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 103915996881045) (lf 720654015100207116) (lf 103915996881045) (lf 103915996881045)) (node (lf 2023641) (lf 936852087995236394) (lf 2023641) (lf 2023641)) (lf 17047617760)) (node (node (lf 7969822190145161576596) (lf 105565599039546) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12953575583) (lf 882808890453426188) (lf 12953575583) (lf 12953575583)) (node (lf 8302034753247350751392) (lf 1099008064067895404) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3178809))) (node (node (node (lf 13355786375) (lf 3383707) (lf 13355786375) (lf 13355786375)) (node (lf 57728185999399) (lf 116009886548010) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551661581) (lf 1071947981517602854) (lf 59928551661581) (lf 59928551661581)) (lf 16040943787)) (node (node (lf 112159850864772) (lf 6862900447727854010392) (lf 112159850864772) (lf 112159850864772)) (node (lf 7583703057) (lf 8707493781512778776584) (lf 7583703057) (lf 7583703057)) (node (lf 132505178595533) (lf 846777896021721124) (lf 132505178595533) (lf 132505178595533)) (lf 16443662515)) (node (node (lf 5704425477) (lf 9371954882630858309662) (lf 5704425477) (lf 5704425477)) (node (lf 1405158271937314856) (lf 765699906978791436) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 6510288969) (lf 936849882931986480) (lf 6510288969) (lf 6510288969)) (lf 3227913)) (node (node (lf 19059130380) (lf 139653010145376) (lf 19059130380) (lf 19059130380)) (node (lf 106115557171361) (lf 103363622862862) (lf 106115557171361) (lf 106115557171361)) (lf 7047258181) (lf 3195205))) (node (node (node (lf 79791760605869320014209028) (lf 9371657637358869921808) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 128105521160359) (lf 122608164306980) (lf 128105521160359) (lf 128105521160359)) (node (lf 130306960629957) (lf 127554087092272) (lf 130306960629957) (lf 130306960629957)) (lf 131957302001868)) (node (node (lf 10671480971) (lf 8264952076524132401176) (lf 10671480971) (lf 10671480971)) (node (lf 102266662445202) (lf 846766899026231304) (lf 102266662445202) (lf 102266662445202)) (node (lf 8265082710607389065360) (lf 8707628905994274553894) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 17114783987)) (node (node (lf 1237015) (lf 8265006128515753967656) (lf 1237015) (lf 1237015)) (node (lf 11585104749883086422042) (lf 7231862344203410636812) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1810587) (lf 1071971067906097200) (lf 1810587) (lf 1810587)) (lf 3375389)) (node (node (lf 8191210140627843072142) (lf 7600977402648716738632) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 954875284611965060) (lf 6567779561946705330196) (lf 954875284611965060) (lf 954875284611965060)) (lf 16443547813) (lf 3424597)))) (node (node (node (node (lf 1089541) (lf 3178857) (lf 1089541) (lf 1089541)) (node (lf 99517145063557) (lf 139651802185806) (lf 99517145063557) (lf 99517145063557)) (node (lf 128107132035271) (lf 1062930883168043028) (lf 128107132035271) (lf 128107132035271)) (lf 108807456308923179341512744)) (node (node (lf 7379454317793297612932) (lf 116557896908816) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7315218445) (lf 122607894986800) (lf 7315218445) (lf 7315218445)) (node (lf 8781650092566125265038) (lf 130854501482606) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1974385)) (node (node (lf 79724190736521) (lf 112160387203096) (lf 79724190736521) (lf 79724190736521)) (node (lf 103915996995749) (lf 7674674271766769500168) (lf 103915996995749) (lf 103915996995749)) (node (lf 729171) (lf 882798990016774186) (lf 729171) (lf 729171)) (lf 14093884496544902398014)) (node (node (lf 88520954929289) (lf 1474612) (lf 88520954929289) (lf 88520954929289)) (node (lf 12886450362) (lf 936825693676109836) (lf 12886450362) (lf 12886450362)) (node (lf 2089183) (lf 8707800052675719594040) (lf 2089183) (lf 2089183)) (lf 3162411))) (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (node (lf 127004935774343) (lf 116011094343692) (lf 127004935774343) (lf 127004935774343)) (node (lf 5302231115) (lf 828752502127525924) (lf 5302231115) (lf 5302231115)) (lf 1080992018976014504)) (node (node (lf 1155085) (lf 8855355968876922372112) (lf 1155085) (lf 1155085)) (node (lf 16040386703) (lf 129757338894444) (lf 16040386703) (lf 16040386703)) (node (lf 62128917192781) (lf 801730896981262372) (lf 62128917192781) (lf 62128917192781)) (lf 16175194345)) (node (node (lf 10134659219) (lf 105563719991326) (lf 10134659219) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 720657313635139596) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728663) (lf 7674728333653995716650) (lf 1728663) (lf 1728663)) (lf 16107962560)) (node (node (lf 1269787) (lf 112163071557696) (lf 1269787) (lf 1269787)) (node (lf 17114325179) (lf 1071960074803331084) (lf 17114325179) (lf 17114325179)) (node (lf 942183) (lf 8707908152260916215888) (lf 942183) (lf 942183)) (lf 3506491))) (node (node (node (lf 11208417415) (lf 6641512492847125954576) (lf 11208417415) (lf 11208417415)) (node (lf 57727649128485) (lf 122607895838776) (lf 57727649128485) (lf 57727649128485)) (node (lf 12249124496039062568972) (lf 103365502828586) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 1941613)) (node (node (lf 9961376916589078724614) (lf 8855148807692109463576) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11216124835161333628944) (lf 6124985639985762959368) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 132506252353743) (lf 855787294299766820) (lf 132506252353743) (lf 132506252353743)) (lf 7852679253)) (node (node (lf 117108257235091) (lf 7527082322370501181480) (lf 117108257235091) (lf 117108257235091)) (node (lf 106115288703129) (lf 103364831576076) (lf 106115288703129) (lf 106115288703129)) (node (lf 14564368537) (lf 1098979471933243440) (lf 14564368537) (lf 14564368537)) (lf 3293455)) (node (node (lf 10551960965571011592206) (lf 105565599039546) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 869299194305118368) (lf 1044938477173276686) (lf 869299194305118368) (lf 869299194305118368)) (lf 7315693605) (lf 3342661))) (node (node (node (lf 92919001325703) (lf 7379454313390888255504) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104447385737) (lf 950352991003951142) (lf 128104447385737) (lf 128104447385737)) (node (lf 8707854109071898132676) (lf 828760198708920370) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 62129856897103)) (node (node (lf 13892837519) (lf 112160387203096) (lf 13892837519) (lf 13892837519)) (node (lf 133053390676114) (lf 6567788562548890320904) (lf 133053390676114) (lf 133053390676114)) (node (lf 696403) (lf 882796790993518630) (lf 696403) (lf 696403)) (lf 1040507)) (node (node (lf 10268893331) (lf 8265042157312772997160) (lf 10268893331) (lf 10268893331)) (node (lf 103916399583387) (lf 6272640659568023879692) (lf 103916399583387) (lf 103916399583387)) (node (lf 2056403) (lf 1099005860212703280) (lf 2056403) (lf 2056403)) (lf 3490077)) (node (node (lf 123705863954585) (lf 8265069196502723313736) (lf 123705863954585) (lf 123705863954585)) (node (lf 5302198343) (lf 8707601874500905631764) (lf 5302198343) (lf 5302198343)) (lf 7047274567) (lf 3359067))))) (node (node (node (node (node (lf 155653) (lf 3375457) (lf 155653) (lf 155653)) (node (lf 123705863905425) (lf 131954818023496) (lf 123705863905425) (lf 123705863905425)) (node (lf 15503843527) (lf 765693303735009300) (lf 15503843527) (lf 15503843527)) (lf 15638257863)) (node (node (lf 110510650499205) (lf 92368640737296) (lf 110510650499205) (lf 110510650499205)) (node (lf 1044936279962452104) (lf 116009885630506) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8707854109071898083468) (lf 103366442352696) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16175194347)) (node (node (lf 44531361898509) (lf 7600896311467144855576) (lf 44531361898509) (lf 44531361898509)) (node (lf 29140480991253) (lf 9002758780282980319240) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135043605) (lf 7231952430489609371686) (lf 64327135043605) (lf 64327135043605)) (lf 17114816747)) (node (node (lf 711652314142883974) (lf 8265060171711282511912) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 105015911211163) (lf 765688905688498188) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956932425629850) (lf 9002839868166017318962) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3522847))) (node (node (node (lf 1409392645) (lf 3342697) (lf 1409392645) (lf 1409392645)) (node (lf 125356406538405) (lf 139654083887216) (lf 125356406538405) (lf 125356406538405)) (node (lf 128106595131529) (lf 9002812830075578630164) (lf 128106595131529) (lf 128106595131529)) (lf 132506789404841)) (node (node (lf 2885804043) (lf 8264979093723850162192) (lf 2885804043) (lf 2885804043)) (node (lf 1351139265060618252) (lf 122609505796144) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 62127843434573) (lf 1071986464424575084) (lf 62127843434573) (lf 62127843434573)) (lf 62129856913457)) (node (node (lf 114909770817679) (lf 8855446045267516456984) (lf 114909770817679) (lf 114909770817679)) (node (lf 134702322573461) (lf 1062952875280138248) (lf 134702322573461) (lf 134702322573461)) (node (lf 974919) (lf 9002812842170206535722) (lf 974919) (lf 974919)) (lf 17114783983)) (node (node (lf 101715094446217) (lf 112162266251316) (lf 101715094446217) (lf 101715094446217)) (node (lf 69823350956091) (lf 846774595876175884) (lf 69823350956091) (lf 69823350956091)) (node (lf 193520556818520) (lf 936856487249707076) (lf 193520556818520) (lf 193520556818520)) (lf 3244337))) (node (node (node (lf 7231862348606289805445) (lf 3391869) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31338833174565) (lf 950349691261059092) (lf 31338833174565) (lf 31338833174565)) (node (lf 13893197963) (lf 1062939682751217700) (lf 13893197963) (lf 13893197963)) (lf 7449960491)) (node (node (lf 630797) (lf 113259361976336) (lf 630797) (lf 630797)) (node (lf 130854635782286) (lf 720652915320127496) (lf 130854635782286) (lf 130854635782286)) (node (lf 62127843385361) (lf 1062939679261065252) (lf 62127843385361) (lf 62127843385361)) (lf 16175177937)) (node (node (lf 7748434236364146507923) (lf 9371783745845017919518) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 6789068428839538032652) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1630359) (lf 9003074050948594499626) (lf 1630359) (lf 1630359)) (lf 3252619)) (node (node (lf 10671579275) (lf 139651399532616) (lf 10671579275) (lf 10671579275)) (node (lf 35738356228145) (lf 9003074034455920082956) (lf 35738356228145) (lf 35738356228145)) (lf 1925351) (lf 3408193))) (node (node (node (lf 40133852274697) (lf 8264825971336519286800) (lf 40133852274697) (lf 40133852274697)) (node (lf 57728186064937) (lf 134154579869812) (lf 57728186064937) (lf 57728186064937)) (node (lf 112713566560397) (lf 1071950180540858410) (lf 112713566560397) (lf 112713566560397)) (lf 893005)) (node (node (lf 9731956875) (lf 7527028270378879615000) (lf 9731956875) (lf 9731956875)) (node (lf 1378164161628233746) (lf 828750301493657608) (lf 1378164161628233746) (lf 1378164161628233746)) (node (lf 132506252353741) (lf 1098981674178215972) (lf 132506252353741) (lf 132506252353741)) (lf 134705544077493)) (node (node (lf 117110136283269) (lf 123156577386536) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716906541208) (lf 1071944681640542220) (lf 101716906541208) (lf 101716906541208)) (node (lf 614427) (lf 129754989428784) (lf 614427) (lf 614427)) (lf 3178773)) (node (node (lf 105014166282395) (lf 116560715481146) (lf 105014166282395) (lf 105014166282395)) (node (lf 11953940565911115702276) (lf 801728704534691860) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 16443580645) (lf 3457357)))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 1106053) (lf 1106053)) (node (lf 1008894837821472912) (lf 113263388508236) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1646665) (lf 8560054943508725055508) (lf 1646665) (lf 1646665)) (lf 16577781927)) (node (node (lf 92919001391241) (lf 98965710602256) (lf 92919001391241) (lf 92919001391241)) (node (lf 15772115115) (lf 122608164356138) (lf 15772115115) (lf 15772115115)) (node (lf 100948774286038799349235726) (lf 1062950677867495480) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 17114734831)) (node (node (lf 26939175837705) (lf 105563317338136) (lf 26939175837705) (lf 26939175837705)) (node (lf 64325255864357) (lf 828737101985349640) (lf 64325255864357) (lf 64325255864357)) (node (lf 134705007206549) (lf 882808892198256678) (lf 134705007206549) (lf 134705007206549)) (lf 1144052310303654074)) (node (node (lf 10330428896601853558792) (lf 8855446054063609479208) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 7010609527555859234970) (lf 7231889365801174908940) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 123160135106764) (lf 855787295641944120) (lf 123160135106764) (lf 123160135106764)) (lf 3326245))) (node (node (node (lf 4630683653) (lf 3342703) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 950352988990685192) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443769540) (lf 1062952876085444628) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 128108474212521)) (node (node (lf 13624254603) (lf 7527172381168909221904) (lf 13624254603) (lf 13624254603)) (node (lf 11476983951) (lf 1044957721445335096) (lf 11476983951) (lf 11476983951)) (node (lf 44535523123217) (lf 846768000416923684) (lf 44535523123217) (lf 44535523123217)) (lf 62129722499121)) (node (node (lf 114909770817673) (lf 139648178307096) (lf 114909770817673) (lf 114909770817673)) (node (lf 101716973625493) (lf 8707800026287440527368) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777875) (lf 9002839863767970807850) (lf 1777875) (lf 1777875)) (lf 17114734785)) (node (node (lf 119309428007049) (lf 123157382692916) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953575611) (lf 8707691942095406694412) (lf 12953575611) (lf 12953575611)) (node (lf 15101272273) (lf 1062963873886077008) (lf 15101272273) (lf 15101272273)) (lf 3277107))) (node (node (node (lf 9597689991) (lf 3506557) (lf 9597689991) (lf 9597689991)) (node (lf 26940786663433) (lf 122608164175892) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928820162629) (lf 828753601639153702) (lf 59928820162629) (lf 59928820162629)) (lf 15906726059)) (node (node (lf 918813498284261508) (lf 9371954874934276915216) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7583703081) (lf 846753704886501384) (lf 7583703081) (lf 7583703081)) (node (lf 101553901350691461164236816) (lf 846774597486788644) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 7852679219)) (node (node (lf 3556974613) (lf 113260301500446) (lf 3556974613) (lf 3556974613)) (node (lf 31339638497305) (lf 9002677717688710758412) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510288981) (lf 1098976173398310960) (lf 6510288981) (lf 6510288981)) (lf 3547567)) (node (node (lf 837756402512576650) (lf 1687630) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953575613) (lf 936836692953399310) (lf 12953575613) (lf 12953575613)) (lf 1876069) (lf 3522881))) (node (node (node (lf 79791760605864921497911300) (lf 86871082516496) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 92919941079177) (lf 950357388916310052) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306960662733) (lf 12617777200) (lf 130306960662733) (lf 130306960662733)) (lf 1080994218402152652)) (node (node (lf 10671497359) (lf 98966247473176) (lf 10671497359) (lf 10671497359)) (node (lf 133603213615283) (lf 6125057697579801018376) (lf 133603213615283) (lf 133603213615283)) (node (lf 132505178546321) (lf 9003074047650059616292) (lf 132505178546321) (lf 132505178546321)) (lf 1103514964915290292)) (node (node (lf 7822230218758660702340) (lf 8855274917277769089064) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638576115739) (lf 6567779557548658819084) (lf 34638576115739) (lf 34638576115739)) (node (lf 1810643) (lf 1062957271447273520) (lf 1810643) (lf 1810643)) (lf 3408153)) (node (node (lf 8191075032088930599054) (lf 109964048269376) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 117111478853765) (lf 1098966279941685268) (lf 117111478853765) (lf 117111478853765)) (lf 15906676933) (lf 3293521)))) (node (node (node (node (lf 1204359) (lf 3195235) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 139651667968076) (lf 1351717) (lf 1351717)) (node (lf 57729796874249) (lf 828743699055116308) (lf 57729796874249) (lf 57729796874249)) (lf 62129453998121)) (node (node (lf 6198790635083801870468) (lf 109960827043856) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7315267627) (lf 1062965521945559082) (lf 7315267627) (lf 7315267627)) (node (lf 8781650092566125297862) (lf 114361827065936) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16040911055)) (node (node (lf 10035244958226898321416) (lf 109961363914776) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 101716973740197) (lf 1098953083654111240) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834406036) (lf 801734195516145706) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 25502318700)) (node (node (lf 10330573028832560971784) (lf 112162266251316) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 9224227823600260169882) (lf 801717702841729036) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778271) (lf 1098981675520393272) (lf 778271) (lf 778271)) (lf 3260711))) (node (node (node (lf 11074084997) (lf 3277173) (lf 11074084997) (lf 11074084997)) (node (lf 1324114368224616454) (lf 1004417075240370184) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 8560262142083443769480) (lf 765702107344224292) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 8855486620552901755048)) (node (node (lf 11476885643) (lf 109960827043856) (lf 11476885643) (lf 11476885643)) (node (lf 16040419471) (lf 127557510332520) (lf 16040419471) (lf 16040419471)) (node (lf 53331750395977) (lf 6789167521225479897124) (lf 53331750395977) (lf 53331750395977)) (lf 13577312604388730732592)) (node (node (lf 936836693155233928) (lf 8855247890182446678046) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 134702859460773) (lf 639588116121894924) (lf 134702859460773) (lf 134702859460773)) (node (lf 1777815) (lf 1044938479052324906) (lf 1777815) (lf 1777815)) (lf 17047617728)) (node (node (lf 7969822186296669536392) (lf 123157785346106) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 17114341567) (lf 936852085981970444) (lf 17114341567) (lf 17114341567)) (node (lf 843877) (lf 8707800055974254477374) (lf 843877) (lf 843877)) (lf 3277113))) (node (node (node (lf 10134610055) (lf 3408255) (lf 10134610055) (lf 10134610055)) (node (lf 57727112241161) (lf 122606956314666) (lf 57727112241161) (lf 57727112241161)) (node (lf 12249124497688531386436) (lf 93469226172458) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 16846250155)) (node (node (lf 1171471) (lf 7526983234382605828120) (lf 1171471) (lf 1171471)) (node (lf 35737416572945) (lf 720654014831771656) (lf 35737416572945) (lf 35737416572945)) (node (lf 114912858316945) (lf 8560118002699601379364) (lf 114912858316945) (lf 114912858316945)) (lf 16846315699)) (node (node (lf 5704687637) (lf 131951999451166) (lf 5704687637) (lf 5704687637)) (node (lf 1405154423310975000) (lf 87970325856268) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 6510288921) (lf 1044936275599491120) (lf 6510288921) (lf 6510288921)) (lf 3293449)) (node (node (lf 156132396138508) (lf 1966192) (lf 156132396138508) (lf 156132396138508)) (node (lf 12953559225) (lf 936826793187737614) (lf 12953559225) (lf 12953559225)) (lf 7047258149) (lf 3227973))) (node (node (node (lf 84122371432583) (lf 6641584550441164013584) (lf 84122371432583) (lf 84122371432583)) (node (lf 128104447402121) (lf 950367284521107492) (lf 128104447402121) (lf 128104447402121)) (node (lf 121509793800333) (lf 129753110380592) (lf 121509793800333) (lf 121509793800333)) (lf 1957999)) (node (node (lf 13892706443) (lf 98966247473176) (lf 13892706443) (lf 13892706443)) (node (lf 133053390684339) (lf 7674584199774221926408) (lf 133053390684339) (lf 133053390684339)) (node (lf 8855446076609906966672) (lf 801731996492890150) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 17114783975)) (node (node (lf 2080579607) (lf 8855301938875533361192) (lf 2080579607) (lf 2080579607)) (node (lf 105016045559979) (lf 7674584201973245181964) (lf 105016045559979) (lf 105016045559979)) (node (lf 2056415) (lf 1098992666072973360) (lf 2056415) (lf 2056415)) (lf 3391773)) (node (node (lf 8191210140077751713934) (lf 8265060189303468556360) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1026932878649892996) (lf 6789140490831622602772) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 15369543845) (lf 3490133)))) (node (node (node (node (lf 872488965) (lf 3211625) (lf 872488965) (lf 872488965)) (node (lf 125906229469349) (lf 123159530176596) (lf 125906229469349) (lf 125906229469349)) (node (lf 128106595147913) (lf 1098959680723877908) (lf 128106595147913) (lf 128106595147913)) (lf 13282128667113555558440)) (node (node (lf 7379454317793767399558) (lf 123154966773776) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3288637453) (lf 14161510448) (lf 3288637453) (lf 3288637453)) (node (lf 8781650092016033906830) (lf 134153036365940) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 62129856946281)) (node (node (lf 88520417992845) (lf 8265069170114444247064) (lf 88520417992845) (lf 88520417992845)) (node (lf 103915996995733) (lf 8560117987306438590472) (lf 103915996995733) (lf 103915996995733)) (node (lf 729159) (lf 1062942977795948586) (lf 729159) (lf 729159)) (lf 14093884496544365527102)) (node (node (lf 101715094462601) (lf 102266661453876) (lf 101715094462601) (lf 101715094462601)) (node (lf 12685099188) (lf 1044912086343614476) (lf 12685099188) (lf 12685099188)) (node (lf 1826975) (lf 8707908139066776682552) (lf 1826975) (lf 1826975)) (lf 3244331))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (node (lf 15503515783) (lf 122608164110348) (lf 15503515783) (lf 15503515783)) (node (lf 12175328513094859710474) (lf 103365100175396) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 1925227)) (node (node (lf 1140957195) (lf 112159850332176) (lf 1140957195) (lf 1140957195)) (node (lf 16040583311) (lf 130856850522222) (lf 16040583311) (lf 16040583311)) (node (lf 53331750395921) (lf 828752495148138532) (lf 53331750395921) (lf 53331750395921)) (lf 132507192074449)) (node (node (lf 10403094675) (lf 123155906297886) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424759972) (lf 6051198665889813790732) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1827015) (lf 8560172049193664806954) (lf 1827015) (lf 1827015)) (lf 3162371)) (node (node (lf 253979) (lf 123158187999296) (lf 253979) (lf 253979)) (node (lf 140200551866527) (lf 1098981672567603212) (lf 140200551866527) (lf 140200551866527)) (node (lf 1594336947366314084) (lf 8781695128555888640080) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3244351))) (node (node (node (lf 13356032135) (lf 83572547584016) (lf 13356032135) (lf 13356032135)) (node (lf 31338833158153) (lf 14161510560) (lf 31338833158153) (lf 31338833158153)) (node (lf 12249124497688531337228) (lf 882798996190953514) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 7584194637)) (node (node (lf 9961593089371192508422) (lf 86871619387416) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1466419) (lf 7674512142180183867400) (lf 1466419) (lf 1466419)) (node (lf 123709085573265) (lf 882808892064038948) (lf 123709085573265) (lf 123709085573265)) (lf 7852564565)) (node (node (lf 117110136283283) (lf 7822230227550390878248) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973658265) (lf 882793497290637324) (lf 101716973658265) (lf 101716973658265)) (node (lf 15101272265) (lf 104466221613104) (lf 15101272265) (lf 15101272265)) (lf 3326223)) (node (node (lf 10551960982613777399830) (lf 109963645616186) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1613893) (lf 1062952875682791438) (lf 1613893) (lf 1613893)) (lf 7852564549) (lf 3424585))) (node (node (node (lf 110511187370119) (lf 7527028265980833103888) (lf 110511187370119) (lf 110511187370119)) (node (lf 828755251310133384) (lf 122606686961702) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8117504253868195217548) (lf 103366039699506) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 69826572574799)) (node (node (lf 7600770206283894702214) (lf 116558433779736) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1482805) (lf 6789149491433807593480) (lf 1482805) (lf 1482805)) (node (lf 1745107) (lf 1044926379994775590) (lf 1745107) (lf 1745107)) (lf 1007723)) (node (node (lf 10671562903) (lf 8855337967672552390696) (lf 10671562903) (lf 10671562903)) (node (lf 138001394393259) (lf 747674507178983436) (lf 138001394393259) (lf 138001394393259)) (node (lf 1728667) (lf 1071986461069115440) (lf 1728667) (lf 1728667)) (lf 3522845)) (node (node (lf 106113677910161) (lf 8855365006862502707272) (lf 106113677910161) (lf 106113677910161)) (node (lf 6912860231) (lf 9002749779680795328532) (lf 6912860231) (lf 6912860231)) (lf 7047274535) (lf 3391835))))) (node (node (node (node (node (lf 90119) (lf 3408225) (lf 90119) (lf 90119)) (node (lf 123708011454617) (lf 139651399532616) (lf 123708011454617) (lf 123708011454617)) (node (lf 13893165191) (lf 6567806583544469602324) (lf 13893165191) (lf 13893165191)) (lf 15638257831)) (node (node (lf 92919001325701) (lf 9371702673355143708688) (lf 92919001325701) (lf 92919001325701)) (node (lf 1400875) (lf 950357389318963242) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 855785095008075832) (lf 1695823) (lf 1695823)) (lf 132507192058063)) (node (node (lf 26939175854089) (lf 8264979098121896673304) (lf 26939175854089) (lf 26939175854089)) (node (lf 64324987412517) (lf 7674611221371986198536) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544182333624451366932) (lf 8560118003799113007142) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 17114816699)) (node (node (lf 1253401) (lf 112161460944936) (lf 1253401) (lf 1253401)) (node (lf 138001528610987) (lf 6567806579146423091212) (lf 138001528610987) (lf 138001528610987)) (node (lf 15101305045) (lf 1062952878098710578) (lf 15101305045) (lf 15101305045)) (lf 3178789))) (node (node (node (lf 2483134469) (lf 3162479) (lf 2483134469) (lf 2483134469)) (node (lf 125355601207428) (lf 122606285029384) (lf 125355601207428) (lf 125355601207428)) (node (lf 128107668971721) (lf 846777894947979284) (lf 128107668971721) (lf 128107668971721)) (lf 128108608430249)) (node (node (lf 9597722763) (lf 102264245534736) (lf 9597722763) (lf 9597722763)) (node (lf 1351139264657915916) (lf 127558314950704) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 44535523155985) (lf 1099008062188847212) (lf 44535523155985) (lf 44535523155985)) (lf 62129856716849)) (node (node (lf 88520417976457) (lf 123155503644696) (lf 88520417976457) (lf 88520417976457)) (node (lf 103916265447589) (lf 7674701293364533772296) (lf 103916265447589) (lf 103916265447589)) (node (lf 581655) (lf 846777896424374314) (lf 581655) (lf 581655)) (lf 17114783935)) (node (node (lf 119307280490633) (lf 113261777895476) (lf 119307280490633) (lf 119307280490633)) (node (lf 69823350956063) (lf 8707664920497642422284) (lf 69823350956063) (lf 69823350956063)) (node (lf 193520556818512) (lf 1044942878306795588) (lf 193520556818512) (lf 193520556818512)) (lf 3309873))) (node (node (node (lf 1006706695) (lf 3416479) (lf 1006706695) (lf 1006706695)) (node (lf 22542605918217) (lf 950352989795991572) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053955576194228362) (lf 1098968479770247204) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 16040960235)) (node (node (lf 112709673787531) (lf 116557896908816) (lf 112709673787531) (lf 112709673787531)) (node (lf 130854635749518) (lf 6124949611188743929864) (lf 130854635749518) (lf 130854635749518)) (node (lf 62128917192721) (lf 1071946878650023972) (lf 62128917192721) (lf 62128917192721)) (lf 16175145169)) (node (node (lf 1220629) (lf 105563719991326) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 846758103201513484) (lf 1515577) (lf 1515577)) (node (lf 2023575) (lf 828760191729549360) (lf 2023575) (lf 2023575)) (lf 3285391)) (node (node (lf 12550660251) (lf 123158993305676) (lf 12550660251) (lf 12550660251)) (node (lf 175926223028280) (lf 765699907113009166) (lf 175926223028280) (lf 175926223028280)) (lf 1990887) (lf 3440961))) (node (node (node (lf 40134926016521) (lf 83572547584016) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727649128457) (lf 1004393987374891044) (lf 57727649128457) (lf 57727649128457)) (node (lf 130305886871693) (lf 1098971778305130538) (lf 130305886871693) (lf 130305886871693)) (lf 132507057873101)) (node (node (lf 87420906365063) (lf 7822176175558769311768) (lf 87420906365063) (lf 87420906365063)) (node (lf 11289920815357093109778) (lf 103364831543304) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 123709085556881) (lf 8707718976887310499876) (lf 123709085556881) (lf 123709085556881)) (lf 134706416615636)) (node (node (lf 810731505810817156) (lf 131952670539816) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105565532782744) (lf 1098966279404814348) (lf 105565532782744) (lf 105565532782744)) (node (lf 1007643) (lf 130854501072944) (lf 1007643) (lf 1007643)) (lf 3277077)) (node (node (lf 88521357582479) (lf 123157785346106) (lf 88521357582479) (lf 88521357582479)) (node (lf 117111747322053) (lf 828750302298963988) (lf 117111747322053) (lf 117111747322053)) (lf 15638241477) (lf 3490125)))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1138821) (lf 1138821)) (node (lf 1008911880453079192) (lf 8855446073854818779212) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 57729796874309) (lf 8707628896098669903892) (lf 57729796874309) (lf 57729796874309)) (lf 15503777959)) (node (node (lf 110511187435657) (lf 9371756716550672252944) (lf 110511187435657) (lf 110511187435657)) (node (lf 128655344099466) (lf 950367284923760682) (lf 128655344099466) (lf 128655344099466)) (node (lf 100949364644900102929432590) (lf 1098979474886524984) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16175194319)) (node (node (lf 44531361882121) (lf 7600959361861928157208) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325255864341) (lf 103363220209672) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470204565) (lf 1062952877293404198) (lf 134704470204565) (lf 134704470204565)) (lf 208915397509228)) (node (node (lf 10330573011789929414664) (lf 123156577386536) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9224227824150620029098) (lf 8560054939110678544396) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 794719) (lf 936852088934760504) (lf 794719) (lf 794719)) (lf 3162407))) (node (node (node (lf 4630814725) (lf 3457393) (lf 4630814725) (lf 4630814725)) (node (lf 161630893957126) (lf 122604673695752) (lf 161630893957126) (lf 161630893957126)) (node (lf 7969930299079227113608) (lf 1098981673104474132) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 132506789159081)) (node (node (lf 10403045515) (lf 7600959357463881646096) (lf 10403045515) (lf 10403045515)) (node (lf 16040419495) (lf 116011631607876) (lf 16040419495) (lf 16040419495)) (node (lf 62128917192783) (lf 8560036937906308562980) (lf 62128917192783) (lf 62128917192783)) (lf 62129454063665)) (node (node (lf 720655664502898824) (lf 7379454321087469649950) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 134702591025317) (lf 8781587002582412951560) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827033) (lf 855787294702420010) (lf 1827033) (lf 1827033)) (lf 17114603713)) (node (node (lf 6789122479188201341064) (lf 131953475846196) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115691405471) (lf 9002839847275296391180) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101272225) (lf 1062977068025610344) (lf 15101272225) (lf 15101272225)) (lf 3309875))) (node (node (node (lf 10134560903) (lf 3539325) (lf 10134560903) (lf 10134560903)) (node (lf 57727649128487) (lf 122606553661476) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535388872717) (lf 103365234393126) (lf 44535388872717) (lf 44535388872717)) (lf 16846282987)) (node (node (lf 112159850864778) (lf 131951059927056) (lf 112159850864778) (lf 112159850864778)) (node (lf 4362477585) (lf 7674476113383164837896) (lf 4362477585) (lf 4362477585)) (node (lf 114912858317001) (lf 8707664933691781955620) (lf 114912858317001) (lf 114912858317001)) (lf 16577896691)) (node (node (lf 5704458261) (lf 116558836432926) (lf 5704458261) (lf 5704458261)) (node (lf 35737953443865) (lf 738678309214519308) (lf 35737953443865) (lf 35737953443865)) (node (lf 5973385289) (lf 103366441500720) (lf 5973385289) (lf 5973385289)) (lf 3178761)) (node (node (lf 156132396138508) (lf 1736788) (lf 156132396138508) (lf 156132396138508)) (node (lf 12953575609) (lf 1062937482520002574) (lf 12953575609) (lf 12953575609)) (lf 7315726437) (lf 3547567))) (node (node (node (lf 79791760605869319544422404) (lf 8264852992934283558928) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128104447402149) (lf 1004403882979688484) (lf 128104447402149) (lf 128104447402149)) (node (lf 121510062301325) (lf 107762877497392) (lf 121510062301325) (lf 121510062301325)) (lf 131957302051020)) (node (node (lf 113810124972175) (lf 7379508360984463310872) (lf 113810124972175) (lf 113810124972175)) (node (lf 133602810945683) (lf 738665108900970504) (lf 133602810945683) (lf 133602810945683)) (node (lf 132506252353681) (lf 765703199339659302) (lf 132506252353681) (lf 132506252353681)) (lf 1103514964915290292)) (node (node (lf 954862087049461892) (lf 102265856147496) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11585104751532957909018) (lf 6789140486433576091660) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1810635) (lf 1044949469739221040) (lf 1810635) (lf 1810635)) (lf 3424537)) (node (node (lf 8191210140627843104918) (lf 8855392024062220468288) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377247941) (lf 6272631656766815633428) (lf 125908377247941) (lf 125908377247941)) (lf 15906676901) (lf 3342673)))) (node (node (node (node (lf 1204363) (lf 3228003) (lf 1204363) (lf 1204363)) (node (lf 3557105701) (lf 8855446074954330406990) (lf 3557105701) (lf 3557105701)) (node (lf 99135754527527676485877768) (lf 103364025516052) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 13282160193960349040712)) (node (node (lf 7379382255801213173892) (lf 112159850332176) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 2885984269) (lf 1071972721200316458) (lf 2885984269) (lf 2885984269)) (node (lf 8191291231262545068174) (lf 127555966599272) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 17114718415)) (node (node (lf 10035389090457605750796) (lf 8265060162915189489688) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 101716973740181) (lf 7674647250169005228040) (lf 101716973740181) (lf 101716973740181)) (node (lf 9002984002601856041108) (lf 828755793683021866) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2089087)) (node (node (lf 88520954929301) (lf 113261777895476) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115557187765) (lf 828739301008605196) (lf 106115557187765) (lf 106115557187765)) (node (lf 1843423) (lf 8707718987882426777656) (lf 1843423) (lf 1843423)) (lf 3309863))) (node (node (node (lf 13221568645) (lf 3309941) (lf 13221568645) (lf 13221568645)) (node (lf 11342766215) (lf 1044957718224109576) (lf 11342766215) (lf 11342766215)) (node (lf 8560262142083443753096) (lf 90170691289124) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1049465172316979368)) (node (node (lf 13624500363) (lf 7600977371862391160848) (lf 13624500363) (lf 13624500363)) (node (lf 12819161231) (lf 127558315638888) (lf 12819161231) (lf 12819161231)) (node (lf 62127843418185) (lf 846770199440212004) (lf 62127843418185) (lf 62127843418185)) (lf 132507192107241)) (node (node (lf 936836693155217544) (lf 98966650126366) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 134702859460757) (lf 846754804666581004) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728711) (lf 1062952877561839658) (lf 1728711) (lf 1728711)) (lf 17047486656)) (node (node (lf 7969822190145161576584) (lf 1523770) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 140200686117023) (lf 1044938477039058956) (lf 140200686117023) (lf 140200686117023)) (node (lf 942181) (lf 8707908142365311565886) (lf 942181) (lf 942181)) (lf 3359035))) (node (node (node (lf 11208351879) (lf 3506559) (lf 11208351879) (lf 11208351879)) (node (lf 31339370061861) (lf 14966587440) (lf 31339370061861) (lf 31339370061861)) (node (lf 12248998395249496195084) (lf 801734202898137130) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 15772246187)) (node (node (lf 43432789811215) (lf 7600770210677578252312) (lf 43432789811215) (lf 43432789811215)) (node (lf 62126769446953) (lf 639585917098639368) (lf 62126769446953) (lf 62126769446953)) (node (lf 123709085573321) (lf 8707691955289546227748) (lf 123709085573321) (lf 123709085573321)) (lf 9224480056519836713138)) (node (node (lf 83418980840614172431630340) (lf 139648580960286) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11511056563710483300376) (lf 801728703997820940) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 15101272277) (lf 1062950674377408560) (lf 15101272277) (lf 15101272277)) (lf 3326217)) (node (node (lf 19059081228) (lf 2080894) (lf 19059081228) (lf 19059081228)) (node (lf 12953559201) (lf 1062927584633159694) (lf 12953559201) (lf 12953559201)) (lf 7852630117) (lf 3260741))) (node (node (node (lf 92918464454791) (lf 6862945479326081286160) (lf 92918464454791) (lf 92918464454791)) (node (lf 101716168319113) (lf 1044957720103157796) (lf 101716168319113) (lf 101716168319113)) (node (lf 130305886822541) (lf 130852622024752) (lf 130305886822541) (lf 130305886822541)) (lf 69826572574827)) (node (node (lf 10671480967) (lf 102264782405656) (lf 10671480967) (lf 10671480967)) (node (lf 133052988022930) (lf 8560027915313891016712) (lf 133052988022930) (lf 133052988022930)) (node (lf 8855446076609906933904) (lf 828753594659766310) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 139654554599654)) (node (node (lf 1677910023) (lf 7527172394363048755240) (lf 1677910023) (lf 1677910023)) (node (lf 103916399648939) (lf 8707601870102859120652) (lf 103916399648939) (lf 103916399648939)) (node (lf 1826971) (lf 1062977062656868400) (lf 1826971) (lf 1826971)) (lf 3440925)) (node (node (lf 88521357598865) (lf 8855355999663247949896) (lf 88521357598865) (lf 88521357598865)) (node (lf 1026937276696404100) (lf 846766899831537684) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 7449944167) (lf 3539285)))) (node (node (node (node (lf 1409359877) (lf 3228009) (lf 1409359877) (lf 1409359877)) (node (lf 125905424130181) (lf 131955623329876) (lf 125905424130181) (lf 125905424130181)) (node (lf 128107132035269) (lf 6789203541226405904404) (lf 128107132035269) (lf 128107132035269)) (lf 13282160193960348811304)) (node (node (lf 7379454317793767399556) (lf 1179664) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 7315267621) (lf 14966816816) (lf 7315267621) (lf 7315267621)) (node (lf 1712209) (lf 1062963872007028816) (lf 1712209) (lf 1712209)) (lf 62129856946257)) (node (node (lf 114908697059469) (lf 8855364980474223640600) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702859460787) (lf 882808890184990728) (lf 134702859460787) (lf 134702859460787)) (node (lf 974937) (lf 1098971775351783466) (lf 974937) (lf 974937)) (lf 17114816759)) (node (node (lf 88520954912905) (lf 7600959377255090946100) (lf 88520954912905) (lf 88520954912905)) (node (lf 12886450356) (lf 1062926485121531916) (lf 12886450356) (lf 12886450356)) (node (lf 1843297) (lf 9003074058645175894072) (lf 1843297) (lf 1843297)) (lf 3457325))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (node (lf 126455112851590) (lf 950352989393338382) (lf 126455112851590) (lf 126455112851590)) (node (lf 13893214411) (lf 882795697656070180) (lf 13893214411) (lf 13893214411)) (lf 7449976939)) (node (node (lf 139277) (lf 9371864802941729341456) (lf 139277) (lf 139277)) (node (lf 104465014505614) (lf 134154580099188) (lf 104465014505614) (lf 104465014505614)) (node (lf 62127843418129) (lf 103365099257892) (lf 62127843418129) (lf 62127843418129)) (lf 16175194321)) (node (node (lf 12013707411) (lf 1294366) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 6272559594774731063308) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2023647) (lf 8707746001783609655338) (lf 2023647) (lf 2023647)) (lf 3187075)) (node (node (lf 483355) (lf 1572928) (lf 483355) (lf 483355)) (node (lf 17114325151) (lf 8707745985290935238668) (lf 17114325151) (lf 17114325151)) (node (lf 1892581) (lf 8781713142954398154832) (lf 1892581) (lf 1892581)) (lf 3277119))) (node (node (node (lf 7305658333200028598407) (lf 7379382255796850196496) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57728185999397) (lf 14966816928) (lf 57728185999397) (lf 57728185999397)) (node (lf 130306155323595) (lf 936842191719497770) (lf 130306155323595) (lf 130306155323595)) (lf 925805)) (node (node (lf 9961593097067841052682) (lf 6641584554839210524696) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 63225878454323) (lf 738678308946083848) (lf 63225878454323) (lf 63225878454323)) (node (lf 123709085556937) (lf 936852087592583204) (lf 123709085556937) (lf 123709085556937)) (lf 7852433461)) (node (node (lf 99516071190661) (lf 98967321215016) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115288604825) (lf 936836692819181580) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101272217) (lf 107764756545584) (lf 15101272217) (lf 15101272217)) (lf 3408145)) (node (node (lf 10551960982613777399822) (lf 8855355991966666555450) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 46734412161093) (lf 738678309751390228) (lf 46734412161093) (lf 46734412161093)) (lf 7852564517) (lf 3244363))) (node (node (node (lf 110512261111943) (lf 7600815242275805528080) (lf 110512261111943) (lf 110512261111943)) (node (lf 1044936279962468516) (lf 1004403883113906214) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8707800064226900869260) (lf 936846589766008882) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 13503521126143666995278)) (node (node (lf 1187857) (lf 123155503644696) (lf 1187857) (lf 1187857)) (node (lf 31339638579237) (lf 7231871349203642138632) (lf 31339638579237) (lf 31339638579237)) (node (lf 1990867) (lf 1062940778772693030) (lf 1990867) (lf 1990867)) (lf 1007675)) (node (node (lf 10268893319) (lf 109962437656616) (lf 10268893319) (lf 10268893319)) (node (lf 105015911276715) (lf 846767998806310924) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056395) (lf 1099008059235991600) (lf 2056395) (lf 2056395)) (lf 3359007)) (node (node (lf 123705863954577) (lf 113263120072776) (lf 123705863954577) (lf 123705863954577)) (node (lf 13893181639) (lf 747678905225494548) (lf 13893181639) (lf 13893181639)) (lf 7449927719) (lf 3490139))))))
set_option maxRecDepth 524288 in
private def p28679 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b3470b8241043e2c445198a350156032c06880ff08ee06e2174c83515ba2c4439f8b2d05420a545678b07007602ac11580cb01a203fc18d8b17066a0ba459841b988ea11940dc86550ca616146e5837b165e38d2174c4490156385c120821f162228cc51a86430f562ca423a84650372195432985851b960dec17482db165f0f0c1cd42e982721b34174473f906a2b7410f873f159e00ec115833506362cc458b8673089211dc59486430f5519ce41a8add007608ac19a8b311c6e0cd4598831b162e1b341938e170482087c58886730ce2191c59786c116560a0c2e886e11c2620cc420881c9c83392c16d4e378a0614145948ad988ee0fe23d5c5dd0a0a0f9239fc83515ba385c120821f16220a4c583864d0e7e2cc419a822b1cb219ac723828f0d362c5c1b481391c6e040c56c82b5055a2cbc58085ff0f5538de41a8add02720cd470b8241043e2c441cf83c305b638dc3d14835807e0ccc115473f96220a4c583864d071e087c5198a350e7e08ac18d8b170d9a20d4594867108e6118c72181b901622b6408181391c81390e23984630b0939063268e170482087c588837d0cd60e6c34d83c31c6b0b6c174c2e90f451cfe5888293160e087c00780431c8e0a3c5948b1706d2177428286cd02720b9c3d4873f0fa203141f24e17843e2c4470e8b291c2e089c112801b007600fc5678add05260a845838b2d1642391c3268335162e2cc441ac6710bba141441a4e179c3a2ca410f8b110b9a17bc2f98b2d16620a8414a8acf160e2c8401d82df01560ccc18d8add162e0344282802d106b112432183e48ee320fc3d4474d83261d343b847938afe120202cc0590a911d1e30086348e871f5c41588348c8704e436687d105d31cfc3d482e485bf00ec111421f843e0bf43a18b10843f087c1b482fd05be2c6c72a8b171c2e2cc4187874685bf0bf458882df0be608ac01d8acf05d20a4c58342e9843e0da417e85f3045600ec567800f16220a3c3268e5685bf2cc416f8e43162d0b7e13c8b2b0ba209ac58085fd0482087c17e82df06122b7401f822b0bde2cb43c98b070c860ba23c9c2fd1b8e087c1b48e59051d1d1e56e803f027e08ac2e182f88e8b20fc3c7421f85fa2c4410f8743844a088c2f7803b165a0a845674741808617d411446cb8c0218ca10fce43162e087c72a8b1a8c7f1d143c9421f85fa2c4410f8e41160d087e13c8b2b04d62c042fe8e43162e090417e8741165e087c11585cd0bde17cc5968b310c7e1b34174c5bd1c6a205210fc2fd04f22cac1358b010bfa390c58b8241043e00fc56e830902722cc437482310d961e543a382e88e830bf41358b011c862c5c12082b515b2012c117878f0f221cfc3a1881b0e82396c115801b007600fc5678add014204e40054e5b84f22cac1358b010bfa090458885cd0bde2cb435586189cb32c4400780ab04562b3c2f78e5785422cb272ac2fd06020c0c56e8b311ca700fc728c5f30455386614a8e19160d393e324864b0b09392e3c7883f0f45390e7218b0705fa392c2e085c316420ddc726c2f9002e0a3a725c2fd0456003c0088e191c930be42e4828e9c8f00ec567800f16220a845908b2d1c8b0ddc3b44e4385fa2c44720c293052a2b3c5968e3f807638f62f7822a9c771b4c3744e398da617cc11587ad80220bda170c13905c11d1e3a387ac9c6f1cfc3d482e08f570b843d58e358e861e441184e3386a638c63d4883f0f6538be02185f507e938b60218e2b8bea0fda3b4c64d051d1d260ab87490ed11e6e41f879a9c5319343364e2784620b8c3c88e2590821eaa242c253086e0024172447f890a15bc23f4e2388861202710c56108691f5641d87d49c3f1b4c17c4e1d808617d41134e1b8cae02dc1474e1986ee2c8270bc5f30da60be4008822a902f1d1440b85bc9c2b0bcc17a80110b8608aa709c26f066a2cac59886a50ba217dc30c4e118b0e155c2d9466f8cde17043394233809608ca707c8530efd383630086309c17179c3184e098da60c8c37648af915e382c70484b70942230a457ce0d1c1222cc25288ae9c1b38344fb84a713f9383625f84b313e5231e44686df118d382e26284b9095a282a704c8b7117612ac4564e07809210da702c0b70b09380e3698e018bca1b9a059c0b30b0918ee4a489330c2a255231cc63b0b7e18e26ffc59709fa155c2a44af7849e090c57b4dfd8b2e134421f84969b3b37f435786ad1b3937f66aa86a91aad194632886988e171c2c38485ca9bf7376c0fa8739838a006221bc5fd046910c621b853108611c9e39387388ca3194432785849bf31b3c3744df78ac206d26fac561036d1fc64038621908e1fc230fc6210b6a187a6f9c1c5017137c63f9883d0eed37be3ba8ded908e201a6f5c59b0a921c7c2c24de986ba058c0da45238a52148c38d4de78b320ffc21f84cf092d37961ff859709ae125a6f1c43f08f5378657c8b0d04a62c4a42bc71b0f071e0c40788569bbf06fc1b741b9871e0a3c1be8584835f06e429a81ae871f0dec05a828e871b0e3c2c1838c9bbb17dc322867e9bb706040e181f49bb317943184dd7838e07ba6eac5430a66024c2194dd3898212ec1f04dd1836206cc04683609b9f163c2a685a49b9b24044df834b1335115e25e84569b972cbc59686a11621372605480ad0b09371e2e08dc5807e08aa6e1c13f05ed) (q (ReplayFast.packedGroup 6 0x16740f64dd78b3a375a0f7c59d03dd07c62ce81f09e2315747884e978de63a5a6edc59d1bb53c960bd81b083eb16740fa4f238cba3232790c43b08a93c7e2aa874d1b9d3c7621f84808e9b1d344084f1b8062025278cc4e3085d3c5e2e386329e2b0c3c1888cd29e2706cc0db815b0ff139ee2ce8e7a955314145544e6d8dbe39b2788c5970b12137c2d94f0f8dbe3842786c84d0fcf203c3f34e6d89f639b2785c7f510993c260de81d09e0f17a431a4dcb8b1e372a736c71102aa39b2739c58f1ce5038e07180e700313ad60be8eb48b4b163c2d24e899d1206323bac8470eea075a782c1fb03653c0e21f858909a211ea780c59502ea077277fc14f1d15105e2548416907b051c74a47dd907a1f72283c4fb029e3a2c6f885068f9f2044745877d8f9e1df277ec0ed02692146429859310a21c6a73ec701037e0ea442bce7d0a42147c42b4efb825611ea77cc0c900313bde27d85069deb2c9c3e2441787f6105a779c15503a13bc619e8ee5067d38460aa8e109ddf06f43c2c5950f0906460ba81909ddb0e9c1e34eeb811e13b409a4ee9900e3b9e423877503a53b9601f82269d3f0ffc74f4ee38ac2023c09b8135014e034401e8039085e15140d84ee1964e1d7a3fac80f0fe91d8e3e787628fd3214c3f441958062032a0c6c1950a420632567c59703f62b3a76fc56703a13b7618481d08f8f1dbc3e3451189fa1442519c4fd14653b6e01e80ca905f20c44174ebb8aa23aea6f0ccfd04d2378276cc14f03a13b5e42287c490af164c42b4e718b2639c276aced3067e1b8c37285ca9da705940ae80189d5f06fc7574ed1887e1612767c68d0e753b363bd880f1099215e42b81dc9d97156c0d94ec98ae215cc1c84ec781d204d258bcb1707913b160a381d09d87023c6fa47f9810201d400c47b9908e1ee2295c8530ff214aa760c6f30dea172a3e6c7cf0f99115e22b8ebf8aca074a75ec2d907953aee0a781909d7303045b14eb786b606ba75ac59d077a375a2d0c55309821682759c4ff0b093ac66e480189d5f05340e84e678bd2089256ec1d115ba399a742c59d1d093ab62a984c30b453aae29f85471d0b0ebc6eb480d81da084a3bfc7c30f96214c407877f101a3a140ee4e4b89fa392a3c2ce7302ea20440ee87cf0f093aa62c484e70b653a9e2aa8e7303223a96404876f907a1dba751c7cb101e20342d24b17962e2142750c59d0772375a567c3b9159d3a7e34584949d3b1c1438185ca9d3700e40b38e99802e034274bc4ff0e061b5a28ac4fd0b16145274ac4fd0a2914461f385109d27178c3354e9183a602ec0974e8f89fa1442746c80f10193a2e0df81d09d1307443b6cb270ed92c1e0de8175160e077204fc1751cdd027604e800d013d3a1e3bf88530f860f22580c6010bc62c02742c5210b493a0e34886930b953a060a78e1189f6384273fc6ff0e2139f62c98e7c9ccf164c7334e7d8b4a20144298e678efe21447334e7b838a038c0f64e799b9e0f1c406880f0f9539de42988509ceb05543f84e69874e39a2739c5550b4939c638d885110a61f0c1e34845908e2112737c595074607040ee4e6d90921fcc2844e6b900e373a3f9c83d0fe51fc627d854d0a121fc46e74e698b261bec5888845108e1e0442a8e6783ba14a438d4e118a1237b63f9883d0eee07426e5c7110b4a2cc66f68844965b1b643884b2b9bde0742593c8470ee92c5e42987c296231bec3884b0783a22bd63bf8add90a61dca567c17d1bad28d62cb8e109467162c1f385128f1f01b4307c78f107e1d3a306c60f0c1a152241cc60f10711ea66e58b1703722bd45198a3516222c9c148829f053a2c1c5968acf1642193472f80ab071e0df47198e6515ba00ac18281391656399c10c8787107e1ea417386cd1cb22cc2733ca3514662c440dc8af5053e2cb41488b07164219341c7829d159e397c1be8e330b9a19c2595cb1103722bd414f8b2d04b62cac51a8a3305222c1c590864d071e0a745678e5f06fa38cc2f186c10cd9399601c80d09cc702ac0654e5b8be2143c3784b279cb62c9c6e58b1706d62c1c1b48b1103722bd47318acf1cbe0a7c5964e6383720a7457a4e61848218ca72dce611cb62c1a730c1b915ea2c4414e829f159e2c8459683751cbd372e6e58b109cbf193472ec0ab051d391e2ff8e469cb72c440dc829115e939662f5867081a702d42c240cf819e003c0694e578be21ba272ac13f064a387a725c5870a29391e12282309c8b16146e4846501a11e6e3cd87868fb3200c3ec4e378e8a1e1a71ac0d11c67119c23c85849c4f04fc70cc03902cd385e20180189c2714141f14dcb964206e457a829d05220a7c5678b07165a02ac7224b298ab2152258dc5e30c652c0635b86349073017411f474b8e9620e240fc83b103d1cfe323866a8e7b072c0e4801880171cf400546738bfe08c2171c1c90721087e2f7866a8373385c120821f162206e42e085e90bde17cc5958b2d16620a8414a8acf160e02ac14783691c322c5c36682e3163609ac58085fd1c4d0b8e58881b90bde2cb45908295160e17041508acf01560a3c1ba8b271c322c5c1b485f31662385c120821f05c60f1471941b983722c82174c6a50c310b8e36682e283732c4441a8add05d2001400d8025005a08ac5678b290ce62cb414a81b9160d19ce23b867283730cd4598831b162e) (ReplayFast.packedGroup 6 0x41ae01c816ea0d303140ea46038c061bda833c041003141961db80e2a0c700f47bb4457900e1f8c5938456a0c300fc28c505f807e010c289505d8aae161c82886d31b86414a82dc6d320b317ac37450578aae161c827ce8f209e3a5282ac1c70419414e37485f10a25414674a8e8f027e413e0208166a09b15c42b98392a09713b43178434a09313dc51984f4888b111400c5047893612642a2858103e928ce2ac8a32a08b17143185043807200f428940e3a05a038a820c237057d038e0718739a05a07cc0f881830e7140fe07280e9003140f60418077003140ee1698c74a0730d644cd501183fa404281bc57f08f540d61d781c7072140ce0e381f0a06314d42a2843281d7101c0758496a0030244800502f98fa2fa41828c3ca05b070c0c081eea0571b7c3f84fbd9f7a0f82798c1c31e6140a61d781f0a04f0604742483382ea20ca812c61b00da408e3aa8822a043201c739501f8386161280ec49309e93afe75f8458a00f0f64803501b83920bda803d00706be0d6448083d5203226ac0a68be8a033053c5f450178daa0bda79fc1831e7d2bde25b843b07f62bda80ac0ed03e1404e36f899aa0230ecc807c0ed03e540361d981f29e0306f478050098cba4022805c0c103a5402637f8712a00f0d7c1ac816a8ffb1ff44265005851e0ad43828728a007199438950018c5e13b42184ffb9ff6400c8008d18a0070a4414e8b8aa0030a5c5cc4ffb997e3fec65b4fff85220a7c69b4ffd853235927fdc29316e13fe609d81849fef18143018548943b248c2aa8a1c9fe33fc464e4ff587be3bda785cf0b16213fce0ba893e9fe331f41838c3c9fdf2ccc56a810d17913fb626385a69fd705344194fe9837e074a0b8c77b0f7505ae0b8801102d53f667ec8dce9fcf13a40984fe58ff61dca7f1c03b0195205e0588018887b205c21e4fe18df639b27efc64d043d3f766f78e729fb7053c7398fd9900e2c9c7844b2b965639ca7ebc6d30dd93f5626984989fa717cc3734fd181760f7423e4fcf8d1612527e6c54703e93f2e01d822a9f9301fc04580188c5b189c31685ca9f8f08dc13e480190021f641f04fc58e0e0e427e1c6530b953f0606b81da9f7f181c006823e9f7b1f6c3c6448f8cfa1bec73b848f0e3a03541d081f29f7706f40ee4fb9881615227dbc6df02aa30ba7dac65b07ba120a246c48d03b537f620380f91bf93ece2f28dd91f63171c3744faf9e123eb66f785a49f573a342d24fa98da21ba27d3c0a701953e9638387289f47150c21a4fa187fe125279cc807164e211479c4f9f8ac611627cec84d1d1a169a7cdc43b0ff53e66299854703613e5e01e83f29f2b151c0d94f938b0212027c8c1f51f1f03cc07b80189e97134c21f8f4a9bc7134c6f146418c821fea7c6c08d035d3e2e04681b69f1316742a185370e5207942c24f878a6215140da47758eea201a1fcc5f507f13e162a381b69f0705f40db448d8a4e12327c0c2af051609f410d8018891f39dc3f486fb0cfa1c64292848e9eff014413f4f7d8a8612727bdc03d07e93de6785870e9eef029c0664f7588b21f943bc4f73809a025a7b8c01502cd3dbe37d87189edb00dc018847e9ed711ec76dc0a71db53da601c80ca9ecf159c38d4f6585160e4a7b1c08b07da10ba7b0c1c703e93d7e01980969ebb005c0b34f5b8b8e1b9a7acc013012d20f636c883c9eaf110c23e4f558ffe20727a9c53503e93d462f5866a9e9f029c0684f4d82ea06f40ed4f4b8d1e12627a4c5a5037a201470781da9e8f2bd40ed4f45900e16927a1c5830e513d0640385a29e7f060400c4f3d8df61c6a79dc58109393ce676f87109e6f21243884f358be20fd2378c43f09291bae37885c30dd53cce2b2848c9e6306040a24f2f874207d2796c5191c5e0d12789c36907353ab605580d09d4f194c1474ea3808617d41154e9f8876122a703c04107e937ee21f84969bd3028400587b2960f117c2c24af78cfa122a429c1470a29211e01980370a25210632d8712907f129432e845509161fa43f0483b8ab63c4a419c58f1d4d20c62c78ea2905b1654583477f8b1e1dfa321c3030c8520ae2ce8dfa89b3136474f48278b1e3ab2412c24d15ed206612a8e06901f156c6f441df8b2a077a246c5910919142627d85088b4f163c2d3471b8b261c6a0edc59503b507862ca81e08e3b164c38e47198b261c62247c591091d122e2c8848a8ffb203c3fe477b901e1dea3a9c83b0ea51ffe42087fe902b210441947d390821f4a3c4c8410f111f9641887e48f3f20c43cf476190621d823efc8470fbd1f8e42387e28ff7214c3fd47b790a61eda3e0c7c11059200e3e088248fdf1f043f747db8f821f6a3f6c8030fd91d6e401875a8eab200c3aa47bf90561efa3dac82b0f691d9e41587668b7b20fc2de400b907e002a409c83f104d1d6641f87588b7b204c2de4801903216f23ffc8150b7915a640085688ffb1ffc2b447fb8ff615a23efc7fd0ad110f63ef843c8b43163c2d04f2b8bca1ba20eec59503b93ca62aa85a38b1e168a288c5590b161442793c17d03dd3aa62cb8ea88f5700b43d54e098be6382271cc3231c711b5e27f86d6828b14040a245b38b2e16ca28cc4fd0a31144e27e85128a2f13f428b44978b32125a24cc599093112562cc84948937166424d449d8b321272394c59b0e5107ce2ce81f283db))) (q (q (ReplayFast.packedGroup 6 0x42a2877c5e50d95421e0199086a17b193485b4ffd861e42f27b1c2911ff939a62ac8f62944f06f473445f18be2289a840c17d2101426e055909a89b3166c26c50df82fa437a514c5571451394e19c8e52a1d30bb474b4fd982aa3f6242bc6fb074e215a222c49b0932101c22250df83f23a12594c4fd16514356254908b87f6122a7bcc5450a6a18bc35f843480a7014c20c840a907f10ec41f4dbd9b2636cc1868ce29b77023431a4bfd8aae161c747419983321522576cdbb1ade1a846de4aa397e630ac17f8bfc904b2bb45518825195e09645814eafa06237d2740c3a90e36374e29481dc957b0e142c24ab7956634ac14f8d1695670a4414c8d5690171f944054ab1811e2a9e2b0842e954b2e5c5d6829517112a8e5768b131986091c67e4a739e5237bc7574a6b853e353a52bcf790a1128a62c38512944f143c1fb49678aa23a02327c6010c9e172a4b0c2d30cbe1aca336c6bb0e6515d61a285eb06761b4c373453d946243ec055910d0a7a28a48748a2b07b643c487782af046e397c2ba857707220bb4175864d21be445229ed0e921f644345188a2b14520f6c51382fd0cda14f44b3866f14d6443487d85990b2e1124238847715662a8c2f0802f04321e2c3ec8dd307c212ac4c4453da1d2289c88690fb146228ac51483db0cda1934055853d0a5e1b043628aa5154e295c23b842d12c22a8a52bc6710bd639941a2466da1f64434518864d0cda1b043628ab314e62adc29e852f085a2584558466da21a28c432690fb0b32166c4b38a57157a435434c8ab70b7e1abc3368471156529ce2f6910492c3103c4b04a57a21a43ec2cc859712ce1a9c559812b211528c654f8a73151928ae1d68e5e945343a41ec8a5e944f43a45138a67146228aa513d11921d228a41ec8a4f144e295a88cd0e9223228c61ec8a30a1bf15dc2ba803121be0b140558019051e0bac1c8511994ee42ea88bc5e50c6d2b6601e85ed15b14456142827d0c0e08dc2e580190bca00e41a24ac180ee3f1a342c6890d0a172a526ca4d15821414558511386420e42888c0510129441623b8670944f09645134a319462295a51bca372209443e09480ca94e70a44539510d95762a7c14f8a72a21700ec842510984e61b2252aca4f14ae0a4452a51078bd243fe01d822685cf1b341734aad8bd22ab287dca3d14e60a7454f4aad84f62a6e01a822695071b2453bc27521fd29be03687550f15298e2e2866c946f298c51b825914ed298e12d90fa94a3182c11f4a318482293c121825b14a243fc5314a2f8d822c6a514ca31145229ac12e8a2e9453098c12b8a2894632a6c5378259146129fe215809894fb29fc54d8a7d04a62a9a53fca8314fe093c5564a8384960994541423d847a0062882ca6b145e098455351038c0e08fa880c051009a0b0a4e0c93b13820ea44d94a6794ce2a6c535824514f9299e8808a6704ae29fa880c24b048629ba87fc60721fb014411f50fb84ce28a2515ca2b14fa28bc1238a6a945728ac121824d145128ae515825914cd43e687c90fb14ce096c54150fb849e090c53b50f994d62a9c1248a7c954b1b1455250f7808e01b2878c0b121e143d6080804700d543ce2b5852f06420c8c74a50f18b321674156827d024242fa877c27f21aa0b1a71bce3721b543b611c827ea1d70e9c1d28938a1d3166c2cb8736a1cf1fe40da50e58092434a871c0490469437e2cc859d014e437a870c7450461437e08d90bea1bb1a942fb861aa1b7012c86950d9809608ba86bc745045d435630085990b36191c35b8698a1a717fc11a50d1814e03f2867c04b086d43360de81ce931712c4263898aa19715342d150c99dd2169a863c7530f49431611a90c38c3643064018798a17f013407e50bba1762ab454d825b14dd42f61858ce4a17742ec553825f14d542ee12b826514ed42e619e850f067542de2f78670a16b108471750b38fb61d5a80ac3b3202942c62af82051d5140560fe9014a15f080c1ed46878d0e27dc2548a0aa15b0c2c1808cbaa15742ac1858301199d42ae66b83051b0527ce25d89f2a153129425589f493e712bc26089f28d0f128c25a89fc880b1a1c2028494a14f162c21f84d30cd20fbc23d4425884a179c01b83f6a14b04f40578018a147154c2d150a18ab602040b081b0a13f2e6465f82a31ac936666cd8d530d56366284ecca518ee1aac651509b807603426c2c11d057d2be6206863095db2be412d824f04ce2bb257ccd8504c2092457c4d859b0a2bba84ccd3519c20a446b1509799c22edc14e8d62a12b00cc04d5093868a04fc17d507ba12641ec5c5829916e141ee14d907aa1272ee467182971a6d4246007801702d1423e006801502d14236124824f197d422e23884f4a11307342c25087833e025266dcd5d19b60a7c6d050858bde089a5a4c02b005e009c5a450838ec62042840c1f903dd41fe2f98224a0fb031405f8896a0f70a8c65b5079a00e0d9283bc0bf10e141d614882950526332c6c18e3f174541ce6e48f689e8306fc7084ced964e3d025bccb7919da0a8466450719c36194c1c78584a0df021c03d80189b0b09546544cd19fba3aba612c01702dd307e6e4904301952fce60f8c2519a20c3c5f94c25861a0c2c6124c1f9b0a307c1888cca9a2b34545b682911729345614b8293197532ce5c38d15053a32ca836c5ef0449) (ReplayFast.packedGroup 6 0x446a877c6bb21dd307e27e8c1e93fb131c26189fca2a7482423e4e8189862812291d1530b4907060e08e771c1e1c0474041e183be07842b385228a4f12c42d385271009497e36386c108fd49760c28fb8a4b70eec7d2485190a21f0a92cc5f30ddd495e1508b70a3971b7c8e552558bd23712929c23905053a96752818ea4a3193433551d99ca247641154bd58df61c4a59ccb39021a2f52927c88500ca25fa926c50109fe0bda078c69701e102e614580b8a2bf10fc8af514186b24502799d03f0261149e3f48e0f01ae07840ef85271e65492e89686c89fab0d747ea46098c121bda7cfd103058d18a625d8f9e8c4718a431152498ac240c40da46238c46172a923c66508b1392e22180b88d171a2c7254fd39fa60cea922c48308fe10fc27b52439b6634e414a8d68a48313fc376523f80fa37da078c0f109aa126621f84988faf169459887128ecf1d9c3eb523d8a0213fc17d523b8dfe48e632f87129fab024c6fb4e4b887e3f52269c4fd0b3210fc26984051c953b462cc8ed0891b12c406b87e91c1e159c2b1848ca2b30fc42894de38b3210fc26984051bc619a43338eb281eb03d48ac52378c360f8491ac7d310391ad632f82d30d6948ce34b9231887e133c7d050a78b3210147594e4ba14e392a759c5cb0e163aca7e7c43f09a63f3a7d6cfad2199478e1ae91e29d6314ec0bf8eb0a45f08b433a82c2a45b3fdc3194f858a663e127b2c73d1eca0062915c14f0a1148a60a78f08a44f372406845f1808217c2912c2a318e9488e3e087989e6b144c79a8e94a44300fc111521f8f8a0f2a6b6c1591ad948762b0816100893b167628e949b3b0e9c6ce521b8db2135a90cc24d21c9485e075873ca41f1b649078514a42b039409a521380ae08fa908c5ed0bd63a3a907c1471e11483601c8168a41746842f191faa41317b4335519b8a8614cc317919aa40f28cc1988510a40b19948dc92039d9a1c4a6fdc4d51bf548060c58f08a3ff1b6428b51fd9fba3fa28fdc5c50cd547e60468136871f19341c751f785160b128fad03f025d47ce32d8aa505360a8468b51f189c60f9c23e51ef810604ba8f6c04d003147ae2748136a3d31b9c1a04ef587923bd40e951e7804208628f2c3c30e6d35b60e48d6ca3c7021c0af81ae9f2f11ac7cb51e189ce28d28efc4e908fd4776170874982721d228edc6e523b30fbc28c51d78dc61b5a8eac58909ca16ca3d7c2c9059e0b4444147498e921eba8e9c2cf0791474659391cf817e074a8e6c3c30e69472e32f8714a34b11548d2870ea3930b441e5404587da211c821905f00893a1e74381dca38f074c89cc7790efa1f944279138a38b0f9c2ac8e1700f210ba414c6ff10521c428e1c4d10b6547062af85b2a37f0fbc5fe51bd8b96199c32cc441051a19628ddc6eb0afe15c47d483ef0bd611ea248c4910a91395e2898e571d2946e606281d2a36f0f0c39d51b5905e212a8d9c59f0e6d46c61e191229eeb03047ba900aa35f053c47651ad873e32728d5c6b91f493e0638383bb1f4a3e041c951a98b0a1c1c7028393088f195c2234e4b8e16161222dd1a508b5135e2ab8e4a87ff15741ff84d7085d469e25f80c30cc211628d2c3dd0db22ff28d1c62f0d9146862f18630a33f2064024878e9d9f3b3c394519d8812184286bd0d70e9d466e0488434832705d403481929f6316fc7d8519999a636041828c26a32f183411f4a638b7e298a8cacff70c61464e32f8ca0a32318c413f518f80860fe28c6c5c10b8a18ca8c5c03f1c79424e849833ca31317042e1870ca30f04fc17c51858d9e1ba42df86f6a307198416980c3173d274e142862d230126d64da83a913a54606142827d0c0e37628bfc3db07621cca8bec13f062e0bda8bdc13f0721366e32e8d9aa2f317bc11451778da21c328bac5c10b921ba2450c8a1075222428b9c04d012945c65758c8ca2df17042e486e692e31bfc37d897095d72fac0c58aeaa2db0bfc611516b85a622728b4c52f0b091c162cd8e1b01561614382828ea2cf17ac2f68518a2cb0b346b54403880610d2066c0ab0199458e2f98228a2c317ac373515f880e12728aec59907fe2ca28adc0b1058d456607c8018a2af17d47e55155896a12f442f4f7f9efe0a128a9cb311cfd45463758c2aa29f1edc1b84f7f9efe025a8a6c35907b53d5637e8f54a29719940618458a29317cc3745147893212741ff84f89c0b166c3838e0507253cb674a85591e59451625a88b28117022c10d827ca287184c2185141843a0d1289fc847036136761d189b8928b43ac6ce894490533b5c1e447ff8ffe20a2898d131190944f616783ca9aeb31e42d88d74a27731d42d88d70a2733e7c3894d9b9b36323289bd133193144d632e8714a26716c46d64d9b8b62366a898c5b11b1d3c962ad815b1e4944be58d85e314c535b6175912a9a37346c15082931a7d346e6b6829b1a3544b62e085c50c6d44ae0bd81449f2b14cc7ca51298d7e0b12893cd5f1ad2141460b4d9d87463672892c04d00620262891c3bb1d9e3e92890c4bf09761294460407382c6447a038c071000201ca88fc35d1f1944761a2833b0da60bea88dc17f00fa06c288cc3b9206544560f981f10a6a15cc2d9510581e21a5c24d50f189ba16cc2988535092e16040f64d9d874a25026cccd9d1b31401605890048d0f27cc34350a9895e)) (q (ReplayFast.packedGroup 6 0x30dc2f7866f0ce21a6c3238c77264a31e40518e2f1c3a010c1fc840d0c5e090471e850318e60bf418d85d10bee31a430d86cd0f3b207440a86e0814731b414b8c370bde20d45f1866f0ce24c9463c864718ee18f42e28c6f0a0a028c05f889a814731e46378297186e31b42f7883517c6009405185170ab21e7471e831b064e31a463586430f56113c3628c708f3b17742f7883517c600d4571879d06360c9c10d8c6918d618dc3218c730826384a3cec03515c617742f7883517c641b41ce824106d20a243ce863f0faa43947098c4b082609bc6395325866a45d2990d321264717243385321866a1ba298fc0c30f554c7698b80cf26294c6e19a8e50a6330fe462e5317a62e0a8414d8c54a62f318c1498c74a62b2d545b1829516a53b9e06b81bd017e0b3c08b8ee70ebd4c4e70e8516a19306fc05f90c8848f312c61b824715c54c462ac809ca0c3010c830530f842608440be8f60a61b0234097514b8876452a985c11d0589420e05f9082a613053c77b4eef874e3bba0bbc04702ee063a983c0ed01c6410c423812e9e1b3c34389445b8ef21df43f2884f0e261c542b1845aa60b46e42b390029e6f071c2c2434b8fe6159c79b418d829a0d2c98281d70eee2c9c3b787c5031a044c1e553058222043c3e3c3cb0f8e0632981c84d0ef6473a980c16500894bfe05f81d6a5fb06f48e752fb837a402a97cc14703ad073e0a781ce9fcb164c27d81bf1dfe1c047f24857837a215a97bcecd16214bd67078fbaa5e71dcc5938e77100e1c6c28f85a4a5e305f41dc8f608a5306f41d381d30ee6383c73b8fbb0a523cf2977c08703694bb62cf8732a5d706fc8e752e985f60d02841c2cf2106169a973c2cf1de94b9604681b4a3e303b488c51c5a5ca16042b984e3146647c490e813d24d2031c8e28ed2a5cb16042b984e307d2032423e52e387d20214217506388d6418a970c5f3071a0c8c71d4f6782fa3d9a916c5e9245949962e99264a5bf08d48608618a5bb162c1f3847aa5b70efc07d87290afe160c24e854503e94b661ae8df5812637d296bcf8f056240b296ace1d1d1d4b4e70d864d01a60a3a968c2850506086c11b8f64a59f13d428884f687470e8c4db497585fe362a3d7c7af259e25d41698878a59f0b2c16688aaa59b24dc36f894ea5972d540808ae2a593185463952c7a58e30da658c29b196147ee2df91faa58f315414b8b54a3cf45bc7a84fff8bbe479a50fc9af0dbe287a7b1c4710cdd3ac60bd8eb0996f32dc7ff8f631a3132de65f8ce3052a32da962c01105f54b0e1d782fa9e2b3c5461352c1a5820c0c1868ccca583334c1838d809e2b3c546ca52bf83ee3ad295ec7b5104140a600f85d1082614141f192350c393afe10090289d3f03045ea884d0ef61f9c75f47198fd239dc74f85258a4a1c628e1c58923854aee1ec8c6c96632cc42d14b2b829a2caa95cc6ff1bbd20c641883c89f57147c7d54f6783f6157c93390a503dd1dfe3e188310efe39dc28f8f6680fb05fc03e8df49f9b3f3439452b781563f8a95ac6690b953cd64238f349f37128c2d18f9b100920360f7880d03e94ace1d6828ea563459c28c8e9508ee15647bd52af97d232741878c84a55b179c1fb52ab889a10441f052a9871238ca3a1c5051c261d0c37052a799220dac62d52a5907208fc02d85489c6f38dc10c52a3987a31b41218c4e9b1336245fb8ce5061233326c4cd8918420c1c6174d8986220c146c452a1820a2d5294fc013001e025294ec6cd05c94a6e2ef83110056086294cc5d504314a5e1228218a52b080c77152938ac2385c00c807d085d4a460e181eca1e3137487840e782fe07dc07381eca43b023c2b0858b07ce28cc271921d085e056c70b80c71ead1d9e0ab876707c94a3e1928dc291671abc20a88b2a237003400a816f2235433609e81cc9e8f3eb429081bd1e8e4332946c8070b4d3ade101808f1d6d49ce9359083a106045a596cb2d09ad49c69389272a1c71d143b890e30b760b92945c5d3082601c485983e0a14b06dc0d9804d00664292114c0350bd208a2944cf8d011a20d413e52878a0213f40b7500d82fa07e4806513f8ab6058489f5285819204da676c0c119da3fa2941c047003a040403652818ba6206493fc3e10fa61e4293ec1a90129495e25885a6a13f427c92b51a9877a071c383859b2351456e8ad828ea2270ccc88940458ab2011293dc24b046149e632a828ea4ef362467282ff1b2927f625889fc9d0f085c61e48518df60e9c0de8e87079214a44285163964e21148b1521b8ee6210c8b1ce8b1cfe051c90d50538ab6162c829851497f31934324839296e70cbc8b14b4996922fe459e802d16e52fe6012802917f149d665e8cd5049e32aa939cc37187609946214bf597ea0c2466c509fa4e6427c14e8bb8a4e70a8c14f8b98a4af338c92b909ea4e349c412d8257191549c6639825f18d549be6238bdf0a0a30fa936c3c31b9949ae25e85a69f3716447cd5269827a059a920c4fd248143c607790f103fe15bc2b984970a8a07b2933c17d03f607ca724c011001e0ddc724526588260f82931c54f1cd93f4e7e9833ea4c3033c5b1482d829e20b20f0c3a703c1457e07c915e83c339dc70781e0a413201c83cc8452475367683c8362928b36744a250f183fe43c28cdc4ed23353fd62a78ff4a24b046c892511b8ac2) (ReplayFast.packedGroup 6 0x237c1ee848505360a549938233081a104c207895d0f3a30dc19389ef05be088c01a8ac493df09dc571495d986e00fc729833316aa2b8c6388129019e032c2378013002e025c0b781a71d1d208e2ad8e8e8f3b121414a8be3090a0a549938c370466103c20985d9090a0a6c14a865b0f3a4c6463c8b5515c631c416f8129048209b498e8c4b089217f43d587d91046197c30c479d91be121414a833518f2121414a8c6b11be0c6c3ce495b8c864c941f2479d8a0a00b4119840f08261764242829b052a196c5aa8ae318e231a40948643263a11241f2423391be121414d8295264e08cc61b8b5500760b7c98d82fd066631e43ce8be28ed709543ed4233890a4c9c3b580230482176414d8295186e2b8c136895b189617f44f782328ed7121414a932712ba17f461b8c4b04d609b4635876b15c52b862e18dc292bb090446f85d9090a0a6c14a932712ba30dc5aa895b00762b8c98d8c79205218745f1881d06664cca4aec24112ba17641198ae1103a208c3e9875507c211241208485052a4c9c61b8c4b014609b407f90f715c52b8612085d90c3925762ec87911bba1e624adcc3716aa2f2401a932a91bf121414a8c6c8fb717f420980230bb24a0440c866121851e7601685d918ae1d0c3ec865f0b76208c30b476b8bb2008c134876b0cca0f823b5c7d91046197c30f448598b61e7462c848518ba17643b59327186a196c193931911be09dc13c8ae1262e315463087db262a499499648df98ce0c9c11182df044a0034008803f006a2d4c2df85c30bd22f84570845318c2141499888df04aa08fc62448df92b614444ae479d890a31742ec876b081a4c9c61a865b068e384c3ce8c6718b62f1c1118225007e00d42f48be115c23abc630830f04d2062c46f479da63217cc5e3822700761e72709ce1318b5499640e8be100764cca709d327186a121462e85d90ed610345e382410cb64c5c62a931500764c6c6338fcb0bd23184355861f103a1f4c62b8be124ca2b840488093263a14440b54c57805a384a5e3cbc7066600b45f044858ed610349938c350bea010c70e822b04820bf499a8c5926422b84556826d18c2315462485cf0d5617f430d8c5b10364c6c18d87450ee2319c62b86cd09094c8699a932118b14cd69938c35008617d4115832718b54c869938c35008617d470e82410ed6103432d9335189209bc98b8c5518c24c543558c5b0c3e20d44118be10eaa007c0c59320a66b4c9c61a80430bea08ac17e8e1d04821dac2068049266a2f8400f818b00de1d3c8718c570636316a871c13921c54cd69938c350bea20d462d53338fa649925e3c333066a2f846338bc71c254cc618482f718ad4ca62c59060978f0cd4633831b064e315c3218c588ed72f1c5709327186a196c98b8c55262a00ec62d876b220e38741118c6118ba0ccc193841304ce2f8462c81af0316238a3b5d327186a196c98b93150076315462d931b18ce175c5e38ae104821dac41a83330bd217d46308c5d08261aac93287d91046187a932c02308260f8c9328503089205bc00b8e648ed74c9c61a865b262e4c5401d8c5b2636319c2eb8bc715c22f8400f87db18ba38bc71584750a06476417e831b064e315c62c81390d9a062c0ab876b0e971d2c37047db803e09049938c350cb64c5c98a803b18aa316c98d8c670bae4ca43ec87db10461d5c9968c590316190c9908c5708260c6c630932f8bd23f2a996c24104d609e46248c610bfa104c355861aa6534c9c61a865b262e4c5401d8c5b2636319c33287aa978f4c9c61a865b006a2ab463085cf262e315498a86ab18b64ca4120826d189217f430c881b0e8a08cc5e3932b82363e9a994c0352636319c98b9315155a318470e822318ba0bf418d8333064e315c5f08c590d9a00b432187430f56103c2248c5f02524c72993c29f0532315204ac04f033a0252862c2490bfa012c86252df8bfa012c96f53258892033a173c13905cd4c860378071008e03fc7d38bc6a63317cc7e590c1a62e4c526eec7d310060f84330861a8f3b1e745ad4c6598b60a5c61e4b658b921bba4f7d0c10c3926a63a288189183031405f88608f3b326414d8c5a8d87033c05187d50ffe1e7401a86c305262b8408680c511791b0e06780a30ffe1f5498e85ef0d864c845b34815a2ea19c2361c0cf01461ffc3ea879d006a2b140218b5d263a17bc41a8b3b16a61b6428286c320da205444d82cf05a6044c5af86c513de26a4803830f16b1205636c85ef002241842b88573073e0e7433885c9102a0bdc5ab481585ba0eb41ca47ff8ffe2d4c1488b4e8fff0a741498c348fab2d6c1498c5a8f3b4c742f78227048238f417e80cf26360c6c3ea8b6716ae2d4c36686c31c5e0fe420685030cde1a6c3178b610ba21e7430f46c396ce0c6c5ab86cd0bde20d459d832716b22d7401685dd0c861eac7098671081a2d9c5ae85dd1676141431e86470c962d9440a8a290a2e14c433786c3092a2d7c25c84a1096a2302361c69b09e61b0c2438b611bba17dc3ff4815913612e45af86c50cdd1f5698e8e3d0bde20d498d822701460a4c6338be1216e191c63287d50a06141498c47d5864e028c1498c590636315c98e85ef106a2f8463382fd0d9a19bc3ea8e2f18ba190c06287aa8fab1a6c120840d0c5e31842e885f70f3a186a051c0cf263a31545aa829718da)))) (q (q (q (ReplayFast.packedGroup 6 0x3e2a01bc037076625668168417003203dc39c403792b202241208e1b001e0a3c2e085c50c9a120c2408f171c3a00dc41286c70c69256604482411c3602ac72e8e5f0b8217141d9905f019600f4018803b08f620943638632922316742c2853b03dd23ee3268e588fbb17045b244f38946230a20bc00f01621ce21f4c22504461704007828e81130224045c2fd073902261d9896d01f603b4058902d01ee006414785c10c9a02242e284f32072022a1a0c21b0681022e1ce821b04fe184c13e80370062018404591e307d21b1c92f8417122223ea20bc959138e39cc40487dd141a105c4fc4959818a2d7c5b1844d16b9244648888c116e924468aa8865097224423edcb45169a0c0c5a144f3873a0d6439883e98436022c8c8408992da02c4147864d076640b407b8019056a022481685c50b820f54398898b0c661f6a061c6cd0e8502264b680b1051e19342e285c1076640b407b801901da03ec15a8e1b01120f54279872d13161f6c363863712b2030c1f4898510ef00ec92f40c392e2030c43b887d12d706fc90240c3818625aa4c2c5c9205a4b744c1d16f25d125ae4b5898326422612061c4490186199493048e9894e452a3edc8e90fb5262e2e485c105fa0be411291750d051f6e6518ca50fb631da474c3d5078623a44c58c4b18d617fc11887950f6a0d4a4c5c29f05421f6c621803b16c11f6e150829f131630cc5a7803d00622b7c3ed8c3e9317010c01a803b16ba2d443ed8ac491d3006c6288c75191a32842ff927b0f221e543c487b525320d44622803522e113ce058828f0c9a17142e080ed01f60ad431984f30d43427447486a10d4a3282474cc750d3a31ca279c883131a262c474408992da02c4147864d0b8a17041d9902d01ee006407d927901da0ad470d817d21022fcc2b98bc10a661ca404483d5035e00c401b848309e61b243994bf382fa022431b4bc187aa06ca044c561011206c25bacb9b16ea0a7c5e0496d876616740f885730afa160c83882c691d326344748bf312d93c5e1f48482984f0c1497d49998b863c5a47ec8fd133236740b5814d184d3f3634b92da8e3f0efc34b80fb25b61c7c7e65209a41239ca79dc69702fa0efc07d92db03ea150c79d511583fe139c88a4e6d8a9a39b299fc16f003205fc41d52e586ba4b9299ec0bf022d0ce674783390a254cee19083230a314ce629a880ca66f0ef40e391230a8e203299ac4b12105237e1af88dea6670bdc76441df837a077a998c08f1bed2bbe132825f15dd4c3e3f2884b200544669879118a65b19ac84f532b8a0a30b275fc1c71d7d4c9e0a386d926394c961db9080a01f07dc0be900ea64312c48644fdd9fba3bfa98ece8b0efa213c73f500f877e403a3fec6ff0b2210ec3fe5319877e03b41624ee989de07fc51a4bf59452394c5fe4bf3837e3ca405f8ee88d071a0c5f98303060e2fd298ac23f057d49de9609276a5f70c2c63d52958766420274fc2c91a9d33662ad85129547156c74f468397e62a8c180830519b108a613d82288d032c9c97d44178aa6105a2dcc6810b721a0a947c12b019d22fe06280bf117d315e01f8333044520fe2e8841318ad0fee1fd83df107d3ce6739814d1e712dce13b8b72a4cb131c8644e2b8b2210ec3fd8e2aa2af040c5624b89972e2dbc1488b889d97058c76550f78b4a147c79e50c3955a2b9285ad0ab1851419e1d9860b83fa167407691f1202a404482f857d038a14d42a392a50b8a182c14782c4a0bf07f407691f1202a0afc16381c51d4d40a60ff91f0a03f10d421883e91c2d3d2e07d8f4a9f1709146aa4b178e022c5a75dc58108f52d4e5a9926a8eeb03043ba926a9d3f058c28b4e9982fa07dc7504e458b4a14847374e2b8fc211623fec7fd2011384e78884eb1dc537760be80ed03d9318632e84bf1d3d3176247884298ab03ec88c4b17962e1c72624c0391d3205a261ad05f1ca12bd60de896683bb06f47848af503b92f1e280901e96a737bc8054b2f8da64a3a578c33520fd27be5868afd04862bc203ec08f1d8601f40d7817b20cd1db63b68eba91bf080c7c548379a0e096c67b48218a9e14223b3c4e3090105b6019816c8ecb01041f944d38b16134a370c4ed25291ade0be900d227e3e3a30cc5c70c6d185e83f9061044512162f186b70cd50fe6181929c86af174c20786a307c248d430b406fa64e121414a806f186d08ce3a9806a82af00f472240a38bce3dea037c233090a0a5463788df0ece121414d82950bea010c70e883504564c6c12082fd06362d546358c7917c631a42eb86cd0272028c638835718e609ec1378ae31896062c00f90e300921d3c3b2806f02ae10342818e2a86af04e436685d704821aa41ab8ae304da312c2fe861905ca389440e4357882a062c30f881b10421dc43da82e706ae0da459740a3808617d411582fd1c3a09042358e2f07f242d4051840d0a062b8c07f86e1031601c43aa88368ecf08cc242829b052a4c9c3b38c6c92bb11ac067479d835a465a3b3cc37064e31bc8ab8b548467121414d8295264e237c1198767186e0c9c5aa932f18e51d9e2428295264e30dc1198485052a31cc3ce88df090a0a6c14a865b262a17a441a80230bb200ec7e5931b05fa0c6c6358be318f231a40c58505027219943b3479d8466121414a879d15c62ab4639479da64e121414a8c368467) (ReplayFast.packedGroup 6 0xccc18d8a47150e141401686cd11361d0c094840f152109160048a69004e00d454284fd1c5a17d42108a91048a2fcc1138a3f0122042c44f424589fa00245348e2d004e108454885f5006a2a1451c8111044e024444f4027801229a4545831315120c9c013802b84f2399a013ca93048a00245348a8b06262a2419385370a5a3a8c219842f0056462c54c8027148d10be51c85b51509009e516800914d22a2c1898a89064e3a8c5478413150a099c27e8505107e25e43e8826b004d09165428a2d04ce00245348a8b06262a24193803b048a0b7c71f844f04564c6c751826b152a291c2e68a99151e29ec355883f0bfa48d430d4313945a2a2c0048a690a7614b41a385bb148e06d40c5842f152610d42ef8a3900760c4c122931b11de0c3c54c45df886a00245348ea3150a28b40868435085e2a4c0048a6915160d1c2dd8a47031614b429d81b504c614dc54784331626104c22988ef152a0c3c4fa8a98886b10bc516800914d22a2c1a385bb148e062c296853b036a2a1427e8537066a2a644918505151e463c7168313086a28e423485b585422a52217ca2d001229a454583470b76291c0c5852d0a7606d4542826309fa10bc51c85b504de239c2ef83351532141470e8a8e8bbf00247338a688b7713f4280803f066605ba2daca7b00920074542810d04c6062c035874f0b6a4934543830121c516d654282631516002453482fd0636438c543442f801229a42f48a2d150a098c545803b220e08ac41a826f05fa0c6c5238a7b150e007c0c590e300921d3c3d9806b059e0d421e9c74524310cae0909172862713f429b852d086610d4235918e85cf1e2c3ec87aa84eb179c217424589fa2a5a0b6c4fd0a020ca40d2816c8487104c58a402b865627d2013c9a914f500260048a8909fa2a2c0138a9906561baa013ca85053a0a7c51c8a9504862a2c01580091512009c1e98a5280570bf4188844f148d009e01385df1516002454482190f0e1dc41cf831306522a1c0158a468487096c1218259152629ec53b8a2c80573c4c173402789fa00bc0138a8f15b228e2004ca53150a095c2dd800914f613f412285b500a210940188127148e00ac14f80cf152a11242388ad915222a3c2f082190f161f641f0840d081e026413a8a928b6b091454282570b7616d45164a97881a104c20a8a8f1f2e2a422dac02109fa0a7c54a8ad90b6a2a3c54885e1082208643c587d90eaa0f842ed8449147e047406745db808e041c03645b588e24a3a227c039250d10de27e87ab0a0a113c44d812d1521109627e850100662dda004c4fd001217842ed8a8f152a2b64122ca39053a2a12004c0090f221e242dd9297003600840158a2d148e2e2452940098b76091427e80090ee21e1c54b8437046a2a4c2da9297005e0084547842514592a5e12284fd0002012494b9299145a17845498425151d16ee17e82ff249a2a1a004c24504622a2c12285bb152e2a1c1728009045d2a5e2fe8a931c8e2a5c12284ff0a020bdc18e831f148e2a64242929b152a1e2c3ec822f09fa012c0248a3f145a10945f98a8f1472114c3d54bf3806214045e0c0a723d92e2627e850116ef067c0b4467f8a5a45a22ffc5ff21b6488c33f4b758096122486d8b738f2e1d6c06e4b698822113c43e862f11592d966b28b9905363462552d1f3154a0a4c6954b61a3e6355a4fbc9f7053a0a841498cb893ef27dc5bb8291172127de14a829f16d125d6186897493eb17ac92044c38986131c4fb48b193ea12fc25d88b093eb22b426389f4957b3c547fe8bf7061a30ba1c3c38715792d4609f8168969f2e245a78cbd052632d25a7c29d052e345a3ffc7ff258d2d360e38fc4968b0b4c99e4b4388260f8a3bfc3a70efd22ce08988b2963b07f48324b1580464a02589c02325152c3625e8cec9617007487a4b0584064c32581c551261117662ec92aa87cb17841f242e786120b9a242c64709092bfe08f906295fb15449154afb8636392256dc6cf1e552b1601a8b72888f02dc2234a0d8b1647624f7c1cb1c09271e048904a931b01dc763498b866600fc0b343e5805e0f924c2c4bd24e525c64b885650ac6480c8054971818211647ba87e50ace21de4258712900300c47d345dd806202ac8874247807e0cb411140c3853e0a845a7408b848e022c2ee8c328117093412589ee8113162c8ac403787aa00dc1d9905e806f022c0448037079a105c147864d019e030c6198c4b0bbb095c62640c3818630dc1258c3a8187090c1228d5705462e5a045c0370116022412083e90766417c20b8959051e006c01a82210c9a194c4b6863d0b8a0c6c1208e1d15e2262c363912d081a030c067831b0482387457885dd12e2261436688771aa6355c5cb8d591aa2175c22885ff100121de1288ae2806f022401b858b073a0ecc816841712b20a3c2e085c50b920bec8f48043006a25b443b898b9cc225b24c2cd5b04a22c524b8cd4704a22c2a2eec24b049a430a061c9710bba098c6848c011a06341468585d7018517765828aff15f6177456d497199f62ffc67a8d010bbb1774061496d92da25c46f0826504c62c0a4b8c96d15fa33dc1338d0692db25b44b8824d049e2c724b8c96d161a09546aa496d8496094c1288b12906f20dc4b692750496094c661483792e220dc12b825f19f925c66558ca904ca32ba4b6c2430492)) (q (ReplayFast.packedGroup 6 0x1bc6464caf9f1e1ce2559cab31979182e30580ed23dd318e01c803b0d0531161118c5716ed117625b83df08b9302605d80c293ef01bc60489f718e9305601880d0981301bc63149f785223112061c9f70186311414e8b6293ef30dc9128b54852f27dc14b4c078526304c60e830318292e4e01a826d04452e165c28c091a5a0c246904b85970a30441808d24970b0c3c1818c0696c3347c5c982a11a892d2e5a582930536306a5a5cb41052a2d2a57dccaf15f608aa552caa516c12dae61a8e8e85330ea44164297852e0a641518cb085332dac14c8b84996b2adc65a4d038022050c71a4cb5996a0a5466b4bfb99420a545fd4d01853e42ac8b690b499fb0a7c5d382ff175933ee3068ff7106d33de67b8cfb182a0c146a34cfb86160bfc6094cf7997a42b45f84cf5802e00440654ced83821dca612c00f184933560558e6494db0c0c5364cc98066059a661c2a119ad32e61888c1505223022657c5c10b86393241ac5e9106932ae2f98fca995309bc7334ca5806a088a651c29918352ace5598d169943303c602829f17dd324681c8284990f044c0838b3898ff16fc7ad4c778d321a82626c3d718e930fe197907e8deb0ec431986cb0dea3e92619c5e90c651a4e34986f524b530060b181ae97ff0e3480b839297e721343bd81d69713310464482ff18fd2dde1018081035d2d460bf923e8daf0bb436b4b4d969a09741318cc2969b355412c8cd48a6f214429b85290f022114598c2a117a914de0de8536962b05542844ad5a01212ec7ce4a9985260dc254bc203011a4a2413e85e905052a5625f865d08b12a4e1af906f035d1bf68e791d3210606ec54946418dfa19043894a9381aa3cba548c80724d52a3e10491e095171c1c1ca429793ee331468e8297173d2a2673b8e8d21ed2a1e16782c911092a161d1893e94f727444e78a738f9e373a535c9d11b9e273a534c16b16a20cf2529cf09164e39ac4e74a47947225a251fcdc91cc928e61a78900945b28b451c8d4d05fe332251cc30d060632ea516cd5b197a0c1c6a34a1d86ba4bba4f2cbfd1c0e135a4d4cdf11fe9268e1de8b4c92f327444cd890114e626da4adc95b0216044c56a495b95c604245e4492380d6183c87248fd84aa00748cf48ef8b163b423a1c0491032105400f878e8ddf17bc41a44598aca159c786845882e305c44cd86ef0e86240466889d091cf28742a68551124d05c63978170907f36341eb8c86907b155c827427584ea18e23fed2a718f91f663b9852125e91d260068f708ddf05c439681710dde1cbc4e846ef8e86266c4ea81bf0e92273c2ad86ef098212ec26389c31392487444f478789762cc480446ef8b4e1bbc40347498a9a3c3a381c6ef20411ba60078f5c82e305c44df4643a016197406091388bbf179c2f28e8e8b7720142d2457b9bde209a1b6c1bf23a105c60b8899a834304e40128749253905c61b6870707860e640b885030dbe1ba20b8c36d0e0e0f0c1cc81710c8649b40b8c5df06da1c1c1e183990e061be42b881a10b761be40b88711109a1dec2bd86e98dd61c8c6d1457b8e061c1c2b8857b028e3a2c4db41718e0e0c3c18189b71d1605c495c41a1868e06841e3857b0f861f144f287b7164e21140df836f1dba39fa321c3630b75177e1b6870707860e642ef457b8ab6395a1b6c3a10e0e0f0c1cc85830c860db42bd8f27127d15ee1e1836324da32121b6c70707860e6438182f507421d0c32185830f0e1ff43ec836324da083c6c0880d06da14d42bd86e88ffb1ff44e7815526391ff636f89ce8fb31c0c2c185710ab6395c0ad8161032e3e4449f46e99b2a1ba48a485eb0f57334c5358d928f0f190c3c381fb127d1e2e39589d48f0f1c1c1e183990e060bd43a1857106c649b46c0836d0f0e155c72b8147263a15ee2b887031cae051c38382f50af6166c36c92c11d1e413c48085f50e8204ec7448e9d047201847fb82828f0f49b41e183630dd623f436f8d948ee305cc7f547438e0e26da377c6f90ae22c9c42281d1107a1c42321c7070745177e3918c908b771c8c6c645b5a2a619ba2bcc08d050915b60df87fc8a6f0e9c21bcdd31e7910d61dc8f90885f1c041d283c71ce23eac3e544258d361cd2193c4ff09fa1b9a18dc2a115710c4e12790ce85d309fc4b442458c8e3d420b6c5f70ba20994174402789fe13f47004009801229a40138aad001229a40138035151615e427f84fd0a0215b41228a8f062628e42178a99063605b41938277148e45e42828a950906114c4d1830905ee2a1a18dc00914d22a2c013842f153210941228a8f062628e45448537086a0ccc18d8a47150e190c21b8a528a6f00245348a85062628e42f785b4886b00245348027006a08aa217c4ff09fa17cc19a86ee884b0c4c51c8027150a002453484ff09fa03fc0818a3f14a6013421a842f084a496454c442f806a09dc93e4425848a2a3c0138a53084a291c282843509fa10bc5444435804e2a2c1898a3914a610945238245151e00245348335064e0c6c54c8a89150e190c98f43139526091454785d3001229a4013803515164c6c54c8435064e0ccc18d83131512291c54380ff0a0a00b44ad4435801229a4013803515164c6c54c8245151e13f416f844f04ee291c5448505085f0c3c4d54313801229a4013803515164c6c54c8a93048a2a3c2e984fd05fa) (ReplayFast.packedGroup 6 0xffe56783bf1ece26dc39583471dae27521efc3df12910b5e16b82fd01b20f0c1ff821113a215342d28805100e20447078b270f9a14ac0a386411f2a46c454288311cf2474c16485bd10e119061a3835d150e0f2a295cf0920ee075a1ffc2d705fa03644e8854d0b4a201440388111c1e2c9c42287cd07fe2a144188e79059214ac2dec0d9030e06f47848fbb03be074c0a5815306aa05e46f4452b92861bfc7f482a10e250ffe6b68845164e0f0c89185330a8e0ffc4b4893f1f160b2478489c90796051c05c834721cd0ffe04692e50512051c76f8f0903ae02ec062903f2472252c09884e912a90b5e06c8f3b201e05f416b80d913a20efc807817d078635b40e38f611f2203540af91230a660a2454385330a9a169440887630f9a03641e58347036a018444f80bf02290b5e44f89d10a9a16944038811164e1f3497589e3055312c437e42a593a226144e4428982be28720c8c14f1dfe07440de8942831303144a540d981b2062447a815507860d8c936850302d6140c36f91508313140c06c816b07860d8c936814f02ef140c3759013185503664808a6b031205dc39580d882ef2a14416893e81b30624535893f037a16544ea8ff3029e154427d81d115ea1dcc3bb877d0db61b74707876f0fe6213c7a68191031e2c0c32081771472018401183dd01b227241ef89c307fe273406b82d700da19ec2de874e81b320b40a78551037a07443bb876f03220f143b98e0f1e9a03542ca84fb13aa1df442786410ef21e7c57a86dd06d20bf4771852b139a197c27380d9026202ec15282a905121e6c10c418994d61cac0c489d5136e3bfc37f877d109e48e22c8c58909a23c72295c14f13aa227c4e684b3017e197c4b88ee103ae272403080650eee1de44e187f3105e137c5818d210d6906260e3871f14d640a40a7855105fa140c27d89d5113e273416c84b30b22197c05f8ebd2276075c7708a3923ce1dcc3bc818900ca3f6c6ba882f0f1a1b7435a88030a553f6e4ea865f017e44ec0eb8ee123ce1de46ba879f1ffe0aa275ecebd0f8a398659388451cc129ae4808a6b1fb529ee0a7850314f626da7edc9d11fb624fa535d05f0a0626dc4808a6b1dfd417e1e19336a0570efc7e6d02d195d3ee61df8fcd01f6151c0f94be997d2324c2828c9c9eab09bc6fdc3bf058d29ae593880714d5312e1df82c492270ef40e383948fb3075c7f4814f12151ace60b8bf7053e30b2358cc4b18e60954571461d88c211bc2c245fb802a05ec7dc43578bee0d5a28ec1bd1de61f64708425d84ba32fa22ac3c920f21f121fec15520550fee254891285af0fec21d84a50cba164427d87730ef21df43f487e5105e213c24584550d661ac489a87130a3a0ff42e982d70a561b6c7aa40ef81de37ea2fcc2dd05360dca295c61d0bf217ec295504f877a446260ccbe30b623062825c4e3038e203405c85350a8a4b8c79f50258776137434b91050a863e923dcce8324b503963dc80e49daf48ec76b91c89f3b12d47ce90a28d0349ac3408806a0430d6c1cb900aa02f0d6c805c3ad215d3ff60bf81b69fef057c5bb4fc5a2720752676cced1fd13eae0de9204930b03044c24f9d9f16201a7cbc65d097e25c27c6c57f0b020e427c5c845164e4c127bec55f040e47544ea4f758e6227527b8c0ed22293d7691c91b512c13d6e1d992669dc3075c77081189e7b0f446ae4f37a60648e2797c3b307b53c9e8168f8f03e53c5e05f92e69e2b15c42bf847c9c8b1dcc5938e0f100e3912789c2b5026136ee0478dba9e1f39cc403884524762752786c0ed1c0d068640288070f6e2c9c072c845034102e606384430396039405c4ef98cce4ad2771c43f0d2e3df492d4edd89c2468a763c0ed1fce3a260638ef89ce31bec91c4e6ba53e0652730d1cf0ace48e2726c1fd22992a3e175821b1f1e10d48fb8f3e8f070b4c05f8b9e8a6f1e0c29b41a1837e4ae473f8e8b1fd23b740d048e9a61e23a23f0c73113aa1f8439789d68fc32a3c1048a3509ba127c4e689c90e3319f437d865d08761c643f08843234939262af81fb02fa06c2723c5891da138d62ce82f705e6493436a8f369c0f04d401881329c0b40f409a4e0197f641aa699cce51ad20a745de4ccf98ce311c1488c78997713f4821922696f334cc66f4b6d8d9e1bda4bacb7916da0a7c4ba4b7985fe0c0c5bc4b6d96da32ec1508cce8c33170c30c4d1584060d7c7c64cb39a2a32ca5d3cbc506122e9a6f7d10b06b238fa6f0c24f1b19374e11f8da3801a004c0684d95809217f48124d8d9c82433a6c0c5310a66184247ec41311f9356630392129aab1a141604d339a660a446b04d53987a354662d829118d934b613c9106936b353c5d582a11b250b8e17582e2927b26d449e4c1581563052690c3dd2285347e05881329a3b02ac9594d1999a6349c1488d4e973b33c41488cf896fb390433947bd8c7e1ef2118ce4104611db60de81750eda073a568cd69177a0a4c69c4ac7958e093c1268ad0958f2b1c1338b80953f2b2c5be825517392a3630382c6947b2a7c546829314792d965b28d191a3a0a4c5dc4d1d9a6e3466150829517152fee00b801101a12fc65fd8bf09a2f0c3c6234d0b85be088c01a812e996b13b47714ab3996a2aca0b7c17b02dd06660d392870331341e05580189a0b00fc14b4ccb9a8e332c14f8d829963))) (q (q (ReplayFast.packedGroup 6 0x54e07981531f1d0db68db89d106da0f0c1078701113e24047398807127e1c0e59392fc8e0324047398805100e24fc7078b27037a3d340e980d501763e2c09984e913910db638091b713a21c0c346871b050e1dc462580fb06da219c3bad32112410db6739880706da227a38dc1bf0dfe1c6c1b847718d1a4c6238dc6ff0016273c3dd87b71d1a1dec4218e730b4a169c7f48e8b1cfe1c4c2a58451028e1b6428a891a8e0706fc1b489d10016273c8db83c307422a1434689011ce6201c59388451cfe1b6416487290b064ce4381470187864cdc4db4025804a477236dc857127d1ad60be81f71ba116f628a89c88af712bc49042c98a66151c164880c8a6f03b41df81f10ae64c1a294cdfd0e7a391a284c30318d1123692b8805100e1234283cb27108a483c38844ef8db2214a22bc161011111561c6901b072510f687487b883bb3c240ee8b270a423d1221acf9713a910be2058dfe87db05940ae8cae87d7071c21a43c993960f2436c931d0a46051c2a98a3313890f2628a8511028e27142bd8e8a874b49ac3ba8b53074a201c0a3856707ba21148ff8710874b030422b926a87333a5c741436f82b605847c7434187da145a16ac6fb074a068497990f701ca2152164c57303763b12154c2c91f16487a0f0c3eb0a2d077e51993270a2106ce2c580ed01720ee47b08ddb030600644238ec682ef393c33541539da6022206cc3dd02a5002e3bc80d9001502f61d3852910a2040c29b81de801706cc05e800b02ed02f605e8779126e0dbc4a1400b80160f0c05e83990d6906ce00582a902ef02f421e850302d60f0c6e6836302ed02f63bc80bd01b30e9c0de8f1701b102f61a0893f03c2002c0fd855f01b21de41e589b7037e06cc05e8ef513aa03041e441b3801607ec0be855f05b20b544ea896923aa0d7496c89c90366270c06081470db50f2e1d289b6879347544e4434180160aa40f0c1e1068203643bc89b7037e0e9478b4341927e0d0406c8779120227240a786fb0182075c3be884f20050d062178f4b139a24041a586d9029e002c2c484e501b203fc3bc8503059e02fc28481d712d21ddc593877d0fe61f144278b0307962f541ee83470cb611fc23d8cf50882110c90680cb1fc630641a08031095a0bb4142862d138506464ea8c61139103660c880d9113e002c85881bd0ef2272437d920481b3064444f800b040a157c06c91cd09de16cc2b98ddd127d0aa6567893e832306440f0c779074e20b44804191913e10bc15489010ef207848758943029606443808773164e1df43db87c5109e0dc41e4829517a907862a8800b09de1de42c984fb01da07fc878813301761f644db89cd0ee61df40df85071fca10ec42783dd139216240f0442f81b24732154c00b205224fa0f0c6ff0e261fec32d8153887211ea005c2a9001607841b789b680172744154800b03c2054c4ce436f8e020e940aa8e8b0ee61edc6ef8b270f8a39dc38d83c70a3e0c0c7a042a98016078406c8a231362158c4f541e1801627440f085bd133507860f089d1001605f46e788110f9a201c5938e9908aa0aa40aa835583ae02fc44f42a9911a0aa44d341e193a2002c1e1899b1b9a24043b882d682f30e9c49f41539b9e201c59388050f6e15340df8701074a3fa41b882931061052e0de81bf1285002e3bc89d10a9a373c4028807164e002c0a9814b127e227c0de83a703c2074c081883082a7002c4e88dcf100e2c9c4db92eb113d052e00589d101df0f0c44f83b92232035407d93351399002e07789d10ef2373c4038b27100a383c2a682fd0a0624fc52981bd074e3bbc0f08fbb02a6052c0e988311cf202840bc800b0f660b241aa40ef93a21de46e78807164e20143db859309f603bc53d89b7037e1c041d2842f1d163fa41b8836f0ff60d1c480814701760a1c16e843903ee06bc79880ed1be61fe2077c1c713a21de46e788090ede201c59388050fd215341e18e9901da0ee4480880d1bb6053c76c81730a8a060c0eb8565031e031403089c920963b1c07789c313aa273433e90d48ef303644eb47639fb2264237ec0c511711b7642d885f0df6498a36dc9a903ad19e61cf83908cef1aec7cf456382aa29ca21ec155235d02f663082d90df6164c27d81bf074a2c5c4148ef5079219dc33c867d0db61b7405e87c3087a1fea28ec0bf17e648e21a5c96706962bf2284c34f00c61f1a22ac0fb25e10ffe6f68ff487473c2c28442d7838e0ee440640d98ac6036416b83ff0746404c28e40d98ac6055416b83ff0a061bf41ff82d707860e6422a86b501b11bf6966931d12851ad628186eb03f6404c64e43ff88aa1cac2b182d707fe06f4779877d109e1bf41ff8563037a3bcc3bb87f30ee6383c0aa86b505ae404c44f8e11104214844e192331f8227321ffc0d908aa0ffc49f46b58ac6036422a90b10e560ffc16b86b5037a3bcc3be884f0dfb404c4ea913513911ad628182d701b2115410286eb07864b348d6467ba00224ca2decfd9127d158e16b899a8a571b7c4d6445585ae404c4cd8e7513a10ffe0fd8eb485af0b5c06c81178f160ffc1688117150a11544db411785a20ffc49f81bd0a56227c8e78f371cc21de42b1875f0fca469c4e48117098a12cc4e192331399045e05f81171dce035477189cc8a57197c1ff893f037a42c481289c9139a03148dc84a52271) (ReplayFast.packedGroup 6 0x1f843c58731125619bc46080cf0f37197c5cf478d85fe2e520d0c201034221623c5c78b0aae1cc446e82011e22470c35a8fb122ea3ecc7a88c768f171cc4495477999c60bfc6c34761a5ee4bf23afc00b017e0314454472ba13e3fec9088e288e3f033c84f471d818e20ec0bd817f1d111c6e07f80bf17da2d9c38cccf520d5035e0de80d7168a47443af47118cbe2d8a380cf6316a9116e332845a8dfb42940f946f39e7a31b236dc00b137d1b5e0e0921a8d6f1b7c97b8ef28d6b08042c3883d076640b2348c6fb0dfe27aa345c00b13251a067cb89ba8cf3002c4d94659801626f2321c4bf152a3f1218fc2070abe05f494a8f5b0ae6070c07d87310b66127c18f899b139e275437d86df0e2231744e646418dbe2c42318c00b11f118b61e78d4e8bff2eac6a7829d19a5176656a89d48b770ac45b24527823a04ac161826f0d9113962b9913e89bf0a441498c3d1c7e2d6a26dc0bf0df91236067858b183d115e28a8e2e888f08e46aa44358c5a137c7e4901e885f1fdc3be92fe81df031c0774425823a3e9a1f5c5d316850f2e1a3927687930ac480243c786b63fda1dec7090dad0dbe08d8800864f17ac19342458d7209121b6c0230bb10d8e2ad8456863f07e435b431d8a823ac216ac5d521890b3e2f5881485530824709420b9fde4b2c08391568343236c7cb88d483231c2c34291bc831b072439e903f046e0b1a0a9cfb1230a10ba08cc4890bfd045e0e584431d65039e43088630e3221a205ecea317e9002e0058152813f3cfc1f5400b801602f407389c913ae26dc37d896a8017002c04f80e70e5610d44e440bd8786002c05e80e7022e0ee404f89c913ae064437d81a111d2273208bcacf038e161c27e85970e0e1c7c15485852352111c489831d063e135a08ac6e5237d039e05e800b0aae0f0c073811503f6115c8ea902b0e6904564db81df1386002c90d8e770f6e027c37f81bf01fe161c2ab890100ca04544ea872b09ca3d2c4eb89cd079612b438e83710f5219d414388472202025a08ac09f01e71bfc0df8f3681cf02f40e3809f0016155c1e18acf0772240407989d70df604544ea84e51e96273408b81dd059e02fc07387c50ebe44f45238119138628cc1f3862f02ba10b42a28f90823301942568118822f002c27283c3159e24046e68363133606341cf8d8e822b0f0c00580bd084a03ce1dc8acf038e161c2ab84fd0b2e1c1c154858503ba110c79f8f9102ba0b5205ec0f3127e027c05e89d7022e002a079c00b013e03fc1e1820b146a127c2ab893f037a03cc39589d50c8627248e18ee71399027e04f8115113d0b561758f308553417416a41158016161c2ab83c31dd207fc39a83bf260d027e04f800b0e5603ce08a800a813f027c4ea893f037a002c4e4865d01e504564eb8115127d027e005809f2162227a04fc09f0552227a04fc901001624fc04f89b685530aa41e1873507761c1c1b780f1139a27544e184ab06d90dbe5198511165e0cdc8e2839086db0f0c00585570e6a07741dd858709fa165c168865f2276484433581770d220a340e48349a07e0b12154c3c300161cd40788dcd06c6417415489cd05aa47144e184ab13a90b5638383bb0cf10aa61cf91308513177c31841dd82ca02220d0c0fb0d1e136c8234115837a0e9c51386fb0db2135c0a38adc81e7031422d91b8813f458c3c0809e81cf2c9c42292f9165903960a581d08017274400589cf01ce26dc07980e5113e0db42ad8187001606fc5a982d5079103960d0811501ca0db479d81bf16a60db42ad89c90a2a28cc36c8e7f109a3a34413925713fd068608a80e506da3cec0a38e8b164e201c2d384b11399045644f80f386da03cc072c93f022a039c542836d030e002c72281a10b4a148473780e50f0105e62a989c2822b039c4db40f38786403c39b40ef89d2388a073c11501de05e4073836d02a6156c8db89d1127e227c0de852716a627340ee89c90d1e134c8af814701121cf2077c9d101de039e08a80e702f20db40a9855b01e646dc4e8893f13361dfc0ee83c7028e0d1c1a48969011a06d47c38173138e3eec14489c281cf0db40a9855b01e60f0c0be81c703ee39ec35a80e721420a960ad8018822b275c4e882a5022a0aa449f8681113d0aa61e191230a8646dc4e882a5022a0db40a9855b127e227c4e4848d1f9e2732152c11513ae27441e1904f02a603cc1b691230de60dbc82982a51e760f0c1cf80cf20fa2e6416788c509463e2c94642a582a60db41e1904f06de03cc89186f320a6272208ac9d113ae46dc1b681530ab603cc1e19123022a27244cd82a506c225a41a4839f1d3d0a968cd8f9d1385045634686f30d261c1c2c584e91df2196436485df1d8103ce08a80f30db6274208ac11513ad0a2670785530b7504564e8815301e60f0c34991230a8e1bcc1b681630ab646dc1e182a504223b2c0d8835d0c82018454387c50f921f2c59387611d1a16942d38553051212f48e780bf022a12c40de80d5129a1a2c4a542a586da46dc34681630ab64b94152893f12d227240de91b9018a19941549139068e12d499889c2854b156c90e84e90a2a3be488b86c881e70f0c39b80f302a50a2645a8f8b146622f2079c3bd06da05f47b092bf1ada03ca0a9c00b139d03ce1b6855b01aa05f407980f70032054c1448a87054a227a1b6c36d23c9)) (q (ReplayFast.packedGroup 6 0x2c3c1308d6292ef083c64c4971801a004c065496b9c824862455c00b1155259e0938c98929f44ac3fc49378ae63aea431c04910c524d65f489ce84a32dfc5d5825115991e4e2b88792922715cc7c947478bd21d1a458c4c51161239684982f490fb21f44bb806511c923e647c8da7082a2c7a47cc40f08222c8a474d17d0361231e4638ccd06022fda463c2ff0616308245dc1ab0336152242fc8bb10bd1b2e2f486ca918b3cfc0fa48c1a00e0d6450648bb822604345da48ad87161b5417d415382a60a12454c0352221223e01d8043090521a6058805981fa216402c4863803a01b2430cd111a1a1414601485f959a04440dc485980aa03f242bc1131929214e55f8aaf0a0a292a428c8511646098c6c8485184ce099458c4847853e36ba214c051006204a4214483d907a2bcc1338ce0907b096c12c8b22906330f414f8c98902b104c40a4829881a10440518da8904f1c2c93c481d825632621f0c04702120372000c5fd0c36206c40e87450fa608d400083e08fef1a9c4ea46bd8be61a12215c42b0d7906a60d482128d7b1af43fb48218d5e363240ac0230ba6176c81190dc8853025404c8429232d2046018812914fd1fae3f584c3897a130a279c4f311752006050831300962dca3fbc60104f63c1a3f5c7eb097645123f5c8bb098222b23f2c5ed1ef512de85489fb096e28221efc94b07be253a321c71f0c851c6e4ac871b006e003410d85c5047d1f668c78333066a1f6405d909b0cde15a40a7878b17aa21343bd87e48fb319bc3ec866f029e1e2c48d80c5178a14145df47e58296074a3efc6fb02961f7c0ea877d109e400c91c8a128fbf03144a589e114260ea432f8d6b053a339a3ecc7cb17d60a845f147cd8fc20ccc3e683c724ce25647a782968f9b40b40b48c490c151f2e59d8b5d0a0a2d9a255cbd5109a1dec0ea814f1201122e37d84fb1242052c48a892b0cfa12ac24547c58f8a2ff23e4c8671216237405f8cec8f8f28a43e2c46914691f0e5f18bdf053e2faa3ddc5c30b9219aa3c1c6550e191c7e81683970e3617244c1471b882e0a3a36ecc6718f20a4c5b346b58906386c860464397e232841488ca28ad301bc5f540d989f62c0c06c85688183197406086428d67053c27d81bf2012210c42687fb0ef61fd40ea844b1605161e27d87730eee1df43fd87f3109e10e45818fb50e2514962af85868917164c3ef87eb10aa1494245458782fa3c122a8c16724d245ea1d1c06f193106862208e1b25663e320c4cc6d16b60a7461e418380623d64065415380623dfa06bc65f0cca283a05ec0d70c8227440c381a1017a08243f0816b2032273a05ec1a10e62054c0c380bd02d6273c3758551029e30bc1d18183143d02f60d08731030e161c2ab80bd0d661ba47b4872b030e068435986e91ed202f43988189146a127c2ab8587187a2d6c1518c65226e1934908866a831302f42ab87310b2e16c40c4909f1ff646fc92846b3817a155c2c387310b2e135c72b91750da23d4460f909e8343054c345418385a6305a0a9c18702a605ac4e786eb1f6d054e0a68187017a1b6c39887e10dba060c3f080bd0aae06848e18f11146a1acc37487491ed23fe40a98bfd08d2427a0c1c7e10e6202f40c186b50dbb19bc38f46b5840228d43f080bd0d661ad43748f6922ea0a3c7a8907a830708042ab858720ba02f40e383af1d7e409c742838d072220f40c183db082e0ab47d4801906ca177c42382808d6728a423486b28c8319044cd43a3918e0e8c44746b785422d62320c0d7073e274432087e1029a275c44f86fb0a3a3dd2320c9cf0aa23f844eb454f853a330a26acca5044600fc0d7448f8b864c8a1b1c17b10750c7e05f889c81af035c4e841558ab63a8c61a882281cf135421f92171da1035e4eb86db01ce035c0de8155063e1bec90289a4863f05548588f7d0df648e4426877b25fa22320aac207037a0c7c1b189cf091e0aa439887bb02aa472c7f0884d0a9e1dec83489f8891f273c0aa86eb0e6219bc24780cf0cbe1b7c83e8bc4891f1bac50f871b119d0d8e18f82070fc202f439880cf0cde030a18fcf7d21621bec91c884d0ef64bf444f40d791da035c18f89cf02d61bac39886dc863f035c3f080cf0e6219bc3c5892b0f06219a06bc1bd01ae1adc4e740d78aae1f84398892b034216242d991c3093e219c06b89208343155c39880bd0fc216242cb83d707b216c40c4905124ed06268ba91bb1ea2123484f40e781ce266c18f81a11eea1a6c33789cf02aa1b7c32f86eb1b6630c41ce8e0121be06245e2431f8342081c2af85892162470c2d9849f0c820c7c37d923910860d8c103817d091e265a18fc6410e620c7c49a4641840e157c2c485b3093e470c78889cf1efa3f84320854f108625244ff817d091d1eee7f0854f14091ece32f8782834302f43f081a1019e1cc433787b31eea197c3c188708f67437c1ce909e86c70d8c43541a18fc2081c3988a35093e157c8e189d5034221c41b1c6fb1eba19f44a641a186c64a547ad81c31f1d039e07381a08f17197c33289188343273c0b586eb03421cc447a86dd8cde055436f892b0cbe30c20d0c8f5139e068478887310dd605ac0aa892b0dbe307416986dd1d52152c7f041a184022372073c7e10f161cc4337892b03421ecc51a849f019e02f4169909f10b2039c62a839c8f67) (ReplayFast.packedGroup 6 0x197c626870118e2131425984c7140648cc50c41dd80ca27420e8c0cf0cde1ecc50941158dfe06fc3fd40e5928a270206cc0510135030602882c680a7014c45d406580ca1b6a04bc00b114501967ba872f0b3e19040328397012e1f844e7872f0d2227ac91c81bf0cbe21343bd87e701822854062906908ba053c50382a9125903068588ed9125901963988065079a0f5c3978097072e030433787e1139e036408a80e50cbe1f6404887df029e15b48b288ea822b038c018860a81cb116c0a783fe81b31cc403283cd07ae0f543978097072e030433787e1011a020404783f301b21f3429240d98c721bec0a580d901ca04541d483df0c76197c6dc4115a40a2782072c6390cbe36d46db86af1ad5036624f84dd0cbe39c4421884d0fd21f9c3bb81c11082252a060c7e1139e162427390b11ee21bec2c984fb029639c4421884d0ff61fd421c890116063f4406c40978e5e167c32080c10e621cbc1eb80970cde033c32f88bf16c5025e06083970e621cbc1ea83d7079a019478880e5012e273c468892d0d22053c28e40e59ece2344348883e8183030439883d70f8d030639883d507ae019478880c1012e273c37d86d7120103061eb855f23860f541e68f67072e39c442180c11ce2212c417884d0ef64bf433e894c812f02742cb84fd0aae04540ee8097009e46547bf83350666135a060c8710382229a032c6db01ca01941a383290b3e0f341eb872f017a07ec0e880e3018219bc06087e1139e053c1cb87cd0c861c6c2b441d183f6061c2cf872f017a0e5c07287e1139e0f5c1e6806506520a640e8866f029e061c1f683ff12ae27ac3488a150b2a1aca1ffc66f0b3e02f43ec83fe87db061c27581370cbe312457541d18b12139c09b80bb01b3053c34881d10b2a03620fdc0e50e5e0ca41eb83cd00ca0d1c1f681fb12561f844e7859f017a0e5c24584fb0b3e12fc05e448b8182038a1f6c32907da275222dc92d122a1e2c738884d0fce246c062845c87db03941e683d70b3e1cbc05e839707da1f844e7845b026e04d47a783c71201116e032834706521374275845b0b3e02f4496866f0916159432f87d9181212aa22dc66f0b3e02f40d7814706660ffe3ef8a0702960ffc50a43eda162240219bc00b1125039636d872f01ca167c05e41fb8abe3e0a072c39701ca07ec39783d7079a01941948901066e23444f580f314490cde1cb83470d22161c2ab833707da27a446780bf25d61df422d884f14261c4c0ee895900dd0fb632f83ed15d5161e2c9839703f640b44e786d713d2233c0df92eb0efa48144278a130e2616242c3806f241a1c6c38f46d7829e147444f40e58b3e1cbc05e832901ca0e5c39787c9144a27a436b89548f931a443e488bd0dae20fc46848bd907e229a3e4c83f10e1039619480e513a90a663978a2513d224ac14c895481cb1cbc2cf80e501791f1e337865f2076227a072c397139e1cbc1eb806501ca1a443e387c9107f052c79b47c991a221c414c88a68f8f1f2449640e5868e06bc1cb865f028e1a44389884d0ef603923b6c5c120891ad615688248d032b8c6398261186d15b62b688dc80cb01941cf80650b5b167c39780bc866f19bc3e383370f890306273928480cb03044b086db079a0e5c1eb872f00ca1f8485884e7026e273c48080bb0eda053c7b881d18296255c0ea8ecd1ce1019603286db07ae1cbc1ea839712c231ac2d681fb035e052c0a381d10efa213c1698e7111a116b6169886680cb258436d83d501820f5c788872f072e0f342c4832918d620fc5728681191216b435a806505a62282032c94900ca21c235ad02d0d6a077465746b595ca061c033924f072e273c0a78be7066605a4906828504fa010430391a10d691a0635686af191a482c645465d875224ea060c3290182258436d83cd072e0f5c1ea872f0cde3c8c50a89e10752197c6cb456d925a0ea448540c180160ca44b0865d0d020e5c1eb83d501821f844e784fb127e12fe0fd90f11236242c2b68920818319bc25f81fb035e21c44a58147018112fe433891b097e366a340c94703f6243232ec9610652061c32e8681079a0e5c1eb83d50e5e1f8433789cf029e22f44ab87d90fbd22f632f89e28d03002c4a390290735197600583290d020f5c1ea866f019e19743d9c7b31179197632e91711aae2eb4199854e8d031a0444949e38f9a45c24b0c32913a921064a683df1e4119f633e84b312c11dde4f189e115ee2772194c7310db503660a781bd03a21ddc3be87f3109e210406c41fb83f60ca250ec10b02222b0a256c10f16690ca62af8e4906523e0a034ca07143612b4468406780d2018c033891480d322d4034886693f7493c475420f83b2083a4ddc1750aaa3d2247cc8f9137527ce2df89f2919313cc46449f980a2465a4f9c5c50ce10fae01183ea89431a1c5008a0f0942285a4e6ccf50399272e71f8136938f34c460585051a71271682c8d88937736ac59084131b4912de4f984b693632dfc5db8acd04862eca4cbc9b1132e26ea4dec181252126c64d88b3693772f4c0828d6093632e640858bb49353151430849a7a2fa3b224cbc11102062f624c9c387058d26461dc82c6930b29c454e829d1475260e5a38bb30a0a2ef242fc24b049e36423cec85f161e2e640878d60833b01440ce879c90a321446b18d4f04d22c3a41ec83d197e))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdce71685f1067901a603486da86ab0d6c1aa417d87aa4aea034c06921be0f241b981f902fa26741fe89cf06ce139494a43c980d20dcc0fc817d252a15cc4cd8563139e44fc1b3437380d207e401b835b1e5d0d9e1d98fcc86ab00dc1ed42c9801a005428e41f38d3a35ca0b9c3d9050901a64808e73100e2c9c03482c9029a0d5204bc4fd11dd01a60f9809700d2167c0058dcd06ce33447f5817305ae26ca1b3c0970c610d06096842c83e701a4345809783e60b240fe91f1012d0b26034899a83e707f48f881f307da0b2216ec2dd095e0fea16ec91f0982243a164c9cf05921b7c3f988491cfe23da164c59f139e239c36f8b1483e701a4476409799a226da034c71f00d2167c99b871f077e01a42fd83411ce6201c4228b270aaa167c16e8213012e07cc6e587130db201bc16483c885bb01a438f85650d1a17ec73988050f6e155407687711bf60a1c33c81bf08ba148c37f83730e36051c36c82dd06ce09ac1a140978ace1bfc8e78096868339cc4038b2700160d044ed471f80d246ca2fdc0690c6115962cf873b00d317ec38f83af0e860d640e390150e5a24047398805100e1fa4593877511a21ddc7c580bf239e075c50a85650ace051c7a5877d1466286c33a8a0700d2422a3bac71f0e86071c80a89010df61dd444f477d9ce6201c5938555038e02fc6e581d70db2051c1a28a8f067d1dde4e7814f25fd1dd67398807164e15541ac83af038e3e2c05f8dcb1392075c36c8147029e0d1419f89cf04360bac28a874b8a6a3e423a1c71f038e4054031c03700c6240239cc345067e0b2e70e933a80c725a444f8063059602fc5878e6b17311c7e48089b7006e1bfc7398807108a1c4c8fe871b05424aea38dc6ff1ce6201c4228713100a1edc2aa845d028e47f46e586d9037e17e419f43ed83fa0ecc80883ed202917ee2fd89d48e2b1b940b283448bf70a6497683b7113e17ec833419d86be0672214c0a91399068622181a084e309c421447018206200237ec03721251b5e01b911c8d9b00dc79646b380ca44da33ec065226512de01b8ef0869f0d3c4df44a1896e1282321c0ff1161190601b86408c5b099c40a460b879a18b22fdc0371c99175e01b914c859f00dc16745a3806e45022cac0372171164e13688a88b0f00dc7954343806e0d0a19fc037067d0d1601b8344867b00dc19e433b806e0cea1cec03707390e7e01b839e8af711dc3f24575806e27d2227c037089d15b6879853c8aaf00dc16f453d806e14f229bc0371f01149601b92d08a3b4cfc0b3451b806e3b52275c3b30c15137600b8d02821f043c5b444d98a0217ea12ac2551b290666019819889af00dc68544cf806e3112262c30d197112fe01b8fd2895700dc2ba44a5958e2a7a245cb9d195910ee12a874288730d7c54b439b849e4b7a0eecffb0ed2427a079c43f099e379c7b58f1c806f077400580f3006e26da1cbc47502ad03ce1cb89be810708fc41b403786d20e6c079845b01060d6c1b4817d03f210ec4e78dcf100e21145ea806f201a0ecc79382ad02be00da041c08301e703cc4eb408386d2020c1cd414990862a24426408388b61bfc21c82fd037e020c2aa91fd1ce63f746e5845d100a201c0a487b7108a2f542eb829b06e64a74366874b0f61020e1d9808310ba0ccc245408385fa07f407690670e72381c041821b0d8e3242245c86712363d2c3ba445d8f9e169222dce7d127d10ee0be8eca887303cc032873287ff14146bf43f389d2368a1f6c5730a6a4c1a1efc65f018a12ec8e343419dfe273a0f9c3bf03e207cc2c185471d9d0cce7c58a9081e7002c4df872d01e60e5c032833313d2279c14c88a7078e080c58e8943066a3adc88f89dd12de18e416692c8866b051c0b18a52866703cc0ee833313aa06fc37f9205247621347468dcf0b4227244e7921d13850cce0ee80f306b60d041998335119e21c491d83b7264a05f40f9884d214a3a342b085a111690cd6932833512aa15841db932502fa1bf21a0c1f906662554932887086670ccc44f4335a4ca3a0486443338dfe06f479b89d483f715641a040f38e5a07ec079839707ae0cd41f6806507e60f7c48488db163a06fc37f8fb920224054199891f0a6a15cc82180c9139e246427d8f9a87e7152c473853711b90f7e1f988d3163a3ee41998905019212bc48185a310160f7a1f9d23b0f0e213474685a3093e12bc1f98f0d20550fce46a80f111ad0fb60328907124a236491d884d0fce2c747dc8333123a03241ef8916866b07ec0798335037a0e5c485892b0dfe48ec902884d12363a34078857b0b4d0cd60fd833487bf0314252843b248d0ea632f89d4866b019447f4333876a182c81541fb83ba1cb41cb859b079a0f5c7398807164e21147c58f0f13d2278432f92390e2a159c37c8edf0db23b640e98147139e13f42c5851503a214cc39490710e7e4c5a08ac3d7191903ce079839700ca0314199890b124e219c58681bf0dfe163c25e866503f6146c2a991b91c5624543b9811512410cce39680f3072e01940fd88cf1196229c2aa878683f703cc33284490cde033c1eb8eb881e71cb407941e18ab207820e8c58b23b5045608a843909b103ce4ea83d703a207ec43380f305333fb4730880681e701941cb80f3120d07ee0fd8397053239cc40388452476229a14cc065113907ee16980bf00ca) (ReplayFast.packedGroup 6 0x272a2b1c0c30ac627da2fdc83102f917e684f8e63196d17662ab90c086830d0421941938646064a2dece1d0671168e2f48e0c8b1f3a8c5b545658b1648422b1c0ab1ed1052637d81490e1d12e62c58822869b0d344b443fb89720fea2a6c18f119514de4b68178898701a446544b98986190c50084b9141d100e5fb8cdd0a0a33920b7c0931bea05bc0d7407f80fe100a291c07b1ff9146e1a2813f067913ee1da873289df1c1c39e839289cb1ad409744c1992a1abc64b445d855a4a8a22dc14b0179115e0c780bc886f01a405e41fb8d0207ec56f826718850fee3f5889c866729d4522850514f10b762e182f6851301a44c7425b806615420fdc68104b609645744179831e25920bac3d9189d055e4af89af0c2a2682043c08700c6063c0a5872d2042058c2ad889f02ae0ccc36c85bc82af275c3b0889e810f018c0c7814b0b3e4bb4383859b0ab64084246869320421c1c1d8835b02c635b42ad803702ae021c4078f870a8e05fc7d286972092149429b8f650ae639a414440878e0e021c03d8f6482af1a4c1d8835b02c6156c01b80f10dc61b9474187b90a8e06d454d90fd05820a3499640f1868a05e419f40858bd21bd2031c901010a0d640318e73100e2c9c1a3817500c226ec06a80f0810b052c01b81bd0b3e1e141d089bb01aa02140c780690e5a0f6c106815700c2049c0f0814705ba07ec34486b9213e2d9410e828b104e0fbe171903c85bb01840f081471ce6201c42289d71f162c444e486d90b161ce20abc59f006e26ec06a808500d206f43c283a107b608347398807164e055c6a781d3053a0a4c15080bb19a6349c6c98fe72179055e0ab8e73100e2c9c9004157806e1cb40ab429985da1a120fdc2c7058a08e411b828b051a146c17682eb115a172c37283c882af39cc4038845164e06f44eb8b0f1662074a042c08513aa0a6444f408582960eb404240f1837a0fea042c1570296167c0fd808506b200dc95d834700c205d40c7859f07b21ccc1f780f105ba169c64a880702522c9c5ad8f09053a051c61e81d11535021603c80850e6600dc38382e31ec905d62aa81750e9a39ca0fdc03702ae0d640fd8639086e4aec1ec8ae7192e099c4754437837a39cc4dd880701aa2c9c1fdc3d91d2107ee0c7814b02ae00dc97681fb07b2481c1f7c66f0f1632620fdc7070b36063c1a389bb106603540a381fb07b204ba0fdca3305c6156401b8da319763d94764831903f507862aa81751d4a39ca0c9c32108ae145a0abc0370296063c2cf83ad07b61ccc0ab819303831b8c87441938d260eb40e0828b051a172c372821d0326168a0e0c70705c61a4c01b84fd209a27bc81e852503820b0413e821d1d05070611b826f1da600641a280451bb1055e2cf87330e0e00dc1fd828d02ae3b240e08fa523ae3a0c372833f067a051c70e845b067107062998ec10dca07020abc59f0e660fec0ab82ed051a0a2c34980370b961b940f08345028e10dc2c583ef1d1e116e2a58fae83c30bb4349828d0b961b94145870705c600dc0de83211fbe05e411081d103c214c429985350a96006481f8fa500be169434b812d100e1a1c5938d6103a60a846d6415787120a3414587070b3600dc27e82af24b614cc76086e502f20d1422d8e8f02ae0fbc395445b8b1610de3378e65213d0fee2cf87330e0e0b8c349803709fa41341c689ef05da0b2c1fd82bf058203a4741871500310fee2cf87330b3600dc27e9213058a1c9474192a50dca152c1a281471f5a02ec7fd41c1a5aa0cf20bcc3212625052e21b81bf02f2052c034894b15aa2d4c4aa887107f61b844a4872d0aa607044ab43fb82f201a421b83fb0e5a255a21bc069127205e64db814b1cfa05e42ec89c883bf30e41808c3a82f31cb44eb414b8aca1cb40a589b7031e156c0ef817908b5052e0a589b683272b04769414b8326052c0c781df09de167c2608978829701a40a5892b165626ba0c9c4e500d2052c0c781df086e13bc1a383590aa625a42d2880912021dbc0c944378dfe13bc21b86ff09de154c2d2845d100a201c0a387b7164e211419f8fe90bf21c4a277ca052412245222dc52309de1172225c2a11ac10fee0348e7d07f510de36c85531b950fee46e855503831694402893f038226da0c7c4e5139e063c6e78703100d063e4e784e51fb2266c44f8037031e405c27283fb139d0b8e01b82e287fb00d4019834487f7373c4038b27245224021e4c3ad006e0cfc2d1834505da0bac10d8f65207e01dc11b8525058e0afc19ac6011f85063e0c7872d0669063e1fe83c907f60ff419a89cf079222446e788051cee383c01b81bd031e0d6c10183db074210dc4dc418f8d22373c40281bd0a9a13ec2c787fb10121dbc4038621164e201470781bd1216053c0ba8f4d039e2c0c0c780d50176112c0308fe713c10ff61fe8563139d0ff619a872d07fa116c2fd8e7d11a117ee1ad8037139e080c1ed83a11b9e201c59388050f6e00dc0df86ff1fd22a6463643fd88b60cd44e7872d07f9116e19a872d00d22504034845a866b26dc4e783350ac7158c4cd433593aa18c42fd889f040600dc19a8d151d6e18e464b89690cf318544e146318bf615940348871076a0d6c01b90ae8bf7273c7ee89008acf0c345ef4565936e139473e89d689cb01a449f43fd9cfa3f7449643fb8ec6273a1e4c0691271)) (q (ReplayFast.packedGroup 6 0x1b7c17a8683133d020e03a87f91d1202ac65b86c113e6020a199c5450a6a3c6218fc2fd017902ce17e85ac80ab150429d80550e7a02cc00c4311863e0c441858d168623323c1888c3a83bf0ccc61381de86672f945f382ff17bd0c7e2b38bec860f17ac7eb41e983d229b453c41e985fe0c34555414587ae07a40a28e930c9a0f343ff8485006e18a2173cb85098e1ada0a2c14503d20f5c3dd82a3006e019482c82e71d461bbc38089cf031e14ac36e42e7828a07a412bc3d70ffd05160a2839c82df05bc5d78307174505be17f830d1751051603287330c9a19ac2f68f51071e3f7c0f483cd07ae47ec3dd82a3006e0ddc12b8fa50a66151c2b2816f0d0605141bc82ad05ce43f4097820b03f621d2173c9cf00ca0a14145903d0f96063c18f416f8546193433583cd00ca1ccc12b8fa50a6615942a383d706ee3d447ef91fb006e05ac0db803305ce0ab487e8ee302de15e427b854d066628b45c482d313fa2882199c03700ca1d3212bc37d0c9a19ac2f68f51071e3f7c0f483d70f760a8c01b82b504ae0abc41b827f06f20ccc2c58511097219fc3a4845f212a04cc105888486f300dc38082e684af19343358fdf0546159419941e9879a0a8c01b806508f2119c71f81e90c9a0e3c72f837d1d2619ac33f921104ae1ccc7d28333855e0b9e41b827f00ca05e212bc5390a7e38ca0f4c0371c7e0a8c23b847107ae07a47a88e930cd6173419982a30892095c6378c3718e231ac1738c1d1af60c2c38842e7898a1c446394257854611243b087770522317c12b83791a51095e148825705ce303460884c50e210b9e017830b0e2208641738d428eef31044ea86af18851d863b08ceb06f233a23b0c2911a7a34ec1bcc6af13a90cce01b8065066605c43994333873a113c01c80371c7e0a8c23c83d714aa0de20f4c0370f76416432482a308f20f5c3dd80371c7e07a41ce8a55066600e42278379a0e638cc164873c866700dc71f847700ca1c044e783331c660de4341874c86672a845548a4883d30e7401b8e3f054611dc1e683d70ec229540f484fd0012113c4e78291066507a632482a308ce11e40f4864708ee11c401b869f1b920de40e48777007214748394777806e38fc15180650d06275416982c5058203541b78057035e3a2442d888b137621aa3bac18f0c811d863dd803720b11d360c789ac8e231784017825f081e3ef494c47018b16416428c41e9a06624440f48dd68b4332cc67b8b4f05fe0c042d044c7861e0c2426346b7980e1f6a314cca9058116865f782931679155e35b8c6a89770c2464742a387520a8a114c2290976360c1848d9e89af00dc57d44bb84520c3c1808d8a85470f5c33783d50546323222ccb05055a10e2151c39d07ae055408a866f006e0a8c6558e5321822fac1bb830119010a8e1ce83d702aa19bc653830f06062fac64082a306ee43021efcb93055a04ba151c115007e20d462b83cd07aa0f5c01b8ea300ca033c84d8f4f01a23a6c0468eaf242a13c416286970e6508a66188c23060630a20aac66f13aa197c1eb8c750cde045401b89d502aa0f5c1ea82a307be116426b82290975135e1eb9192897700dc4ea865f022a19bc65488351cce10e48b880c511e10f7e1eb83d5006e197c5e18229106a45c40d783de854719bc0aa83d721822754337815505460f5c388445985a600dc0628888854700dc4ea86af0c260b4c337811502aa0f5c32f86a1193e0ad44468bcf006e019409784d71726024462884f1090e1c020aac037054604542ab8fcb0bd202ec4ea865f134a00dc4ea80650976116440385a11e52432c47a89ab02aa268222cc7e3108a18a438942a380ca00dc4d641158cde1ad433782a313aa0f5408a83d70eea02ec01b865f1d360f7c5758c1513ed0f7e01b806511e623c425d845907bd045633789d507aa197c08a42a38cde0e7415183a90e9a0f543b0474d87aa335a151c2a30cde0d1c3a680cf04061dd64fb876399aa30540d742a38cde0f5c061866f073a0f543ba82a306ee1d8c1eb80371d362f7c1808c388eeb19bc3b7c3d713ed1d8e1ce866f15660a8c1eb8c3a8ec32adc151c37705451d3633786b48a9f199432f89de8547153c66a874d0ec20a8c3c68b968ec3352c17f8d568e9b0a7467e454f9a0233da279ca2d12ea332c2a78baf060e2dba263d0751a8d12c626384f30e9a129c2588a0e8e9b2324263d121098e12bc25988b8898f448445b84c7141113ce50b84f3097a282a3a1ccef05422dea39ccd1b17191cae7988f8e8e3f1cc4335471b8a1e11f238ac571206d1c3e836822300762d92381c075059206ba37fc1b1035e05ec1e793328dcb345403290b10fc238045b242c980260b22370c28324aa09f236fc6fd096e4b1411346b587ae030a358cc8506063272102c037019e081463644df80de326462d84df18d91a7e2208e4f08f51a2e3bf8eec82ab0d7c2ad8093050a3a8c0aa90311baa492421888df22ba1434967409f8516027a211c68b0d21106620c84230a911a7687d910d14620dfc72f41f383e635bc6bb869f1af107ce0f986a90d4635f20f9c1f31ae11a4657686a70d5a3702345c6a50d5e36fa2b3c56717cd1a1e8668e328d030c1c61d4643994a088c8368e670076190a2fdc3d90bf5190e5b2812f055a1ac425282a11931176683685d88c631ae41a446218d8a) (ReplayFast.packedGroup 6 0x341c05680a90b5232dc2c280830df20b0c13781150a9e030c10241158176051c0df820503aa1dcc3db8371052a030e6d88daf17ba2c943168da8816b004c1af820301720e7405a40b980260d7c05c8065201502e6009835f040645fc01b8703087205140618155011a3e1405c8d1481870bf4061872d08b6080c009835f011a030c3968d1520160eb408a8157033204dc3628297007e15948fa4199807239945fd92150d7e0d220abc01306be0234101900b01861cb429591ea822b004c1af900b0186023468a82fd0dc2080c14582ad08b23994274813481870bf4009835f04061c0c0468d150dc23e140618065054605141ce80b9875a02e408a837d055e1ca43994115822a04f409f8a8b0e65045600c8e891a09030e009835f011a345417e86e104060f6c1da82ab0e6642c433786e4816705140614013802625a2041c2a304060f6c159866f0546080c1d140818a5a14ec0db407594421854501401381060f540098241040601d431c808f0102066489784e3026d020608a808306b6090403a8e67213e02ac009918d051e080c009808300ea0d6c12086390552023c399856113320ec404089a70dfd020603a80130482080c041835b1cce18e4154808f0e661bd42f285e70e0e0ec484f85611332177c4e7911b01021cf418e88e90721020684f803913aa0b3432f8d5f07fe306a03ac11501060d6c0098241040601d49108ca507d2088c8368f9900760f7c1d6812f094a0ad47d28733055202046b182a11b5d020612080b302ad01d608a808306b6004c1208081015601d488681a7011e1fe4280819d04a6055c10b908d1959094e67088471ac5069e10181fa81030454041835b0026080c84b84e50482023c743815680eb045404180130406397c055825300ea02043fc873d0a02131c1c582f1034e43e426e41a7811e15ec0d681a506b609040d390fd0ad616fc28986ed149a273a129c241104a0ab409a847114c6374a08ac08306b6004c120870f14623fec65b8199022a20f40d3c013048201d40ce90fd0a023a2453141158482020c1ad870f00263fec65b811503332c6c8978639080211dc2388ab0822b0904041835b0e1e122c846909881070904101808307b6045426a83c7044e17042f785e9033209d40d38d1d0666358c67c82530c150cce42f83331a2609946844333852a33c20d3c1a716c909d64b68129136a09d4132824b17020a8468942759ac6094c67c419981060454120820309aa0f1c11385bf0bd243f442841158406020c1ed8013022a32dc84f80ab256617042e280ab04820aac41b86351b763b0c03e81af0666399208ac0130cde42c41018083016b13ec1ed40838482133c04188370026080c01b8703073a01943998693047d020e00982030482133c08a8065073a1ccc31c86f50ac23b0c271808f0a8a09d2009c2410406066401b8355078e0d6c04182270bd216fc2f78379016a004c15c823f16ca0fcc36440b584060de40cc803706aa0d6c396824101060f1c11385e90b8217bc8c485cd0be6387455187310d3629f422e8b6523be386c95980b10b1a02d41b1858488bb0664101835506b61cb41208083078e089c2f4837912da023c892807514fa46242e185cd0be6387455187310d36117417d8e89097e163451f8363806e0d8a22ecaa3139e0d6c01b8159224e217c4304379a04206621b1ca9d156a29041cd8a8083331cb41b1820308ba06641bc8ffb196e0f3c36086b9058a046c0fd4199898a14fc0cc80a71e9e39941ea8b768333117424d84c5075a0d8c120853f040632d426c853917f6186417b80a31b46117c70381990e7a18dc1ca85e50ae2208c3ba419986c6117424d84c5075a14fc12084d90a7218141018cb517f6186417b86031b46381c09a873d07aa0e5453387750ae206642ad8f3489b3368c528823f220613644f9811f0d91159679287748a7f14ac262453987aa20da295c20307aa1c743ba44d994a20eb416244c588ba0d8c262445d86c6090410185d90e1d0d8e120820306c6190c1b1820309b2427c362845d026513661b182030e5a13641568eeb0a5609043758fb116da445c27e855b21fa28dc952452b86f217ec1018eeb0e5a1b142bd8135034a06b428b845689b30d8c24d8379075a1cb426c86c10bf513660558241104a43e40d68075011e020489287f90e7a131c17882c70c121a3c34484d888bf1b1c094882486f3090410184d508bd0d8e120820307aa1354396877506f220dc363852b026604dc05883630ff114ae38e876286f3126c1ea82030482135439687030eea156c27e8379055a08fc85d828b0c1a05ec3fc823d035e00e409744c7834a253a009c5bf0b820a3c009823e898b080c3ff449b873a090424d83e90e1d126e24d873104821cb41e79067098a336c0a5893c898b080c36284c51cbe347c3b444c58d721b0424d83cf1ff60b1408d883c8937090410184d5073a117e04183da86f3080c12087032205020e10183790106080c1e6845f196e126c36382ab106d126e1018485856204d222fc6c10d8a20dc15b813486f30f347fd909f0c9a1b140d3cd1f2565020e0478075079a080c0948083002e14040bd883b034e32dc95986532495069e89283cd0af61ae43608a2b213220dc85d8d1916f2097c1328839047e465c6608cc717a2126c2df85c718fe0eb40d3840f0912))) (q (q (ReplayFast.packedGroup 6 0x1cc05d866f23f611dc2888e8f2342152c64890990c763eb403a89648b3f15e44cd4599880615ee23c866e88073fec95882919ff6273c56c9127138e0a442014579802607247fd82fd04ae0e561ec84de84af0bf493b8e27157907261eb87ff04ae004c0e483d507ae07b401b8a55199e0c4401c8167027e0fcc181829c84af07242b583d507ae07b401b8257019e33d423c847706223da483588230dd107261ce856b07aa051436283d7079a07b401b85eb20b60c9c375844f059e3ea41ca8581039215e42bd871b0b4115ee2bb907303bd15e600987ff03be03240b3456b8ede32da1bcc6a306f11416280813d1c85125e1909186882f375c20b8f3e880f2984521850514c903e620380f9092d15a693c85848acf033c0658479015205da2b2c5ef1dc9157e247916085bb193495942258446089400882dc835f00c401c81ae8abb2b846e2454f81ea21a229fc0ab032914e63878ffa8a570abc65b4525849e20820bec17d18d50dc6011837081d303a482045178b7a163a165c2cb0c2d0d3e36a834e89f71b4c2e544eb85c6149221ac55d0869137628084dc89cb38bc84f432b9eda0caa23fce1d210a11fa26cc03b09b1138e5b28fe3196d111e2e385bf088d136601a879c89ab002c4f644cfa1c2206a263cb6523163fea262c321231512466e48fe288b3019455e927702d604fc82b43758e820b7c836847e869f0e2c3c1429f94e22ae414f8a9c837325a4523834f121904161ba8105166604445e4410582164a82080c101037212440828ad687bf04043d4810508b22b5a080c10107bd12fe5928b0f053e2bca256c43f0cd2429a1d8c5ef07610de60118378894b01243c7921889371894929449188b2321c0dc445f873e394c98d800f15e2004436c83d7152611760f6806513a23ce4480445b90321e6440187970eaa17f402485d30826090c30d918300d911666438a1c889f0b3c01b858b0dd5110e14a87430e722e3c3b58ac8879709dc652435f86be033a17fc2b502650a761e5839f02de30e41eb83ca83d30a7466a416f85fe0c341a381e9079605bc6318a2d053e0a446c58d251d5a0a761c78e5f06fa38ca0b7c2ff061a0d1c6a6829d02dd10e60de8b2b03d9108e5278a5b05fe29621ffcec12355042636a870c820b042c0828aca8203042408043df9672044c2564261969a0f7c1308cbc87e7323c3408c7a87d7166424843e988da2c1a1efc26716990dd66388b5f02062f3216bcec124b50ace18785688537393c2f6867083ff3a8c8ef41f385860dd416341ed806e266a080cc87167204045cd41e59b4234bc14a8d5c838b17bc39f419988fe11f42f784410cd503b607681fd07660d9c0cc84ea81db013c39a407796c235fc14d8ba080bf07cc21186ab0d21013e07684e900be07f44de8133026a013c03b405f80be01a407681c50566445432c41c589d201a4076805f037e071479f81e50cb101de27480ed037e01dc0f68e1d210a24da0f2c0ed09d207fc7748f110b1207b435c8e2d1d75071606381c51c95013e0278e8880bf13a407681bf07be01dc0fe805f03ca04c4136899083cb03b427481bf07be01dc0fe805f03fe07dc0638f3f05ad01de2748133018e01da02fc4e901da06fc02f83de837f00ec01a813080bf01a400584e901da017c0f28443018e37cc0988133050e2ab413681ff0d9227c44ec865b0cce1bec0df871322b6210c1d0914e87bf421411383b18bd21b220f2c4e901da01dc0ff80690cb101de4de8e0480bf13a407683df00be1a343648f55220d017e06480c708f2119c35c85ef0cce3b048428f3f01da0fa40f2872301da13a41d8801500ee017c7c48e0483cb03b4274859d04da04d40f287230762161411d84ff1df10fa67a188c487bf03b42748131006a2ab43468dfb0d9209b484243c789d23a8c23d43b59aba2ec41498d2e876316745e380191d12010c23e43798ba6103c2fb923686e3174c209825486c740fc161435f9ed2113c612858b1b910d562be85770b0602a48398339832a06ba199d15b0581067628b819c85e725c4065873d01560e4a178c009153a0a4453842a9a24e271c14a932b1b5109d667a84e317f5085e19c858e82eb09e413b826b06b2401c75183d9192e0f6457383d90a06324c1f587d10e8a20640ba42058c0e30ca101c2e11c620d42033c06713f507564b88fa7262906de1e8904c834f2b4489389830526302c2828d30833b030c4e741998192038a0abc303188d05560348880822b050c1c486d705e5030e8938983054230b46d485051b6502f66d68cdf053e358205cca6f043102d664c8c3d053e31b2040c76f0102051c1ea80b506ee0f5c0ef40b587aa004c04086b5182a051c01b88ed07ae45c4332899481071d2484a408187ae004c35a80371d361f0a031c063132901ce03987e1200e08240328f750d36197c4b482cd1aca19bc8fd8f11145e19e46b140738fc2273c104806507b6004c1d08901105a0ecc49f401381021cc44e8820300260d7c040872d011a34540a5900b00e647e490a852b1cc901ce009835f0406052c1d6900b011a020439680731a2a1afc3638285007e1dd40ad834905161472039c203002601cc0c74081802602d42af88df02f642c43378d150fc20aa43b2835f0406148c04685970b3e02e41ce83db076a0e8404080bd078e40fc8fa8019026a) (ReplayFast.packedGroup 6 0x463c0d341a3858600cc06080fb044e27cc006823f07a20b0207dc5ef018300cc16180e307ae3fea019c64d1cb2038c16183d7217a34cc1ec85ff018200cc0fe82010c9a19bc33886c10d8a17b484b84c316e22ecc5da8997061a1c4425380fb097a2862060c2c3006607f483e4033830a0b0c1eb90bd05860f6433780330c9a038c2ff82c3041a1b0433890970bd6122c0cf81a3050a09a44428987131e0e940bc40338c9a19c416180e30cde17ac2f785c300260f5c1ec86c509161254019816701821bf2019c5e30bde00cc1a58130818317bc2f583d707b212541e886c50d72004c14585e30bde00641a580c11e651256245851b027e49dc4cd434b81aa0484156828512da23ac49989bb131d0b0e07182c30c9a19c42f785eb053b06240f6839d07aa0ddc0b7c3f302af108c0b7815705390b0e33786c5092a0d2c16181750bde2a6c07181370d85125616183db0742038c1cac7d50de50d961158359044d0b0e161834b81c61ffa161c0370cde38f401a86210d8507ae7fd9061008600fc0d389ce81c719bc071836f182a1ae40f5910b04da0b0a0f5c0cf01c6049c0188c1506ce01d2071c0e30cde42dc32380cf007603447a7909b0d8a48540cbc3d10589038e33780e3032e27cc24781eb0c9a3ab42e580390bd6122a0f5c0cf032e038c5fd8a3105e201d436281fd242a0f6c09a8e65075e07ac24586d70671065e0cb80cf06960d946f780e307b2354a1b2c9f31b46065c11f80cf00e6123c6f7864d20ce172c2f1882507050d2e0098364832f123c6f780cf0026038c5fd835920723a6c17b89c4830b1cc43374149868636244cd40e3806e38fc0f6839d019e004c74d83d501c60ddc47d868281c7123c0678bfb006e38fc0f68075079a0f541eb80e320b20bdc63140758ad607245188ffb05e201d40cb87310d820d2c0a489f31f6211e423b8163030a031c1ca850b1da60cc4201c403070608ec13f4403906e016c67d4395832e1cc41a5856b00ea05247d881c91ff627cc23c847702c6061406486c12132091451985130a6214cc3088239070603640fd826907b234621c1c98f010e24ca0b1c16319b106161a58149032e15ac36281c91ff601d44f98467080a11dc7d886c116f21cc41788a31041a0612134c26915dd06164b88cf5030a054c78d81fb0705054e1ac827f02a615643064383a1a2259478d843112b621fc254887a869715ac0cb873100ea17ac36c81c905e23fec51886eb0dce157c36886d308f238cc0d7907309560f3c1c68428835f004c4e7818f0696249a0a4c1c90ad6065c03a82f11ff628c40d783390dc63be42b581c914623fec1788075032e1cc40d783390706004c17e872d0bd619c40318149072a100c49489531f161e0478044038df63eac4a8439587422fe449e41498ad601d40cb872d039228c47fd82f1035e0ce42f586710db2196c1ca8149010e255a1cac3a117f2052a031c01300c50e0e1c180ce867317ac82c8fa91c66123a0d7c1c90ad6065c398807505e23fec51885730b0606bc839833908ee33641c1820d09bd0e0e3718ef88673033c7fd41af839215ac0cb86c516f21cc403a85eb048a3fec51881af0ce245d417e801300c6274405485830b0215cc25a84a301a232ec9808531092a27fa031ca1100c6252a0d7c1970ad601d412281c91ff63be437184df07a24c2a0cbc56b00ea17ac0e482f11ff628c433791fb0bb206bc0cb8dd9238a479a0cbc1c91ff615ac03a866f08e22de41228196835f07247fd856b00ea19bc2388b791ea219248fd857b048a0bc4518907323ce28cc6ec8197a13216844ea40758ad60724178807514620e0c0d781971ff60e5419c85670bc60f4467a80cb015215ec6e48403068a067c0b985bf03a9100e0b88bff23110ce67fd857b0072100a0d7c383072a15ac0e48ffb032e01d41788a31035e159c0e48ffb07060e542b5819700ea0bc4518857b0b7a41cc6e483388b7b0f6c39183ad23110e0e0e483950ad63fec0cb857b00ea0bc451885df07b616f483985830e4617648c48383067a137a2efc0750b5208322ecc57b02ed16f61a284de8b5315ac0e4819700ea3fec2bd866f08e2166423b8bfd19ea48342014599840e47021cac07503923fec1ca835b12e20d6478d856b032e47ec11f8b1b104a25a22bccffb05234834148439583920e520cbc1c9032e0f6426f819707b215ac0e48ffb00ea25c4360835b06b23c6c0fd8968832f15ac03a81c91ff6033c333866908ee11e4360872d0e620bc45188579068a0cf483981090e160e0c1ed820d033e065c0d184b902e633ec0bc4579819e266c12b8abd09721c62245c34507032af44cd407583923fec2b580750b3201d40e48ffb0ad60e0423c8402870307242b586c12132167c03a83450af240e41ec83cf068601cc7fd89f3091e368c5fd82fb047e413424592b115b205e44e7824924dd01d62cf81c905e23fec518856b00ea0f3c19e85bd0e5a0e0424783ad0df90e060638667070216a22dec59f00ea0f3c19e81c91ff60bc4518856b0cde16f41c0c383070238ca2dec075079e15ac2cf87bb0df901d60e4859f00ea0f6c18b81c9071a01cc3fe8943010e279a03ac1c91ff600e42cf856b07b2146c31880748b53042434345a18d461abc6b3407583923fec009803907b229a409381470ad607247fd857b0af2)) (q (ReplayFast.packedGroup 6 0x108c2ba86eb0a1a142c7d88df906723b4408b886901ce04141214081873e1b1403281c90e5a0f541eb802700de0e741bb81ed006e05ac27e8081084607a2040c011071e00dc1ce816b09a61ba43a481d90102025c156827f0115025e0998105030a2342045c03702d6020c28886d908b9020614291eb01fa49c41054065873e0f541e683d7004e00dc037839d010240b40458e8502ce332470c816b0a6a1514020843300ca1cb421b406580ca0a8c0a2858b07da4912040c1df073e0e7403783d507ae009c0e4815b01021cb4032814506f60df401b816b0546025c2cd84fd06ee07b435a861d171227544a892710d4212bc157827f126102060328733073e0e741eb83d502b6077c0e4837b06ee01bc013816103da00dc3a48ff902d613f40b792710846396c7d891850a1a142c04085491bc619ec2054161873e0e741eb83d500de00dc0ad816b09fa1ba40ef81c906f60ddc0f68f69058205bc2118563089e0b3c8ba91850a161b1425688690209056e1cf806f03e61dd40ad839f052601bc1ce81f307ae0f543ba855b02c213f400982c103be07241be8377006e07b40b784230ac646141af86c50a9e0412149c39f00de0f5c1ea801303be05142b141f3873e004c1ce81df03920df403783d507ae00dc2cd872d06be02ca0efc39f00de0f341eb893f205a022c4c5413b87520a92073c0e70ab6148a045d0df073901be1cf83d507ae07b401b806f0276117c71f81f302fa1b74045830f17c62cec1498be082770c4482d81de80df0e7c1ea83d703da01bc01581de80df07b422f81f302fa01bc09d8cb083e707cc1598bed0602320a159c303061e2f9211ac235054a0a842ab8b5706062d9a152cc81194e0c0c646429b8d7e3c4a14bc2ad026108d663c850918d508a6721829a840b023465241f398f612ec5f3417d86ee135a0abc0230826467a09dc2b3194d039e0b082a481ab1b047ef408b98d631641498b5881130e641a94077803a01aa014c26f0409009e1cf81f303da00dc1ea839d046a009c1bb802b106a3f2c22f8aa5005201da015c39d06ee0722013c235073a0f341ea83d7006e07b4032802b0b0e117c0138adb0b8e1b443758157017607241bd80ab0112077c21181470a1a142c01c8cd51ed21874073851d059204ec2a4840b083a04d406a82ad04fa022c4b28f471265022686f90271d0a105c1f68e190a6a0224067415788be1ad2015c23507aa0f5c0f981ed006e055c41a8fcb045200ac150830902f900ae01587da82af07b41ea8156846b0f54360814483e700dc03281f307aa0d84315873a83e717942f485c3006e07b411a8dc303e6055e1eb815707e607b20f9c0650e7617a42f282350bce178c35d862b0b7e00dc2e18dc3073e07b401b84f303e6386483580130972033a0f9c39d07ae07b400a8017047e07cc7b4836f00260fcc045834d11c108d62f481ed0bca1a0c2e1803705ea0ddc17b82350db600dc2cf42358bd2178c0f685e50d060ddc67a8296813f00dc0e383b905c6027c1c9402d881e017c35482b5055e306c5eb8cc519fe00b4124804b0bfa49fc11a426184d209821ddcf3f1f2105c60b580ab1cca162c01c9269250e05c438283bb0aa10c26184830f06023532184cc1d0606304a03bc077061e2d2c60242258b16163a015c02b17520c045d7402b861e0c245d14029806e3a8c22f81ed0052110c5a58295174e2efc5e2802d061e2a941e58ad3044a2e0c126845b00562f0a112c26b0449110e22f8029006e3a8c0f68b9116c22cfc184830f170e2a941e5822504f209ac221402983da0a4c15082fd1a8a129c6078dc50b86315c0148aa50606370c69140299d4634fc1e580291611129e17e8ea31a7e0c3c1848d2b1a460f2c5848225005300a4120827904d6350422d8cf2894702c40538296892f17ac760859b1ea24b4c1dd91aa892b17ac72f824505ad123e6498c9b15ce325c636862d1795082e10582428917192438641cf95fa37c40e744559a9e0c0c6a4443984da43f2040c01108be020220cc03b1eed0cee0ed833b13350e96332887c86d72ee433289b086a70a3416b431ba1fe2a6c566430d801621e217cc34f25510b9e19e899a858708440348972858306144394243830a221a104cdaf048636a20f5c03b06c9076e4639198836f357c5878d63048633e20d1c6530c8e32da0c2c1a3030a0194261886d087221720d1c1ed0df60614736889b0ab601a443681bd240a225c2838781100e21542d285a70a42147c2a981db1ede22542448675246222620c2c7170c8105d61558b64828328ec18d8a9c8013002451d82931539038e27e92d30e5a1e0a060c30f168d00ce1738b850d6e00cc1498d4d0602356a019c2e702822eba008c2c307ae030407182c30066266c24790591ff614e42638ad10bde08ac0ba801103d60b9c0db82f881830b0c060907d041207f417e80c500c5030633786b905860f5c060414185ce1f6c1808ba881f705b495e835281830b0c1e8803301c60b0c07d80c1034605d433783b50e5a061436289f3091e19c437b864b0c920b040a08b8b174a0dac4db414185821cb41da8a3d092e385491e82fb0436050c0a085850b1a0e941fa84191bee0c321d2ce391c2a125c39683b515463554136830d82962eac49e81fd168e2b343ce818b10c90b061c6904d08aa38e419086cd139e) (ReplayFast.packedGroup 6 0x2d4016c02b004e0f640168011019e2fec9478cb7024e02f405584bf01a200f4028806500ce094c218841504c225fa033c02700560f441ec802d0022368c5fd80cf024e0144032811d0ced019665b86d3050a189431580650b9501460168027002232dc05580d1007a033c093811d251e2fec1ec83d100561b4c03385e5066a01444e98065851a0bea028ca8d0c6500b61ec83d100561b4c013844900a232dc886829f015604541c58389072e187405e80e300ca00b42f2833509f6275430286070de20b1c08e836f12e23da425f827d01fa18e41008a33031e01bc0aa84b3131100b601380bd196e02ac1ec825300ce3da40ca84bf02e610c420a8261116625f46af85d30059019e0138253017a0f6405d8073002607f409384bf02e610c420a826112fa25ec471892f1b3215540c58fac80cb009c0288cb700560f6403382af00ca1aec1744067804e014465b802b0da6443414f811507160e24071861d072e0f4436485e51c06188c71d84fb0b1618943038163058e0cac08e8067097d038e22080e2822b009c0288cb701560a7c88683d900561b4c70d8e5d1caa49e408a80e38b8216142c586e680a300ac01385eb08f211dc23880511cbe28c417880e31c6605dc34f872d22ed038e72f8075048a0f44045c1e30589014602880b3038e01d2028c47708f200ac2f583d907a2009c5fc8f5109f61b043988c7f1f620c9c0b1853d064a0144519851300ea346484c853503fa060c0a982690511019612090ef106d014672f838b1c6500ae0158011004e019427e858b028a0f44028859d03fa022c7fd8477256200e48398e8f1f4e160c7a9408b828a01440fe83d907a200ac00880650a22162c09d808b0166026c28c8e8f027e14d40fa80b1055a03dc7af8ed304fa0bdc30c882505110146032802b00ea014404dc0b30c9a00442c584fd004e11dc231846921f616141c586d501c616d2028c02b00ea0044032858b0a3204fc4568065005600442c58e8f0a5e146409f814700ea02cc09d808b028a08341ec83d10a2213f401383e91c664b4c04b815f02c204c4030825b07fa40f404d8051058e1ae45809097106e23ac31d81e112c9058609f903f02ca370a0afc13f0276022c0a2820d00ea0f64015801100ca14441768cc902620ab413e861906950516015801100ca162c27e813b004e051403a81671d1e058429783db02be0dfc36a92d282cf11dc0c441618b16146409f83171c3206220a2c0110b16051405983b303e207bc96b853507e23a3a0a2c0110b163fec958803906cd019609d808b0056009c032814502c20f6c12b8a2b00ea059c3a682ef241a0d120b0c02b0022051423b846708f201944e7813b004e058403a8e5f071602cc52f84dd0b0a48342034161879e00ac008814508ce11e4032813b004e40b42bc80b31cbe0e2c488414580ca009c0c440658276022c0158011004e0f640be864d00ca05bc1a28a6907fa01040b0814482df009c0b58abd0e990196008825702de08340648a6900c905be00880b31cbe0e2c055846708f216740fe858509ba3da427f816e82fb04ec015802700ea3fec0fe8cf5052105be1a282f682cf0ebc472415f87b60dfc472413b811600ac0088027027611e4239858b1ff619340b080270312009c1ec815e82c3497c749415f828a067c55e83450e9905162ff828502cd04ee01381451ff604ec1c59279002e22b209dc0270056004409d81451ff643ec4c2808b07d2390c969809709720dfc0c483d90bfe05846b68345033e057c7b292931f8e059c92f863882cf425c134817882c3273c01390131a650516015813b0022119c0a28e5f01560e2c33f81611c6615040ad41618a76056e00981951ed206c41ec81b4828b004423884770276009c518807505e21a7c86f9325021238ca09dc013004e15cc2c08143016601d47fd81f906aa0d6c71a40b38b0615dc2be85730165022e0158011004e165c3978589011616642388ffb130a0d3c1f480b387124b4a045c02b0022022c05983d90f8a3672059c08b08b2266a04bc0ab1ead022e015873123f61eec00885890e5e165c013808b068a146c04b82010b6216bc2d4864d0cd63a4c90885ed14d2423c90683fd130a11f4218843f0dee497204bc08b0a360d1401587310f76004401383db0f8a4b0c84882dd0b51022e01383d901160a747fd408b80561cc43dd80110b1201cc397859708e233d42d982fb0a5a14d474282f90b5100ae01385fb005500de38392788057009c65b802b06fe0f6c84f80ab006e04fc01c8f69003201cc009812703fa389c25f8ac1070601be3d5826304b901961a2899a806f0d1401383808057009c65b909f1cba17244724027873e00dc015839f006e0f541eb81ed02de01bc1cf803703920f5401383d70db202cc0558f690026117201bc06f073e0f54013814507ae022c01f839f08be00dc75183d5004e051415183d701ce3da428e813f027607b2013c065073e0f541eb81ed006e1cb40138ea308be01bc377808b012e3da406780e78dd212e46124097828e004c74d816b044a152c7d7831e8117117c0f690c102fa08d2040c2ff0d91009e040839f03920f541eb802700de49c435a856319aa13a436482af05d102061cf806503b2072401383d707aa1cb400886c50cce0e3c040839d06fa0ddc0098669006e07b4037816f24e2)))) (q (q (q (ReplayFast.packedGroup 6 0xd22054c441111d026e70d8568800f037c00380e0811735a41508bbc810f189439940839f1a386a033c013123501666b28daf0d4a36c2028c1eb065a0742016c02718da016403380ab004e00b40288011002e11dc23c8e5f1456193404383db0106026c817903913360d0c1228f510e621b040fd8383206a40cc7508eab104e0ab44d44083804e01640338051010e297c00884711456005c01680ab00723da409a903f0a0204f471980831fe2266c013806700b2014451583db002e021c008847114be00e40558f69005a04d481f813d0a0238cc72f80831fe240e401b8073082e1ccc1c186c103f50146016805900ce02ac01380b514ba00ec84d8fe30026014452f80a9015e0f6c959808b0caa195c059920d027a187424240b38b1605741c39088815f02ac7f1801300e6426c013832d02d6389c0b8858b03420f1c39940a980b2019c01380b5213600ec05488c103d638741118c3f03a224d2054c02714be016403380ab016a3f8c84d803b14ba00b41ed92b30b82172432a822b01520cfc1bf82b1026a0bec0a1861c8153016401380b500ce02ac1ed92b30b8243fc32a85c90b8a297c84d803b1fc6014452e802d01c60e1415582b1039a0a0c09a82750d8e3762045c2dd2566371c05a408387b60cc48dd402d804e019c02c808b016a28ac1ed80a9034a397c01685eb06623ea412d402d80b200c403380ab019601cc013808b016a28ac1ed80a9034a0d1c72f8417002200ac0308ff12072020c01689cf00de3fcc78f89d0805b009c04580b5002202a4033805914560f6c0d2802b1fe240e4041803101560dbc2388e5f08f211dc2888ed31d1e036429982c7077a00b458084c113a9020e0b58511010502a6013806700b2022c05a802b205e14fc1b78149002601cc013806700b228ac1ed90390062004436c8245035e0b1c4cd920701b1026e2f591671269022e0338059004e021c04583cf03d60f2c18a85c10bea39747c68ec92136177423d408b81560f6c95985c121fe09b455680870ca61a8464c8c97189e173c158839b1795021e5158def07b5019e02c80270746004423b8471089231b46a88c3d192a324c8858def04820f6c0338ae704f609b464b8c4f0ba6103c35785fd099e186a033c241004e325442b80230822019c627804900db435c03640678482009c1378c9706f20ae464d4059804e021c0138a5d14be019c02c8017031217bc00881a101163f7c39886c501363b242c582dd016204142a6409b870e11f41ed804306c9022e013805903121da405880671fbe1cc436281050296232a033c02700b206240338027010f1f5463640679fbe17bc3628137026600d454d80b11c7a0b742eb4059993231b41508b5a805b1b0435c919d1df1005e00b81430056002401d80a90032160c008802d098a38fc8858def12e201441e481cc80a32c740764017801200ac008802d098a11e495884770bde009c4e7885300a217643968731002d01462cb859b002f00ac008802d0012131423c92b1139e00ec00b8fa7023a014200bc02b002200b400480171c7e442c6f784c51cbe0e2c1e492b6802f1ccc35c801680a3004423b802717d1005e004802b002200b42628479256211dc01381971269002600483d100ce00442398051004e016427f82ed0daa005c52f92d280b3002402c801787a20e8400b405986fe045200bc02707290026013802b00a20c541ed80671c3a010c0088473064200b400b821f038a1eec8fd8fdf0c9228f4004822902860bec0e5873d038e01643978fa50a6614547168b5101d20832037c8dd010e249a02cc027001228f41ed87330dee01cc29485af00b20b1200bc027005601440338e1d0086004423484730e5a1b0439886b90cce022c04d8109247a005c51e8229015e0b1200bd23d002e0044333915b01624b4c136856d00dd026e013802b00a2019c39686c10e621ae4045801105da3be470e828b088d022e0088667062a0f6c70e804301160bb41758ef90032102411d86110506151c03d903d009a3d84106408b802204243b4923d147a390c0a1808b0399019e015801100a202f41908315005a17bc01389cf034e035432680b31fbe026c2e5872d0e621b1435c834f022a03f4175837f1bc6025c03383da81fb009c01580510642004401680bd139e069c04d811506fe014401580270642004401680bd139e069c04d811505d617bc32685cb1fbe1b142b784050e5a0d3c35c87310166035418a83db0276019e03382ad01fa0f24090853681fb03f41dd83fd043625b426c815481fb42fc07e84eb001a11fa033c2c7047a0ff40df80668277009c4e7828b034d045617d80170ed102f62c5933a81371eec362805105da00ac1908011005a009c3b480970b16026c1e88934813700ac028801105da1da43dd86c5012e162c007908501621ae439885c905de0ccc136806f9e66019e1ef854c80a300ac008802d1c7a4ca402887bb0e5a115a028c02b0f5a38f2016ce530da60c8c92c8ea30e0100ae013802b005a3fec84f864d0166004412285eb00ce3d4427d84490bfe1b0439886c518fe3ec484b809b0b160c9404b8b490a260b7429885330a6a1844156823903ea0e0c132825f1ac233041ab8cc6805b00ac3698027005a014403383db0d3a28ac03a83b7075e4b0c24584dc80cf0c6482d40658d521abc6b24051804e) (ReplayFast.packedGroup 6 0x1c846b2802d003e2ae455d82af196e00a46d786af1b5a11bc09584908197007c4ea4065803e2754013806501530abc5b24065804e00b400f928f055e36b465b8065005236ba047c027196e0454162407780ee007c3994077804e007c4ea8d65005a2ae455d85ab00e608042d8867d0d4e01946d88daf0c0201dc04780a91e0603cc70540a9804e25c4328869908521cf405481a2811f1644489865080ef009c00f89d5005a19f40328daf1aca1a9c6d882d300e60b340678bb916ca427c15a82af0b462ab45ee8d0f081a2c9486c860f10c5007e013869b078603b40168d651b260f4400f8077164a023c065909f155a36bc132888504da343c2fe82308197009c6b2836f032a00c405585f9155a36bc15f826504da2212047c02700ee2c9400f802d07a2359405f8bb906de06545ee80ab021644a46d64077804e007c6b28077017e044c0838bb91b5a2f7406786c715fe029c224820900ce138a03bc02701da364c6b2826300c2007c016869b1eea1cb455d888500ee2ee4067808f031e01a40a5858b041a126c2ad80cb091a085c2fa870a811f23345ea884d0ef6075c0e98fe9031606f4452885d21be21ba03bc01f0d363dd444e802701762d940768d931aca098c00f802d0d363dd41e18069041a061c16d87a50ea62c2c03b8bdd0092019e1568d0e803f009c01680ed1b26359434d83c301fe023c10a80d3050e007c0338c2d007e394c6d980d5164a0a6c1318db105b61e9440f863f02da43946d78d0f0bd209bc11340d5804e034c07f8d65005a1a6c1e18121025a2ab45ee86c91b5e3784062c2af1a1d019e013808f0d3600b46b280ed1b260f4410a80d3050e007c5dc80c500ce07f47ba8ab91576051c0a7814d0316273c4cd8063164a162c0e884e912262a6c077879307de026a033c013005a07f434d8f7500ce01bc0ff401f804e03fc1e180bb023a049c1538bdd164a1e8402382630ef60b6c0eb87a5003e062c11940d3804e03fc01680ed1b26359434d83c31a6e2d9408e812b024e2f746d68b25014a011c13182db0f4a1e8c40f875901ba12246d886bb1b5e105430f408f804e00b41e880ed1b261a6c7ba802b0ad6427c3bc8083020a0cec09580ab13361b6401c80d1035e162c2ca847a8117009c0458db280eb0ca47ef4053804e014c1c6864d0bde3f7c1ff83290e6d014e013838d008203b419e8fdf0d7219342f7871f0aca03540168011028e273c02988e7016609b4163836f0242025c10683dd098610bc77b4053833e02ca020c0270bd6394c03a8ffb21f626143268f510ce2023c06c80d3026e068409983870dd60cc41ed8c7f0dce1b1436086b9012e1c2c08b86cf0be2010428292311c2e05a40298e20826f0c94183413380ea023c0698009804e002401683d11d91034e01380d9011e394c03a8ffb0c9a17ac3388f510652261487d86d9028e077405880d308da273c61290910662004c2ff86c1005a425c0cf87f1050a09a41ef888081b3009c72980751ff619347a885eb0ce2023c287850d012f009c3628009034211f2047c0271ca601d47fd864d0bd619c47a88329130a1b14047840d0be23c5404b850d0275025e013808f081a17c472980751ff619347a886b90d821b142f583290266009c0ee909111f2067c0c4408f804e394c03a8ffb0c9a3d4435c86c50bd619c44c290fb026e077405880972122034c2b883290e6e3b0439483bf01b213540478fe681a719342f592d301a631fc74e40978a1e143404b413b892e1cda09bc0271ca601d47fd864d1ea21ae42f5832902670d4c39b412991361fc426640d9804e08440c44075804e04a472980d90cde3d447b18a3105e211dc23c86490d3e41cc09980750e7504ce013813d1ca601cc8588e19241a0cc48e28a351a32049c8c081b88253009c72980d914620bc409b8129026504de2f585c90c92199c51f850d0dcd04ce01385eb0ce211e472980d905e228c42e586d120e604cc03ac075026b07f40164133804e036472985eb0ce2119c17884791462172c368858520e6372436783290e6e448c3b890cc8253009c4f9847908ee171c2e286b90d82394c06c82f1146245847d8816302ba0cc468c90ed0266029c09482c5075a06e2099c0391ed208f41b14129814e372416287230e19036672985eb0c9a036472e80ab0ce212547b481290b8e1b04194873722c23ec419380ed0a1606cc29e84031da504a601380ab1ed20ca472e80390db206444138737002634742a886e3035d045601d8fa68213009c9978ea31b4e38fc6d7803b044609046b181151b5604a4084811d024e2f6c47c8b2300460db485985da8253009c71f932f1b5e358c14a92b71a690456013932f1c7e36bc6b182951a6a4adc013932f0256325a084c0270076088c1208ea3265e32ac71f84df0156325c6498c991336042464a898d089a006408a83cb255e1ac409f8c7c822b009c64a80ff026a2b9c15a82ad02ae0de46294109804e324c64b80ff023e04a42478ae7055e055c62740b5804e084405a4105804e49dc17340fd804e32da076c3d9005903a6013909e81cb156c821831c81c700c45e040df8a663e8a066c46b007a0332069c28f22ee386c06940d98bd64942065c5f92086427a059c28304720a1410e870b09d502be0bf817b1d12426c01d81f7002602bc1e0868d0a4d02be0f280e50d1a)) (q (ReplayFast.packedGroup 6 0x93c02580ff00c232640248bb90262427c050928311fa2c2c06d840d1b52061c0ec8e2f09ce023a024c02700462f7418987991006093c2fe80ff025636b421d86af082a30b416a861b19c617447298db28047009c0278022805f093402489228047009c064811d16ca36b46b28015056a1fdc6d84015804e35940138081164a00546d480571b5a10440118071005e03fc02d8bdd026201740138b25008e36a46d6841100461a6c6d784310d92099c2ed82b9055e1a343a78da11a6e26043ac80a500fa0e9c06d405d804e011c34d86bb1b62122405c85db0e9e1d5c3aa875910261fbc3d380e107c216e426582db014a1a2c1e280af1a6d016e0138057010201c406380a880af009c00a8da901022c943638daf0d7e35946d8862d17ba013e0928c98807b009c13382591b5e441c6714015804e02045928015014601c4017804f01fe2aec01e805d00b6015c0628ce3013632da062ce2f231e037c5944057804e2074051403d807a294411f86c90b7e13b41fa401580e200bc88180270d8e028c01e8d650d7636c46d68081164a01c4017801500ae11145ee848912c602e6013826304b2364c6968ce28147020403880a30153009c14b8b648147009c02784ed09c902060138081011b04b464c408181022a0c0384081804e01c4157896716c901c60138d0f00e22c944b38027010236a40178e1d213d02060138d0f011a009c6d78071164a35940518bdd02360484091808116c9028e2e9869b073502360138d0f00e22c94027808d196e305484f408d804e343c0388aad164901c60138071049a3592038c027005e013c0468071081a02a46d48e2f014636bc20a8dad103a427a051c027009e38bc051909e8153009c34d80ff06e210446d786c71b5902360138023004236a470e8ce280e3009c07f8071233e36ba038c02701fe359425280c4805f009c02780ff048235940468ce3213e02a46d7862b0c5e1b1c7bd8dad1b5217840178071164a1044064811d17ba011c2ed80b90e9e1d443a287d307c6140c06882731a1e486406240d1804e0bf46c98dbd1fae1de2064c027193101c6013808d00e102a6013808d213e259c013861301522f74046909f196e02ac6b2804f164a0a041578db10c5a36a401e80d08153009c04680c7213d0236013804f0d3603fc0648b25011a36bc054826b0196343a046c02701922c940468b6517723594120804f01fe18bc1378e2f1a1e36a43638dad0262104415a88631b620f4c3a740a9804e0324592808d16ca3594027861305060ab45ee813109da38bc14d80a88193009c0468b651aca1a6c07f826d04f6343c6d7800b1bc22f7415a81230d910236013808d12ce2c92046c027019236bc34d80ff01a636a41b8808d1a1d034e06980c9009e1a6c07f8e2f081a009c6d78d6504820b6c3d2881f0c3d023601380c91b5e359406a811f17ba1afc04640d5804e008c0648daf0826034c6b282410d3603fc364807d05762f72069c02701923594027869b01fe032c687826b1b260f1464c8da102560ae436440cb804e01846d78241045a17f41b88819050636a43cc8e2f1d46200c206832f0c3617446d940c9804e3594120804f01fe18bc556826f01462c946878da90092008c35d86c71b6236b490c84110f1d031635d8db0815336a4046c62d1b6101f616d90c70bb5013e01380ff065213a46d6804f19c601f45928021011a02a404781871aca32dc12c809b0d760314063c11d193103160138db10d362f740238489000f01ac3a787550e8a1d6440987a721b6001c2dc82db1a1e0e9c057c2ab1b4102a6013804f213d0236013804f213e009c0ec804f19c601f459284e91b5a112434d80ff196e023408e8bdd01361aec6d88489000e1d743f780690991026e01380211b5a1a6c6d786c9082a175412a80c4811b13a477e407d804e013c038c967213d013e013804f0652112407f808d164a01c470e8da923be441c0478daf030e2c4c1338d6480e3009c0468b25009e13a46d68329089203fc1208d65013600dc0478187015201f46d48411162601c46d7874f0d7609bc3a28db12432343a03ec4e90192031c065847500fa38b440780af01c9032e76e862f1ef238847ea81591c2d02be0138329101e1cdc38380ae80fb0d7488f8c0100fa0c841b9409b804e023419484e915722aec5b291df12260a6c7f380430bea1b2476e80b1255a162c04d8353006e1cda046c04f0652032c046808e8197009c01a84e912ce11fa054c027030e13a422480ff1d4608141ba8da923be2c941208b130211023e013803712ed01de1258b7c80cb00d421c826d0b7e089a01bc0270786007c01683d100ee1c5c032803717722d9484f89d5004e36846b28db105a60b3402c8029155a343c59286730f2a1e5c3df87550756218c1b4840d0eda456a01bc02d07a2019401b808f006e00b41e88065261500de013806500ee00b41e880ab006e1ca4299854702b636c43978d65003e275416986a71b5a04ac261820c80cb009c03b8717005a0f446d080ed1b2635941e180651a1e092c05480cb01560ad47538bdd06d243643de83aa8197009c054802d07a2019465b80cb1b0a3f8a065c0a7057d02a601380ed1b2600b41e88da100ca343c6b2824b00ee1cbc38b83c316ca0ad45ee90d90f2a1efc1d589d106d2052a032c0270152009c065806500ee) (ReplayFast.packedGroup 6 0x36bc36480cb082a22cc21d90dd089210c41f385d10251000e0138003003a0014158811516c9000e013802f164a343c011800b1b5a3594353802117ba04645ba86450006028469b8007177100be0138d0f0046006c6b2800b1b5a1a9c00e8035155a09dc6d78d930092368401e802f17b900f6013803d0b7501261e28076807b012400e4023804e35940058dad003a0014088810b09b22ee47d38bdc8037009c6b2800b1b5a1a9c010801d000a38746d4801b0222042c0898bb917ba2c9418d8419224a441c2e68449081a00046d7401b804e007470e8da9001636b46b286a7004219d400288830d920ec45568227164a006c20884a48017009c0118b251aca002c0868bb9020e2f7400e803b000a3e9a005c037004200141868005006e224c0138d6505a200dc002800b0d8e22aa005c0271aca002c6c983c51b42008c59280051b5e0a0c15b8bdd0c5a36a44ae802702e9002e0138023164a3594010801d0cea00f413c826b00b2343c005896a807b008400280370619008e01b8027003a008c5b2803d0093001401a8fa6807b009c011801d245e01946874023804e00746b28675155a36bc02c85f7004609dc1368d931a1e00f46d9816d10361d1493d403d804e007401a8aad1b5e09dc6c9826d1a1e00bc5ee80b1009a205c2fb80051ca6394461682fd0646361c798927b217e1e443cc82b1090e38943e08da10b720b841e2865c805f009c00e83130f221e64712880302da36cc7298e51185a0bf41918d8702720b942db839a8047009c33a801d155a01646d780351aca001411382230b8217340118bdd005e0e6c687402f80ca0072011c04d102e45cc15682b11ada456a010c027048235940108023007a2c92011c027003a00846b28241000a008c2c98d0f049e00ba011c0270046364c0d68241000a0074010803b012a359455c8abb009236bc12789f91a1d0126120801d220e0082011c0271aca0994131824b1b5e01245924021804e35940118b250042364c132824b1b5e012653b8d0e8043009c00e8023164a00845ee8d651772040c0138ac5177209040028a9b048e387465280c31136074401b875e8047009c6b28241003a099c1268daf1a1e17a47df82268043009c0108b25004e3594013824104ce09346d78d591a1d0086013801d048200846b280e3004600be8838dae8047009c0028241006a45cc0bd804d0132158455c8abb049e465c6874021803a009c6b28b65055a343c1278022803b009c671801d005e00840248b25009a427c013824115722aec4088daf0492097c0258d0e8093009c12c8d648043009c0178cb7213e00842ee8b248043009c0248d0f01920074251909f196e35940178ce3000a2ae455d802124321e448318f690f1236a4616929b0bc236cc10c82fd060a361c4b8804f03c64a3c67a861d0716387a027c027213e00148688037016a13449474049804e00741568cb6808f127c359402f804e00bc0248b24805f009c6b28027003a32dc0338027003a427c67182591b5a044c0108005094a104476d8da8803b009c67180e91aca32dc00e8b25004209640178007804e35946d686a717ba041c055867515722aec003805d1b26011c68784a502321054208863d1b5e36a4147805b08ea11944c94047804e35946d686a717ba12240838675000a011c24c80ce808f230c884887e800f009c6d686a70912041c0238006805f009c5ee8d65003a2c940838ce304b2008402380e9196e02ac0028061030e00bc0358d0f0ea21e24066804f1b52364c2f082190616015a030c02717ba359400e8b25020e338c12c8021008e03a465b80ab000a21740668da90bc218b46d7805d1b26013c68790d3094a38dc3c8840d0fa63da40138da9000a30b40a8889b07ca28a422486c709f1017601380050316015e7b48c2c809f009c6b28bdd003a2c940748005196e03346d4862d1b5e041c671825904e6013c3638882809f001434d80ed0f5d012e1388d92809303a400ac031002900760748031004e00562fc8005804e00146d88d65002a427c02786a7103a36b200ac0271aca0054687801d049a093c5928023955a36ba00ec02700462f740258d65000a36c486d87970eaa1d6c02786a700b236b40249107011a0072024c0271b5a09ec40e801d804e2c940118bdd01fe2ee409780a1161600dc33e80db030e083a00ac015004e001402c804e802b00540144005804e00540028d0f003a00a40138daf000a343c06482af16ca04ac6d68d650d5e013a00ec027000a14ac6874005804e3264013802317ba35940258057025a2c9412690d7004e012402b812b213e17a45dc812d164a00746b2824d0c02008c5ee804b002a03fc2ed806b081a1d1c13c8d93031630b40028dc480af009c0248023002a015c098909f04f61b2a02dc0271051015e0138dad00ae009c0938b2519c600846b2824d009218040118bdd0096005407f806d004e10342088e0b1b51015e0138d65024e00dc024802317ba00549978d2d0bd2364c02782d100ae1cd2002c0270bd209340118bdd0096005472983211b66361c11787910f2e38943aa83f9000a2be42ed4057804e0bf46b28b25049a43643ca87b506a2062c6168e5306420e62027c01513a901260138c99004e36bc0248b251aca008c5ee80ff025a36b400585248093009c6b2802317ba0c4c3cb875b0eaa))) (q (q (ReplayFast.packedGroup 6 0x387400e851915463a3c0ae90550e96083201ac2df001100764e7801501da1cc40008e1d002e089c2df85ef003a00d406192b703a900d601685e9033e0004014c0a902f100760008017044e17a42f785bf139e00bc0168e1d041a007400380c3014a423c2419087047e016c068401d8bd216fc00089711cd608fc29b4017807600fc003833e8003005401680010076005c017873113aa109495b82c5038a00a200bc017043a000401d802d084a4adc062870b04720afa00bc00100763a8c71f8cab256e3f8c06780d301ce283406089ce800300b407680010e5e1cb4003802f001200cc04580a501321c1c10d8fdf041a017417181cb0e7a019c0bf880f002e00742418e2d083e02ca00ec00902fe203c4ea818f0039005e2408049231e4a4c1fd4001806a1cc400080750061000600b80350e62275400080cb007a00dc1698058807b02fc01bc8a110d9005e01b809b002e00ca01bc035005a16ac2d785b100ea00dc029848120fa00f2029c5ad0afe195c01380b705c60bb419180c71d2a38b421a918e807b01d439889d5051a1e6c01685b100ea012439889d50d4e1ab4357805717860ad430085a31bca1a6201bc02d006a16c403a80490b5a086c10e85ab0b5e081c39889d51ca60c84052848120fa00dc02e82e30e7a05a44f2807f0c4e01543538057051a03e434c40378e12015435386ad0d5e015c3278bc2806b002410e802f00161c2c00380330436000401680ed0e6608346b6828b0936019c00c402581da0f0c0518037007a00d46a58025183500f65ca8203168100d601a8059004a018201bc3c3006e0a8401a820300c9000601680ed04820f0c10081f9005e0024003800b05fa087410d803301161be43858069056a0ab4058872b01ee051c76989cf00a6028c02b873311ce1a6c24d86250d923dcc2708421081a016c02c8001178603ec52b40018cca198c01e807700020202034c02d040200bc00380330012086c0fc90550516231202ac3a9173d007606b84db22d62e7a005c02f00120d64003805d0396007405782e304361cf40338069011608dc0c682c70166083402a880f0e66063c005889c80d319b40594067a07a01ec106405780ce01b2021c3ad005d001e004802f00ae005c04d838b002a00b4021806b010607f4003821b013d016e03484da800f002418a809b06460c840178e1d01e202f429a8559000e3d84156801fa0fa007c02d80c90749020e02b804300d6002418a802f002e026c1c5802d06460c8417e820d0792387405e80630cca00da035c009062a00bc00a83231546156c70e81930c5e024c059404380ae005c0048321009e38742fa804307ee00bc8c782991db9015e399806b0e4a005c0048323064200bc21e86970bea031c02780bd0ab213c402b406b8e6600bc00b809b07160054004832306421ca4299828d05ae17d4063404b89ea012a033c06b0542019a013c0270105034e013924281a3009c1b540cd804e069a065c0270769030e01380c28193009c12840c7804e0672062c02705e5030601382a88173009c27740b5804e17e2057c027206902a60138850814f009c2a840a5804e3e32051c0271369028601392768137009c5b24099804e268a04bc02725c1025601381da811f009c4f7408d804e4132045c0271d9102060138b7e80fb009c5db4077804e2eca038c0271abd01b60138db080d7009c6b34067804e2eea032c027168d01860138c1680bb009c1c8405b804e2b3202cc027173101360138b0e8067009c1c6401d804e0f6a004c99b009a273c017805b003a016c751918b20da016480386eb002200cc004809680b7009c7518e090aba005c0614059804e3a8c8c58fdf043e1f740d3404d804e016401b805b01da26d471c855d1336009c045830f009a0a8460b405b80b2007601380ed136a00dc01a899b003a0c047298c1705422d1a02cc0271d4600bc008918b0e02162c28c87bb1c72005404b838c80af1284024404f804e273c70480c2809b009c060808a809712c40244003804e000c330803d0d5606da024c003004e112c5da4047804e050201ec027176e0a846b14035804e2e941508d48806300a44ea402f82962742014c65f006d008e163802900bd0086013833a803b009c4da808b08aa0c0c1508ba48037009c0ed804124ed00561e8802c8017009c363879c800f156c9884003806e000c00283368007009c0018db1000a2ae46b28037000e002c35f801b17ba041c0818b2519322ee40188015085636bc0d482130422364c0cd81ab04ca275416c82c3012601ec27b882b0e4e0faa00ac0271aca006c5ee81031772041c00a8b248037009c0018db1056a009c0038005000636c400586bf203a2d942358da90576343c0538d65057a124c27b840d089200dc00d8daf0412174c1278b250002038c85f82d90302070c816880d01260b0a00dc027000e00140018db100161afc80e846108de124c27b803715722aec300841b084e326410881e303ce37ac328400b808e001e0138d651b5a04445dc810b17ba044c59280e3000a33d2001c0270006001c6b24003804e000c0058dad0042007433a80050d922ab41379107164a38745dc925f021e36a2003c02700161fdc6d64003804e002c6d68021003a19d40028d0f1aca1a9c00d8023005e2c9490c896b0f2e1e643f68803000636841e28d9304f2) (ReplayFast.packedGroup 5 0x8436582af000500860008125003600bc383859b1c3a1ca429985470a8648b424e834109e1007e00e801b001e00241ac802f000e00cc146801f01660084384800b0e5a004401840218036003c00e8009043a00bc2e58693010d007e00d802f001e007400380330516002410e80010bae0044136812d207a048404882c700920b8c38488270d0a1a54250401d801e006c01783ad00463f2c2e1801d21362fec17b8032803b003c0118ea3003a273c00f80210002006c01783ad005a04ac01d80130e2a029c5064023803a273c007801f0042000400d802f075a00b40958127004602cc70e90ff004e426c49b871522260742013c01b005e00cc04682ca804700744e7801b005e0eb40078051062a426c019401d801e007c0108001003600bc1d6802d0256007401181eb062a17d40458033014a11ec84d4023803e000400d802f075a00b4093801d0166140c014401da0260072010c001003600bc1d6802d024e442c6f780b31c7d0076281801c803f006c017800f0bd200041d6802d023a441c13782bf058e0cd499786530c021aec84d85a31bce1a640e089cf05da0e6436c870b00ba06ec00b80bb0026073c037401d8002006c0d7400f801e006e0398000801f010c016802f001e000400d80fd01d202ac09580ed0056008404580a5020a399436c847b0b2a06ba00dc0ed005600840208104802f04d4000400f805e0eb4017899b005a000400980ed0056022c052801b01420254074816b0a1e3bec74d4001800200ac0768021020a010407480390169000601680011c3a0074007910b1fc6033c05685890b6211ea007c01d000238745fa89cf001e005c70e809b0aca479c06640178002007403a8e1d17ea005c00a801f0afe160470d80272226013a00fc0011c3a003c00e85970e5e00b410089d500ea00542d885af008e01242d58199003e03b41038023055e1b2c15a8de5013a25b408088848047017c7d08638803f22bc00f805f004648b40588858803f1b2c329842d08021a6200ec00f0002005c70e802f003a001c00f8fdf002a1ccc04580a50e0e120c171804b0d2e0d4c8a3822101e9007e017801500650076017800f00764adc4b8801501721cca00bc5ad0069003e398802f005a000470e80ed002a005c2f98e391ca6025c87f82271536022c007801d03f2071c05788270e121af463f8517008a14d40fa82ad1b021b0492f801e803b000400b85f3044e0034398802f002a38e40458a9b1ca600d4076802d1c3a08340b18f8718fe05e411f896d0c6e1b1c553401780021cc401a801501da00bc00b801d0ae2022c0628006803b1cc40768001006a005c00a802f005a)) (q (ReplayFast.packedGroup 4 0x6c017800f003a001c0528033011600240008013002e001432d85ef1fbe193427483ff08fa3874037800b0df200342aa87d6801b006c4e84005801a00b4001801b005e003c00e8007014a022c00482fd06d2000424087670906223c0968e2d1c3a17d41b285030482028c0088e53004a0014150804d03160182008c01b005e003c00e80070116000400180a5090213a424187330bea0224019400d803a006c0078007005e00cc0068fdf0116029400184830bea002400087671c5a1ccc0e08e8306a5003600d802f0006003c00e800700660a1c052808b042a0004274848108fa196c2f7864d1c3a0ffc00586f9054e1e7c43b40038036003c00e800905fa001c0008011003e387400b80ed00c6028c00184b70bd20e0c000800d000a114c1508070801b01f413280588007007c007801b003a002400b8383003e003c2f98227001a2a6c0768003220602a2001c01b001e0074003802f0066000c000801f0be62a6c14d8009002e0bf403180ed005a004416381250092001422880c8800700740088047003600bc00f800f000e0294019808b00121ccc4ea8707011e0b8c0018019056a021402f40198036004400e8049001e000409881bf003203ac03c84a08007006c017800f003a001c00880470e662754016801f1c3a02940198001025a) (ReplayFast.packedGroup 0 0x36d80150006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28679 : (runProg 6 (evenMask 217) (s28679,get4 s28679 0) p28679).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h60 h64 h78 h87 h88 h91 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4501 u27 27) u60 60) u91 91) u124 124)
  have u81 := (R (R (R (R Z4502 u27 27) u60 60) u91 91) u124 124)
  have u33 := (R (R (R (R Z4503 u27 27) u60 60) u91 91) u124 124)
  have u97 := (R (R (R (R Z4504 u27 27) u60 60) u91 91) u124 124)
  have u14 := (R (R (R (R (R Z5135 u27 27) u60 60) u78 78) u91 91) u124 124)
  have u62 := (R (R (R (R (R Z5705 u27 27) u60 60) u91 91) u124 124) u126 126)
  have u46 := (R u62 (R u45 (R u14 Z2339 14) 45) 62)
  have good : Claims4 f s28679 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3741,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z813,Z5807,Z813,Z813⟩,⟨(R u107 Z1818 107),Z7205,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2602 113)⟩,⟨⟨Z178,Z4794,Z178,Z178⟩,⟨(R Z1038 u88 88),(R Z6366 u30 30),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1993,(R Z7349 u16 16),Z1993,Z1993⟩,(R Z2811 u23 23)⟩,⟨⟨Z354,(R (R (R (R Z4999 u27 27) u60 60) u91 91) u124 124),Z354,Z354⟩,⟨Z1310,Z6800,Z1310,Z1310⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7510 u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u107 Z551 107),Z5389,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1504,Z6954,Z1504,Z1504⟩,⟨(R u109 Z2326 109),(R Z7688 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3797,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z929,(R (R Z5863 u60 60) u124 124),Z929,Z929⟩,⟨Z1876,(R Z7239 u30 30),Z1876,Z1876⟩,(R Z2654 u60 60)⟩,⟨⟨(R u1 Z195 1),(R (R Z4848 u27 27) u91 91),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u22 Z1111 22),(R Z6466 u88 88),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2050,(R Z7388 u16 16),Z2050,Z2050⟩,Z2844⟩,⟨⟨Z384,(R (R Z5039 u60 60) u124 124),Z384,Z384⟩,⟨Z1341,(R Z6850 u30 30),Z1341,Z1341⟩,⟨(R u43 Z2214 43),Z7578,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u128 Z3239 128)⟩,⟨⟨Z603,(R (R Z5622 u60 60) u124 124),Z603,Z603⟩,⟨Z1572,(R Z6980 u88 88),Z1572,Z1572⟩,⟨(R (R Z2456 u46 46) u64 64),(R Z7772 u30 30),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z989,(R Z6134 u30 30),Z989,Z989⟩,⟨(R u109 Z1924 109),(R Z7301 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u49 Z2687 49)⟩,⟨⟨(R u14 Z262 14),Z4884,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z6596 u30 30),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2066,(R Z7427 u88 88),Z2066,Z2066⟩,(R u128 Z2877 128)⟩,⟨⟨(R u65 Z446 65),(R (R Z5257 u27 27) u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1357,(R Z6905 u88 88),Z1357,Z1357⟩,⟨(R u107 Z2237 107),Z7623,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3319⟩,⟨⟨(R u45 Z634 45),(R (R Z5671 u27 27) u91 91),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1621 u91 91),Z7023,(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u113 Z2507 113),Z7843,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3613⟩⟩,⟨⟨⟨Z141,Z4743,Z141,Z141⟩,⟨Z1005,(R Z6266 u16 16),Z1005,Z1005⟩,⟨Z1973,(R Z7327 u16 16),Z1973,Z1973⟩,(R u22 Z2750 22)⟩,⟨⟨(R Z325 u23 23),(R (R Z4940 u27 27) u91 91),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R (R Z1275 u17 17) u27 27),(R Z6766 u16 16),(R (R Z1275 u17 17) u27 27),(R (R Z1275 u17 17) u27 27)⟩,⟨Z2087,(R Z7456 u30 30),Z2087,Z2087⟩,(R Z2970 u60 60)⟩,⟨⟨Z500,(R (R Z5354 u27 27) u91 91),Z500,Z500⟩,⟨(R (R Z1461 u91 91) u124 124),(R Z6927 u16 16),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u107 Z2277 107),(R (R Z7654 u30 30) u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3395⟩,⟨⟨(R Z749 u16 16),(R (R Z5729 u60 60) u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1754 u33 33),(R Z7175 u16 16),(R Z1754 u33 33),(R Z1754 u33 33)⟩,(R u49 Z2532 49),Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3760,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z823,Z5818,Z823,Z823⟩,⟨(R u107 Z1830 107),Z7217,(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2612 113)⟩,⟨⟨Z182,Z4830,Z182,Z182⟩,⟨(R (R Z1068 u17 17) u23 23),Z6410,(R (R Z1068 u17 17) u23 23),(R (R Z1068 u17 17) u23 23)⟩,⟨Z2006,(R Z7356 u16 16),Z2006,Z2006⟩,(R u87 Z2820 87)⟩,⟨⟨Z360,Z5008,Z360,Z360⟩,⟨Z1317,Z6814,Z1317,Z1317⟩,⟨(R Z2178 u46 46),Z7527,(R Z2178 u46 46),(R Z2178 u46 46)⟩,(R u109 Z3150 109)⟩,⟨⟨Z573,Z5398,Z573,Z573⟩,⟨Z1509,Z6961,Z1509,Z1509⟩,⟨(R u109 Z2357 109),(R Z7703 u30 30),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3820,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z933 u81 81),Z5972,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1881,Z7253,Z1881,Z1881⟩,Z2666⟩,⟨⟨(R u65 Z225 65),Z4860,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u22 Z1121 22) u30 30),(R Z6486 u88 88),(R (R u22 Z1121 22) u30 30),(R (R u22 Z1121 22) u30 30)⟩,⟨Z2054,(R Z7399 u88 88),Z2054,Z2054⟩,Z2852⟩,⟨⟨Z392,Z5050,Z392,Z392⟩,⟨Z1345,Z6863,Z1345,Z1345⟩,⟨(R u43 Z2224 43),Z7592,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3263⟩,⟨⟨Z608,Z5639,Z608,Z608⟩,⟨Z1588,Z6990,Z1588,Z1588⟩,⟨(R u128 Z2475 128),(R Z7778 u30 30),(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3876,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z993,(R Z6186 u88 88),Z993,Z993⟩,⟨Z1943,(R Z7307 u16 16),Z1943,Z1943⟩,(R u113 Z2712 113)⟩,⟨⟨Z286,Z4894,Z286,Z286⟩,⟨(R u22 Z1212 22),Z6718,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2073,(R Z7432 u88 88),Z2073,Z2073⟩,(R Z2889 u88 88)⟩,⟨⟨(R u14 Z460 14),(R (R Z5282 u60 60) u124 124),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1424,Z6910,Z1424,Z1424⟩,⟨(R u107 Z2241 107),(R (R Z7634 u30 30) u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3326⟩,⟨⟨(R u109 Z663 109),(R (R (R (R Z5684 u27 27) u60 60) u91 91) u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z7056 u16 16) u88 88),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u113 Z2515 113),Z3617⟩⟩,⟨⟨⟨Z161,Z4750,Z161,Z161⟩,⟨Z1009,Z6298,Z1009,Z1009⟩,⟨Z1981,(R (R Z7332 u16 16) u88 88),Z1981,Z1981⟩,Z2772⟩,⟨⟨(R u87 Z332 87),Z4948,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R Z1280 u17 17) u27 27),(R Z6774 u16 16),(R (R Z1280 u17 17) u27 27),(R (R Z1280 u17 17) u27 27)⟩,⟨Z2091,Z7468,Z2091,Z2091⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R Z507 u78 78),(R (R (R (R Z5360 u27 27) u60 60) u91 91) u124 124),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1466,Z6933,Z1466,Z1466⟩,⟨(R (R u45 Z2312 45) u46 46),(R (R Z7658 u30 30) u88 88),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,Z3418⟩,⟨⟨Z761,(R (R Z5747 u60 60) u124 124),Z761,Z761⟩,⟨Z1770,(R (R Z7179 u16 16) u30 30),Z1770,Z1770⟩,(R u113 Z2552 113),Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3764,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z827 u78 78),(R (R Z5829 u60 60) u124 124),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1850,Z7225,Z1850,Z1850⟩,Z2626⟩,⟨⟨Z186,(R (R Z4838 u27 27) u91 91),Z186,Z186⟩,⟨(R u22 Z1096 22),Z6426,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2028,(R (R Z7362 u16 16) u30 30),Z2028,Z2028⟩,(R u87 Z2828 87)⟩,⟨⟨Z369,Z5024,Z369,Z369⟩,⟨Z1327,(R Z6823 u88 88),Z1327,Z1327⟩,⟨Z2202,(R Z7537 u30 30),Z2202,Z2202⟩,(R (R u62 (R (R Z3181 u30 30) u46 46) 62) u64 64)⟩,⟨⟨(R Z588 u16 16),(R (R Z5587 u27 27) u91 91),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1515,Z6967,Z1515,Z1515⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7736 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z958 u17 17) u23 23) u27 27),Z5992,(R (R (R Z958 u17 17) u23 23) u27 27),(R (R (R Z958 u17 17) u23 23) u27 27)⟩,⟨Z1886,Z7288,Z1886,Z1886⟩,(R Z2675 u124 124)⟩,⟨⟨(R u65 Z232 65),Z4871,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1188 87),(R Z6576 u30 30),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2058,(R Z7411 u88 88),Z2058,Z2058⟩,(R Z2861 u64 64)⟩,⟨⟨(R Z402 u88 88),Z5201,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1349,Z6872,Z1349,Z1349⟩,⟨(R u107 Z2228 107),(R Z7598 u30 30),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u128 Z3310 128)⟩,⟨⟨Z613,(R (R Z5651 u60 60) u124 124),Z613,Z613⟩,⟨Z1602,(R Z7001 u30 30),Z1602,Z1602⟩,⟨(R u128 Z2481 128),(R Z7791 u30 30),(R u128 Z2481 128),(R u128 Z2481 128)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3880,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z997,(R Z6240 u16 16),Z997,Z997⟩,⟨Z1959,(R Z7316 u16 16),Z1959,Z1959⟩,(R u113 Z2719 113)⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4902 u60 60) u124 124),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u22 Z1216 22),Z6726,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2077,Z7442,Z2077,Z2077⟩,(R u113 Z2924 113)⟩,⟨⟨Z475,(R (R Z5304 u60 60) u124 124),Z475,Z475⟩,⟨(R Z1434 u27 27),(R Z6918 u16 16),(R Z1434 u27 27),(R Z1434 u27 27)⟩,⟨(R u43 Z2246 43),(R Z7645 u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3352⟩,⟨⟨(R (R (R (R u14 Z694 14) u16 16) u30 30) u46 46),(R (R (R (R Z5699 u27 27) u60 60) u91 91) u124 124),(R (R (R (R u14 Z694 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z694 14) u16 16) u30 30) u46 46)⟩,⟨(R u128 Z1661 128),(R Z7070 u88 88),(R u128 Z1661 128),(R u128 Z1661 128)⟩,(R u49 Z2524 49),Z3632⟩⟩,⟨⟨⟨Z166,(R (R Z4781 u60 60) u124 124),Z166,Z166⟩,⟨Z1023,(R Z6314 u30 30),Z1023,Z1023⟩,⟨Z1985,(R (R Z7337 u16 16) u88 88),Z1985,Z1985⟩,(R (R Z2785 u86 86) u126 126)⟩,⟨⟨(R u87 Z336 87),Z4983,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1299,Z6783,Z1299,Z1299⟩,⟨Z2096,(R Z7492 u30 30),Z2096,Z2096⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨(R Z511 u78 78),Z5372,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1490 u30 30),(R Z6937 u30 30),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2316 109),(R Z7674 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3439⟩,⟨⟨Z774,Z5782,Z774,Z774⟩,⟨Z1775,(R Z7190 u88 88),Z1775,Z1775⟩,(R u113 Z2556 113),Z3708⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3773,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z907 u17 17),(R (R Z5844 u60 60) u124 124),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1867,(R Z7232 u88 88),Z1867,Z1867⟩,(R Z2650 u60 60)⟩,⟨⟨Z190,(R (R Z4842 u27 27) u91 91),Z190,Z190⟩,⟨(R u22 Z1102 22),Z6442,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2046,(R (R Z7366 u16 16) u30 30),Z2046,Z2046⟩,Z2834⟩,⟨⟨(R Z379 u16 16),Z5032,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1337,(R Z6839 u30 30),Z1337,Z1337⟩,⟨Z2206,(R (R Z7569 u30 30) u88 88),Z2206,Z2206⟩,(R Z3232 u64 64)⟩,⟨⟨Z593,(R (R Z5592 u27 27) u91 91),Z593,Z593⟩,⟨(R (R Z1568 u78 78) u126 126),(R (R Z6973 u30 30) u88 88),(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7754,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3849,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z969 87),Z6050,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1890,(R Z7296 u16 16),Z1890,Z1890⟩,(R Z2679 u124 124)⟩,⟨⟨Z244,Z4878,Z244,Z244⟩,⟨(R u87 Z1192 87),(R Z6586 u30 30),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2062,Z7419,Z2062,Z2062⟩,(R u128 Z2868 128)⟩,⟨⟨(R u1 Z414 1),(R (R Z5247 u27 27) u91 91),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1353,Z6895,Z1353,Z1353⟩,⟨(R u107 Z2233 107),(R Z7603 u30 30),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u128 (R Z3315 u124 124) 128)⟩,⟨⟨Z617,(R (R Z5662 u27 27) u91 91),Z617,Z617⟩,⟨(R u87 Z1612 87),(R Z7005 u30 30),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u49 Z2495 49),Z7823,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4734,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1001,(R Z6252 u16 16),Z1001,Z1001⟩,⟨(R Z1967 u46 46),(R Z7322 u16 16),(R Z1967 u46 46),(R Z1967 u46 46)⟩,Z2731⟩,⟨⟨Z315,Z4932,Z315,Z315⟩,⟨Z1221,Z6742,Z1221,Z1221⟩,⟨Z2081,Z7451,Z2081,Z2081⟩,Z2946⟩,⟨⟨Z488,(R (R Z5340 u27 27) u91 91),Z488,Z488⟩,⟨Z1450,(R Z6922 u16 16),Z1450,Z1450⟩,⟨(R u107 Z2270 107),(R Z7649 u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3382⟩,⟨⟨Z724,Z5712,Z724,Z724⟩,⟨(R u128 Z1670 128),(R Z7139 u30 30),(R u128 Z1670 128),(R u128 Z1670 128)⟩,(R u49 Z2528 49),Z3639⟩⟩,⟨⟨⟨Z174,Z4789,Z174,Z174⟩,⟨Z1030,Z6342,Z1030,Z1030⟩,⟨Z1989,(R (R Z7341 u16 16) u88 88),Z1989,Z1989⟩,Z2792⟩,⟨⟨(R u87 Z345 87),(R (R Z4992 u27 27) u91 91),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1305 u81 81),(R Z6794 u88 88),(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z2101,(R (R Z7503 u30 30) u88 88),Z2101,Z2101⟩,Z3105⟩,⟨⟨(R u43 Z530 43),Z5384,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1498,Z6944,Z1498,Z1498⟩,⟨(R u109 Z2322 109),(R Z7679 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3455⟩,⟨⟨Z809,(R (R Z5793 u60 60) u124 124),Z809,Z809⟩,⟨(R Z1782 u97 97),Z7195,(R Z1782 u97 97),(R Z1782 u97 97)⟩,(R u49 Z2577 49),Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z820,(R (R Z5808 u60 60) u124 124),Z820,Z820⟩,⟨(R u107 Z1819 107),(R Z7206 u30 30),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2603 113)⟩,⟨⟨Z179,Z4795,Z179,Z179⟩,⟨(R Z1040 u88 88),Z6384,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1994,(R Z7351 u16 16),Z1994,Z1994⟩,(R Z2812 u23 23)⟩,⟨⟨Z356,Z5004,Z356,Z356⟩,⟨Z1311,Z6801,Z1311,Z1311⟩,⟨Z2155,Z7512,Z2155,Z2155⟩,(R u109 Z3143 109)⟩,⟨⟨(R u107 Z556 107),Z5390,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1505,Z6955,Z1505,Z1505⟩,⟨(R u109 Z2327 109),Z7693,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3799,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z930 u81 81) u86 86),(R (R Z5867 u60 60) u124 124),(R (R Z930 u81 81) u86 86),(R (R Z930 u81 81) u86 86)⟩,⟨Z1878,Z7244,Z1878,Z1878⟩,Z2660⟩,⟨⟨(R u1 Z200 1),Z4849,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u22 Z1114 22),(R Z6468 u88 88),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2051,(R Z7389 u16 16),Z2051,Z2051⟩,Z2846⟩,⟨⟨Z386,(R (R Z5044 u60 60) u124 124),Z386,Z386⟩,⟨Z1342,(R Z6851 u30 30),Z1342,Z1342⟩,⟨(R u43 Z2221 43),Z7584,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u128 Z3241 128)⟩,⟨⟨Z604,Z5626,Z604,Z604⟩,⟨Z1575,Z6982,Z1575,Z1575⟩,⟨(R (R Z2457 u16 16) u46 46),(R Z7774 u30 30),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3873,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z990,(R Z6170 u16 16),Z990,Z990⟩,⟨(R u109 Z1925 109),(R Z7302 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u49 Z2688 49)⟩,⟨⟨(R u22 Z263 22),Z4885,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R (R u87 Z1197 87) u88 88),Z6713,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2067,(R Z7429 u88 88),Z2067,Z2067⟩,Z2878⟩,⟨⟨(R u65 Z449 65),(R (R Z5265 u60 60) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1358,Z6906,Z1358,Z1358⟩,⟨(R u107 Z2238 107),Z7625,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3320⟩,⟨⟨(R u109 Z657 109),(R (R (R (R Z5677 u27 27) u60 60) u91 91) u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1625,Z7027,Z1625,Z1625⟩,(R u113 Z2508 113),Z3614⟩⟩,⟨⟨⟨Z158,Z4744,Z158,Z158⟩,⟨Z1006,(R Z6276 u16 16),Z1006,Z1006⟩,⟨Z1975,(R Z7328 u16 16),Z1975,Z1975⟩,(R u62 (R u22 Z2752 22) 62)⟩,⟨⟨Z328,Z4943,Z328,Z328⟩,⟨(R (R Z1276 u17 17) u27 27),(R (R Z6767 u16 16) u88 88),(R (R Z1276 u17 17) u27 27),(R (R Z1276 u17 17) u27 27)⟩,⟨Z2088,(R Z7457 u30 30),Z2088,Z2088⟩,Z2982⟩,⟨⟨Z501,(R (R Z5356 u27 27) u91 91),Z501,Z501⟩,⟨(R (R Z1462 u91 91) u124 124),(R Z6928 u16 16),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u45 Z2309 45),(R (R Z7655 u30 30) u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3399⟩,⟨⟨Z752,(R (R Z5735 u60 60) u124 124),Z752,Z752⟩,⟨(R Z1755 u33 33),(R (R Z7176 u16 16) u88 88),(R Z1755 u33 33),(R Z1755 u33 33)⟩,(R u113 Z2549 113),Z3672⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3761,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z824 u78 78),Z5819,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R Z1833 u97 97),(R Z7218 u30 30),(R Z1833 u97 97),(R Z1833 u97 97)⟩,(R u113 Z2614 113)⟩,⟨⟨Z183,Z4833,Z183,Z183⟩,⟨(R u87 Z1082 87),(R Z6414 u30 30),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2017,(R Z7357 u16 16),Z2017,Z2017⟩,Z2821⟩,⟨⟨Z363,(R (R Z5009 u60 60) u124 124),Z363,Z363⟩,⟨Z1321,(R Z6818 u88 88),Z1321,Z1321⟩,⟨Z2197,Z7529,Z2197,Z2197⟩,(R u109 Z3151 109)⟩,⟨⟨Z579,Z5399,Z579,Z579⟩,⟨Z1510,(R Z6962 u30 30),Z1510,Z1510⟩,⟨(R u109 Z2360 109),Z7728,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z934 u81 81) u86 86),Z5976,(R (R Z934 u81 81) u86 86),(R (R Z934 u81 81) u86 86)⟩,⟨Z1882,Z7255,Z1882,Z1882⟩,Z2667⟩,⟨⟨(R u65 Z226 65),Z4864,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1185 87),Z6526,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2055,Z7401,Z2055,Z2055⟩,Z2853⟩,⟨⟨Z394,(R (R Z5051 u60 60) u124 124),Z394,Z394⟩,⟨Z1346,Z6869,Z1346,Z1346⟩,⟨(R u43 Z2225 43),Z7593,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u128 Z3298 128)⟩,⟨⟨Z609,(R (R Z5640 u60 60) u124 124),Z609,Z609⟩,⟨(R (R Z1594 u23 23) u27 27),(R Z6992 u30 30),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u128 Z2477 128),(R Z7782 u30 30),(R u128 Z2477 128),(R u128 Z2477 128)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3877,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z994,(R Z6198 u30 30),Z994,Z994⟩,⟨Z1950,(R (R Z7308 u16 16) u88 88),Z1950,Z1950⟩,(R u113 Z2713 113)⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z4895 u60 60) u124 124),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u22 Z1213 22),(R Z6719 u88 88),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z2074,Z7434,Z2074,Z2074⟩,Z2893⟩,⟨⟨(R u14 Z466 14),(R (R Z5289 u60 60) u124 124),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1425,Z6913,Z1425,Z1425⟩,⟨Z2242,(R Z7639 u88 88),Z2242,Z2242⟩,Z3328⟩,⟨⟨(R u109 Z664 109),(R (R Z5686 u27 27) u91 91),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z7059 u16 16) u30 30),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3618⟩⟩,⟨⟨⟨Z162,Z4771,Z162,Z162⟩,⟨Z1017,(R Z6304 u88 88),Z1017,Z1017⟩,⟨Z1982,(R (R Z7333 u16 16) u88 88),Z1982,Z1982⟩,(R (R Z2782 u86 86) u126 126)⟩,⟨⟨Z333,(R (R Z4949 u60 60) u124 124),Z333,Z333⟩,⟨Z1286,(R Z6775 u16 16),Z1286,Z1286⟩,⟨Z2093,Z7469,Z2093,Z2093⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨(R Z508 u78 78),Z5365,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1477,(R Z6934 u88 88),Z1477,Z1477⟩,⟨(R u109 Z2313 109),(R Z7663 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3420⟩,⟨⟨Z764,(R (R Z5751 u60 60) u124 124),Z764,Z764⟩,⟨Z1771,(R Z7184 u16 16),Z1771,Z1771⟩,(R u113 Z2553 113),Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3765,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z829 u78 78),(R (R Z5832 u60 60) u124 124),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1853,(R Z7227 u88 88),Z1853,Z1853⟩,Z2628⟩,⟨⟨Z187,(R (R Z4839 u27 27) u91 91),Z187,Z187⟩,⟨(R u22 Z1098 22),Z6430,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2032,(R (R Z7363 u16 16) u30 30),Z2032,Z2032⟩,(R u87 Z2831 87)⟩,⟨⟨Z372,Z5025,Z372,Z372⟩,⟨Z1334,(R Z6824 u88 88),Z1334,Z1334⟩,⟨Z2203,Z7557,Z2203,Z2203⟩,(R (R u62 (R (R Z3182 u30 30) u46 46) 62) u64 64)⟩,⟨⟨(R Z590 u16 16),(R (R Z5588 u27 27) u91 91),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1516,Z6969,Z1516,Z1516⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7737 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3843,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z959 u17 17) u23 23),Z6006,(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,⟨Z1887,(R Z7293 u16 16),Z1887,Z1887⟩,(R Z2676 u124 124)⟩,⟨⟨(R u65 Z233 65),Z4872,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1189 87),(R Z6580 u30 30),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2059,Z7412,Z2059,Z2059⟩,(R Z2864 u64 64)⟩,⟨⟨(R Z403 u88 88),(R (R Z5205 u60 60) u124 124),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1350,(R Z6885 u16 16),Z1350,Z1350⟩,⟨(R u107 Z2229 107),(R Z7599 u30 30),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u128 (R (R Z3311 u124 124) u126 126) 128)⟩,⟨⟨Z614,(R (R Z5653 u27 27) u91 91),Z614,Z614⟩,⟨(R u87 Z1606 87),(R Z7002 u30 30),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨Z2483,(R Z7792 u30 30),Z2483,Z2483⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3881,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z998,(R Z6242 u16 16),Z998,Z998⟩,⟨Z1962,(R Z7317 u16 16),Z1962,Z1962⟩,(R u113 Z2720 113)⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z4926,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R u22 Z1217 22),Z6727,(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z2078,(R Z7444 u30 30),Z2078,Z2078⟩,(R u113 Z2928 113)⟩,⟨⟨(R u14 Z477 14),Z5306,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R (R Z1435 u27 27) u60 60),(R Z6919 u16 16),(R (R Z1435 u27 27) u60 60),(R (R Z1435 u27 27) u60 60)⟩,⟨(R u43 Z2247 43),(R Z7646 u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3353⟩,⟨⟨(R (R (R (R u14 Z695 14) u16 16) u30 30) u46 46),(R (R Z5701 u27 27) u91 91),(R (R (R (R u14 Z695 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z695 14) u16 16) u30 30) u46 46)⟩,⟨Z1663,(R (R Z7109 u30 30) u88 88),Z1663,Z1663⟩,(R u49 Z2525 49),Z3633⟩⟩,⟨⟨⟨Z167,Z4783,Z167,Z167⟩,⟨Z1024,(R Z6316 u30 30),Z1024,Z1024⟩,⟨Z1986,(R (R Z7338 u16 16) u88 88),Z1986,Z1986⟩,(R (R Z2786 u86 86) u126 126)⟩,⟨⟨(R u87 Z340 87),Z4986,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R Z1301 u81 81) u91 91),(R Z6784 u30 30),(R (R Z1301 u81 81) u91 91),(R (R Z1301 u81 81) u91 91)⟩,⟨Z2097,Z7497,Z2097,Z2097⟩,(R u107 Z3037 107)⟩,⟨⟨Z512,Z5377,Z512,Z512⟩,⟨(R Z1491 u30 30),Z6939,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2317 109),(R Z7675 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3451⟩,⟨⟨Z775,Z5789,Z775,Z775⟩,⟨(R Z1779 u97 97),Z7191,(R Z1779 u97 97),(R Z1779 u97 97)⟩,(R u113 Z2557 113),Z3710⟩⟩⟩,⟨⟨⟨⟨Z35,Z3793,Z35,Z35⟩,⟨Z923,(R (R Z5851 u60 60) u124 124),Z923,Z923⟩,⟨Z1869,(R Z7234 u88 88),Z1869,Z1869⟩,Z2651⟩,⟨⟨Z191,(R (R Z4843 u27 27) u91 91),Z191,Z191⟩,⟨(R u22 Z1105 22),(R Z6456 u88 88),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2047,(R (R Z7367 u16 16) u30 30),Z2047,Z2047⟩,Z2840⟩,⟨⟨Z380,(R (R Z5033 u60 60) u124 124),Z380,Z380⟩,⟨Z1338,Z6842,Z1338,Z1338⟩,⟨(R u43 Z2210 43),(R Z7571 u88 88),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R Z3234 u64 64)⟩,⟨⟨Z596,(R (R (R (R Z5595 u27 27) u60 60) u91 91) u124 124),Z596,Z596⟩,⟨(R (R (R Z1569 u78 78) u86 86) u126 126),(R Z6976 u88 88),(R (R (R Z1569 u78 78) u86 86) u126 126),(R (R (R Z1569 u78 78) u86 86) u126 126)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7755,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z972,(R Z6066 u30 30),Z972,Z972⟩,⟨(R u45 Z1892 45),(R Z7297 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2680 u124 124)⟩,⟨⟨Z247,Z4879,Z247,Z247⟩,⟨(R u87 Z1193 87),(R Z6588 u30 30),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2063,(R Z7423 u88 88),Z2063,Z2063⟩,(R u128 Z2871 128)⟩,⟨⟨(R u65 Z434 65),(R (R Z5248 u27 27) u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1354,(R Z6901 u16 16),Z1354,Z1354⟩,⟨(R u107 Z2234 107),Z7612,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u128 (R (R Z3316 u124 124) u126 126) 128)⟩,⟨⟨Z618,(R (R Z5664 u27 27) u91 91),Z618,Z618⟩,⟨(R u87 Z1613 87),(R Z7006 u30 30),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u49 Z2496 49),Z7833,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4738,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1002,(R Z6256 u16 16),Z1002,Z1002⟩,⟨(R Z1968 u46 46),(R (R Z7323 u16 16) u30 30),(R Z1968 u46 46),(R Z1968 u46 46)⟩,Z2734⟩,⟨⟨(R Z321 u23 23),Z4933,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R Z1226 u23 23),Z6750,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2083,(R Z7453 u30 30),Z2083,Z2083⟩,(R u62 Z2952 62)⟩,⟨⟨Z489,Z5344,Z489,Z489⟩,⟨Z1451,(R (R Z6923 u16 16) u30 30),Z1451,Z1451⟩,⟨(R u107 Z2272 107),(R Z7650 u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3388⟩,⟨⟨(R Z746 u16 16),(R (R Z5714 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1672 u88 88),(R Z7140 u30 30),(R Z1672 u88 88),(R Z1672 u88 88)⟩,(R u49 Z2529 49),Z3641⟩⟩,⟨⟨⟨Z175,Z4790,Z175,Z175⟩,⟨Z1031,Z6350,Z1031,Z1031⟩,⟨Z1990,(R Z7343 u16 16),Z1990,Z1990⟩,Z2793⟩,⟨⟨(R u87 Z346 87),(R (R Z4994 u27 27) u91 91),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R Z1306 u81 81) u91 91),Z6795,(R (R Z1306 u81 81) u91 91),(R (R Z1306 u81 81) u91 91)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7505 u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨(R u107 Z542 107),Z5385,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1500,Z6946,Z1500,Z1500⟩,⟨(R u109 Z2323 109),(R Z7680 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3456⟩,⟨⟨Z810,Z5797,Z810,Z810⟩,⟨(R u43 Z1789 43),Z7198,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2578 49),Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3758,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z821,(R (R Z5811 u60 60) u124 124),Z821,Z821⟩,⟨(R u107 Z1827 107),(R Z7215 u88 88),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2604 113)⟩,⟨⟨Z180,(R (R Z4796 u60 60) u124 124),Z180,Z180⟩,⟨(R Z1041 u88 88),(R Z6402 u88 88),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1995,(R (R Z7353 u16 16) u30 30),Z1995,Z1995⟩,(R u87 Z2817 87)⟩,⟨⟨Z357,Z5005,Z357,Z357⟩,⟨Z1315,Z6804,Z1315,Z1315⟩,⟨Z2175,Z7524,Z2175,Z2175⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z559 u91 91),Z5392,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1506,(R Z6959 u88 88),Z1506,Z1506⟩,⟨(R u109 Z2328 109),Z7695,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3800,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z931 u81 81) u86 86),(R (R Z5870 u60 60) u124 124),(R (R Z931 u81 81) u86 86),(R (R Z931 u81 81) u86 86)⟩,⟨Z1879,Z7246,Z1879,Z1879⟩,Z2661⟩,⟨⟨(R u1 Z206 1),Z4854,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R u22 Z1119 22) u30 30),(R Z6472 u88 88),(R (R u22 Z1119 22) u30 30),(R (R u22 Z1119 22) u30 30)⟩,⟨Z2052,(R Z7392 u16 16),Z2052,Z2052⟩,Z2847⟩,⟨⟨Z388,Z5047,Z388,Z388⟩,⟨Z1343,(R Z6852 u30 30),Z1343,Z1343⟩,⟨(R u43 Z2222 43),Z7586,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u128 Z3242 128)⟩,⟨⟨Z605,(R (R Z5629 u60 60) u124 124),Z605,Z605⟩,⟨Z1576,(R Z6983 u30 30),Z1576,Z1576⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z7776 u30 30),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,Z3547⟩⟩,⟨⟨⟨Z87,Z3874,Z87,Z87⟩,⟨Z991,Z6174,Z991,Z991⟩,⟨(R u109 Z1931 109),(R Z7303 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u49 Z2694 49)⟩,⟨⟨(R u22 (R u14 Z267 14) 22),(R (R Z4886 u60 60) u124 124),(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z6715 u16 16),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2068,(R Z7430 u88 88),Z2068,Z2068⟩,(R u128 Z2880 128)⟩,⟨⟨Z455,Z5267,Z455,Z455⟩,⟨Z1359,Z6907,Z1359,Z1359⟩,⟨(R u107 Z2239 107),Z7628,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3322⟩,⟨⟨(R u109 Z659 109),(R (R Z5679 u27 27) u91 91),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1630,Z7032,Z1630,Z1630⟩,(R u113 Z2511 113),Z3615⟩⟩,⟨⟨⟨Z159,Z4746,Z159,Z159⟩,⟨Z1007,(R Z6286 u16 16),Z1007,Z1007⟩,⟨Z1976,(R Z7329 u16 16),Z1976,Z1976⟩,(R u62 (R u22 Z2754 22) 62)⟩,⟨⟨(R u87 Z329 87),Z4944,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R Z1278 u17 17) u27 27),(R Z6769 u16 16),(R (R Z1278 u17 17) u27 27),(R (R Z1278 u17 17) u27 27)⟩,⟨Z2089,(R Z7459 u30 30),Z2089,Z2089⟩,Z2992⟩,⟨⟨Z505,(R (R Z5358 u27 27) u91 91),Z505,Z505⟩,⟨(R (R Z1463 u91 91) u124 124),(R Z6929 u16 16),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u45 Z2310 45),(R (R Z7656 u30 30) u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3412⟩,⟨⟨Z753,(R (R Z5740 u60 60) u124 124),Z753,Z753⟩,⟨(R Z1756 u33 33),(R Z7177 u16 16),(R Z1756 u33 33),(R Z1756 u33 33)⟩,(R u113 Z2550 113),Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z825 u78 78),(R (R Z5820 u60 60) u124 124),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1837,Z7222,Z1837,Z1837⟩,(R u113 Z2616 113)⟩,⟨⟨Z184,(R (R Z4835 u60 60) u124 124),Z184,Z184⟩,⟨(R u87 Z1083 87),(R Z6416 u30 30),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2018,(R Z7358 u16 16),Z2018,Z2018⟩,(R u87 Z2822 87)⟩,⟨⟨Z365,(R (R Z5018 u60 60) u124 124),Z365,Z365⟩,⟨Z1322,(R Z6819 u88 88),Z1322,Z1322⟩,⟨Z2200,(R Z7532 u30 30),Z2200,Z2200⟩,(R Z3153 u126 126)⟩,⟨⟨(R Z586 u16 16),Z5408,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1513,Z6964,Z1513,Z1513⟩,⟨(R (R Z2381 u78 78) u126 126),(R Z7733 u30 30),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3825,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z936,Z5978,Z936,Z936⟩,⟨Z1884,(R Z7261 u30 30),Z1884,Z1884⟩,Z2670⟩,⟨⟨(R u65 Z227 65),Z4868,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1186 87),Z6552,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2056,(R Z7402 u30 30),Z2056,Z2056⟩,Z2856⟩,⟨⟨Z397,(R (R Z5055 u60 60) u124 124),Z397,Z397⟩,⟨Z1347,Z6870,Z1347,Z1347⟩,⟨(R u107 Z2226 107),Z7595,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u128 Z3299 128)⟩,⟨⟨Z611,(R (R Z5644 u60 60) u124 124),Z611,Z611⟩,⟨(R u87 Z1600 87),Z6997,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u128 Z2478 128),(R Z7783 u30 30),(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3878,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z995,(R Z6200 u30 30),Z995,Z995⟩,⟨Z1955,(R Z7310 u16 16),Z1955,Z1955⟩,(R u113 Z2714 113)⟩,⟨⟨(R Z296 u86 86),Z4897,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u22 Z1214 22),(R Z6722 u30 30),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2075,(R Z7435 u30 30),Z2075,Z2075⟩,(R u49 Z2902 49)⟩,⟨⟨(R u14 Z471 14),(R (R Z5295 u60 60) u124 124),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1427,Z6915,Z1427,Z1427⟩,⟨(R u43 Z2243 43),(R Z7641 u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3339⟩,⟨⟨(R Z665 u78 78),(R (R (R (R Z5690 u27 27) u60 60) u91 91) u124 124),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u128 Z1655 128),(R Z7062 u16 16),(R u128 Z1655 128),(R u128 Z1655 128)⟩,Z2522,Z3619⟩⟩,⟨⟨⟨Z164,(R (R Z4772 u27 27) u91 91),Z164,Z164⟩,⟨Z1018,Z6306,Z1018,Z1018⟩,⟨Z1983,(R (R (R Z7334 u16 16) u30 30) u88 88),Z1983,Z1983⟩,(R Z2783 u86 86)⟩,⟨⟨(R u87 Z334 87),(R (R Z4979 u27 27) u91 91),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1287,Z6779,Z1287,Z1287⟩,⟨Z2094,Z7484,Z2094,Z2094⟩,(R Z2996 u124 124)⟩,⟨⟨Z509,Z5369,Z509,Z509⟩,⟨Z1478,Z6935,Z1478,Z1478⟩,⟨(R u109 Z2314 109),(R Z7669 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3433⟩,⟨⟨Z772,(R (R Z5758 u60 60) u124 124),Z772,Z772⟩,⟨Z1772,(R Z7186 u16 16),Z1772,Z1772⟩,(R u113 Z2554 113),Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3767,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z883,(R (R Z5836 u60 60) u124 124),Z883,Z883⟩,⟨Z1856,(R Z7228 u88 88),Z1856,Z1856⟩,Z2647⟩,⟨⟨Z188,(R (R Z4840 u27 27) u91 91),Z188,Z188⟩,⟨(R u22 Z1099 22),Z6434,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2043,(R (R Z7364 u16 16) u30 30),Z2043,Z2043⟩,(R u87 Z2832 87)⟩,⟨⟨(R Z374 u16 16),(R (R Z5026 u60 60) u124 124),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1335,(R Z6827 u88 88),Z1335,Z1335⟩,⟨Z2204,(R Z7567 u88 88),Z2204,Z2204⟩,(R (R u62 (R (R Z3184 u30 30) u46 46) 62) u64 64)⟩,⟨⟨(R Z591 u16 16),(R (R Z5590 u27 27) u91 91),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1518,(R Z6971 u88 88),Z1518,Z1518⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7739 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3847,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z960 u17 17) u27 27),Z6008,(R (R Z960 u17 17) u27 27),(R (R Z960 u17 17) u27 27)⟩,⟨Z1888,(R Z7294 u16 16),Z1888,Z1888⟩,Z2677⟩,⟨⟨(R u65 Z237 65),(R (R Z4873 u60 60) u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1190 87),(R Z6582 u30 30),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2060,Z7413,Z2060,Z2060⟩,(R Z2866 u64 64)⟩,⟨⟨(R Z404 u88 88),Z5243,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1351,(R Z6889 u88 88),Z1351,Z1351⟩,⟨(R u107 Z2230 107),(R Z7600 u30 30),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u128 (R (R Z3312 u124 124) u126 126) 128)⟩,⟨⟨Z615,(R (R Z5658 u27 27) u91 91),Z615,Z615⟩,⟨(R u87 Z1607 87),(R Z7003 u30 30),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u49 Z2490 49),Z7804,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3882,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z999,(R Z6244 u16 16),Z999,Z999⟩,⟨(R Z1964 u46 46),(R (R Z7320 u16 16) u88 88),(R Z1964 u46 46),(R Z1964 u46 46)⟩,(R u113 Z2725 113)⟩,⟨⟨Z300,Z4929,Z300,Z300⟩,⟨Z1218,(R Z6732 u16 16),Z1218,Z1218⟩,⟨Z2079,Z7448,Z2079,Z2079⟩,(R u113 Z2937 113)⟩,⟨⟨(R u14 Z478 14),(R (R Z5307 u60 60) u124 124),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R (R Z1437 u27 27) u60 60),(R (R Z6920 u16 16) u88 88),(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨(R u43 Z2249 43),(R Z7647 u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3357⟩,⟨⟨(R (R (R u14 Z696 14) u30 30) u46 46),(R (R (R (R Z5702 u27 27) u60 60) u91 91) u124 124),(R (R (R u14 Z696 14) u30 30) u46 46),(R (R (R u14 Z696 14) u30 30) u46 46)⟩,⟨(R u128 Z1664 128),(R Z7112 u88 88),(R u128 Z1664 128),(R u128 Z1664 128)⟩,(R u49 Z2526 49),Z3635⟩⟩,⟨⟨⟨Z172,Z4786,Z172,Z172⟩,⟨Z1025,Z6322,Z1025,Z1025⟩,⟨Z1987,(R (R Z7339 u16 16) u88 88),Z1987,Z1987⟩,Z2787⟩,⟨⟨(R u87 Z342 87),(R (R Z4988 u60 60) u124 124),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R Z1302 u81 81) u91 91),Z6787,(R (R Z1302 u81 81) u91 91),(R (R Z1302 u81 81) u91 91)⟩,⟨Z2099,(R Z7501 u88 88),Z2099,Z2099⟩,(R u107 Z3042 107)⟩,⟨⟨(R u43 Z519 43),Z5378,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1494,Z6940,Z1494,Z1494⟩,⟨(R u109 Z2320 109),(R Z7676 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3452⟩,⟨⟨Z776,Z5791,Z776,Z776⟩,⟨(R Z1780 u97 97),Z7192,(R Z1780 u97 97),(R Z1780 u97 97)⟩,(R u113 Z2558 113),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3794,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z924,(R (R Z5854 u60 60) u124 124),Z924,Z924⟩,⟨Z1873,(R Z7236 u88 88),Z1873,Z1873⟩,(R Z2652 u60 60)⟩,⟨⟨Z192,(R (R Z4844 u27 27) u91 91),Z192,Z192⟩,⟨(R u22 Z1107 22),(R (R Z6458 u30 30) u88 88),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2048,(R (R Z7368 u16 16) u30 30),Z2048,Z2048⟩,Z2841⟩,⟨⟨Z381,Z5037,Z381,Z381⟩,⟨Z1339,Z6843,Z1339,Z1339⟩,⟨(R u43 Z2212 43),(R Z7574 u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3235 u64 64)⟩,⟨⟨Z599,(R (R Z5605 u60 60) u124 124),Z599,Z599⟩,⟨(R (R (R Z1570 u78 78) u86 86) u126 126),(R Z6977 u88 88),(R (R (R Z1570 u78 78) u86 86) u126 126),(R (R (R Z1570 u78 78) u86 86) u126 126)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7759,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z981 87),(R Z6068 u30 30),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R Z1913 u33 33),(R (R Z7298 u16 16) u30 30),(R Z1913 u33 33),(R Z1913 u33 33)⟩,Z2681⟩,⟨⟨(R u14 Z249 14),(R (R Z4880 u60 60) u124 124),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u87 Z1194 87),(R Z6592 u30 30),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2064,(R Z7424 u88 88),Z2064,Z2064⟩,Z2872⟩,⟨⟨(R u65 Z437 65),(R (R Z5253 u27 27) u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1355,Z6902,Z1355,Z1355⟩,⟨(R u107 Z2235 107),Z7613,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3317⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R Z5667 u27 27) u91 91),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1614,(R Z7007 u30 30),Z1614,Z1614⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7834,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4739 u27 27) u91 91),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1003,(R (R Z6258 u16 16) u30 30),Z1003,Z1003⟩,⟨(R Z1969 u46 46),(R Z7325 u16 16),(R Z1969 u46 46),(R Z1969 u46 46)⟩,(R u62 Z2748 62)⟩,⟨⟨(R Z323 u23 23),(R (R Z4934 u60 60) u124 124),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1254,Z6758,Z1254,Z1254⟩,⟨Z2084,(R Z7454 u30 30),Z2084,Z2084⟩,(R u62 Z2963 62)⟩,⟨⟨Z495,Z5346,Z495,Z495⟩,⟨Z1453,(R Z6925 u16 16),Z1453,Z1453⟩,⟨(R u107 Z2273 107),(R (R Z7652 u30 30) u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3390⟩,⟨⟨(R Z747 u16 16),(R (R Z5722 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1731,(R Z7141 u30 30),Z1731,Z1731⟩,(R u49 Z2530 49),Z3654⟩⟩,⟨⟨⟨Z176,Z4791,Z176,Z176⟩,⟨(R Z1036 u88 88),(R Z6356 u88 88),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1991,(R (R Z7344 u16 16) u30 30),Z1991,Z1991⟩,Z2795⟩,⟨⟨Z348,(R (R Z4996 u27 27) u91 91),Z348,Z348⟩,⟨Z1307,Z6796,Z1307,Z1307⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7507 u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u62 (R u45 Z3113 45) 62)⟩,⟨⟨(R u107 Z545 107),Z5386,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1501,(R Z6947 u88 88),Z1501,Z1501⟩,⟨(R u109 Z2324 109),(R Z7682 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3458⟩,⟨⟨Z811,Z5798,Z811,Z811⟩,⟨(R u43 Z1801 43),Z7200,(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u49 Z2579 49),Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3759,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z822,(R (R Z5815 u60 60) u124 124),Z822,Z822⟩,⟨(R u107 Z1828 107),Z7216,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2605 113)⟩,⟨⟨Z181,Z4798,Z181,Z181⟩,⟨Z1042,Z6406,Z1042,Z1042⟩,⟨Z1996,(R Z7354 u16 16),Z1996,Z1996⟩,Z2819⟩,⟨⟨Z359,Z5007,Z359,Z359⟩,⟨Z1316,Z6812,Z1316,Z1316⟩,⟨(R Z2177 u46 46),Z7526,(R Z2177 u46 46),(R Z2177 u46 46)⟩,(R u109 Z3147 109)⟩,⟨⟨Z565,(R (R Z5394 u60 60) u124 124),Z565,Z565⟩,⟨Z1507,Z6960,Z1507,Z1507⟩,⟨(R u109 Z2356 109),(R Z7701 u30 30),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3818,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z932 u81 81) u86 86),(R Z5968 u16 16),(R (R Z932 u81 81) u86 86),(R (R Z932 u81 81) u86 86)⟩,⟨Z1880,(R Z7248 u30 30),Z1880,Z1880⟩,Z2664⟩,⟨⟨(R u65 Z221 65),(R (R Z4856 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u22 Z1120 22) u30 30),(R Z6476 u88 88),(R (R u22 Z1120 22) u30 30),(R (R u22 Z1120 22) u30 30)⟩,⟨Z2053,(R Z7393 u16 16),Z2053,Z2053⟩,Z2850⟩,⟨⟨Z390,(R (R Z5048 u60 60) u124 124),Z390,Z390⟩,⟨Z1344,Z6857,Z1344,Z1344⟩,⟨(R u43 Z2223 43),(R Z7588 u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u128 Z3244 128)⟩,⟨⟨Z606,(R (R Z5635 u60 60) u124 124),Z606,Z606⟩,⟨Z1582,Z6988,Z1582,Z1582⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z7777 u30 30),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3875,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z992,Z6182,Z992,Z992⟩,⟨(R Z1939 u97 97),(R Z7305 u16 16),(R Z1939 u97 97),(R Z1939 u97 97)⟩,(R u113 Z2708 113)⟩,⟨⟨Z277,(R (R Z4891 u60 60) u124 124),Z277,Z277⟩,⟨(R (R u87 Z1199 87) u88 88),Z6717,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2069,(R Z7431 u88 88),Z2069,Z2069⟩,(R u128 Z2883 128)⟩,⟨⟨Z459,(R (R Z5274 u60 60) u124 124),Z459,Z459⟩,⟨Z1413,(R Z6908 u30 30),Z1413,Z1413⟩,⟨(R u107 Z2240 107),(R Z7633 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3324⟩,⟨⟨(R u109 Z660 109),(R (R Z5682 u27 27) u91 91),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z7055 u16 16),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u113 Z2512 113),Z3616⟩⟩,⟨⟨⟨Z160,(R (R Z4748 u60 60) u124 124),Z160,Z160⟩,⟨Z1008,Z6296,Z1008,Z1008⟩,⟨Z1979,(R Z7330 u16 16),Z1979,Z1979⟩,Z2763⟩,⟨⟨Z331,Z4946,Z331,Z331⟩,⟨(R Z1279 u17 17),(R (R Z6770 u16 16) u30 30),(R Z1279 u17 17),(R Z1279 u17 17)⟩,⟨Z2090,Z7464,Z2090,Z2090⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R Z506 u78 78),(R (R Z5359 u27 27) u91 91),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1464 u91 91) u124 124),(R Z6930 u16 16),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u45 Z2311 45),(R (R Z7657 u30 30) u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3417⟩,⟨⟨Z755,(R (R Z5744 u60 60) u124 124),Z755,Z755⟩,⟨Z1768,(R Z7178 u16 16),Z1768,Z1768⟩,(R u113 Z2551 113),Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z826 u78 78),Z5828,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1849,Z7223,Z1849,Z1849⟩,(R u113 Z2617 113)⟩,⟨⟨Z185,Z4837,Z185,Z185⟩,⟨(R (R Z1093 u81 81) u86 86),Z6422,(R (R Z1093 u81 81) u86 86),(R (R Z1093 u81 81) u86 86)⟩,⟨Z2021,(R Z7360 u16 16),Z2021,Z2021⟩,(R u87 Z2823 87)⟩,⟨⟨Z366,Z5022,Z366,Z366⟩,⟨Z1323,(R (R Z6820 u30 30) u88 88),Z1323,Z1323⟩,⟨Z2201,(R Z7535 u30 30),Z2201,Z2201⟩,(R (R u62 (R Z3179 u46 46) 62) u64 64)⟩,⟨⟨(R Z587 u16 16),(R (R Z5409 u60 60) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1514,Z6966,Z1514,Z1514⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7735 u30 30),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3829,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z957 u17 17) u23 23) u27 27),(R Z5984 u88 88),(R (R (R Z957 u17 17) u23 23) u27 27),(R (R (R Z957 u17 17) u23 23) u27 27)⟩,⟨Z1885,(R Z7263 u30 30),Z1885,Z1885⟩,Z2673⟩,⟨⟨(R u65 Z231 65),Z4869,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1187 87),(R Z6574 u30 30),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2057,Z7406,Z2057,Z2057⟩,Z2859⟩,⟨⟨(R Z400 u88 88),Z5199,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1348,Z6871,Z1348,Z1348⟩,⟨(R u107 Z2227 107),(R Z7597 u30 30),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u128 Z3300 128)⟩,⟨⟨Z612,(R (R Z5647 u60 60) u124 124),Z612,Z612⟩,⟨Z1601,Z6999,Z1601,Z1601⟩,⟨(R u128 Z2480 128),(R Z7787 u30 30),(R u128 Z2480 128),(R u128 Z2480 128)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3879,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z996,(R Z6236 u16 16),Z996,Z996⟩,⟨Z1956,(R (R Z7311 u16 16) u30 30),Z1956,Z1956⟩,(R u113 Z2718 113)⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z4898 u60 60) u124 124),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u22 Z1215 22),Z6725,(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z2076,Z7440,Z2076,Z2076⟩,(R u113 Z2921 113)⟩,⟨⟨(R u14 Z472 14),(R (R Z5300 u60 60) u124 124),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1430,(R Z6917 u16 16),Z1430,Z1430⟩,⟨(R u43 Z2244 43),(R (R Z7643 u30 30) u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3351⟩,⟨⟨(R (R (R u14 Z693 14) u16 16) u46 46),(R (R (R (R Z5695 u27 27) u60 60) u91 91) u124 124),(R (R (R u14 Z693 14) u16 16) u46 46),(R (R (R u14 Z693 14) u16 16) u46 46)⟩,⟨(R u128 Z1658 128),(R Z7064 u16 16),(R u128 Z1658 128),(R u128 Z1658 128)⟩,(R u49 Z2523 49),Z3620⟩⟩,⟨⟨⟨Z165,Z4779,Z165,Z165⟩,⟨Z1019,Z6312,Z1019,Z1019⟩,⟨Z1984,(R (R Z7336 u16 16) u88 88),Z1984,Z1984⟩,(R (R Z2784 u86 86) u126 126)⟩,⟨⟨Z335,Z4982,Z335,Z335⟩,⟨Z1290,(R Z6781 u88 88),Z1290,Z1290⟩,⟨Z2095,(R Z7489 u88 88),Z2095,Z2095⟩,(R Z2997 u126 126)⟩,⟨⟨(R Z510 u78 78),(R (R Z5370 u60 60) u124 124),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1489 u30 30),Z6936,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2315 109),(R Z7673 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3434⟩,⟨⟨Z773,Z5775,Z773,Z773⟩,⟨Z1774,Z7189,Z1774,Z1774⟩,(R u113 Z2555 113),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3769,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z894 22),Z5843,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1862,(R (R Z7229 u30 30) u88 88),Z1862,Z1862⟩,(R Z2649 u60 60)⟩,⟨⟨Z189,(R (R Z4841 u27 27) u91 91),Z189,Z189⟩,⟨(R u22 Z1101 22),Z6438,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2044,(R (R Z7365 u16 16) u30 30),Z2044,Z2044⟩,(R u87 Z2833 87)⟩,⟨⟨(R Z377 u16 16),Z5031,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1336,Z6833,Z1336,Z1336⟩,⟨Z2205,(R Z7568 u88 88),Z2205,Z2205⟩,Z3211⟩,⟨⟨Z592,(R (R Z5591 u27 27) u91 91),Z592,Z592⟩,⟨Z1546,(R Z6972 u88 88),Z1546,Z1546⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7744,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3848,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z968 87),Z6012,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1889,(R (R Z7295 u16 16) u88 88),Z1889,Z1889⟩,(R Z2678 u124 124)⟩,⟨⟨(R u65 Z239 65),Z4876,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1191 87),(R Z6584 u30 30),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2061,(R Z7414 u30 30),Z2061,Z2061⟩,Z2867⟩,⟨⟨(R Z405 u88 88),(R (R Z5244 u60 60) u124 124),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1352,(R Z6892 u30 30),Z1352,Z1352⟩,⟨(R u107 Z2232 107),(R Z7601 u30 30),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u128 (R (R Z3313 u124 124) u126 126) 128)⟩,⟨⟨Z616,(R (R (R (R Z5660 u27 27) u60 60) u91 91) u124 124),Z616,Z616⟩,⟨Z1608,(R Z7004 u30 30),Z1608,Z1608⟩,⟨(R u49 Z2492 49),Z7808,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1000,(R (R Z6248 u16 16) u88 88),Z1000,Z1000⟩,⟨(R Z1965 u46 46),(R Z7321 u16 16),(R Z1965 u46 46),(R Z1965 u46 46)⟩,(R u113 Z2726 113)⟩,⟨⟨Z309,Z4930,Z309,Z309⟩,⟨Z1219,(R Z6736 u88 88),Z1219,Z1219⟩,⟨Z2080,Z7449,Z2080,Z2080⟩,Z2942⟩,⟨⟨Z483,(R (R Z5311 u60 60) u124 124),Z483,Z483⟩,⟨(R Z1439 u60 60),(R Z6921 u16 16),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u107 Z2269 107),(R Z7648 u88 88),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3359⟩,⟨⟨(R (R (R (R u14 Z697 14) u16 16) u30 30) u46 46),(R (R (R (R Z5706 u27 27) u60 60) u91 91) u124 124),(R (R (R (R u14 Z697 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z697 14) u16 16) u30 30) u46 46)⟩,⟨(R u128 Z1667 128),(R Z7114 u88 88),(R u128 Z1667 128),(R u128 Z1667 128)⟩,(R u49 Z2527 49),Z3637⟩⟩,⟨⟨⟨Z173,Z4788,Z173,Z173⟩,⟨Z1029,Z6332,Z1029,Z1029⟩,⟨Z1988,(R (R Z7340 u16 16) u88 88),Z1988,Z1988⟩,Z2789⟩,⟨⟨(R u87 Z343 87),(R (R Z4991 u27 27) u91 91),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R Z1304 u81 81) u91 91),Z6788,(R (R Z1304 u81 81) u91 91),(R (R Z1304 u81 81) u91 91)⟩,⟨Z2100,(R Z7502 u88 88),Z2100,Z2100⟩,(R (R Z3047 u91 91) u124 124)⟩,⟨⟨(R u43 Z521 43),Z5382,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1497,Z6942,Z1497,Z1497⟩,⟨(R u109 Z2321 109),(R Z7678 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3454⟩,⟨⟨Z808,Z5792,Z808,Z808⟩,⟨(R Z1781 u97 97),(R Z7193 u30 30),(R Z1781 u97 97),(R Z1781 u97 97)⟩,(R u49 Z2576 49),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3795,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z925,(R (R Z5857 u60 60) u124 124),Z925,Z925⟩,⟨Z1875,Z7238,Z1875,Z1875⟩,(R Z2653 u60 60)⟩,⟨⟨Z193,(R (R (R (R Z4846 u27 27) u60 60) u91 91) u124 124),Z193,Z193⟩,⟨(R u22 Z1108 22),(R (R Z6460 u30 30) u88 88),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2049,(R Z7384 u16 16),Z2049,Z2049⟩,Z2843⟩,⟨⟨Z383,Z5038,Z383,Z383⟩,⟨Z1340,(R Z6849 u30 30),Z1340,Z1340⟩,⟨(R u43 Z2213 43),(R Z7576 u88 88),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u128 Z3238 128)⟩,⟨⟨Z602,Z5618,Z602,Z602⟩,⟨(R (R (R Z1571 u78 78) u86 86) u126 126),(R Z6978 u88 88),(R (R (R Z1571 u78 78) u86 86) u126 126),(R (R (R Z1571 u78 78) u86 86) u126 126)⟩,⟨Z2435,Z7764,Z2435,Z2435⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z986 u81 81) u91 91),Z6118,(R (R Z986 u81 81) u91 91),(R (R Z986 u81 81) u91 91)⟩,⟨(R u109 Z1918 109),(R Z7300 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u49 Z2682 49)⟩,⟨⟨(R u22 (R u14 Z261 14) 22),Z4882,(R u22 (R u14 Z261 14) 22),(R u22 (R u14 Z261 14) 22)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z6594 u30 30),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2065,(R (R Z7425 u30 30) u88 88),Z2065,Z2065⟩,(R u128 Z2874 128)⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z5255 u27 27) u60 60) u91 91) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1356,Z6904,Z1356,Z1356⟩,⟨(R u107 Z2236 107),Z7614,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3318⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R (R (R (R Z5669 u27 27) u60 60) u91 91) u124 124),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R u87 Z1618 87),Z7018,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2506 113),Z7837,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3610⟩⟩,⟨⟨⟨Z139,Z4742,Z139,Z139⟩,⟨Z1004,(R (R Z6260 u16 16) u30 30),Z1004,Z1004⟩,⟨Z1972,(R Z7326 u16 16),Z1972,Z1972⟩,(R u62 (R u22 Z2749 22) 62)⟩,⟨⟨(R Z324 u23 23),Z4939,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1261,(R Z6764 u16 16),Z1261,Z1261⟩,⟨Z2086,(R Z7455 u30 30),Z2086,Z2086⟩,(R u62 Z2965 62)⟩,⟨⟨Z499,(R (R Z5349 u60 60) u124 124),Z499,Z499⟩,⟨Z1456,(R Z6926 u16 16),Z1456,Z1456⟩,⟨(R u107 Z2275 107),(R (R Z7653 u30 30) u88 88),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3393⟩,⟨⟨(R Z748 u16 16),Z5728,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1742,(R Z7173 u16 16),Z1742,Z1742⟩,(R u49 Z2531 49),Z3665⟩⟩,⟨⟨⟨Z177,Z4792,Z177,Z177⟩,⟨(R Z1037 u88 88),Z6364,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1992,(R Z7347 u16 16),Z1992,Z1992⟩,(R Z2810 u23 23)⟩,⟨⟨Z353,(R (R Z4997 u27 27) u91 91),Z353,Z353⟩,⟨Z1309,Z6799,Z1309,Z1309⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7508 u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨(R u107 Z547 107),(R (R Z5387 u60 60) u124 124),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1503,(R Z6950 u30 30),Z1503,Z1503⟩,⟨(R u109 Z2325 109),(R Z7683 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3460⟩,⟨⟨Z812,(R (R Z5799 u60 60) u124 124),Z812,Z812⟩,⟨(R u107 Z1815 107),(R Z7203 u88 88),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u49 Z2588 49),Z3739⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28679 ok28679)
