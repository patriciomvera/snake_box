import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s29881 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424585) (lf 57349) (lf 57349)) (node (lf 12953264273) (lf 918817891967795224) (lf 12953264273) (lf 12953264273)) (node (lf 15503843527) (lf 9298059835337991585850) (lf 15503843527) (lf 15503843527)) (node (lf 15906676901) (lf 127555295051826) (lf 15906676901) (lf 15906676901))) (node (node (lf 110511187370119) (lf 13087408144) (lf 110511187370119) (lf 110511187370119)) (node (lf 7315218469) (lf 837756396002066460) (lf 7315218469) (lf 7315218469)) (node (lf 8707800064226900869260) (lf 1071972721602969648) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7449944113)) (node (node (lf 44531361898509) (lf 13087801408) (lf 44531361898509) (lf 44531361898509)) (node (lf 34638441930791) (lf 10603986974) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762089264516544363790356) (lf 7674611223571009454092) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8523833459)) (node (node (lf 2080563207) (lf 6715299469142098378768) (lf 2080563207) (lf 2080563207)) (node (lf 69823216705591) (lf 12885688384) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056403) (lf 101166076067876) (lf 2056403) (lf 2056403)) (lf 3178773))) (node (node (node (lf 1597587) (lf 3424599) (lf 1597587) (lf 1597587)) (node (lf 12148056197) (lf 98966247473176) (lf 12148056197) (lf 12148056197)) (node (lf 128106595147973) (lf 9298113881832055013440) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266164902) (lf 129756331606096) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476770955) (lf 900827138058944536) (lf 11476770955) (lf 11476770955)) (node (lf 63225878470707) (lf 16912449564) (lf 63225878470707) (lf 63225878470707)) (node (lf 113813078204559) (lf 16376291444) (lf 113813078204559) (lf 113813078204559)) (lf 16577880243)) (node (node (lf 11879456911) (lf 878307492533633076) (lf 11879456911) (lf 11879456911)) (node (lf 9076653868811560468630) (lf 7084387480700872769566) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 974871) (lf 107761535320076) (lf 974871) (lf 974871)) (lf 1711436586065690716)) (node (node (lf 10330573011789929414664) (lf 6641539514444890226704) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1144019871287689374) (lf 138552290541646) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 8389369885) (lf 96768432144426) (lf 8389369885) (lf 8389369885)) (lf 3473695))) (node (node (node (lf 11074117765) (lf 3342691) (lf 11074117765) (lf 11074117765)) (node (lf 15637733541) (lf 6863008534118911098904) (lf 15637733541) (lf 15637733541)) (node (lf 7181279307) (lf 950340894631034892) (lf 7181279307) (lf 7181279307)) (node (lf 16040943819) (lf 8781713142954398154832) (lf 16040943819) (lf 16040943819))) (node (node (lf 112709673787531) (lf 109964249595932) (lf 112709673787531) (lf 112709673787531)) (node (lf 1482805) (lf 900822184887795740) (lf 1482805) (lf 1482805)) (node (lf 6510223439) (lf 7231862342004387381256) (lf 6510223439) (lf 6510223439)) (lf 139104664461493)) (node (node (lf 12013707411) (lf 1144014369366499382) (lf 12013707411) (lf 12013707411)) (node (lf 12953526455) (lf 1144001175227203614) (lf 12953526455) (lf 12953526455)) (node (lf 9076798002143725928598) (lf 114358739402766) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 17114783983)) (node (node (lf 2080612379) (lf 6862999522521609830416) (lf 2080612379) (lf 2080612379)) (node (lf 1597507) (lf 7379562419573154644020) (lf 1597507) (lf 1597507)) (node (lf 1585320401457315920) (lf 7674728333653995716650) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3195187))) (node (node (node (lf 13356032135) (lf 3244411) (lf 13356032135) (lf 13356032135)) (node (lf 1044931881714614408) (lf 9298023787849274884120) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 100344827939109294114897932) (lf 14161313828) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 138554371817676)) (node (node (lf 9961593089371192508422) (lf 954870333990141982) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 99517816152213) (lf 954876376337989660) (lf 99517816152213) (lf 99517816152213)) (node (lf 114912858284177) (lf 6493920523659648335884) (lf 114912858284177) (lf 114912858284177)) (lf 17114783987)) (node (node (lf 99516071190675) (lf 954875284275494988) (lf 99516071190675) (lf 99516071190675)) (node (lf 102816351084699) (lf 113261912113206) (lf 102816351084699) (lf 102816351084699)) (node (lf 761931) (lf 101165002326036) (lf 761931) (lf 761931)) (lf 3293443)) (node (node (lf 1279072873654468620) (lf 864770299735310352) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 125908377247941) (lf 9371810780636921724982) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 134152230699056) (lf 1990819) (lf 1990819)) (lf 3350935)))) (node (node (node (node (lf 1138821) (lf 3490125) (lf 1138821) (lf 1138821)) (node (lf 12886196368) (lf 1134990677302804504) (lf 12886196368) (lf 12886196368)) (node (lf 40136939708425) (lf 1135009369001033786) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 127555697705016) (lf 1892455) (lf 1892455))) (node (node (lf 13490004101) (lf 878304191582781456) (lf 13490004101) (lf 13490004101)) (node (lf 7315267597) (lf 86867861291036) (lf 7315267597) (lf 7315267597)) (node (lf 1695823) (lf 14966784056) (lf 1695823) (lf 1695823)) (lf 7315529777)) (node (node (lf 26939175837705) (lf 14228676692) (lf 26939175837705) (lf 26939175837705)) (node (lf 93696104703966975552176150) (lf 6862999530218191224862) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704470204565) (lf 96766418878476) (lf 134704470204565) (lf 134704470204565)) (lf 16980599027)) (node (node (lf 10268893319) (lf 711647907975233552) (lf 10268893319) (lf 10268893319)) (node (lf 11732696719620923932726) (lf 113263120072776) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 2056347) (lf 127554355527716) (lf 2056347) (lf 2056347)) (lf 3408153))) (node (node (node (lf 2483101701) (lf 3318163) (lf 2483101701) (lf 2483101701)) (node (lf 1324087979878400006) (lf 109961363914776) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 114912455598217) (lf 7822347338732888768584) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257865) (lf 130857453863016) (lf 15638257865) (lf 15638257865))) (node (node (lf 13624270987) (lf 107212585041944) (lf 13624270987) (lf 13624270987)) (node (lf 102816619602099) (lf 864790088797028380) (lf 102816619602099) (lf 102816619602099)) (node (lf 8191291231262545068174) (lf 1062965524495695952) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 7852679253)) (node (node (lf 114908697043081) (lf 107214464090164) (lf 114908697043081) (lf 114908697043081)) (node (lf 3825655861) (lf 7379562407478526738462) (lf 3825655861) (lf 3825655861)) (node (lf 1777863) (lf 130851279847436) (lf 1777863) (lf 1777863)) (lf 16980549869)) (node (node (lf 10268893333) (lf 98965710602256) (lf 10268893333) (lf 10268893333)) (node (lf 1441187619047669808) (lf 16912449632) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 138553297895628) (lf 6789203553321033809962) (lf 138553297895628) (lf 138553297895628)) (lf 3195173))) (node (node (node (lf 13221798021) (lf 3482023) (lf 13221798021) (lf 13221798021)) (node (lf 15637880999) (lf 819738701508034584) (lf 15637880999) (lf 15637880999)) (node (lf 13758980235) (lf 14966423564) (lf 13758980235) (lf 13758980235)) (lf 9224444023324234301610)) (node (node (lf 918813498284261508) (lf 116553870237724) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 29140480991253) (lf 1144016568389681180) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436448841) (lf 101164197019656) (lf 5436448841) (lf 5436448841)) (lf 1135041812513980596)) (node (node (lf 1220629) (lf 1135014320964337722) (lf 1220629) (lf 1220629)) (node (lf 106115288703129) (lf 105565196386356) (lf 106115288703129) (lf 106115288703129)) (node (lf 729173) (lf 9003056021156922195982) (lf 729173) (lf 729173)) (lf 17114833089)) (node (node (lf 2080595987) (lf 9297969740255699828752) (lf 2080595987) (lf 2080595987)) (node (lf 1630403) (lf 9298077846437966217268) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 97868346441776) (lf 1925349) (lf 1925349)) (lf 3359031))) (node (node (node (lf 13745036271621) (lf 3506557) (lf 13745036271621) (lf 13745036271621)) (node (lf 1400875) (lf 7600977376260437671960) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 14161362986) (lf 130305886871693) (lf 130305886871693)) (lf 8523735119)) (node (node (lf 113809185431687) (lf 12080930868) (lf 113809185431687) (lf 113809185431687)) (node (lf 134702591025317) (lf 1135023662652096540) (lf 134702591025317) (lf 134702591025317)) (node (lf 114912791167120) (lf 7674512144379207122956) (lf 114912791167120) (lf 114912791167120)) (lf 16577781943)) (node (node (lf 117108257235077) (lf 1135019269370642508) (lf 117108257235077) (lf 117108257235077)) (node (lf 1126004372998078618) (lf 139650191573046) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 614427) (lf 129752305074196) (lf 614427) (lf 614427)) (lf 3211529)) (node (node (lf 10551960982613777399830) (lf 9298077826646756917264) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412634141899923931268) (lf 9298077847537477845046) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258149) (lf 8560226095687728234544) (lf 7047258149) (lf 7047258149)) (lf 3473729)))) (node (node (node (node (lf 1138823) (lf 3539279) (lf 1138823) (lf 1138823)) (node (lf 352291) (lf 6715326495137909162008) (lf 352291) (lf 352291)) (node (lf 57729259970569) (lf 7600959383852160712768) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 114361960628286) (lf 16577798375) (lf 16577798375))) (node (node (lf 13490135177) (lf 1134996725959720976) (lf 13490135177) (lf 13490135177)) (node (lf 4362477585) (lf 12214255644) (lf 4362477585) (lf 4362477585)) (node (lf 100949364644900102929465414) (lf 14966882372) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1657385143260282928)) (node (node (lf 10035389090457605750796) (lf 16912449571) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 105015642841255) (lf 9297969747952281223198) (lf 105015642841255) (lf 105015642841255)) (node (lf 9002984002601856041108) (lf 97865930522636) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17114816747)) (node (node (lf 10671546503) (lf 837748699420655632) (lf 10671546503) (lf 10671546503)) (node (lf 106115691372703) (lf 139651399532616) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321741) (lf 9003074047650059616292) (lf 6510321741) (lf 6510321741)) (lf 3391773))) (node (node (node (lf 4630618117) (lf 3473761) (lf 4630618117) (lf 4630618117)) (node (lf 12282290311) (lf 10201333784) (lf 12282290311) (lf 12282290311)) (node (lf 8560262142083443769540) (lf 9372081006510169096264) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449976939) (lf 8707908142365311565886) (lf 7449976939) (lf 7449976939))) (node (node (lf 1155085) (lf 1335324) (lf 1155085) (lf 1155085)) (node (lf 133603213615283) (lf 1135006070465789980) (lf 133603213615283) (lf 133603213615283)) (node (lf 1712209) (lf 5239505895649074839560) (lf 1712209) (lf 1712209)) (lf 7852564565)) (node (node (lf 11879456905) (lf 900827140072210486) (lf 11879456905) (lf 11879456905)) (node (lf 35737953542169) (lf 864777996316704798) (lf 35737953542169) (lf 35737953542169)) (node (lf 2023635) (lf 8707800028486463782924) (lf 2023635) (lf 2023635)) (lf 2089087)) (node (node (lf 10268876937) (lf 109960827043856) (lf 10268876937) (lf 10268876937)) (node (lf 175926222979120) (lf 7084369478396991160372) (lf 175926222979120) (lf 175926222979120)) (node (lf 778271) (lf 9002839863767970807850) (lf 778271) (lf 778271)) (lf 3211559))) (node (node (node (lf 2617319431) (lf 3375481) (lf 2617319431) (lf 2617319431)) (node (lf 12416491657) (lf 837753100017549336) (lf 12416491657) (lf 12416491657)) (node (lf 1679437) (lf 1098994316951322636) (lf 1679437) (lf 1679437)) (lf 8389501005)) (node (node (lf 1171471) (lf 139651063988252) (lf 1171471) (lf 1171471)) (node (lf 64325255864357) (lf 105559559241756) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436448785) (lf 127552476479496) (lf 5436448785) (lf 5436448785)) (lf 1135041811574325428)) (node (node (lf 29139004497941) (lf 927847087293972544) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638576115755) (lf 116560312827956) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288921) (lf 93468420816916) (lf 6510288921) (lf 6510288921)) (lf 2080960)) (node (node (lf 10671579275) (lf 9297978747454954586128) (lf 10671579275) (lf 10671579275)) (node (lf 97926090784102505085681668) (lf 7084387493895012302902) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925351) (lf 8707691961886615994416) (lf 1925351) (lf 1925351)) (lf 3178809))) (node (node (node (lf 79791760533807327459983364) (lf 3408255) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128655344099490) (lf 954846690329395224) (lf 128655344099490) (lf 128655344099490)) (node (lf 130306960662733) (lf 14161412144) (lf 130306960662733) (lf 130306960662733)) (lf 139654017663206)) (node (node (lf 711647915559436422) (lf 12215148598) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1098979476296319140) (lf 98966650126366) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1745107) (lf 6493992581253686394892) (lf 1745107) (lf 1745107)) (lf 1693418338862825560)) (node (node (lf 954846693886673028) (lf 1135023667417153620) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1564735) (lf 116560715481146) (lf 1564735) (lf 1564735)) (node (lf 1810643) (lf 93469494558756) (lf 1810643) (lf 1810643)) (lf 3195149)) (node (node (lf 10671579279) (lf 9372080975723843518480) (lf 10671579279) (lf 10671579279)) (node (lf 5302198343) (lf 1144014369366736950) (lf 5302198343) (lf 5302198343)) (node (lf 7852564517) (lf 8707908134668730171440) (lf 7852564517) (lf 7852564517)) (lf 3178821)))) (node (node (node (node (lf 1204363) (lf 3424597) (lf 1204363) (lf 1204363)) (node (lf 1400995) (lf 7526983234382605828120) (lf 1400995) (lf 1400995)) (node (lf 99135754527523827993837576) (lf 9371864829330008408128) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16040911047) (lf 114362363281476) (lf 16040911047) (lf 16040911047))) (node (node (lf 2885787659) (lf 13087473688) (lf 2885787659) (lf 2885787659)) (node (lf 12953460881) (lf 13690830876) (lf 12953460881) (lf 12953460881)) (node (lf 114912858300559) (lf 15571083368) (lf 114912858300559) (lf 114912858300559)) (lf 7852679219)) (node (node (lf 9731956877) (lf 17046683683) (lf 9731956877) (lf 9731956877)) (node (lf 9076653869361651925158) (lf 7822239229252087496734) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 974937) (lf 7674674273965792755724) (lf 974937) (lf 974937)) (lf 2072701)) (node (node (lf 1253401) (lf 79171279880208) (lf 1253401) (lf 1253401)) (node (lf 140200551866551) (lf 138552156323916) (lf 140200551866551) (lf 140200551866551)) (node (lf 8389369941) (lf 114360350015526) (lf 8389369941) (lf 8389369941)) (lf 3522845))) (node (node (node (lf 10000343173) (lf 3162467) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981061849222) (lf 6862999526919656341528) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8560262142083443769480) (lf 954876377143345230) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846266603) (lf 9002947964452679057476) (lf 16846266603) (lf 16846266603))) (node (node (lf 42333143965709) (lf 107214597963804) (lf 42333143965709) (lf 42333143965709)) (node (lf 8929061901273753084066) (lf 954863182198259740) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 44535523155985) (lf 8707493781512778776584) (lf 44535523155985) (lf 44535523155985)) (lf 139104664576213)) (node (node (lf 3422724115) (lf 1135007169977434147) (lf 3422724115) (lf 3422724115)) (node (lf 11511056563710617616408) (lf 9371846796239801221150) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1826967) (lf 93468018163726) (lf 1826967) (lf 1826967)) (lf 14093884494345342271550)) (node (node (lf 14563877001) (lf 9664462864) (lf 14563877001) (lf 14563877001)) (node (lf 1581247) (lf 9371765743541136310324) (lf 1581247) (lf 1581247)) (node (lf 12986944728738600517712) (lf 127554758180906) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326247))) (node (node (node (lf 10134610055) (lf 3506553) (lf 10134610055) (lf 10134610055)) (node (lf 15637881009) (lf 7527136356769936703512) (lf 15637881009) (lf 15637881009)) (node (lf 100344827939109294114947140) (lf 14161182740) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 139104127639757)) (node (node (lf 43432789811215) (lf 819744752982736926) (lf 43432789811215) (lf 43432789811215)) (node (lf 11363716797751741530132) (lf 927853678659469340) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 6510223377) (lf 6272532573176966791180) (lf 6510223377) (lf 6510223377)) (lf 974951)) (node (node (lf 46732801187861) (lf 954873085252239432) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911276715) (lf 102266795671606) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564368585) (lf 96766955749396) (lf 14564368585) (lf 14564368585)) (lf 3227907)) (node (node (lf 837756402512576650) (lf 9297996761853464100880) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 125907840344261) (lf 9297996782744185028662) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 114361021104176) (lf 1990891) (lf 1990891)) (lf 3391803))) (node (node (node (lf 9740205143287027277828) (lf 107214597963811) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 3288686629) (lf 1143997876692320280) (lf 3288686629) (lf 3288686629)) (node (lf 130305886822541) (lf 950373882396278832) (lf 130305886822541) (lf 130305886822541)) (lf 7449976937)) (node (node (lf 927828394321764486) (lf 12483584058) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1098979476296204436) (lf 109961766567966) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1744981) (lf 91268860657676) (lf 1744981) (lf 1744981)) (lf 1693417238545760312)) (node (node (lf 1237015) (lf 1144052856904466556) (lf 1237015) (lf 1237015)) (node (lf 35738356211743) (lf 109964048269376) (lf 35738356211743) (lf 35738356211743)) (node (lf 1827019) (lf 8707655926492527198244) (lf 1827019) (lf 1827019)) (lf 3293455)) (node (node (lf 8191210140077751713934) (lf 819738698689249304) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 98531217785703672605851654) (lf 7822284280641524072506) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241477) (lf 9003083061446384140336) (lf 15638241477) (lf 15638241477)) (lf 3342661))))) (node (node (node (node (node (lf 155659) (lf 3375437) (lf 155659) (lf 155659)) (node (lf 105563720712336) (lf 927825091356753944) (lf 105563720712336) (lf 105563720712336)) (node (lf 13893165191) (lf 9371846811632964010042) (lf 13893165191) (lf 13893165191)) (node (lf 16443547845) (lf 129754318340146) (lf 16443547845) (lf 16443547845))) (node (node (lf 13490004103) (lf 878300893047848976) (lf 13490004103) (lf 13490004103)) (node (lf 7315218445) (lf 900806791724777500) (lf 7315218445) (lf 7315218445)) (node (lf 8707854109071898132620) (lf 1098994319367241776) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7449747505)) (node (node (lf 26939175854089) (lf 13423370312) (lf 26939175854089) (lf 26939175854089)) (node (lf 34638307680295) (lf 138549069316126) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974726248130400632852) (lf 8707628891700623392780) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8523833403)) (node (node (lf 3691241495) (lf 7526956208386795044880) (lf 3691241495) (lf 3691241495)) (node (lf 69823216705567) (lf 138551351017536) (lf 69823216705567) (lf 69823216705567)) (node (lf 1728667) (lf 104464611000356) (lf 1728667) (lf 1728667)) (lf 3195157))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369412773) (lf 100065759117336) (lf 15369412773) (lf 15369412773)) (node (lf 110514274869385) (lf 9371900858127027437632) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 130855843250256) (lf 1908841) (lf 1908841))) (node (node (lf 13624254603) (lf 918841536568459288) (lf 13624254603) (lf 13624254603)) (node (lf 92487031319406406334308386) (lf 17046683676) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 131405532717199) (lf 16376389748) (lf 131405532717199) (lf 131405532717199)) (lf 16846315699)) (node (node (lf 14026940559) (lf 900827139937992756) (lf 14026940559) (lf 14026940559)) (node (lf 1515577) (lf 7379535385880762466334) (lf 1515577) (lf 1515577)) (node (lf 103367511432038938879508502) (lf 114358605185036) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1711436585663037532)) (node (node (lf 10330573028832560988180) (lf 6862900443329807499280) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1144019871287656606) (lf 14227865684) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 14832804045) (lf 8560081977201117233194) (lf 14832804045) (lf 14832804045)) (lf 3490079))) (node (node (node (lf 13221601413) (lf 3285391) (lf 13221601413) (lf 13221601413)) (node (lf 12416589991) (lf 7084369463003828371480) (lf 12416589991) (lf 12416589991)) (node (lf 5167996939) (lf 950356287794053132) (lf 5167996939) (lf 5167996939)) (node (lf 16040943787) (lf 9003074071839315427408) (lf 16040943787) (lf 16040943787))) (node (node (lf 112709673787525) (lf 112163272884252) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339638579237) (lf 918836583665713180) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750412305) (lf 93467615510536) (lf 53331750412305) (lf 53331750412305)) (lf 139104664330421)) (node (node (lf 10403111059) (lf 1144021519950659638) (lf 10403111059) (lf 10403111059)) (node (lf 106115288719513) (lf 9372080983420424912926) (lf 106115288719513) (lf 106115288719513)) (node (lf 1777753) (lf 127552879132686) (lf 1777753) (lf 1777753)) (lf 17114783935)) (node (node (lf 1946378259) (lf 7379508356586416799760) (lf 1946378259) (lf 1946378259)) (node (lf 565315) (lf 7527172400960118521908) (lf 565315) (lf 565315)) (node (lf 942183) (lf 8560226092389193351210) (lf 942183) (lf 942183)) (lf 3277107))) (node (node (node (lf 7305658333200028598407) (lf 3391869) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1044936279761125512) (lf 7600959361861928157208) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 130306155323595) (lf 14966620196) (lf 130306155323595) (lf 130306155323595)) (lf 1135037413930598604)) (node (node (lf 87420906365067) (lf 1135014319085289502) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702322573477) (lf 113256140750876) (lf 134702322573477) (lf 134702322573477)) (node (lf 114912724066449) (lf 6567707499954620760076) (lf 114912724066449) (lf 114912724066449)) (lf 16577880247)) (node (node (lf 117108257235091) (lf 112156629106723) (lf 117108257235091) (lf 117108257235091)) (node (lf 138001260109995) (lf 116560447045686) (lf 138001260109995) (lf 138001260109995)) (node (lf 1007709) (lf 9002839851673342902292) (lf 1007709) (lf 1007709)) (lf 3326211)) (node (node (lf 1279072873654419468) (lf 7527172381168909221904) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 117111747289221) (lf 900819987475267638) (lf 117111747289221) (lf 117111747289221)) (node (lf 8929278100447367282850) (lf 8560145030894435418160) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375425)))) (node (node (node (node (lf 1204357) (lf 3359055) (lf 1204357) (lf 1204357)) (node (lf 12886147216) (lf 1143997876691763224) (lf 12886147216) (lf 12886147216)) (node (lf 57729796874309) (lf 1144016568389992506) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 129754720993336) (lf 7047274535) (lf 7047274535))) (node (node (lf 10268844169) (lf 900827137522073616) (lf 10268844169) (lf 10268844169)) (node (lf 7315169293) (lf 1134993975837704220) (lf 7315169293) (lf 7315169293)) (node (lf 61028331806735) (lf 14161526846) (lf 61028331806735) (lf 61028331806735)) (lf 7047094321)) (node (node (lf 44531361882121) (lf 786467) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730989123407757334) (lf 7379508364282998194206) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002018649834406084) (lf 7674638245168773726220) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16980599019)) (node (node (lf 12282175639) (lf 9663905808) (lf 12282175639) (lf 12282175639)) (node (lf 106115691405495) (lf 116561655005256) (lf 106115691405495) (lf 106115691405495)) (node (lf 9224371956932425629850) (lf 129753378816036) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3424537))) (node (node (node (lf 4630585349) (lf 3375457) (lf 4630585349) (lf 4630585349)) (node (lf 1324114369164140578) (lf 112160387203096) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 128107668906181) (lf 927851480844189768) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241481) (lf 130857722298476) (lf 15638241481) (lf 15638241481))) (node (node (lf 11476885643) (lf 1135014318682636312) (lf 11476885643) (lf 11476885643)) (node (lf 100617462112403) (lf 900818886352863260) (lf 100617462112403) (lf 100617462112403)) (node (lf 8781650092566125297806) (lf 1071972723750453328) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8389566565)) (node (node (lf 11879456909) (lf 1135014320561684532) (lf 11879456909) (lf 11879456909)) (node (lf 35737953558553) (lf 7527136360068471586846) (lf 35737953558553) (lf 35737953558553)) (node (lf 2023641) (lf 134149814779916) (lf 2023641) (lf 2023641)) (lf 16980549853)) (node (node (lf 84122774184073) (lf 100065222246416) (lf 84122774184073) (lf 84122774184073)) (node (lf 175926223028280) (lf 17046683744) (lf 175926223028280) (lf 175926223028280)) (node (lf 794719) (lf 97867943788586) (lf 794719) (lf 794719)) (lf 3260709))) (node (node (node (lf 7231862348606289805445) (lf 3506545) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12416589989) (lf 9297978751853001097240) (lf 12416589989) (lf 12416589989)) (node (lf 13893197963) (lf 950367282910494732) (lf 13893197963) (lf 13893197963)) (lf 1941613)) (node (node (lf 112159850864778) (lf 116561319460892) (lf 112159850864778) (lf 112159850864778)) (node (lf 64324987412517) (lf 918839882200645660) (lf 64324987412517) (lf 64324987412517)) (node (lf 44535388905489) (lf 104462731952136) (lf 44535388905489) (lf 44535388905489)) (lf 1135041812513849524)) (node (node (lf 15944596496403) (lf 900825489529700416) (lf 15944596496403) (lf 15944596496403)) (node (lf 12416622745) (lf 109963242962996) (lf 12416622745) (lf 12416622745)) (node (lf 5973385241) (lf 90169885884436) (lf 5973385241) (lf 5973385241)) (lf 2081020)) (node (node (lf 2080595979) (lf 9371756716550672252944) (lf 2080595979) (lf 2080595979)) (node (lf 1663171) (lf 927840485727911988) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 9002812845468741419056) (lf 1990885) (lf 1990885)) (lf 3408183))) (node (node (node (lf 40133852209157) (lf 3539325) (lf 40133852209157) (lf 40133852209157)) (node (lf 10994736881380117200906) (lf 9298077831044803428376) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 121510062301381) (lf 14966669354) (lf 121510062301381) (lf 121510062301381)) (lf 140203773485263)) (node (node (lf 113810124972175) (lf 12080144436) (lf 113810124972175) (lf 113810124972175)) (node (lf 134702591025301) (lf 1144030862041055260) (lf 134702591025301) (lf 134702591025301)) (node (lf 114912656949392) (lf 8707529812508821061644) (lf 114912656949392) (lf 114912656949392)) (lf 1144050111280365750)) (node (node (lf 117110136316053) (lf 1144026468625399884) (lf 117110136316053) (lf 117110136316053)) (node (lf 1126004372998013082) (lf 105565599039546) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1007643) (lf 134150351650836) (lf 1007643) (lf 1007643)) (lf 3227913)) (node (node (lf 10551960982613777399822) (lf 927820694518611984) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8412670170696942895236) (lf 9298113876334496874550) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693637) (lf 8707800048277673082928) (lf 7315693637) (lf 7315693637)) (lf 3506497)))) (node (node (node (node (lf 1204359) (lf 3342673) (lf 1204359) (lf 1204359)) (node (lf 417827) (lf 6862900447727854010392) (lf 417827) (lf 417827)) (node (lf 57729796874249) (lf 900825485033406528) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257863) (lf 127556100358206) (lf 15638257863) (lf 15638257863))) (node (node (lf 7379382255801213173892) (lf 1135014318145765392) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 532529) (lf 12482723868) (lf 532529) (lf 532529)) (node (lf 100948774286038799349235726) (lf 14161674320) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1657385142991847472)) (node (node (lf 10035389090457605750792) (lf 16912769148) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 105015642742935) (lf 6863008537417445982238) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002017000365523092) (lf 8707664920497642422284) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17114816699)) (node (node (lf 12282224791) (lf 900799095143366672) (lf 12282224791) (lf 12282224791)) (node (lf 140200686117047) (lf 113263388508236) (lf 140200686117047) (lf 140200686117047)) (node (lf 8389402717) (lf 96768163708966) (lf 8389402717) (lf 8389402717)) (lf 3440925))) (node (node (node (lf 4630683653) (lf 3490145) (lf 4630683653) (lf 4630683653)) (node (lf 15503646887) (lf 138548666662936) (lf 15503646887) (lf 15503646887)) (node (lf 7969930299079227113608) (lf 927853679867445324) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8255283307) (lf 8781695118660283990078) (lf 8255283307) (lf 8255283307))) (node (node (lf 1946263563) (lf 1597468) (lf 1946263563) (lf 1946263563)) (node (lf 102816619585683) (lf 1144013269854748700) (lf 102816619585683) (lf 102816619585683)) (node (lf 44535523156041) (lf 6493884492663606050824) (lf 44535523156041) (lf 44535523156041)) (lf 7852433461)) (node (node (lf 14026940553) (lf 918841538581725238) (lf 14026940553) (lf 14026940553)) (node (lf 4362543157) (lf 9298023791147809767454) (lf 4362543157) (lf 4362543157)) (node (lf 1728663) (lf 8781587004781436207116) (lf 1728663) (lf 1728663)) (lf 14093884496544902529118)) (node (node (lf 12416393365) (lf 112159850332176) (lf 12416393365) (lf 12416393365)) (node (lf 12953575609) (lf 7379517383576880857140) (lf 12953575609) (lf 12953575609)) (node (lf 1827023) (lf 104465013653546) (lf 1827023) (lf 1827023)) (lf 3227943))) (node (node (node (lf 2617368583) (lf 3408249) (lf 2617368583) (lf 2617368583)) (node (lf 15637880997) (lf 9297996766251510611992) (lf 15637880997) (lf 15637880997)) (node (lf 59928820162629) (lf 14161133582) (lf 59928820162629) (lf 59928820162629)) (lf 1024109)) (node (node (lf 17043571204107) (lf 10603487262) (lf 17043571204107) (lf 17043571204107)) (node (lf 64325255864341) (lf 918844280247222300) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223433) (lf 129751499767816) (lf 6510223433) (lf 6510223433)) (lf 2023543)) (node (node (lf 46731190542357) (lf 954868685058244672) (lf 46731190542357) (lf 46731190542357)) (node (lf 11585104751532957909018) (lf 12080382004) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 729161) (lf 9002776801278559600660) (lf 729161) (lf 729161)) (lf 2064576)) (node (node (lf 12550660251) (lf 7379535378184181071888) (lf 12550660251) (lf 12550660251)) (node (lf 97926681079912863791333380) (lf 7379535399074901999670) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 9002839867066505691184) (lf 1990887) (lf 1990887)) (lf 3211577))) (node (node (node (lf 9740205138888510980100) (lf 3441023) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 128654337392778) (lf 9298113859841822457880) (lf 128654337392778) (lf 128654337392778)) (node (lf 121510062301325) (lf 11811938352) (lf 121510062301325) (lf 121510062301325)) (lf 131407344877774)) (node (node (lf 7600770206283894702214) (lf 12214362166) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1098979476296319124) (lf 100066161770526) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1728707) (lf 90169349013516) (lf 1728707) (lf 1728707)) (lf 1693418338862825528)) (node (node (lf 954862087250813074) (lf 1144030866671910996) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 35738356244535) (lf 12483035194) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810635) (lf 8707628904894762926116) (lf 1810635) (lf 1810635)) (lf 3162383)) (node (node (lf 12819095707) (lf 711652306021744664) (lf 12819095707) (lf 12819095707)) (node (lf 6912811079) (lf 7379562422871689527354) (lf 6912811079) (lf 6912811079)) (node (lf 6778560549) (lf 8781695110963702595632) (lf 6778560549) (lf 6778560549)) (lf 3195205)))) (node (node (node (node (lf 1335435) (lf 3473749) (lf 1335435) (lf 1335435)) (node (lf 1466531) (lf 7822131139562495524888) (lf 1466531) (lf 1466531)) (node (lf 99135754527527676485877768) (lf 927847082797678656) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911015) (lf 127556503011396) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885804043) (lf 878300893584719896) (lf 2885804043) (lf 2885804043)) (node (lf 12886352016) (lf 13825064988) (lf 12886352016) (lf 12886352016)) (node (lf 131405666967751) (lf 15839420524) (lf 131405666967751) (lf 131405666967751)) (lf 16577896691)) (node (node (lf 97316511015053) (lf 17046683715) (lf 97316511015053) (lf 97316511015053)) (node (lf 9076653869361651925142) (lf 819742000042917918) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 729111) (lf 8707691942095406694412) (lf 729111) (lf 729111)) (lf 14020088513050675347548)) (node (node (lf 31337759301641) (lf 1134986279256293392) (lf 31337759301641) (lf 31337759301641)) (node (lf 140200551866527) (lf 139651667968076) (lf 140200551866527) (lf 140200551866527)) (node (lf 6241820701) (lf 127554489745446) (lf 6241820701) (lf 6241820701)) (lf 3359007))) (node (node (node (lf 11074084997) (lf 3195235) (lf 11074084997) (lf 11074084997)) (node (lf 11879637157) (lf 7084360455804573614104) (lf 11879637157) (lf 11879637157)) (node (lf 8560262142083443753096) (lf 1135023662652194900) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726091) (lf 8707908152260916215888) (lf 15906726091) (lf 15906726091))) (node (node (lf 5167521805) (lf 107214866432028) (lf 5167521805) (lf 5167521805)) (node (lf 8929043885775664726162) (lf 100062001020956) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750412361) (lf 6493893499862860808200) (lf 53331750412361) (lf 53331750412361)) (lf 139104664576181)) (node (node (lf 82814444134824463330082835) (lf 1135007169977540662) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 106115288719541) (lf 954849988864278558) (lf 106115288719541) (lf 106115288719541)) (node (lf 2023623) (lf 96766553096206) (lf 2023623) (lf 2023623)) (lf 17114816759)) (node (node (lf 14564139161) (lf 138548129792016) (lf 14564139161) (lf 14564139161)) (node (lf 12953526449) (lf 7084387492795500675124) (lf 12953526449) (lf 12953526449)) (node (lf 12986944728738600517712) (lf 129753781469226) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195179))) (node (node (node (lf 11208351879) (lf 3539321) (lf 11208351879) (lf 11208351879)) (node (lf 15637815433) (lf 7600923333064909127704) (lf 15637815433) (lf 15637815433)) (node (lf 100344237589254090412032012) (lf 14966489108) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 139104127590605)) (node (node (lf 43432789794827) (lf 878301993499017246) (lf 43432789794827) (lf 43432789794827)) (node (lf 101716973740197) (lf 954875276826345500) (lf 101716973740197) (lf 101716973740197)) (node (lf 101553310987325458780586000) (lf 6493893502061884063756) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 974903)) (node (node (lf 83417800140907063963435012) (lf 109964249792584) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015911276699) (lf 105565330604086) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564368537) (lf 7674638249566820237332) (lf 14564368537) (lf 14564368537)) (lf 3252619)) (node (node (lf 1279038238836817932) (lf 9371783738148436525072) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 112713432342661) (lf 9371783759039157452854) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 127555160834096) (lf 1925315) (lf 1925315)) (lf 3506491))) (node (node (node (lf 9731907719) (lf 107215269134371) (lf 9731907719) (lf 9731907719)) (node (lf 3288686605) (lf 9372080980121890029592) (lf 3288686605) (lf 3288686605)) (node (lf 130306960629901) (lf 1044951123838697520) (lf 130306960629901) (lf 130306960629901)) (lf 7449976913)) (node (node (lf 1187857) (lf 12482797626) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 112160789856286) (lf 1499191) (lf 1499191)) (node (lf 64327403610181) (lf 8707610877302113878028) (lf 64327403610181) (lf 64327403610181)) (lf 2056315)) (node (node (lf 2080579607) (lf 684626310076760080) (lf 2080579607) (lf 2080579607)) (node (lf 69823350956087) (lf 112163071557696) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056415) (lf 9002803831672416895012) (lf 2056415) (lf 2056415)) (lf 3326223)) (node (node (lf 10671562897) (lf 837753097467166744) (lf 10671562897) (lf 10671562897)) (node (lf 13893181639) (lf 864793389479493690) (lf 13893181639) (lf 13893181639)) (node (lf 15638241445) (lf 101167015591986) (lf 15638241445) (lf 15638241445)) (lf 3211591))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10604445840) (lf 954846689523630104) (lf 10604445840) (lf 10604445840)) (node (lf 8486430125394151096454) (lf 954865382027067450) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547813) (lf 134152364916786) (lf 16443547813) (lf 16443547813))) (node (node (lf 9731907717) (lf 878301992559493136) (lf 9731907717) (lf 9731907717)) (node (lf 3288637453) (lf 918821190502694940) (lf 3288637453) (lf 3288637453)) (node (lf 8707854107422429315212) (lf 14161428530) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7315726417)) (node (node (lf 44531361898505) (lf 13691805772) (lf 44531361898505) (lf 44531361898505)) (node (lf 30239992635415) (lf 139648580960286) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510599237781) (lf 8781415867995595816972) (lf 121510599237781) (lf 121510599237781)) (lf 114248139091603013227069498)) (node (node (lf 10268893331) (lf 9297843639466133225488) (lf 10268893331) (lf 10268893331)) (node (lf 69823216672799) (lf 139650862661696) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056395) (lf 107763145932836) (lf 2056395) (lf 2056395)) (lf 3277077))) (node (node (node (lf 872488965) (lf 3359067) (lf 872488965) (lf 872488965)) (node (lf 1026919682161262724) (lf 102264782405656) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128107132035271) (lf 7600977402648716738632) (lf 128107132035271) (lf 128107132035271)) (node (lf 860263) (lf 134154378182736) (lf 860263) (lf 860263))) (node (node (lf 10403045515) (lf 954870333587488792) (lf 10403045515) (lf 10403045515)) (node (lf 92487031301390908245950482) (lf 819754091852234780) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 131405532684431) (lf 1071972722542493758) (lf 131405532684431) (lf 131405532684431)) (lf 9224480056519836713138)) (node (node (lf 9731940489) (lf 918841538447507508) (lf 9731940489) (lf 9731940489)) (node (lf 35737953558581) (lf 837756398552432670) (lf 35737953558581) (lf 35737953558581)) (node (lf 1777875) (lf 127552744914956) (lf 1777875) (lf 1777875)) (lf 16980599029)) (node (node (lf 10330573028832560988168) (lf 9297870661063897497616) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1581121) (lf 138552693194836) (lf 1581121) (lf 1581121)) (node (lf 16980353237) (lf 8707655929791062081578) (lf 16980353237) (lf 16980353237)) (lf 3522847))) (node (node (node (lf 11074183301) (lf 3408241) (lf 11074183301) (lf 11074183301)) (node (lf 11879637129) (lf 7527091320773662916632) (lf 11879637129) (lf 11879637129)) (node (lf 13893214411) (lf 950360685840629772) (lf 13893214411) (lf 13893214411)) (node (lf 16846250155) (lf 8781713156148537688168) (lf 16846250155) (lf 16846250155))) (node (node (lf 79174300680324) (lf 116553869975580) (lf 79174300680324) (lf 79174300680324)) (node (lf 31339638579221) (lf 927843783054671900) (lf 31339638579221) (lf 31339638579221)) (node (lf 5436465169) (lf 7674611221371986198536) (lf 5436465169) (lf 5436465169)) (lf 134705544077493)) (node (node (lf 12013756563) (lf 1135009369000722467) (lf 12013756563) (lf 12013756563)) (node (lf 12416639129) (lf 100067638165556) (lf 12416639129) (lf 12416639129)) (node (lf 6510288981) (lf 129751902421006) (lf 6510288981) (lf 6510288981)) (lf 17114718399)) (node (node (lf 1946378251) (lf 7600869285471334072336) (lf 1946378251) (lf 1946378251)) (node (lf 581699) (lf 900818887963639860) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 9003074050948594499626) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391797))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (node (lf 1044936280432230536) (lf 9298059816646293913624) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 114912724082829) (lf 1062965521542905892) (lf 114912724082829) (lf 114912724082829)) (lf 138554371768524)) (node (node (lf 113809185431691) (lf 1144021518340046878) (lf 113809185431691) (lf 113809185431691)) (node (lf 134702322573461) (lf 1135020364117164060) (lf 134702322573461) (lf 134702322573461)) (node (lf 114912791199944) (lf 6789068428839538032652) (lf 114912791199944) (lf 114912791199944)) (lf 17114783975)) (node (node (lf 117110136283283) (lf 112156629106755) (lf 117110136283283) (lf 117110136283283)) (node (lf 855786745484361882) (lf 12214599734) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 761883) (lf 104463537258516) (lf 761883) (lf 761883)) (lf 3350935)) (node (node (lf 1302559) (lf 900799096754339856) (lf 1302559) (lf 1302559)) (node (lf 8412670172896167502018) (lf 9298059833138968330294) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 8707718983484380266544) (lf 1876069) (lf 1876069)) (lf 3408193)))) (node (node (node (node (lf 1335429) (lf 3440975) (lf 1335429) (lf 1335429)) (node (lf 303139) (lf 86871619387416) (lf 303139) (lf 303139)) (node (lf 44535120437257) (lf 9372080998813587701818) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 134152767569976) (lf 7449927719) (lf 7449927719))) (node (node (lf 110511187435657) (lf 918841536031588368) (lf 110511187435657) (lf 110511187435657)) (node (lf 1351139265060618276) (lf 1144001175226662940) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 43435743043599) (lf 14966833214) (lf 43435743043599) (lf 43435743043599)) (lf 1657385143260479568)) (node (node (lf 44533509398541) (lf 786499) (lf 44533509398541) (lf 44533509398541)) (node (lf 105015777091763) (lf 7822230222052832739358) (lf 105015777091763) (lf 105015777091763)) (node (lf 8117540287063797563540) (lf 8707655913298387664908) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16980598971)) (node (node (lf 10671546515) (lf 810727101253779472) (lf 10671546515) (lf 10671546515)) (node (lf 106115691405471) (lf 13422559304) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810525) (lf 130852890460196) (lf 1810525) (lf 1810525)) (lf 3490073))) (node (node (node (lf 1409392645) (lf 3408225) (lf 1409392645) (lf 1409392645)) (node (lf 1324114368157466630) (lf 113259898847256) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 119310502109321) (lf 954873078608461896) (lf 119310502109321) (lf 119310502109321)) (node (lf 128108541542600) (lf 134156257230956) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 13624500363) (lf 1144021517937393688) (lf 13624500363) (lf 13624500363)) (node (lf 133602945179827) (lf 918833285130780700) (lf 133602945179827) (lf 133602945179827)) (node (lf 8781650092566125265038) (lf 1071984262045827155) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 8389566549)) (node (node (lf 14026940557) (lf 1144021519816441908) (lf 14026940557) (lf 14026940557)) (node (lf 4362543159) (lf 7600923336363444011038) (lf 4362543159) (lf 4362543159)) (node (lf 1777815) (lf 8707745985290935238668) (lf 1777815) (lf 1777815)) (lf 16980484317)) (node (node (lf 10268893321) (lf 102264245534736) (lf 10268893321) (lf 10268893321)) (node (lf 175926223028272) (lf 139654889193596) (lf 175926223028272) (lf 175926223028272)) (node (lf 778319) (lf 9002812842170206535722) (lf 778319) (lf 778319)) (lf 3309861))) (node (node (node (lf 1105927) (lf 3178869) (lf 1105927) (lf 1105927)) (node (lf 11879620745) (lf 9371765728147973521432) (lf 11879620745) (lf 11879620745)) (node (lf 15772246155) (lf 1044951121422778380) (lf 15772246155) (lf 15772246155)) (lf 893035)) (node (node (lf 112159649513604) (lf 13087014940) (lf 112159649513604) (lf 112159649513604)) (node (lf 64324987412501) (lf 927847081589604380) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510223437) (lf 107761266884616) (lf 6510223437) (lf 6510223437)) (lf 1103514964915290292)) (node (node (lf 46731190509587) (lf 900827140743299136) (lf 46731190509587) (lf 46731190509587)) (node (lf 864792845495992472) (lf 112162266251316) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510288969) (lf 6567806583544469602324) (lf 6510288969) (lf 6510288969)) (lf 17047716032)) (node (node (lf 3959676955) (lf 6863008529720864587792) (lf 3959676955) (lf 3959676955)) (node (lf 1613893) (lf 954862083492184116) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 101166881374256) (lf 1876163) (lf 1876163)) (lf 3424567))) (node (node (node (lf 40133852274697) (lf 3359103) (lf 40133852274697) (lf 40133852274697)) (node (lf 129205167022219) (lf 9371864807339775852568) (lf 129205167022219) (lf 129205167022219)) (node (lf 130306155323589) (lf 1004407181917274154) (lf 130306155323589) (lf 130306155323589)) (lf 140203773452495)) (node (node (lf 113810124955787) (lf 13087703092) (lf 113810124955787) (lf 113810124955787)) (node (lf 134702322458773) (lf 138546787385372) (lf 134702322458773) (lf 134702322458773)) (node (lf 696403) (lf 9002677717688710758412) (lf 696403) (lf 696403)) (lf 7986913337)) (node (node (lf 117110136283269) (lf 113262784675918) (lf 117110136283269) (lf 117110136283269)) (node (lf 1126002723126591642) (lf 109963645616186) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 104576584825608356753915930) (lf 91270471270436) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3293449)) (node (node (lf 10551960982613777367054) (lf 1134986279256850448) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8412670172895966150788) (lf 9371900852629469298742) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693605) (lf 8781587024572645507120) (lf 7315693605) (lf 7315693605)) (lf 3522881)))) (node (node (node (node (lf 1335431) (lf 3375445) (lf 1335431) (lf 1335431)) (node (lf 1351843) (lf 7084261376612771282968) (lf 1351843) (lf 1351843)) (node (lf 99135754527527676485877828) (lf 7600977398250670227520) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257831) (lf 129755123646526) (lf 15638257831) (lf 15638257831))) (node (node (lf 1138699) (lf 1144021517400522768) (lf 1138699) (lf 1138699)) (node (lf 401425) (lf 12885426204) (lf 401425) (lf 401425)) (node (lf 100949364644900102929465358) (lf 14966980688) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1657384043480219696)) (node (node (lf 10035389090457605734408) (lf 16912449603) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 135802505322663) (lf 7084369466302363254814) (lf 135802505322663) (lf 135802505322663)) (node (lf 729171) (lf 9002812825677532119052) (lf 729171) (lf 729171)) (lf 16846315707)) (node (node (lf 12282159239) (lf 918813493921284112) (lf 12282159239) (lf 12282159239)) (node (lf 140200686117023) (lf 116561923440716) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510321693) (lf 101166210285606) (lf 6510321693) (lf 6510321693)) (lf 3473693))) (node (node (node (lf 4630814725) (lf 3514795) (lf 4630814725) (lf 4630814725)) (node (lf 15503515783) (lf 139648178307096) (lf 15503515783) (lf 15503515783)) (node (lf 8560226109437932765320) (lf 954875277631717452) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315742763) (lf 8781713133058793504830) (lf 7315742763) (lf 7315742763))) (node (node (lf 15944059559941) (lf 107214463729692) (lf 15944059559941) (lf 15944059559941)) (node (lf 133603213631667) (lf 837769590141796380) (lf 133603213631667) (lf 133603213631667)) (node (lf 53331750412365) (lf 76974940848136) (lf 53331750412365) (lf 53331750412365)) (lf 68727329169461)) (node (node (lf 14027202705) (lf 954870335600754742) (lf 14027202705) (lf 14027202705)) (node (lf 3825639449) (lf 9371810767442782191646) (lf 3825639449) (lf 3825639449)) (node (lf 1827015) (lf 9002947933666353479692) (lf 1827015) (lf 1827015)) (lf 14093884496544902398014)) (node (node (lf 14563877013) (lf 113259361976336) (lf 14563877013) (lf 14563877013)) (node (lf 12953575601) (lf 819754094670823476) (lf 12953575601) (lf 12953575601)) (node (lf 2089183) (lf 107763548586026) (lf 2089183) (lf 2089183)) (lf 3260711))) (node (node (node (lf 9597689991) (lf 3424633) (lf 9597689991) (lf 9597689991)) (node (lf 15637717129) (lf 9371783742546483036184) (lf 15637717129) (lf 15637717129)) (node (lf 44535388872717) (lf 14966439950) (lf 44535388872717) (lf 44535388872717)) (lf 893005)) (node (node (lf 43431850270731) (lf 10603749406) (lf 43431850270731) (lf 43431850270731)) (node (lf 64324987297813) (lf 927851479636181020) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750363153) (lf 130851011411976) (lf 53331750363153) (lf 53331750363153)) (lf 974963)) (node (node (lf 46732801155093) (lf 954870336271843392) (lf 46732801155093) (lf 46732801155093)) (node (lf 11585104751532957843482) (lf 138550545711156) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 5973286937) (lf 6567833605142233874452) (lf 5973286937) (lf 5973286937)) (lf 3162371)) (node (node (lf 12550627475) (lf 7527109330774125920272) (lf 12550627475) (lf 12550627475)) (node (lf 97926681115943859833552900) (lf 7527109351664846848054) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 104465416306736) (lf 1892547) (lf 1892547)) (lf 3277113))) (node (node (node (lf 9740205143286557491204) (lf 3506559) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1053944578863022218) (lf 9371900836136794882072) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130306155323533) (lf 14966718512) (lf 130306155323533) (lf 130306155323533)) (lf 139654017663182)) (node (node (lf 927820697673220230) (lf 13087719478) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 9002839869819446395028) (lf 102265185058846) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1990867) (lf 7231862344203410636812) (lf 1990867) (lf 1990867)) (lf 1693418338862694456)) (node (node (lf 954862087049461892) (lf 138551552344160) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35738356244511) (lf 138550948364346) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056413) (lf 9002776810074652622884) (lf 2056413) (lf 2056413)) (lf 3211535)) (node (node (lf 10671546511) (lf 10200776728) (lf 10671546511) (lf 10671546511)) (node (lf 4899528711) (lf 7527136375461634375738) (lf 4899528711) (lf 4899528711)) (node (lf 15906709733) (lf 8781713125362212110384) (lf 15906709733) (lf 15906709733)) (lf 3227973)))) (node (node (node (node (lf 1597579) (lf 3490133) (lf 1597579) (lf 1597579)) (node (lf 1351717) (lf 9297870665461944008728) (lf 1351717) (lf 1351717)) (node (lf 99135754527527676485861384) (lf 9298086860234290741312) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577781927) (lf 129755526299716) (lf 16577781927) (lf 16577781927))) (node (node (lf 9597722763) (lf 878301993096364056) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 14227767324) (lf 1466419) (lf 1466419)) (node (lf 131405666967695) (lf 15839518828) (lf 131405666967695) (lf 131405666967695)) (lf 16846332147)) (node (node (lf 114908697059469) (lf 17047249022) (lf 114908697059469) (lf 114908697059469)) (node (lf 9076626847213796245654) (lf 9297978755151535980574) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 974919) (lf 9002839847275296391180) (lf 974919) (lf 974919)) (lf 1711436586065756268)) (node (node (lf 31337759285257) (lf 1143993478645252112) (lf 31337759285257) (lf 31337759285257)) (node (lf 140200551833759) (lf 116562057658446) (lf 140200551833759) (lf 140200551833759)) (node (lf 8389369933) (lf 129753513033766) (lf 8389369933) (lf 8389369933)) (lf 3408159))) (node (node (node (lf 13221568645) (lf 3228003) (lf 13221568645) (lf 13221568645)) (node (lf 12416508069) (lf 810731502253277208) (lf 12416508069) (lf 12416508069)) (node (lf 1663051) (lf 14161084424) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 8781695128555888640080) (lf 15906726059) (lf 15906726059))) (node (node (lf 5167620109) (lf 107215269134364) (lf 5167620109) (lf 5167620109)) (node (lf 8929061900174174208146) (lf 1135007169977434140) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 5436465225) (lf 78074452492296) (lf 5436465225) (lf 5436465225)) (lf 134706483601589)) (node (node (lf 10134659219) (lf 1135014320695902262) (lf 10134659219) (lf 10134659219)) (node (lf 12416639157) (lf 9298113863140357341214) (lf 12416639157) (lf 12416639157)) (node (lf 1630359) (lf 7674638246268285353998) (lf 1630359) (lf 1630359)) (lf 17114816751)) (node (node (lf 7969822186296669536392) (lf 139647641436176) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1581241) (lf 7379535397975390371892) (lf 1581241) (lf 1581241)) (node (lf 1585320401457348696) (lf 130853293113386) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3391789))) (node (node (node (lf 13355835527) (lf 3187075) (lf 13355835527) (lf 13355835527)) (node (lf 828759099600830600) (lf 7822284261949826400280) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 100344827885064449117683724) (lf 1044951121959649300) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 138554371817700)) (node (node (lf 43432789794823) (lf 837759151492251678) (lf 43432789794823) (lf 43432789794823)) (node (lf 101716973740181) (lf 112156629106716) (lf 101716973740181) (lf 101716973740181)) (node (lf 114912858317001) (lf 78074720927756) (lf 114912858317001) (lf 114912858317001)) (lf 7986896951)) (node (node (lf 83418980840616371454885892) (lf 1135017070347386952) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 105015911211163) (lf 109963377180726) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564270233) (lf 9002803822876323872788) (lf 14564270233) (lf 14564270233)) (lf 3260675)) (node (node (lf 10478164980977407000588) (lf 7527136352371890192400) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125908377215173) (lf 7527136373262611120182) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925283) (lf 129754184122416) (lf 1925283) (lf 1925283)) (lf 3244351))) (node (node (node (lf 110510650499207) (lf 878285499884830736) (lf 110510650499207) (lf 110510650499207)) (node (lf 7315267627) (lf 10603446300) (lf 7315267627) (lf 7315267627)) (node (lf 8707854109071898132676) (lf 1044957720908464176) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7449976881)) (node (node (lf 9346855575561) (lf 13087752250) (lf 9346855575561) (lf 9346855575561)) (node (lf 34638441930803) (lf 113260301500446) (lf 34638441930803) (lf 34638441930803)) (node (lf 64327135043605) (lf 6494019602851450667020) (lf 64327135043605) (lf 64327135043605)) (lf 8523849851)) (node (node (lf 1677910023) (lf 83572547584016) (lf 1677910023) (lf 1677910023)) (node (lf 69823350956063) (lf 113262583201856) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826971) (lf 6789203550022498926628) (lf 1826971) (lf 1826971)) (lf 3522833)) (node (node (lf 12953313433) (lf 864774695634042904) (lf 12953313433) (lf 12953313433)) (node (lf 15503794375) (lf 9298023806540972556346) (lf 15503794375) (lf 15503794375)) (node (lf 16443613413) (lf 8707691962986127622194) (lf 16443613413) (lf 16443613413)) (lf 3342663))))) (node (node (node (node (node (lf 1106053) (lf 3457357) (lf 1106053) (lf 1106053)) (node (lf 12886196376) (lf 83569326391320) (lf 12886196376) (lf 12886196376)) (node (lf 1646665) (lf 9298113878533520130106) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 104465953177656) (lf 15369543845) (lf 15369543845))) (node (node (lf 10268778629) (lf 837759150552727568) (lf 10268778629) (lf 10268778629)) (node (lf 7315267621) (lf 954849988058529820) (lf 7315267621) (lf 7315267621)) (node (lf 8707854109071898083468) (lf 14161477688) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7315726385)) (node (node (lf 44533509398543) (lf 13826023502) (lf 44533509398543) (lf 44533509398543)) (node (lf 93696104730989123407855638) (lf 6715425577628246376478) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704738771093) (lf 6789194529629104635916) (lf 134704738771093) (lf 134704738771093)) (lf 17114833147)) (node (node (lf 10671562903) (lf 9371630615761105649680) (lf 10671562903) (lf 10671562903)) (node (lf 11732417495893935570974) (lf 112163608428616) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1663131) (lf 114360215797796) (lf 1663131) (lf 1663131)) (lf 3375385))) (node (node (node (lf 1409359877) (lf 3391835) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 105563317338136) (lf 1368103) (lf 1368103)) (node (lf 128107132035269) (lf 918844281589432392) (lf 128107132035269) (lf 128107132035269)) (node (lf 860233) (lf 129757942218856) (lf 860233) (lf 860233))) (node (node (lf 11476787339) (lf 89620398997528) (lf 11476787339) (lf 11476787339)) (node (lf 92487031319405306755432466) (lf 837768490630152220) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8781650092566125297862) (lf 1071979319612260414) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2007157)) (node (node (lf 97316510998665) (lf 954870335466537012) (lf 97316510998665) (lf 97316510998665)) (node (lf 31339772813337) (lf 9297996769550045495326) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827033) (lf 129751768203276) (lf 1827033) (lf 1827033)) (lf 16980599021)) (node (node (lf 10330573028832560971784) (lf 9371657637358869921808) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35738356228145) (lf 139652204838996) (lf 35738356228145) (lf 35738356228145)) (node (lf 16980353229) (lf 9002803834970951778346) (lf 16980353229) (lf 16980353229)) (lf 3178789))) (node (node (node (lf 13221666949) (lf 3457393) (lf 13221666949) (lf 13221666949)) (node (lf 15637815463) (lf 7822239225953552613400) (lf 15637815463) (lf 15637815463)) (node (lf 15772262603) (lf 14161117196) (lf 15772262603) (lf 15772262603)) (lf 15772246187)) (node (node (lf 918813498284261508) (lf 116559171977244) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64325255864371) (lf 102261024309276) (lf 64325255864371) (lf 64325255864371)) (node (lf 53331750395977) (lf 96766150443016) (lf 53331750395977) (lf 53331750395977)) (lf 1135041812513980628)) (node (node (lf 7748434236364146507923) (lf 1135009369000796218) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526453) (lf 102266661453876) (lf 12953526453) (lf 12953526453)) (node (lf 5973385289) (lf 134149948997646) (lf 5973385289) (lf 5973385289)) (lf 9408965512754617893054)) (node (node (lf 3959660571) (lf 810727104206766096) (lf 3959660571) (lf 3959660571)) (node (lf 1614019) (lf 918833286473154612) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 6789203556619568693296) (lf 1892581) (lf 1892581)) (lf 3506485))) (node (node (node (lf 40133852209159) (lf 3441021) (lf 40133852209159) (lf 40133852209159)) (node (lf 1044936280432214152) (lf 9371846792941266337816) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 130305886871749) (lf 14161330214) (lf 130305886871749) (lf 130305886871749)) (lf 1957999)) (node (node (lf 87420906365063) (lf 12080021539) (lf 87420906365063) (lf 87420906365063)) (node (lf 101716973625493) (lf 116554675683356) (lf 101716973625493) (lf 101716973625493)) (node (lf 114912791199888) (lf 81373255860236) (lf 114912791199888) (lf 114912791199888)) (lf 17114783927)) (node (node (lf 99516071190661) (lf 112163273048140) (lf 99516071190661) (lf 99516071190661)) (node (lf 1126004372998078634) (lf 138550679928886) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1007691) (lf 114359142055956) (lf 1007691) (lf 1007691)) (lf 3178761)) (node (node (lf 10551960965571011592206) (lf 918813495263854608) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 7822338331541218279556) (lf 9371846809433940754486) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258181) (lf 8781505959779352690736) (lf 7047258181) (lf 7047258181)) (lf 3440961)))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 1597573) (lf 1597573)) (node (lf 319523) (lf 6641539518842936737816) (lf 319523) (lf 319523)) (node (lf 48933166948361) (lf 7527172407557188288576) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040927463) (lf 7674728341350577111096) (lf 16040927463) (lf 16040927463))) (node (node (lf 13490069641) (lf 107212048171024) (lf 13490069641) (lf 13490069641)) (node (lf 1450033) (lf 12080021532) (lf 1450033) (lf 1450033)) (node (lf 61028197523471) (lf 14161576004) (lf 61028197523471) (lf 61028197523471)) (lf 1657385143260479536)) (node (node (lf 44533509398537) (lf 1597536) (lf 44533509398537) (lf 44533509398537)) (node (lf 101717107957927) (lf 810734800788160542) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406036) (lf 6789203536828359393292) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17114816755)) (node (node (lf 12282159251) (lf 819734300642738192) (lf 12282159251) (lf 12282159251)) (node (lf 140200686117051) (lf 138551887888456) (lf 140200686117051) (lf 140200686117051)) (node (lf 6510321749) (lf 134151425392676) (lf 6510321749) (lf 6510321749)) (lf 3375389))) (node (node (node (lf 2483134469) (lf 3440993) (lf 2483134469) (lf 2483134469)) (node (lf 10847144912192639614982) (lf 116558433779736) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128107668971721) (lf 1135017065582428232) (lf 128107668971721) (lf 128107668971721)) (node (lf 1925227) (lf 134156391448686) (lf 1925227) (lf 1925227))) (node (node (lf 7453250302387237781643) (lf 107212987154460) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 102816485367955) (lf 98962489376796) (lf 102816485367955) (lf 102816485367955)) (node (lf 8781650092016033906830) (lf 1071986467847127148) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8389566517)) (node (node (lf 114910844559501) (lf 878307492667850806) (lf 114910844559501) (lf 114910844559501)) (node (lf 3825655833) (lf 7822284265248361283614) (lf 3825655833) (lf 3825655833)) (node (lf 1728711) (lf 8560226075896518934540) (lf 1728711) (lf 1728711)) (lf 1139548161054703836)) (node (node (lf 12416393367) (lf 105562780467216) (lf 12416393367) (lf 12416393367)) (node (lf 1441187619047669808) (lf 6863008549512073887796) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1040479) (lf 101166478721066) (lf 1040479) (lf 1040479)) (lf 3162407))) (node (node (node (lf 1006706695) (lf 3252619) (lf 1006706695) (lf 1006706695)) (node (lf 15637815461) (lf 7379535382582227583000) (lf 15637815461) (lf 15637815461)) (node (lf 8634004080183119200394) (lf 1062965519932293132) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 893029)) (node (node (lf 112159850864772) (lf 138551552344092) (lf 112159850864772) (lf 112159850864772)) (node (lf 31339638464533) (lf 954868679756480540) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750395921) (lf 114358336749576) (lf 53331750395921) (lf 53331750395921)) (lf 9298262528114529304756)) (node (node (lf 15944596496389) (lf 918841539252813888) (lf 15944596496389) (lf 15944596496389)) (node (lf 1531963) (lf 113261777895476) (lf 1531963) (lf 1531963)) (node (lf 794713) (lf 6789167512429386874900) (lf 794713) (lf 794713)) (lf 17047716032)) (node (node (lf 10671579283) (lf 819734303461523472) (lf 10671579283) (lf 10671579283)) (node (lf 46734412161093) (lf 1135006070466150452) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 7010591507102250238000) (lf 1876131) (lf 1876131)) (lf 3506487))) (node (node (node (lf 9739988966106397196292) (lf 3383707) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 102266058326154) (lf 9371873814539030609944) (lf 102266058326154) (lf 102266058326154)) (node (lf 114912724033677) (lf 11811840048) (lf 114912724033677) (lf 114912724033677)) (lf 1144045712696983758)) (node (node (lf 113810124955783) (lf 12214255651) (lf 113810124955783) (lf 113810124955783)) (node (lf 828761849185206420) (lf 139646433230876) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 679955) (lf 6272631652368769122316) (lf 679955) (lf 679955)) (lf 7852597305)) (node (node (lf 810731505810817156) (lf 116561319559252) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9224227823600260169882) (lf 112162668904506) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827037) (lf 6494019616045590200356) (lf 1827037) (lf 1827037)) (lf 3326217)) (node (node (lf 10671579287) (lf 1143993478645809168) (lf 10671579287) (lf 10671579287)) (node (lf 1630279) (lf 1135007169977778230) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 9002947953457562779696) (lf 7852564549) (lf 7852564549)) (lf 3547567)))) (node (node (node (node (lf 1597575) (lf 3391829) (lf 1597575) (lf 1597575)) (node (lf 1368227) (lf 7379409281792660979736) (lf 1368227) (lf 1368227)) (node (lf 99135164195684672269221896) (lf 918839883542921280) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577847527) (lf 134153170223166) (lf 16577847527) (lf 16577847527))) (node (node (lf 1006739467) (lf 107212584484888) (lf 1006739467) (lf 1006739467)) (node (lf 4362477585) (lf 13422362652) (lf 4362477585) (lf 4362477585)) (node (lf 100949364644900102929432590) (lf 15570985064) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1990771)) (node (node (lf 79724190736521) (lf 16913031292) (lf 79724190736521) (lf 79724190736521)) (node (lf 7010591510958326464662) (lf 7379517371482252951582) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 729159) (lf 101164465455116) (lf 729159) (lf 729159)) (lf 16846250171)) (node (node (lf 6715326495144419672198) (lf 927820693310242832) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015911309471) (lf 13690994764) (lf 105015911309471) (lf 105015911309471)) (node (lf 6241820749) (lf 104464745218086) (lf 6241820749) (lf 6241820749)) (lf 3490077))) (node (node (node (lf 9463472261) (lf 3539297) (lf 9463472261) (lf 9463472261)) (node (lf 127005875298439) (lf 6715425574329711493144) (lf 127005875298439) (lf 127005875298439)) (node (lf 8560262138234951729288) (lf 1135019264605683788) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040960235) (lf 8560226106682844512324) (lf 16040960235) (lf 16040960235))) (node (node (lf 1946296333) (lf 100066497314844) (lf 1946296333) (lf 1946296333)) (node (lf 6863008549520194945170) (lf 864791188308672540) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5436465229) (lf 7231754255613330292744) (lf 5436465229) (lf 5436465229)) (lf 112434676543674628493180980)) (node (node (lf 7674638247921714299016) (lf 107214598307894) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 4362543129) (lf 9298059819944828796958) (lf 4362543129) (lf 4362543129)) (node (lf 2023647) (lf 90169483231246) (lf 2023647) (lf 2023647)) (lf 14093884496544365527102)) (node (node (lf 12416393353) (lf 116557896908816) (lf 12416393353) (lf 12416393353)) (node (lf 12953575601) (lf 9297978767246163886132) (lf 12953575601) (lf 12953575601)) (node (lf 1826975) (lf 114360618450986) (lf 1826975) (lf 1826975)) (lf 3309863))) (node (node (node (lf 13355786375) (lf 3449251) (lf 13355786375) (lf 13355786375)) (node (lf 12416589961) (lf 7379562404179991855128) (lf 12416589961) (lf 12416589961)) (node (lf 59928551661581) (lf 950356288330924052) (lf 59928551661581) (lf 59928551661581)) (lf 8389501005)) (node (node (lf 17043571204103) (lf 13087522846) (lf 17043571204103) (lf 17043571204103)) (node (lf 11363446580124630417428) (lf 109957605818396) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 5436416017) (lf 9002947931467330224136) (lf 5436416017) (lf 5436416017)) (lf 1040503)) (node (node (lf 46731190509573) (lf 918844288233209928) (lf 46731190509573) (lf 46731190509573)) (node (lf 11585104749883086422042) (lf 139650057355316) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 729113) (lf 6789194534027151147028) (lf 729113) (lf 729113)) (lf 3195139)) (node (node (lf 12550627467) (lf 837748701971038224) (lf 12550627467) (lf 12550627467)) (node (lf 117111747322053) (lf 837769592691966006) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892515) (lf 107763951239216) (lf 1892515) (lf 1892515)) (lf 3359035))) (node (node (node (lf 9740205143287027277830) (lf 107212584542232) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1053944578863022218) (lf 1134990677303361560) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130306960629957) (lf 950367285326413872) (lf 130306960629957) (lf 130306960629957)) (lf 139654017630414)) (node (node (lf 927828394321764490) (lf 12482723875) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1098977826827436180) (lf 105563719991326) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728659) (lf 8707601870102859120652) (lf 1728659) (lf 1728659)) (lf 1693418338057388088)) (node (node (lf 954862087250813060) (lf 139651063988320) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 69823350956091) (lf 139650460008506) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810587) (lf 96768029491236) (lf 1810587) (lf 1810587)) (lf 3244303)) (node (node (lf 12819095695) (lf 810731499300290584) (lf 12819095695) (lf 12819095695)) (node (lf 6912860231) (lf 7600923351756606799930) (lf 6912860231) (lf 6912860231)) (node (lf 16443580645) (lf 9003074054247129382960) (lf 16443580645) (lf 16443580645)) (lf 3293509)))) (node (node (node (node (lf 1335443) (lf 3359063) (lf 1335443) (lf 1335443)) (node (lf 10773348927598900822020) (lf 9371657641756916432920) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 114912455614661) (lf 954868680561950784) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 127557308317776) (lf 15503777959) (lf 15503777959))) (node (node (lf 10403029131) (lf 878307490654584856) (lf 10403029131) (lf 10403029131)) (node (lf 32439284441139) (lf 786460) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405532717255) (lf 15973638254) (lf 131405532717255) (lf 131405532717255)) (lf 16443662515)) (node (node (lf 9731956873) (lf 878301994975412276) (lf 9731956873) (lf 9731956873)) (node (lf 9076653869361651826838) (lf 9371765731446508404766) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 581655) (lf 104463000387596) (lf 581655) (lf 581655)) (lf 1711436586065756252)) (node (node (lf 10330428896601853558792) (lf 86871082516496) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 864796144299327646) (lf 13825212494) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6241755165) (lf 6789194546121779052586) (lf 6241755165) (lf 6241755165)) (lf 3440927))) (node (node (node (lf 10000375941) (lf 3309923) (lf 10000375941) (lf 10000375941)) (node (lf 11208532105) (lf 9371756720948718764056) (lf 11208532105) (lf 11208532105)) (node (lf 5302231115) (lf 14966390792) (lf 5302231115) (lf 5302231115)) (node (lf 16846282987) (lf 9003056057440805912656) (lf 16846282987) (lf 16846282987))) (node (node (lf 81000833945388945089052676) (lf 109962102112284) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8929061901273685835922) (lf 1144014369366392860) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 44535523123217) (lf 90169080578056) (lf 44535523123217) (lf 44535523123217)) (lf 139104664461525)) (node (node (lf 10403094675) (lf 1144014369366392867) (lf 10403094675) (lf 10403094675)) (node (lf 101717107974297) (lf 1134993975838244894) (lf 101717107974297) (lf 101717107974297)) (node (lf 2023575) (lf 101164599672846) (lf 2023575) (lf 2023575)) (lf 17114816703)) (node (node (lf 1269787) (lf 6715425569931664982032) (lf 1269787) (lf 1269787)) (node (lf 1581233) (lf 9297996781644673400884) (lf 1581233) (lf 1581233)) (node (lf 1585320401457348688) (lf 134151828045866) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3162419))) (node (node (node (lf 11208417415) (lf 3219847) (lf 11208417415) (lf 11208417415)) (node (lf 1044936280432230564) (lf 864774697781821464) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 100344827939109294114947084) (lf 1098994317488193556) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 130307833233612)) (node (node (lf 9961376916589078724614) (lf 918841536971112478) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 134702591025331) (lf 1135019264605519900) (lf 134702591025331) (lf 134702591025331)) (node (lf 114912858316945) (lf 7674485122781442850828) (lf 114912858316945) (lf 114912858316945)) (lf 8523800631)) (node (node (lf 83418980840616371656237060) (lf 1144024269602144328) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 138001528610987) (lf 112162400469046) (lf 138001528610987) (lf 138001528610987)) (node (lf 119311240331416) (lf 97866467393556) (lf 119311240331416) (lf 119311240331416)) (lf 3285391)) (node (node (lf 1279072873654468628) (lf 7600923328666862616592) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 117111478853765) (lf 9298023804341949300790) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 130853695766576) (lf 1990851) (lf 1990851)) (lf 3277119))) (node (node (node (lf 10268778631) (lf 107212047613968) (lf 10268778631) (lf 10268778631)) (node (lf 2885984269) (lf 819741997224149020) (lf 2885984269) (lf 2885984269)) (node (lf 8117504253868195217548) (lf 1062965522348212272) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7449944145)) (node (node (lf 26939175854093) (lf 12886237248) (lf 26939175854093) (lf 26939175854093)) (node (lf 31339772796967) (lf 116558836432926) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632900) (lf 93467883945996) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8389615675)) (node (node (lf 3691192343) (lf 6641512492847125954576) (lf 3691192343) (lf 3691192343)) (node (lf 34638576148511) (lf 116561118134336) (lf 34638576148511) (lf 34638576148511)) (node (lf 1728715) (lf 97867541135396) (lf 1728715) (lf 1728715)) (lf 3391763)) (node (node (lf 12953313425) (lf 900803493189877784) (lf 12953313425) (lf 12953313425)) (node (lf 13490512007) (lf 9371810782835944980538) (lf 13490512007) (lf 13490512007)) (node (lf 15906676933) (lf 104465550524466) (lf 15906676933) (lf 15906676933)) (lf 3408201))))))
set_option maxRecDepth 524288 in
private def p29881 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13b40a98fac9f9705b40b280229f9316dc0c981d303f13f1e3578f269f8b01b4313841a9f87071c7c44fc18a7a14ec18d4fbf8b4a1cba7dec4450b150c3e17c830f05ed3c862a78e4d0d663c827ddc1a31e0a1bd27dcc1590b361acc794431990ca214a18bc3170a7e0c627dbc797106a21a27dac59b02a605ec7964fb38dfe1abc38f4fb19f161bc2734ce6903d13ebe2ba857706d13eb635685029f57189c3494f398dae0ddc79c4f1b9e360eba436c86d07593ea61cc8f408e3719e438d4fa79d0e214a793c5ab0a9e164c79347cb860e0d4c3e587d990ca1f623e4c86f0f913e9642986f4903f21bc40f85229f471b8437285e29e7b15ac79e450f8ab6143a7d0c6a70de91fb63f787ec901f21244074f9f82a6068a733c5b1070a399a72cc6db065239627cec54f0b2a16f27cdc5ab0db61c0c1c087351e8a16f2757ceaf06d53e661b983aa853f0a7c1b34f9782d6143a7cac5531f27189c37b45b98a9a134c2dc4f9181d639c27c7c4f50b153e3667a80229f17147420d4f8982a2077a7c3c06d0341399e37e8e671c953d562a684d50b753cee2ca8f3a8f371f8c3f5886f106a1e6c4198f5503d13e1679d817b106e07a43d2c7ef0f491f3642b87cc9f0716542a88f3b1f03068c7bfc82f1efb215c3c54e679cce3cf278cc7e30fd621bc41a879b106607a42b285bc90db3c644364f4d9e9a1e6a7bdc7110e1e178a7bcc03f02de3dde00c80cc9e8f13d438786a48f471e8c7a383ac9eeb16d4389839b0e8d3dce07584a89ee313c42d1850e9edf13c42874f6d87ae142a7b5c4df088a11fa7b4c5f50cb93d9e278850a9ecb20d44194f638c6e3c027b0c141056d3d7e0e381de9ebb077c3c4c7910f1139b673681a29eb705ec40b4f5987fe15027abc6670d253d5628d85bc9e5313b47944f5385520d927a8c6ff0e3d3d3e15483689e5716bc7954f4d90de20aa795c5bd105621bc3cd886d1e553cb62a584ed1e593d2e1d58f4990663d1e41a87ea9e8b20ac7a1c86f10d93d06154831a9e7f16bc36f837b0e693cf62d786df070a1cd279dc5510b793ce639a886d10de1f8c1d54f378b62060c14f837f06a61f64432879d03d13cd61fd84389e67219443148178b620dd40e681e88fff205c43287fe9e6339f4726481990ae2062797c4ed0a8a140c7448e4c9e5b140c0d1881710ca1e22795c1e90a421cd2794c5031032215c3c981de9e4f1c7c2de8e7d9cfa218a792c8350f453c8e73f81de8f2321943c84f218dea3c7e419883510b13c761bc8e5307563c6e3cd8f1990de1f8a78bc18b0dce0c6a78ac5a307ae1432789c3370aae0692788c0a11d593c3e03987af8f5e21743b34f0d8c3e18742a04f0b8c8619c2784c5d90bba051415e4f07807e0332782c8590f1b20d43c64f0381420312780c5f50cbd3bfe31e80a104e9033e055858a8197032c00480ce9d6f186c3218eb704713bf631e82709df717e474d862c9def086c77b4ef98c061b2277bc14105ca3ad277ac0a704e53bce10d82df0d3e0aea3fbc8290fed3bc63d987a69ddf0334776c46908f6162a775c3fd08713ba60a08ee7807e05ba772c3ff00453b8e2ac85409dc318dc32e4edf83ae0754011477190be1dc276ec5d90ce11d563aa80049db7016c13985d104713b660ea83689daf083c17f82a28eaf1d5c0024ed58c021972769c6450b150fb61e3847907d93b461e185ef09fa0f52767c5590a1d3b3623b84670b151efe42e87be9d970f1c1f64eb180c21502420c2151d61199610a86648f6721743d7475b8eb61eca3b2c5c50eca2102764c3c900ba129430c84049d8f18e431d858a846f178c01182370bc6008c3748ec5832a0c7a761c2150c0a1a7c112800b05751eee42f87ba8f8718f4139475f8ebe1f0a760c3c70092181c1f44ebf8e8a1d4275ec3c70092181c1f54ebb8c7a197a75cc7b10f83217c3e04eb7802209ca243c52d063d1206243857309011fd642787f49d6b1a7c15e4eb38c8e02b413a4eb18c0a1a7c15e800b044920f63ad883d0b893abe0538ead8c8609ca332c2b70572002c2e582248cc319842e486649d5721bc3cd4ea98c1e18b207cc5f90c5903de07b801101f13a9e34f82e30d993a96028860b04593a8e132825d0bf618b2750c0ad0b153a7e054858a9d3b215442b87e69cdf16cc7374e9b885610842a04e998c8619ca74bc64504e53a56746866e9d270db4748c7170e2a178a747ce6503f20744011443b87fa0ffc11c4435887614a421a47438e861d42746c6410c7e162a745c55d03793a264168e8790ca205a742c1d1015d3a0e0ee881910ae1e4a740c59503ba16ec73fc7911cfb21944164e7b887e116a73cc44b095d39de10a821704c539d62da85410e76162a739c34b02d606f2738c5b307f6111426e84a89cdf0fec25646778e1a1cba13bc64304ed19d633b85d10ce939b63cd886f0f0d39ae37383a09cd31cd4733c7a3106a21d21b3c1c706a50d961b3858906c939960c681cf03f1398e2fb862c9cc30ccc1d54e5f8cb2196c2f14e5d852e134472dc0b90221394e2d881c11ca5396614f83069caf0a7c16c4e558aae0cbc37a4e5386f2392a728c67f0cf6389a727c34b037939362d585450b1e16f2725c18303d139262d584d90aa21702723c5510b7133d604f80a30b1533060a082ba996f33040178029196d330667a80251981) (ReplayFast.packedGroup 6 0x1b4622284a68d971b442e586ca8b33152c35685990a063cb474385211f4941b6381837f1cd141ae36d854b09da1ab42cc8e5510a2214c40f8e87081213fa834c5690925419e0c68146a0cb3a34339506386e207e2830c5131d820be2410c7611041417e2fc83e8a0bb19e424850099efa20142ab90091f3d416e2d08f50a0b3047c04288569d8b08c476250578142033282acfc108653fa67f486f0a0a719443464f9d900a3e747ef83cd20a31a9c28947818eaa1e02827c6ad1ca940fe02486070449404e78f85c09fd3147420a4fdf8c4e1be27cec801100a189c20a851d0ded3e2621f84909f071e4441d4f5585520c5a797c44509513ca6231858a9e3317e41f24efd8eae1da276dc1491ee13ade01c803d0a193a3e0ca80570a813a0635381490a2139ce02285109caf063c011480388b21244405880290df16b481f43dd89e20f72432c3311fd121862cd8f2890bf16ac7c1485d8b563c623cdc5ab0f35215e2db8e8e90ab16ac740484f839a404a424c58f1e5d210e1968fde907f153c7cd483b8b423e2241cc3251cad20d62d58f54905316ac7ce482784323b6a412c2191df9208e10c8eb68e6b156c73941eb8b6207aa114c20f045117062d585c0854b084c15242a384260a8a153c213054d08b6107822c8457083c115426b842209aa1e9c3c307a50f461e183d087ab0f0c1ea44938b5a124a281c4ed0a0513fe27684fe8b7f16ac2df45af8b5e1cd20f3c5b103cd07b62d881ec8e6f16bc39b47338b5e1cca24bc5ad092d12462d68490892b16b424a421f841a087a3bfc8350efd1e5e41a87968eb3213c3ac476b909e1daa3fec85f0ff91d5e42f87568fe7217c3f9478390be1e0a3d4c85f0f51201e42488068a47215c291480590ae21523fdc8650ff504ee432813a8fc3219440247c590ca1f123dec8650f7915b6437856c8faf21bc3eb47638fc21d8a409c7e110251fe63f087f88ef320a43bc476d90521db23efc8430fbd1f5642187d48f0b210c3c245c590ba17123aac85d0ea91dce42e87728e0b218438245c590721712410c83f0b891ff641d85c48adb20942b647fb904e15b2291c8210a451dfe411852287f31fec1fc47638ffa0fe209dc77f027500163b180048ebb1d7400247598eb20012826c6d71fa71c0c0e68fd2a097182c117c20f045d16e62d585b8a093060c0f4c5b103d116ee2d585baa08f0d6413885d904de411600c82bc9edb15642d18f6c8e7316bc39c4e558db639527edc5a51fb53d8610d8f609da300cc7684ef584323bd2788c2191e213a9e3028ea69d6b086c75a484185c62102761c2e31d8510ee10b843aa087186c74c4e9784323a5a73cc5b31cf109de10c8276844b085411243e5878e0f921f5c3c707d51a9627a86a4828f13dc0a34239842e08e2137c21904dd144e27885128a1b13c4286451189e21442227c3cb089d0f9e1e383e687d30f1c1f444a98b6612a2202c3c9080909c610c827084eb086413a4273843209ca255c5b30955129e2d984a6895b16cc25644af8b6612ba3a3c5b50e8d0af610d82bc857f086c15f42bb84360aea15bc21b056d0ae610d82b89983086c6604fc9872e3f227a3c6e11e8d3bfe10c8efe9d6708647594e658b6e39920fcc5b703f141061fe8540a07f079c2b484929eff0fec27084389c8f15442d581a51efe391a81ec445090540ee27184329fb713c435f8fdaa07316cc1fd8540a06f0b4c16a8d80a06b0e5c0c9831a990713f464150338b423d7a816c6b5205940c60e08e66901320d4404502f83be13f420a47ff8ffe105279dc5ab1e753eb62ab85a11f5940b62d08f288b7b16ac2de502b8dfe3c9a18cc6d70dfa168435783190e3d40a62d8817b03d1409e2cd81531ebd401625d9004a04b134c349502382923dba810c70b0e12178a80fc4df08f940762bb85890e5d200642b88008fdf3dfc0cf478b8f16215c3f383aa8f331fbc3cc4f398b5e1c0c79c501b9e3e1bda80cc7030b5e0e0436f87349e57165438181c707063cac80bc51b0a3239a214fc70307020a7a80ac12d08f9404e2a7870307063caa7b9c5b707f613847b950118db61bda7cbc55b1f2d403e06180228a0313b4280500d81720782285c43f08bd0f762858f6d07ba197a7f4c1511fd20ec2805c1510b361acc79650098a421bda803c7910fc940161f8841aa00708541784f2982b23ca2800c3cf08293ffe02281709ffb05640ef4761800a20a43b04fdd87323f727fdc59503823e162d88f849f2f1b0c7cb4ff983ae3ab610c8eac9fef05ec0d1450f89e216942874ff583ae11242c54ff38292077a7f8c2a905e1392e2d883851c953fbe27681490a05207641a881c8efb1fbc3be480b90de202a7f6c70d1e9d1f0e01b80c4834f08643e1419f834e146c0cf4feb8ad6158c0ef4fe983463f9e7be87e69fcb13b42a481590d66166c2814f6d89e23db278ac4f11e293f8e02180c49fc31fb41d84fdf86f60eaa730c5ab1f3a3d2473048479092211a7eec2a91fad3f6e1ee850a9d9f13c42d286c31d9d3abe3738eaf1ee93e7e2a58f9e9f2f13c42d28f96906720cc41a87eb07613f660a981de9faf0cfc78b486389e23e5a18cc6f50632218a7eacf330fc93abe389839903a63abc7e44fd3870639a62d78e689f77155c7dd4fd18aae168427681530d5a140c7e7cfa70de93f3637e8fc69f5b)) (q (ReplayFast.packedGroup 6 0x184437551cd8e62459a8e5c54f0b79472624a85610b75471e2c885ba81db03bc0768022a38b011428951c3808a012428651c18baa176c339501ba03616ea8dfc5d30bb219cc3a3515f84721b9430d8746a267060c36d854f070a457c809d1330b793eee2a784d320263e4a78ac5591eda3c5435381491f7546f642386909793194c32a8bc8a2e345c441651bb8aae068a782c5571e0946e62b384909f771b6c7dd51b78bfa1b228d8cf6723623dba8dac1d3040946ce7b78f67028246c6023816e9f4315d42bb836a8f8f1b6c2ab90d3039a1e7c3e3880502923e828d7cf0d047146b673291ad03f2215c2c38403095146b629e8191095246ae2258022a353156478a51a78ba218b28d2c03f008614328d1c08500f6008a8d0c04122dd467e04e80f4a33b15442de519b871a074c1b451999caa3c7c79d40e9880603a42545197811e10ca8cac5d90d991ad635a8848a0e7163c8395067839e419a8c9c82d1e7546460e7858aa31f1274273518d82fe217a858c43f092939662a490b08f9f39643e790d2a0bb1c341b4418d8322063240dc4c9087e417440d429f853e1f644389018a31705fc0bd8a7ea3131b6c36b8abe8eff1dfc37b51878ca21bfc3904e5983063962824c5d90cbd1f3e79287ce9cdb1abc8154e5986fe39623e3c1831cda412216cc5030f8e0b628c2c6570e412f3635786ad179945fe8bf9187230a36828c3c279050a33fa8c2c27f1a1145fe6bb917f1ae1460e13c82871b7546061408ddca2ff09ec679517d808a45ee3028224a2f345e4579838316b145e61c0838515e929c62a78a70a2ef158c2de4a718a92155c5385175885e10942a051738c2618442a051718fc2117a8b7c601044945b60bf81a2a2d70e145b151698dae1b6c5f651678dae1b6c52651658dae1b6c5f851638aae20147be86f70a42068a8b0c3691d2e0d928afc5650ac639a27ddc17f1f751f1e40e87c694e71acc3578a72a2bb071c2d081e0a2b713642df51598b2a153c87f50e98b2a43a242ec379030621741d551578b2a20a473f90e8a2ab0c5c170825ca2a7054442f513782a244da8a8c38b05523eba0bbce891fc905ce0bb800b02e5453e26780b910a9453630a8238a297054419a885ea29301040625147814e008a413c0a7104d42a61c890a8a28b39344168e871f59450e154871322261b9c1b28ff90e8d450631e8ed49e47054c2cd81c11e463cea89fce7f1e7544f619a8f20a2771a7c3665139858a0d4a89bc327034544d635388051ca944ce79e882aa2630f2c2c5512f8c0a1b1a827d04f1e3e3932896c8370efa044a895c58f0b7544a636b86f0a13b1ab484e51278a7e07e2782c06d0c4e3c12892c60f0bee178a891c37f039a20ac7559048a243191c05682729e8314b4295838b1e81447e0e98feca23b0aa47f682f305e204fc7ff511b8082089288cc6d70de9445e314862b0bc5445631b85e2a2270aa4888c71306d1433e06c90cf0929443e06c81e6a21b20bc7be882b0f9205fc0d181a5029201941798265053a089c184466d8cda19ac2f1510b8bfe0fa2884c1c103d141b620285409f4f060c83644ff89fe3e9c37851078a421bc2882c6b502b235aa3bfc77f10b1435686a81e6a207174c3645101a1d243fe73f85bca1fb3d942de50fb813a031287cc3290de943de3898746a1eb14ec21c50f389c243c61fd84a6a1df20b4837c7911e6641ba7f4c5a31ee2143435383cd1fd143b62b3845ea1d720144008fe8a1d307040ef50e79eca16fa2b6c43f0ad9439630183eaa1c70fc47c450e18b1e151426383cf0ffd437e0748022a0e741cc281444387d617fc24144418886110441050dd9e9a16ea86dc5290a7a06f27abc0d102063d5c25750899002201484450d98c0e3b2a86bc80f1061435628f8492a1a70dfc0e69048a1a319a424b84950a3e433e2b481e6a19b0fec27350cb8c6e197a864c3cd0d4e3d9a85bc0b9216d3e7e0bf832f1f3d3f3e7e78502a0a301b482847338cce1cca84dc04307d110760c986e7073a0c6a20bc5550d4e144c1e6841d2136105a863c585090943160588484a1871b9c1ce87469f433e847b74807900e1e52836c1cd20d942ee36b90ba9eb301647ac50c1a042162a7f7c6a71fdd42fe19a81a3217b148437a50bb8cd21cca85cc47d1fc702747f150b78b3e1e443f081dd0ad2116a85ac03f018942ce22385e2a1633f943598fcea15f397c223847ca15b1b8c15686a4a157159c399408981120f7c2194f3d9d563d0c725cf3d1c9542a60e982a91f920da41b287171de9429e36b87329e0b42347829010a14b074c0fc50a3803205ba850c7130b153cb60c78f2ca13f029c756509da11a3c1472a509b8a3e1bbc0d250518c4e107420d83cd0a3e14740d086f10292414284cc4fd0de1425e3258690a12b1c0c849c6d70b5d408e3539022a0230cbc808509187f612a2847c44908fd42360bf832f0349422e1f88492a1131ab47d8c6271f61421e29681f8a10b17f432e5083888e162a840c09d0199395e0ca8e56a0ff16840a98e831f5941f60bd81c103cd41ee2c786ad1c9a41e674484fea0ef16542de81c110563aac0f350759e8a16f2839ce87105a16f240dc3cf0a021164403881aa0e3034424a47ff8a023a1c41685ba8b2f165c1e787ff0a0106360c68022a0df3fac38f4fa58ca21a42796c2ab028d) (ReplayFast.packedGroup 6 0x4aae3598502a553155c0d286f700ca4a9e3118264a54b1cbc1eec55907b94a8e11182f8a543192c353872ea53f05ec7e950ed8ac643b294ec2bd0641212e35786510e392026404884aa53738546dd83511c054a6613a85c904494a5e1e484f30a814a5632a8690a52716442dc52918b6a13c42d2870719e93716157928e9aeb35d4948828704f23712948cdf70502369a947c185028d4a360c48062a517086c10b831c93d7375c6f084fd1ab1236e1ff8062918f17e476548b789a2133425b89ea80f3231c465802280ef22e445b8022800301dc00080788de71bcc28c86f891b3236446d8022a123138484852898dce1b8415d521b8b2a404a8c3c59d230d3cde0e68f36a01b167c806513782fe44da7c9c54d1f253f7e2a68fdea42313049084ed7858e3b5a8c0c2d32435444e13c918081131564044507b8a8a41ea846c399222540462ab90108ec7155c846413b89de04ea1e2c3c50ec50fe61e283f88dfb1bf479f51ff814247fa943c0a704dd3d0619d8f40a23f0e5c88f526f8d4217642e986730d461d1a3ffc5450b1e1ffa8bec2ed22f93f6e2ac8fdaa2031c0c1bb90929e4b0ac47a34f1d865a3c723edc15922010d4e1a987db0fb23c94438926ea3571e8c0f544ad895a12ac20191aaa50b16e42698831108e1a5289ec2a90446088489e4ee389e23b8a7d4c6e71f514a0e0c580910e69015e02b84230809200e21f8802a503074c2db870d0b4e162a880c58f0a8a440293fc43f092549f6480837311e949ee1e383c90ab2465a93cc6530caa25a2495d279124e1ab449552798d661abc4b8527789fa2292938c3c70bbe17342ad850d1ece05ac3644e3d812249c271dce3b1bd219f471e52758ce212ba939c669123949c61e383c90aba10da8f6d1ed1b6d49be0e685af870616bc936c52103d149ae1ae858aa4d316d427983c924c31b9c93052678b2212d421f9171225549961e383c9011a157421952638b1e35ec89552618316150292fc193063d49664b5895f079e25ca920c337237544f618b823104663b7c748836890371b5c89e481581ca112c254459787e2167c2aa83cf02a614042cb88151016206a7d2c4d11f4918fe307863f0bc51c8e14a92408e3b1c742b18722a483194c34847c786fe0cbc3e3523d8ac615ac7c2522185f217f4177869f0d8d328e92f874f249e02840d392548e9f31d492c8c6a87db010c2ff83ec8743497c63a83a118c6497c1d0924f04f2495492d8c6a874316dc92183a1248248821d0c2e10e9e0e8258ac46d1d810e862be857b0a6e14e41b683a116291d3e1768ca3104a1d3a651c5370af60b8417686a5044608542be85b50b6e0da43a7863d034e00742f1923d04660e8a58ac31b1629316e62d8ca309fa3242489c913122e178a92fc3bf247149761708368a49b4934624525b8142069a752c20f1d49496613c8c62a4af00340665255993a31d41438c6297c32f8410f5253814209ba928c699054d493e624924f18c52c5658a8c8ca49f0a1463a52418b6e490410452218a7216dc2939220a49b318c1458c9ca483022c1034bff80e62f863b687ac966b174432f4b21874a48e258ac5b50b6e490458a8b2117fe2cd258ad2410b6a16dc58a8be107062f42925c669153548ce16d8368a45b16d42db922d160a48cc5b4484f94fa2a8c4278a929e9f15f42bd8f4ea49303f4027806ea48f1ecc91a4fa78dbe3e9a2b7c56f0a4e0b841718f6ea48b03ec1024ef19de248d2921c34b040d49062db924106fa0dec1bb8b12a48316d42db8b0506f22da291fc5b7041148f62be857b0a6e16d429c85b706d20c741d1474f8af615bc397874e96430e141c08b20a47701449174bff86fe2ffa1d0c5b50b6e0e82117c051045d48e62da8750a46f0e943a8523580a648ba919c37f16ed48c638c874a845b014c116522f8c1a08b2916c5b722f148ae04e80f2a453014c305822ca44f029c13b522585d20c72911c1c10b2a0772910c1bd040d487e2a785c0a2571514895474f8b6a1d3a90ec3b91cc9486e1678d8ea4330bc428482eea42f18f477a43e99d820fa401e8266a42b1fe43b7449387e212ec24952138d3e0aea612c4cd1849484625b84bd184d309626084d31849483e1f0847ca183169c860520d827e0294011520b8a9a1702904c05b22bd481e2a9862721d548162ca8f4b0b79480e6848d770516377276bc6991dad480631e86010cbd47fe02080cca3fb189c46051bd8a9e46f42e051fb908e20c28ded1bd106147e62d285a71d9547de006801b018947d609984e6a3e7181417486cca3e336e46c482791bb547be6c48d25050a376a8f6cd8704fe348a8f5c2f902820afa6fed1eb1bfa33fc1408cf29bfb0a0c6fe51eb9a4e362c13f8dbaa3d3046c09784a8a3cf002400c8170a3cb38546d982831a3d256e313895a802b005400b8fa292db25b426984cd12ad25b64ad84bd12d9478e70983511b7147863be8836a1bb02e408a49d5a1ba02f405b89d4a1bb264405d8ac29bfb0a2c6b84d7da1ba079a687c27904fa09ec6be8dfd2342343a6e7ccf5216936466e38dcf06a2367a6bdce7f03c135d66ba8d9104fa35ea8efc64304e1477603f8022a3b744fc7e151d9803205d28ebccf5234a03128ead1d5065e0ca451051d594460cd45a251d38a923ee28e8c03f02e9078e05b89d683b7076c2b281e2a39f))) (q (q (ReplayFast.packedGroup 6 0x4f8622284aaa7bf1acc87c52ab8b1e4aaa9eece7d0e414e161ba9384a7b713dc27a82bea7b31bfc9ebc6530e414f560488e8a9f7b16cc7de50d5898603644058eab0ad6159c86a53d387c61432868c0d921a14f468d48ef71ed94d362a786272732134c417934d1f394f3e1df8266a79b39c431653c5865e2f6a867d3c5219d4f2e2238272a19f130c86753c781b24f1a978c29525e14a5614a92949f6301b47d853c9888a13749dd8483212f199c84b53c7a19e4f1628f8496a787194c9e0c2950d294efe311910c8e371c6c37853bd8d5a1bc29ddc44509ba43c29dcc4c30b2216ec4158eab10164ee27c7c5e31d223e3a9dcc43f01b243528e4c7a11d56203c41591c8a6ef16549bb85baa76f3f743a853b58c4e4a1287fc59521fe488a9d9c4c118213e3629981891f1905de0bb8e4ca763054c281500b82f6402a9d7c6670c4e134c346864b0e5d402e19a900aa75b003400f816ea75733d406650af8b4e138c0478f6d07ae1ae421a8629215e445a9d4cf6f0a26156476053a78b1e055435992b4981f134c2668c0e9cef4bec73b53a5805217b410f53a382824e860228174a73f0cdc511539d85260eb29cdc4d30aa616947ce47eb8fd63d94905539989a61702812c62720494e5e0a48f5ea1fb43f43f55395a15a4e4e72f872e9b8b05846e2539190c22d4a8bbc54f22ed4e3e0c1837903d94e362ae8169009545de3f187eb1e863d948bb538b83161b9c1cc938921ee16d438684f10b4a156c93485411dbe1864202849f0b154e2610d821706414e1e1a58262a70b0de45ac53839ca63d34414538182ae20829bfc23111b54df6559815515d54dee3368746a6f3086c10c83649f7f1b0c7df50618b4a41823e8c7d10671428622481d721414dde41693758f2243a29b9c0e91dbd4dc62ff85fd1ecd4dbe0a490e8a1db1abc87c4811807e05c23d2c8110f4a079a403c5ff0cb9195e32b9357100e43b232bc5a10cad0bae8d482eb1ed9195e32b93571f6e1c82797c4df1e5d4db62e8865c9853134c2608c28a6d34da442c536b90d24da67b2933ca6cf177432e53658d5a40aa9b1c4e307ae11fa7c2c5931f094d8602a8022a6bf0eb480381e0949705ec0c18a4aa6bb00a410f535b83062d9a8bbd177212537160ea8dc48887110c23f535983be401c1d6484d8b8a21329abc59f017a07825d0cba101b226ea1a9c1cd06a54d563568f50a6a7135408a535187c2144a9a7c44509be120a9a6c14922c54d2e377871ca6930a441d64fa9867a3ea29a3cfe707614d1605b81e0a687199c994534185260ec299fc6530e39438e02d80f080970f7c75b91a52386012a3d1c7a303d112ce25990e2a67b153c7f0533b87ae1564772807d08654ce60a491569fc3164c2de485b9fc2216a99bc1550b314cd633990f6a17b146c85e53338936150277cc50d1df23dba96ac2971355440e88192d50ce51be63138553100a1be428e8f94a6631e443f28e7aa65f189c5a548618a921acc430532d82a62882430c1c110c14c961d28752946f0cb41998337146d4b8e1968337149521762a7832d10b92f3e0c492e2979b4c945e68bcea0831ba4820532b9d6e06f2994c6e7073243da993c18b068a06f28c2c18b01220d14745459d8b3a4612992c2c1179a1acc61d53238d821aec2f153218d4e192c33b44ff8a9213fa98fc3331e714c761499294a00313248004f1b9e3607aa323c36b0c8e113a73dc297076112e625c8e7aa637189c80853198d5e1ab45a84ee587923b9298bc2a9262d2ec619a832f17614c5e19e82f2a62b0cf47624bc18c4e2f02864c7710ed11be640288010df2432420a531389a202ec988c65508bd3c4e36d832d0de91f362fa862c854f0cdc4028f7d0f9a404472a92411e260c1c185869902720a9a987cea500a23c3a153c2a71d723a92986c7b10f820a9a985c6bf1edd4c263b087b6a60f1b6c2ab87e30fce1f244028f7d060e395416681a29cdf13847375305811e10e2981c37516e5440e2e39102a60336046fd82c91ac14bfe2e685df0d914bf62ea85df0dd64a5a97dc5cf0bae18b297cc5cd0baa18b297bd1730c5949d62ea83c90bb60f2c93a4fcf8a923f3a97ac18b063d4bce7a18738a1b310a4213826707cf012486c403d87ce0f94760803d0bf2099a978c6550d294bbe0478264a5db01148b751eba3d60bc2975c09d01e14ba60a082bca5cf173c2ee865ea5cb195414a80bb1a194b8e1ff8ee2a093172c82452e18c7a09d296fc07b04620972605c38516c91186133911725b9117622e856108c12fc6605838306fe2fc2605cc0b070a2f5a830c6c320c14b76133825d0c2a398a82fc42720bd4b6e0a08368a5b314ac296831aa5af0ffc0418436a5ab17242ec86c8a5a717242ec86c6a5a30a544e752cf8a4e162a966c69f25614b2e2fe85ff0a254b261ff8438a58f1abc95a50df896a471a064c0a10191039607290dea58b2eac1c18b72a5870cbc36d88050f9a395418386a7053a0bca960c403095d4afe09c82a6a53f1b5c94f52bd8b660fec77152bb97a601b44e652b99cfa3d42243c52b090d4ade1c19094a56b153c2de882f100a3df485f50cd886e433421a52b387f6205287cc6db21f141e626383cf20f216ea958c6050d914abe25584af07f613aa750c5b50e263a841b550619ede156483051958b924652956c21505dd) (ReplayFast.packedGroup 6 0x198a153c6db054e05fc983459982a61662a42c595038e520e05b8d7b0b7d520602d80f4a38b01248e2547f841608240c390a4a8fb06342a047eb86861b9c18f43af8fd60ebaa3dc32d1f3142b638490aca8f3165405b829128d551de0a98500a5e74bcc79d417d809e05f40d054758d5a41ca2ced3570ad61672963c5a102a24b1aa39c1d30b154ec62cd93b0a17b0cdc85e9240a8e30ec47f3819e82db05b4025508b8b36054c0ee43878eb21f741c344bf897e422a25cc59f017212e220bc4170292067c0d086ef033551be2d2858aa8db021c0de546b854a16faa34c28919a5519604581bca6a701b49a953638c82113a99dd4650b0e15dc27191a926c6423c09f941301824cec7e554678a7610caa32c5870aee138c1ed80c308fd518e1708f60a823086c10b83168bcf179ca084dc183a61c4c1cd836a998b37042088cc4996f00ac65b54618b460f5c23e47ef8fde16f2a2fd4251fe13f3e35983351f9d5176759863d019e09d27a5cf4b1e75516e07e81a0a8b3139c7b684e8961b2cf45865457843608641b7538589ea0af29bdc921065224ba586cb0d1621379e05480f4967b1abc3598b3c9bcb4e14579837315e9378e6f18de70cf237929b6cf7b26f54d763fc876f00e12c363568b0ca4c316d49304d6f850635ba969c5c726d9460e96990848be317c49ae4af796d62bdc1bf8b5a9f1b06147c65113852e0eba1d4c373075139468898e511c3e19e471051139c4638a43428e2aa06f40dc8c191131b4140de6bb8d8b04fa35c2706ce0d1ac10b2e16582c705a235fa165cd81059637ea706d0371c193ff62cd8ffc81ef129407b41af837606bc2a053d78dae50ca8e3c5a127ad39f673e91c6a1fb43f41d65083a106178a83ac54f20ea44020d1c17f065e068a0e6c1cd0b5e20aa7a4cf490755449e89387469c9f14cc2928e4ea8ab02848a45453a6f21c4c373836b1d8a3b7aa28d2cb0a263dbc23c85592135513e3a28674815f11343248589015d51362fc83ea88a7114c20683d282b7109c1f240038006056a778cef1043d26d6083848b136938167028d4b1b1e0b346bf4e059c0a357c1658d6a9c0b0b541648e04a89717a410f422f85fe08baa24c193215616240fc516d865645b2040c55d1dca008c0408432a71b01548cf508f811a15742d183d72352138c9c6843302c63b94060908ea88f04e40ad43fd87fa10daa22c013003203d2a21c13f03b151062c785910b2a2b6a80dc54f203550fe2ca9223287b1e4441685be9afb07042a785951af94dde2a79376a877153c83b5171887e12d432891710b7d50e626780bb0b875054152d1e1022108be3d987bf045e170c15254378bce10440009215a42a0f4a5dcc6d70db62ee2a1ace7f206550ce2a786270b723c7e78f86f0a86313dc2788174a85f013c01280fd00e550062f38ea507a61fcc3d85203a4065002a16c1d30e263dd484f836aa857457c904819103f150a67d4874c8337155428f819b0835218e2ad88628097156402554278e621d4235ec38b284a0aa41b2831705de0bc411982311f961b1435e826d0bc550961c5913ca847191413a54219c0a363c1618e0ca83f487c7a29100892f202c7a18496a83b18f431c836aa407507490182851a4d507614582871a1150066c594012405506e786906ca8331b7c18554178c8a09c2a0ac591099e16fa2b6c5ad0b2215b2436c86d2201504e09f816ea1571b9c3a34497892e125428e90aa8acb20ac7a19101105e1b5c0bf837b054d158626187a1105615942b0541188220f4a9e3c15919cd20ce14b883322b547260bd914a9e9b434c7a6933ca25f44bc17950178b2a16f2407c6ad1e4d1e960a4819d082d07360e68703202e17023d0c80b1d564f1a28bc7a12392203c28b84968ac316fc2e085610f49503e2c985bea81b20b4799940b8b264f62a04c3bd06994a3e0ea928e9fd3154c7f44f57820a3d5a7cec5531f3944f610a913ca3af13c48eb50898a8e422285fc557217d41ae0bf906a9e2b0cbc78a509d8a9242728aac33d22a943ae2a990ea8b2f12dc2cb4807900e11fa95cc59325723f82399c2e30d3e1b3a1f7c3ef0a3a1ccc25745af839a3d0c75587030b5d501e1be86690e6d433e30d8f0aa0d3060c83447a58a361e922b2c5650b7d1e9606c87a5092907b606c84c303da16fc1b8882b0e8e3aac4058667219d50160a48848a4db135490541ed898616fc0f6882a8e73138c24047379d563d0c39b87390ad649b2a01c6050d9d50061448cf2a7ff20ac2df53fd9e9a16fa7c0cf811c914ece0228224a6a345f4976872ea58317f436752aba2f64d441124d3d87960f1c24244918cce124266fccdf021234f2814c4f709ea0aea3c3c7871efa3aac4179028a5471114960523d89a64eca873c347254540a68ce8565205139a62a8817b070a1b7c809923d0aca39a2834c6df1cd121d6873887483db202c75580d903da07ac28f90689763153c9554a3b976228ec1948a429e933d242e053d586964f52959c4e125654fee02080c8a7f3112405753f78cb619b2360d3950d761b029fad18517151b062f186c1272944c62799130a7e706c413253f18c0e46141f5512fa25e0bba9f7d18518054fb626c85c0a5e74bcc41553eb8c4e1a329f4ce2d1b7e09f46f053e789ea1b32947c2b3251d4ab610d92aca7cb020474553e389be)) (q (ReplayFast.packedGroup 6 0x25dc4878595120e07342a784c10b7620b479987910402139c61481c706ee49c471b900d12d24d944b04e379126461c44643778b52532c2ad8595038e0f1c0ef81490a220ddc35386db205650cc4ae4c298aba0f1c1e48091086525de0e68749121e241c2ca854f098216ec4158f43123a25b638190ba90a70524353885291c7176c2ef85d50b9a244a46fc6ad12dd23664998f9f12c123360a48153235225c2457c559097716941e3800f004212ec286487fa6ca24d2436c8df11c653349b288e0902f229435688aa875325cc356897886ef0f1c28685110b4a1a9c815893c839b07344808907001e13cc01083c9003a005c1bb890f0752130440b807710da225c2ae9261283e2342436c00f0042241c48081cd06ee243c1d4801d002e130440b80770a9e0f242e0941f105620b44688eab1e6616d43738f5b115e064c77180790b1e4d5446787071c6d205e2a7832d06e63d221d4c54f001e008400e8017038e20a42ca882b105a20dc75587910fda077ca3d814907523ee4813886d113a247c0fd93d511b205e440b486d8b2a071c414882d0f22077c0a488990aba023499343a9921216540e38829105a1e440ef8149078e156428685110b4a1a9c815891686ef073448083a906ee223c466859b038e0a5c4368f87115225dc2ae9269126e0dcc05b935e90db0cdc99890269073188c71e4377875225bc3a981cd12020ea40078559078e169428680211ece1b0c0b786a702920ddc4bb84f30792498441c89370f8a1f94a3d437786ee4c7c4368297110520e627983c924c224a441c8936875307344808907078e0ea443f88290b2a20b43c88f5f029230a44b68559299125b64b689b698531654414882d0f223d7c0a48f331212071c1e3855923521444353905b112640344b4487f8a9e232c43f855909824fb4a0f882d105e234479988051852233c8c385931ea21a9c7b688c29853153c1e3800f09e600841e4801d002e16942868f670d4e1b0c789816f24c201da1d4c901039a241c0078021003a005c2c78c2910fe130414b90750b7e234441688371e661fb49aa88cf0e0e3d9403b832d07513d9637389070b1e07b44578e37a382430a614c58f09e60f244149075105a20dc3c887ed204e51ec4b6887d112a256c442496d898652124adc55d24c1216689f902690a71684819879910d63d4225dd4cf1ecd073648389010ea607342d283c70976156c7cb850d1ece0524353895b0a9e13044298f1310b2189c49894cb283e257a42ccf130de61bc419986d7125a532c48f4853801e008400e801710a2214c42c8f430f8a3d94880882911a222d4a65883900ed256e3a981cd0b4a0f1c25d855b1ece1a9c28681491f2e24044ad89290ea20ccca6586f3126e214c3e28838897724043a981cd121e241c2a784c10b82241c260882d0f2212ec0a48c2912da225a614c5a5066e4d34460896d8b2a3d7a25dc82f0b4a0f1c28986a70d8625b419b8f9d105e3df440285a5217a12ec460496d8b4a0f1c28986c31142226c199939a89770544a6841cd839a25b427292f912060f1c3138e37120a0f3c48441cd8ea224043a985a7097625bc61481cd0b6e256431383c7001e0f2c010801d002e1c1c8988079037e20a42ca882d0f22078494290c4839b25bc1a788e106ea07344b985b5293112ee48189010ea612ec466858f20f2169c1e383cb0c4e4a1480a8484a50b192c1499284a0f3169c1e3800f07960074274907889771d4c480890f0b36071c2d389070976498c0588d3d0c960a4c9da54d1866e24a49a68922a99f1b0c0b754cd8b4649c2a65c4f30792156c93054c98b4a1432a24c39d2891508631186271c7a253283cc0c508fd35ee05b8d7a9cfb151483c48758976222a165c2cb284115b643a90188a2b13044b58979299223440e3856d230e145473e459791a225cc2cb895ea9931c0c37f89789fcf155ca3d8fe722d9531e38694c2a98b156c28654c38b6e074c89854c1a3824ca2a3ac54f28e952663839498a957156ca5552978b6e064c94b50058a9a4012a5fc2a50b7552f63ac87dca97716947b354b9825a032a9dec6e70ea117c616885f0a1df3cec0a890ee8e671814399509589b252127a2d0951e8a39228e5c5470c4e4ef23b2c70321263d148e5420f841e18343b24b8989a613045c454b7a4de0aea8a6c25d229a099aa5ac2391d4552ce2d38fbc854f1f9c19682a6a8e30544a3854b1887210d41ed8ee4a3730fc425e86692372429aa57c1510b363f3a856c6bb21590d4e38183529e730cdc79c484d8b0e11f235bc84d0d6d529e37182b506355056a539414a95b02e4a0a8e7f03b552ae0b58510a2870e3c8a154a9a85a42927c3c37710d93dde01f8f7702e1166619b85988aab15547c351c3a38645eaa0dc59b1fb13ac6758941aa32313dc8c854a79cfe40322f3c02b0bcd4bbe14c92eea94b022c10454a387260c7aa50c1e71056146c2dd549f89c6120aa4ec46d2215526e2a89136a933007401081d92261525e0aa8bb0a92b11bc82f412f825e524e23780caa6bb013c01585eb081a114c082935ca923156c7b3422f827208ba825c0512095523e2d191c4a91b0044062548b825e0a6a928c13924a152263fc876f00e91b3e2ec86ce95b7522456d4983930602ec05e897a9307260c05b8a00a91302ec4db5487931a1abc4cd53078bb2) (ReplayFast.packedGroup 6 0x7042ca8561125e1b6c0c1943b2842406c378937b1f2e255427686b10d52207c1fb848f091a1a343fd8633107a1c122b0cfdd299624847f2895480ef01e47a880930ea2003c010801d002e21742b094c100ed158603c8093120e1d442ca8f1329823d4225dc09300f2153c48384c10b8220aca03890088b302dc0884093921e176c2ea8f510e9219bc03c89070a9e024c44c8201098217044158eab1016116444a92730ac1116626090d11101024e2a78749033205ec22c84bb115e024c80b914b105620bc4058f43100a165c496895f0c4e3d0480889428b2f44cc8dc89311e82248a049d2f90b5a47f446888c10cd21b5c1f88093195a148a22cc8b30332153c80b882d0f223d2216ec8f52266247203cc079121d024e4068873237101e646b845903fa073447e80790a9e241c1e584f3003a005c1c681ff01260b742e0882b105e3df407a8fc9214a25640bc853f10da031c940874912d6165c44c486d87e2153c2d686d7103e13b448442dd898621d2049c1ff003a005c43683bf096607fc1c681d300f20f1c00e801701ea4294296889f10fa024c7b388cb0a19024e1e380211f5e024c77982dd0a21024e00b800f0126453243ec8430aea3ebc92e82e30a21210e7b382ed0a1912d617082e30a250dde0b78512818f176c2ea93350e9501e60ff837710861a9c7a8854f120e0f1c0078021003a005c43f80790ab23db42888f670292163406385bb105e20147be84b5129a22b403b44b58a9e068c44240c7898612d44464079920e13047a883771086003c010801d002e031c03c854f0b8220bc7be887f078e0f2c27986ad1172233c19781a3250213f41de84e71c1d031e7a8887f06ee210c00780211e7605c44178f7d018e26dc7cf8884818f3cec4178f7d10fe003c00e80c7097224d419783bd018a02dc68b44b98d5a3e7c49e40c790fe0f2c279928111b2003c00e80c70172139c67483bd02a63464197893486ef210c7a88907001e0f2c2798021003a21f42618377114a1ab489588ab105a4a043f088a3018e05c444b84b9017213f446643778d4e0f1c2ac8f6d0a22225c1bb88a290873d4442184b30ab2227c44c84b30ab20e340e9854f120e0f1c0078021003a005c0ff887f1186232c8d4850d0b1a16f441788051caa01dc49e8885126602e48b848cb85ca0d941b4801d1d2d230e2ac854f078e003c010801d002e3db42888f67029216342de882f100a395403b8885115b52b4499489f878e003c010816f25fe1442421cf51113207fc421887f101d210e2a785651c9a20bc43f88051caa22e2407c9352332232a2b2c15320e5116646b8f51124a11643a684b38b4a531a22cc45929861beca638917101e242222cc9250e9a24041e584f3250215942c68925120e116448286d70a9e241c0078021003a005c86f882b101612cc47a8fc901a249fc4218e8100f1210e88f884311322424a5788ec9087157448144b3920e153c86f88370fda210a22cc3cb09e64a042a7897312d6234421f84b521be20ac416882f10161f8474388051efa3f94496911f12861b6c1968f9f0dee22b42ae925912be116433c84b28acb24942a785b7120e25842b2897312d6437c416882f1d0e3df42d488d11fca24b488f92fd1286061c7cf88ac8acb258449289070dae153c2db800f0042007400b85a9113e253c461807921be20bc4028e8125fa22e40c393df0aca225a740d11f116a0ccc790494f921220a44168e871fca20bc7be894f223e23b24a7c5b725fa05e40c38fb91131227e2a785b7129e22f44aa90df105a20bc7438f7d1fca248488f92fd02f2061c7dc889e92c324941e584f325021d324abc9691266228c8278960929b395474081a2924b1d4c38994c30a9e0f2c27992810b4a25344a788c312c220a4416882f1d0e20147be8fe5124a447c49986db065a3e7c7c986f7114620e44ab494d8e260e6c0e985db0baa253433991269f73054c7cf9241125d25664ac88c112623e7c450494d920e153c86f88370efa20bc7be882b101612d438994c30b4a0f2c279928101a249fc85886671eea430c2958fb9129a256446089311f3e397445081fb11153ee61e383c91f72048c08f84329f73139c614820a9f0f0aa419d912e9f070cac9a3916c9ecb12d42c885190a3a16ec86b8f889eb702347454f51839a23f27a4c1c11212145444c4f13920222cc47a8e5309824ff271bc6530d1925de7c1882c92bb13f46b448cd89ce33a23d0c2951a11145e2ca81c10986036428b87a1294121fe00e801710db03d47e44377829252b20e6c8b3121e07342ca89070a9e13042dd882b1e8625b41bb8749123914562ca8fd886ef0ddc4878595120e153c26085bb105a3ccc3c8851527b216540e388ab1fb225c228ac907121e0ddc2ca854f098216ec4168f3327b214542ca854f098216ec4168791038e4d5c4b445158b2a153c26085bb105a1e440e385151156077c2d185950a9e13042dd882f100223344ae8627200a06749a645158b2a153c2dd83a9905a3ccc9ec4377920e243c2ca854f098216ec4158f4312da20b4799897706ee25e428a905b299a0ea21bbc977121e165448381cd0a9e13042dd882b1d5613cc1e4837708a2533471b855d24c221fc86981fd10d921fe43f893c9c6f241c0e6890f098225dc1bb8201299a4be42748e1f0c4e25749b2895886ef)))) (q (q (q (ReplayFast.packedGroup 6 0x44448182dd1062211c41b877d105e13642ef80d11166116614a84588bbf240c00783cb079212bc2e186670e924fac48b83c9001e0f2c257866709523df44008805120617542e6862d0c4e1a4c2ef8839299a22622efc627122e177c2e689090d8e1ab484481031a91123e3a48817122d044644082950226243c44084d9001e0f1c90f883710621df442388b3101e1d2448b848f01a2044405880b9120a13749dd90970901203e00785db0baa19c42e193bb01a2396c482448f801e0f2c1e484af1ce2199c7d289048227243c4408901116616540898903091e226419b88328227243c44084d9243e20c4423811311fa203c00783cb0792189c3498667107a129a247c11311fa20f46144113921e220440784d9001e0f1c1e583c9243e20dc418877d108e123c484886d0952129c068866702261a4c03286230c4e10d4481448f8baa17342ed85df121e220426c8901243e20c442388370fda20b4799941f123a203c2c7935512261c1c48083ad07620dc493e8375066e1b9c85588d711324a5c333855d091e1a4a436c901121e12c4a0f891d243e20dc3f6880f075a0ec493e83372996226241ec7530962243c4408901243e20dc3be83cb09e6007400b88b3107a170c06880f11cba4a04482483d8e1a12c4487921f1062211c407800f07960f2400e801710da530c41e80f109ba12bc48186671f5521b600788b30962243c4408901243e20c442388370efa20bc7be882d1d0e203c1e583c90aee16942d38909120a13ac7f28e5d21ba23b47ab908d0c4623d471e8f9f113120f64878905099a164400785b3116616fc41687910e1a0f2c279858b037e4d5a41cc4b10aae003c328890509ba168c8288902902f199c440890f09b2164c40b8831108e1c8a40bc5bf121d203e48082971101203604e811d093a52023fdcde515ed1fae1cd942c8f1300aca004759805650da39cc025249115962a285648347155c0d1471b83161faa382c54b28ed114e2f584528d9f164473e41cd8be60732360c2cd24a11a360328cb68c67152c9d841ed832a07b22e1d275001d16b62d386c08b2f169c9ca45618aa63ec22a6c17f258508dea0882368a2f169495244ef89a63e7225dc4c521a112e619e913c891b01249f8441b8b464aaa1fbc4d125290f5626892f0807b436401e43c183ae3a8216ec54d273107b6041937e839b00d41ea41b784be06dc13040f3899e170a06ec1c12689036e2d193d2816b1724367407999ca33b41638ce280ef166c05a815703b9003e03b800f0ea501ae1a5946480430794103400f801e080403b80db00d6003c459807903ca241c00e801701e603744ba888f1252036401040dd905220ac06e81cd11263f3444141cd838220a4415854f2772435447681771f8e25a4a66897081bb25e4496889521aa3f1a06dc0db00ee01ac03c88b30382238c733891c81b73d44063893700d60b7403c40c78bb600741c582a904e60d92035c00f040222cc4878829105e20144158eab0b2a153c7a88713001e01e40e0807703ca241c00e801701e601ac063817701b6224c4db90ed2996221206dc82910563aac2ca81c101b207b488780210dce060c49e40c7910607b488786e70306247a035c829105e20144168f3310563aac2ca854f0e2607047ee806b0a2e4ee40f6910f21aa1b4c0c1893d12661c6ca6686ad126901ae2a783c71126221436d806728661bc441c888a80cf1a9c35694ab136d008616086af25fe351a007c079116601dc7a8800f0bbe0084033817101b63e1c063881701ba20a44178f7d097224d436d832f1f7601ac4ac40dd91be25d2063c5db01b6003c010817114e2177c2e686c7262e197406388ab0ca638b2063c0c70aca12ec7da40db94e224ac06d80dd12de25c4493859521dd03762b2900b1251036e45488a502ee226a035cf5100ee22cc2ed8067077a01e40f28205011e003c01081710bbe173436381c1120e19740359317039a036c06e812d102e0f044b789710982194c71043c189721e2484540dd8b9a176c32e83c701ba138c93c8d1b197233ac696819d24ed03762e685db0cba0f1c240927901ba12dc69841cd878e02c405e873901bb255c4b340db94e2036c45488a50982498a06dc0c720fe15944ba40c7901e25ba035c0770b9a176c32e8299011e0ef42ef86c71ea20f1c00783c912560fdc1128d75071e09749019043025a43dc295843280cf01e40f282051ea212341fb838f0bb60f1c00e85d50b9a005c033862d0ab2023c1de8299228609cc8a68fa11085019e1e383c900ce156493d8133086d019e7a883f7071e1cc407d807911660e9403b81cd120e123c06385610dce243c2608829105e200441585950a9e07042d683c10b2e406c0338183065e50ec450887701ba036c1f884150836207c015806f09de3bf2033c80b1d5616b41e08931127a227443c83f1083605ec7c2881f10de01ac033838909de036ca5e4597905220bc7be882b1d5616542a783c10a421b6c376943b22120e2444e88791c8e3fdc06e80db0fba009c0a587588ac322cc03b8f51018e1b4c487854f1e3e20a225dc32f126d123e3138902891b3d441fb838f00ee227c29580c687ef01dc3a540939cfe4d5a03bc90f01261c647a8807903ca073448385ad0782153c10384bb0ea213042e0882b105a20bc4188e87100a211c03b887b117a) (ReplayFast.packedGroup 6 0x16142ba920e833f2334460870f033e1e3438f486b866a35823c6c5a10f1a3f0a387c8c10e1e067c435871e91831c3c51088cd033e1c7c2d08b5307530ea479d47a589a61e949a648ad85a635a2455d0fb000e467a435ce6d14610b660ac82d890d3137c253470f833e233438f88b90df622ac7e388ab10d208042ba870f0e0e21ac45986cb220a26dc26884d7098a30d461688ad187122ae434820103fa22ac4e384d109ae13145e38bc5179622b639e93ba9157160426984d9098226844e189c51e9a15741fd9261137d21a62ba87070e1e07f443488ab0e262d4c9bb8149118122ae38787070aea21ac45986cb220a39b45d1486b8b4205243c6903290d3071c2d0857510d605240da90330f1a21a2435c8b30d9621ac5878b0d205521ae59e8d6b02b239b459d48698df62c3c90f8f27105a22b458648678a8a40b240ec233063d1e6600490a28f2f062c75883208f1b1e644358fb28e3f067c45587130df61c7c5dd8fc717f51c7e3898b47033e23342d0870f0e0e1c4c37d857511a21e340fe8b250d5e070438f88690f2e20747f28c051fe622ca3c6c8d10b421c4c37d86af0e3e21a4433878d100a29440a890be91a31bec7e348cd91a2233246fc54f0d5e4da487c48d1951e067c7368a9e919b1c4c549485f83260e4c37383bd06351cee19a81550d66358a0cfc7071542067c39d81fd11d91cee383885f115623340cf88d11706070438787070e261bec2ba873b0e7e23d40c5834306364ba445991d3187523463838b3e90bf1c1c42f8b02915317e42fb8f6690bf067c466870f0e0e1c4c2ba885f0e7e22a4373818b06860c6c97488b30e0e153c80b882d0f22070447148a9a2b21c3c38387130df615d40e090e91ffa05244598c071e6e2faa42fc707115623340cf870f0aea1f6c61093391165067e454819f11fa233419a87070e2616540a88f3b10be20b40bd87911f862c9a0cfc8ab119a23f445481510e1e1c1c38985750b2a464c3c88e871f862ff41ca83351762301c79d882f1efa526c46f819f17b205e437381ff077a276418d806d25d2234460048fd8e0e28ca47acc09167e3cdc5f748ed91561c1c5c148e39ffa2e9246fc335237523662ca91da91af13644e848d18ab23be2467c595106923363838b5491970dcc196854f2409230e1958f4a918322cc5a98b4726ca2d4245ec297135122e638387529167156c77c48af80b646ba456c5a10df615d43c88f3303be408c38f48ab8e0e4c92403c8070cc122a63838ba8914b13dc9c248a3867e06f2450c8a10cfa1a2465548a1995e1a0c654489d85f21ca4910415b8bf2056a44ac4fd1539084e109889c85eb014c984421384260bd444a489b8512326a109c22305ea084c13d8c6909ea13c42978531045a188411e889b0e521b1a44dc2f5192e228c64342f585ea084c64d87c18cfa327a17ac27b18d248042289141045a185412a821309e21ca46338c3d18b2327c6508109004a48ec02887b10f6e1fcc3b68ed105e913ce2bf84f10ae20f9c75e8427090508b610c84f509e618f430085e28427227413d8c690c860864452821305b60ba411e8c851942316464b8c670c16427c629822d0f621f04360888b869e477a17ac0731116323a109cc8704f631a432182190a6214cc191889b043a0a2484f88a51142477c1398359012a316464d8c53192e321417a802d042604e4633831d00a648a417f88f32611228613d8c691136160c2c088a105c60da48ef48a184f631a414488a0914b13d4279860f0bf6178a450cc9b1142228e3778ca0914308644418c9691370c8c13d8c690c86086414782ef05f2477c15488231136097a44ec28518c1226e27a84f32249226631b88978bfa1ca432e489599361a1c64b42f58c9618dc17a489383ee081a115c60d04550bd627a84f3042e186c2f1822305ea17f463247598dde317222bc4570eb1223e278852f0a4a10dc21c846f07cd223627884f72741222e2038ebc910b1c643a948838c1e220a3c4c4110f11220e27a84f30bea4452440c6370ce521fe027810300e521f6029822890f700dc27984f7013a4d8243cc4f109ee204243bcc59033a30f243ac525259d21be245886da46a1edc3bc80e0907b377468482831b4103c60788285051209ec6b940f181e233dc13c8d0281e309f41438cee803b005c00e80f0907315740488f34902f205c26884cd13c9205e4f184d9184d203e2d9852f0942162a328ce0d2302352c1688d6a8bbf0ed409081f70411123e735839e86bf0d7c93541eb828205c2089c1d3222104464878111001e123c06880eb11ae177c0078111091e03ac46b80d1121e044c48083cb079222cc0e088292876048c415882f106214842538c291d5620144238667120607ac26986271f2a0e9c349448f8222044c480890f0796003c1e484a90962137c48284af0cce424448182dd1062211c98e41138222243c00783cb0226235c24784e12122499406885df913215440bd90771165123e08885d50bb6003c1e583c9091e19c42e18123094d123e487890309a6044c46b8111001e0f2c1e4848f09be12a445980d11afa05ec1008898891f240c088800f07960f243a4848f094e048c257448f8cce243c48292931062211c26989170ca24faa089c1ff0223003c1e585db0792175408981110bbe13ac253848f0ce1177e089890f1102)) (q (ReplayFast.packedGroup 6 0x8041d448c99052231641687910f0f071c9a243a9875228bc79d88370fda1e1c5bf48c39e7620b4799859527b11e1e19b9340875305742ca87870e9228bc1d48ba48f0f2e9c7958aff03fe42544db4781877e37520aeca9d02ba2dc21bcc39d0dce3b140c381f910ae160c043816721b649820aec15d06f21e043c3483b8696088441d486b852a51aa41dc08704b91e1e41d87530f0e447c57f478796fe165457f8b51066607ec3c3485f86660ec241dc59516fe2bfc5b181fb065a1e1e41989b68f030de40ae878116fe4edc41488370fda2d4419993408f032dfc9c18b62870f0e1c84946fd89b2520a1bcc37902b9125e05b90fe86f3072c2ca8201136e20a4416879101b9072e0fe8afe82bb2a745b881cb145e057424b8207032650a41bc4497839628bc0ae84971f92447c10580eb024605cc5a88b9d02a213046b344978396081a183c4c1092d072e5b881cb145e057418383790552217c3a54379974a16545a8931921dd0c1e0ae81cb060e0de48a18ba686f31cc43a54307945e072c5a88aff1e7620b43c881c110762e920e5ca2f02ba2e540e58b71223e05cc1de8b5102a221aa0e5cb710e922e9c79d882b1d560e2c9bc85a70b2a0724154833b215a3fb418b911d0b0e1a9c183907d01a204449eb8b8b03da50941198edf05de397c1ed81ca860f0e2c7f6858706760aa418b85a7215a4de44709425046608c41778e5f1dbe011c0e5c03f0909072657f91c916a105761838a75145e254c5b88b6302ba2a720d2c0c1201d05765d28f3b106e1fb44178f7d100a20ac7a1815d03a605fc2a881c903962dfc19581a507622e9c389942b20220a3c032862304ca48cc13041cb86e20e6c4618c2283931bf45bf415d82fe15441608a47118a23245748acf150e3f8419583790f0e20ac7fb81a51f0a3aac01381c903964e3c0ae804f0f01291e79d882b1d562bfc7298b7e92a72dc45b18a9d145e254c1c681d31e7620bc7be88050e961c4ca1583bf077a286e0bf86db065e4aa24aad3450ad6471a4a9ca2f1e7620bc40285510db6466419790110d4e188c1de910d05320812183cb95143629d454e8a4716c63cec41b87ed060e254c5fc43079e7620dc3f6830712a70cac9a0430785820c1c2d3895312aa308c103839b1b82466435386770cb619647d187eb0e03245c29990a4860f05fc79d882f1efa20ac7a187c90aa21b7c5bf832b22da0dec79f92f3034a50640a583070e024c3491d4a47940a291c52e859514e216f41968aeb906e1fb49a04a75953a28bc5b18f3b105e3df4a4d8b5094372dc438687491436074c1c68369053a317453a8bed15d605fc79d9169065e20ac41787c9100a3df461d4c5d945e2a745b18f3b105e3df4402882b0f920e3438681d306d20a740bf86df065e30ee1848227077e0ef49544a1b8e922e9c50d8c5d1633319461d8b1898cb39a457f4c5d957244cc5434c3ba2d63fea50dca472266286a61cc0b703b529d63a48a74926302344984c359c4e36241458d24862b494c901431386260c547584c2d80ba14bc2c5880f1bcd0ade2db82bb056e40a435194729853086c10a8e04984303a42228bfa8fdf15443f74c099b1e37841428d2a980f13c48d293aa97972f2c6c3469b8d361baa602c34723412fee003801101992fbe294852b0c412fae6708cb3033a341a5e5cdb704f237625e3c3c90796129c0074bc59b9a345c1448e0a96830abc76c4b2597e22c6c592838116812eee05082748fbb17cc778475b8eb61f725c3cf7928a12e0e2af8eb08037006c92b4b3da58a2c0259dcde11a5609ec6df4b359b9a35641628dc8961f31d4635827b189120f641e8b0f166a09ec6934b359b762c3e144827d19fd2c3600c800b01992bde278946e93cb174c374929c93c7003400f8174938b05642cd8e831fc9270e2ad897893432584a21492589920f3c22e40f181e224924bcc5a5207e470ca5d49758b4a144a4b9c27b1aaa35741638d5692e325c46a78db1059a36a24b8c9711aa60b146d6497185a60b1c6a6496fa3863d9a4b5c14503b12496492896b051635ba4b5ccf1050233f24b4c00b028a3bba4b3c01900160312025c5a50095258600491d892bf023c10249598b92172c822827492af181488d494f8a6614c418d494d8e922a8a4a1c3bd04cd24f6147810f0206337a38dc3930e3524de26c912d1c910a9626c82a51c9124d60e9836a9267174c76e48218b2a45640f047619c0e360c3b082d1059e385c77b8d648ec3381c6c182c31bfd1d7e0c493e48ebb0ac4352450382b2140a360c6db23320cbc808814b0ec6013c3ae87610ebe1edc3608ea50611182e3058820926315747bf492f800e0ef414c8221229924b6222901e9257133482949298b2a4d149a49479037e03448314927866639ea492c0f11af2369413f8d0c8a9b3df42a681490345248e31384d70d252486196885b0ded07ae0b981eb05e1247e139912104e2075c2c5491d99ea3c1a48bc271078209ca489c5a52615243e1a5946c9213168483741138736044a07ac0a701e9240e126846d1205241e03787af8f5e48ea482c2c102e9240e75e824f0871240613f8c6091fb171c59a48f58b4e120a476c025261d238e2d18fbc91a323442698b8691a3131c26789b0919b169c23f48c180a23a9420980271e1d1e362ca943d03b51c7e3628f6e8e1f) (ReplayFast.packedGroup 6 0x5ac38f43e386660cb45da4397865a2d9218cc3a5040e0f8c18c8e7d14610c661f185b71ce6074c35583971f9203440758a310a9e20a4415882d105e28b44058e87100a229c510833306323f9488c8a3301e61a9c38684f10b4a162c21e912109260dbc496ca290ab246ca453c731074a1ee688f874c8d570f8c65c8a3122ee1ee21f1c2931bfe064c73983a5114e28c42a78595105243f451a882d106e0dc43738ba50f221fb49c491df2682217c1918a21174e0c6c30d82ab07c6039c07180eb001e19cc01186370442289435580b1024203c21f1ce731bfe0a4c5188a35074a2e9441488370fda4d041918ba70c364c9442f8a2103261b9c2ca854f21fa0dc418d82ad271220b43c885b703f215dc0df85830b0e07849ab80b1022228ac7628e5f125a215c47a949f07c6137c5c148a7852637fc4538829106e1fb442f8a35195a2882453cdff114e3abc53c42d98d660b626ffca31105220dc3f68dff268139fe3989236860f19a41834e7d8b2a41d451247b999721ee273dd1750c5939ce1d2820a8f7337fc1d5420f841e1ee220cc5490c4e426420c4e6b8db60cb442dc85b0de939a619e945e9ccf0cf4a1244ad978e12b272ec11921f5396e37394a2845f0b1411746df87261b7a3aec7150eb9395617192cc8e0b166c38244538056114a567c1c9159d036e2ad80da99c3010ca4a44178aa6105a230cce108c1391e1cc94528d7b0cf435e456189ae158271ec5391f19383e0aa8fce81bb168406e4e0d865a4e7a493c927168937fe1968a229bcf3b9421c4dbb865a2da26d8c233062d228e0c588a2960f0cb41998b068833189c2a984189b5b0cb41998b449b530cb44d549bf865a0ccc4df4da58d163882454c8a90c5935e60d281369aeb058c9474d738022076238fc71f0bc50f862f186bf07c2524219fc4f10ab6498493486e7031616d45d2839d0c324e2419f87530b4a35bc6ab8673094a100c73288571d6a05a47b74d6f83160d1418d433f8dce062c1ce938909e2156c930926902d60cfc0de80911d920de26b3c4f10ab64984373818b2072100c9c54d6381ca39ba6b0c6a71db5036e0b480da9abb3b7c7464d53a88a3992419cd5314650c964198325168d355e7848e8c81eb017425280f49aab3a448414d5391b22d526a7c4a9001d353681f8e7290a746a44298f6c9a933b1c32e4d2d8a5a4292672cce505e1346e0a48d029a3352949934d07816e3422681c08b264d33de8188a2299c7338c5b4437b86f62d924f3c0bd13cd33c605e89b299df04440114ced852226f2675c46501950a7e4e389cf053e275a674d01316b112062d38f6a87b3120424183d9216533967f782ee99c70dcc5bb4ce1842e085412e4cb986f6288a2a5c1530a960caa496c5a71cbe121449684470ce50d568748355076132de24480e080d714ac29f806a995f1aec792490f82ce243a656c1931f510ebe26983ae9953096461dc247174f1b9c1ce925e974b1b9c1ce88b896e32dc47ba48b991721d1a5d1c4e11ce24acc066813696e30e6c29f90a495ff1194239858a830b004c0c2906c948f3c4490147218ba61c82517c373135920260ac8b528f3705243c5cf5f21d22bd235ac1590d691c862ec867286af03ac9f1433181d63cba141c28306ad0cae195878b22d90a86198947081e72c6415080f3174607243908829106e1df43f6882b1d561e6c5b1832d1ca62bfc0fd89b7222639741b880d128fd1c865b188cb16e103ce58c8721101226dc14b8ba30f3602e407980d1145e3f2457f4a2f9052165405c882d0f221aac5b848098e420a840fd8afe8f97039c031472197461e6c0e0809310511aae0e381e08c170e6ca3f43558646291a185d341200e4d5a150ca2f16322e8c0a7c33715d63cea0a5c3f710124c4a04cc6db02fe168419b81c70dfe3e641b98fe70f961f8c3f287e7029e052c15087c90fae1e4479988051efa0c2c1aa915d20b61c84808876300a2026435586350c152e2e2d08954963307245bf48e18b424f647ea93408393072454e41cb8dc60c6a0e4c1c9039623845d18b19172a26dc0e09414963308040e446df86863c5a0e4c1c915390c2605c80f2839328bc61d8ba503920e3438681d306d20a741b5874911c22e545d18b1903fe23845ca89b701723cec4178f7d100a20ac3e48ba716c605fc36f832f20221d8c1de83090c46019411382630196480432a8d1a96333cec41b877d1f9207fc06889b7099e1162273d2af09cd07261028ba3174a1d2458c8ba318762e940e4838b0e9223845ca859f067644743538299174e3cec41788050aa21b5c9eb86f10c460e2c0888b8b011e12e44a14ba5945e2e945d188e1172a3cec632c59d10592c6658c8ba68b0b16142c383688b3b3ccc3c8859c987730ec5b84c5d817a4c4261dca9d145e2e8c4708b951e7620b43c88c23838e4d5a5f6ce0b050e36025cec67f1bb51e061dc878094eb3edc8e348e188a223265d1879b82ba2a7228cd12327d90ea62d7882b27da146c28c8fd282bb05741d488c90f3629d43a98b7f11c21c1c861866703f626dc2ca84d922b60a5c41688310f22211c7af86930292189c9fa4b518b2a456a53ac15d16c6232c4648b7e948f05247ad479b82ba23240e3859516fe2bfc1ba879b2739254e2ba858508fd23862ca8ba720ea2dfa464c15d0b2a238446489b691c3))) (q (q (ReplayFast.packedGroup 6 0x39ac3f187e50fce0524353880b0b3a3df45cb87630b463c547de8f710b162e345cf852b087a0fc420984911ee90c662998531295106ee0dd831900d506ee1d287b9069e01ac5b28bab06f606ea1bcc19f05af515c757421d843a053e0a7806a843b01ac2ab8337043a2d4c5b981c70526474c18583b110ca03cc5cb87e70a42201442d8f950d4e0e5a10ed237043a2c04150c6e70fd63f2210ed2371602067c1cd81d3285601ac2ab83370526044c1d8829d0fce3df410e913716a50876035833707621f943e287e703320e941a68bb502a20a848b182d700ca188c10e826286ab395c95e432d8462098218ccb731e722eaa153c6a70d86159407941bb82fe0cdc15383aa83031b6c19686f680d70d540c088291062211c41687910b2a06ec18c83ad0f2a4c942a4878b029201ac1bc83711bca0df41ba918516ee2db438384190e8d1e561aa8319069604440c0882910563aac1d68e53038220c442388370fda20b43c88595074a371499292371fba32bc4789357268a4e74149915703c22d7c4d58371029202c42d3808b00d6436c72783c1117224a43338b61204a13045ae86930aba138c31194b08e3f111426f80e91af10eb60c088291062211c416879110563d0c2ca81bb06320e941d6910111963d7c0a48b0515e61b9c8c28af906f20dc445c84198cce0a4c81243ad83762bd41d29427030220a441b87ed03760de41b883ad15e60cb49a043ad86aa0c641a58181105220b479987910376062c7ee82a928223d5447292d90462243c76f8fed16862e2c8e389a71a363faa1bcc181105220dc3f6939c86ab0d540c08829106e1fb41bc83ad168e0dd49ce43ad875a0de60c08829105a3a1c7f2835506f21e442ca81bb06320e94079879b0b3d0d5638f841906320de40c58181105220c442388370fda20b43c892372652199c2a4829306aa40945a545498376152238fc41906320de40c081bb074a21848ab814901e6167e2ad8d188a930e941044419875a4c9418c83790316060441488370fda20b47438e611fca217c1b892370dce03cc9c483192996156c0dd8297133e249c0b48d02875b06ec578437983020de48ab8149264a0604414882b1d56394c41b87ed105e20142ca854f06322d14478833310c2217c5b192d50ab61694287939b0a1a1a9c5ae83cd0dea1bcc847851d0c461a04345868716be24c44018b6086f306ec583818106cf2bac4144181874a509c0c0433fa886162a0c0c33f264a1c7c1bc8bab052626e418c836701e6166c0c586e7068a4a2c04581c10b3e4c0c4d88149230a436c3ca9391215a04441d691ab0f464d7c3f287e70a3e14840c080b1012e1e4440288011252055c0a6841926ae309a20cc5490c4e1064800873912ca258c77e49b18b364d623cad3030b3615240e08b9f171a0eb41f88627097a1f943f387950f222004817459f86ce03cc4308fdd16a50d9e7cb8b5305260ccc0c586e7068a4a2ca65855b1a0605a4493930302c605247cb85b503820eb478d87e30fca1f9c0688eab0fae1e4440281e903be3fac290859f06ce4af44d88f95184d26c626f8979095a1d143b04367a60613c49458b7306ce0a7418d831d062642bc5cb49298b4e137c81e93f70da1249e2ad84f124c216941a286e70b6a0e649948d671d8a1864404cd5d0ce51e563f187e71d56201488381e88e3f0de478e8b64872f3db45c6437983762c0219fc1bb074a03ec10441bb9cfe06ea192ccc701fa34ea0ddc319037607ec1cb8325067e26f41498829106e1fb419f9341066626a41d28ba523be199c191829b1062211c41687910b2a061c1bc8f5f02924f5481289b086f3061c1ce86e706365044444902513a615749ea890f06f20b8487d917e87ef07440fc4325872e20a441b87ed064a1c7c1fb8da907551c7e41488370fda20b43c88595030e02dc49482910f0e076c26a83b102920cb49ea8bd2864b20a441b87ed064a26fc1d583f7945e26aa192c3250e3d0e5e0fd83a5072e4edc41488370fda061c1fb8da926810e5e0e98187072e0e6c38994571d5e1e5219fc829106e1fb44168791030e0cfa3cac829106e1fb41fb89bf26810fde41488370fda20b43c8833e872f20a441b87ed105a1e44676885f13960cfe26c892885b30dcc5b941bb863207ec5d58319074a06ec16c834b072e0e747eb8ba7067e2e9411980f30cce477c992870713720d2c992859b055a50441d2829b02222dcc3c38795108e0fdc5cb8e5f0b2e210481b4397924e0e9414d83971b990f8e3778dda85b3249c5d583a5137202dc14d8dc118e2342489080cb25021d4a0ddcbab0b6e0c641d2819f13ce0b6449383a505360f8c6e681b3037635644048d09145302dc4dc4809914e202407949e7874a0a6c493860b0ea6044c6e08c710fd64a248908967250222f46844927852226e245ec0b713cd229e06585a323ad0c9607d88291062211c4168e870f2216541d2819f064a3d7c0a488a72186199c19f80f31fca22f426c8693230a4cba453c829106e1fb44658926864b0a5c0cf83252186199c373839d105220c442388370fda061c42f84d90d26189c1a28bbd1e2e15748c288a525d240e493743258b2a0c945ac471f99c620a441b87ed1b760eaa388c5a310c51aae0d993f285b30cfc079839d068a3c5c14e8b530b36152419982d889271c442ba94cb0ab6) (ReplayFast.packedGroup 6 0x302e08389b697e301ac5494b2f80d62a3a594c06b15392a1e597806b150d2a0e594806b15051cee5598a0b02e61cea5c6cd3519ae04246f74b858b92469a1cbc39717092e2e02c819695632ac439d8a0886ab4acc1aa4b87a6523f243339070970701ac54c410d820e04346584b7d8216336a5b1c06b152d2d0e0bd855120ed2c8624484e493d317d4865860f279a2202459c8b313d12c1e9278af695d705947674a6b9a7209fc69b49e793ce32d251ecf790a21045e08b938c945f36d46a884fd1b7d28a6965865c93d3387c66784111c31158e612856293cf330c13f8cbe938f279c4e389e8879709ec69143c987920f2c6a749e793ce33724f4cd3b020237624e2c63d138a20924f3cd09020e348a4e5c06b1835271e08680ff1a810a166308c71050a311a4e2c70d123d26fe3f28c709363339c69084fd1a551f8e3f18cc71a12042c6ec49a799ce0b14688490198d224046234965a3ee397c06549639b12349413f8db890bf360c6d9827f1a3d1e6e3cd885f198d1f66003948c864b1f6419249319a8a09f469c492987ae03e2493c32f1479217e42f8dd88fa326bc035898a845f0bfc11787d0909b15dc426492180a21f9a465d1210cea3c2c84f88ca921b15d4863490b830e07e2478cb8100d62a7a470c4e9254613aa43bc877190d232e30c84a8902f135c40b48b39166386c2098ccc9167102c2068cd090e321c46bf82c51a9521c616182cf1abd2196295946690c338846c3828b1a45130e5c989b309862e5a192c3251a11217e0828d3a900706e40d685408fc7200c3f1485b8b6e51f240ec18d03f1200e08781091a451e6e3cd8ccf020e32f23f6c3630d460afa3f5ce5706391fa6020804909091f9e01280728fcb084c62347e3996a043466747d98fb232d407f8cbc8fb3040c0848cdc8f8b328464784fd18b11ee61438e268f474a1c77a90e303a63b4a3cdc10f020635023cac04f020a03823c5c025012e50bc86480be8ec7038424486728e1f04a406546f38bfe426a1b9ca9515260dcc5484297952a0a5c4c546d5a4962a8a2b1d2111856132461942d185a22eaa1f8c9f5065e2a421bec6530caa30da1a9c0b7017a27a2185c5cb0bb2197206dc0db16a50b6633b872f284640da06dc0db0e960d4c185837d033205cc2d283f10e4e1ca416c8b87007e11e4234941310ea52ea16cc30b06a6036c1be83f125da06643cc82d8883305bca0992da87e31d2c06d819902e616943cc86d51ef200fca0983f126a24ecc096870e87e3495481b93cb0d1e2bda1bec3bf0ea10c2e06d874b06a6054420c85631ab2054407983f11ad20df4143828904fa169c6a5830b278d158e2b18352883316942b18d5908320a1c1448d4b19ce40fc4ab89748ac70a643a8437d9ad20a1c144827d1a964f1c6a8804112ae028433b929886a7036c0a8874b0332082c1a9817303920efc1be435381b606643a585a506a61e6485a85630daa4bb416c46d5907a480c9a8868f8e1a508a2b1c0db0332146e1df820a8923345c6c0827f1b5d0d4e2d2819902a2082c1df8d5906a610666b4872912ea514481f8ce7050a352a1a9c287051209f46a5835319cd0df66ac837d1ad20fc639486b31ad50df6143828904fa352c9e38353a8aa3542185d1ff1aa10b660d3917e85a319a45cf40db81b60b641008a30853f172c98340db96a60c2c3a582d914520a7c0e485a501b50a7e0e089c481b728c436a8a3105b21d2c185829f1452036c1dc8343258a1d8206dc9b907160d0c06d80cb077e1e8206dc1c106fa169c386855b0daa036c37982d1018a028404f836a85a333cc1df82d124061ca4604429f861607045d5829f138e0fc45da429f861607043a58a3105b22eac3b18419053e2fc436b856317ae1c0c95b85af209a0d4c43888510f1e146c3ec81db059a44e437a44198ec610640658491139e0e141948d1f0766345a248c7630e1a12442d2868e88331c343b185a70832124643082950392156c36a878b0776156c3c58c0b076e12423c5cc75114e34223b1c0b70833273c1c2832908311bce64488a71a2d1b6611d8dfc8dab156c81f91c329211ade26f844526e63ef2347c8610391193e329865514d5158e0e083f19e7a0fc43c78563268916666c582c31c05155e0a091d08a973634694827f1b791526901917f26e23aea290cec70cbd12462ad8c8d1c0e360c3c088a7059e347c6b281090362332a20cc3bd08310a7e14f89ee88330ee470343f1870a41a21d8c06b16f90eb604f94428757189c7f443978cd22df21bed1d303910dee37182b520690d9e2ad818b11663dbc371869f06350cae0358b4886170b6451881fd16010b660358b80829f0ca472c4099944e01ae0358199074a00840a78099160108766e682851b010266035833706ce02620ddc6e91039026610e82c100d60cdc1d281bb06f624344858b73038e02645b282d90e320a4c5d283b10cce0c2c3f287e70fd22e5c3c88805108e409c07986c31eda2e347ca86270db21b5434786f30c9e193435b42d986f62dcc035833711c22ea204ccb7312162434035855705b251ec2a5832b01321f9c079814917522014767931b17190dee0dd8b2100d6155c0e98713195a2d941bd8ba9052637047c1912102a62bdc079437b837632b45b28b21052601ac2cc80f309e21b6c38981d30aae0cdc1d88f831242)) (q (ReplayFast.packedGroup 6 0x38ea25fc45b097e252453d88df149912fe22d83f503a602647e480d11292261c53d86b510523f1c35781c9105620b42b585670df62424278880b282a052453685a323523ef453384bf14dd25265198fcd08b5190646f8a408a3f0f3490343f5944a42541d8c09912f90e6e0bb81c8813325240ff80690762067c2ca806b013228ec1a683f502a23cec46c9153231a1fbc417817917a201940e9839b22c650ac852862301d70484132409983fe01a41d8819f0b6e01ac0c9839d0dce430c9c4851f03a63f2407180eb001e026479d882b101628b43a98af70b4a10f49b18641215e19cc91e81bb170e0c8c9a68c10945b07fc4a480991e7620b47438151176203ca28fc0690762067c86186670dce064c4a481ff00d60fd40a88f3b11b220ac416882f10163a1c4028f7d258e0cd48a59497217e2ff428f8bf90d4e13c42d28d5f269a2fcc7b6855920722fd47c48bf6929301a40ff832a8a0711444178f7d100220b43c88baf1766346c81590330b461e92263c4c109a6298a22ec1c908ba3a248954495899a1304534445d8b2a07245388a730a05116e0348a2087630ec41fa8f3b105e3df42a881ff00d201ac5a4913716b511062d383310a5e3ef21d8c1ff07ea1d3479d882b101601ac2208fc901a2048c0758675072e0ec426090b1060e12546558c19087a4a02220c06903fe0fd40358b4911b22daa1fac06b03fe289a1eeca2d09820c1c9ff43cf9e7620bc7be8f9e86333bf403a430fa82e477c86142a78b2a43841e784c70d9e0fcc1fa814d08b61aa4358844080d32524153870d223e074c03485b70b2a2f646e0912104162bdc0798e4d105a20bc3c887e11efa0c3c940831907ba133432a80bd08be15a484543dd80d63e7c5ee431980d629642668655017a117493383cf14b63dcc52b430f87360c62153c94917b21c1c0348b71061e0a9c79d882f100a20b43c8806b16d62d6c6688c23263616947df8b7b16f219641ee430f92922dc45ec8193067a1b9c5d3841d073a4a2c76282ab032601a4035811116d634e4668800904421b0c7e5830e97b301a43a84b7180d202624a4c0690ea5233e0888fca83970ab40e548c3919e47849a9419184420be2034c069118613643a48b51106e20c43be88471a7a06442d080b7052a116408a80d100ca0d1c4a48bd91b822dc41df8d4e97b30d1c5ec83bf195925261a388370efa0e543a4845901a20a5441888470dce450c0c994111d8a51244a491df10ae199c1df82210d22192c81b419196a220c442388370efa13641ca87490322074c85487131b820ef41df80b7052a116408a80d100ca449c6a7c66710464a9c3494d3da12a230a656cf3b0aa21b6c8cc86a71859230e6bc8f3b105e3df44028069072a1d241a381ff118626b465681d30e2650ac1df8a1b1355230e46189ba9963331c0ce8dcc985b20bc402832f277e4042610c59319612d6619a93368f1703f43c545478a8e4002539c4f914e52a1e1e491ac947728dc51d481781f6205a387c4750e1d270e61087d89367072454349699f2e270a379c4790de515be2b78ca28d831b040d143d99a7a0f62481c07b20b1229600c8968830b13dc0c24387914a355a0f6c5351859071648183e683373cec4178f7d100220144168e87105615442d584d30c4e3e540cd8d648387032c67592808323168452940698e9606441dc8f3b105e3df441687910b6e16540ff80691a9e2ddc88f81d30e1a2da41b58f9f02db448457b81c880d30ee479d88370efa20bc7be882d0f2220ac7a185510b6e0794035816d03da26cc0e9870d06d6448457b81c91f3e054c4d588f311de02dc14a84d921160a9408a856b038607140be8069070d26ce79d882f1efa15442ca8d8116b23c140d18f9f16da052476781c883db15442ca834f212a36020b6c11107723cec41b877d105a1e4488f833b032650444d989ad016e0a5426c82a5022a034403681f916da15dc0df81ed2116215c0b681c893670ceca088f3b105a1e440dd9095038e04442ca8c231a36077c4d986c30292165c873902083231d2c0c882951af307fc4be41918a9e0ee40ff897d212a02dc26c8b511af2289441b80d1223e074c386877d214a0dac08a853303220efc1de912100ca4a048a68a2b019648049724d81935a3e6c4d54d7b89b2134c4e94d798b2a02dc26c94be9ad7111426e8e71217240f26b3c5450aa228126afcd5f09a62fca6b2c4ed02a61c1440f84090341357e26084cd17ee3e445fa4d5d82a6076a497c085125d0fde94383f704dd353e5518787137905760e0815c9a8350d47f046578aa227d20aec6530cae1c74798815c8caf194c05e84cd0cad34e642b802301c6082a68dc51502b933466688a949a33468c1334ced82a628c2671d40d202d14560e3851499b704447bd4cd789a62de2668c1c71e7620b43c8941b16fd33367ae81a29913130454d47118d4e1ab438849559d5632222d0c5a112a91c4638881c8997b16846bd933c99734d940e44cb1a7ba4cf2644d0d316cd30de58e931b166d158626b806d100a20047be856092ab2d4441687911e662552619c7a5033a3e2ca194417a67a40ac26a806d105e20047be84168ac3105c2b04c2ba6d6502a0a7c6db029d309e36b8e0e984b01ac4d74c1da0d64272572cae500d63072599cb3300d62a2a574c0f315d1052e21f86690295) (ReplayFast.packedGroup 6 0x1a465c8af48967165479590131481116e4178f7d105a1e444158eab0382054c0bd907d28b6422a1cdc03102ef01a49224031839205dc018413b8b4e4e4a018c13b006226a209dc201039204ec3ed81c902763934416937500624cb40e4419b96ae486c5a2415d8b722cda09dc03107361172018c1c9033600c409d89bd0e9205744dd419b8062116a09dc031027607242a2859508b6393490d882d1d0e12644d5403184020d1c09d819b053212fc2678031195a28d43a48a33054707240aec6ad02b900c60e48e4d105a3a1c41782c1069e12cc3a48a231f5a0a8c49c893b006112ce726882f149a24fc4a084b289330cec1548498899f0804267834703920a6428a854500d2165436d8cad143e1d2450e86ad20f616f4a1983cd105a20bc50b8805011e1bc4311843509c6167450c451580d22c7c508874902a651d458e44cf839201a42ca833b055215142de882d1d0e3394733914311c9066e09d84cf040212fc0e482c1069e066a281c03b00720be20cdc545243623bc4798a2300621b5c0cd44cf840207242a28595027612fc2de882f1efa01a45068f9f02f912fe0e485450b2a128e154833b1c9a20b4743849999ca068e0888e6682fb01a4579413b82761d240e481a302fa04ec24c84a3038212fc4338b46894701a410089a289331d2424c81c1094612fe0bb8bbe8947219c8a28a38893301a458486b5164d05f60d1817d02761d2424c81a303920b042518e4d105e25144a38a5309670a8c01844a3839239344168e871f5a289224cc1c9034601a409d8a1302a651d43a48b2688bb01a457843b180d2287446c8b10834704ec3a481a304020724726882d1e66502c4dd439580d22c0a0d1c13b0e92072442c81c926ca28ca09dc1c9076204ec0bb8b4682770ec409d8b76806339344178f7d105a3a1c3c8882b1d5607042a281530aca05ec83e908b0e0a068c01842a38c4e15940cd86ed201104ee1d8813b02fb08044d6413b83920ec41ca82c108ba101c09d40318d5206840be8097006250ba09dce4d1056151490d882f1efa20b474387911d56070451288f711f6054c2b2817b20fa422c38286a9034205f404b87e7006300c43b387bf0eaa0a8c09d445d83920ec436b8a2503362db21cac39507630ec422e82011e5626f222ec3b10402116e034899e87630ec40e48f231e5628d21d8c1c91c9a20b43c880690a2a28321cac06915e90c262ad8735121e4772034c069076203bc184839503f6182c0688595016e116626c886a876301a40fd83b08323059c0c8443d8baa176c3388bc6872b01ac077839516d50fd60a69380879f13342608951211e3052153c2a70a8d0ec60778c24872b0e54077806b212a26ba1cac1fb00d10c26077875085af086c801416d80463b943e5415197b6237c606414f8cf237b2077c1fd00d10266088920c80d3026410580ef02a205b43a485511e7620bc7be913700d22d9c0a892c701dd01a6034816d033e053c1ca81d305ad0546077806902da067c0a78f3b02a22d144178f7d072a502440281d328560efc50d4151829e074c034816d0e92067c077819326521b9c33383bd174e37048218b55105a3a1c7d681c906f24af44188847169a2d2c313892a829f01a40b6874901de026479d882d0f220c240a88c39258e053a0f6cf3b175e2edc4298503176d070e1de93ce82db0ec40778f3b105e3df40b68151100a0fd41c681d30e961c341b5836900d2165419a914b274e42fc8b187ef02f20724353862300ca07e42d291b3104e427c294852b0ab218841de83bf1d4505b60f680ef1e7620dc3be83f5071a074c3a5870d06d616dc0e183cf02d9070e03483b107ea0e343a581d30e1a0da481480ef0132136405b829508b2045446180d100ca2ecc73282bb24260ef42ec8517077e07240b98beb02a6070c6ad43f587621d2c07785510132165479d882d105e20147be830902a2236489b8bdb139a206c19a90bf03921fbc35392bb1eda15645ea94bb079a133c85b43b187ea1d2c07783b11e7620b4743839103a61c341b580ef0b6e1c348908af708b50fd604c80ef07621d2c034815111b23cec417843d07e9116ea4b81c8887b3cec416879102a230e21facf7d100a064c1c885b71112221c4ed881b066a1b5c85f81c91f2a1a9c27885a513a60d040dd8f6d0ab23f6c81091b10e5e073c29043dd9cca0af21d8c30907221d2c0e9870d06d607b40778f3b105a1e442db912115ee072405b8d5c861307b407780691e7620b43c885950f0e2d1a0f6c09900d226a20a7c9d911b22722077c3f503a6053c03480ef033e0e343a4809903da2d4426c882d1e66116c22e811306120de4519884b11be29121bcc4f111c50c266a994b683db053c03480ef0e9202644c2897f11be26020a7c3f503a60e34034837901df0fd41c681d300d212fc386836901de07b451f8a4d029e0ca42a791671052072441785a5100a43e435391b30ab23eec53341ed876203bc1fa838d097e074c386836900d247345a8882d105e3a1c4028a211fca07242d2854f1446475487c8fbb0d4e24b2077ca350762136425f85b707ea074c1c68fc901a2116c414882d1d0e3f940e485a50e1a0dac57b843d013207b425984f10fc2029c1b482b303264de42ca83dd01de3ef424c84a3004628ac05c830908be0a3c3258687068206ec044872f1cc6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5ac8d4850d13a635ec28f40d981aa019403489a3164e01a401888dd211e2c8c2ad85950b72189c269882d105e20144008fe9029205ac58486af1211035601880650ab6153c2ca80d91e56405c06a882b105a3aac3c890d30402168c4f8889113a20e4c1a1814d272e0d9a0a6c71b0ab613c4930861f03160d0c36f83930b6a168c43181cb092639541df88a72156477c8bf414b82923fa206cc069160600c403280d78ab602e62a780d480cb03645ba814b03820364414882f100a1d2c018814d258e035c4e0815703da019498d80b882af07040cf882910563aac83e80d11ff60dc44178f7d100220b43c885a30b2a42ac0ab817d0171055e7b68e712205035e0a6814b01b220a441788050062035c0ab89cd1e2a4c6c4e94157905220bc7be8801105a1e4401885a30b2a01940be815680cb20a44158eab20fa03440bd882f1efa20b43c8854f006246a42718149244606840588065053204da0abcbd3077a0a6465640d78296053406c8829105e3df4400882d0f2200c42d1859501ae055c0be89d282af00c49b791a881af0cec7fd837102f620a44178f7d0a9e00c40ab80d716d9055e414882f1efa2004416879121d200c42d185950229053606c8a24829701a406c8829105e20143a580311426268c593814b16263c5498d8b22829701a49638b0900620e4c19d814d00d220a44178f7d100200c42d1859516460454414882d1e661e447f591c681b3153c06c90171056052c0ab88d912aa2d5406c8157029626ec19d8ffb06e205ec2a79017105e3df4018819b01af15648d483d71eda138c0a480d68337153c80b882f1efa200441687910062168c2ca8b8f02fb045487441579466052e2a78ce281b31d2c018806901b228741d889a5105220bc402814b163a3c5461b414b8062168c1c9833b029605362ac91a907ae3db427182e51f82465a0a5c829105e3df4400882d0f2201a40e380310b2a2cdc0ef811589a6189c9a6854f186503662a780310b4601a408a88291cda214c06c902a822b153c8158d410d4e052408a829d077a0bca08ac1c70b2a20a4416879103c220ac3eb86ff0506308206ec4b314a903666a0882f141e2c2c4008f7d0f49035e0d082e500ca415206ad2b91ac23502069c2891bb102e65de8a4f180201de4bb8f3a806300143a481c90a8a16542de882d1d0e034c7f28b57006207242a285950b7a20b43c8800501a6035c0e080771d0e3f94415819b08b60354386882f10021f844058eab0dae12ec4738a2111d62d3c06c8b4d0172453c1538149230a2d2a06cc5450b2a16f44168e871fca169c26c85950b7a20c4423882f100a02dc22c83f301a2189c7388b4a81af15142ca85bd105a3a1c7f2845c81ab15142ca85bd105a3a1c0348fe501ba2bc2069c031039215142ca85bd105a035415180050e923a1c24c8545016e43fc0a6859508b2034c06b80d901a216f441b877d09b20a5408a81c1105a1e4403b845b1062211c3f0882f09da16ac0a581572026060c36d891912362e6c291875707aa1954492854682af2d7c47988ef0caa249418c414b852a13642de8831108e20bc402870d0b56169c0a5901303061b6c48c891b0a460fcc3ab86250c4e0fe20a5c5a716d22d841cd8e7116b9035601881c90b2a15142de882d1d0e0354151800509321c3442486a70b2a15142de882d1d0e14043f0879100d202dc0ee856926262bec2ca80b708b215142de88370efa136414a8115009e00ac4188847105e3df440285a702fa1cbc7cf86db0c960fcc9da94890bcd03562ca80690062001415187490392151407d85bd105a3a1c24c84d902a628341a480d502ae05244188847106e1df441784ed0b5602dc14a845901960454027806515e61b6c24b84071d1601d40bc876f0a462c1457d814b0789125e26c80fb09d60fd61df8d0a87e71bc495093c087374ed499093d681ab07240a98069006200143a48a0d0692054c0a681570292151426c80690b2a16f44158a0d1062211c41b877d016e0a5422c811500ca436c58280d111a6235406a8afd088a39c47ab862715f10a8e01881c90a8a0a8c24b81c90062001415184bf0e920e6c1a48b77029a05242a285950b7a20b43c881c100ee20dc3be882f100a20ac16087311e7a133c0c586d711ee23ec26c81990b2a01ac05b829508b2045406b80d300ca1d5c74587d316da0ce47c942a78c4e0a9a06ac04f1e86202c8dc80d506310a8e0e485450b2a00c42de882d0f2201a43c38af481bb2d1c7958b56800b072400287db0ad500160028b5505461174002c1c90a8a00c429080dd0ace0e6c7ee856b0b4212240e084ed0b2a16ac2de882b105a20c43c8884700ee182c0c19077122a244406880d701a61b6c40f83f3171e39c45cc914f029a00141e2c3c50c4a0f521f9c183039215142ca80310b7a20ac27685ab0db6207c83b80d301ae189ca1983f30d621aa426c85450b2a16f44188847016e4f0487f864d07e9182e06e839b0ace3f742908b668b4303ec5d0935b20ed15ae29083948acf07242a285210ace01a42ca8b0316ce404c5d6456787360d2406e82a90716062c06381cb225e05240e488490d4e39a22a3c62507f114862d080308a2b3cac61840dd81ba2dd425fc1c90a8a165401888c50b7903760e485450b2a00c42de882d0f22037425f44cf99d22dda25fc0691606) (ReplayFast.packedGroup 6 0x131e4c692e515590d9e2c98366897f05a4995436786ce46744bd44bb8e520bc2259c34916c9017e02f8a3481ab169438683b901a912668d891b3031e0c6a0d0c1a1157e0dfc5464077917601da24bc927176912562d1949081b30364427400f9ac6003c2708bc689270cbc7e8445d865e2afa22dc44510d101de2a78e6d0b261abc99e89fb256a20bc5ac8335029220140e48fdf0dea2b0403b91a9158a3d94561445989a64faa0aec81702b910f60e480311c9a20ac53e8f431d562a8c7258a9085470a8c4de443b81de253220bc98f00d2273a200c9f900d229221fcca7901de282a172c2e515410fce6a58d8509fa363a1f4c2cb1ec219421eac9f7065e2a921e4c08325910a8e151899e878b13c41e243c7872650443738ec5006201a427882051aea0f16a65855b00464984043816921b50ec64c4898f226626720a0c2f902820bc21d5c6db105e44d4616439b8ada29fa1c2c3850a7a100c42b43859cf212bc2c3881c87072eac1c08b6483db07b45b9436789b2503a1aad3c915350d265d5838516010c665b2806515210b960328ba8854f1c4c76f836a85470e144d5429d967e00c454542838b221d9206eca511426153c06e41ed96ca0dfc58041dda31229fc8c58fd283971d2406d41b795922b1c55a9133150106861c1838114fd05f60be8a9083372a4c5508e6d151d05f65498381154505de25484ab08023c2a0aec8d1137100e601c8418829b130426c899681b3164c55040d5a3663b648d8401d803a170a063c6850d12376a03dc34902d64ab406386bc802f005c01880650e960efc05c8713071e16d41a4816b255a156c278807b0d8a0354043807f035a02448af92f7036e39547d7836924e23b7a06ac07b0e2616d427887350a7e062487b914d1caa0d947d78643123d01ee389816b0ab652ac17c8f7103220f1c760875f0122457c0bb826480bf32b45b4401780d208141de80d50382019400b8371071e053200bc0d500ca00c42789379125e0a643a587131682005c0998125023e01ec04783c900463b7c1e083690b460ac4330805f095a19b4111920280bf07042ca85630b7e20b43c880d8802f01943a5871316820a649bc80d50062017c13282672412457c1118011002e01840be815d0e3e0fa40cd8fa1096a0d920cdd1211d5a12ba0aec0d500be1d2c0328713053209948af817d046a48240e080310b2a057426385bf105a1e4479981e121d202c409b84e5033614ac87b88230ce618dc41e419b82923dc4353933e82bb035402f874b00ca1c4c14c826522be05f411a80170022099c11192090b6a24bc9bc81c1006213c42ca919d105a1e44799815d0b46078487480b1029204dc65882890e3a1a9c792851305e6355423683611079057633080cd0ac605720bec29904ca018401885950ab24b5c21c83d7096204b433085bf105a3ccc0ae8bc50c9e4d2c713415d8b2a16fc416879103822f140f090e9033a51a4663405f80ca1d2c14c80d500be057475186e50c1e43da0aec713053209048af8615002218b43e685c904e640da02fc0650e961c4c5a0829901aa24bc9bc80310b2a1564314805f04ba0574068812324f605dc07283ff086624a45a184950b7e35f441681830b3a29120aecba30c5218ac2ac87130b6a4de4007817711b614fc87b86731d3217647d0815d1086301c213813682ef2d049bc80231dbe0da41b582b104da445a02fc6290c5601943a585b505324de40188241047210ec00b805f1dc61b840ae866117f6480a0aec4f10b464cec6aa415780c633ba0a8c26d06d505367c28cf71469052e2e18123087903666ec81e10512388206bc47d24b611fa06ac0650113450c3a5406580ca20a4416879118460352032c08900ca2e6206acb75011330ac04440b982d6156c451818b069213c4a6583930e36072c11f928305f21b140bb4089905201946328b6e80ef13841fd808906a9019606a8b7501aa03640e080b900ca00c45a3807701ae19042ad88290d5e237c416882f12122014400814909b246a41d58bd281af02e406b80d501b200c42d18393144a0d0c99c836681af03545ba80d501ae052c7e68150829703640e080d500ca035c03b80311f9a295441486af09b2156c416882f12122014400814907564fba06bc0d501722d1a06ac031029a156c06a80d9017201942ca8b5501ae052c8d481491ebe1e444168b50829703ec41487cf105e2f9446b88051002189c0a5937681af02e406b814d0062168c2ca834307260d9c0a491591ebd053605c80d51065035e06a80d91e562eb206ac03101ae035206cc06915ea01a458180d901ae00c206cc0b900ca00c42d1806910a639b45858417141d02e605c80650062168c06a855b10c605ac28686a723520f3406c8157180103662ca806900ca02e401880d50b46218c353816b2352156c28683cd02ba0d2495680fb01b20534414882b105e3aac86988d7240e2f9206cc59500d2057428a80d91069057659b80d902b902e6032803101aa156c05c8829105e00c42ad816b0b46218c8d4850d079a1a9c26c920716d905de2da8349255a0e4c37392610e36228c747861f26da10120abc82901b3136431390eb105d03560bb806581aa2dd42a780d9202e20bc402882d0f22035403280310b4608040ab89c121da3f3487489cd13b605241a1839306cd055e2ad85a30e22)) (q (ReplayFast.packedGroup 6 0x10ec00e4061a53e27d201cc5a509e245fc81b874f01821ca43938469067e514200ec00500ca0dda002c3bd00724ca433380610e921c4c8a1801d07160a64002820106de14b42a1855925b2121c267866106f240fc11f80d91e22427c05b8bc5026e163425885bd1062211c5aa833514ca193c9f540058072450c3a4801d00c208040024039803a0e2c3a5870d068200e41548f531e9e45444a789c502963efc33b8e6703921a9c0a64039803a0d043a5838b053200e406a801d040200c40e489f5274e2a3a06ad03f0e1a16944bc935125b2144c05b8729010b255c41e4039803a1d2c01c808500622a3a042c34105324b7c1c5820126f203dc0a59121010a0974133823301a902163868085024a3b7c5834039803a0d043a5838b0532080401c825d04ce08cc31180d5006207240b98a711c9a194441786a7100a44a418740d58716080438685a501ee448406a88a9016e4b6206ac3bf0b4a1c342ac80d50e52480c92a812d28c2301a01cc70d024a00e490187290ca103de2d2836522fe40dc15987291dce5142043c27b03b5001600281c902e61b2c558401d803a066c10283bf00c200743a493290336021c38d838b0686062ca53871322860de481f92b1047e2a840cc80610b6a00c4278855b114e1254288926106a6052407b8314810f199c3258661113218dc32e85ff092a00144cd84d9052a46f200ec01d21520e4c0438204829b501417740879f2e07242a2858f094500761df801d06820e2c1c993790e1a05448da820506d616dc0c98fc906f606ec053814d28aa44840d3827315ee176c8ca813b098e00741c98341071608142db91b50e1a0dac1bd8193037605440a6912115ee07242c793791f92029c13985db232a04ec39d81a728aa021c9728c27140105361a0838b040a3f24068819303760dec8da9379029a263445a89f7052a50e41528aad0162397c901414d8e1a0e2c1b58fc9014e16dc1a0912104e62bdc8ca81730ca1021e1c583930e1a00748da82051f9216dc1b5815112f64e9c0e484f10b4a053200ec3bf071605441c9834103fa021c4b481c9151e39344168e8712d2062ca5381bb26f21c341ca801d17621acc26c8149230a0a5459a8ea7027613ac6f743958b1e26745d886b302924f5c8c28992810f054454783bf07160d040c594a703fa0e4c1a08169039239344168e87176205248c286510e524b74043807a872705441bbc06115410c563c68d21196a349c9ae8cdc82a301a4102803100d20c541df8343031616941b389690e1a0e2ca5394111aea156c0dd801d06ee06c403f89131dbe008c0a885e286ef0e2ca0881c304ba22a488b82311dbe054401143678ab612fa0b4c18b068606ec4b494110ab60cec0de8169003a01ec2d289651cbe152219dc5a512d2156c0d88eb70a1e1ca403d431580c20e540e085950dfa26ea187ca0b26fa21220cdc39103261b9c9c48eae80c301840e486ad1c9a20b4799933e829b029c8908e970b1503661b28fa10566139205ccbed1b9902de1b0912110e9022605b8cf080f7480c781903680c3018403d90a90676064c38c81ff2462396c18780890cc2032c36c883c811301ec19d80612462107405c81ff215203bc2d193d106ce20bc4168f33281627ec4c88561158101ee030807b0e3203bc0cd407b80c20e441a094111d5e48c2030c0610e320224032807b267901de18a903680c30ef40a682990832018438c837701b20e4c373819f282242ac33384570a863f844168f33281601dc55344578726067c85586e708b2168c3308379207e477c22b883c88b30f1c24c889906f10dde0a682990832018438c838b06de14b42a1855925b23f84159882d10623ccc42392312652199c267866106f240fc72a83771f4247fc5e284ed066a2aac5e4845889db27dc4258a00899f0acc1c581bb28220a642d184cf06f240fc272ce5506ed133e3e68637099e19743cc92ed0b9a3462267c637145110660a6829906821c64032838b00c20dbc2a1855925b2121c7f082b3105a20c4799859d108e106481f8e55047e1d2c994866706ee168c2828fa10cc247fc84f8bc5026e12c42678bc30c4e38da267c653115a4cfa1bbd1c506ed10661a0838b0e320dbc29681bb0ab20a643a5819f26520de433087cd0c6e168c0e1865d00724b2a1b7c38b0682504414c836f0e96067c9948379207e0f1c7d78e550a22353420c445792ae28f21fac5fb1d510f1e81f896e86f3291c81b436f8cc2168c44f830b25a646dc9b891b32362178c74881d50c7a0dba0a6c061040901ee4168f3328162a4a030c20100f6156c0c584f10b261c640309231072602e4373819f207242ac333814d0a9e16ec41688311e66211c3919487267d018603d855b0e3248c42da839301721b7c0cf88a7215601848ef83bf22fe20f44208d4d22dd018638d84f10ab6498403085b503161b9c75883930172067c855849b1d92229c1a194110332529c6ba83c503ae0de433088d1077e480c81f92b1047e333c12083c7290e24f466f80fd07e90f1e5c68e431c7238fc22b8d3480f7156c0c5834309e21c64032838b00f608042679231033e1b9c38d9329078e40e40eb904306d5133e38c806507160d0c0c5855b040250446ba807b09e248c42da819f0dce498438d9329114e3ac4762849b078a075c1bc866111a2388469183bf01a5) (ReplayFast.packedGroup 6 0x19b21dbc11120410ed60888fa2846f044411b43b382223a421cac11110ad0e4e0888e928723044472f438d8222178a152cdf1054a37421c3c5cf26cd0a9e08882a686f736243dc8dda86ef05bc0b9804729750dd629e852d20750dbe7568dfc80b32cac0358a848047044429c853300b23b7c74f802286cf48f460984bd18350d56088854110b607d474242cd92e20b341a1419f833e1d2a1a9cc771906315a195c5a3236e144a166c2d3059a0caa1a1c97300f10d0630d8880867719543298be88657343c6e34315916e130a187c52b0a7610dc236843885030a0403588b085030a0447f42c3843208548bf4281862a086410d833b0bba08542e7830f06820b0c1958d7f0502197494d430f843208548bf90370b9e177418a866308f223a42f091b7061d0cee18a88e90bc2086410a821b076e40dc1d991b705950c5618a88e9076e086410a9037042a086c1d9833a862b0c541a0c21904360d9447c431591d2086410a821b062a0b0c1958d7f05024a6c1dd833b8e520b2a195c2c311d2086410d8365042a0d441dd8760858723a410c8215043636ac6b882c3077636ba18ac219042a40dc9738219042a45fc81b847911d21ca4187cc29275a12544f1430d822208648a3430786562a3a152c6ef1bed099e1df903684bf0e3449a41df8232027485a914905ed058e38d874a828f01947cb8030822b1b6c7c940d5851e035406c40af84fa36e46df86ef1b5d0176211842d0a81015e69f8d430dde351a00ec6e7031600741a2928a803b1694278855b24c21b9c2da818b00ba04541cc839d0e8a007402b94430a1e14343948e9b083e394202bc01d022a1d14373818b00ba4af4a6580610e924a4405280ab015e3db40b18115073a1d2410484f10ab6498402e85a52996018400e80ab022a1d140529291015e524420f86e703164af402b85b51d36143c09b81b303be0c7411d91ec803b04543a283990dce062c02e92bd1fb6156ca6580610e0e00742d284f124c216d457b8eb3028e3b9494880a9089a02bc2f194910d4a3a6c02b830d03bf0c444b4826282d305a40c284b713962b8a0c2cc1700d62b720b4c4c1079e13340358ad882c723c40a5c4c1099a2e4a0a3c0610b4a062c2ad8163028e143418680570379045637385b500ba2f3c0c592bd29960184383801d0b4a13c485588090dce01740c592bd0e0e42ac0308f970b4a16d4339838703bd01762ad94cb0e0e1d2400e8f970b4a13c493085b503160174201938b022a05a43a2849b093e162c0ef8185028a052a0c2c5b509e21c1c2d2858b28864a44055818483bf1b9c6b7418592d2061403591ed03be134c5608a8306ea217a0efc06b15124c0c42f4185a3da335c5c0416980ba532c278855b24c20074030840302d21c1c2d285b5030a058c01184ad2522112c2c580ab015e5244a4e85a52996018402e84f10ab6498400e840302d206140b18023252216d4383844b0b1602ac39780af8d7e1ae439480af0bc5061602e818b299613c42ad9261003a1d2420181150b3d05a600e84f10ab64984201938b0e0e01842d294cb094a1284407920d014a143c48986b90e52178c1378648822b2e941ce8ec910ad01760308f9709e2156c93086e70b6a062c0c284051d62017408a8fc9073a2e9c3cb81b302973ad42874115822a0d140a5411589e2156c9308061080a00442da86e7030a532c38385a503b22bdc08a844f07c213c42ad926100c2101400885b50e0e1b9c0c281d915ee169408a844f0d725244766872e822b16d4373855b09e201840c58eb1030a3e5c2ec82bd0229052e373818b251616942788d7507320c7c1e08231078901860a584f10ab6062c820923900c2062c1a1838b037501860a586e90ba6062c7cb806106864614974823306390186278855b031601840a5415191e2053e0348a8e8297052c0c5834503760ed40a7814b031605a47cb85d3068a06ec3748233063a054403f801d0b3e4ba49c5875082d30d141198ba70ea105462ad932725d2177c7e48208829f052c37485d50ba600740c5855b1f2e0a641a282330376340c18e92e9208e391c3a8414d8182112447a414b8316156c2788969068a08cc0a5917304bd052e374818b04660c7418f924f24aa1d3c1ac8efe822b0d1418e40f780d223c2077c0ef1bd237c433d8df281df03bc342867f1be903be0a78dea81b338ec34186891c890356340868b1c81018691c9040803b16940c5834506cd00161de801d00c2036406a80050772504401882010b2a1d240a580f7022a3cac5128829105a20bc8e4879110023df45a380ef21d104562d28595141a3cec416882f0f2220047be8af5038e308c0ef8afb022a42bc57c40f7960a16942ca8b77146a20a4416882f0f2220047be8c2321d22e6c08a90af172103be2d28149022a3b3c5b640d981aa08141dc801d00c200c44b485a503160d9c06a874903760efc19d807b04ce05a439487cd1eda4122030c01d0e922a8c0028a9301b2080406a806114f903664c580d501b220ac2d78a7c81b3153c9f640d583fa07fc06a8391032603bc00280d903f2161c54989f513161c0c2a88e4909b220ac4178f43100225b48538a9b0cce0fbc95793bb1f8a2a5a06cc1ff01de262c068801d03fa03540778295287213644fa8a991c9224dc15285a7105620c40368307108e02c41aa8a9681ab))) (q (q (ReplayFast.packedGroup 6 0x130a1f9c3cf014a02642ce81d8836332546498ec6833f19841de83f30c02468447e90cb0e921ca400d83b70cbe41240658041019a027c051908104022c34a5c81ff077212aca0e819f000a0afc1798f7703622bda0cfc2d1033e329c65286b687e7496c33080cb04022c341df874f09da1cb43938729123a0fca358c38f06c91486702802c889b45bc2904387964a45e426985ce836348b4646419f86e2507459e403984ce00e42fe8729077e13b48bf874f070e198496986b70362067c731844d2305067e1df917f04ce00e4394866108ea2f2c44c819e83630efc8bf826700721ca433084751796421431c92d30d662264276874f1b9e460c8d48e63033f1ad48f84039877e13b48bf874f04ce00e435983bd0d72032c35885e1018a17d432d8cf5033e0be40d881c28d630efc8bf86b3007e1ac235cc03904091ade3598ec71a92197c3938eec8d5f0be401643f3a8a245fc40883f28cdb0be43364039877e45fc13380390d661ac201cc201077e45fc01f83bd03d604b45e584ed0e9e099c35780390d66198439393aa807313b48bf874f01823db401c9443060e1d2c77691f10e7a1ad633f868b1bbd1abe13383bf22fe1acc100803f077a07ac357814105e20b5c08c812509da1d3c15886b50e4e247423c81a502763d9c11a860a8d6b099c1df866125a63db43e689428d5f1abc01646b38e5a11ec33046b1a2fe51441f9d17f03920fb44f58a2f04f20fca357c201077e45fc1de86a985820b2c77486508ce3011c072466d8ca200b2331c2f1005919363a390f7282d192620885e700565222320d179278a29522e1ce170b86381a31fc2e125d1189632a8b96864f44840a783268c3f3ae476b41578a6614bc27b81568c1714a429680628bc729ac66e45e18196031423d809f19ea17763938d488bb744841af826e8bab1954327874914d9173e6018be706fe2ce22e6c0cb188e21dc4c1426fa242505c067826e860f4b4c3e641e188ea032a0c1d3b30b9633020a7c1a7001245ba059c0db155d00b61838b53005a053c578402d805a17345ab402d91d6239c0028a8f168a07042ca8829030620ac416882f28763aac3e487911e6620147be90d30e922d548e38cbd1fd607844d480b3005a08043608a208b9b44cc0028b448b871bbc70945478b92151a05bc363016d0fa616083e8853b0a7459940178e32005a1c2c219070906461a5819085af0b5c14045c184361a7c1c645bd814e1e8a2ddc4f7114916e66828cfd19b226d468045af98d231c413e8c9a8b5b05c417b43d9843217442ec863d07b116ae41e9149206d168641e92ed22fd148e17092ec831b33d48a4410d98c2326c1438c7082030634667810d020232ea0c6c18d0a45167e6698cc7050e32fa033c067133516760a282f28b2f029c8b092868b270144787923a8b230f3c1b6410d821a24f4667456ba242162a2b3cc7b18fa162a086c93d02190e1630783848ac3485c09b41078362082a080c107020232ca0c6c1050319148e66f810f16f914562d99332897b11c479443218dce0c8223fc4cd09a2278222bc36700d612f2220cb3109822cb220ecec70bfe198a193d03f0909063649e8cdf01fa342a0c3c5fb049e446c41e40eb8ea615243a280eb031a37043a088f100d208542208721083a15848b791a10722002c30d82bd030e0c841b9845703f60c9a22bc24b0a3d107622087210a921d14075818d1b821d0447880691cca0af40c381fb064e08f4190834c864f370420e8373064e381a0c3c18703260c9c1a68522831b427c8ef856b022503ae2a4874501d6427c2b385a70ea503ae2a48745042a038c22b8221031a18dc2ad84410ce6183c30c861b0a82399428a80ea831b08542a487450442038c0c68dc10e8223c4034847f072a4c541b991e5025615b670a8db304fa375222bc2150076063422b4541831a1f2c67740e381c61502193ca3713fa2aa41938ab68ad73f248528e650a7a0aec19887208acf190c38091de8ac3489c23fc119024220f2220c44509be03a42a485a70e0e11040e8847e8ab71804770454983fe1d4225ec54915c612f456b454989a6130456a40ef8d2a03668fd85c081ab03bc06a868701b1151e2e8844707c1150606081d127f1148e1b98e068a4340fc23e451f9baa347c13d8db288ff16dc8c8821519de0694024847e8a2b0b9c16d90668a234dc4331450da32a09ca282c2e305c2130a25fc511097d14063ec80c5079e02841b544ed98d231c413c8c6085b30b64050903689cb27ac517827d12ba38721f1c843078d02be1f193e9015e133e70586ef1c4d131e1dc8fa089872cec4f589b104f6354427e8db4897f128c0e443e3a7d20f8c6e644b99b4e367c3778da284bf1c3412f41b7964a051c0d0c1a1036d12961c18b72894727ac4d882891ad2387427e8e2c894338846c382871bb1127e5ff821e80eb06745f08074870b190c1c6411182220e1209dc111027503b608880ec86130444184416d822205b224dc1110d6d126608887ea88c3044442d445982221c7a0d2c1110349115e0888902889f04448d140e582220392226c1112675112e0889322831b04440c64449822238f2040c111010110ee08885ac885b04447c744238222165a20fc111215d10660888460880b044431f43ef822212e21f0c11121810f3e0888ede878b044488b43bb8222) (ReplayFast.packedGroup 6 0x83c299835105da3a2c01984f107ce11bc271851b137d0d4681f8032841f13c427a91f282a7054c12980330092181c0a986bf09e20f9c81f834b06aa082a0a9c20f07de054c2c085710e5e00cc27883e7207e0b841aa843106a216ba218c033207e51544df81c5877e0a6a0a9c153041e13c4019852f0a4a071481f82f5055220921f7c153041e13c401984f509ee14bc29283ef0c7e0af421881c507da26fa21bc52f09e2149401981c50db20bd2218c20f02a60fbc01984f324a6093c2d743ef80660aa481f41538066054c116c4f50c0e18a412782f5045a0e142d042f589e231a42d783ed07dd054e107902905c214cc9ea82f502a6321a1aac52f0a4a138c98242f5842a00cc27883e7009240a4170853327aa13dc27a82bf0b06160429785310ae214943978391038a0fb423683ef08720f24634823f011e0d64186862103f2232c3a4820282a713c40b58ae909e24b8c17a803106aa054c53b43558eb2317a17acbdf065e2982107c2f5051e00cc27883e706aa083c1a98c4708de1a246494355806640fc17982f5051e012427883e709ee14bc29283ed08da0fbc634822d0c5210e4048817086a700cc147804909e20f9c303821509ea13dc29285af041e313c23780a119de0f241c288a085eb00cc17a8c7109e214bc29281c519350bd62c085710c961cbc17a8351877e1d4a17ac0330c96012427883e70c0e085427a84f70a4a16bc1078c4308de028463c8cef07920e1433d8c80827331c464f8683192500ce36d8032823b083c62340338a6214941a8803305ce0bb409c852f086e04741f78c690b3a088c11f84b9041e1bb4116420f913631c209cc351023a0fbc634803305c20bb4022859d0b0616042bf84f50a5e15c429282550bf60e1421992010e5e04e43a984e70772165a09cc4f109ee1d4c1008170823b00cc022859d042a14bc29281390dd216bc9fd80a106aa04740948157048210da09cc03306a20b84176821509ea323c6508c85078617bc34c813904aa220c1e28241187a327c3178c67041e48ea09cc52f0a4a10dc387843080670d441a982e90a6604e474585250a5e10cc019859d18e204d42e6413980660934638403386a20d4c17186df0c0a31a437a821510f6084412a823f18b2323c64b8c8518a6319c01983c30272026c17a92288deb1f941a8460586a20a3c30246eda196188236fc351051e1b7c302c605137d1b7e1a8835305d214cc745828f0b3a21dc2d781650526289a1a9c6df06a61ba62ce852f0a4a093c21b812701951b7e63883530f8a1b7c09683548dbf13c44db86050b3a16bc148816516fd18162ce91fe86a70d444df85250a5e1ba436f421386a618141098c508dd30d4412689be8c0b0d4c1098c4109fa312a1a8c4f509e20d4430286cc86a322341a884f104a21ba43e28b188dd32cbc1998c8686a3149429784370bf613d427886cd111a14cc3748e8b09e21f1443b83508dd314942978253086d1b6e29785250db51b7e12784368db7093c12684368b3b0d5426e84e30afe14bc29885710a4a167424286db086e09341f78091047e31a411691410c42082c3a486748db7093c1f78c690db318a4116459d86aa138c23a859d049e1b5ea2a85ae8b43326c3e08c708b3b0d5423a8041042a13dc2978525086e09342d780a125ae33ba263c3ef18d112e66288c450dde31321f7cc4704f631c21aac52f0a4a10cc12a843086a3072452e806b14090d0e27893e6859b36e413d8dda853f0b4c6734079859a25c41a1807904f6372c1628dd280f30b3403c8d1c82cb0efc0b242399aa209fc6a5419f899a13644ca416582ca067c36b8239005a0a7c8db917f0b422cec3008225077a002c35e82cd098e0af211cd17f0c02089439687290d7905ae55e832f141105960b28660817722f456e80bb1331059636d819f0dae0fbc1a3816b02ca0ee439483651676170c11c89d506a237ec3778e0086a30d448f18dbd0d0212e211cc19f0dae0b0c8bf860111fa0edc0b2834706aa1ca41dc85c302d60bcc1b2872d0e9208040ff859d027e07640088b3d000a08e21aac749077205940cf86d707de0d1c0b582c322fe180447e83b706ca0c5c396872905e60524355859d037e147c0be80bd172e2d7c5158595199905960cf86d707de0d1c0b5917f0c02197c31d82c311fa0edc8248221161e095412083b90e921ca475181650a3d05ae8bf82e120c207241f3850482cb0d1c1b2831705e605f48e786d909e205ac0b28af70ab252ec2108efb06aa35cc0cb46d98db200c40ff81ec8a0b14148bf46db833e1b5c8bf8601219501e61668079058a34521f7c3b90dbe432c0cf83ef0dc20efc36d46e19a4a1a0469446db833e34221f7c6db0dae067c127851f033e1b7c330874911fa1b6c12786d704a61cb439486bd22de345c58787cd042a0edc8248d09052a0a8c10081ff0b3a160c3708b3d06920fbc5b246e18402094c12a824f000a1bac1f8803120c215640b2884320be3bec5c581368547262c4dc800500d20a8a36fc6010db71b5c0cf83bf22fd1b6601888bc8daf18f40cf865f0c0217d42fe86c5877e1b0660491ef0dde0ef410ec21d1a2d0f2e6db83cb1bb11afe1a382248d7b45fc8e28049008a1ae626181c88d6b051409f82f28b3b067c587904925ce23f48bf8601071a18ec3308ec715ee13dc0e483e71ffe)) (q (ReplayFast.packedGroup 6 0x79e2db847b08f213c4a288f671b9e14a419841cb808230140ff80c523ce0bca0dfc0410c0217820bdc72d138905ae0b581c90e66128c246820482d70b849d1405d82d605140e1805d0082086c04f8cef0b1206fc0b281cb0a4611eca28847508f2468460280b103921f64100844f03ce07fc0ec835b042610f45188a9f21161e3c7558b0102f612cc0f44213877e07243a4855b14e21d1c295853b0da610cc10980311c9a20bc402823713fe472c50442379c9a0eac55e904f1521084e5388a31042616c40bd823715762bb460e8ad6846f422c3c787931efa20646b286330d5a30ba109c29d1636124c54441e7828a0aa40ff81d882d701740e181650396148c23d945108f24684300821b02d60aac0f381c90f8a1ada0f3c16508f6514423a8479077e14dc0f383b92629079e2d985b7034a48ac63a8c5b18aa302c64a416b80ba070c0b281cb0a4611eca2884790c0207243e286b70b6a070c0b281cb00ba496c291847b28a207243a587270772059402e84790386148c0e5860106d64f6c62d86b680bb070c02e814f03ce05ac39681c30a46017431081650cb21c9c0e5860104360efc11082b1071a08dc12f84b503920ab410984bc855b4484466425f88ce11b47668af70066110a11bc52302ca149c2db85390a6a15bc0e48c5b08da3af431493d512be10e20f3c82500bb0ee41df851f038605940e5816b077a131c58786590e4e1d2439686010d7a45bc0f3846d1d9a051412f805d055a001411b81d1167901760a281e7057e1a842b5851f098e2c3c0ec8011014a06dc1028197026e01741c383ca84bf0efc263816b0e4e2c3c0b281c303961cb435e916f03ce3b340a2846d08ce148c1de86590e92180410d825f05620f3c0eb838d083a1d7c4318442883b08d41de83bf098e081424d844f0cea0994314841d17120f2a20ec2d11a5236f413d8dde83cf12d428281c882d70ee40e1816b0e963b542ad8639215505ae0e1849705b60efc281804902ca11b423b82e10396086c76a855b0616450431c8b0f1676131c20e81bf028a0afc0eb83cf03a61d2c87b852b0da63dc475e81c90ebe020c6f382050c4604dc06885fd14e21ab414e8a4b03ce1e743cf8791100a506c0b586f68bfb0724356829d14962824a1d8a768ad707c40ff851f138e0a8a281c49703860b840b281cb096a0efc0e49141098512d62d184b4892f05940e181cb22de523c976903f077e053c35c41cba2fa1a7c1718729280640fc19541c3877e072c0e18447a2fe480c20cc63d112d0876342868b1bb9070e10e83bf02ca40dc05080cb024a0464086925517f60ef41dc81cb0d3e070c2fb838508324b743228e6f00ee45341b084c505521cac364421d83961a7c10d83bf043a40dc92a810d0142125c1b1836107aa09ca0e1c12503850f5622383d4892f0efc10e9253206d0f562e4858b0a8e168c363421d83961a7c1df87290bfa11ec10e8eff0e9e00e427681ff12ce0afc6a488990e520ee42c490ab0e95087610e862103a600e210ec1cb0e520ee4a0e9084839715ac0b283bf039613c42d183b9043a16dc0ff83d522fe11e4a28803f1b9e3d9c87d8589210d0f5610e83b90ad605940e585a30c420f547b3852d0d5108760e5856b007208741eac62102ca168c27883bf08f2119c927858b06c6209210ec0390cda072c2b581650b463d9c29380390c7a13c448f41cb8c5e15ac0b2821b077e0ef4323863d24b6072c17c91e703d64b84281836305621b047b4813b0c2a09720e5c3bf043a30240b9865107aa001455781cb17990f5624b803107a91aa690b81f88c8f0ef431783bf007245fc0ff86a912ce2044357462f8ad605941df862f0e5a11ec8bf863d1ed21b12317c3bf0c5e45fc323866d86c6505a323c56b0c5e0efc8bf863d249e0a1448f462f8ad6496c31741bd84021f0c85a83bd037918be0fe80388c4316242be85830aee0d84a2e4287850e38b22b5c3bd0ad518163899422850f363c1438de08ad70efc81b860506c20d8c90180a1021a4954336803f216a3c1c10081eb0b4615aa302c3bf00ed17363cc849512c116766f1859d0d0e19f4719459d8b3a38c22d6c03b22dd1076766841c8b4334c469786791a6515462a88f80865b113c196415982b203ca2cec6811c69165e3cc896912c115fe4fe806914bd15c65c08069152914ce02085fb04490c861ce832086530ccc1948ab68a6308040b943dd9f920f72190c193064114960798ab88a3714ac1f140f1814e027407844f38436003400f85ac89cf37341638dc889af085410c9036898b191c2c544b988ea198221bcd8f1b7e09fc6954431959612dc5664429898a135c60843ef86a20bbc016406180c21b321ecc091270d0d5671387891c390d4e67a85aa86a321c498042f59bae331c6ed87891b250bb6095829a845b13c427b81fd02e1083e09081c482a70efc09a829a806700cc024860702a61afc1074139910604e20a9c1530e321d4c1df8033045a054c38c804909e20f9c10a857f09ee15c417a82ed04ca10a40418cef0142450424142ed82a610dc329835318fd08b6278803307ce14bc292823b048208fc447843908da0472107c88502a7054c116803282a714bc292820f0872054c01984f107ce181c10a857f09ea14c42b8824d06aa08fc17a945507b2120c1c688990c41083e0a980330852) (ReplayFast.packedGroup 6 0x367413186170c32412c0d782fb0699058e012821d1a8a037c69381951b1600bc13885e50bf2387413b8cd302c60a762068455242a50ba13bc25b004909c606f81951bfa00941238d9d04e238ac307836f1d324acc3164271843a351406f8d27012e009407d81e502c5014e029886c832b06546b4802522fa092c12784cf1c590796029886e832b009411d802502c636740c78cd3004a03ec12788c11c4d063e098802482c704d471040df8256009607d80251c5606546ce816301be362c81b818f19a609840148593080e02845c28272831f063c06fc19501be36720b1c19502c636720cacddd004a38ac341829d1c4209040ca4163a406037e10e8d4500a637740128e2b246a1edc3b687790d060a747108255025a334c10e8d4501f6037a012c0251b3a0de41208379004a36746ee821d1c4e005c11f8cd304e204dc41e904309c2137c7608e1d08220a4c5bc402582c6183c10e8d4500a603ec0f2812d1a4e20f404b8643004a1d9c3b98762804b058c0f2812d2406349c0998cd3004a377410e8d4510fe101c1fa41e582c608740f2813704aa480a0f2c1e51e2240da113c5f70b8107966ee8125002e058c10e8d450a66094c70582930ea20b0466982270e8a3854180887d0f6a1f5419c819d1ad245545ad41639c4e058c6698ddd026636920b1cddd043a351491487b70ef21db402980fb04e2037e69380970e72037c0cc81e502c509c60968da4843b048c10e422b80a2241a10ec121023220f47108ddd0d06427c71541bd80d62b4a0cac12d2405063e092920282c7081c00bc3a5077e0ef470583b905b21cc400b81631a4e20f49018e151bba38ac14a829d048209546ce8cd3060208ac3da87b70fbe1db41c48921069e101c5c2827082c70ee41df8ddd05b21d2426b8163206e01040c787d9054e0a544dc80651315063e1df8ddd002e38ac096816b8d0638820b1c3b91c2a0ef4705816b05fa380c0e1801705b2028430290ab1d8638b439883a502c60904267416b802e0b641dc80a10c0a1d1c295853f037a42ac71583bf1bba0a543418e21025a105c10241639c2a38ac6ce83010456494c3da834f0fbe0e2200bc2d90e620ee470a83bd1c160e940b58d9d0602087400b80a1213e09dc6a2834f10fa1d6c1c4401782c608741de8e0b077238540b58d9d06020efc16c874909ae40dc020818f229207fc5488b6516ce2bcc00b82ac831f0044153831882c708741df83b902d60b643a0874909ae0ef40b18005174e0c5c18f8205038614f40c78195025a01040d28cef1c42205422ccb9f096e2e5a10ec3bd1c160ee470a816b1b3a0c041df82d90e620e9441e909f1a8a21f43da87df11160e220c6c34f00ca30ac55e416b85b21cf43a483b9077e135c64d8c9d043a063441e9203213e190c756904323be208c11f891f00320a842d18faf08b205aa0c6c21d05b21cf41df8ddd1936327478890370482389c3458e2108e604b40c6421d877e0874693883d104600145cb80bd153d08761df94b91e22388410e903685b30efc16c862f08ba433c41e90372972388410ec21d0482389a22ec62f05b20efc6ee8295077238541de8e0b1b3a0c0422e80cb023204946a2805310fa1edc3bc825d0082033404a8cb70ce911761de83b91c2a18bc1df8d27107a188422e462f85b20efc6ee82951c560a743418e212972349c901845d04aa048c6698d45012e013c3178d9d24761edc3b68779124203842038b208c5f0efc120920285b30ee470a83bf077a0b64693883d24061174310829d04820b6422e83bf1bba0ef41dc8e151a4e20f43108e2b0d06388426f8e0b1b3a0c04168800516c219a45b446219bba0a54705909f219e190c6a28d9d012e014c180887d0f6e1de407084890cde183c713868b1c4204cc132445d877e377414a83b908b90b661df8ddd052a0ee470a82d91c561a0c31042d9877e377414a83b91c2a0b64713868b0c43388409682a285b319d430783bf0c4211cc26e874b1cc60fd416c46218c1e18842d3874a8c43111423e85f90c420464848862c8c43111423e8d6b01f111761518e1488332bbc505800508b90d261a48e2c83371d244c5871312fa08148cd80690336273c4f683bd00ba194c1978e0a807345f401c841922fd17f63a784ed1b9d16ce050809f0e9e13b477640398e5245f492d8661210a1d3c276847b0c72373c3a981ff00710f1e2d28af710ea0e841e3874e8b63046c093860a8a0b24c469d44c580d22a5a256c2cb0cc512562828d2a861b086425384ad08060c321d1c5a90989011e023944c82eb0e4c1b281d3074505be0b7849502e915be2d3870d050212040239431093502d600480b48a6314c485a456b9d6640fc3f4848501424a6229cc5a7064d14d610385490415149e6ec8b9d1bbd149629590f4819311bc02180c884074a04101450599e60b546734503803244841378e9703aa162a259c1a7094502d605a8272892f18f432e43978cea152c1cb806b0da9124e14d917e888703cc29289b315ce2174567441d8cf2377a1a4cde1051234aa152c6ef054a19e46fc42cd86922aea117c24104aa08ba156c83d206e01048bd8187015d0aae04e90fb01ce33ba117cdc91b9a364c6ac822f198d031e0638e1f0d0e376214ecddd1c4e1a04715425f8dc209ec3408dbc846f0a546e64213859a34920f4c2f70501)))) (q (q (q (ReplayFast.packedGroup 6 0x30c0608127023605440ab86b6808f184c2eb85d3020a007c12387270e5204bc32c801d0b4e09641e2825b02820be4023847900de0692023c1050e52007400f825905e2050432c85d70ba60f14097861308b60e5c078804702aa026a078c6110ba630ec7ba82be8137041432c85d70ba60f1400f8259025e184c22d8047013603c40304155825e00740828729003e09640a081a501e2018448082f90cb6328c0c581b525ed026e04d839681e304bc00e81050e5205040d2890105f21c9c32d8ca30b4e3fc47fa8cef119e059c0cb855f25ed011e00e81050e52007c12c82f901e2011c7cb820681e3001c00e81050e52007c12c82f904b604bc12385a70242182c9468f6703d501be003811b0b62018c7b3806e803f04143938729025e0074651917f09da03c42d980c31dda007c07b81a502a21f3422782350c2609742a0924282a31ca4061801f0e4e03dc0d289c308f219647b681511022227417b875100fa3b941e28249067a32bc2a0839f24dd03de651813f01ed0546651808102c203de2dd82f6803f007c97d80f705ae0bac1a58170827b022c9c3412f89260414394865b003a0a6c65184ed0bc2064410541178c4e252a082d03705da37f207fc13523d903c68bf8475206d0076078801d0ea103c601682670e520ef402e82ca803b1d2438382810b4e00748bf90370b6613b432c865b076a03c407f81050e5200b406184790b6a3bb4140811703b205bc24d8e0506b646fc15d41178b7604fc702410581e2082207fc0f104120a0400e917f206e1c1c2d980c301e213b42da8eed01fe0e649948365054e075415a83910c1e0cb207fd037288625ac394852081e300748bf903709da16d43838eed08ea0a042d381cf01e20e7486181510e5203fc0fd80c31dce0aac5438e050e420f7207fc15122fe17f43288345041503c600e84ed206e16d4383917f1dda073c23485a7056e03c42fe81510e523812078c01d206e37040fd80fe80c30e7c3fd885e803b00740308dc101e20a6c0958dfd01ff0544394834d07d103c603081fb0535018614d812b026a47b400e8207005a37f4228806109221964383832906661ca432883e90ade0d9c22085170382474c2214061825604d48f68dfd024204c412c81b312c61ca42878443005a279c2f1841300c21e2c24a406182b208e49e3401d803a081c14d812b1bfa196409a91ed00c209644b181210486095c00e87071b820e748618193064239944f283dd01e2279c33988f10a52104c7bf84c480c30a6c030801d025604846fe8207073a39940a8872906ee194204dcca9040d014e2f189e70f16122c67f8cf90136014a030c29b00c204ac6fe40618a52007414d828100c20e44078c729040e3d1c1ce833124dd0186296801d03760e74103401d868a062c14d808b050201841238233025637f44b1839101e200747ad87290ca22cbc5e0401d85020e4427a81fb0e0e16d42d3801d134212f47de90651d9a42ac21a81b5062503c61cc94a680c30a6c09583450dce4bd41cc829b03160c746fe865901fe174c03092e901e103fe1a284911bfa062c18e808b04c64bd40cc80fb044e1f342038ebf0a96177c21b89e70bc600043b387690f661ea491a85f11ad903de10d81e881e300b43288e05068a0ae2030c5c70ba6018206fc37106ca1fea037c13d02e211240d58e76806b03dc1b9402f802e058c01a8e2b005e326c06f84d71bba005c03780f11a8a040c07f8cd31a4e00dc1058209035a06e4048807f09d20e543a1851481e300d4715909f00de00bc01a8e2b231e037c41e846f101a367424e845101e20d5408b8cd281e301bc01780351c56463c2328473093a13a400b8c9b193a183c212842f041207c40fa8e751d290386020909f206d01be710801709b223c201ac06f19a6037c6ee80e10212349c0818d45006a010401790fa80df00d406f8ddd04aa1a04713403581be480c01a802f00de1f64975406f806a07c406f803501e2480c81b806f1936327474b8aff2971038601780170fa101be0b580df1bb900d601a8ddd02d6351401a8ddd020a334c0818d8b0052013c0709037014200bc0aa8199045601bc6ce87690f5203240978e1d1c1617cc10f82cf031d05566a280351bba041466981031b1600a402780e1206e0284017897d019238742f9821d1c1604bc6ce922f0b263bc43d884070fe642d470e802f1ad205540e6845109d50876017819d031f42d46b4412f806a377434082491c4d04160708037006a00bc03d40358cce0414669803504b6394201ac10519a603846a28d8b005e032c097825708a238741228e0b006a17cc6ce92351de21ec416082cf0b321fcc6b4855709f20732082c0e11a8a362c017804f00520efc4b380cb08a204140c7812f1c4e387432485e70fe21fdc3d987ad246a512c6ce83350486382a0c7c2471b3a48d43d887a90fe633840c78e1d1ad217cc0e6803f043e13e448241059a8a199c0178e2127c2041424589df00d6265a0d7c48b0f29063e12c824719c2382c6ce8e1d059e1f720b1c02f0fa1038690180df838a00be0b18e27043a35140c78cd3009e03ec01281351c42037c6938413285e1d9c3b9809701c2063c669821d1a8a037c69381631c4e009409a8e21082650bc3b387b3009e06546c5802f01f617a424f82c1002e37f464d8c9d0912122c71590431d32) (ReplayFast.packedGroup 6 0x38e36182f281b7005c3c082890d12347c0968e10819f00143a483bd077e2a4c0678ab3157e0bcc361854f0392393441583ab1d56282c86981fd1519033e54983bf077215b475980db01c6494c06740e384421fa41418aac81b716343b240cf87720efc549856d000a0ef4067917b137e026a067c2f3207e15ac5528975288220fa043ca9f077e00741de874901b60bcc04389bf0e560ee441e809b167a16dc137409b907a32341374087a4a61c94395874907720efc00e85af0ada2cf40ff85b706a501de1df801d00ed002e00e82c105020efc1de800b206e480c086925503860d4416580a117763c1c85a8531284617641ea812d0a122132005c3bd077e005c160903f001608948bd85cb010e4ba415e8959003220f49f480cd011b139420d81c8810f0b0400582250b9245ec0238bbb27d2139c13e8daf058e36aa023cbc50692139c16382891a21002e160800900160104022883d178a09d42ec82bd166a0a244d3401d808e0efc1de805d00be0074043405f86a200e41654047808e017c043c165010e023423c847b0e963b5431c855b07721d1c28d9182811b021c76a86390c02125c969855b07720efc0b2874b0e8e460c29585a307c611b449483cb0a4e1a2c109408780ba0ef41df8087011a180424b830b02ca0bcc81f832b0d7102363008497010e3b5431c855b042a011404d874b077e180424b83b90796052476a86390ab605943a3853b0da2023204dc3bf098e2c3c1dc8165097a04fc04d81ff03fa07c40b8811128b1026e1df83b90a3e026c85581ed00ca2a4c0c6837f14f9026e59e8065000a0682043ced50c02156c02e83bd02ca446c25c847b010e0bcc0ef814927c202341d681b0811b0b940468b73153e1bfc53a9032811b0194644405f80ba0ef41df866300720fba023c1650b4e0efc393801d001a3bfc9708eb3050a493c067401d877a1ca416b874900ba0ee41df81650b4e196c32c8825003a07fc0fe8047010e017c28f408783fa07fc2db805d2236072c27881be80bf192c35e8b3b22de0bcc0a4805f00d22a4c32b8087070210641fc899d02fe1542043c417052a13646c886ef01dd017e02f806f082e2aec03ed2d11a0d01be1c08a7913de0cbc11b405f952629445eb81e3065e345a023c1931b620c6c371838c803b2094393872900ba0ee41de83bf0e92011c00e80051679011e0b285a70cb6147c88d82f3191632346e781650402017a00ec7290e92059459281a100620074a47916e803b1d2459281a10b2a00c441283bd0e520b5c02e81650c960bcc0238149083e0e1c00e91790b7e173c41693b50f22021a02fc46910f2030419f4047836e081200fc3c525dd007663483bf001a0ef410a801d06e21d24023806f0ba6007c2c48727107a01f431f805f03763b14796819303160694102405f877a1d2402f407d86e201f200fcc69003a011c03783bf077a0dc43a485a7003e1cbc02e807d9b62017e0be8da1052a0a8c10081ff167a45e402f401f877e00341de85a7003d01be1df800d077a088c10a85a7076e01f400fc6c31d4e0dc43a4806f000a007c18d407d8b4e1cbc09d805d0d4901be3a4817d245a1ca4361883d006233d459e81ff0b55011e1df800d077a00741b88749044608542d38047076e01bc03e83171082108a03ec52b02fa368414a82a3040207fc59e9179006228d45bb8b050f8e2da2037c01d0e92003410a83bd044231a41df852b0a6e088c02383b70a7e169c120823f00de1bac34d91af115e24cc397801100264a8c187807d22f207641c385cf1d9a12f46628dc280fb05f40ff80690fb223841c181e30b7101be1b88749000a10ec1188b3d0a8e07c41ca40478e921874308861704ca368414a82a3024a097c109401d877e0ee4634800d04460ef42d3856d0e92147c636805d0e521c9c35b82f319ea373c2a49442801b003400e8047077a017425d404784ce003200fc19316790036082865b003a04bc3948727003e003423a84790186030403780471eda10d4046807d09e633ba023c01d020a196c3948727001a04bc2d3804680df328c27b80f70d6d018627b81cf0d6d011e06080c308ea328c095811909da2f2c35b80f7008e07ec0f9845708ea079c2798a86808f076422b849b27c23afc9bc400d825e011c8bf806f00c21d441038dc1001a240408287270cb6007409a91ed08ae52cc1ab83bb03e642b401a885e80df45fc023812f00de120422b80fe80df01bc0358061008e007c4b18901020a1c9c0978ca308ce11b476691ed040e038c0e7845701d233bc31388be80df0184023801f12c624040828727025e328c037846708da3b348f68367040e03a407181cf022e33ba037c04722fe04bc240836701fd0186023801f120204143938729025e196c32c801d19463e5c0c8813d06961d441f5821702820bc424083b5068222e4188806f03f60182037c2170cb619642d38caf1fea0e3411a8cee808f04bc27191ed003e258c023867f0a95011e082812f09c6007c047843508ce240400e8ebf10be011c1a083d904c60cf410392810069011e41c8f73040d007e0828729025e007400f80470c1e1f3412c888113d2050416b82f9088a0fec8f486710901011e00f81050e4e1ca40978659003a011c3e6825905ae0bc41c8843b00de0ac4248806103f623c403483f080df138c123865b1946)) (q (ReplayFast.packedGroup 6 0xda45a0811d178a033c0eb83cf00de062439a81c9010e12c401e8485079a3af43af84271ad605248be807d1d321ffc03382a51bb5019e14a89b8807b12c400281890e6a0ef41df800b0346005c275803d0ebe157486681490c4609040e483bf00f200c472688491062211c03392e527862b7a043c215090600741f3808102b901fe197833a80fb06d435581a91e1901e61be80bb19f63434689830325a101be227807f040901563a58023803e001410a800b0e1a1d241a382230442068c1df83b906ca3ebc2c2905d1682160c2be83cf00aa3fe44e2891f0e5e011c2e886d50d36008a02ac00504420854005801f077241741e781d70afa160c3a4870d168216147d78365068e0efc0d18223138a247c756872f1f7e1744018869b00460b44023c0471c55008e1868403095e008c41380551cf60992025c48521ca527c3af8204803f00140058017077e088411182e10e1a0b8c02e8086802f002c1df805d107a0d8c00282db023a0b8415482b1042a1d2c2da80170c86208c3a0909f1d5a247c004804b0b46034c30383eb08d60e341c2801f0c32099440189c70335012e1df805d107a005c3a5800b000a0aa441182db056208540258223070a0eec8fa826480970efc02e883d000a002c15488230c860b6c1588215003a012c11183ba8097085418a801f0ac5005e00583bf00ba20f41b183610e9616d408e91210b160ee43a3853b002e129c2578123077e017441e80a70a7e14ac00282e305c2002c1578215097e012423580ed0b520c2410240178e960ee400583bf00ba20f41b187470dca14ac00282e305c20ac410a84bf002e181c1c6401780ba002c1df883d06c61d2c2da8361023a44842c580170016001415783bf00ba20f4136821507720d8c3a587470a560b84171853f05b62f1415480470096002c1df805d107a09b4295874b0b6a0d8c1b08005023a0ee417182e1097e0e8c235867b0039012e7b8830906760cbc32740479bbe0a246944005877e012c0028047039240fc39993a30986053c2514047809600b400281c9207e01bc00b83bd0d96011a037d2ed22de00241de86cb096601e2002c0b3009640fc00583bd178a01bc00b80b7000a0acc0168e5506fa01f4a47816e816f02cc00b806f077a2f147618183005a01f61a482d300fa0a246ac406f81660ef45e2801700de00b402382c522fa35641448ce68167012c81f816525da0c2c195404b8016012c1dc805d029e0d92025c00b107a0ef405981d7203a143480e917b0076001c2bb870d26a220f41ae83610afa04744bc804b25b2247c2e894b4816720f4005870d207e02cc1c58369016e4e8c06940b78b4a02dc4bc40d383923a9c25140b380161c3481f83b906d23b0c33b85a503924e8c251409b851200ba03ec29f069101de0178d5104fa3562032cdaf04fa373200ec02f01a6348a00ccd250512376a005c01d001601dc0328019175101de00e800b00322a82037cd110512372200cc653002d002e03b83bf003a01bc420800b0cca518c111822100fa494c04387ed00321a3a043cfbf0e5e07248fc84a280fb002c03e874907720efc00e883d0ada02c404380db02f9021e00583bf003a0ee42b687490949002e00e807700de210480e874907720efc002800b0442026c0438b3d0ad9026e3a480050016494c04d400b801602ca04dc005003a01dc0378841203a1d241dc83bd077e088c11082e1215a021c04d90cf04822cf42ce409b89ae121c04d407d80fa2dca04dc4bf23f21cbc7b7870b07d6123400f8204810f07fc0c981f907ee43ec41e407d9526007403b806f10821d241df83bd000a01a4018866528c616944b48f6f1f7e03742a186fb105220ac1d58f4317b645e4849406f8e9201dc00e83bf09ae0ee41de8087029201148be901d0136038c03e883d0162397403780f1000a01a401885a512d21cbc06e870b0e120ab4414854f015e0f1407483ab21fe4d3458b40f1967a07e40c984a480df01dc0438045077e007403e883d1cba02c4071809b22fa40740a4874907720ef40ed87931efa036c59e81ff03fa48740fc80cb00de20440bc81931eda100420b855517c5036e0e3882080fb026c0438077003a036c03e8031282e3efa03ec09b01e2038c3a4807707720ef41df8b3d03fe07f4a2a806f00fa064c1fb407d80fa105a078c0e301361d2403b80f7167a07fca2a80f081ef01dc04380db01360ef41df801d006203a47df8bc50e162eea06dc04501b503c61df8b3d03fe078c3d089d681d3038c04d8749000a01a40a3864081c70efc00e83b90ada01dc043917d09ae038c13a94230ba2176409d91ff019d038e1df801d077215b405080cf802e1e041448d1e8137021c54f8077008a0ee41df801d019e15b404d80db8b2e4a6204dc3bf003a0ee4067856d000a2a4c03b80450e920ef406d80e303fe07f4a2a8657045a03a47cd858d013503a64fc8f45082d038e00280e304023e5c1d881c909b20ea42c7839a81c7038c0ee89f881c740647d388730a9a27ca06dc005157e153c06d8a8d21a614643cf83b10a9a080450540db83fe07f4a2a84191789033e002874902f9021e3a48077003a0efc1de800b010e0014067817d000a00c42ca85a501c640fc4bc8975002e15641568bb90d4e19542b594331785033e04380770772002c00e80cf00d200c44b480db0409) (ReplayFast.packedGroup 6 0xd92069c0a70ac2034c053818308e211b42718079031245040c589c5031b32646488411187d062e61e8c8f0822325a0c4c183050a062402e863d08e2493c0bc418988e204120c1c661240204f6396810481a718f47b480d3187a30fc2fa865f0b4e2712069c63d014e034c03c8561021317d4271865e81a717d431e80a70586101c90b81371ed2197c2d38463003e00f42da83b50c5a183c30a813d104a0d3c1ac835f020a32146298ca1193e319c129804f245e187c64340a780f61f8c06980a7030604241929217161e00c439381850979029e03d8325107a029c069801f0062169c347872e81a7034c03d92e50069034e03d832501a601ec0c1810903121982084cc710212311a0c4c07b0c020c949008b0f0cbe1cb4763818583e2008a0c1c295198d055e0ab8260830300f4383872e807300e46ef86871c5105ce66381731bb505fe6638289196905f66ed8d9311da34220bcc5db122d047600b811d093105d60bc868902e905e66ec867d1c4505d633d8dde82e710446eb41719b26377c91787b10f06511c0af8dc9108227aa0acc56d05c20b9c18b80de82232104912917a820b45fc9278285138903760ac811109b2041201acb8301b90016002803482df00140ba40df800a037a0b5c0050a6905a600283c682cf00141014165800a0e5a0b1c0050afd0586002842882bb00142184107800a041a02cc00500b103ae00280ea82b3001423f4157800a522a0aac005030905460028168829f001491f4147800a2b92010c005004105060028892827b001445c413b800a3afa097c0050ff50476002848e822f00149de4115800a0e82089c005247104460028c16820b00144ee40f7800a2b32078c005183d03b60028a4281d3001456840e3800a2b2a06ec00516f5036e0028b8081b3001450a40d7998e32fc13c8cc281ab0ac42c840d3a42e45fa067c13f102102ee663868319a902ce002903f01660e8476640b797de3baa05ac3b719b60172059c4f100663af2046c187206d021e34e86a305e50216459843500f1018e00280630ea501f6002890b0415018e031800511e201e4313800500d601e403e84d3010a021c8958831108e2a444fa8ba503f6199c14b8692810f021c594408580f2021c269855300d60cdc7dd82dd0a3a20bc402880122c63f7c44a841480fb01e42a9808500f9021e002807900fa01fc01f8087069e023405980b5204a199c5d28034816b134c2a980d88167134c2d28707074e0b747dd882f10621b4c27786f9108e1d1c28393ae811b01e403e807f007e021c70982931baa32a4046408780d60e740438a90811b0ebc7068f971b59021e2a9808583023a74a3d407f8c4e01e203ec00511e201f4269807880fb01f403f81fb00c601e4905882f100a0a840358e0d022a2a4203fc00500c601f403c855300d601fc31384d324160a5c4178831100a211c0c086932686105a03fc07900c60014035829724da20c4423882f100a154c31389230302199c5d28a9080fb2fc4031407b800a1f4203ccb63000a2de2037c0050415019e6ec8cc7081a375a031c0050ae1017e9018bbb206d0176002874c80ab001456580690309012e0028c0f099a134c0de4047800a115a01fc00511e100f60028750803f007c2234031800a1d4a00fc005003e20f43948752805b00141034023800a082200fc0050ea600140169121003e0e848be802304420ba416187290e4a04742c5826f03a6012c1e7402d800a1cac3a940259bb610746864023800a1b0c3a9401fa2fa40fc00f80230b460c9a011d17d207e007c29c80b522f5007e41e872906160cac9604017873e00161dc8004801744841b64005802e0a64005802d0062007c1b280232282002c0168031003e3ebc08e8023002e00142c2874b0782527c1b289171d5a2e140238025007319f433c8dda800b0594005802d0062008c002801704020a641a381a3178a00e4398802500fe1752012c025002d00e60188055005900c60168041002e00c4788925b014247fc13985c9223604940968119224212ac00b8299005a002c0d182730bb2174410a81ff1d2e080401c87490b4e04ec7df80d70d4e072453880d5079a188c21e82d122ca13fc378859b10a20b345778737151100e600b8299005a002c10a8e9707722d04677874b0c9a14fc29d806304820352018c039007a00c43a5403d805a002c00b829907720d947d0867705c6021201cc00b00ba00f2018c00b0d620174005838f005a010410a82a717f61c4c1b580171f42161c3a486b11caa0efc1de8125025a04642268f5305c201dc05782410c163dc40e4802d002e08040ca806507e200c4676402d877e0ee400b8039240604b40869037005a02840058ca3002e08041de81c31f5e16141778f0708fa4864281881080730ef40e183ef007212b2016c3b9001600b400b8201077a070c7d7858500be0b2c1a8920302e6142480a8f78802f005c0e183bd077e0fbc2568039240600fc03d403d87720d9200bc3b9001600f40d1801700823974a2a83651f420b84761806710c63dbc696820480cf0efc00b945506ca017401e81a31d864fa417081c90082085428087150e2e0ef42728ebd078a02ba01ec01700820efc81f91a112ae51548a480cb27d217340464017877a0efc10a80550b6a1d2400b800b000a0d947d7858502261c4c1109141040a))) (q (q (ReplayFast.packedGroup 6 0x436b8004804f000403d829518e9000e00280290082007c000807b09ae032c8a4945521f61144237847319ea00d42fd80030c5202d2001c02f000a007c237804d000201ec28281031bae17ac1e18da10c6a08440148451006a14cc160825300ca364c027807900da009c001806b045e0b8c25a89eb1631009e2fd917d05c237846e482ff0d3208a43d887fd0c1218b2001c02f009a017c6c980511b4218d403b80270052007c26b800519c2094c29985fb0132021c16084051bbe48bc0b887b1069e1e0c3dd800304d5017e0008045852a01ea01ac29505e900a6000807b052a40dc0028f111bbe00bc014867906f500a600f80050002032c01a86150b3e4954086903708e633ac2de8d3b009e028485a8d5908a200bc6bb85ed005203246eb824901720b3c9d280750f5a101c3fb81cd1cc627aa01ac005003e000481b80c91bae35dc050859f00f600bc6c9803500f201b40b98411081e102406580c5216a11cc6ac825d00c60234022805f274a176434b869f0f4e2eec6e487bf069e4afa046d4c500dd017e6c990370bee0e146ef860d005e18c41918d591bae0f0c6bb85ed041a31bc63980450d9a4e9402f82df10760cf43d3806b1b92171407686dd060a1dfa031cd591aee0a1c28989eb05aa03cc02fcd591aee00a481b802f274a1e9c3d587b30f0a057ca2389eb1b9217dc34f83852476377a022c5f71aee0b04164913b1b9100d6203802f1aee17b42cf8029000a007c00090370192375c050810d09ae032c67590b502ae11448d4862b0c520f4c0118031008a1fdc94087ad00be087c1609194803f000403d80050f36007c06590fb01c24eec45540218af20454226401f800a000403d879b013a01e400f91490941007e000801f00f600143cd809d021e45242cf401f80f61e6c0028fe300cd00060178035000205d4063860f01f2007c000c03501f600bc26b800500c6030c0ba80c70c1e18ac08980a7008a00c42d383b70042112401e8741000209f434484a11b6e255c35d83848003101c6ec8c71198e3a6c0008dd70ed21fcc229402180c600140178035018e029c01884d702ea183c3158045007a008404680a900d60a4c5038a0309823762054c16301b1011605a8044814f0014017803500c6031c31581750c1e030406184d70332029c7b68f11206e061c07582530482026406782e1072604740ac40a7800a00bc01a80c702ea3c4481b917d04a60262031c005006a018a04cc02f009a01dc0ce8064811b183c26b866b1e22112c0464063805e18940ba805b02964acc0668f11008240da02dc02f1bb2128413e91ff1b6d0136663827d198500d60968004803f00140968079005e019c00f8689199d007e0028079005e019c13e80191e2205d200ccdb5081a36da002c005003200d4486801f008b00c401fc5a70e5d00d6002802f0caa00d200cc005005e05fc901883d014e40fc01f8407008a138c27084270032189432a80390d0e427c8218d091a7609943c5834b00d200b2022c005107a00bc0538137213e05d201fc00524063b0475e85a3207e007c431800782d6018c016400581a645fc003803f162a00fc03c80d3000a084c0b980990822013201fc0d3000e029c27186610e522cec8bf86012196101c002821301f6097c663817d047a004e3778dcc800b001c0538123000e029c009803d01a645fc1208427085e138c330872d07c62c3c08484c71d8e1ca431b8425007e51246e081f3000a147a01fc4c722fe0b0c016895b251a110c0c484c3008a0f3a009c00701a645fc18386230962180432580a7002a004c2a18729170a197c236802d007e25a40da80ef09860a4c58c4013814e034c00383070e5a45fc00a8601098e2c3c5c292f70cbe1144236801f07c600b40d484c31191001e06980a700b602a40038307002600560318548802745fc75e89690059001e02d80d322fe02a4129800708ce40fc02480a7026e18042638b0f058610ac31480310cb20f841db83910e5207c421d80131eb20624350801502dd02a601880a7000e034c054807900b645fc30082c30cb204dc1ba8629071a1ca44a98253007a0ed47a385231d1600b40a080eb0e8d001e069917f0c02198400386390cbd02a61e5806701321034026ccb504f6330a003c05b1ec6034c1e5804d000e01e403380bb081a0266690827b1b69001e003804d00b63d8c05380d3079604dc8bf8601098e2c3c16182530cbe18ec878872d0b1607c43948013008a130c9d48b9501e612dc570401387e60892003c04d014e04dc16180070022004c07380810059013602d8f6301a60f2c053813722fe18042638b0f01f60b0c024903f1d820f9c8fc8241080e3b3c57580bb0cbe03947638099009a02a41498683006a057405e8d28815334246c98ddf0f5e1f9a02dc0a7026e034c8bf8601098e2c3c1618085009240fc02d8ec107ce14942ac8eeb1eb2063c0c88ecf0132233c05481688323016c330418f8aea18e41db851080b70214069917f0c02131c587847700b6060e2c485dc80b7034c8bf82130796016c2ad868b0a4d016e0538137010a034c8bf80b303e240fc02482c30306063c02d823d0e520fca0c7c0a7026e07c48bf8085207e099419e8189825e005c28f4183810a034c8bf80b308ee40fc02482130796029c09b84c70586126c1e7805b0d16099429382db289e) (ReplayFast.packedGroup 6 0x4c7400880ee801f16942d38009172a16340078ae7159e16fc41888470caa0a4c98e86950023199c311872d0b4204d4012400f8b4a26cc2d38b950b1a01ac0e080f1012616fa004c72b000e04d469140078b4a169c396920307ce128a002c38d07660352001c1f701ea1d1a000c003000204ac0e2400380060014004868d001e004400d80071b0a34dc00f8019010a47b42fa80170a9611542068097009e03f424581af0eee1dd43bd87f50ed61dc440983d307a201c405f84db0bde159200cc00700120044002801b1a6e03f400c807a803f0044002801b0012001c69b80fd00f63184631800f0c9600041478269051a1ef4422801f09621a54311802b02f6198200fc00f0c7a00240038c6118c6000c042817b1ed1001e00f80030002001c014800f0002007c890863d00063da47808135119900ae31e800308e2138c03c818d031627140bc805c80530044002801b0012178c07e807b04fe000c6da85f30d1a000414e80fe8037083c0004011800200441078cdc8023000400880fb0389005e865800d1dc10046000807b026a001400480031a42003c3468001010a348c206804f01a2091c67c807313d21d9c9238d28801f001400180090d1a0004017800f002202144308453081a1fe43b78017048e071467c80fb00a201ca00bc02f08a61fe43b7840d0516042c12389211ad900460a98000801f34841458d848013000c004800102a60212004c24f0001001600f800513ce000c0008135049e0212002c0050c7a003c0048f68801f00140018085187e30f40d388250012198402e84712141002661f8c3d02f5001600081c5000232d40178003000a001e09a8084800b0004145824f197d000e00f80010256000c0178001000a00c4003803d0e0e00fc39786250ae616940048c350d0a003a004c8c702b63c64004886108420dbc253814a800f012430391f9030100160188603000600040028215207e012411d824b049e0b8c36191f921ca3b2c271934f293e3944292814d289e4484075849901be4792002c7250c06000c01780010e56001c002867b001f04d443040079bfa0864926836f23be190c09d80ad015610b448f83690c1e186c1a182df04c50016694828b1b19000e00b85ff000e197c00d80050006003c1ef8079170a189c4b1400f803e17fc003865f000a13c4018872d0006006c00b80111d8e000486592e72092442c2ac87291ede04fc007802906ee054407f40298ab213c47cb802d03a2074c0148ee508c2045c12191ea805307447728540802f00c42ff800725ce0004865801f01f60014001903f009208ec125824f1d821b0c203855915d6005c07d81350242379c04a802a800f00c400d800507ae00344b48006803700142ff8ebb07ae119c23684970e5a485c27889c50b6a27140bb80471929001600185ff000a3af41f583e5001211b423b8467034e01e48f6800d13ce104c4038b8512c500160008005038a006609a800080233124635827f18c500160028011006a000c00085ff08ee00a405981211ce2119c43a8019003616d40b240198052086431e8273104a00640898ff4806b11dc2ff802908ce21d4001814f00363b3410c863d0031004600081c5002215f42c185ff000a11dc01480350cb2247c0064035800600042ff80050022048473880fb08a2101c24b8ee123da178c2a5848b0cfe051c4b18247230610dc02986ad01e500462ff800508ee00a41ed8467000600041128011092e00d4090801e806b00040e280010476085401a8e8503de073c0b64035800203ec127830f049608ec10a8407007201040a181d5028a1ad4088811d00690106677860b296100e620380010476092c127855b01f6005c04a9183005500d60978ccb1a3e365c4768e128057015c0158e1f1c5207946cd402b8dde389433f8e2e802f332468b8d9511da3822008c001049e0c3c125823b042a1ca435a802b016e0e4421186a50eba148c0088cef03a2005c09785c2803f071400040118e521ad400883ff003e15040e2402b861e1ca4000802b0792083c305402b879e33bc05281d11ce2513c2e1812f25ea00b2014c5810af6060a00dc0b312023b3200cc52f09ea0f1421c4005800617fc865865f1d760f9c31d802923d9000e2ff84790de60fb42ac866111fa4b9c39683b70226301a000c0050002000c02184790bfe0fb400d80cd20ae027c051866111fa0edc0b44003800600040028019042a01048d08601022a04b4042813904821adc04f802b03f601842a08ee5000d00ae0008003000a04b40428019042a04e48d0811500821acc30086b70b124eac04f85870482094c08c80fb005a06642248035095600ac040813f27a900ae0238ccf1c32388c6cc802b045500d608a8601042a156c307801f027e06d404092f6803300140018019025a021200cc001000a496c00085f50062001400184ed0e9e003435b8f630b0e04b4018800d1796006403c8029a1e2009e0a58458803f1ca41c882f3056225aa00cc06701ae2f2c00c840d04f23612001c00500f6000c3cd8085000217d414a8c7518e2061435b4003800207840024001800600140148041000243ea001c05f009a00140148027006a000c120817300f2007c000802f00c611cc26e9149004601bc04f8cf500fa157439f83fd1d2a00e2031c00101960012026c01f0002524c00240358052)) (q (ReplayFast.packedGroup 5 0x3c81b800104a2044c0008005001e40dc12a85af0012000c057872519ea1f0a002c007000a2092003c729001e001c8bf800104a200341098009167601140094005800a000400885ad022a00ec386800f000e0b0c0048003002a00cc04880831fea059c1e78cef055e002a00ac009008a000400885ad022a00340078007000601fc00a8212800b000400885ad022a180401d800d001e001c1618003240223f42638213000a020c03f4011801e001c09e400d801e001c00080030021001e92d8001006e002403d800f0006005c003800d08ea11e42348021037e0954297803310f612a403c80190522058464940198b06160463b8c790816159a00bc0090195004612a8104800b0f3c7638004801300240088000802b31ec4e2401181160054016400f800204c40e24009811e0002003c21504320032001c5730b4e001c001800f004e00240909090801f1cb42d285a7001e0f9c0038011002e006403c801b0816348404d8dd68037376c04d8d248033169c0038001000615cc08f9091004d005e00081250005004600782550001000e39685a50b4e003c1f38007096215d403d80cb002201e400b806f107a157400c8255020221942198023000600f200cc07b002201e425883e700de024421a4017849a093c21a401189aa132c0aa400f8e5a001c2d3800f00f60374268806b033e0552007c0070b4e15cc0079203024a0002007c4b1004e002487890912566046c1b7400980f2012c2648154800f001c058800f0e5a00240a99202801300242d285a707ce001c396800f00021cac09980b101122b6c08384a2801f1cb400380b1003a2184004c24d0001001e2d3800701961cb400081270252016a003c007038a001c14780110b4a169c2c6857300122b3c07180e92256195441688310fc2211c22f89250d2210fc03c866721e603da004c007051e005c2d285a70c4a19545ca85a70b1a151400f81490011001e00c872d0b4a169c00e80110b1a006c0078acf01c603a4003912b00f220b427087e10a1603da007c019001e1cb42d385a50022480c1f38d210e560d242c684fb09fa036c00fc069225643fc42a882d00b215a43f08c5c8037189432a805500b2038c5ca81c124c500662d3872d003a01bc2758091000100462d3801100f6032c1488d09038a0046008812b00220a4c0968dd8800f438436781490d4e001a008c5a70526004431280178e5a343409a8d308023003c2a2806b0022169c54c400f8b4a00240a4800f0b4a2a72007c06b01e201a4a1f89b280131694004800f002e01ac03480f0802f003c0fd85a50b4e00245ca8ae7159e359c008c58d0b7e20c442386550526) (ReplayFast.packedGroup 1 0x1880010012000c048806e8007003c00280032406000412a807f0035000e00180a1000200243e14003800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29881 : (runProg 6 (evenMask 217) (s29881,get4 s29881 0) p29881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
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
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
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
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h22 h23 h30 h56 h60 h64 h78 h80 h84 h87 h94 h112 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u86 := (R u22 Z1095 22)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29881 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3654,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u80 Z820 80),(R Z4913 u78 78),(R u80 Z820 80),(R u80 Z820 80)⟩,⟨(R u107 Z1827 107),Z5723,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2555 113),(R (R Z7700 u30 30) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z176,(R (R Z3996 u23 23) u87 87),Z176,Z176⟩,⟨(R u22 Z1102 22),(R Z5062 u78 78),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1992,Z6482,Z1992,Z1992⟩,(R u56 Z2847 56)⟩,⟨⟨Z357,(R (R Z4384 u23 23) u87 87),Z357,Z357⟩,⟨Z1365,(R (R (R Z5230 u23 23) u87 87) u112 112),Z1365,Z1365⟩,⟨Z2177,Z6965,Z2177,Z2177⟩,(R u45 Z3117 45)⟩,⟨⟨(R u43 Z530 43),Z4739,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1585,(R (R (R Z5546 u23 23) u87 87) u112 112),Z1585,Z1585⟩,⟨(R u109 Z2323 109),(R (R Z7444 u30 30) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z923 84),(R (R Z4966 u23 23) u87 87),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1866,Z5777,Z1866,Z1866⟩,⟨Z2626,(R (R Z7783 u30 30) u94 94),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z226 65),Z4088,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1267,(R (R (R Z5113 u23 23) u78 78) u87 87),Z1267,Z1267⟩,⟨Z2035,(R (R Z6594 u30 30) u94 94),Z2035,Z2035⟩,(R u113 Z2934 113)⟩,⟨⟨(R u80 Z387 80),Z4432,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1412,Z5258,Z1412,Z1412⟩,⟨(R u43 Z2224 43),(R (R Z7002 u30 30) u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R Z587 u16 16),Z4771,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1622 u87 87),(R (R Z5570 u23 23) u87 87),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u45 Z2339 45),(R (R Z7569 u30 30) u94 94),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3774,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1019 84),Z4991,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u45 Z1898 45),Z6034,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2719 113),Z7837,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z277,(R Z4156 u78 78),Z277,Z277⟩,⟨Z1307,(R Z5139 u78 78),Z1307,Z1307⟩,⟨(R u56 Z2057 56),Z6786,(R u56 Z2057 56),(R u56 Z2057 56)⟩,Z2990⟩,⟨⟨(R u65 Z440 65),Z4511,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z1444 84),(R Z5306 u112 112),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u107 Z2241 107),(R (R Z7139 u30 30) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u128 Z3242 128)⟩,⟨⟨(R u45 Z622 45),Z4827,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1678,Z5608,Z1678,Z1678⟩,⟨(R (R Z2460 u16 16) u64 64),Z7612,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3869,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1038 84),Z5019,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1969,(R (R Z6314 u30 30) u94 94),Z1969,Z1969⟩,(R (R Z2784 u86 86) u120 120)⟩,⟨⟨(R Z323 u23 23),Z4232,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1341,(R Z5172 u78 78),Z1341,Z1341⟩,⟨Z2082,Z6905,Z2082,Z2082⟩,(R u107 Z3037 107)⟩,⟨⟨Z488,Z4628,Z488,Z488⟩,⟨Z1509,(R (R Z5525 u23 23) u87 87),Z1509,Z1509⟩,⟨(R u45 Z2299 45),(R (R Z7248 u30 30) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3325⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4863 u112 112),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1774,Z5671,Z1774,Z1774⟩,⟨(R u113 Z2519 113),(R (R Z7658 u30 30) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3677,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u80 (R Z827 u78 78) 80) u112 112),(R Z4919 u78 78),(R (R u80 (R Z827 u78 78) 80) u112 112),(R (R u80 (R Z827 u78 78) 80) u112 112)⟩,⟨Z1841,(R Z5745 u112 112),Z1841,Z1841⟩,⟨Z2575,(R (R Z7736 u30 30) u94 94),Z2575,Z2575⟩⟩,⟨⟨(R u84 Z183 84),Z4008,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u22 Z1111 22),(R (R Z5068 u78 78) u112 112),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1996,(R (R Z6536 u30 30) u94 94),Z1996,Z1996⟩,(R u56 Z2856 56)⟩,⟨⟨Z365,(R (R Z4400 u23 23) u87 87),Z365,Z365⟩,⟨Z1384,Z5236,Z1384,Z1384⟩,⟨Z2201,(R (R Z6973 u30 30) u94 94),Z2201,Z2201⟩,(R u109 Z3137 109)⟩,⟨⟨(R u107 Z547 107),(R Z4751 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1594 u23 23),(R (R Z5552 u23 23) u87 87),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 Z2327 109),(R (R Z7456 u30 30) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z957 u20 20) u23 23),(R (R Z4970 u23 23) u87 87),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1876,Z5796,Z1876,Z1876⟩,⟨(R u84 Z2664 84),(R (R Z7788 u30 30) u94 94),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4104 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1281,(R Z5117 u78 78),Z1281,Z1281⟩,⟨Z2044,Z6658,Z2044,Z2044⟩,(R u60 Z2949 60)⟩,⟨⟨Z392,(R Z4452 u112 112),Z392,Z392⟩,⟨(R u60 Z1417 60),Z5268,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u107 Z2228 107),(R (R Z7006 u30 30) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u128 Z3195 128)⟩,⟨⟨(R u80 Z592 80),(R (R Z4813 u23 23) u87 87),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R (R Z5579 u23 23) u87 87) u112 112),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R (R Z2381 u78 78) u112 112),Z7578,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1024 84),(R Z4997 u112 112),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u109 Z1925 109),(R (R Z6068 u30 30) u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2731⟩,⟨⟨(R Z296 u86 86),(R Z4167 u78 78),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1315,(R Z5147 u78 78),Z1315,Z1315⟩,⟨(R u56 Z2061 56),(R (R Z6839 u30 30) u94 94),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R Z2994 u124 124)⟩,⟨⟨Z459,Z4548,Z459,Z459⟩,⟨Z1451,(R (R Z5511 u23 23) u87 87),Z1451,Z1451⟩,⟨(R u60 (R u43 Z2245 43) 60),Z7165,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R u128 Z3294 128)⟩,⟨⟨(R u45 Z631 45),Z4836,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5630,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2507 113),(R (R Z7634 u30 30) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3572⟩⟩,⟨⟨⟨Z152,Z3878,Z152,Z152⟩,⟨Z1042,Z5029,Z1042,Z1042⟩,⟨Z1979,(R (R Z6414 u30 30) u94 94),Z1979,Z1979⟩,(R u56 Z2795 56)⟩,⟨⟨Z333,(R (R Z4370 u23 23) u87 87),Z333,Z333⟩,⟨Z1348,(R Z5181 u78 78),Z1348,Z1348⟩,⟨(R (R Z2100 u112 112) u120 120),Z6911,(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,(R u107 Z3045 107)⟩,⟨⟨Z500,Z4644,Z500,Z500⟩,⟨(R Z1515 u94 94),(R (R Z5531 u23 23) u87 87),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2310 45),(R (R Z7261 u30 30) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3352⟩,⟨⟨(R Z747 u16 16),Z4881,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1780,Z5685,Z1780,Z1780⟩,⟨(R u49 Z2526 49),Z7673,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3688,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4925,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1853,Z5754,Z1853,Z1853⟩,⟨(R u113 Z2603 113),(R (R Z7770 u30 30) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u84 Z187 84),Z4042,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u22 Z1215 22),(R (R (R Z5103 u23 23) u78 78) u87 87),(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z2017,(R (R Z6576 u30 30) u94 94),Z2017,Z2017⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨(R Z377 u16 16),(R (R Z4413 u23 23) u87 87),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1397,Z5245,Z1397,Z1397⟩,⟨Z2205,(R (R Z6983 u30 30) u94 94),Z2205,Z2205⟩,(R u109 Z3145 109)⟩,⟨⟨(R u107 Z556 107),(R Z4757 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1604,(R (R Z5558 u23 23) u87 87),Z1604,Z1604⟩,⟨(R u45 Z2331 45),Z7484,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3761,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z970 84),(R (R (R Z4974 u23 23) u87 87) u112 112),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1884,Z5816,Z1884,Z1884⟩,⟨(R u49 Z2682 49),Z7808,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z247,(R (R (R Z4134 u23 23) u78 78) u87 87),Z247,Z247⟩,⟨Z1287,(R Z5125 u78 78),Z1287,Z1287⟩,⟨Z2049,Z6713,Z2049,Z2049⟩,(R u60 Z2960 60)⟩,⟨⟨(R u80 Z396 80),Z4480,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1425,(R Z5272 u112 112),Z1425,Z1425⟩,⟨(R u107 Z2233 107),Z7023,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3211⟩,⟨⟨(R u80 Z602 80),(R (R Z4817 u23 23) u87 87),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5588,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7595,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3858,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1029 84),(R Z5007 u112 112),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1943,Z6094,Z1943,Z1943⟩,(R u56 Z2748 56)⟩,⟨⟨Z300,(R Z4188 u78 78),Z300,Z300⟩,⟨Z1322,(R (R Z5152 u78 78) u112 112),Z1322,Z1322⟩,⟨(R u56 Z2065 56),(R (R Z6851 u30 30) u94 94),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R Z2998 u124 124)⟩,⟨⟨Z471,Z4562,Z471,Z471⟩,⟨Z1477,(R (R Z5515 u23 23) u87 87),Z1477,Z1477⟩,⟨(R u43 Z2249 43),(R (R Z7218 u30 30) u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u128 (R (R (R Z3315 u112 112) u120 120) u124 124) 128)⟩,⟨⟨(R u109 Z659 109),Z4847,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1753,Z5653,Z1753,Z1753⟩,⟨(R u113 Z2511 113),Z7648,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3581⟩⟩,⟨⟨⟨Z163,Z3882,Z163,Z163⟩,⟨(R (R Z1090 u86 86) u87 87),(R Z5042 u112 112),(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨Z1983,(R (R Z6458 u30 30) u94 94),Z1983,Z1983⟩,(R (R Z2835 u87 87) u120 120)⟩,⟨⟨(R Z347 u87 87),(R (R Z4374 u23 23) u87 87),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R Z1355 u94 94),(R (R Z5222 u23 23) u87 87),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6934,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R Z507 u78 78),Z4688,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1572,(R (R Z5536 u23 23) u87 87),Z1572,Z1572⟩,⟨(R u109 Z2314 109),(R (R Z7414 u30 30) u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3373⟩,⟨⟨(R u80 Z752 80),Z4903,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u43 Z1789 43),(R Z5701 u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2531 49),Z7678,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3710,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4929,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1861,Z5767,Z1861,Z1861⟩,⟨(R u113 Z2613 113),(R (R Z7776 u30 30) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4068 u23 23) u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u84 Z1244 84),(R (R (R Z5107 u23 23) u78 78) u87 87),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2026,(R (R Z6584 u30 30) u94 94),Z2026,Z2026⟩,(R u49 Z2902 49)⟩,⟨⟨(R u80 Z381 80),(R (R Z4417 u23 23) u87 87),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1408,Z5252,Z1408,Z1408⟩,⟨(R u43 Z2213 43),Z6995,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3158⟩,⟨⟨Z565,(R (R Z4763 u78 78) u112 112),Z565,Z565⟩,⟨Z1611,(R (R Z5564 u23 23) u87 87),Z1611,Z1611⟩,⟨(R u45 Z2335 45),(R (R Z7533 u30 30) u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3765,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z988 u87 87),Z4980,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1888,(R Z5838 u112 112),Z1888,Z1888⟩,⟨(R u113 Z2712 113),Z7821,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z262,(R Z4144 u78 78),Z262,Z262⟩,⟨Z1302,(R Z5132 u78 78),Z1302,Z1302⟩,⟨Z2053,Z6727,Z2053,Z2053⟩,Z2978⟩,⟨⟨(R u1 Z414 1),Z4505,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1434 u20 20),Z5284,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u107 Z2237 107),(R (R Z7098 u30 30) u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u80 Z609 80),(R (R (R Z4821 u23 23) u87 87) u112 112),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R u128 (R u80 Z1661 80) 128),Z5597,(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R Z2456 u64 64),(R (R Z7600 u30 30) u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3863,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1033 84),Z5013,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1964,(R (R Z6198 u30 30) u94 94),Z1964,Z1964⟩,Z2768⟩,⟨⟨Z309,Z4206,Z309,Z309⟩,⟨(R Z1330 u30 30),(R Z5165 u78 78),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u56 Z2069 56),Z6888,(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R u60 (R u43 Z3007 43) 60)⟩,⟨⟨Z478,Z4600,Z478,Z478⟩,⟨Z1503,(R (R Z5521 u23 23) u87 87),Z1503,Z1503⟩,⟨(R u107 Z2270 107),(R (R Z7229 u30 30) u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3321⟩,⟨⟨(R Z665 u78 78),Z4857,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1769,Z5661,Z1769,Z1769⟩,⟨(R u113 Z2515 113),(R (R Z7654 u30 30) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3591⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3926,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u22 Z1096 22),(R Z5050 u112 112),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1988,Z6470,Z1988,Z1988⟩,(R u56 Z2841 56)⟩,⟨⟨(R Z351 u87 87),(R (R Z4378 u23 23) u87 87),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1359 u94 94),(R (R Z5226 u23 23) u87 87),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2155,(R (R Z6950 u30 30) u94 94),Z2155,Z2155⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z512,Z4732,Z512,Z512⟩,⟨Z1578,(R (R Z5542 u23 23) u87 87),Z1578,Z1578⟩,⟨(R u109 Z2319 109),Z7430,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3388⟩,⟨⟨Z776,(R Z4909 u78 78),Z776,Z776⟩,⟨Z1807,Z5711,Z1807,Z1807⟩,⟨(R u113 Z2551 113),Z7685,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3671,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u80 (R Z824 u78 78) 80),(R Z4914 u78 78),(R u80 (R Z824 u78 78) 80),(R u80 (R Z824 u78 78) 80)⟩,⟨(R u107 Z1828 107),Z5724,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2556 113),(R (R Z7701 u30 30) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u84 Z177 84),Z4000,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u22 Z1105 22),(R Z5064 u78 78),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1993,Z6486,Z1993,Z1993⟩,(R u56 Z2850 56)⟩,⟨⟨Z359,(R (R Z4388 u23 23) u87 87),Z359,Z359⟩,⟨Z1371,(R (R Z5233 u23 23) u87 87),Z1371,Z1371⟩,⟨Z2178,Z6967,Z2178,Z2178⟩,(R u45 Z3121 45)⟩,⟨⟨(R u43 Z531 43),Z4743,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1588,(R (R Z5549 u23 23) u87 87),Z1588,Z1588⟩,⟨(R u109 Z2324 109),(R (R Z7453 u30 30) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z924 84),(R (R Z4967 u23 23) u87 87),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1867,Z5778,Z1867,Z1867⟩,⟨Z2628,(R (R Z7784 u30 30) u94 94),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z227 65),Z4092,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1276,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1276,Z1276⟩,⟨Z2038,(R (R Z6596 u30 30) u94 94),Z2038,Z2038⟩,(R u113 Z2937 113)⟩,⟨⟨(R u80 Z388 80),Z4436,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1413,Z5259,Z1413,Z1413⟩,⟨(R u43 Z2225 43),(R (R Z7003 u30 30) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R Z588 u16 16),Z4773,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1623 u87 87),(R (R (R Z5572 u23 23) u87 87) u112 112),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 Z2360 109),Z7573,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1020 84),Z4992,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u45 Z1899 45),Z6054,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2720 113),Z7838,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z286,(R Z4160 u78 78),Z286,Z286⟩,⟨Z1309,(R Z5140 u78 78),Z1309,Z1309⟩,⟨Z2058,(R (R Z6809 u30 30) u94 94),Z2058,Z2058⟩,Z2991⟩,⟨⟨(R u65 Z443 65),Z4512,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1445,Z5312,Z1445,Z1445⟩,⟨Z2242,(R (R Z7140 u30 30) u94 94),Z2242,Z2242⟩,(R u128 Z3244 128)⟩,⟨⟨(R u45 Z625 45),Z4829,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5617,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2496 49),Z7618,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3559⟩⟩,⟨⟨⟨Z139,Z3874,Z139,Z139⟩,⟨(R u84 Z1039 84),Z5022,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1972,(R (R Z6316 u30 30) u94 94),Z1972,Z1972⟩,(R Z2785 u86 86)⟩,⟨⟨Z328,Z4248,Z328,Z328⟩,⟨Z1342,(R (R Z5173 u78 78) u112 112),Z1342,Z1342⟩,⟨Z2088,Z6906,Z2088,Z2088⟩,(R u107 Z3041 107)⟩,⟨⟨Z489,(R Z4629 u112 112),Z489,Z489⟩,⟨Z1510,(R (R Z5526 u23 23) u87 87),Z1510,Z1510⟩,⟨(R u45 Z2300 45),Z7255,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3327⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4868,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1775,(R Z5675 u112 112),Z1775,Z1775⟩,⟨(R u113 Z2521 113),Z7662,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3680,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u80 (R Z829 u78 78) 80) u112 112),(R Z4920 u78 78),(R (R u80 (R Z829 u78 78) 80) u112 112),(R (R u80 (R Z829 u78 78) 80) u112 112)⟩,⟨Z1849,(R Z5746 u112 112),Z1849,Z1849⟩,⟨(R u49 Z2579 49),(R (R Z7737 u30 30) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u84 Z184 84),Z4016,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u22 Z1114 22),(R Z5071 u78 78),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2006,(R (R Z6570 u30 30) u94 94),Z2006,Z2006⟩,(R u56 Z2859 56)⟩,⟨⟨Z366,(R (R (R Z4401 u23 23) u87 87) u112 112),Z366,Z366⟩,⟨Z1385,Z5238,Z1385,Z1385⟩,⟨Z2202,Z6976,Z2202,Z2202⟩,(R u109 Z3139 109)⟩,⟨⟨(R u107 Z548 107),(R (R (R Z4754 u23 23) u78 78) u87 87),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1599,(R (R Z5553 u23 23) u87 87),Z1599,Z1599⟩,⟨(R u109 Z2328 109),(R (R Z7457 u30 30) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3758,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z958 u20 20) u23 23),(R (R Z4971 u23 23) u87 87),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1877,(R Z5797 u112 112),Z1877,Z1877⟩,⟨(R u84 Z2670 84),(R (R Z7791 u30 30) u94 94),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u65 Z237 65),Z4116,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1283,(R Z5118 u78 78),Z1283,Z1283⟩,⟨Z2046,Z6662,Z2046,Z2046⟩,(R u60 Z2957 60)⟩,⟨⟨(R u80 Z393 80),Z4464,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1419,Z5269,Z1419,Z1419⟩,⟨(R u107 Z2229 107),(R (R Z7007 u30 30) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u128 Z3196 128)⟩,⟨⟨Z593,(R (R Z4814 u23 23) u87 87),Z593,Z593⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z5580 u23 23) u87 87) u112 112),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7579 u30 30) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3493⟩⟩,⟨⟨⟨Z87,Z3831,Z87,Z87⟩,⟨(R u84 Z1026 84),Z5000,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u109 Z1931 109),Z6074,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2734⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4168 u78 78),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1316,(R Z5149 u78 78),Z1316,Z1316⟩,⟨Z2062,(R (R Z6848 u30 30) u94 94),Z2062,Z2062⟩,(R Z2995 u124 124)⟩,⟨⟨Z460,Z4554,Z460,Z460⟩,⟨(R u84 Z1453 84),(R (R Z5512 u23 23) u87 87),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u43 Z2246 43),(R (R Z7193 u30 30) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u128 (R (R (R Z3311 u112 112) u120 120) u124 124) 128)⟩,⟨⟨(R u45 Z633 45),Z4837,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5633 u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2508 113),Z7641,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3574⟩⟩,⟨⟨⟨Z156,Z3879,Z156,Z156⟩,⟨(R Z1068 u23 23),Z5034,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1980,(R (R Z6416 u30 30) u94 94),Z1980,Z1980⟩,Z2827⟩,⟨⟨Z335,(R (R Z4371 u23 23) u87 87),Z335,Z335⟩,⟨Z1349,(R Z5182 u78 78),Z1349,Z1349⟩,⟨(R (R Z2101 u112 112) u120 120),Z6913,(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,(R Z3047 u124 124)⟩,⟨⟨Z501,Z4648,Z501,Z501⟩,⟨(R Z1516 u94 94),(R (R Z5532 u23 23) u87 87),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2311 45),(R (R Z7263 u30 30) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3353⟩,⟨⟨(R Z748 u16 16),(R Z4884 u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1781,Z5696,Z1781,Z1781⟩,⟨(R u49 Z2528 49),Z7674,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3696,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4926,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1856,(R Z5756 u112 112),Z1856,Z1856⟩,⟨(R u113 Z2604 113),(R (R Z7771 u30 30) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z189,Z4044,Z189,Z189⟩,⟨(R u56 (R u22 Z1216 22) 56),(R (R (R Z5104 u23 23) u78 78) u87 87),(R u56 (R u22 Z1216 22) 56),(R u56 (R u22 Z1216 22) 56)⟩,⟨Z2018,(R (R Z6578 u30 30) u94 94),Z2018,Z2018⟩,(R (R u56 Z2865 56) u64 64)⟩,⟨⟨(R Z378 u16 16),(R (R Z4414 u23 23) u87 87),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1403,Z5247,Z1403,Z1403⟩,⟨Z2206,Z6988,Z2206,Z2206⟩,(R u109 Z3147 109)⟩,⟨⟨(R u107 Z557 107),(R Z4759 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1605,(R (R Z5559 u23 23) u87 87),Z1605,Z1605⟩,⟨(R u45 Z2332 45),(R (R Z7503 u30 30) u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z971 84),(R (R Z4977 u23 23) u87 87),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1885,(R Z5818 u112 112),Z1885,Z1885⟩,⟨(R u49 Z2686 49),Z7809,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u22 Z255 22),(R (R (R Z4136 u23 23) u78 78) u87 87),(R u22 Z255 22),(R u22 Z255 22)⟩,⟨Z1292,(R Z5126 u78 78),Z1292,Z1292⟩,⟨Z2050,Z6719,Z2050,Z2050⟩,(R u60 Z2962 60)⟩,⟨⟨(R u80 Z397 80),Z4484,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u60 Z1426 60),Z5275,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u107 Z2234 107),Z7024,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u80 Z603 80),(R (R Z4818 u23 23) u87 87),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u128 Z1658 128),Z5589,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7597 u30 30) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3859,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1030 84),Z5010,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1955,(R (R Z6134 u30 30) u94 94),Z1955,Z1955⟩,(R u56 (R u22 Z2749 22) 56)⟩,⟨⟨Z302,(R (R Z4197 u23 23) u87 87),Z302,Z302⟩,⟨Z1323,(R Z5157 u78 78),Z1323,Z1323⟩,⟨(R u56 Z2066 56),(R (R Z6852 u30 30) u94 94),(R u56 Z2066 56),(R u56 Z2066 56)⟩,Z2999⟩,⟨⟨Z472,Z4566,Z472,Z472⟩,⟨(R Z1489 u30 30),(R (R (R Z5516 u23 23) u87 87) u112 112),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z7225,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,(R u128 (R (R (R Z3316 u112 112) u120 120) u124 124) 128)⟩,⟨⟨(R u109 Z660 109),Z4850,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1754,Z5654,Z1754,Z1754⟩,⟨(R u113 Z2512 113),Z7650,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3582⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3883,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1091 u86 86) u87 87),Z5045,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1984,(R (R Z6459 u30 30) u94 94),Z1984,Z1984⟩,(R (R Z2836 u87 87) u120 120)⟩,⟨⟨Z348,(R (R Z4375 u23 23) u87 87),Z348,Z348⟩,⟨(R Z1356 u94 94),(R (R Z5223 u23 23) u87 87),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6937 u30 30) u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R Z508 u78 78),Z4692,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1573,(R (R (R Z5537 u23 23) u87 87) u112 112),Z1573,Z1573⟩,⟨(R u109 Z2315 109),Z7419,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3382⟩,⟨⟨(R u80 Z753 80),(R Z4904 u78 78),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u43 Z1792 43),Z5708,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2532 49),Z7679,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3712,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4931,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1862,(R Z5769 u112 112),Z1862,Z1862⟩,⟨(R u113 Z2614 113),(R (R Z7777 u30 30) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4072,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R (R Z1251 u86 86) u87 87) u120 120),(R (R (R Z5108 u23 23) u78 78) u87 87),(R (R (R Z1251 u86 86) u87 87) u120 120),(R (R (R Z1251 u86 86) u87 87) u120 120)⟩,⟨Z2028,(R (R Z6586 u30 30) u94 94),Z2028,Z2028⟩,(R u113 Z2921 113)⟩,⟨⟨Z382,(R (R Z4419 u23 23) u87 87),Z382,Z382⟩,⟨Z1409,(R Z5253 u112 112),Z1409,Z1409⟩,⟨(R u43 Z2214 43),Z6997,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z3179 u64 64)⟩,⟨⟨Z573,(R Z4766 u78 78),Z573,Z573⟩,⟨Z1614,(R (R Z5565 u23 23) u87 87),Z1614,Z1614⟩,⟨(R u45 Z2336 45),(R (R Z7534 u30 30) u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3767,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1016 84),Z4981,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1889,(R Z5855 u112 112),Z1889,Z1889⟩,⟨(R u113 Z2713 113),Z7833,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u22 Z263 22),(R Z4148 u78 78),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1304,(R (R Z5133 u78 78) u112 112),Z1304,Z1304⟩,⟨Z2054,Z6736,Z2054,Z2054⟩,Z2979⟩,⟨⟨Z429,Z4507,Z429,Z429⟩,⟨Z1440,(R Z5298 u112 112),Z1440,Z1440⟩,⟨(R u107 Z2238 107),(R (R Z7109 u30 30) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u128 Z3238 128)⟩,⟨⟨(R u80 Z610 80),(R (R Z4824 u23 23) u87 87),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R u128 Z1669 128),Z5598,(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R Z2457 u16 16),(R (R Z7601 u30 30) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3864,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1034 84),Z5014,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1965,(R (R Z6200 u30 30) u94 94),Z1965,Z1965⟩,Z2777⟩,⟨⟨Z315,Z4208,Z315,Z315⟩,⟨Z1335,(R Z5166 u78 78),Z1335,Z1335⟩,⟨Z2071,Z6889,Z2071,Z2071⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨Z480,(R Z4604 u112 112),Z480,Z480⟩,⟨Z1504,(R (R Z5522 u23 23) u87 87),Z1504,Z1504⟩,⟨(R u107 Z2272 107),Z7232,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3322⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4858,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1770,Z5662,Z1770,Z1770⟩,⟨(R u113 Z2516 113),(R (R Z7655 u30 30) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3934,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u22 Z1098 22),Z5056,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1989,Z6474,Z1989,Z1989⟩,(R u56 Z2843 56)⟩,⟨⟨Z353,(R (R Z4379 u23 23) u87 87),Z353,Z353⟩,⟨Z1360,(R (R Z5227 u23 23) u87 87),Z1360,Z1360⟩,⟨Z2169,Z6955,Z2169,Z2169⟩,Z3105⟩,⟨⟨(R u43 Z519 43),(R Z4733 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1579,(R (R Z5543 u23 23) u87 87),Z1579,Z1579⟩,⟨(R u109 Z2320 109),Z7432,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3390⟩,⟨⟨(R u80 Z808 80),(R Z4910 u78 78),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u107 Z1815 107),(R Z5712 u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2552 113),(R (R Z7688 u30 30) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3672,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u80 (R Z825 u78 78) 80) u112 112),(R Z4915 u78 78),(R (R u80 (R Z825 u78 78) 80) u112 112),(R (R u80 (R Z825 u78 78) 80) u112 112)⟩,⟨Z1833,(R Z5738 u112 112),Z1833,Z1833⟩,⟨(R u113 Z2557 113),(R (R Z7703 u30 30) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u84 Z179 84),Z4004,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u22 Z1107 22),(R Z5065 u78 78),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1994,(R (R Z6498 u30 30) u94 94),Z1994,Z1994⟩,(R u56 Z2852 56)⟩,⟨⟨Z360,(R (R Z4392 u23 23) u87 87),Z360,Z360⟩,⟨Z1374,(R (R Z5234 u23 23) u87 87),Z1374,Z1374⟩,⟨Z2194,Z6968,Z2194,Z2194⟩,Z3127⟩,⟨⟨(R u107 Z542 107),Z4749,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1591,(R (R Z5550 u23 23) u87 87),Z1591,Z1591⟩,⟨(R u109 Z2325 109),(R (R Z7454 u30 30) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z934 u86 86),(R (R Z4968 u23 23) u87 87),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1869,Z5789,Z1869,Z1869⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R Z7785 u30 30) u94 94),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R u65 Z231 65),Z4100,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1278,(R Z5115 u78 78),Z1278,Z1278⟩,⟨Z2041,Z6618,Z2041,Z2041⟩,Z2942⟩,⟨⟨(R u80 Z390 80),Z4440,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1414,(R Z5263 u112 112),Z1414,Z1414⟩,⟨(R u107 Z2226 107),(R (R Z7004 u30 30) u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u128 Z3185 128)⟩,⟨⟨(R Z590 u16 16),Z4782,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1625,(R (R Z5575 u23 23) u87 87),Z1625,Z1625⟩,⟨(R u109 Z2361 109),Z7574,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3827,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1021 84),Z4994,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u109 Z1918 109),Z6062,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2725 113),Z7843,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4165 u78 78),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1310,(R Z5141 u78 78),Z1310,Z1310⟩,⟨(R u56 Z2059 56),Z6812,(R u56 Z2059 56),(R u56 Z2059 56)⟩,Z2992⟩,⟨⟨(R u65 Z449 65),Z4545,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u84 Z1447 84),(R (R Z5509 u23 23) u87 87),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u43 Z2243 43),(R (R Z7141 u30 30) u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u128 Z3246 128)⟩,⟨⟨(R u45 Z627 45),Z4831,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5620 u112 112),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2505 49),Z7628,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3564⟩⟩,⟨⟨⟨Z141,Z3875,Z141,Z141⟩,⟨(R u84 Z1040 84),Z5027,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1973,Z6334,Z1973,Z1973⟩,(R (R Z2786 u86 86) u120 120)⟩,⟨⟨Z330,Z4252,Z330,Z330⟩,⟨Z1343,(R Z5176 u78 78),Z1343,Z1343⟩,⟨(R (R Z2096 u112 112) u120 120),Z6907,(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,(R u107 Z3042 107)⟩,⟨⟨Z495,(R Z4631 u112 112),Z495,Z495⟩,⟨(R Z1513 u94 94),(R (R (R Z5527 u23 23) u87 87) u112 112),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2301 45),(R (R Z7257 u30 30) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3328⟩,⟨⟨Z724,(R Z4871 u112 112),Z724,Z724⟩,⟨Z1778,Z5678,Z1778,Z1778⟩,⟨Z2522,Z7663,Z2522,Z2522⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3683,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4923 u23 23) u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1850,Z5752,Z1850,Z1850⟩,⟨(R u49 Z2588 49),(R (R Z7739 u30 30) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z185,Z4020,Z185,Z185⟩,⟨(R (R u22 Z1117 22) u30 30),(R Z5072 u78 78),(R (R u22 Z1117 22) u30 30),(R (R u22 Z1117 22) u30 30)⟩,⟨Z2009,(R (R Z6572 u30 30) u94 94),Z2009,Z2009⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨Z369,(R (R (R Z4403 u23 23) u87 87) u112 112),Z369,Z369⟩,⟨Z1387,Z5241,Z1387,Z1387⟩,⟨Z2203,Z6978,Z2203,Z2203⟩,(R u109 Z3141 109)⟩,⟨⟨(R u107 Z551 107),(R Z4755 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1601,(R (R (R Z5554 u23 23) u87 87) u112 112),Z1601,Z1601⟩,⟨Z2329,(R (R Z7458 u30 30) u94 94),Z2329,Z2329⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3759,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z959 u20 20) u23 23),(R (R Z4972 u23 23) u87 87),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1878,(R Z5802 u112 112),Z1878,Z1878⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7792 u30 30) u94 94),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z239 65),Z4120,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1284,(R Z5119 u78 78),Z1284,Z1284⟩,⟨Z2047,Z6677,Z2047,Z2047⟩,(R u60 Z2958 60)⟩,⟨⟨(R u80 Z394 80),Z4468,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u60 Z1420 60),Z5270,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u107 Z2230 107),Z7018,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u128 Z3198 128)⟩,⟨⟨(R u80 Z596 80),(R (R Z4815 u23 23) u87 87),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5586 u23 23) u87 87),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7586,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3495⟩⟩,⟨⟨⟨Z88,Z3842,Z88,Z88⟩,⟨(R u84 Z1027 84),Z5001,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u109 Z1936 109),Z6082,(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u56 (R u22 Z2738 22) 56)⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4172 u78 78) u112 112),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1317,(R Z5150 u78 78),Z1317,Z1317⟩,⟨(R u56 Z2063 56),(R (R Z6849 u30 30) u94 94),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R Z2996 u124 124)⟩,⟨⟨Z466,Z4556,Z466,Z466⟩,⟨(R Z1462 u124 124),(R (R Z5513 u23 23) u87 87),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u43 Z2247 43),Z7216,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩,⟨⟨(R u45 Z634 45),Z4838,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1731,(R Z5638 u112 112),Z1731,Z1731⟩,⟨(R u113 Z2509 113),(R (R Z7643 u30 30) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3575⟩⟩,⟨⟨⟨Z159,Z3880,Z159,Z159⟩,⟨Z1088,Z5035,Z1088,Z1088⟩,⟨Z1981,Z6420,Z1981,Z1981⟩,Z2830⟩,⟨⟨Z341,(R (R Z4372 u23 23) u87 87),Z341,Z341⟩,⟨Z1353,(R (R Z5185 u78 78) u112 112),Z1353,Z1353⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6915,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u60 Z3056 60)⟩,⟨⟨Z505,(R Z4656 u112 112),Z505,Z505⟩,⟨(R Z1517 u94 94),(R (R Z5533 u23 23) u87 87),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2312 45),(R (R Z7402 u30 30) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3357⟩,⟨⟨(R Z749 u16 16),(R Z4896 u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1782,Z5697,Z1782,Z1782⟩,⟨(R u49 Z2529 49),Z7675,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3707,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4927,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1858,Z5761,Z1858,Z1858⟩,⟨(R u113 Z2605 113),(R (R Z7772 u30 30) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z194,Z4048,Z194,Z194⟩,⟨(R u56 (R u22 Z1217 22) 56),(R (R (R Z5105 u23 23) u78 78) u87 87),(R u56 (R u22 Z1217 22) 56),(R u56 (R u22 Z1217 22) 56)⟩,⟨Z2020,(R (R Z6580 u30 30) u94 94),Z2020,Z2020⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨(R Z379 u16 16),(R (R Z4415 u23 23) u87 87),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1404,Z5248,Z1404,Z1404⟩,⟨(R u43 Z2210 43),Z6990,(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u107 Z558 107),(R Z4760 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1608,(R (R Z5560 u23 23) u87 87),Z1608,Z1608⟩,⟨(R u45 Z2333 45),(R (R Z7522 u30 30) u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z972 84),(R (R Z4978 u23 23) u87 87),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1886,(R Z5823 u112 112),Z1886,Z1886⟩,⟨(R u49 Z2688 49),Z7812,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z258,(R Z4140 u78 78),Z258,Z258⟩,⟨Z1293,(R Z5127 u78 78),Z1293,Z1293⟩,⟨Z2051,(R (R Z6722 u30 30) u94 94),Z2051,Z2051⟩,Z2965⟩,⟨⟨(R u80 Z399 80),Z4492,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u60 Z1429 60),Z5276,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u107 Z2235 107),Z7025,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u80 Z604 80),(R (R Z4819 u23 23) u87 87),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨(R u80 Z1659 80),(R Z5593 u112 112),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7598 u30 30) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3860,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1031 84),Z5011,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1956,(R (R Z6136 u30 30) u94 94),Z1956,Z1956⟩,(R u56 (R u22 Z2750 22) 56)⟩,⟨⟨Z304,(R (R Z4199 u23 23) u87 87),Z304,Z304⟩,⟨Z1327,(R Z5158 u78 78),Z1327,Z1327⟩,⟨Z2067,(R (R Z6853 u30 30) u94 94),Z2067,Z2067⟩,(R u60 (R u43 Z3002 43) 60)⟩,⟨⟨Z475,Z4568,Z475,Z475⟩,⟨(R Z1490 u30 30),(R (R Z5519 u23 23) u87 87),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u43 Z2251 43),Z7227,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3317⟩,⟨⟨(R u109 Z663 109),Z4851,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1756,Z5655,Z1756,Z1756⟩,⟨(R u113 Z2513 113),(R (R Z7652 u30 30) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3585⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3885,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1093 u86 86),Z5046,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1985,(R (R Z6460 u30 30) u94 94),Z1985,Z1985⟩,(R (R Z2837 u87 87) u120 120)⟩,⟨⟨(R Z349 u87 87),(R (R Z4376 u23 23) u87 87),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1357,(R (R Z5224 u23 23) u87 87),Z1357,Z1357⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6939,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R Z510 u78 78),(R Z4704 u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1575,(R (R Z5540 u23 23) u87 87),Z1575,Z1575⟩,⟨(R u109 Z2316 109),Z7421,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3384⟩,⟨⟨(R u80 Z755 80),(R (R (R Z4907 u23 23) u78 78) u87 87),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u43 Z1793 43),Z5709,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2549 113),Z7682,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3713,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z883,Z4935,Z883,Z883⟩,⟨Z1863,Z5772,Z1863,Z1863⟩,⟨(R u113 Z2616 113),(R (R Z7778 u30 30) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4076,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1254,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1254,Z1254⟩,⟨Z2032,(R (R Z6588 u30 30) u94 94),Z2032,Z2032⟩,(R u113 Z2924 113)⟩,⟨⟨Z383,(R (R Z4420 u23 23) u87 87),Z383,Z383⟩,⟨Z1410,Z5256,Z1410,Z1410⟩,⟨(R u43 Z2222 43),Z6999,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z579,(R Z4767 u78 78),Z579,Z579⟩,⟨Z1617,(R (R Z5566 u23 23) u87 87),Z1617,Z1617⟩,⟨(R u45 Z2337 45),(R (R Z7535 u30 30) u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3769,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1017 84),(R Z4986 u112 112),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1890,(R (R Z5994 u30 30) u94 94),Z1890,Z1890⟩,⟨(R u113 Z2714 113),Z7834,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u22 Z267 22),(R Z4152 u78 78),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1305,(R Z5136 u78 78),Z1305,Z1305⟩,⟨(R u56 Z2055 56),(R (R Z6739 u30 30) u94 94),(R u56 Z2055 56),(R u56 Z2055 56)⟩,Z2982⟩,⟨⟨(R u65 Z434 65),Z4508,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1441 84),Z5301,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u107 Z2239 107),Z7112,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u128 Z3239 128)⟩,⟨⟨Z615,(R (R Z4825 u23 23) u87 87),Z615,Z615⟩,⟨(R u128 (R u80 Z1670 80) 128),Z5599,(R u128 (R u80 Z1670 80) 128),(R u128 (R u80 Z1670 80) 128)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7602 u30 30) u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1036 84),Z5015,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1966,Z6214,Z1966,Z1966⟩,(R (R Z2782 u86 86) u120 120)⟩,⟨⟨Z318,Z4210,Z318,Z318⟩,⟨Z1336,(R (R Z5167 u78 78) u112 112),Z1336,Z1336⟩,⟨Z2076,(R (R Z6892 u30 30) u94 94),Z2076,Z2076⟩,(R u43 Z3015 43)⟩,⟨⟨Z484,Z4616,Z484,Z484⟩,⟨Z1506,(R (R Z5523 u23 23) u87 87),Z1506,Z1506⟩,⟨(R u107 Z2277 107),Z7236,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3323⟩,⟨⟨(R Z693 u16 16),Z4860,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1771,Z5664,Z1771,Z1771⟩,⟨(R u113 Z2517 113),(R (R Z7656 u30 30) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3609⟩⟩,⟨⟨⟨Z174,Z3976,Z174,Z174⟩,⟨(R u22 Z1099 22),(R (R (R Z5059 u23 23) u78 78) u87 87),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1990,Z6476,Z1990,Z1990⟩,(R u56 Z2844 56)⟩,⟨⟨Z354,(R (R Z4380 u23 23) u87 87),Z354,Z354⟩,⟨Z1361,(R (R Z5228 u23 23) u87 87),Z1361,Z1361⟩,⟨Z2175,Z6959,Z2175,Z2175⟩,(R u45 Z3108 45)⟩,⟨⟨(R u43 Z521 43),(R (R Z4737 u23 23) u87 87),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1582,(R (R Z5544 u23 23) u87 87),Z1582,Z1582⟩,⟨(R u109 Z2321 109),Z7434,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3399⟩,⟨⟨(R u80 Z809 80),(R Z4911 u78 78),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u107 Z1818 107),Z5715,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2553 113),Z7693,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3675,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u80 (R Z826 u78 78) 80) u112 112),(R (R Z4916 u78 78) u112 112),(R (R u80 (R Z826 u78 78) 80) u112 112),(R (R u80 (R Z826 u78 78) 80) u112 112)⟩,⟨Z1837,Z5741,Z1837,Z1837⟩,⟨(R u113 Z2558 113),(R (R Z7733 u30 30) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u84 Z181 84),Z4006,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u22 Z1108 22),(R Z5067 u78 78),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1995,(R (R Z6534 u30 30) u94 94),Z1995,Z1995⟩,(R u56 Z2853 56)⟩,⟨⟨Z363,(R (R Z4396 u23 23) u87 87),Z363,Z363⟩,⟨Z1383,Z5235,Z1383,Z1383⟩,⟨Z2197,Z6972,Z2197,Z2197⟩,(R u109 Z3134 109)⟩,⟨⟨(R u107 Z545 107),Z4750,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1593 u23 23),(R (R Z5551 u23 23) u87 87),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u109 Z2326 109),(R (R Z7455 u30 30) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z936,(R (R Z4969 u23 23) u87 87),Z936,Z936⟩,⟨Z1875,(R Z5791 u112 112),Z1875,Z1875⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z7787 u30 30) u94 94),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4102 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1279,(R Z5116 u78 78),Z1279,Z1279⟩,⟨Z2043,Z6620,Z2043,Z2043⟩,Z2946⟩,⟨⟨Z391,Z4448,Z391,Z391⟩,⟨Z1416,Z5266,Z1416,Z1416⟩,⟨(R u107 Z2227 107),(R (R Z7005 u30 30) u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u128 Z3186 128)⟩,⟨⟨(R Z591 u16 16),Z4783,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1630,(R (R Z5576 u23 23) u87 87),Z1630,Z1630⟩,⟨(R u109 Z2363 109),Z7576,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1022 84),Z4996,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u109 Z1924 109),(R (R Z6066 u30 30) u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2726 113)⟩,⟨⟨(R Z295 u78 78),(R Z4166 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1311,(R (R Z5143 u78 78) u112 112),Z1311,Z1311⟩,⟨Z2060,(R (R Z6820 u30 30) u94 94),Z2060,Z2060⟩,(R Z2993 u124 124)⟩,⟨⟨Z455,Z4547,Z455,Z455⟩,⟨(R u84 Z1450 84),(R (R Z5510 u23 23) u87 87),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u43 Z2244 43),(R (R Z7143 u30 30) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3263⟩,⟨⟨(R u45 Z628 45),(R Z4833 u112 112),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5627 u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2506 113),Z7633,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3569⟩⟩,⟨⟨⟨Z150,Z3876,Z150,Z150⟩,⟨(R u84 Z1041 84),Z5028,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1975,(R (R Z6366 u30 30) u94 94),Z1975,Z1975⟩,Z2787⟩,⟨⟨Z331,(R (R Z4369 u23 23) u87 87),Z331,Z331⟩,⟨Z1347,(R (R Z5178 u78 78) u112 112),Z1347,Z1347⟩,⟨(R (R Z2099 u112 112) u120 120),(R (R Z6908 u30 30) u94 94),(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,(R u107 Z3044 107)⟩,⟨⟨Z499,(R Z4632 u112 112),Z499,Z499⟩,⟨(R Z1514 u94 94),(R (R Z5530 u23 23) u87 87),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2309 45),(R (R Z7259 u30 30) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3351⟩,⟨⟨(R Z746 u16 16),(R Z4878 u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1779,Z5679,Z1779,Z1779⟩,⟨(R u49 Z2525 49),Z7664,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4924,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1852,Z5753,Z1852,Z1852⟩,⟨(R u113 Z2602 113),Z7748,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4032 u112 112),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1201,(R (R (R Z5102 u23 23) u78 78) u87 87),Z1201,Z1201⟩,⟨Z2015,(R (R Z6574 u30 30) u94 94),Z2015,Z2015⟩,(R (R u56 Z2862 56) u64 64)⟩,⟨⟨Z372,(R (R (R Z4404 u23 23) u87 87) u112 112),Z372,Z372⟩,⟨Z1388,(R Z5242 u112 112),Z1388,Z1388⟩,⟨Z2204,Z6982,Z2204,Z2204⟩,(R u109 Z3143 109)⟩,⟨⟨(R u107 Z554 107),(R Z4756 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1602,(R (R Z5557 u23 23) u87 87),Z1602,Z1602⟩,⟨(R u45 Z2330 45),(R (R Z7459 u30 30) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3760,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z960 u20 20),(R (R Z4973 u23 23) u87 87),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1880,(R Z5809 u112 112),Z1880,Z1880⟩,⟨Z2681,(R (R Z7794 u30 30) u94 94),Z2681,Z2681⟩⟩,⟨⟨Z244,(R Z4124 u78 78),Z244,Z244⟩,⟨Z1286,(R (R Z5122 u78 78) u112 112),Z1286,Z1286⟩,⟨Z2048,Z6690,Z2048,Z2048⟩,(R u60 Z2959 60)⟩,⟨⟨Z395,Z4476,Z395,Z395⟩,⟨(R u60 Z1423 60),Z5271,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u107 Z2232 107),Z7022,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u80 Z597 80),(R (R Z4816 u23 23) u87 87),(R u80 Z597 80),(R u80 Z597 80)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5587,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7588 u30 30) u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3854,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1028 84),Z5003,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1939,Z6086,Z1939,Z1939⟩,(R u56 (R u22 Z2747 22) 56)⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R Z4184 u78 78),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1321,(R Z5151 u78 78),Z1321,Z1321⟩,⟨Z2064,(R (R Z6850 u30 30) u94 94),Z2064,Z2064⟩,Z2997⟩,⟨⟨Z470,Z4560,Z470,Z470⟩,⟨Z1466,(R (R Z5514 u23 23) u87 87),Z1466,Z1466⟩,⟨(R u60 (R u43 Z2248 43) 60),Z7217,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,(R u128 (R (R Z3314 u112 112) u120 120) 128)⟩,⟨⟨(R u109 Z657 109),(R Z4844 u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1742,(R Z5645 u112 112),Z1742,Z1742⟩,⟨(R u113 Z2510 113),Z7644,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3578⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3881,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1089 u86 86) u87 87),Z5041,(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨Z1982,(R (R Z6457 u30 30) u94 94),Z1982,Z1982⟩,(R Z2834 u120 120)⟩,⟨⟨Z344,(R (R Z4373 u23 23) u87 87),Z344,Z344⟩,⟨(R Z1354 u94 94),(R (R Z5186 u78 78) u112 112),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6933,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u60 Z3067 60)⟩,⟨⟨(R Z506 u78 78),(R Z4676 u112 112),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1518,(R (R Z5534 u23 23) u87 87),Z1518,Z1518⟩,⟨(R u109 Z2313 109),Z7411,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3359⟩,⟨⟨(R u80 Z751 80),(R Z4897 u112 112),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1784,(R Z5700 u112 112),Z1784,Z1784⟩,⟨(R u49 Z2530 49),Z7676,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3708,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4928,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1859,(R Z5763 u112 112),Z1859,Z1859⟩,⟨(R u113 Z2612 113),(R (R Z7774 u30 30) u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4052 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u56 Z1221 56),(R (R (R Z5106 u23 23) u78 78) u87 87),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2021,(R (R Z6582 u30 30) u94 94),Z2021,Z2021⟩,Z2893⟩,⟨⟨Z380,(R (R Z4416 u23 23) u87 87),Z380,Z380⟩,⟨Z1407,Z5249,Z1407,Z1407⟩,⟨(R u43 Z2212 43),(R (R Z6992 u30 30) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u109 Z3151 109)⟩,⟨⟨Z559,(R Z4761 u78 78),Z559,Z559⟩,⟨Z1610,(R (R (R Z5561 u23 23) u87 87) u112 112),Z1610,Z1610⟩,⟨(R u45 Z2334 45),(R (R Z7531 u30 30) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3764,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z982,Z4979,Z982,Z982⟩,⟨Z1887,(R Z5830 u112 112),Z1887,Z1887⟩,⟨(R u113 Z2708 113),Z7818,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u22 Z261 22),(R Z4142 u78 78),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1301,(R Z5128 u78 78),Z1301,Z1301⟩,⟨(R u56 Z2052 56),Z6724,(R u56 Z2052 56),(R u56 Z2052 56)⟩,Z2971⟩,⟨⟨Z402,(R Z4496 u112 112),Z402,Z402⟩,⟨(R u60 Z1432 60),Z5283,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u107 Z2236 107),(R (R Z7073 u30 30) u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u80 Z608 80),(R (R Z4820 u23 23) u87 87),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u128 Z1660 128),Z5596,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7599 u30 30) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1032 84),Z5012,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1962,Z6186,Z1962,Z1962⟩,(R u22 Z2754 22)⟩,⟨⟨Z305,(R (R Z4200 u23 23) u87 87),Z305,Z305⟩,⟨(R Z1328 u30 30),(R (R Z5160 u78 78) u112 112),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u56 Z2068 56),Z6872,(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨Z477,Z4592,Z477,Z477⟩,⟨(R Z1491 u30 30),(R (R Z5520 u23 23) u87 87),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z7228,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3319⟩,⟨⟨(R u109 Z664 109),(R Z4854 u112 112),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1768,(R Z5658 u112 112),Z1768,Z1768⟩,⟨(R u113 Z2514 113),(R (R Z7653 u30 30) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3589⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3898,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1094 u87 87),(R Z5049 u112 112),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1986,Z6466,Z1986,Z1986⟩,(R (R Z2838 u87 87) u120 120)⟩,⟨⟨(R Z350 u87 87),(R (R Z4377 u23 23) u87 87),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R Z1358 u94 94),(R (R Z5225 u23 23) u87 87),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6942,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R Z511 u78 78),(R Z4708 u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1576,(R (R Z5541 u23 23) u87 87),Z1576,Z1576⟩,⟨(R u109 Z2317 109),(R (R Z7425 u30 30) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3385⟩,⟨⟨(R u80 Z758 80),(R Z4908 u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u43 Z1801 43),Z5710,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2550 113),Z7683,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3716,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z907 u20 20),Z4936,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1864,(R Z5774 u112 112),Z1864,Z1864⟩,⟨(R u113 Z2617 113),(R (R Z7782 u30 30) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4084,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1255,(R (R (R (R Z5110 u23 23) u78 78) u87 87) u112 112),Z1255,Z1255⟩,⟨Z2034,(R (R Z6590 u30 30) u94 94),Z2034,Z2034⟩,(R u113 Z2928 113)⟩,⟨⟨(R u80 Z384 80),Z4424,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1411,Z5257,Z1411,Z1411⟩,⟨(R u43 Z2223 43),(R (R Z7001 u30 30) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R Z586 u16 16),(R (R Z4770 u23 23) u87 87),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1619 u87 87),(R (R (R Z5567 u23 23) u87 87) u112 112),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u45 Z2338 45),Z7568,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3773,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1018 84),Z4990,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u45 Z1892 45),(R (R Z5996 u30 30) u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2718 113),Z7835,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z269,(R Z4154 u78 78),Z269,Z269⟩,⟨Z1306,(R Z5137 u78 78),Z1306,Z1306⟩,⟨Z2056,(R (R Z6784 u30 30) u94 94),Z2056,Z2056⟩,Z2989⟩,⟨⟨(R u65 Z437 65),Z4509,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1442,(R Z5305 u112 112),Z1442,Z1442⟩,⟨(R u107 Z2240 107),(R (R Z7128 u30 30) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u128 Z3241 128)⟩,⟨⟨Z618,Z4826,Z618,Z618⟩,⟨(R u128 (R u80 Z1671 80) 128),Z5606,(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7603 u30 30) u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3868,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1037 84),(R Z5016 u112 112),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1967,Z6226,Z1967,Z1967⟩,(R (R Z2783 u86 86) u120 120)⟩,⟨⟨(R Z321 u23 23),Z4224,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1337,(R Z5170 u78 78),Z1337,Z1337⟩,⟨Z2079,Z6895,Z2079,Z2079⟩,(R u43 Z3018 43)⟩,⟨⟨Z485,Z4620,Z485,Z485⟩,⟨Z1507,(R (R Z5524 u23 23) u87 87),Z1507,Z1507⟩,⟨(R (R Z2294 u112 112) u124 124),(R (R Z7239 u30 30) u94 94),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3324⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4861,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1772,Z5670,Z1772,Z1772⟩,⟨(R u113 Z2518 113),(R (R Z7657 u30 30) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3610⟩⟩,⟨⟨⟨(R u84 Z175 84),(R Z3980 u78 78),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u22 Z1101 22),(R Z5061 u78 78),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1991,Z6478,Z1991,Z1991⟩,(R u56 Z2846 56)⟩,⟨⟨Z356,(R (R Z4382 u23 23) u87 87),Z356,Z356⟩,⟨Z1362,(R (R Z5229 u23 23) u87 87),Z1362,Z1362⟩,⟨Z2176,(R (R Z6962 u30 30) u94 94),Z2176,Z2176⟩,(R u45 Z3115 45)⟩,⟨⟨(R u43 Z522 43),Z4738,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1584,(R (R Z5545 u23 23) u87 87),Z1584,Z1584⟩,⟨(R u109 Z2322 109),(R (R Z7435 u30 30) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3403⟩,⟨⟨(R u80 Z811 80),(R Z4912 u78 78),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u107 Z1819 107),Z5716,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2554 113),(R (R Z7697 u30 30) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3653⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29881 ok29881)
