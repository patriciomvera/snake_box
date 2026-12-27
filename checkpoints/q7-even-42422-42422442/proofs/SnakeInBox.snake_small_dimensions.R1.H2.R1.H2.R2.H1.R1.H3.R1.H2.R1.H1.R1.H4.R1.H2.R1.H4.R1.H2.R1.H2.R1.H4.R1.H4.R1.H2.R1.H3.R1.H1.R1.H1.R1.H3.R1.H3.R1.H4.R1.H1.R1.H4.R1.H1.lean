import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s30287 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 57349) (lf 57349)) (node (lf 15771984011) (lf 1004396186398179364) (lf 15771984011) (lf 15771984011)) (node (lf 53331750395921) (lf 1071986464424575084) (lf 53331750395921) (lf 53331750395921)) (lf 140203907735787)) (node (node (lf 9731907717) (lf 16912769148) (lf 9731907717) (lf 9731907717)) (node (lf 62125695672337) (lf 738678308946083848) (lf 62125695672337) (lf 62125695672337)) (node (lf 15101272265) (lf 8707908131370195288106) (lf 15101272265) (lf 15101272265)) (lf 139104664461525)) (node (node (lf 44533509398543) (lf 8265042148516679974936) (lf 44533509398543) (lf 44533509398543)) (node (lf 35738356260921) (lf 8707628891700623392780) (lf 35738356260921) (lf 35738356260921)) (node (lf 942187) (lf 1099005860212703312) (lf 942187) (lf 942187)) (lf 2089087)) (node (node (lf 972865490711117960) (lf 8265060184905422045248) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 972888033719779464) (lf 747687708834709540) (lf 972888033719779464) (lf 972888033719779464)) (lf 132506789388489) (lf 3162419))) (node (node (node (lf 1335435) (lf 3506553) (lf 1335435) (lf 1335435)) (node (lf 33538393350157) (lf 1004410480452206634) (lf 33538393350157) (lf 33538393350157)) (node (lf 64327135043605) (lf 8781442902787499622436) (lf 64327135043605) (lf 64327135043605)) (lf 62129856946225)) (node (node (lf 11476770955) (lf 1144037463741677664) (lf 11476770955) (lf 11476770955)) (node (lf 1378164161560985618) (lf 8707601867903835865096) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 1827037) (lf 882802289357127728) (lf 1827037) (lf 1827037)) (lf 17114783975)) (node (node (lf 97317584773257) (lf 131954281152576) (lf 97317584773257) (lf 97317584773257)) (node (lf 565315) (lf 8781496932788888633356) (lf 565315) (lf 565315)) (lf 8929278100447367282850) (lf 3293443)) (node (node (lf 123156108083344) (lf 1004380791356112904) (lf 123156108083344) (lf 123156108083344)) (node (lf 51132727140365) (lf 1098969579281874982) (lf 51132727140365) (lf 51132727140365)) (lf 15906726059) (lf 3227973))) (node (node (node (lf 13221568645) (lf 3539327) (lf 13221568645) (lf 13221568645)) (node (lf 103915460010125) (lf 1826866) (lf 103915460010125) (lf 103915460010125)) (node (lf 974871) (lf 1071946878650286116) (lf 974871) (lf 974871)) (lf 132507057856689)) (node (node (lf 112711552835723) (lf 9297933711458680799248) (lf 112711552835723) (lf 112711552835723)) (node (lf 135252682260630) (lf 8707709954294892953608) (lf 135252682260630) (lf 135252682260630)) (node (lf 6510321749) (lf 12616958002) (lf 6510321749) (lf 6510321749)) (lf 136905708339416)) (node (node (lf 1243039678253408274) (lf 136353133035596) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 125907571875973) (lf 765699907113009166) (lf 125907571875973) (lf 125907571875973)) (lf 16443613413) (lf 3457297)) (node (node (lf 1315106069256880132) (lf 1004399483322499084) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1062962225558880396) (lf 96767761317936) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 110016382146554406048989228) (lf 3244369))) (node (node (node (lf 13355835527) (lf 13422362659) (lf 13355835527) (lf 13355835527)) (node (lf 7449436175) (lf 1062977070374420584) (lf 7449436175) (lf 7449436175)) (node (lf 9076798002143725928598) (lf 8560081977201117233194) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 68727329300565)) (node (node (lf 122887) (lf 105563317338136) (lf 122887) (lf 122887)) (node (lf 12953559213) (lf 792721504743063564) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 129754989428796) (lf 1843297) (lf 1843297)) (lf 2072701)) (node (node (lf 1237139) (lf 138553498501216) (lf 1237139) (lf 1237139)) (node (lf 1646665) (lf 1062927584633421838) (lf 1646665) (lf 1646665)) (lf 9076870068535266164902) (lf 3178789)) (node (node (lf 15637815463) (lf 1071979316391034894) (lf 15637815463) (lf 15637815463)) (node (lf 1071978770998018190) (lf 882808891795603516) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 139104127393965) (lf 3490145)))) (node (node (node (node (lf 155655) (lf 3482023) (lf 155655) (lf 155655)) (node (lf 33538393350187) (lf 1004406082002976804) (lf 33538393350187) (lf 33538393350187)) (node (lf 62127843385361) (lf 6494019616045590200356) (lf 62127843385361) (lf 62127843385361)) (lf 140203907735759)) (node (node (lf 10268844169) (lf 17047249022) (lf 10268844169) (lf 10268844169)) (node (lf 11879686289) (lf 87970057437192) (lf 11879686289) (lf 11879686289)) (node (lf 14564270233) (lf 134151828045866) (lf 14564270233) (lf 14564270233)) (lf 9298276040563618513108)) (node (node (lf 44533509398537) (lf 113261241024556) (lf 44533509398537) (lf 44533509398537)) (node (lf 1441187619047702584) (lf 7231916387398939181068) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990885) (lf 15972810832) (lf 1990885) (lf 1990885)) (lf 1720444884563640382)) (node (node (lf 1269907) (lf 9372062987713613070400) (lf 1269907) (lf 1269907)) (node (lf 1044953874296242312) (lf 882795697656070180) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 15638241481) (lf 3211577))) (node (node (node (lf 872488965) (lf 3375485) (lf 872488965) (lf 872488965)) (node (lf 59927477723173) (lf 14161362986) (lf 59927477723173) (lf 59927477723173)) (node (lf 134704738771141) (lf 7231970443788607258660) (lf 134704738771141) (lf 134704738771141)) (lf 62129722695761)) (node (node (lf 13624270987) (lf 94567664025616) (lf 13624270987) (lf 13624270987)) (node (lf 16443023509) (lf 765686708812726280) (lf 16443023509) (lf 16443023509)) (node (lf 1810587) (lf 1044931877553176624) (lf 1810587) (lf 1810587)) (lf 66528440295481)) (node (node (lf 792721505079378060) (lf 112163608428616) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 1663171) (lf 8707745985290935238668) (lf 1663171) (lf 1663171)) (lf 7047258181) (lf 3547567)) (node (node (lf 1008911880453030032) (lf 1004406080123928584) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 100344827885064449117683724) (lf 93469226237994) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16846250155) (lf 3424585))) (node (node (node (lf 11074183301) (lf 900827137522073616) (lf 11074183301) (lf 11074183301)) (node (lf 8707709976289488486540) (lf 1062965523153518652) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1777863) (lf 127554355527716) (lf 1777863) (lf 1777863)) (lf 132507124957360)) (node (node (lf 112711552835717) (lf 9298059812248247402512) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819194011) (lf 107761266884616) (lf 12819194011) (lf 12819194011)) (node (lf 8389369941) (lf 15838576696) (lf 8389369941) (lf 8389369941)) (lf 8389615723)) (node (node (lf 117108257235091) (lf 123159127523406) (lf 117108257235091) (lf 117108257235091)) (node (lf 7822338331541218279556) (lf 1071944681774759950) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16443547813) (lf 3326229)) (node (node (lf 1876133) (lf 122604942393356) (lf 1876133) (lf 1876133)) (node (lf 61028331806735) (lf 11812470832) (lf 61028331806735) (lf 61028331806735)) (lf 139104127639757) (lf 3473749))) (node (node (node (lf 40133852274697) (lf 13691805772) (lf 40133852274697) (lf 40133852274697)) (node (lf 11142328842870677880846) (lf 15839518828) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 8120901717) (lf 11408965674) (lf 8120901717) (lf 8120901717)) (lf 13724936103172250566740)) (node (node (lf 79174434898054) (lf 116558433779736) (lf 79174434898054) (lf 79174434898054)) (node (lf 16980091053) (lf 10738565132) (lf 16980091053) (lf 16980091053)) (node (lf 193520556802128) (lf 12751339582) (lf 193520556802128) (lf 193520556802128)) (lf 14020088513050675216444)) (node (node (lf 10330573011789929414664) (lf 139654083887216) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 44535120437257) (lf 129751902421006) (lf 44535120437257) (lf 44535120437257)) (lf 66528037642313) (lf 3309861)) (node (node (lf 15637717129) (lf 116009483894820) (lf 15637717129) (lf 15637717129)) (node (lf 62127843434573) (lf 12617777212) (lf 62127843434573) (lf 62127843434573)) (lf 9298240007368015970476) (lf 3260771)))) (node (node (node (node (lf 1204357) (lf 3309941) (lf 1204357) (lf 1204357)) (node (lf 24741897609229) (lf 1062972118612672548) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553901350691461164236816) (lf 8707628904894762926116) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 1144046262788374758)) (node (node (lf 7379382255801213173892) (lf 1144021520621748288) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12953460881) (lf 1062937482117349384) (lf 12953460881) (lf 12953460881)) (node (lf 761883) (lf 7231970450385677025328) (lf 761883) (lf 761883)) (lf 8121147495)) (node (node (lf 88520417992845) (lf 136350985551916) (lf 88520417992845) (lf 88520417992845)) (node (lf 106115691421873) (lf 8781442889593360089100) (lf 106115691421873) (lf 106115691421873)) (node (lf 1990887) (lf 130857453863016) (lf 1990887) (lf 1990887)) (lf 1148555360443547838)) (node (node (lf 157234323734550) (lf 9298113886230101524552) (lf 157234323734550) (lf 157234323734550)) (node (lf 13758980235) (lf 11007164452) (lf 13758980235) (lf 13758980235)) (lf 16712016073) (lf 3375425))) (node (node (node (lf 2483134469) (lf 3506557) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292621) (lf 950367285326413872) (lf 97318390292621) (lf 97318390292621)) (node (lf 9003002018649834406036) (lf 103365099356196) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 13577312605488510992464)) (node (node (lf 42334217707533) (lf 113259361976336) (lf 42334217707533) (lf 42334217707533)) (node (lf 16375906452) (lf 6936768480020026228744) (lf 16375906452) (lf 16375906452)) (node (lf 1728715) (lf 11811815472) (lf 1728715) (lf 1728715)) (lf 13872496543863466164280)) (node (node (lf 3422740499) (lf 131954818023496) (lf 3422740499) (lf 3422740499)) (node (lf 97926681079912863791333380) (lf 1071933684510752780) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7315693605) (lf 3293449)) (node (node (lf 417827) (lf 1004380791624548364) (lf 417827) (lf 417827)) (node (lf 112713566560397) (lf 1044928582776586282) (lf 112713566560397) (lf 112713566560397)) (lf 68727060930661) (lf 3490125))) (node (node (node (lf 1105927) (lf 10939990040) (lf 1105927) (lf 1105927)) (node (lf 3288686607) (lf 14161510460) (lf 3288686607) (lf 3288686607)) (node (lf 2023635) (lf 93469628776486) (lf 2023635) (lf 2023635)) (lf 16846332147)) (node (node (lf 918828891648401546) (lf 9298077826646756917264) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 137451705696410) (lf 127552476479496) (lf 137451705696410) (lf 137451705696410)) (node (lf 16980386013) (lf 107764756545596) (lf 16980386013) (lf 16980386013)) (lf 16980599027)) (node (node (lf 14295441557) (lf 139651802185806) (lf 14295441557) (lf 14295441557)) (node (lf 1630279) (lf 7010555459613533536270) (lf 1630279) (lf 1630279)) (lf 7047274535) (lf 3490073)) (node (node (lf 1324114368157466630) (lf 14161117196) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 12322920481182758518798) (lf 103364830920760) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 132507057823949) (lf 3424599))) (node (node (node (lf 9740205143287027277830) (lf 15033720928) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 4362477613) (lf 7231754255613330292744) (lf 4362477613) (lf 4362477613)) (node (lf 6510288921) (lf 103365502009386) (lf 6510288921) (lf 6510288921)) (lf 16980549875)) (node (node (lf 113259362508934) (lf 138548666662936) (lf 113259362508934) (lf 113259362508934)) (node (lf 8523358271) (lf 7231862344203410636812) (lf 8523358271) (lf 8523358271)) (node (lf 1013431976714764448) (lf 13153992772) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 139104664527069)) (node (node (lf 88520954929289) (lf 9150485875051465343020) (lf 88520954929289) (lf 88520954929289)) (node (lf 99135754527527676485877768) (lf 765699907515662356) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 13282196226605860044872) (lf 3326247)) (node (node (lf 1044931881714614408) (lf 122607358967856) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 44535523123217) (lf 127554087092304) (lf 44535523123217) (lf 44535523123217)) (lf 69826572574827) (lf 3211625)))) (node (node (node (node (lf 1204359) (lf 3408249) (lf 1204359) (lf 1204359)) (node (lf 59926403964941) (lf 1004406082137194534) (lf 59926403964941) (lf 59926403964941)) (node (lf 1990867) (lf 7231916400593078714404) (lf 1990867) (lf 1990867)) (lf 1144045712696983758)) (node (node (lf 2885787659) (lf 1144024269602144328) (lf 2885787659) (lf 2885787659)) (node (lf 1080969475564863632) (lf 6493992579054663139336) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1007691) (lf 8781496952580097933360) (lf 1007691) (lf 1007691)) (lf 16712130791)) (node (node (lf 97317584773263) (lf 112163071557696) (lf 97317584773263) (lf 97317584773263)) (node (lf 106115624304816) (lf 7231970430594467725324) (lf 106115624304816) (lf 106115624304816)) (lf 1925315) (lf 3187075)) (node (node (lf 123705863905425) (lf 8855446073854818779212) (lf 123705863905425) (lf 123705863905425)) (node (lf 1679437) (lf 91270202982438) (lf 1679437) (lf 1679437)) (lf 7449960491) (lf 3522881))) (node (node (node (lf 4630814725) (lf 3408255) (lf 4630814725) (lf 4630814725)) (node (lf 130303739125901) (lf 1062965522348212272) (lf 130303739125901) (lf 130303739125901)) (node (lf 974937) (lf 8560172045895129923620) (lf 974937) (lf 974937)) (lf 13577312604388730732592)) (node (node (lf 9887797121270128132100) (lf 136349106503696) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12752044182) (lf 8707655911099364409352) (lf 12752044182) (lf 12752044182)) (node (lf 1663131) (lf 8781713125362212110384) (lf 1663131) (lf 1663131)) (lf 1121531563521933528)) (node (node (lf 1220629) (lf 113263388508236) (lf 1220629) (lf 1220629)) (node (lf 125907840344261) (lf 129751768203276) (lf 125907840344261) (lf 125907840344261)) (lf 15906709733) (lf 3293453)) (node (node (lf 1351717) (lf 1004392886252634124) (lf 1351717) (lf 1351717)) (node (lf 130305886822541) (lf 96767761121328) (lf 130305886822541) (lf 130305886822541)) (lf 68726792429645) (lf 3457359))) (node (node (node (lf 9597689991) (lf 12885426211) (lf 9597689991) (lf 9597689991)) (node (lf 7449485327) (lf 14161576004) (lf 7449485327) (lf 7449485327)) (node (lf 1826967) (lf 1044926379995037734) (lf 1826967) (lf 1826967)) (lf 68727329415253)) (node (node (lf 139279) (lf 9298113855443775946768) (lf 139279) (lf 139279)) (node (lf 68723839311917) (lf 639588118269378572) (lf 68723839311917) (lf 68723839311917)) (node (lf 1135030266232471756) (lf 12617121852) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 17114816747)) (node (node (lf 204823) (lf 138552693194836) (lf 204823) (lf 204823)) (node (lf 13490512007) (lf 96766553096206) (lf 13490512007) (lf 13490512007)) (lf 15638257863) (lf 3440927)) (node (node (lf 11879637157) (lf 1004399483456716814) (lf 11879637157) (lf 11879637157)) (node (lf 131405532684431) (lf 127554087092280) (lf 131405532684431) (lf 131405532684431)) (lf 132507057627309) (lf 3375457))) (node (node (node (lf 110510650499207) (lf 16643981347) (lf 110510650499207) (lf 110510650499207)) (node (lf 7583834161) (lf 720654014831771656) (lf 7583834161) (lf 7583834161)) (node (lf 15101272277) (lf 1044928579018293290) (lf 15101272277) (lf 15101272277)) (lf 16980582645)) (node (node (lf 26939175854093) (lf 7379562404179991855128) (lf 26939175854093) (lf 26939175854093)) (node (lf 17114341567) (lf 90169349013516) (lf 17114341567) (lf 17114341567)) (node (lf 843877) (lf 130855037943876) (lf 843877) (lf 843877)) (lf 1139548161054572732)) (node (node (lf 7969714099905612644488) (lf 8855392013067104190508) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 128106595147913) (lf 1044923084413141012) (lf 128106595147913) (lf 128106595147913)) (lf 16175145191) (lf 3522863)) (node (node (lf 1400875) (lf 129757338665068) (lf 1400875) (lf 1400875)) (node (lf 53331750395977) (lf 1310800) (lf 53331750395977) (lf 53331750395977)) (lf 7584211023) (lf 3178861))))) (node (node (node (node (node (lf 90117) (lf 3375473) (lf 90117) (lf 90117)) (node (lf 1053936882281627786) (lf 950356289404665892) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 62127843418129) (lf 15839002732) (lf 62127843418129) (lf 62127843418129)) (lf 132507192090831)) (node (node (lf 110510650499205) (lf 16913031292) (lf 110510650499205) (lf 110510650499205)) (node (lf 62126769446929) (lf 747685508200841224) (lf 62126769446929) (lf 62126769446929)) (node (lf 16711950553) (lf 127554758180906) (lf 16711950553) (lf 16711950553)) (lf 16980549861)) (node (node (lf 26939175837705) (lf 105564659515436) (lf 26939175837705) (lf 26939175837705)) (node (lf 35738356260913) (lf 8781415867995595816972) (lf 35738356260913) (lf 35738356260913)) (node (lf 106994141370981130044981282) (lf 15570108496) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1720444884832141422)) (node (node (lf 1269787) (lf 8265069192104676802624) (lf 1269787) (lf 1269787)) (node (lf 1044945627757707400) (lf 765702107344224292) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16175145189) (lf 3277107))) (node (node (node (lf 1597579) (lf 3539321) (lf 1597579) (lf 1597579)) (node (lf 59927477755949) (lf 1062965521945559082) (lf 59927477755949) (lf 59927477755949)) (node (lf 102762974726248130400632900) (lf 96768029491236) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 62129856913489)) (node (node (lf 13624254603) (lf 1135039060579942512) (lf 13624254603) (lf 13624254603)) (node (lf 12684927125) (lf 6494019600652427411464) (lf 12684927125) (lf 12684927125)) (node (lf 1810643) (lf 8560172052492199690288) (lf 1810643) (lf 1810643)) (lf 2089207)) (node (node (lf 6493974569610265067656) (lf 136352327729216) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 581699) (lf 103363488743436) (lf 581699) (lf 581699)) (lf 1876069) (lf 3318163)) (node (node (lf 123158188531864) (lf 122606285029384) (lf 123158188531864) (lf 123158188531864)) (node (lf 59928820162573) (lf 11141382182) (lf 59928820162573) (lf 59928820162573)) (lf 16846282987) (lf 3293509))) (node (node (node (lf 10000375941) (lf 10939924496) (lf 10000375941) (lf 10000375941)) (node (lf 130303739076749) (lf 130856849883192) (lf 130303739076749) (lf 130303739076749)) (node (lf 12618104419557378146326) (lf 11006509092) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 132507124990184)) (node (node (lf 95117487743109) (lf 7527172381168909221904) (lf 95117487743109) (lf 95117487743109)) (node (lf 66524816023577) (lf 103363220307976) (lf 66524816023577) (lf 66524816023577)) (node (lf 6510321741) (lf 12616958008) (lf 6510321741) (lf 6510321741)) (lf 136905574121688)) (node (node (lf 10182981044251920580612) (lf 138552156323916) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 125908377247941) (lf 792721504877281294) (lf 125908377247941) (lf 125908377247941)) (lf 15906676933) (lf 3522833)) (node (node (lf 1417381) (lf 950362884863918092) (lf 1417381) (lf 1417381)) (node (lf 1062970472097464460) (lf 1044931881311469616) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 139104396091627) (lf 3375445))) (node (node (node (lf 7305658333200028598407) (lf 13423108168) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7449600039) (lf 15571083368) (lf 7449600039) (lf 7449600039)) (node (lf 1777753) (lf 8707655929791062081578) (lf 1777753) (lf 1777753)) (lf 13724936103172250681444)) (node (node (lf 647183) (lf 109961363914776) (lf 647183) (lf 647183)) (node (lf 16980123837) (lf 846764700271607820) (lf 16980123837) (lf 16980123837)) (node (lf 1585320401323098192) (lf 130854501072956) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 68727329366077)) (node (node (lf 1237127) (lf 139653010145376) (lf 1237127) (lf 1237127)) (node (lf 57729259987013) (lf 1071934784022380558) (lf 57729259987013) (lf 57729259987013)) (lf 1908841) (lf 3195173)) (node (node (lf 15637733513) (lf 14966439950) (lf 15637733513) (lf 15637733513)) (node (lf 8781650092016033906830) (lf 103364831084604) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 9298240007368016167116) (lf 3514795)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506545) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131661) (lf 116009483239460) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192721) (lf 6936741473815424745508) (lf 62128917192721) (lf 62128917192721)) (lf 140203773485263)) (node (node (lf 110511187435657) (lf 918841537910636588) (lf 110511187435657) (lf 110511187435657)) (node (lf 16174686381) (lf 87970057486344) (lf 16174686381) (lf 16174686381)) (node (lf 16711884953) (lf 846773490995888176) (lf 16711884953) (lf 16711884953)) (lf 2023543)) (node (node (lf 10035389090457605750796) (lf 116559775957036) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1441187619047702576) (lf 792710505600253964) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1876163) (lf 16375513168) (lf 1876163) (lf 1876163)) (lf 14093884496544902529086)) (node (node (lf 1269899) (lf 9372081002112122585152) (lf 1269899) (lf 1269899)) (node (lf 5302231115) (lf 90170691551268) (lf 5302231115) (lf 5302231115)) (lf 136905372803273) (lf 3244349))) (node (node (node (lf 1409359877) (lf 3391869) (lf 1409359877) (lf 1409359877)) (node (lf 59926403915789) (lf 14966669354) (lf 59926403915789) (lf 59926403915789)) (node (lf 134704470204565) (lf 846766895268331556) (lf 134704470204565) (lf 134704470204565)) (lf 62129722695729)) (node (node (lf 11476885643) (lf 105562780467216) (lf 11476885643) (lf 11476885643)) (node (lf 12617810068) (lf 8560054936911655288840) (lf 12617810068) (lf 12617810068)) (node (lf 1827019) (lf 1062946276331094064) (lf 1827019) (lf 1827019)) (lf 66528306077753)) (node (node (lf 792721505079378056) (lf 113263120072776) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1613893) (lf 107761535320076) (lf 1613893) (lf 1613893)) (lf 7047258149) (lf 3178761)) (node (node (lf 303139) (lf 1062972116733624328) (lf 303139) (lf 303139)) (node (lf 100344827939109294114947084) (lf 846770199171924010) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 15772246187) (lf 3457353))) (node (node (node (lf 13221666949) (lf 1080971122617221136) (lf 13221666949) (lf 13221666949)) (node (lf 8707709974640019669132) (lf 1062972120223285308) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 2023641) (lf 129753378816036) (lf 2023641) (lf 2023641)) (lf 132506990739632)) (node (node (lf 774698310208405636) (lf 7600977371862391160848) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16845889707) (lf 1062924286098538504) (lf 16845889707) (lf 16845889707)) (node (lf 8389369933) (lf 8707718990081450033212) (lf 8389369933) (lf 8389369933)) (lf 8523833459)) (node (node (lf 14295408787) (lf 131955220676686) (lf 14295408787) (lf 14295408787)) (node (lf 8412634141899923931268) (lf 10738581518) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15369543845) (lf 3375385)) (node (node (lf 11611185285) (lf 1062965519932293132) (lf 11611185285) (lf 11611185285)) (node (lf 12322920481182758551622) (lf 10738073650) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 139104127639725) (lf 3490133))) (node (node (node (lf 9739988966106397196292) (lf 13826023502) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11142328850567661961230) (lf 15973736558) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 5973385241) (lf 846770193803214890) (lf 5973385241) (lf 5973385241)) (lf 139104933028083)) (node (node (lf 927820697673220230) (lf 123155503644696) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 16980091053) (lf 6272631652368769122316) (lf 16980091053) (lf 16980091053)) (node (lf 193520556769360) (lf 129755123646526) (lf 193520556769360) (lf 193520556769360)) (lf 14020088513050138345532)) (node (node (lf 10330573028832560988180) (lf 138555109113976) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 57729259970569) (lf 130851414065166) (lf 57729259970569) (lf 57729259970569)) (lf 13282196226605860044900) (lf 3326245)) (node (node (lf 15637815433) (lf 122606687879206) (lf 15637815433) (lf 15637815433)) (node (lf 44535523155985) (lf 12751994942) (lf 44535523155985) (lf 44535523155985)) (lf 9298226494919463764140) (lf 3309923)))) (node (node (node (node (lf 1335429) (lf 3342709) (lf 1335429) (lf 1335429)) (node (lf 59926403964965) (lf 14161313828) (lf 59926403964965) (lf 59926403964965)) (node (lf 696403) (lf 93469494558756) (lf 696403) (lf 696403)) (lf 1080995317913796814)) (node (node (lf 1138699) (lf 918844288233209928) (lf 1138699) (lf 1138699)) (node (lf 16174817457) (lf 1098966279136378888) (lf 16174817457) (lf 16174817457)) (node (lf 680011) (lf 846773492338098224) (lf 680011) (lf 680011)) (lf 8523800691)) (node (node (lf 97316511015053) (lf 138550008840236) (lf 97316511015053) (lf 97316511015053)) (node (lf 106115691323553) (lf 96766418878476) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892547) (lf 134155988795496) (lf 1892547) (lf 1892547)) (lf 1148555359906676926)) (node (node (lf 157234323734542) (lf 8855446071655795523656) (lf 157234323734542) (lf 157234323734542)) (node (lf 15772278987) (lf 765703206855852070) (lf 15772278987) (lf 15772278987)) (lf 9150666052579048063176) (lf 3408193))) (node (node (node (lf 4630618117) (lf 3539325) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577771) (lf 116010288545840) (lf 130304007577771) (lf 130304007577771)) (node (lf 9002984002601856041108) (lf 8707718976887310499876) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 13577312605488510992432)) (node (node (lf 9887652990688889487364) (lf 116557896908816) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 134153036398740) (lf 7231916385199915925512) (lf 134153036398740) (lf 134153036398740)) (node (lf 2056403) (lf 8707908134668730171440) (lf 2056403) (lf 2056403)) (lf 13872496543863466033208)) (node (node (lf 3422773267) (lf 136352864600136) (lf 3422773267) (lf 3422773267)) (node (lf 97926681115941660810297348) (lf 9395896332) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7852564549) (lf 3326217)) (node (node (lf 1351843) (lf 116009215295500) (lf 1351843) (lf 1351843)) (node (lf 130305886871693) (lf 1062942981286101034) (lf 130305886871693) (lf 130305886871693)) (lf 68727060930637) (lf 3539277))) (node (node (node (lf 1006706695) (lf 13087473688) (lf 1006706695) (lf 1006706695)) (node (lf 7449485355) (lf 14966816828) (lf 7449485355) (lf 7449485355)) (node (lf 1728663) (lf 96768163708966) (lf 1728663) (lf 1728663)) (lf 1126035163149394130)) (node (node (lf 918828891447050372) (lf 8265069165716397735952) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1126004373065121946) (lf 129751499767816) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 14832804045) (lf 1044938474622943292) (lf 14832804045) (lf 14832804045)) (lf 16980599019)) (node (node (lf 14295408773) (lf 123159530176596) (lf 14295408773) (lf 14295408773)) (node (lf 5302198343) (lf 792711605111881742) (lf 5302198343) (lf 5302198343)) (lf 7449927719) (lf 3522841)) (node (node (lf 1368199) (lf 14966423564) (lf 1368199) (lf 1368199)) (node (lf 12322920480632667160590) (lf 104464342564920) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 132507057823917) (lf 3490135))) (node (node (node (lf 9740205143287027277828) (lf 15033983072) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 3288702993) (lf 630578719991365640) (lf 3288702993) (lf 3288702993)) (node (lf 8120901705) (lf 882798990822244394) (lf 8120901705) (lf 8120901705)) (lf 16443662549)) (node (node (lf 113259295359110) (lf 139648178307096) (lf 113259295359110) (lf 113259295359110)) (node (lf 8523358271) (lf 738667310071709708) (lf 8523358271) (lf 8523358271)) (node (lf 1013431976714764448) (lf 8707908145663846449220) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 139104664527037)) (node (node (lf 88520954912905) (lf 8855364991469339918380) (lf 88520954912905) (lf 88520954912905)) (node (lf 99135754527527676485861384) (lf 792721505279934484) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 13282196226605860028488) (lf 3162411)) (node (node (lf 127554490237064) (lf 116011094507580) (lf 127554490237064) (lf 127554490237064)) (node (lf 62128917192783) (lf 129753110380624) (lf 62128917192783) (lf 62128917192783)) (lf 69826572574823) (lf 3228009)))) (node (node (node (node (lf 1335431) (lf 3424633) (lf 1335431) (lf 1335431)) (node (lf 33538393350181) (lf 14966636582) (lf 33538393350181) (lf 33538393350181)) (node (lf 1728659) (lf 792723699739787300) (lf 1728659) (lf 1728659)) (lf 1974385)) (node (node (lf 2885804043) (lf 927853686511222860) (lf 2885804043) (lf 2885804043)) (node (lf 168228701880338) (lf 6936714436824497684488) (lf 168228701880338) (lf 168228701880338)) (node (lf 614427) (lf 103365904662576) (lf 614427) (lf 614427)) (lf 2040055)) (node (node (lf 88520417976457) (lf 113262583201856) (lf 88520417976457) (lf 88520417976457)) (node (lf 106115624304800) (lf 846753701128798220) (lf 106115624304800) (lf 106115624304800)) (lf 1925283) (lf 3195139)) (node (node (lf 123708011454617) (lf 8855446074954330406990) (lf 123708011454617) (lf 123708011454617)) (node (lf 44535388921869) (lf 846768000148668454) (lf 44535388921869) (lf 44535388921869)) (lf 16040960235) (lf 3547567))) (node (node (node (lf 9463472261) (lf 3441023) (lf 9463472261) (lf 9463472261)) (node (lf 97318390243469) (lf 1062972119417978928) (lf 97318390243469) (lf 97318390243469)) (node (lf 729111) (lf 107763145932836) (lf 729111) (lf 729111)) (lf 132507192107241)) (node (node (lf 9887797121270329483268) (lf 138548129792016) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16510337190) (lf 96766150443016) (lf 16510337190) (lf 16510337190)) (node (lf 2056347) (lf 129754184122416) (lf 2056347) (lf 2056347)) (lf 136905708437736)) (node (node (lf 46730922074131) (lf 116561923440716) (lf 46730922074131) (lf 46730922074131)) (node (lf 112713432342661) (lf 130851279847436) (lf 112713432342661) (lf 112713432342661)) (lf 16443580645) (lf 3326221)) (node (node (lf 1315075282931302404) (lf 1004393985764278284) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 130306960629901) (lf 846773497706807344) (lf 130306960629901) (lf 130306960629901)) (lf 68726792429613) (lf 3490127))) (node (node (node (lf 13355786375) (lf 12886237248) (lf 13355786375) (lf 13355786375)) (node (lf 4228210727) (lf 129757338239056) (lf 4228210727) (lf 4228210727)) (node (lf 2023623) (lf 11140726822) (lf 2023623) (lf 2023623)) (lf 68727597867109)) (node (node (lf 5301739535) (lf 8855446040869469945872) (lf 5301739535) (lf 5301739535)) (node (lf 173727132655660) (lf 78074720927756) (lf 173727132655660) (lf 173727132655660)) (node (lf 1843423) (lf 8707908141265799938108) (lf 1843423) (lf 1843423)) (lf 2089211)) (node (node (lf 10268893331) (lf 139652204838996) (lf 10268893331) (lf 10268893331)) (node (lf 15503843527) (lf 103363622961166) (lf 15503843527) (lf 15503843527)) (lf 15638257831) (lf 3473695)) (node (node (lf 11208532105) (lf 122605076365326) (lf 11208532105) (lf 11208532105)) (node (lf 1071978770998051014) (lf 129753110380600) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 139104127590605) (lf 3408225))) (node (node (node (lf 10268778631) (lf 16644333688) (lf 10268778631) (lf 10268778631)) (node (lf 7583703057) (lf 639585919246123016) (lf 7583703057) (lf 7583703057)) (node (lf 14564368585) (lf 1062942977796210730) (lf 14564368585) (lf 14564368585)) (lf 136905641205973)) (node (node (lf 44531361898509) (lf 7527136356769936703512) (lf 44531361898509) (lf 44531361898509)) (node (lf 17114341567) (lf 6494019602851450667020) (lf 17114341567) (lf 17114341567)) (node (lf 942181) (lf 134153572876356) (lf 942181) (lf 942181)) (lf 1139548160517701820)) (node (node (lf 972865490711134356) (lf 7600959383852160712768) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 128107668906181) (lf 1062937482922655764) (lf 128107668906181) (lf 128107668906181)) (lf 16712016103) (lf 3211569)) (node (node (lf 10994736873683535806474) (lf 1728672) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 62127843418185) (lf 1062977066146562152) (lf 62127843418185) (lf 62127843418185)) (lf 8523735147) (lf 3195245))))) (node (node (node (node (node (lf 155653) (lf 3408241) (lf 155653) (lf 155653)) (node (lf 1417261) (lf 1004399484933111844) (lf 1417261) (lf 1417261)) (node (lf 62128917192777) (lf 15973220462) (lf 62128917192777) (lf 62128917192777)) (lf 140203907735783)) (node (node (lf 10268778629) (lf 17046683683) (lf 10268778629) (lf 10268778629)) (node (lf 11216124835161333661712) (lf 765699906710355976) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 15101272217) (lf 129753781469226) (lf 15101272217) (lf 15101272217)) (lf 16980549845)) (node (node (lf 44531361882121) (lf 109962706092076) (lf 44531361882121) (lf 44531361882121)) (node (lf 35738356228145) (lf 93467883945996) (lf 35738356228145) (lf 35738356228145)) (node (lf 1892581) (lf 1071986461069115472) (lf 1892581) (lf 1892581)) (lf 1720444884832141374)) (node (node (lf 221203) (lf 8855365002464456196160) (lf 221203) (lf 221203)) (node (lf 8560262138234951729288) (lf 792723705108496420) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 136904835899593) (lf 3309875))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 59926672416781) (lf 1071979318270083114) (lf 59926672416781) (lf 59926672416781)) (node (lf 102762089264516544363790356) (lf 11006312484) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 62129856913457)) (node (node (lf 10403045515) (lf 1144046259834699888) (lf 10403045515) (lf 10403045515)) (node (lf 16443220133) (lf 6936741458422261956616) (lf 16443220133) (lf 16443220133)) (node (lf 1810635) (lf 8707746005082144538672) (lf 1810635) (lf 1810635)) (lf 2023655)) (node (node (lf 720655664502898824) (lf 138551351017536) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1614019) (lf 104463000387596) (lf 1614019) (lf 1614019)) (lf 7315726437) (lf 3350935)) (node (node (lf 123158188531856) (lf 1004393985495842824) (lf 123158188531856) (lf 123158188531856)) (node (lf 59928551661581) (lf 792727003643379754) (lf 59928551661581) (lf 59928551661581)) (lf 16040943819) (lf 3342661))) (node (node (node (lf 11074117765) (lf 13087408144) (lf 11074117765) (lf 11074117765)) (node (lf 6936768500368374268044) (lf 1826872) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1777875) (lf 8707908128071660404772) (lf 1777875) (lf 1777875)) (lf 1085498367919587504)) (node (node (lf 112709673787525) (lf 8265042144118633463824) (lf 112709673787525) (lf 112709673787525)) (node (lf 171531867463704) (lf 104462731952136) (lf 171531867463704) (lf 171531867463704)) (node (lf 8389402717) (lf 13153894456) (lf 8389402717) (lf 8389402717)) (lf 2056315)) (node (node (lf 1243039678052057092) (lf 139651667968076) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 117111747289221) (lf 87970460336142) (lf 117111747289221) (lf 117111747289221)) (lf 15906676901) (lf 3178773)) (node (node (lf 11611185285) (lf 1004406080392364044) (lf 11611185285) (lf 11611185285)) (node (lf 1062970472097415308) (lf 1062946279820984368) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 132507057873101) (lf 3391829))) (node (node (node (lf 1122313) (lf 13423370312) (lf 1122313) (lf 1122313)) (node (lf 7449403407) (lf 1071986468652433516) (lf 7449403407) (lf 7449403407)) (node (lf 6510288981) (lf 8781442906086034505770) (lf 6510288981) (lf 6510288981)) (lf 13724918087124272316500)) (node (node (lf 113809185431691) (lf 112160387203096) (lf 113809185431691) (lf 113809185431691)) (node (lf 1548461) (lf 87970326118412) (lf 1548461) (lf 1548461)) (node (lf 1585320401323098192) (lf 134153036005436) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 14020088513050675347548)) (node (node (lf 1253401) (lf 136355548954736) (lf 1253401) (lf 1253401)) (node (lf 57729259986953) (lf 9530114062) (lf 57729259986953) (lf 57729259986953)) (lf 66528037642341) (lf 3227941)) (node (node (lf 11879620745) (lf 1004396185324437524) (lf 11879620745) (lf 11879620745)) (node (lf 44535523156041) (lf 1044938478381236284) (lf 44535523156041) (lf 44535523156041)) (lf 9298240007368016167084) (lf 3539297)))) (node (node (node (node (lf 1106053) (lf 3178869) (lf 1106053) (lf 1106053)) (node (lf 59926672416811) (lf 122606553006116) (lf 59926672416811) (lf 59926672416811)) (node (lf 101553901283135817486237712) (lf 765702101975515172) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 140203773452495)) (node (node (lf 13490069641) (lf 1008913530458210348) (lf 13490069641) (lf 13490069641)) (node (lf 106114751766673) (lf 846764700003172360) (lf 106114751766673) (lf 106114751766673)) (node (lf 761931) (lf 11811618864) (lf 761931) (lf 761931)) (lf 8121147507)) (node (node (lf 10035389090457605750792) (lf 123156845821996) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1441187619047669808) (lf 8560081960708442816524) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876131) (lf 8781713156148537688168) (lf 1876131) (lf 1876131)) (lf 140204310388927)) (node (node (lf 4228079639) (lf 8265060189303468556360) (lf 4228079639) (lf 4228079639)) (node (lf 13893214411) (lf 1044925284241702948) (lf 13893214411) (lf 13893214411)) (lf 16712081641) (lf 3277117))) (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (node (lf 59927477723149) (lf 950362887279837232) (lf 59927477723149) (lf 59927477723149)) (node (lf 9003002018649834406084) (lf 8560136017098110894116) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 62129722499121)) (node (node (lf 13624500363) (lf 109960827043856) (lf 13624500363) (lf 13624500363)) (node (lf 16376103076) (lf 8707628889501600137224) (lf 16376103076) (lf 16376103076)) (node (lf 2056415) (lf 1071953475720052784) (lf 2056415) (lf 2056415)) (lf 66527500640313)) (node (node (lf 792721505079361672) (lf 116561655005256) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 46734412161093) (lf 1044912086343876620) (lf 46734412161093) (lf 46734412161093)) (lf 7852630117) (lf 3211529)) (node (node (lf 319523) (lf 1071979315988381704) (lf 319523) (lf 319523)) (node (lf 100344827939109294114897932) (lf 882798996190953514) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 9224444023324234301610) (lf 3391821))) (node (node (node (lf 13221798021) (lf 1134986279256612880) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488437388) (lf 1071979319478042684) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1777815) (lf 130852890460196) (lf 1777815) (lf 1777815)) (lf 7852679219)) (node (node (lf 918813498284261508) (lf 8265060158517142978576) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 104466222497946) (lf 9127460872) (lf 104466222497946) (lf 104466222497946)) (node (lf 15101305045) (lf 104466221613116) (lf 15101305045) (lf 15101305045)) (lf 8523833451)) (node (node (lf 10268876933) (lf 136353267253326) (lf 10268876933) (lf 10268876933)) (node (lf 8412670170696942895236) (lf 8560027918612425900046) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1892455) (lf 3408153)) (node (node (lf 15369347237) (lf 1062972117002059788) (lf 15369347237) (lf 15369347237)) (node (lf 12322785372643846045710) (lf 127554087092274) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 130307900154029) (lf 3539285))) (node (node (node (lf 9740205138888510980100) (lf 14228414548) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11142328850567661928462) (lf 16376389748) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 6510288969) (lf 8560136020396645777450) (lf 6510288969) (lf 6510288969)) (lf 16712114419)) (node (node (lf 927820697673220230) (lf 131951596797976) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1564735) (lf 6493992581253686394892) (lf 1564735) (lf 1564735)) (node (lf 123709890961569) (lf 130854635290686) (lf 123709890961569) (lf 123709890961569)) (lf 14020088509751603462204)) (node (node (lf 10330573028832560988168) (lf 139654620758136) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 57729796874249) (lf 134149948997646) (lf 57729796874249) (lf 57729796874249)) (lf 13282160193960349040712) (lf 3162407)) (node (node (lf 96768164659336) (lf 122606956314666) (lf 96768164659336) (lf 96768164659336)) (node (lf 53331750412361) (lf 1062957274937262148) (lf 53331750412361) (lf 53331750412361)) (lf 9298240007367613317292) (lf 3342691)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (node (lf 33538124898317) (lf 14966620196) (lf 33538124898317) (lf 33538124898317)) (node (lf 1745107) (lf 6936768495413189017636) (lf 1745107) (lf 1745107)) (lf 1144046262788374734)) (node (node (lf 1006739467) (lf 927851487487967304) (lf 1006739467) (lf 1006739467)) (node (lf 16174686353) (lf 10738532360) (lf 16174686353) (lf 16174686353)) (node (lf 1007699) (lf 8560136023695180660784) (lf 1007699) (lf 1007699)) (lf 16712130803)) (node (node (lf 88520417992841) (lf 139649520484396) (lf 88520417992841) (lf 88520417992841)) (node (lf 106115557105825) (lf 9395650572) (lf 106115557105825) (lf 106115557105825)) (node (lf 1892515) (lf 130857722298476) (lf 1892515) (lf 1892515)) (lf 1148553160883421374)) (node (node (lf 157234323701774) (lf 8265069198701746569292) (lf 157234323701774) (lf 157234323701774)) (node (lf 13893197963) (lf 792724804620124198) (lf 13893197963) (lf 13893197963)) (lf 7449976939) (lf 3440961))) (node (node (node (lf 2483200005) (lf 3359103) (lf 2483200005) (lf 2483200005)) (node (lf 95119232770189) (lf 1044951123838697520) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002017000365523092) (lf 104464611000356) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 13577312605488510795824)) (node (node (lf 9887797105876965343236) (lf 123154966773776) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 134153036398740) (lf 792708306576998408) (lf 134153036398740) (lf 134153036398740)) (node (lf 1728667) (lf 8781695110963702595632) (lf 1728667) (lf 1728667)) (lf 13872496543862660726840)) (node (node (lf 10403094675) (lf 138551887888456) (lf 10403094675) (lf 10403094675)) (node (lf 97926681115943859833552900) (lf 8707908114877520871436) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7852564517) (lf 3195149)) (node (node (lf 1368227) (lf 122606285062156) (lf 1368227) (lf 1368227)) (node (lf 130306960629957) (lf 1098971778305130538) (lf 130306960629957) (lf 130306960629957)) (lf 68727060930605) (lf 3359055))) (node (node (node (lf 2617319431) (lf 11544059948) (lf 2617319431) (lf 2617319431)) (node (lf 3288653839) (lf 14966833214) (lf 3288653839) (lf 3288653839)) (node (lf 1827015) (lf 8781496947082539794470) (lf 1827015) (lf 1827015)) (lf 2007157)) (node (node (lf 918828891648401540) (lf 8855364976076177129488) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 137451571331226) (lf 134149546344456) (lf 137451571331226) (lf 137451571331226)) (node (lf 16980353237) (lf 1062952873400860732) (lf 16980353237) (lf 16980353237)) (lf 2072827)) (node (node (lf 954846693886673028) (lf 131955623329876) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 13893181639) (lf 8707655914397899292686) (lf 13893181639) (lf 13893181639)) (lf 16040927463) (lf 3359007)) (node (node (lf 1892519) (lf 1004393985898496014) (lf 1892519) (lf 1892519)) (node (lf 113813078204559) (lf 107762877497400) (lf 113813078204559) (lf 113813078204559)) (lf 139104396091597) (lf 3359067))) (node (node (node (lf 84122371432583) (lf 16107462768) (lf 84122371432583) (lf 84122371432583)) (node (lf 7583703085) (lf 8707493781512778776584) (lf 7583703085) (lf 7583703085)) (node (lf 5973286937) (lf 8560172049193664806954) (lf 5973286937) (lf 5973286937)) (lf 139104933028069)) (node (node (lf 1187857) (lf 7822194189957278826520) (lf 1187857) (lf 1187857)) (node (lf 1040447) (lf 8560027917512914272268) (lf 1040447) (lf 1040447)) (node (lf 123709958095008) (lf 127556503011396) (lf 123709958095008) (lf 123709958095008)) (lf 1139548161054703836)) (node (node (lf 119307817394313) (lf 9371873825534146887724) (lf 119307817394313) (lf 119307817394313)) (node (lf 128106595147973) (lf 846764700808478740) (lf 128106595147973) (lf 128106595147973)) (lf 136905372803303) (lf 3359023)) (node (node (lf 127555161342088) (lf 122608164274236) (lf 127555161342088) (lf 127555161342088)) (node (lf 53331750412305) (lf 130852622024784) (lf 53331750412305) (lf 53331750412305)) (lf 69826572574799) (lf 3309929)))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 26941055082509) (lf 1004399485335765034) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 8560081973902582349860) (lf 1744981) (lf 1744981)) (lf 62129856946281)) (node (node (lf 9597722763) (lf 1008918479804039244) (lf 9597722763) (lf 9597722763)) (node (lf 168232929878050) (lf 7231862342004387381256) (lf 168232929878050) (lf 168232929878050)) (node (lf 1007643) (lf 8707718983484380266544) (lf 1007643) (lf 1007643)) (lf 17114783987)) (node (node (lf 97316510998665) (lf 116561118134336) (lf 97316510998665) (lf 97316510998665)) (node (lf 869299194305052832) (lf 8560136003903971360780) (lf 869299194305052832) (lf 869299194305052832)) (lf 1990851) (lf 3252619)) (node (node (lf 123708011454609) (lf 1004379691844468744) (lf 123708011454609) (lf 123708011454609)) (node (lf 59928820162629) (lf 1044926383753330726) (lf 59928820162629) (lf 59928820162629)) (lf 16846266603) (lf 3178821))) (node (node (node (lf 10000343173) (lf 3473791) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577765) (lf 14161412144) (lf 130304007577765) (lf 130304007577765)) (node (lf 974919) (lf 1044925280483409956) (lf 974919) (lf 974919)) (lf 132507192107185)) (node (node (lf 95117487743115) (lf 139647641436176) (lf 95117487743115) (lf 95117487743115)) (node (lf 16510337174) (lf 9127264264) (lf 16510337174) (lf 16510337174)) (node (lf 9224371956932425629850) (lf 130853695766576) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 136905708437720)) (node (node (lf 46730922074117) (lf 123158993305676) (lf 46730922074117) (lf 46730922074117)) (node (lf 125908377215173) (lf 134149814779916) (lf 125908377215173) (lf 125908377215173)) (lf 15638241477) (lf 3375377)) (node (node (lf 1315106069726666786) (lf 1004396184787566604) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 1062970472097464516) (lf 855780696961564720) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 68726792233005) (lf 3539279))) (node (node (node (lf 10134610055) (lf 12885450816) (lf 10134610055) (lf 10134610055)) (node (lf 2886000655) (lf 130856849883216) (lf 2886000655) (lf 2886000655)) (node (lf 1630359) (lf 6936768498711723900970) (lf 1630359) (lf 1630359)) (lf 68727597867093)) (node (node (lf 5301739535) (lf 9298167898639304491024) (lf 5301739535) (lf 5301739535)) (node (lf 173731159187500) (lf 738678309214519308) (lf 173731159187500) (lf 173731159187500)) (node (lf 1827023) (lf 8781695117560772362300) (lf 1827023) (lf 1827023)) (lf 2056435)) (node (node (lf 10268893319) (lf 131956428636256) (lf 10268893319) (lf 10268893319)) (node (lf 13893165191) (lf 882783597659455502) (lf 13893165191) (lf 13893165191)) (lf 16040911047) (lf 3490079)) (node (node (lf 15637733541) (lf 122605076414478) (lf 15637733541) (lf 15637733541)) (node (lf 999912930287337614) (lf 134151156957240) (lf 999912930287337614) (lf 999912930287337614)) (lf 139104127590573) (lf 3440993))) (node (node (node (lf 110511187370119) (lf 16643981379) (lf 110511187370119) (lf 110511187370119)) (node (lf 35737416605713) (lf 78074452492296) (lf 35737416605713) (lf 35737416605713)) (node (lf 16711885013) (lf 1071950177185169450) (lf 16711885013) (lf 16711885013)) (lf 16712114405)) (node (node (lf 26939175854089) (lf 7822284261949826400280) (lf 26939175854089) (lf 26939175854089)) (node (lf 2089151) (lf 6936741460621285212172) (lf 2089151) (lf 2089151)) (node (lf 876647) (lf 1062977062656868432) (lf 876647) (lf 876647)) (lf 9335178535360133824700)) (node (node (lf 972861642219094152) (lf 8855337980866691924032) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 128106595131529) (lf 10738630676) (lf 128106595131529) (lf 128106595131529)) (lf 15638257865) (lf 3244337)) (node (node (lf 11611234443) (lf 1826976) (lf 11611234443) (lf 11611234443)) (node (lf 44535388905489) (lf 1099005863165591656) (lf 44535388905489) (lf 44535388905489)) (lf 8523735143) (lf 3244397))))) (node (node (node (node (node (lf 90119) (lf 3457393) (lf 90119) (lf 90119)) (node (lf 26941055131685) (lf 950362886474530852) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750363153) (lf 16375873652) (lf 53331750363153) (lf 53331750363153)) (lf 132507192058063)) (node (node (lf 110511187370117) (lf 17046986878) (lf 110511187370117) (lf 110511187370117)) (node (lf 12953460909) (lf 792721504474628104) (lf 12953460909) (lf 12953460909)) (node (lf 16711885001) (lf 130853293113386) (lf 16711885001) (lf 16711885001)) (lf 16443547861)) (node (node (lf 44533509398541) (lf 112161729380396) (lf 44533509398541) (lf 44533509398541)) (node (lf 35738222010417) (lf 6936768482219049484300) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925349) (lf 15838576720) (lf 1925349) (lf 1925349)) (lf 1720444884832075838)) (node (node (lf 221195) (lf 8265096213702441074752) (lf 221195) (lf 221195)) (node (lf 1044953874296258696) (lf 846766900637040676) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 16712016101) (lf 3178809))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538124849165) (lf 1099000916034355242) (lf 33538124849165) (lf 33538124849165)) (node (lf 102762974726248130400632852) (lf 7010609514903689986084) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 62129856716849)) (node (node (lf 11476787339) (lf 83572547584016) (lf 11476787339) (lf 11476787339)) (node (lf 16443220117) (lf 7231889363602151653384) (lf 16443220117) (lf 16443220117)) (node (lf 2056413) (lf 107763951239216) (lf 2056413) (lf 2056413)) (lf 2039929)) (node (node (lf 792713258540826760) (lf 139650862661696) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1630403) (lf 882782498147827724) (lf 1630403) (lf 1630403)) (lf 7852597349) (lf 3514795)) (node (node (lf 1008911880453030032) (lf 1004396184519131144) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 100344827939109294114947140) (lf 93469226188842) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16040943787) (lf 3408201))) (node (node (node (lf 13221601413) (lf 878307490117713936) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488486564) (lf 116011093852220) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1827033) (lf 8781695104366632828964) (lf 1827033) (lf 1827033)) (lf 132507124990128)) (node (node (lf 112711552868493) (lf 8855337954478412857360) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819341483) (lf 8707745983091911983112) (lf 12819341483) (lf 12819341483)) (node (lf 6241820749) (lf 655416) (lf 6241820749) (lf 6241820749)) (lf 8523849851)) (node (node (lf 10268876947) (lf 116562057658446) (lf 10268876947) (lf 10268876947)) (node (lf 8412670172896167502018) (lf 1062937482520002574) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16443547845) (lf 3293461)) (node (node (lf 1351813) (lf 116007872626700) (lf 1351813) (lf 1351813)) (node (lf 1695823) (lf 1071953479075741744) (lf 1695823) (lf 1695823)) (lf 132507057873069) (lf 3424597))) (node (node (node (lf 40133852209157) (lf 13691543628) (lf 40133852209157) (lf 40133852209157)) (node (lf 11142328850567661961254) (lf 1099008066416705644) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 5973385289) (lf 96768432144426) (lf 5973385289) (lf 5973385289)) (lf 13724936101522781798484)) (node (node (lf 113809185431687) (lf 113259898847256) (lf 113809185431687) (lf 113809185431687)) (node (lf 2072765) (lf 1062937482385784844) (lf 2072765) (lf 2072765)) (node (lf 193520556802136) (lf 107764890763326) (lf 193520556802136) (lf 193520556802136)) (lf 14020088513050675347516)) (node (node (lf 31337759285257) (lf 138554572243056) (lf 31337759285257) (lf 31337759285257)) (node (lf 57729796874309) (lf 8781713106670514438158) (lf 57729796874309) (lf 57729796874309)) (lf 66527500738633) (lf 3260709)) (node (node (lf 15637815461) (lf 1062972117538930708) (lf 15637815461) (lf 15637815461)) (node (lf 53331750412365) (lf 1062952876890751036) (lf 53331750412365) (lf 53331750412365)) (lf 8855504637150434525356) (lf 3228003)))) (node (node (node (node (lf 1138821) (lf 3195253) (lf 1138821) (lf 1138821)) (node (lf 33538124898341) (lf 1062965521542905892) (lf 33538124898341) (lf 33538124898341)) (node (lf 101553901350691461298454544) (lf 8560054952304818077732) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 9372026984762366017742)) (node (node (lf 13490135177) (lf 1080971125838446656) (lf 13490135177) (lf 13490135177)) (node (lf 132503030833297) (lf 1044923083607834632) (lf 132503030833297) (lf 132503030833297)) (node (lf 1007709) (lf 7010609521500759752752) (lf 1007709) (lf 1007709)) (lf 8523817079)) (node (node (lf 79724190736521) (lf 131952938975276) (lf 79724190736521) (lf 79724190736521)) (node (lf 1441187618913452080) (lf 8707655913298387664908) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1925351) (lf 129757942218856) (lf 1925351) (lf 1925351)) (lf 1148555360443678942)) (node (node (lf 157231907782670) (lf 8855355999663247949896) (lf 157231907782670) (lf 157231907782670)) (node (lf 15772262603) (lf 1062939682751217700) (lf 15772262603) (lf 15772262603)) (lf 16175145161) (lf 3350935))) (node (node (node (lf 4630585349) (lf 3441021) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292645) (lf 1004406082808283184) (lf 97318390292645) (lf 97318390292645)) (node (lf 8117540287063797563540) (lf 8707709969688055742500) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 62129454063665)) (node (node (lf 1155085) (lf 112159850332176) (lf 1155085) (lf 1155085)) (node (lf 16376103060) (lf 93467615510536) (lf 16376103060) (lf 16376103060)) (node (lf 1826971) (lf 1098975073886928944) (lf 1826971) (lf 1826971)) (lf 13872496543863466164312)) (node (node (lf 3422724115) (lf 123158724870216) (lf 3422724115) (lf 3422724115)) (node (lf 55531042054213) (lf 1062926485121794060) (lf 55531042054213) (lf 55531042054213)) (lf 7315693637) (lf 3227913)) (node (node (lf 352291) (lf 14966390792) (lf 352291) (lf 352291)) (node (lf 130305886871749) (lf 93469226434602) (lf 130305886871749) (lf 130305886871749)) (lf 1941613) (lf 3457357))) (node (node (node (lf 7231862348606289805445) (lf 1135014318145765392) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288686631) (lf 12617146428) (lf 3288686631) (lf 3288686631)) (node (lf 1728711) (lf 134151425392676) (lf 1728711) (lf 1728711)) (lf 8255332403)) (node (node (lf 7527046280383705464964) (lf 8855355968876922372112) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 137451705696426) (lf 8707908112678497615880) (lf 137451705696426) (lf 137451705696426)) (node (lf 15101305037) (lf 8707746011679214305340) (lf 15101305037) (lf 15101305037)) (lf 17114833147)) (node (node (lf 117108257235077) (lf 138552290541646) (lf 117108257235077) (lf 117108257235077)) (node (lf 8412670172895966150788) (lf 93468018163726) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7449944167) (lf 3424537)) (node (node (lf 1368103) (lf 1071979316256817164) (lf 1368103) (lf 1368103)) (node (lf 12322920481182758551566) (lf 1310770) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 139104396091621) (lf 3359063))) (node (node (node (lf 9740205143286557491204) (lf 14228676692) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1450033) (lf 6493884492663606050824) (lf 1450033) (lf 1450033)) (node (lf 8120967257) (lf 8707709972986590625834) (lf 8120967257) (lf 8120967257)) (lf 139104664576213)) (node (node (lf 113259362508938) (lf 136349643374616) (lf 113259362508938) (lf 113259362508938)) (node (lf 532543) (lf 6936714439023520940044) (lf 532543) (lf 532543)) (node (lf 123709958095064) (lf 1062957271447371844) (lf 123709958095064) (lf 123709958095064)) (lf 139105067245805)) (node (node (lf 88520954929301) (lf 139654889193596) (lf 88520954929301) (lf 88520954929301)) (node (lf 99135754527527676485877828) (lf 747685509006147604) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 13282196222757368004680) (lf 3227943)) (node (node (lf 127555161342116) (lf 116010289201200) (lf 127555161342116) (lf 127555161342116)) (node (lf 62127843434569) (lf 13154648132) (lf 62127843434569) (lf 62127843434569)) (lf 1957999) (lf 3178857)))) (node (node (node (node (lf 1138823) (lf 3375481) (lf 1138823) (lf 1138823)) (node (lf 59927477723179) (lf 1004396186532397094) (lf 59927477723179) (lf 59927477723179)) (node (lf 1728707) (lf 7010555471708161441828) (lf 1728707) (lf 1728707)) (lf 1144046262788341966)) (node (node (lf 1812045835) (lf 1135017070347386952) (lf 1812045835) (lf 1812045835)) (node (lf 132504104607889) (lf 6272631650169745866760) (lf 132504104607889) (lf 132504104607889)) (node (lf 679963) (lf 8707709976285125509168) (lf 679963) (lf 679963)) (lf 17114800375)) (node (node (lf 97316511015049) (lf 109964048269376) (lf 97316511015049) (lf 97316511015049)) (node (lf 869299194305052832) (lf 9395699724) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1990891) (lf 134156257230956) (lf 1990891) (lf 1990891)) (lf 3162371)) (node (node (lf 106113677861009) (lf 8855365009061525962828) (lf 106113677861009) (lf 106113677861009)) (node (lf 8634004080183119200394) (lf 91270202933286) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7315742763) (lf 3506497))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (node (lf 130303739125925) (lf 1044957720908464176) (lf 130303739125925) (lf 130303739125925)) (node (lf 729159) (lf 882795692287361060) (lf 729159) (lf 729159)) (lf 13577312605488242360368)) (node (node (lf 9887797121270329483274) (lf 131951059927056) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 16577454247) (lf 8560081958509419560968) (lf 16577454247) (lf 16577454247)) (node (lf 2056395) (lf 127555160834096) (lf 2056395) (lf 2056395)) (lf 13872496542763149099064)) (node (node (lf 945840594210685075) (lf 139651399532616) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 117111747322053) (lf 127552744914956) (lf 117111747322053) (lf 117111747322053)) (lf 6778560549) (lf 3244301)) (node (node (lf 1400995) (lf 950349690724188172) (lf 1400995) (lf 1400995)) (node (lf 121509793800333) (lf 11409817642) (lf 121509793800333) (lf 121509793800333)) (lf 62129722466349) (lf 3440975))) (node (node (node (lf 4764852231) (lf 13087637548) (lf 4764852231) (lf 4764852231)) (node (lf 7449485351) (lf 1062972120760156228) (lf 7449485351) (lf 7449485351)) (node (lf 2023647) (lf 103365233573926) (lf 2023647) (lf 2023647)) (lf 68727597867123)) (node (node (lf 1171471) (lf 9150512881256066826256) (lf 1171471) (lf 1171471)) (node (lf 1548349) (lf 720654015100207116) (lf 1548349) (lf 1548349)) (node (lf 16980353229) (lf 1071960072789819452) (lf 16980353229) (lf 16980353229)) (lf 17114816755)) (node (node (lf 1237015) (lf 136353669906516) (lf 1237015) (lf 1237015)) (node (lf 15503794375) (lf 8781442890692871716878) (lf 15503794375) (lf 15503794375)) (lf 16577798375) (lf 3408159)) (node (node (lf 15503515783) (lf 1004396184921784334) (lf 15503515783) (lf 15503515783)) (node (lf 131405532717199) (lf 10738073656) (lf 131405532717199) (lf 131405532717199)) (lf 139104396091565) (lf 3318163))) (node (node (node (lf 9731907719) (lf 16107724912) (lf 9731907719) (lf 9731907719)) (node (lf 4362477585) (lf 76974940848136) (lf 4362477585) (lf 4362477585)) (node (lf 8120901657) (lf 107763548586026) (lf 8120901657) (lf 8120901657)) (lf 139104933028053)) (node (node (lf 9346855575561) (lf 8264916047727113371672) (lf 9346855575561) (lf 9346855575561)) (node (lf 1581247) (lf 8707601870102859120652) (lf 1581247) (lf 1581247)) (node (lf 123709958062240) (lf 129755526299716) (lf 123709958062240) (lf 123709958062240)) (lf 1139548161054703804)) (node (node (lf 720660063086346376) (lf 8265096202707324796972) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 110514274869385) (lf 87970862989332) (lf 110514274869385) (lf 110514274869385)) (lf 132506789404873) (lf 3457327)) (node (node (lf 127555161325704) (lf 129756533358700) (lf 127555161325704) (lf 127555161325704)) (node (lf 62127843434513) (lf 134151156957264) (lf 62127843434513) (lf 62127843434513)) (lf 8523751535) (lf 3342697)))) (node (node (node (node (lf 1204363) (lf 3473785) (lf 1204363) (lf 1204363)) (node (lf 59926672416805) (lf 1004406082405629994) (lf 59926672416805) (lf 59926672416805)) (node (lf 51132995510293) (lf 8707655926492527198244) (lf 51132995510293) (lf 51132995510293)) (lf 62129856946257)) (node (node (lf 10403029131) (lf 1135019269370642508) (lf 10403029131) (lf 10403029131)) (node (lf 1378164161560985618) (lf 8560027915313891016712) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 12765696388744587329562) (lf 104465416306736) (lf 12765696388744587329562) (lf 12765696388744587329562)) (lf 2023667)) (node (node (lf 97317584773261) (lf 123158187999296) (lf 97317584773261) (lf 97317584773261)) (node (lf 106115489988768) (lf 8707709956493916209164) (lf 106115489988768) (lf 106115489988768)) (lf 1990819) (lf 3285391)) (node (node (lf 105563922038928) (lf 639585919447449608) (lf 105563922038928) (lf 105563922038928)) (node (lf 44535388872717) (lf 1062940782262845478) (lf 44535388872717) (lf 44535388872717)) (lf 15906726091) (lf 3195205))) (node (node (node (lf 11074084997) (lf 3506559) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577741) (lf 14966718512) (lf 130304007577741) (lf 130304007577741)) (node (lf 581655) (lf 1062939679261327396) (lf 581655) (lf 581655)) (lf 132507192074417)) (node (node (lf 112709673787531) (lf 7600833256674315042832) (lf 112709673787531) (lf 112709673787531)) (node (lf 16510140566) (lf 7231970428395444469768) (lf 16510140566) (lf 16510140566)) (node (lf 1810525) (lf 134152230699056) (lf 1810525) (lf 1810525)) (lf 1121531563521933528)) (node (node (lf 1243006692703223812) (lf 131955086458956) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 117111478853765) (lf 747685508603494414) (lf 117111478853765) (lf 117111478853765)) (lf 15638241445) (lf 3440913)) (node (node (lf 10773348923200854310916) (lf 950356287794053132) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 990904631520952460) (lf 882802294725836848) (lf 990904631520952460) (lf 990904631520952460)) (lf 110016824881924623630630988) (lf 3211601))) (node (node (node (lf 11208351879) (lf 13087801408) (lf 11208351879) (lf 11208351879)) (node (lf 7449436199) (lf 1826896) (lf 7449436199) (lf 7449436199)) (node (lf 2023575) (lf 792726998274670634) (lf 2023575) (lf 2023575)) (lf 66528306045013)) (node (node (lf 122891) (lf 94568200896536) (lf 122891) (lf 122891)) (node (lf 1581245) (lf 765699906978791436) (lf 1581245) (lf 1581245)) (node (lf 2089183) (lf 127555966140476) (lf 2089183) (lf 2089183)) (lf 2056427)) (node (node (lf 1253527) (lf 136354475212896) (lf 1253527) (lf 1253527)) (node (lf 15503777927) (lf 1044913185855504398) (lf 15503777927) (lf 15503777927)) (lf 16040911015) (lf 3522847)) (node (node (lf 11879637129) (lf 1004406080526581774) (lf 11879637129) (lf 11879637129)) (node (lf 1071978770998050958) (lf 1310776) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 130307497500845) (lf 3473761))) (node (node (node (lf 13490004103) (lf 16644595832) (lf 13490004103) (lf 13490004103)) (node (lf 62126769446957) (lf 720657313366704136) (lf 62126769446957) (lf 62126769446957)) (node (lf 14564368537) (lf 11409162282) (lf 14564368537) (lf 14564368537)) (lf 16712114389)) (node (node (lf 44531361898505) (lf 9371810764144247308312) (lf 44531361898505) (lf 44531361898505)) (node (lf 1581121) (lf 765688907835981836) (lf 1581121) (lf 1581121)) (node (lf 942183) (lf 1071984262045827152) (lf 942183) (lf 942183)) (lf 1139544861982818492)) (node (node (lf 972865490711134344) (lf 7822338327135587500096) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1044953874296258756) (lf 103364025614356) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 136905372803301) (lf 3309873)) (node (node (lf 15772000427) (lf 950352990869733412) (lf 15772000427) (lf 15772000427)) (node (lf 62128917192781) (lf 15570567272) (lf 62128917192781) (lf 62128917192781)) (lf 8523735119) (lf 3342701))))))
set_option maxRecDepth 524288 in
private def p30287 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a0669181909cab1a8c72a4e7f82be11fc0bd4e5589be395273ec2f71cf70b7c18d4e79894e12a41684e77882619742134e7585fa36aa739c1911b83370418644f389b612142794e719b7e0c2a737c08b1a8513d626d84f48f8b109c3e287cb105a1f8c40c8839106239b635787030c3a1b92735c573103139a614b831e9ccf1a3c6ef4e6588de374e2628dd29cc7104c19684229cc320643594e5f9bfa205a3e7c8370f9e110a72ec69d0d42148272dc4db090213ba3ccc79b0f31396641e87b990121ee272bc5d50785395636787109ca701a40b64e518d0a135437c4e4f8e0a37fc273443182a210c2726c2f51bd9138e236840509c5392e20c84bc9c9310f41b84e2d85c638b2709c5c30da61bd23f0c4d508611d563c88797106e1f8c3aa87e11c260642723c5f70c6d391613c8bb89c87051c0134da3882a368a720cdf102b238fe3f281910ebf1e6c3af4e3d899e13c271dc4831b9538e636a8e309c6f122c6e5474f903a1d3a71ac6990d2a14826e1cdc3032138ce416882b0dd538c617386f89c5f1344716c6d50df138ae3c88797106e1f8c3aa87e1032238a624884e69b7f36fc41a4e0b8c120f6a36cce0b0ea91b5e36c86d70a41381600f80d28ebb1d74702830a9c4b10547124e2786a21182712c4d30861388e20a8430885b0cdc2164e218a7217925e9cbd3060e2ef270fc415085938763f187e09c37166c31d8da69a4f349c0b54e1989a21be270bc2770615385606c81949c2710ec2734e118cda19f4290467584f20c32302c69709be19ac33a86cf0c09383e336867d0c01181638786018c0218142904e0d891605ea705c8370fb1382627387d9106e1d5441a8dda9c0f122c6e8474d88d6104c3a64e058fc61e5a701c4870b161b026eecddd0f89380617b831a9bff1f646fec837106937ee2c5864a9bf3057c15e4df78daa37d626b85d50df537ce3ec8d1c9be311c42734def8e0a20d441b8791061137b62fb87069bd70bcc6f4c4c51b76377c4158439105a1f6c2734dd789b6375a6f3c355070d3796416882a9bc70dcc3d3c7c5105a1e9a3e3c81d0f8d37862098465084e350468e4ddf8d8e36ec382882b1bbb20b441c474d884e05ac3e2882d0e99376e69c81909bb31b6c34b84df05f21c426ebc4831b9137562aa870e9ba71ba42738d3f9a7e20aa6e8c15f02f5373e33586750a4137363f1875c9b971a6c35e4dc989a213ca6e3c45f0d7937163f087e31041370e1848dc18eaa36fe41b87909b7b057c35182bc9b771b1c3744db984f22f222f6c4db0bd936de33f847d0d7906fe01c81be9b6b134c19b842e9b670b0c23b816c9b630e546984daf8142359a6d6c5a70c2136ae36d86a30e211d463f187509b5302840654da78a72179a6bfc11301951ffe3ff87628de71bcc2a085ea81ab157c30840d181a2003c06a476585b635fc3b24d558b36092a400c449089635523c6c8010f1936962aa86109b4713342184da18d36367e24385910d7d367605382029b3712f468d83b101a5366600680e88f471f5c3d14d9787660eec25e4d9586ae0e1a6c9c359004d364604c80b886670c8421083329b1f06ac29a81bc9027186c2f1472588f611822d2c04b0b491b0e39288128d771aec22586c28fe720543f94d8d8b3617926c5c18b0312009a39ac8270e69362626b86f89b0f145c30847178e2e002a6c2c18905a1360e0d6829c8e371c6c0054d818a8a17926bfc8150f150d3e19283b9069d0cd6190853308420cd26bec47b086135ee1da83af09791e063a28753904a1e02394c7290ea5204625b83c28dff1c8c40846f78dee129c37f4719864a0d3a14fc12f0c9a06c43ce87190f020a7a3ffc8270ef51dbe39287fe8edb20943b6471d8e3a1dba3f6c5030e4a1fb26bcc5e31aef16742cf84bc9aeb166c3084d738b42080a6b8c12f05351e0e37985e48e3f1c7c3c147878f0220943c34773864a01342a5834a8e8f0c94026854b06991c8e3918746878b20943b9438983620e24004829e87830f1425283c09adf12241c347398fae1ce26b6c7370f4320543d04d6b8ffa35a640a87648fcf1c743f385029acf169c10145ed899a11e427845e98bd2141c2f64d658e7a358e41b875481e315542c940ef81de005c0784d61998e33641808ce899f72b541b58cfa9abf164c0f3853904952b5655e86ab15a9357629086070bcd356e2af8d598b3618626abc30d103620743ca4d5589b61c3c25b83da8f5720243d54d5389b612042784d5189b6105423c84609a6b136c69a4d4f819a133c0d24d3389ba34ca6a6c0a10462032a6a5c5a70c2516a62d482029a930b546a3c6df0dba14821c4c55103a10e0e1c4844907051696192842b0a8e0d3a2d1c5a50b4612f26a2c48902f9350e244817e9a831f6c2b9c82d0f8915c62b984f90ae134fe41687da8f770e541f147278e4e1eea69ec48109b634c425284ee9a7705440be4d3988821c1269bc4dd06aa34d61c683dc9a670d541f04d3186aa136c1ee4d2f8db61c4a696c4db099e13ba695c6d50df9185e1c683bc8c2b185c28786149a5311dc0ac82c3032a05b4693c755106e1d2a692c48b02fd348e38281818eba1f8c41f4177830211340bb42cf8f3e209c3df42cd859e12ec1664d218a76164a68fc5c90bb614822e5c5cb0bba148268ec4650982139a68dc09f014612f268cc1ab037d) (ReplayFast.packedGroup 6 0x3d7441e4fbd879639643814fbb8e9e3c1a7dcc09d019d3ede2c686ba9f6b0d4c06d8f070f520dc27d9c3ab1f6312643724faf83aa1a942b04fad808202427d5c5910b0e0d2a7d4c6d50de93e9e76e84bc9d8b19547624fa58d8e1c0a7d1c4410d653e8625b83c31f3f0ef47cec04706993e6e02180ca9f331a7c3294f9789321c0a7cac33f07013e4e2908f918726180c1ed47d78b2a14942b685c10fae1fc27aec7b9079d1f4e34786c708861f4c41d882f10423d727c7c5630c893e367b48cf09f171b1c7c4c68f0e05348e06c82f51a4606527c3c03d01213e16195837e9f0700ec1df4f818a221a223d3c3730f4e108a7bfc0a71acd3c1e3ac87b71e0d3df672e870e9ef71a3c3824f798bfe1c227bbc5a307ae0e5a7bac35507b93dce7538edd0df13dc61968f569edf0e441df4f6d8d1e393a7b5c35307993da602083489c9319742b48e489ecf09ec0864f658a8217927b1c38f09793d8614a808d0b1e04b40958383008e3d7e04e80d28ff7058c3fd4f5d8e061abc37285ef0ac616bc3224f5b9b9a06527acc48309dd3d5e260865d1a3a35066a084229eab023424385911bcd3d4e3d787c89ea30f4472c87069e9f10942b987db09c93bae263832d1dd61092405c3cb0c621c9e393880a9e9b1a3c7a5c6c70e093d262d986349e8f151c1a54f45871a0f6a7a1c4d109e93986235865d0992109c3a68573088239827a0c48309ed1ffe68c87ff05093cfe1c583cc9e7b14ac68c4f3b898219742728d41084d3ce62d186129e6f1a1470f4f358b5e1bda799c00b0fa13cc63b982b09e5f17dc3844f2d8b1e0e0a795c0a101a53c9e79386ae9e53133423c84ee9e471f547918f250656195421a47178e2e1d12793c43d06dd3c962b486b69e471ea43ea856906de10f435a4f218d9e1c3a78fc38b0795054e70f8e2302a60d2a78ec45b0d813c6e025834a9bc3120c6964d719bfa39326aec4e1034534ee2c88382906f1b1c726482d8a7a0d1a413c1c9038e1c62412c7690e7202ea38dc35301c63c1a09dc02b027601b438d872c903b162c40dc35506fd205601e8041085d203e1a18e1e90130d541c047fb82c2009a3fbc59b1ab91fae2608de0837f14dc0df47e3836235c2150c47f1a750a760d8829c853706c415041fb83620a6a0d7c1af03f50cc61908330837b06ac0de44278826109a211c413084507060d581c0837706ac0dd47d38fc61f4a397c8150e5d1c6e413871a8fd3209c407479f904e1e7a3b1c8270ec51f5e41387fa8f5f20243d7474190121d02221c81d08851f5640e881a8f5b20b43d6449f906e127a3bac8370ee91e3e3c787f68f4b1e3c3d247318fae1cc238bc8250e2d140e3f485028fa31fac281449f8faa127a221c7d108851f4e3e984429e3315440e8c1ad03a110b623d84d30859375626f8dd49e2f122c76a4f15833a13d219ac037066936760db8d9c9b5f06dc6d74f138abe352a2d4c1b70b5134be26f8d2e8f7713743dd4347864a0d1a1a6c3250699194e20c8652826f106c09b44f189b613c221ac415086910be20a842e88671054219439786520e5a1a4c32506910d2e192834a87bb13741ee4203836e080a1efc4dd07bd0f6e26e83da87c313741f043e389ba0f8a387c4df0e1d1c4e26f87129e23057c692471189be1c4238ac4df0e293c3e2408e3c9cab0bec72a4f0d890234b2785c3ff1e1316cc6834f07831e3c1624d83cc9e070e341e14f01890e3bfe2c586b89dfb397c3594dd58d42375277dc5c31cb93be626e835508c138f626d8e3c9def057c6a248318b16121c76a47b190621f8c3d8479b8f3620c277ac6550d753bce2028bf89de30bb434d8df89ddf1a6c35f4eed82be05f2775c7a706dd0aee15d86e89dd30e3426783bc9dcf206435744f789b613da772c1511cfd3b8e0ac81909dc336fc1864edf8f220c2a76ec6d30da214823d4c81d0f513b6e2e785c30a413b662688e5a9daf1ad440b8835906e20d43824dc989b63722704ce09087610e47404ed58d361b02218c47f08613b4e0628026884b104c2124ed189a213be26d84ee9d9f0d4c1b847e188fa1f82766c48b1b9719e46e547218d2e1af2005c00b0fae1c826dec2fd1b7910c634284309d970b340c58d67836e359a764c15902d53b1e0c5839109793b162098139084d3b0e1738df49d83057c2304ebf81163af60af8d429c170d5470547cb88ba05e23cdc7e30f951d0e3cd87428f6b20dc3da4ebb8daa0b9c1684eb98076032a759c68f1d6535ce0db8d729d6f134475ac6d50cf238c2759c5f70c6e1c24758cdfd10053abe3a787948fc310543f0442d882a10b26dac4151b693ab63f28eab8f320c3a403c809100d371e2268dc69d53135c2ea86f49d4f1a642ba86b89afb105426a86851af91f8633b87e09d4b09945ac4431882a13542184ea389ae1bea3bcc79b0ef13a861368e9f907a1dde40487769d3b10542184e9b8d1e1b1c1788dee90571acc15dc2bb10553a666f287929d2f39ac3594e9589a23a4e26d848509dd3a4632a86f89b570bec26f8daa9d1f052c15786730d0e14820a5c1530296009a746c45d08b60af2745c4d50df93a261c684bc9ceb137c73a4e878cde1482727c4c50d8e393a742c49d0e091f1626487c49d070bdc26d8daa857720b440c42b98572117c15d47c58d8e1a3c20984690cba1f12724ce490d5d)) (q (ReplayFast.packedGroup 6 0x31c286cd0cd042a083c57c50cda19a30c286bd0d71856084458d50d7842a083c57950d598d62bfc1138c0ca1a72ba41138b90a18f434c8638afd04262bba863c219218d434e58f8c2f042231ba868d0d1042a089c60850d19602083c57b50cf84323352665c11307b93276007801f02a9323e05280e89867008c00a80d2984f072434182ac982f305c6478c330446309a647c21b043e332a60bcc17193a08a464750cd9646084463850cb83363722864cc2b1636087464950c78456302a862cae9180608645db50c380f6009a860c46f09cd1a0626a85cf0d021bd285fc3cf091a139285ec58f1bcd42ee26184e4a173130c1ff84e4a16f011c85ac09d019942ce05080cca16306d40d981f0a15f0124026842ea15b141c309471781c606520a2c02b1dc6065424b8187030a014c221814506461c5a855c18b040542a60db82cc89271d6c3dc875901b60d4c22184930799429e23b816aa14b12641e550a3894e12a41694e5f8d66397c38150a1872a009a6dac47b1b69427e23d8386a13b080c2d385a10c8d426e543836b177d42660218047085d425e2b48d10a12b020403b802681db027407650938c121922848c08d0255423e2b6878f0ed50e16226845d070942361ae80e707b93cb60468f2ca01b4034198508b8ada01b4844c7310fe9421e050908580760332841c38b079d42062eb86faa0ff17d4384507d81b209ec085507b89020e1a83cc4cf09e941de28b85e69ea7131c1968f52a0eb35a439b50738b7a1baa838c5d7049941ae835907320e231741138afaa0e7081c10e821b15f941c61078211160d41ae8358c1515da0854604506ba0d62bac1108c0aa0df081c10f821b18dd41b61078213192d41ae105820915dd41a62b48eb2a0cf175c1234d2782b2349c771506580961c62831c48f09cd41862ac855708c140ce29d9032a0bf083c10d8c66a08b41142724e978d1e3a5a212c32d08491e6e3cd8dba9dfb1b1c77e8704a0bb11dc3ea874f0d6a11040b5505b85a216a41665059847235ca82bc287049941560ff85209d2f11a432e84c91d2d1fb63f6876aa0a7102c2744ebd811e3af2828c4830d363fb2827c6bb08b619f41c38f259e4a0dfa826c6830ded412e17190349f433b6426885d51f4237d2824c5d50c2d411e17b82df1cf1411641a87d8a087135c2ea83bca0831974359503f890e162c1bf503d83420a5c18c4f358caa3cd281dc7c3084940e602280ca9c8f09ec7235037814e009a81ac2f7063140ce29c86f69e13409c6e54d818b4236024bbc2f705be0a4418c42fb92060bec4bb819d11be243c4858f092063134481384ee9e1305644548913206224447418f09122940c648984c908d6120c69689070d36380c35e86c1120a19542b18069065a0ff43d3502f894a13ba816c0a10405409632086ba9c2b056470a4f2580821c624bbc2fb1206243c0d0829705ee0b7c18c48f58a921a2240fc29306311d4617a8e14883f130427243738c120f6a17dc90305f6067445488df1216056423588f509a23adc4888ed9120a102403485691caa24543478e2d0caa1abc40f88210f561d441b98169083e409c4bb48f592060bec46f890b033a22a448988f512223c9474189149e4b0564784c6c71c931a3c69148f592261324241869b0d7a1b0432a856312ee23d4482497788d6102403487a7065a34b448348f59226186c78685e9120e100c78442fb921a240c17d897711ea242c48284c1080a13943ec8e5520490bee17d890c8e4309ec06c810c85f70bec813890285f725dc47a88df1216244c4828d1d080a1f743ea82fb0cba3cec72481671e490bee489890b1a3a1f646fe885710aa240c48882fb106e245217dc69b0e420bec36087110e2a19f42aa86d6a0571b5c38750298b5602b41014977920625dc813c44d08960bdc15e4977921a240c4bb8e55121634743ec90259ac6245446f82f71d76060c17a8ee2a0471a3c35950218afa1624290501f8a8240762cd852092ef242c4bb8912a0371f443d18330a0331b6c16850179bfa20da736c6c70d1e39b280acd6d06613f1606d8fc5079d404e2c886c0a023036c0c7497791ea240c4868d1d0fb60d8480989110cba404448a86a312ed404e4818d1d0fb60d8434d86bd0caa404448a897785f61c443628976a0231b1c4bbcde50ae6132421184270dd21b9401b82db0b6616c43c587a1066123de2d9890691eb23dc47a847112ed23de235846511ed403e68c900d8f4a1daa805c5430695402624284f69ea7108c7a983ac9cd7108c73586aea00f110c41d500581b2064a801c151085d40062a383469fff163c1c34ffd9c3a139a7fdc5d50b9e0d2a7fcc09d01953fde22d83869f630d541ed43a78b663ec41d34efb8b9e3bea7fac6950ca5117e023834882f7117c0bd4ff389720f0a7f8c0470a8e0d327f7c48b1fdb16343604f4f898211941fc832d1e9d3fae07380269fd30d342a183c29fcf135c7d44fe585ce1bf27f1c7ef0ad53f8608883dc9fbf02240bb4fdd8d9e3f6e34b870e9fb3392409c806502ed3f5e044817e9fab112422e817c9fa702240d24fd182be3f327e7c5870a4139263d487d51c913f36245817c9f97117c0bf4fc98f721f7a7e3c15f02fd3bde0478ef69f8b126c0c74fc38b36179a7e0c48109ed378e19684c71bc6109274bce97084d3efe023834a9ebb) (ReplayFast.packedGroup 6 0xbfc26d89cf133a27f24e7c24105fe136c4e782c713fa28fc51581a5022209444f149c1861a36fc38449bd8026034a4d8c2ff134d26be5258a2f043e2822291c34d0a45267608f81a48a470ef406942418482278c4d889fd135e0bfc4e784af095a148c4ec84db08b2111c15181a3133a06924d8c9bd13f926be4fe89c10482278c26e89af022a03ba4d7c2ff09b6116422381a302fa0a8c15389af142a274c5208a6d005226c40dd49c1848226f44e084af095a276616a911b134127064ee89df060e27624dec2ff134e090408c89e292eb046407749738c9a0a6a291c9730a4625d4502820b058e28024bac21d04220b1c50e4973938226e410d8207138a0b1c4de477d8a4627044e2821b1371148e2918a0504422822291c21d044e28ba120c9fd048226ac2918a3f058e4492120c9fd05fe09044fe82ff134e0bfc4fe8973144a136c22c844701ea068c0b2817d054e274c5368a15135e14d4018877d038125ce17f8a25134e00244f584dd09be274c50a8a6b14a6297c11383c912ea0a542fb8972944b07644d04a1b89b61e0c0d24a1989b61164223912893d712b425782d5224626824edc9db0456089c525452393a6148c4e7ca55147e0c1452247838112068a3bec05314321da2291c2ff134e03d409089cf13d600c417f8009135e014c3be806b0e5a1d8c88e81c104560844291852b0a6a29a45158a6314da168432087828efb136c3be4a198e6201aa4e7c9cf14a927ae50a82ff09b61164223912a93cf1cc43b449e18a1e179a4edca09045a28424e7ca450602294a4d5c9ab14a526a6326812f053516562ca85c0801326a41728009015e08140e19057050e09144e789db13c6278412c8a6a93c3285488e87670f1a28bc17f82da93b7446c0538a1903d9275e25684af05a127566b4911c939f44c489181ee93773c4c0f849a985ca00240e189a9040a294c50a87652239198e3268662936319343b08753053926a6172912713fa070c004820508ae116415f911b2246269c07a89a91412277c018911d012a26b63b48739016526a64d489ab948a0c1c51f49a983860024102823314be28545348a6b0746187c2ca8d6a934f136c0d249a188ae116415f41d783ae0afa4cec11502f91df60b281a28483136c09081a480130b941028a570efa0024897802d03761d843b68241133a137426f89a10b4e448c30c854d1436269602a81d093470db42b649a18efa29aa4cec26f048e091426e89a1013a03cc077805f022227ac12789ec80131df452b826f048213740048247048a268404e899d01e6269c02f824f1349268626e84df1342356c4d189d7049e27524d1c25122412686512825113c1267626e89e68ef703d407740098efa295c0048239139e267426e84df1ab626ec12a89b1014e289a004c77d14ae09bc8978241040a093405089ab0ec21d8c3b687530ef626a400489ad14ca28644f089a1134618b452e49a381b20a124d0c3071485002605084dd224600244d28255134203bc08889a28013169c26e84df0c3215348918a19143609544ed81d1001207ea50cc4dd144d26a626e8a4d1352448c50c825513be289e02c80f2942f137426f86148efb295c8978a670efa285a4d5c1ab037e06ec0de8d8f006a14ac29889aa8efb08e43be820509ba095c12c8a5b13c603bc07a8a270509296e52d89df060e277252dc4dd01de044488d89ea944f189c3108a5a942f295c50b8a669443153c2b64a1789ba094c12b8259142e275c02f809d01e5279607a80cc8efb06ac102877d1ad206fc0dd81bd005a00d4291852b0a6a14c44d5823904a628844f28a27077210ac83249ab93562982533ca5704de0904122825704b226ec88d89b094af28fc893823113a5279e08780ee8c9f193c09881851d0126ae4d589e714ce295c21590f8a26735a40de513189ba137c31d8614a25f090450a512d8c3643fa891c4dd09be169c8914241848208d44e9512b854644a2120c24113a544a60be81a2a1e319fc878441f88ca107a36cc6d9032909061209127895e12b416a512584a228aa891c55f0c31448612a8a168ee31e3c3b8511f8c36185288ec0310375446e26e80a700be03ca88cc48b0d81445e156842b0555445601983311ada02d2889c207222300b468c510f8b4208cc6ce4d6b8a6244346b585c0a11f153c295908f221b00c468c510b8ee60d2c02081f689fb13e427e85c0a2131e943995107890a066471e51058bfe1c1a881c35307da0f32880c03b021e42d287fc59b0bc543f623e84d50cee387a87dc60706b60f6a1a1c4d3071a17441a183bc9f4f135c7d350f986fa14f4020834ca1e3122c0a88e2521e210ca7a9c4671ea543de23683ed09c904d609a80a5004d43d623684ea9c7f10dc21f8e3f09c90f2e41e883f0f7238741e5843709c943ce5838c150456325a2c3c5870d7d43c634d815f0d7e05f4877c0410a7a0df41a550ed8b42151411b85e6a1d708d402280d2a1d321dc2b48864a1cf046c1df4e5f8d1e397a872c8070fbd438e26a84d70e3143861b08592a1bf150c2a386f6a1bb437464d8c23044e2c4a86ed0dd1862087459150dd8436088457c4d999b32033260ecc1d18da30b41038c94983b3074104821b181d307660e820f18c1436e86d8c2d163a087464a50dba1b62c3410d8af4a1b7089c1108c1ca1b343646098b05044e))) (q (q (ReplayFast.packedGroup 6 0x3c94836518b8e6a1cb28b5c2c308ee1a3c179916a9003182440084eea313081c61851878d4a075415f51858a72164a8bec65d0dd1370e26582d90b7a0c246e18e338f2612747194705a2fa009a0b5c2f51e990516161815908ee1a3c17986c70e0a40fc41d883f102e1d2c6e686b31b6605ac32e81449b8309dc6e0503f9ac637f481f51838f6a0f4a8c0c56907f618da8bfc3e901c6432a8bec7fb03a601dc073835d00c545ee37d86f90cde172a8bcc08d070d45462829150a2ef142c2898592a2eb41842c95173813a45c602c80e8a2df437c1a3516d8a8227b28b5c6b3102e358c6fe8e851dc545a604e80e8a2cf143428d85e6a2b715a48ad4f4788f2368c7a389aaa2cb1fec23050778a1241da8b1c21b189545860e981ec875b06cc0db824487530ea424683aca2bf15a4681515d8896113415f515b84f63aca8acc4691ced455e2a1859f0bc545562d085e2a2a714e42c991518a1e178a697c44d08960afc7a98d2ea28f1b1c8a34b7b96f62f6a8a7c5070a2e1a225bdcb7b02ce2a428a6c23d0bd1452e11880cea293151c0238718a27f451489f514794aa3d32223c4470979451628485170bc5450e1c583e70bfe0f2c38450838bfe0374841514186b20e1a85dc3e72175033e05080ce9fd703947f5511b8d1e0bd488d513f8a821a220dfc609037d424e6388c670436304a7bec4dd06aa1c9277cc29316b134be0e98026837f06fc84984b7072616047be42f985f234ba28fc69f0a3e3be22dcc5b90dc944f62e38520a2770364139810aa273336463f82171a0d44de1048bb6a26b1824367870f1df61bea1d5c5bd01620eaa898c2f9063144be2a19064a2570d544e25129865a33c26a0c3f9065a35042724ef986aa3be44e287faa24f16f4373512585ee0c6415c81d90555448e0d982aaa2430fe4463511b89421c12881c4c31be143ae2d786550df9435e24e81929dc30bc47708f4c938309e434785f705e2270286ac4030bf2432c39389b4a19717e48414e999d320c2a850c00d001e03a2836c4811bcd370606c82ef1b82065282bcd631bfa415a82cc2f31b8612746f74d518d4a0d6c6a848358d1e0bcc1868e730f22127441a505785e640fe7bd849d1dc540666b18dfd032612747bd500388ee0b0c35a4fd7983e38246314fcf838607b27c7c327082e11827bcc5b70c693dde05e80c3004d3dc641381f69ecf0f941fc89489eaf056c09b417b889605ea7a9c1b5057d295e0af8a5702fd1f2e22487ca9e930e1c1c08f3b8a7a1c62469c40307fe0fa446946b790da21bc0134073a1061c9c31b407180e2000403946b18d6210e435b4f138e1239648414eeb82be3f5a6efc68f05e6377a760c44909e1390e2fa83e90c69109626384249c8311b47b84a63894a298a6f1c4671bc5382e2338eea93db16844f64e09840e41b26dfc4651ead363e17e90188857151c2154d6b814243aa0dfc4df1c1506ae0d581be935711e44d54cff890a432a5e9c6d514db0b9c7284a698bea42943834a678d8e0bcc70449e387c20f7c1ae90a08e27138c20287df100e18e236bc1c9038e278a300c6a10d3a1b5c30087128e4b10543924a65897a298e0548f7690571a3c4158dba94c3057c04782a094bb01a47b34a5b8716440a181cbd306020c0c5dc4a45864a0c9c23d8a4494af112c15f4a55907237943724a4d88f2133470f4a2b8652146419385131455292e192832709022916046838094872114437886910ca02c47a94a41864a11fc8014a2f99fa32a43108cfe945718441ed4a2789761bea512c5f90bfe229250fd0d721a928762208190943700540118a0901a506e60dc90c70452434250cc2c90979284636a86fa9137137c20b8327112b1a8c760489391260f9c1fc88949127226c1f6889294130c941949042940b0c94193808b09120e02500c329064e0dca4fcc5d705d61bda4fac325064e40fa4f8c48b082e0c9c34d8ec093db08cc2f349eb8586429a4f1c2b903a607544efcd8b1a8e0b424edc2e5139b070c15649c581ca0e541ee49b588063d224d7c5ef1f1d26ae266842e885710ac1a646ed8af63f3a373c6e7091e1bb24d3c5b50c6926862378f3a8efb275c17b80088a471d7c4208f788943123c24e8e4088b31f646fe910488af1d7c4208706869f011c2a1834e8013267400482411206115c3be8459145e28141078229143a273c51d4459933a0024120890308ae1df422c8a090412088c50089cf142111664ce80090482240c22b877d0436081c4d789cf143d115e4da84571436286222bc9b5038e07240d980090482240c26d89a70552449c250832508ae046c08880a108b2390c0d14457836612b419284570ca626ac2d089a08943115c25682a90ca607240d980090482240c25089ab0b42148c01189a18a4207544d04523801235ca250c4470552128470f89b5134e07240048455023602841c090590a4526d60048241120626744f889f5136a082411189ed139e27e24dac9f113ea08844da49b9801a003c079499da24e275c4d089fd062600241208903036e076415689a7023e26742d08203004615040ea82950a4219c42f249ab93a6294c1168a68933b276c4e289b904522732120c9fd133a09044d5445988aa11644eec1d300c527660db82d4939f028482c45238956128402185229363194c29042418482047c4d8499d8482) (ReplayFast.packedGroup 6 0x35f41a789af12c504ce337865282633704159865f01ea3a2c3ec8d6305de2f3c0468a9500e21cac3a981fb026604c40c849af8d1e1c244d786b486070c0c5e84ecb852a4242745c46f1a3a139c47484c30d0a10b44724dc18566197c73a846f058605648e58e8b1d961f743a7816d00ca1f943cc87d91ac60bbc6e04ecb9a3a256a745c6851afa10b409c8ec90e9e25143ee91029203437c38c46758d0a3a2a159c92f12020acc471443585de19d2159c65f23960b9c1598d1d0fb2358c8ec89368567197c8e582c305ce24b449b868509aa3ea415985e10b92363c17e90ab05990ace26a86851252440c3ee874f1d9204e421a877305653aa673a89369cdf1b3c754490188de11dc48042b385ce0aca32fc13f0cbe24924d0c5f50c2a301232fc65f2076441c7378469099204fc7ab8ecb12423afc48b840509c626847ec87dc9d97197c81d813f1cef217c04482950f023f7c775812d028e02fc6974e6f827e40ec772891c92ff1764147824c91ff13741c6834321f6351c25e88fda11a362a47cc6ab17bd236617a81928cbf197c09f88d911f2402447d484d909a39ba47cc8d9201223644bf865f027e23f432e813f0cbe23fc8d8832d1f8223e247fc7c31bfa39d40b588fe92ff17b446ccf57207613142378ecb027e23644bf91bb0fb615cc73b48d982be04fc73788d89cef39dc09c8fdea077197c09f88e09fd3150c2a08e1e9d97197c09f8ee511c118de1a980e30c6d197e09f865f124923263de875f031d1eae17e91ce8e2b0bf46c78ecb0e29197e4649079027e246409f8fe9123a1974464865f12423f043d583fb122d3fa62f688c891bb070c144824c8f571eac48b48c991ba3d5a32fc8dd1eae41e409f88c911ba3d5c2f6813f123211dc265891d0cba197c17a8917207e0cb47b8c7c308453d5e09f891e91bb04fc492847711ba46ea720cc0322a62ffa46ec7d91bfa04fc88d88c891b324747208916919339d449348c18a1e1792426c45d1e911e1641d87d50d5d1b3604486cc8e3f3d346ee91c48d9b0a5409646cb868a0efa32fc08d0b1e3cb414a8f708c9f19cc7cc4567851a0c5a281c8070c650e9e02c8026865f11a482041b18cba46e20a2c4cb074d04fe0a282f3027e3d5c7728ebd036212146e88eeb02723aac45d893512b2250c6df80d908e6131c80c903a83633d5c75e8ee517be0b0c0a282f30d1e04fc5f58bcf0362193c3c287530e3e1cc43b088c11792159c19780d920321f644b08d1d12b10cbe34788dd109a232446c846f1a3a13043ec87db1bfa15cc7bd87090d9a1b2c2fe85030cbe0cbc211456781ea022454a8a5700e207840ec8bff1722159c01681c091830c1c5f482e5058e2edc7f4827104ee23027f4cfdf01120a9c1518a95180e2e4429a91129eaf2f7c161813f11e136fe4ac8935065a250a468c8d911920cb44684bd5a0c63dea5bec1891ead193e0fd864f05391f8e7f483be8f0302140a681768e47468c601410d9aca04320a2c13f028339d44b7413f97aa050409f407580ea3ddc0944141a33220fc70e91c7107215cc0a081651dca05146e88b7d08c6254c5e784c90cba1e042114145827247144a94141a33220fc70e91c7179e06c40a288ea827f04fc5ea89631b7a474209fd1d11dca36f45e7846f23761f6c2b984c502ca04fc8ac895a827f1f8c09787850e46050409f80371b7d476e13b810ca3a347448ea51d99b1e060c1778ee2a3af1d2c6d951d59cea23ca3c0c0370f01474e09c905ca3a30b0c5ef4bd5a0122f523c0c12f03f61e0409f5149827237427b0cdbd12b52f565ea919910761d3c7b082c302b245ac8538e9b0caa04e416b82aea15f0b6413e830a9ec32f547b085ed11d13d868cc88390ae6132432e91591bbe04e416b82d905563abe0e188de97ab41e45ea46378bf218da6e0c195061a035c137812a97bb3abc1874bd59cea251473a90af0bda23cc161815917aa3d846e088bc97ab256c32e8937065a2f748008bd49ec33d84796808d052a276c8a4812ca15f39d42f686a712d2256c2d9865d180644fc603509984de0c2a19fc05f01d1013e19f8815213242bc027475d8eba0642400c8010c12129425383db08b61c3a8e7cd8f059a06dc6c551cd8ea61f8a8e5c46f05e61a3c0ac9057094247263ec8e291d01471e23791baa38b13248ac51c3889e12f28e0c4cf1d823d128dfcd8b097946f604e812ca377131427346378c6e1c9c1e84e7385de09e47394eab899e13ca411ceab10453e8e21d8fa2a3730fec3d551b78b66257279fc3e71e7d46d630491a6a3670cb48d847ab898e0cb42b487aaa36311a42638422a35f2c4c55d80f716b146b604790bc819f08d406751ab83860aaa8d4c81502f9469e35191a585fa1c528d1c543068d1eae23987aaa3430d547a4507389960b64839519f8d0619c4290519d8e123a7e74f826a86df11cc263832d08461aac1b74e6b88d239aa793c27f1ef1355e1a98e0a9033158c32a86ae8f57108c3e485730f56206479345ab9aae1aca1cbc5ab072d466e6a384bca3330bcc7a64ee184ee3b828a3c65d228d368e23c8da2901312044045197858605646e04d93864e364a8cac3650885449e16c91269f671eb46f28fb28f671d0c3d9519388f242647a3519185ea40fa8c7c299197546360588b38a2f73b748bd50598d1e4162792c3550902)) (q (ReplayFast.packedGroup 6 0x2bbe114822b043e2c1a576caf715de2bb411690f295df088c5774af7983e2bdc1108c2e9c331b3c70c51e7898610042744f9785e23cba745c5911cb3023c83643d185fe048a1e7c3d1079e10f47cb48c987ea3a2c3ec91e711911c2e0ca8193087e110424d849d07a6396438551f386d60cc2737c5a11b3923d647a82ae9a730bcc69c46058c0a39ba69ccdfd1ac634e23c0c195032610ec3c04e8b8f6a358c74547138eb61c4c3dc843707a1232627484eb091a2322407c4c509d1006e00d802101d119ee33d847d101d432e1f490ca94c712e453151f185c637da8abc3af22ad109623384248daf06cc36b4a67898a299a249c3f109251e9e23387a6a3df10f4385442d8cee10b28f6c7d921af0bd486b51dd81de2d9278ec4491e39476617a85f723b9395e26f8e56a1af358c86b91d8a3d7029c19f48c9887623228f4c2f51c9a435e06c90d6a3cf124427448c981b623241e751e582721faa69cc193032a127469c51e3880e43d27e3c5ef1f8d47861fa84e91e0a1f628efc069159947763ec8a1d9ac637f43838709093a2872715c2f30f221e5c7158dfd1c3a418c69c51d99bfa358c17a8d390ea12bbe1128aeea3a71a6436051d18fb213a28e7c6ed03ed472636386eaa38b0d6c7a24ad995b2040c5a951b185ea46c26bec2d91af9470e14a8126a123038c84851b18d8e44147ad883f087638748dd4f5ba20a20fc0718f5aa3371b1c38351959f920f32712c35b07b91f4617a85f709421c1c41f86619c3a37346f884911dc505a623e8e2480cf019c09e81688cb3196433087d0a2b3151c1de515385ea4412881c6df0c06440a8a1c01d00460c9c07483dc9e0b1ed46b180db032a064c21f8f04a23705640ca511388e246ea881c4dd071a470c7a250eb8cb2198479950bf81b209dc135429d88de0a72855c4a102b211bc347903f239138fe2c08e3e819f0114067509185de06525a8c27701b22d4271fc5770a410dbe71f836e9e470b0c791505d842a319a82bc271061541062ec83c2a07709f40854ef78a963bdc1a648f591ea0aaa803c40b09d53ff62b4863093d705644f54fdf9a7e1baa7ecc27d05b20c3a7e5c58f06fd3f1e06b8fc5871a0f7a697c41509ba0e3487d8d2e9d1313747444345868a10ba7abccc31992085c6344f5389ba0e3487d86170ba2171452b4f2388de15a441084050fba474c7914ed787660f6a75fc79f0fe13a2e06d8fc5087e0f4252ec0d914b939de1c68fb09caf0e343068a569c97137487d8a569a5f0d0c8cd4a578a42351c725478189221392389c75b1ac61ee43ec90be8e230e341b946b586b60f8232fc4d71cad048e24a8089024518de2b48712824712540bb814d028e057c7228fc70892197c3c08a57220e048c48f8d2f124215a4202885f1ea61c4435a89030c6e246a697c123092a39dc3c0c4950cbe2f543c0498786b611824c0c4c322851e0652b81231a5e260424a865f0862261c19683610f020d245f74d2f892a022452b84950cbe10c40918d2f02ed39162258fca9a5f04e448c8f4f123905e60ad814702f1295e09184951d7e245a388c5e1018e0bac46e47059a36034a24ac49520f2048c470865f123e39d44938d2f0e0a347224ac1231cea249c48c88e1092a295a300c6010e2118de13a86369b730e348464db38a861c62697cbd31239295e48f91030e0b1f646fe911a8d9b084c5d544959e86197a181cd2f17bd04c629881bc82470c0c38281310cbe1b34181849514ae15a4439812317fd295e4ae8705890a3baa35ac9c50e09125635386cd02620d8424a85690cbe0c0c5ff917702471b5404482e70246078452b449586063f7c09c86cd026211cc32f843112aa34747a784c10fb21f6c49f8dfd0ae6135c21386551b7a25a41798f7b0d8a38c2215c04b08550c0e32f86d506061b34098847305ce125416182ef11da23cc2b4868f0bee09e43848eb3107620f420287d5100e23ac357863309a243aa24ac3030d9a125447689c111e51256181865f02621b3417782e7092a25a42b486b504fe0c343ca87d520ba1ac409c8655055d1ad609886cd060612544b489150512391224ac15908e61a3c1799057092a205c3a58497093a36cc35a4d7d84fe0c2a50dc4051af90c0e32f830305120b9c38ac6a30e290c0e32f86cd06060b0c6dc88ec86070b9c17e83029043101427546cd8cbe208414a8f430daa0b9c366887302451b3614a865f05ce1b54410843102623f7c09c812310de1b347a78a1b018e21a2410c65f052a2f7c16188209d0311241ee4d2f97920c1c5f4482197920c1c5f482eb04e2237a091c4fb0f0202247758d2f03160b5405380a102450a7640b829d104137062a5834c89f313e44d24db39b663dec1b290069afb1f6487a4bd589a213ca5e7cffd0f2d2df63478ed6892b0b0c0ac84730d1e415c1798e81102e1d2c77184950d6a36cc8ca8758935f3e6468f86fc89f7051c5be41fb88de13ea027c489029e013a098c131011207ea27dc7910f2e0a766fe8e1d17a907ee098816501ea05dc54a8bcf00e21cac39687530ec60a740fd84fb0c9a00140e08c0705522e42159c763038104c632f8f430261064632a8da2826304c44758131058605641598e7505de064441a896283230b0c23b81590cbe09bc13c895d011a3b2c796812d01ae06543ac875f0faa1d3c4208ec90272) (ReplayFast.packedGroup 6 0x81419983610b5e0cd45c981d903ba2b9c5d28bb115be088c31586ab175615c415187f516e21cc4015816724f90cd6199836100aa0cd45b8802b0cc50a6e097829a866b14b493d8b8306660d841518bab04462e940f38bb10d5615443b88f18866749ec5c18b41150a0cd40f381d917622e4c5d485250aa20ccc5d6854b009a0d3420e86c3176a1aac3f482a317561b8c33489a50eda20323f4c6c3176a1aac5b88167174e1d2609787868d8701342a5834d083a10ac5b88ba70056059c097920705361d12199c33524f62e0c0f38bb103b22e4c2a88b41150a01542928ba9005e0dac1998bab08422ed4332c2a916e2198e5d38167025e15be037829b0e5510861b585250d561b8c2b787f10fd2198c5d34333950a0dac017829f85460a945b88bb506660a9414f8bb4866b49ec5c18ba504462eac151927b170616bc5738adf008a2e941118bab054a2ed42968b41150a2dc40158335175a370420e8ba7175204bc326816702861d143a4829b0d862e4c33281dd24d10cd693d8b83174a088c5d582a5176a0cd414fc29f174d0cd6015927b17062e941118bab054a2ed429683350b7a2ea40b38421174d2d0693d8b830b5e081401f927f15ce2e9456f81db172609545a0810f1ff149fe93d81e5170535fe04e8d7ea4fb01bc038805301ea3fe45a0527b84262eda93cc76d134949de5c18b8f042e2e1a366d27704521b3293bcbb3041e2f9a6d3c6411b4d49d6020900aa4cf499c5db8211172149ce1cf810511851dc63b8856ea4e3239405888a6a4d702c44595267a4ce0a945db821517d1499e933926b24da49be45c80b1128149b60f386baa4d7499c0f388f9980e23e45ff52698d562ec2933d26324cb2ba45e4820b176d498e10280d095cf2b9c112821917492b9e5d9820b17892b7e5708ae7041a2b7a930c1990245497e0a88da2a3d30bcc50e43cf8ebe21043ad87b901b617d41e75013a48a0604726473f890240bc7d8472190721d5c8f446a3890e1a6c809437188121c8406c873d0e7e358c3d4837103290b0635182c0a4670bcc919525da1ae1cf4390525b816216f41d44f518bfe3d421d5c38b075549660fd830c9dfb11a432e868f1df9495e3688f98892b068c24a5255833a17b2929c2c3198505a633f8168a4a300ec048924f802e0332926c4cf077d47ce2c891f2a497052c711524989aa12f290cc4d70bc24862923c08502f9491606c88d8a48719fc74e5241894611828d5c2e5235548fe044817ca00b0bbc802498185e2260241ac159058620d291ec53d0d7148ee25c84a9067603141df5221871a34dc1aa83bf021e0e028f9c487070d31ce0da82b896bf14a48f94a7b94f62d7a5aec68f0e1129ee53d836b16b92aa6639836b1551316e62d826516c930de1b58c36886b17dc9108434a47314e42f1523799c631c491ac25f18ad399e264865d1ccd48ce36382d91ce23dea706c15b028e3832704c6551c113bae17b82b9055a076418b4e2f8cf23eda704c2e71c5d30be6b680b8912b137c44a48c18a0a230260ac48503323baa605cc0b20de382462e4c0b982a30bc1068c0a9a37034426b8d1aa46333943558cde8f4f0ff419687a6a09b173c8264ff58c063ec24b9c66d1fe91e1e162878712e548be298822b22193d762ff80dd1eba1c0a767c47307e21ea43a78ecf0d52199a916c7b51bfa3c7c21e870292f316f42d98978a4570bd47b650ab85ea42aa75ac4d71d6948a61ff84e89bf31a6c17b8df8a44f068418d4f21a08e13c277dcefb0c7a3c826f6c6c71bd948963478f969edb11bc7b652238d36122c9114bcf979e0c2a911c58d0d71488650e8790a43f3d8c2904e8584f241a24e0c2c3138138ae34d82bc8eab1e4471587551bfa10e47424d438bee28722abc6f90d761af42ab8edc80fb057403e8d429bdf1a3c1618deea2b33384618821318e13e862ea84d10df61bdc7d084b722b14876268921b8bae486636a82e90df5485e26892159d26067a76fc2f3143a3b7a40ac4cd102a3d1a909c67d0a721aea064c0c10192009a80dc3212035484629e834ca41f0e741b48330a41b08142f3520b8c3e0f2420641af8b2e06ba5cac5d907812cfe59f825904ca2e5259fcb4304ae2cfa5a3c265168d434609f88b8a18f2f245a580f915d12bae86390d1045a085c57552098c3e1652903c12f028540ae29a8035038113fe01784ff00d93dbe29581c09ca742dc880838086232fa45f58311179136d63048e5d20551bfe0cc84f28ccf11d47294149833613ca027c08b0912134c19b8db5009e0e040a48d93017e3dba210c12f084219340a186ff0ccd4816561836b19a1231e317836d118d442626084c3127513fe4f381aa85371db43a989a509fe0a6a6e2c52906d601c4884833089c711bc2b484e31b8a1aba743ccb70d5632fa37ac6f5196e188c65846f58c4e1894681468189aa1a0474386f4a407014c01480f700d94806292855106da18a42b64aef8a6e0aca576caef15d90dc621d843f06e13a7623f8e9c8ce7066c17d420185ee47fc16682b905560ab40ea81d302961a1c33982010a4147fe17b86d6a3fb36f40cf51fb88de13aa8fcc7b51bfa0f3a8fbc2f30d8e1c1c0c08ee2a3eb19748b5419182720642879c55f103e36b27eec6091fb92bde1ed83df06ba03a2577caef15ee086c10e8b1e95ef2bbc587822721e5)))) (q (q (q (ReplayFast.packedGroup 6 0x223636a884f10d60ca420b8e7510e611bc12088890d1e0bcc8e5888d0306124424e84bd23c24114429884509ae224a446c84f10d639d4444868f174e06044fa460f90ee183c72a888d109e1464091801d004603ac4358513108a036c5fe460f911a1464289860f10d6008c00e80f3144a227a446ce7510ee21ac427888d113a2d8c28c85130c1e22642fa888891332e6c4508b5f0d4e45dc84b889897371a3c179907f107e3734071870a96c7223442f4b5f949637040cf489d913a2d2673a8888913b2d24435488d90d6223444e8b49969221da44ece551111223628c85131caa183c43b888910d6008c00e85f5111a06740758b6b01b62112446c86b0bea0c9467c82e319c6008c00e8d8901d604640888cbd167634241cf8221113a48644464b4987e61c4a3dbc7b710762d7a2b3c2df0ace416a52dc86514b621a2534c2f11ed927d62ff82f10e1122962678f151751225e0ce8f40909f225c823884e9147038c5b1489f81c62d22424c3eb07ca2122427c84f10bd225e43f8f5913e9213e427887f13ea225c30d8eeb1111225e73a90511149213e43f89f50906213c44b90511b96228a44bc9f510fe21ac36382f31736055c7ad484f85e627d443f8b9b02ae136c4f882ff10d60f3c44b889f109e1b1c7ad489f833e375a44bc86b05e627d443f8b9b02ae42442fa8483064a0ca4193875b0ebe1ee4420907f0e0e10f43638a6907d20fbc75b889f112e38f426790e707013bae43f85190a261a5c30991a493eb27d44394ee7806e2f12721c8031c853b268fc91d09d0b0f9c2618439087a13947e48f1e9a8b022c6a24e0987ce1c4a1e5c4c307160f2c91687030fb210e42724e05966603e4658471381c617fc17a87130e1527d64fa887e9c07068406d8b4a974f038c46c49f59cea13845d3886b13ea222427487d90bfe0bd450e4e01864a0ca49264bfd8c262ff26f9c19d20f137062448325064e023c1c04d9b9e1a45dc43290e907de340a6c4c0e316d53506192832909a60efa697c47b1a4b13541928f3698bf31ac62f821b18192ff62fc8b48976b19745da4bf7864a1a145264b6d81b62db25f8c3251e5233c4196886e97b331c464d820d19c12e560638b9497af134c5204bcd882e0c9c23f8894979726ac1548a4c976b1ba46f28ee697570c9419384811f952ea619280150652008c2678d2d1e1a11e43f183bd0bb2032a575c4651a8127d61f683f310ca27d443b41b983722baa5d3c873098a13041928015004a008c00e86b721fa220a5cdc69b17352e9633f8432974314742858b9d0d12066c4064b9d899a2902219c47f08652e6e26d84831f1d1b363669276912728144494b99896612b42304a278952289a3b8c1590ee12e5e2e9913c8843108419290fc972746ec21c8f4a884311f42104b8389ae3a225c0c5f524592de613c8a7e96ef0b9c6fb42fb85f62dc673a891496df0e1c1c1833b1b252d7e1a983ef0bea42947c44b418ce2495a17dc91309a23a4c48982fb16821344818819f09e92d0626886ff11bd2bde2688f1495cf06049224adf865a329a549c6d505a92a3e2048a8e85f7244c17d8a931c1245aa549c9131d6e244217dc91302ca240c79482fb0cc9064623b8ec903221aca547c2f11d092a2e34f82bc88670544219420185be0802544d1e91be52a0e2678e928e4f0d4c1f282790bf246043938f1e82d305440b44a8189063fb21e7c3f7079d25c60478d24879f0bcc1e7456fa01215ba1e7c5f5079e036c385456f9f8215bc4818f4112e23d0c09f4a7f9ce21c1a4d4c0431c0a05522b7c90505fe15ba406c2df1dd5125e8238f148927124c221849720211fbe24b84428fd3120c72d858b1c06133482747a781b60fc41a981591f76199a3b8c47500d23ed23a4c4d720911936264864c8e8b1a642ba86c08d871a6434a864b203e1922334c6d11b1241da332c2e31c01198e0178b5e8c9b119c21345bf83323d022b7cfc11cb6133417d452d89a634ba210d0fd0cee135486f8f728667131c3d342a58a7218ec2f2429f8b3618f47b2429b8b3618f42f341d195ee03ba0a1c0471b3504be29e8fbe80d718a4355836d0ae100de93d8b91084200dc106927b17920a9415181e503ce01ac5f88bd717962fdc5668b770d56059c3a4406b83b2079c0f282a50546165c0e88b7917fa2f345478bd9173a059c015812f0a5a0a6c02a87f90e561d14035878700de050c20483fd0cba16fa0e8c1d903ca0a94151862903a20a7c1998b6f17422e5c1b685710fde1d4c4d441d18c5214942a881d1151629fc5498a890d5647347f141d18aa201540e84421806e083410b8bbb03ca079c0ec8a8d17ca2e6c2a8805517c6074690087ef0eda07421c4c167005601ba19ac11d01a10cce0ec8b990d560a945d0429f853e2a0c0ec8a80853f077c0f28b80806f2ea419a8bad06660d8493d8b83006e2eac1118ba503ca07645428b93005e0154332927b170600dc5d58223174a079c5d881d91726154419a8bad03ca2a142108bb4806f0cd45d6852f06660d8493d8b83053e0a8c01b8b70866b0ccc1b0927b17060cd454281e903ca076c5d88ba5172614943158551044615b45d587ef054a1db43a98bb5174e19341c44335975249ec5c1833306c20cd45da82a9054a2dc45d58ba70056059c111812f174a07645c980550add0cd693d8b83009a) (ReplayFast.packedGroup 6 0x225215bc2b708060ffc46242b79186102c4c6419188b61c341ed4005800a017408c90a1062625d40cf81a51132200479484851a5a39641a48f17056e1a840c8896b0ad233d4681840911a106460c8840919e2340c2b48941065a255a0c8c8af116622e40c891b88d4322b449a8929125a100c2d98d07227e24cc32e8d0a856f22dc15b89308d3b0ff489442b7927e0ff4894895485631a8434e8b96853f12941ed400582320c4c0cf831300ba25d408c815f034a226479484851a5a13bc25284a7095200140be8b5f053e0d54792837f0a8e152c158429f94863da40ef81e5053e0b9416a429f85da09bc16a82bf05ae116c345830b05620f6c3c8829f0bde37f438489450547323c5958cf1074633da002c3130232069424284ef097e12a425384a5094625d46968f291132057c02e8f1702ca428413782ed027205cc83683490546116c03083d9057e03a40ec809d014e0b5416b82e5054e0a6432185af06161e4c2b98de5000a1ab456482b715aa331c4f38cc495932b4467a8d0313cf0da493946ada4de244215bc6ad0d5633ec21386e71321001657c8b3d162e2cdc0028b148547428426e82ed08c20f6c34582b705460b548a589e685470a8c0f949e78bde42841a4826f01ae0b540fc80a7221e3dfc0748205045e01444f38c8f233a25124f3ccf1159233d461d836d13cd0f5626e844f07aa12f2647cc8f1a0e0e7c59c4c8f873a0e945994bf1814e03a202ec31312ea04640f0805d0c7e067c0d2848509de12941ed845b0153057c15f405d82320c4c14c82e500b902963088dad1aa90176189811903ce07ac14c8975033e069424280a502fa114c02e8c8f01d2027405380a9049614e45f840a5862604640f3829912ea32bc04e80a7014a02a4125853917e212cc16a4caf862604640cf816f03c205446578cf988a20afa657c11901d20184189819f034a12140f58299214225d426e846120c21a6c27784a5099e353c1ed8f490e1a36b46af49e7805a06ec037c9e700dd2ff625183130232067c74981a497e3067c0d284851a5a13745f884a705a92fc625e86d51af12eae26784d121fd28661658a18974300a4082806c8f832d241b487a10f82482a5cdc367114910d61798434972b0d1c800923c959719748d9488f86d62b2a423cb95111e09ec4234b9584f209dc4254b6d82e6493c7c3475585e61d52463c109118d2d8e0178dc495df00d45774a0584f62812452c03911490eae26583aa96bf029c8b842c182be0b0240ac479102918165048604969314bc9074aeb843a4432531c4c315d5296e11b8d80854b166c1524a43821e45ca520c3931fe91e26194878882671b74099413f8dc204fa515ca2b01d50e5e2588a62815b02b41cb467b89a619ea500ca0101d528963058e56935f135c4d7451f8832147a502c0dd21a901ce1f4807292ff013477b406788d6019a410c0c712fd1e268a180ea8f0f11b441041338d3e04ca293c4d121010b16266919285670b7c89240058d56149c3c382c5000a0acc3c447418e7a1d046b187df0f01267e01d8ff891ab1b747cc48a58a6e40340d5489b808e0d3c1dc909f201521ae2988d18868b134c1a2484f87ce23523dac1c705611c6e298911087570fac1d5460f99622ccc1128d068acf2ccc683822b1885110e6028bf90c3e300a219c2f11bd90f3616f85190a3a008c28582f7208e2904166868913b6080a0c8c6550cba10cc459418f85ea3d6a075c191113621ac427860f114a1c6c43987b501d6038c0ce886910ca0f941a9885302b20e2c01183cd0f7a1d7c0c7819503060bb42b340eb83222294434886b113621941f28353109e183c38d88730f6a214c0ac8477002a008c00e80eb108a024406d80691e0e3b3c4cf844291371c6c43988a510d2183c441886b0a32008c285801d175621dc2f18a4b0b6603ac42280db16d11ed63538ba08e37213c237886b114a21a485d87d90f6a1c6c0718a5a8e37183c38d885310d61224441889b2362222238dc84f10d62294434860f064a0594502871b10ca3cb4434846f21761f643da917f10ed1c6e0b283e70e352816270886b0046007452148a590d6008c00e88a5140a2894521c0eb1c062112512c8a510e621ac1928a2507e60fb443b8f2d10c928964358023003a03cc0718b648e37220c8e387d90f6a358c42981590e35281630781911106229443984c5109e1a9c43580150a3a0094011850b003a2f5c34486b70cba2894502886507da43dc3ec87db0f6a3794071886506a60c941e684990dd21b945218b95052e215c1118cae94871a9c87491771a012896427860f110600740118025002a1adc32e851d0d4e142c344886b01d62db442248a58322213c45288770d4e366c43541918322217a424c27d24650646424860f109e1a9c28e850b110621cc51288571cea222434791991076064417282c310a62e740e186890559064644187d50e9e0cbc4378b9d0322214a512c8831692223613892329093183c427846f10be220c8dd87d91bfa46645a4460f90d6183c44688491142217c72a88731c122222450ca0910d1227e14b904a909322342688849113b3c5442f48498dc2183c90e82fb1db2282436a84d1111a21ac42f886905c638b442486fb17ee19542d78a429133134490b84f4912712140cf488d90d6183c4468ed9141221a443283e517e1)) (q (ReplayFast.packedGroup 6 0x3f044c8897905c20a3417b831c8e471bac0b08361033a24ec3918ae908be2fbc7a08bf906ce0e74720472386c2067449d80af17f232bc1d1872292f324ec2f4897918051bae3758e5512b60b8c474895308e2058462f87d91bfa0bdc7c482f512aa128472646eb91d2254c238816118be1f6c6f289bd12b224ec26182f71cea256c3638f8905ae0b8437585bd121526f64a98161127623a4238895521721f646fe8959137a376441b895a937b254c73a89bd12b50b4625b84b905a13ed625284b70df139a616f8e689f531d2486f86a082c305847ccd0271a5905861cc816112a53d866fe816a9bff49140c0816a92ff2b9c79747438c4632523a0c40922b509a625384b7077d058649d826902c10b066ff880e84d325fc13482c112ae24740af82ef1b7a256c7b689590daa135c48e895510da21bc7c082d70df21bec33891871a3d0b064bf895504d2247416088b30816138417780d9034a1d048ed80651e210b064bf895504d2247476689591ec20bbc2fb91b1143a251c3ec87871eaa24b2134c97f12aa0bdc6fc895708de065c459827b0816036480387d90fca1f7c3ba90d70e86201c4ad907d1caa469c16080af12b217bc0e789a70c6a09a448585af03f20b84143824892ff3ed44bf88b309c2069473a895b21ae1f648f18ebd125925fe7cc8fb5123a0bbc436886f1f76255c237868f1eda0a744ac84d70baa022414a84fb1f521954357856303ee07d415481c712fe074c01380bf07813eee0af8f0989161a6c2c68089247e0a5478481f69f6b47c44ac8df91cea255c915895a9f3f14fc2a486be9f1f0aa40fb4f0985521afa4d7d0dd0613273c6084161927623a4784891d02c2255c7cc82c308e22704178895503f60a747b683092046256416b865509ae1754695416191d205844ac8f8f1f310586436886f0daa0b9c33c89af02c20ab2784cf091f3339d44ad4f09937a37644ad8f0912b223a47c7c47123761f646b182f52362287488d8fc7128d3e2681e831a9f0f435c4594ed3817e3b4a6a1c2f51a853c860cd84851e412f762c68bdc9c9305647244f858526412a7c0c5f704f23b7a7b9c58b1b03022c6c047b18616435c3c843ab87561ec48394af59ee63e04616822d15e93e06114822b16393dce59a8c45044e336a7a8c2f501c63d420d3c1a717913d962678e888d6b181c35a4eeb87f243d210ccb2319c208646384c5fa212139a60fcc5f1dd6083c60f4eeb9dd630aa780c5cf0baa43f471a804b1e02402a7adc89b07053cde02a855121152ac6558820f15451586224844b0ac12bf616a84b915fa362a743ce8719193c7e1058c9b20ba2c4a77fc32915f93bde25482d48417082c638822116093bae62f82091835307e6358207192530468498c112312326a608d05f0412308a605c32706520f6c0754c0998163bac604820904463042604cc1f042e3022775cc0b20de08a47eb4ecf8d0a1bda73dc0e31291398e19383291cae03aa70fc0a11c3d395e1ed8e239efe40a41ee47178e2e2532637c66f0a410176263805c9603191c2aa864a8cdf1354368866f0df12bf619383dd01d528461718a10937b255c85588e88d5b00844de41618d4a0abc0e381d502aa058415f420b8416082459146a1896e43ec76e420d8d42083457e820b0d592bf61068c6f04422c02106c223044a083457e4011803e00440694e1f8076034a704c41524912f6e01b8bda976700dc5d94e0388de13926d2c59b0c7636926f6c5d501a12b66047859103ed03f6137810901fa2b625fdcbfb17da0d9c5f94dcb8a0a3e026e2c1810ea1316e62d8d089b0f14446c34dc1a1ae17dc40186349b37295441b4d8981ba3d42300c6db0c0136062448de6832f0bdc0cb8e7a9af306940bb42bb89921b1c161868f0cba0aec1974d5f86161e443cb8dfd1c3a2e4a6aac27705e239c47a64d4f8c3e189c5e24d0b840640a40c584bc8d2f121c34b8efe97bb3edc14986c30d812d165268f1b1b452d0e5ee816c8b2b18742ca4a798a5e00cc19847d78c3a1f5a07fc0ff159a2d1407e8bc081ff03fc080810914f103fe54380ff1685340631f838699f707943a381e7070d33e602a806c93c314144f04cf588c204644fd4caf97f22fbc1cf8ae8992f135c1e140ed822603b2647c47d069926c60db89b098c7134c7814c5d89ae0efa62ad10115851a1e3438e2297fb095462b4b5f8bb2031c1e14b1f8a7a14ec70f4b159d321baa587c1a317d12c1e12e826118a92bee1c68f9f1e052b5608180ba95a3089452442c788a633e215ec2c705792b2620a844f088a36cc8d18041070d288e39b8d691e7927fe29a8d1893cf01046d9498f8a5615442b649758aaa25d24c6c4a3088a13ba4bac419082e14e480e48d18c7a22562cd86128f83014c07e806c874f00ec20b841b013a0e9a223c447141e085c4ff44478452083c511440d888a111a167c331059e1032386c0ff073a1f02356c209163d1a8635086ad15f6085c58346ad845a086462e46a1961e318c10a8c9688cf073415643d98a0a141c3084191880e102c4c7405d88ce398a002c3130232067c002805d02320c4c4ba82ed01ae064478b8923034a226479484851a5a13bc25f8927124a3d3441c883f0ae637340ca843b12322474565865d122e108c1aa8f84832304644ba8313034a2ff424284ef094a129c0c8870f07b2) (ReplayFast.packedGroup 6 0x33648d9c3a3230546061b081eb03be337c62b8cd90c52263a8adcce122b646048d984cd22b630c41188b23245e1da43d191b71586461c45b91b9820a33628dbc1eb1ed2337c6688a7906ce33628c0cce122b646048d9515b84761dcc5918cd122b60e9449451b3a35a2b0c6388ce1040a30c4125871b0ec21da41e287a3035e024c8d8c0cd008e33445758cd8a35b31c40f281df0496315c880919d84ba2d6a8c0c287045e08c46188b231d2646028c9c26319994606917876b0f1e14c48c08ac3230e462645b893100d223b28c3ccd921be460e08288aea30307ac0ef8cc319be315c2a8917f124223b4161856aa2ff18a466c5177873a33428b9c77319a1456e0f281e721e9450e36383aaa0c30e8c1cf9060a27b443c5ad513b800a2fa277ecefd11d144a606680a11f55449612b8c56a1fb315c1328ce2a1ef037448d50f5a40a337a873c27b04f222aa86fc40307f622b2849c5f7212543561fd88cca167048c47750ab84a631c262ac1070202042462a4efd91de23cc77e88f0a14b0984638509f81de2d6c84bc0d901c622c2849c9690bf22542848c945065a24da845c21116454206486893d116a03440588b22a0ff209c66883a5208a338283ec9230cba12aa83bc5e920963382837c919124a248425589170b660cb4830cce12346334282fc4cb239141760ce8be898ab2d6c62a8b22a0b717dc45e504f8bee23ca825c8f7121e24fc2de896691ef23dc17d85b7128523de2da88f6a09325848db893ca08b43b42a28c7121fe094c6714bb58d1e1b1c5da5035806e3002426c199011621327e9c03717cd3e7610e8b869d13081414c4d719ae220a247ec38d11fa3a22291c2f50a462e9a2f3c5e70b3e3ec27bec5bd16713c4e0b98814968b13342418b45163e1afa780c25116b50b8617090349d933b247be4e7f8bfe0fac06e8f1293bb42544ee8f009a57070c14581f092f311fc7e98e7e8e930b9c26b85d5071a1d247818d2b12f23e72820d00b049940f62698e9c95cf2b9c7bd4f9799e2117c5994f93943a40642f78f3d81ae278a03ac0750255208e2b98fba8d67208c3594a7d94fa1d6a74fc2791f2e17dc74f4e7d871a1a947d343cb87ce0f2a5b6c03b16d9147e28e851e93c7302c4f14587852a39f2233c67d0b0d0bae17584668b2b14942ca470d805e1c325a4c02d1e7929e61d28a788ca71b74329499f821e267a3f4cde10fd12bae0178b48923b14ac57544ab82c224721a2c47f06890e5e25583968f371e6c8e74e058c7a38127b5c2df23fd19a633486f68faf153c3eb477187e21dc2764c45b0d3e3e4a53ec7b91ed503e607c8a7c9ce303742ff82f104ee385c7388a7f0f2210f424c9182930f11e469641978c0607fc0cb46a589ba1a944c3460987ea17fc76442b18c12469415886469ed70e2c7b5503196b63eae1288c709d9f175c7674efb94023bea6d1c15f08fe054491f48d585d6172c33a46818cee1a0233dc8d51b462934025869b0906136c35f857b0cf63eaa0b1c16303a60afa780cf77024d19ee6c5867a9c27133492147e1a1fa19dc192868188fa3a9c26a8e130fc23c0436a86809ec73fac699417b891619fc0a88169174a05dc0bd8f629f8f3f1c69c4f6b87ca3daa1a2c14f0689408e7088fb6a03f11f433f924aa03b11c45e750178c123f6a7b1d0ef0d7d19ee20a867b09a6351c90f4e858d3238d46a38f6282a719fc0a98b1f1ddd26062ff8e8513014046026838297bb16cc5ee4ff58d3636da6bbcd770bc93b16267904092f329044bc46839d8a0ab20ebc1ff03fa148401386a503ad119e34184669f970bbc7e54fed891246b27f1c65514c53f4e7e98eec9faf05340e582aa8d2b1a6434a8b969f770b947dd4fcb84e22f3a70bc2f11c2d39c673889f49f93162c243881a9f8f09648f449cd85d6273257dc4cf15f53eee0e189db1d8b3b141554f899bfa3e927c3c5ad10513e162fb8a888f3706d40d981ec884f1e6c2134edb83aa07ba5bcc5f705e21b1c5bc4e838bee0bc45bc4e7d8b1e192a182cccd060a330a734c14d248d39062b984249bf3133c7814af785162bda6ecc54307052ef61778bbc9b83082c64d4cff8a2233fa6b2c6551c6d33fe28b8612995f0db479b4c5f9c2223542c3852097bb0ffc31a4b1584f216cc58a4b6b85ce2d048cf8edb1a552bde2e985830c952b6e370921d05f5297606c8b6a937b20640fb497f85ea25fa2d6cdfd086513960cf813e851b48ec6c54161937a3e140b04197872616b20b0c9bd02c23b341464161851a26f467f895302c224ec261895507fe39544ad895708de13943ec81971f0d26f673e828d1bf2255c73a895b12b20bd4146819b1eda254a40fc2f7103d065e0cb828c90df42cc123486d82ba05fa375d1bd02550c7680b8828851b23a4375816112760564146831d1db2227c49688b307fa395490e895b121602c43a88d6522750c76375828d09a2255418e88b310de396c496431d8dd62bdc146c8e902b2256414689bd11660c744ad87510ebe21040b5886d12ad26f64c886ea851b058449d8955051a22cc20189590b6626f418e895a937b09ec6e0486f82c224ec20188e902b21bac52e873d1ac63a0c3a8895a90db1bac241886d10de2f724c8c19d1cd125e687d919e8e472c4c56d8101166516062e985810c950c7674186ea851b1c8c3758161033a))) (q (q (ReplayFast.packedGroup 6 0x3364207c36d06d2337c1d0c12f19a10e6e66c802b12ba026c64d8097001a18b4317862719c2337c67185391f8608e4638825184a20be65ad811117d1026e0068295012e003466c811d022600ac49e8a5114a625741fd83e9125e25247ba84a5096e12e41c9809b047e369c0a18382813700ac67086fb2091025e006809b011a025a0dfc12117d1025e04d8b23005624f400680f505f210440938097121a13fc6e0409799b20e8c6708c9b158600a452782050bae258404b81bf046e31c4129824f19c639d46ad8c56837f163c32481f11cea356a04bc3a107360e8c30d836110e221cc1e381bf081e258c3df86c720be1cd441480b3012e127a208c02b12ba0be464d8b23127a33641d1839f0c5e189c6708cd119be338c2a190ff1b4a395413c891e85f3003414a802b127a2c8c66c83a319c20e7c6688543013600344ae83e912920a2414d85e681372c8c015893d013633640d7c3a3073e338493a8cd0813700ac4978b231586026c0d7890d05f243743b98cd106d2336217ccac3005624bc49e8cd907460db467082b18c82337a0d7c02b013624f4591800d051e06bc2e9892f10e221cc66c812d20c20e7c7b38cd105623c6c4b182f5199a0bdc4bc81a2813700ac497893d12ba0fec66c402b801a026c7e08411023e044464d8b5b1f56003404d8fc10822046c5618f29182a0be44d48b7f005604445ad811f19360d840508d6b01a630c40238aef19a10be604d800d1f8210440888d3d05f23bfc5ad811b023e396c25384a913b2120466c8f290b02030c38c8f4919a20d5c3b18d488823003404d808d001a026c72d84a9094e0be420887f1024e0b5427fc0a7213910465918ac30052003404d8e5b094a0d8417c8cd91e52186c07a8205051e160409384ff19a20e7c20880bb0e6a1efa27fc481104e1c6412689b910023ec46d28de68137003427f8ac31bb2026a3b1c2390ec60e74670409b9e5213fc5618f6919a21fc466c8b23013624a41b38cdf1ff6241c0f490dc9ff7003417c8f2909fe2b0c7b48cd119b22c8c04d892906ce337c01987f1193603d410280bb0e6e35a47fd8c710492094c31d8ce29ff708147fd8237035630c27fdc1e9049913fe3f88c9b001a0be466c8f29182a3fec591845f19a20da443188651252238c1ce8ce109fe26a45bf816719852bbe577872d0f8113fe66c836901ea081406185d30472090c6388c3109fe014402a8d8b04a6315c671855f1a913fee17c8cd91e52026c494836d06d2337c6688583068d1fc617c829500190be600687f1011a1fc400682f91646376608d8be885f30be464d8cd9013640c449f8ce10c5e189c66f8ffb19c51fc617c8c9b001a1fc42408e5b1f823b442668cd920ee376408880c316b634f47a483571f5608e46a58ce119c618b4822c3c91295376666c8c9b164640c46708dd9208a07fc1224dd98bc648e46ec5031874618b449f47f195861fc459182f919363ca466c845f19a20da4498862f0c4e18b466f8ce319c23fee29c8555230a166c75b85e28fe302bc17c8c9b001a04b404d819d127e09e448c42f9801a0be4090811d0bda3f047a08cd909ea2c8c83084d1128241741e8906e85f3003417c8e5b1f82134408c811f19b241dc5ad8d3d16461d8c1d18ce10466454463888d104c2338a3b1c0e312710be600682f920ee1b8426886d50df20bec37f86fb0a8227b4638876318620844591811f09e91d8e56187730552079c6618b7f19be059c90288e285f30a24006c00d19360be483f88b485f3003464d82f90ec60344591909f115e22a46e090dd044a00fc67090ed0b4215142f58ed91ff62f4c45687f119a13bde058893e8ec70be40068c9b213e22bc3b18e5b099a33641e28b232202420481843c5878a0e7c67089e719a11d8e0068c9b0ec63bdc59147638ec6427e0068c9b20ff315466c42f9801a326c56182f901a22c8c08188af1152370486e822519c215142d085eb1db2026a17cc00d19360be4591907f1cb6129c2548cd918aa22bc16a908183fa08e40668ce1008e45da83fc00d1dee326a7b7c27704f6248277bcf2919b2117c62a8cd1115e2eae45687f1865a22ca17ccac3001a326c08182f90ec6120485e909e8ec7026c45742f9801a326c5618103115e02bc45b90e705f21d8c72d84d1099a41fc12681f70b122eaa3b1c00d1936040c8c388b685f3338c17c905a835f02bc670824d074a45ca006c00d035e03445918ef721020d8430d858f03ca077c66f8c3118ae00c44c787f10ec63dba840cef7035e460484051838bfe24528c0c0d116463ca466c8f6920c23344494836722b707ac66f4ef7835e03445919081001a2b0c8ad848119b246cc0828ce10c7a1904671873f070e116c8d28ef6a2b72b0c0d780d1164642047948cd920c2460a77bc8b10bfe22f21e2c3a319b106be145800d801a257449e88b508063362006c00d20ee034437084d10daa1be459182fb0df615044f68c71042230c415481e519862dfc561816724e2052414c400d840a0034119823f047a2c8c61881af1cb6129c77b41af98e206bc6688f29234506be018809903561da439c80b9073e336204dcf2920c23362006d15b2302070c8d68ac318e233841028c3104961c6c3b083c5035e024c04d80cd16b60034023880901d946068ad8ce1045e08c46188b23245e1dac3c791811586) (ReplayFast.packedGroup 6 0x29445298c3119b2026459190dd006202cc668832521de150c4f392750082337c23d836106ee14ac317891d211e1da43b58ce30e721e3c2cd89a9131e15b40498c570a9a06d4290869f22c902ce618803118aa0e7c05d87371ad2104204ccc9b00d644045ad8051139e3eaa035c051158601ac04c8545047a0a6c67182511646336460580b30e6a3344413847b03ce07641c38c5706ae097c1d185a118e1094e728882684a3151411e829b1ad601146388d7f03b22c1c5ad409980d62b0c028800d186233641288b23012e026466f825306c2222c66885370b0d02665618cd904a22c8c082806b00a2025c618836d0136026466885431185094e320853903c227b40158c5718e2097c67182891c3509460358051047e03440898b5b04a2094c1c180470a86034c14d80a1118d094e5ad8cd900a200343208e1b19c634cc1e4893907fe252a128c05100d608fc0688cd915860034207892907fe0a544984099805a26b45a4406b958601440068c9b00d609445918cd90166094c66f83830c5e0c94413847b1bce0e1c1ab809907460be42d0820a813302cc1b081030052014400684e1040a02641ce87370efe1cbc142807105fe05945874253958601ac1288b2300a2326c38d812704a60e94737820a874b336464d805104a6386c6718627158601ac1288b230166163c4874253958601ac1288b2319b202cc64d80510a8a06cc1028237074a31c46688325104e094c671863b0aaa43fc33785ca8e3733640598c9b0206003445783ff0b1e22da059c77319a20e7c1b489288133081411b80b3013231c21d1c545036631bc2f542f9920e0f9c484425199360944035cac3186201ac07a83a306c2336417c8b2321ba0e743b4911c85f32b0c03583a3193601441848361186200b40dd87690e620be21d1c06b01ea2b0c64d8c3119b20e8c59190dd0e36337c1b6891d073a1da238dd0dd164603d464d8c31005a1c6c1ce876903751c6e028853901ea00b400683f907da10141b4886710d202ec4838939127e334439b87390b8e175c2bc858d1e3635a43bf8db5128625045bf902b050a25142628dde874707dc66c8ac3081e003449483ff1262326c028863b19c60c24028884f120901ae5618c9b186200340358b2321ba040c45783a306c233641ce83ff0ed222dc48e858f19bd0e8e00688af115a0fe466c406b99360144006806b19b2315445783e707fe22c445b83550b1e3d6a035cc9b1586336462a840f11590146035871b03ca1c6c03581bf00a233845918cd9074630c4115890700d60034457840b051624fa38dcce100a22c8c66c83a300d62b0c8d9871b19be18a414a893e8e371c6c0f3806a8e37014459187bf19c101ae0288b2319c2326c1128cd9074640c4483864b049a07a403541c584aa2d6a035c0511646338464d822519b20e8c483824d2062192c29f806b01ea2b0c01480bb0e6e1e8457581c50b1e0d2c668406b993601445918ce119b231541d188ae80a33384006806b0e36044c08e8cd916b601446b58c7104ba076462b4051958630c40288205042631c40508d6701a6338c023870d19a11c6e0358ce1001a034411891ad01a208ec102805119b101ae0358dd900d644045ad803b2252326a035cc9b00d609466b5804518e2094451080cc80d72b0c64d8ce1186200b410f871b0ed21e8c3988a79193601ac1b082f98f820be253ccac319c2326c618821f0e361da43d180d1048e02848d84a21813a3c02467d0e52171231e8528ce2909f08e4855439b9cde2d6a015c02b032310040c840ed909e233a035cc9b19c233642078aeb0f8233445ad812f17d2337c3258111118d014e30e8a2080a330c453c8cd1008e14c4561802d0e361da43b587310ede1e3c1cd80510a7a151c66f8ce500d6330a028c04715863efc38c836108f601b4028805300aa2d6c62b81e11bce03b21cdc0f50802102c8a5839b0b8129e66188531158600b48078aea949f093c0ed8c56935302cc20080b8873b00a439c8731073a02ca445cb231586150c1b088c32372222a461cc3115860814108829b18e2338c2d0910f13da369c5ad861b19be14ac2a79203211215b2445cb23012e30c401480b30e6e35a43978b4919be078467c8c568f7f3364618822b0a622b0c0148105074602ec39b8d691a310e8664d8b2319b2041c1d082051b8207a48768cdf0c92026c7bf809516b50e863df852907411fc63b18c70845f08bc7bf47bf8066041c1cf9015017515de07d809a8a6700cc6178330874b0d845618103074a33842a281b300660cac66c8383073e02ec39b87a1066214cc672876318e2168487682370bd615dc445919e8ec7093c0ee8c56874b00cc11283a514f235b405d47358656179e0f383828b0f04141cf91148b030d9c1984411986214dc0198d18874307a466f439d800e2e821cdc59718e100ae01583ff2241026e1b3839f0a52445204bc099012a44f4638402b919e1014461400d801a0e74046839b001a0e7404d8097005621c443983a10b1e3cb4324834f0a86011c44d859b06ae0d642908d471b1619bc2f5823905a90e861cd800d0b0e0e761cd809b012e00ac438893d10e600344978411021e00ec66c8f670d6a0e748058cd106ce337c29c863b1a8e0f844f1805b002208e457e439d99b23384325839d074113fe2a18fbe88232b0c04b802b125e)) (q (ReplayFast.packedGroup 6 0x24c0188a23017101ae029802f001a0e64102823f04662c8c63881b50e6e35a491b81e10561014e0178ce1035e014c0358c7104260794618406b83ca3384618822b00d62c8a029c1af040a338c017825100a631c40ec923480a72b0c670802f001a0e640ec8c5704c6337c292861d00a60714591830520520a12182c02909a61d1c66c8361020a3cda142c02f03b2315c5288a531432464a131c1e7005d09465618c3104a2098c62b41c5850a0712131cce300aa33840d7821318e208ac5918205038a00bc14281130142098c6614285808e35fa131ccd919c2334457583690f4a3e6c399838916fd094667081af1862084c638822b19c600bc006803519be18741288b5b19b23f14321904480a72b0c0298cd084a32c8c0508113067d06be670802f00a2337c0d7825104af07945614251835e338c00683990b2a1ff43f9825118ae480466c425183b200ba0d7cce3001a0e642ca87fd1ad200bc6188b49158606bc63881df246906d60188d90835f00341cc85950ffa35a46188b49158600bc0d78c57245e09945918b5b0462267a0d7cc3116922b0c0ef802e80e308c4816406b823a00ec6a6405199c6014401a8c5680a300bc132826316b644ec666403583c200be64d806b00a200d4017839d046e3dfc0da406b806a26bc6188c9b00d6337c66c8035001a0e64038406b986200d4028859b001a155431d806b040a437460882a51efe0ecc1dd81b70daa184c37c8d3707ba34841938dce80d7326c01781e318ae01ac0288cd9006a00bc64d800d0732273c5918031020e02ec39b8d69035e2d6c0f18bfc835f06dc5288a5300b2369436d81ab19a20c940208d8b1af5014601a802f1936338c0288251135d014664d8ce32156338c02881af0c9200d466c8c9b0c4e08dc487405199b200d464d800d073230c40288cdf00e301c459183b904172e6c66840519936338c0289124838b09945ad41b596b6076c5fe4035805e326c6708035036a337c3158cd90c960714591810703b6315c12a8b5b116e04545f441c5993600d401781c519c6326c0178251006907160ed8c57049e31c40dec2351b5d06d601a81af83d200ba038c1070062209448e403580e207bc6188c9b00e2192c6708cd90c5a087c01a81af048e243a0d7c55f0b4e02ce73a8610806b326c66f8cd90c5a087c298800d0732338c90487d70a9e1ff41b083671ad21fcc668886b0ad6330c01a923108562dfa038cce1193633643168c3100a2315c0068c9b0732087c29881bd043e14c43b0876b0ea61dbc2e085011b063302028c1e3005f326c0068399158601440d78071040a3364084802f1646082c2d080b319be0db404a8d9d16b5025601480952406462c05a40b39586003464d8051035e01c41028cd9005e082c0ee8c5704ae338c7bf81c4805f04241cc83b919a20da40178cdf0c5e198c5b187a30fea15c4661923102ce0aa45bf402f805e077462b805500da1cac396876d0f3e13e41984071835e01445618c9b001a0e6466c810901662c8c01480bb0e6e1ce43f9872f0efe06d466f836d0c5e15c4142925300e106d60288c9b0fe206bc0068051193602cc18282371efe06d2182cc9b19c642ac6718c9b1586336408482371cde2d6c0938fc5079222fa059cac319b200341dc824319a20da40598383120902ce0ee8c5704ae02cc67141af80a22b0c64d800d073233840d78b230052089408180bb0e6e1cec3f9876f19b218b427e830519be14944d1430596460894014800d0732040c05d873b0ede1cdc38e8cd90c5a13f40ee89a518ad06fe73a8618836b2d6c0ee8bfc835f33840288c9b035e08145ec8daf001a29445298ce3181606d41db83b114321b5a0daccd10a5e2b0c0068399036a337c029d2050cc63afc02941b583ba44920d7cce11936336431681b5121e191c3258051035e326a0dacc9b158633640848ce10c5a014400680c7046a22dc638864b00a21d8c64d41af83ba315c059cdaf00d7093c63840519586326c0068399186200b4028806b1646437408180bb0133275439b406b993630c4016839907723364668853706d22294198820518221e9439987c1073501465618c9b186200b4006839919c2087c43587690e72014456a8b2280a300341cc8c9b19c230c4298821f158600b4435876b0ede1da43d18a5114a63364316810915d617043ff8cd10b2e0edc1d88c7114320c12006c06b0132079404c805100d602cc5918097186233640d783350742337c006821118e2443c5ad80fb0aee33442a1829b19c634cc1e481bf1161003619a8cd9035e0d84618809900a201ac0598b23012e003417c8907036a0d5420083c519a222a419e811705360f821d0ccd9035e0d84618809900a201ac0598b23012e190429c90ef13da3344638821103690cd666c81af06c230c4028806b013202cc5918031012e003410289a90e6e35a40da8cd121de0ac666f825f8a5644320dac537073e14ca0d7c05100d602640598b23001a49d40d78cd1125210141b382b1127d02ce11f8334813301ac028800d193602cc0da8cdf19b23154317809904be0d841d08cd106ee0e8c04688a9115e22dc10583e70c92388c45843a3816601ac0288c9b046e0e765278c7084bf02645918cd9036a337c059806b0ee606bc6688367125109460ed9124836b02cc0f4806a8167326c0358051001a) (q (ReplayFast.packedGroup 6 0x186c2a7432f8576186c07a83a305ce0b944a1904b01a20bec2f4918c85770eac1978965129a0b9c4b58f2905ce0e8c4a080f505ae0b940688911057609f493785bd07fa2c4c59c89330c7a1cfa197c2d70aee1b8419f82e51aaa221448a832f1e52256a2bbc2d705ce15422a7c0f507460b9447b85e9231d0eae17383a305ca0eac4a0896d12d6450c48843ab87560b5c249833e87570b5c1d58ed91ce224da1d5c3a305ae0eac72d84cd0aee0fac17282bb8aee03d40688b330a9e02c448888df122a0aec4894577928625044728945057624ea1d5c929126e24d436383ab05ca2412054c69b01510e8e2678e931a5a120c1d188ef074615dc83c819d1e520b9c16b88e111d223c432e84c91bbe47522aece7512d90e8e1738577074615741728e751a5a120c83c819d124634b424182d7122225b40ac86c705e609c40c78a7f129a17bc028455d9cea0e8c2bb9079033a0c3e79482d705ca0c3c255855d12b50c3e187839d124d0c3e2ae830f12290e8e696848312d615dc83c819d05ae3ca44ac8e7507460e744c5449386a60fc423b815901b61e9c3b88f070d52124a2bbc2df0ae3067c83c456d9f5a3e0a02dc05b1a690f2626483c88ad70bcc733455d8d8e0bcc6f783a48aa30e8c47841c1a01a07022a7c93b24d6242a1bbc4db135620541bb87248a9b063c48d453382ce2a1a18ec31d123114c60ac818e863b0c7426f43a185fe0e84477452b8b6a09fc6be852b0eb914be2fa88e68a571244719452984fe0a0c454450182b209e4294417b9456120c28084f9110e251429588f3033239140bc817b02fe05dc4ad845d02ba04e40a682a7109a009c35f89370ac60fec6ab89c512a114ae4a282d702b20b9448a827f0a53132c1778b15093a1d72280c9690d8e24fc16b82f305ca104448744fd9f0e137a27cc2d716f1137e2d9905e884f3d944a140c187220304762439d924a1b1c1ce8f611051104683982711d31103e6b180d722350f26265893a878b11a432e84c9084d0cbe1618fd90f2a1d3c3ea87931bca15cc23b865d09923984197839d1f461b9c8938423027a1a4434686c90cce16ec80d430f910a09c41618e61027a132432e8477061e0cf435987930f2a1a4434685731bca1f54211839d224e1ac4294836b0d92406a1d1c2c3074625ba1d2c8f111e6223446f43a382b241621d0c4e511e10e76264917c8737435c3c88e1687130bcc3d8433f91e23554479433d88ee0b0c0ac8b42866b25b42ff894c860b132432e846910550ade2348bb481ab166c06a42638a0a098a158c545048617aa142c0ed11b5098e28785ea84bb137c50c42578b42095a12dca07145a08744e142578daa342a128c42b077d08ee3358668845708ac591420b8222017c8b441df840a080a0dac0a1046a40e20d7cc6b219e2c6a0bac23b207105c610280ca817740a430a8dad1efe026a05cc47d090e1d1a05bc4a7102102d62548ff2816737d425b8c96813715741ee409788120ada04acf1d23e501c60388cda81272a6c5608213154901b60368cd480e330b41098c6c80db31ac1098c2a80d705d40b88460800f439c00340519e8a11246964003816e000c05d403186c20d2a017c0f501d100360db8d46800f22dc13b8920800300bc000800703ce337c0f28ac3001a0e640188b23012e00a40ec8c5700aa3364082836d016a462c036403183ca2b0c1cc83b903ce334466f81d90cc6315c3ce855124f1001e6188001005e00341cc8007158633640288c7100d62c8c0188211036a1cdc6b48d190a56456a035c1df18ae467411f899e80a30004028802f001a29445298233221e273c6b9803516b62c8c04984d7076a03ec1528cd10136337a01ac59b0c7a08cc68586d50db60f642f24007805e01940038c57006a31c412e806b16b500d60008051005e00345288a53036e08cc88789cf1ae640a45ad8b23004602ac04a85390aaa3e9c152400780a200042cd802f0c7a157c0594001800e00bc12b800d005e0144670803519be00045918525005201c462b8cd90c5204146574071805e0764003cc31001a00bc0288ce1006a337c0008b23006208ac1cc922f0ec21da43b68739017202ec0038cd9020a2b0c0ef8f1918ad00060008c31047601140ec8c5700a631c412e8d7f16b500060298c710b2e0e6410980711586077c62b805318e2084c2cb852519b218a42e087f90ffa1db46b4886b00023c62038c52507322d243b5876f22fe170201ac02f006a079c6184035801a00bc028803518ae01c459185550c7e33841cc822b006248bc3b48739036a02ec6388d4b18c633641e0810521f22b0a038c05318e246740298c7100d72fa4002825b1999014e2d3807080a300bc671805300a2315c1328b5b221e48da028c02f03b2014c671802f001a30c4035805119be06bc62b825116b6443c638821116460ee41058cd919a21e8c31183670fea263a128c1af21f9082e29583990772336466880390b0106be671805119be153c618852b00d6014c0068399035e31c41088b2307723364668862300720d9c19887a30fea15b20d7c05100a600bc8878b5b139e2c8c0ef809599be00341cc8ac301ee02541b68cd880d730c4029800d0732014466f852b00d631c40d78b23038b06d483a910c835f0e641dc820b19b101ae618805100d6014c6188cdf001a0e644e78d731646) (ReplayFast.packedGroup 6 0x18da38ac3ab05ee184c7dd8e631ed51bce16f8d84807b00fc01e82b48dcf0b7c5f446df88fe0a8473490c28c6f05343da44e389c63cd431b460981ba18220b4c1510cfe2e940b48f308daf06cc15646c990de093230ec61d1959040e54a8bc902062ba232dc045019902ce2eb80c7016517ce16f88dc8be33e2c73685f30be2196c32b87e68d871dcc82046b3966e2c5c3558b3c8d6348c466146a987d22e021c4c3eb07111a461788e9e87530ea46fa468d85be1eaa341c2df0dad025e07a8096832f1b7c0cb467585be3f5a337c11b16d919ae16f87148cd30b7c88b466785be309a331c2df0ce9184e16f82cc8b970b7c82645c182f63e82293c17b0a4d16ee16f89d68b6f0b7c6c742af85be0aba15ac2df05690ab616f82ac89ff0ee427f459782f638622cac2df2245161e16f877c80130b7c004457785be26722b5c2931205075e0db81d68a03114474244fd8b4e26c2272c2df1d1d103e16f82d487570b7c34143a994123ea20f1c1e311e90e8e17b90f285570b7c155415388fa054a173c2ff09c90b9632986ed0d7d02562c8809485bf0b9c0f140878912021a153c2f30b0d078e0bd82a703c62582153c2a703c60502153c1e305ae0a9c172891305e6415c15ec2f30ad50a9e0f182df1249078e0f1817b1cea0a9c4b141e383c60a9c0bd82d705be0eac4af891f09fa0bcc0d28e671b46254a0f1c1e305be0a9c0bd88eb02f6247c28082f302b21b1c0bd82d704e2063c2088edf0616252449e85ef0f22103c7e242a79cea0b5c26282a7057a0e8c172891512da11bc7e543a39cea0af415382d7098a0e8c172891521e2256c2328fca83c7057c0f143a3854e131473a82d705ca0af4479857712290af673a8595054f0a9c16b82bd05ca0b7c1d1890305e637ac7b68655244624421d1c2d707520b7c15e86c7098a0b5c2cb83a31245165e15e86c705ae43c425584651aca374a15ec4c505ae0af4172859711be37c417987d91f8e357a2cbc2d707510af626282bd05be238445591ed1be10af60bd82bd05be125449142bd8d8e13140bd82d705ca0b7c48181a311c237c423887db1ba61a6c6f28655239200dc6e382bc87530bc41d444f98232191a1d4c2711abd0a9e0bd83a912c20ea473a817b12c60ea40bd82a712b90eae0d184fd12bd0a9e1d482df02f613e448f41e39c6e3c5c34d82a703c63f321d4ce7507520eac4b74587861615ae3c887551ac637f4248848f1bb50eae16f83a905ae0eac49243a98752161c2cb82df0ad625947b682f11241165e17283a905be23b42c3847123761f646fe859712ca4664490459785ae1314476847123761f6c6f291c90d8e374c32a817b0d36371c15e81a3006e243a2b5c2d71c6e19547788de887530ea42c386c705ae0b7c7fa8e8305ae0b942b584aa8753161c27c82df12460ea42c3c5871cea25a22c3c4c51cea0b5c2cb82e5122a16d413f858712da3fd44ad84651a3a2f3c3ed82ed1bca38ac37386551b8d161e2628637126e161c479846f23761f6c6f286e70cba29844ad458788de0b0c2c345979cea165616f89268b0f3ab48dd456b8ad6240a1d4c6c7098a0b5c17283a88b03068c5f543a98752240a2bbc2ef04e240722b5c4c10b6a3f7c68e4551883e43944d3454f8cfe11f4777450182f60b9448643a3874639942de865520fa40f448c44fd827e247a1d4c5b507473f7c8e3431d806e300a187c7c31595021e0af814d010e05f20bdce7505be05ea15dc82d2346192a0f1c1e3057d05ee15d8eb7061e05ec4b7831d12d20e8c4a2892705ae305428088f2863b0aec187817b110e22241d4417b82f60aec16b892520a224841d1831c8753163414a8fb70d862a020bdc30f182a0aec1d182e520a2412c2f48c030576120c18783a305ca0b5c1d49051209617a47fa869b0d462e5427e817b02360a8a27ecdbf19ed0eae7c089668753250c47282f30d363fd41e486bd0caa36ec41488331ac647a412cc79922360964185438981b63c1439e80b120750c3e173830f05ae0ea41c488bb115622f427e88b687130ea418783a307120b944b780d10bd20e9448a438987520c3c16b83ab0d8e0e244908d7109bd0eae1cd892487530c3c1d488bb115622f417986c705ae0b9420888a887530c3c15d83a307521fa4794891709560ff41968cf1200220b435d43a9861e0aec1d18f290712256c3f4893721220ff467890011f6d042e05885b702161ecc1d440f981f229da1d2c0b11ef90e760cf8f40861f0e8c4a283a3115e0e2448c42bb85be0aec4b682e705ca0e8c4a0892305e625ac363891105ae104215dc2df1e520eac15d82d7061e305445e88ab0ad622ca187c3ab0dc20b5c1878927073a12aa187c2e50dc20c3c1d243ab85760eac173926111750eae16b82e70aa2249215dc2df0576248c15d896d07130b5c1cd42bb85ce3ca415d432fa2022ba215dc2bb05ca0e8c07a80d11206246449280b120fa16f459e8b39229e1bca15dcf2905760cbc17383a3128a24dc1fe895b212225bc56587c90f5e496c172891485770cbc15d83a3090a03d41c48d3d06aa42840478f4887130e8c4a280f512a20fac19fc0db23b90cbe17382d7065e35544ac432f85ae0b94197827d07110cbe2b5891285770e8c07a82e501a20aec481833f01620cba19fc3a312310cbe0cf8ae885770aec19786e10506)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x240c3dd926111be0b0c8fa8159122a06c473942d3826a243406e82fb1206200448a82d312221eec930865d22d6237a169c13520a22432130c135121a098448887510c360b4c4848135121a0bec13089110cd62454241890302f6037442b885505ae0fec4839107071a237c0ac84330bee20fc8fb8dcd03061a6c0ca846701ae34d4395835b1a910b5e16b80dc85a704d44868261122219ac48a82fb0d8e03742df853111bd09864818135121a0374930815382a6237a0d8c1830b6d054e17d87bb23ea2dc209ac135122206c4481826112260b4c48a815312120be4232847112161efc46f42f98d8e11648dd415385a6245448181b1026a244417c826112261b1c27591bb0fb237f438385ef1ac6393c220885710aa299c0ca841f0306035c485852d1a660f7c252815289d70374238846d11be3dcc48242f981ba243c20282d79eaa2412169c1b1026a244416f80dd10ae215436d82d71212405c48783ff080a241c482838d1f6234dc8468f7f051a0bf416942d78db6215c42a83ed07e624144878fdb1c1e1a5a130c85504c2243c16b8fdd0c0a0be216bc85710aa09844878681121634743f2879909d6242417c83ed0baa37dc48282d7213237ea275cd1d0fb2245420fca891a7217bc06b8d331f8a24141fc890684c3037442b885507e60ffc2028909120e241426b838d090e3ec4216908d244217bc485828d06722a245128914826b06c4270890301ba215c42a8261122619ac48a8123092a057c20f890f07e60ffc2028909120e241426e8089071a12246c08355070234dc6a28279211a14f419d8135023228f473e441f81ba0a74347846f10aa10c427d829512161c6c68e8a890fb217bc2ff90191e7a24221c2c4c32181098627080dd1eda24546de849483632dc427089030362237c0d184710cc21284275883f0fb21c1c69c80d70bde1c4c130890907be40a45d741b1920606c448984c5101e3db43ec87db122237f450e8d390ae61a6c24590f102be3d2c2f780d7057e242c21c8713075624240ee8d331f8a1afc4828fe3120d06c648184fb10aa10c4485841f15121f642f78d3902be035c389890907c2112473489e281bb14a448288a9036224340d0890323c61f641c280dc8a5314a448881b101ba22a42438673120615ac3ec8385834a435c48a91b5070919ce0d88609834224322b5c529122206c448680dd1152479c68e8609120e242c2058337103a243a294c1b1121a14a40d081a48a532dc40d8890d1152068448191cb11be3af43c78904870b243c29482ff05fa0a645de41b1870a1f9c4888f290ce615bc3dd82fb02f61ecc48181b1121e15ac18f47e7870a3d0479486728f8306c43d9d079120d19ce3398902870b0bec37088a904ee0bbc3d9891521ae1f0c1c289111bfe3ca43dd846905ce1c7c24883ab090a057c09c817d03c6076c34f82be870b22a417d869b070a1d46828890e870b03642fb8837107a20fc3bb8dcd04da0e143a847b3915209dc17f80dd1002243c14c87b31222120c6968907080632c2304c41f101e478c8fd91e71216244c4828911085a241a06ecb71121222a42ff80dd1192243206ec8a90c12237c2ff80dd05f61b1c3e083f10ade066c48182f30faf454c3e4c1810e151f0617d86c71ea210fc0c746098bfe23240ac890d031e1b1c17d448d87ea0bc4304848f091a362421e8f5c8f7f242442a83f507da0be4454804f12091eee794890a8f6b0b0c77047b385f604fc17f91fc8f3b09bc3ce879e8f632f64104822319091ebe8ac87af1896085c60947af841e08a464247ab87ee0fc44be47a7836e41523d2c0bf0722325a37ac6f5197a34443178d088f433a94629461d8c3a32a4659861f1969187630e86290c4632e230ec61d19551e7e51786270c5a34323cec6250c5e34123cac2f5124d1e4e143889f1bd91c5610a8c6887c7089c10a8c12879b3b9c1048bb286232e441888207176d0e8e08a8eff21290c5e18b821b04522f1218bcb8504462e3a0d0c977034108061168cba834336ac17b84e105be0ae410083a30342203418b86550d0a07640b091e505550e8e218816108ca130438a420185ee0b7c270922704020bdc30982b923d63a3416f83a305a20f8c1e6816112de22ec4a784c10c111e3e8f691e28f0b2b84571821b15b9053e23f814e840308040b08465098a1c5668e87db0ae61c52100c28705be0bdc30990a91cc608021e5c6c707951dfe05390290b5212f23bec41509a603148df477195da36a4604476f88723e220a7c14f23511db60c581fd15251dae6a18a1a812f302c7b1402b812e00ac46290d511b5170679485c08ec713548bd466382be2a2c30984fb05d619d40eb41918daa198a04bc191012d0436086911a812f025c4c983fd13310e160e78157057d0b8613d85f717b90b0620586c70582393207ec59112e22b640478827070903e68d780fd01f10a1e14382e08ec315ec8e9475585a21c74166475380fe450239ec07b10d91cee1ad87ba8e6f19541574735a1ae25a2399cdb121091cc6224845d02fd1cbe347865d0f0a3d32396c4b909520efc12183bc8e570f741ef835b1b5916564a289690b6625ba1e6d0f102a216541e682008e4b091412681ff0bc51c761de89cf077d16ee16f82f71d76411c30985bb063212d4513823304ad00f60a6803d02ed1c6e0e38085137a) (ReplayFast.packedGroup 6 0xfac73f843d1b1110b668e91e723c6255449f842d12611fe63c786be8fef28a43fb8209040e281a3fbca2d041e280a37ec4d10df91fd61118b348fe70c4c16647f18fe61fc465947f38412088c64047f1842e318218bc31717ce2e1c10f8bba8aff15fc29042d78b4e148200ac01505ad1df600a877c8ec700543b147a7802a1e9a331c0150cc51f9e00a89de8193005406446df802a1b7a172c01505c9003600a800c8fcb005447e47c1802a408a3dfc0151d911eee00a89dc8e9300543a4467b802a19ea03ac01500e91ece00a88d483af00540eb4695802a1a523d8c015203d140600a85008f3700545b5428d802a0a323ccc0151da51a8600a86a08f1f005471a44fd802a13f2300c0150c011e2600a8b968ea3005484a4737802a3faa38dc015233d1c4e00a8f6a8e23005471f4703802a3d4a37bc0150f351bb600a8a568d6f0054725468d802a1a3234bc01522691a2e00a8f768d1300543fd4683802a1a0a340c0150dd919ce00a8fa68c1300546c54605802a40822ebc0151db915be00a8e10829700540a544e5802a13922b5c0151cb9155e00a87f68a6300546a3452d802a3522294c0151a3d148600a8520804f00540134525802a134c20a88fe8a3b13248a345198a3231141078c808a3308a410b8c0e8a27273c555450b99a608b459644eb8a820ab2217c209152d105e6598c95045a2c321d6c28721ba03721b9cd6703710ca624586be864f28544e9821d147d0c961b685251e6d0c46176828706220372142c285041e422a142cc31042a2be2115c22b18622be41168c4a84570a141158ce0850b08a4142431186220bee5c8820f176d0a161138b3884c3282c50684bc84933bdc45b40ed849203b413083eb07ea2662130c2850493234c12483f307ee2332124c8d31196102c4ca40ed933603b42008996848f00dc5f9423f8bae0372101cbb71722084457441a7a0ce0372075c1b703660eb483580dc819b091c60480dc819714148564025802a06dc81b4023802a1bdc90984d10906155a00ec139055d005600e80cb002a409c69240158046005400e80cb09aa15bc42f8877004a34bc5fb885310ca3c8c4394025979a0072011ca2b002b007406584d50ade03ac26e83250652105c1938f29002a227c1b98c0b10e617bc23780230986125409184e708fe1f642178dfd02de11843458025093a1c0c444402581d6032c00e8f29002a227c439856f08de008c26184e70fb2358c77f80d7064e0ca41b988d903260bbc44840239142032a00ac2df0046146400a8203003a032c26a921a802b032c00e8ecf002a008c0658a09019a03740d380251e3d069e06e80150046032c50480cd034e0074794856f0862214c0d4885f05862f6a0d3c28701ba0a4c78f40cb9106032c0d38eff01ae302c2f7832701d60ca41b9856f003a22247c582f3107e37347b6911b10e62e7442941a78a1608fc13081a70a32178c43b888310d216cc1244261948a0072124c56f04c2144c285859321d2343a11fc50b034e14642f1801d047e2e74439887711063c2c43440cb8196217a11fc0cb10a6211442f91970add069e00e898705f6092406588730ade00745eb885308ee03ac28c83270a163b5c2f7885f110646ec3ec8dfd1f16222438885e510ee031c11f8279034d092600e84d301d60c9430b40cb8196068414385190a1617ac6198873003a0c940bd8bcb0491032e0d08287003a005401182fb0196495443942fb9a820072012c50b0536302a00ec01d0a3a0984285852d0d12144c2b5887f004a164c8748d12804b14b400e82610ad613ac28e850b0d1203ac1928a4b10123c3479282fb03d632fa00ec4eb0a5221a430280eb09d6302c2f78529100214c41308015004a008c00e887f10ca21a444486090d6d14a670090790a522ea2304cf8b1bba2b2a302c0eb09d6302c77f8399064a142c4048f25220218ec15145bf919e2f722dbc2df19c115be130887e8ad714b41308015004a008c00e888310fe197435b4531910614b629684eb9cea00540128023003a222435b88730342217c2758a888a5b39d451584d11cea09841928a091e863b44242852d0f1214a4429888910fe21a415188350bae09c406e452d913a1e22294c1111dfd09861308e75145509863c48a0118163bfc2f780d70a5216fc44b8eb710be214c444888305e61b1c13045298a52217c0d088728a5314a407584dd13e2214a294c52d0a5221ca296ca01111114a61798661094220fc38384eb8bde302a274c2291845116616f820c879b0f347e942498a32008c10181b8841b083412480dc88af1ec45ec8c67042e32ea20fd10909d10bee423828701ba09cc13a884a849708e479541b9849606e406e42f982721cda16bc3df07c20e4c22d835b18bd0b4e69b8e7701ae17bc130c457223504d66b1911a81bb04d448180dd05e22dc209ac1351b56245209ac2f501bb04d4304826101ba3d02130c0dd04c2243c48882d3121a0bec2b787c10f750b4e0d0813481bb04d406e819d0c11098609a8609132203720a9c17b033a0c7a09ac903026a2434130891101ba30540a9426184c217bc09a890d05a624247ac84a71fb6460a130c135121a0b4c48482611eb2342425384a901c62d947bf840e85a7098409a890d05f61b8416982d71222120c69685e92096341a16bc2d3121e04d448680dd05f6)) (q (ReplayFast.packedGroup 6 0x1df4224881515b50636239868f0d8e132c2098acb0f8637f424f87cf031a3d322e8c38d0ba21ada3c2c79f0f0a08847ce479f8f0a2eec1138b848f3b05ec576877124c6011c77447978b4214e41d1478386b615e47d7426384c612aa3bec3e107be1124817473984920f0216ac60905a91cd673a80228d9728d451b84bc8adb2ba4601822517910b5e2aa82d681231a941e1405b80b615b4048405b80b2016a21bcd630fb21d6c3dc90bb086e3cfa1cfc39f0c4e18b468a439f9a0e188468442cf873e0b3a315ccc5162e06ae083839f03561da439c80028797249c4928919123e0f2c48d461d87fe0fcc49c45939e823f042c941bb805a06ea2f9c91b04f2252a2d6c5450ed914961d285f2894334742d687d8885b1a0435d438f93a2088451e437387820efc2a2838f05a50d0e1a1894907de24ba1a1c40507e624aa157c61d0f3a18ac3cf42639246249428e892684830b7c78f41a184c635620b0cfe9074505560948783024d01262698343071a423487d84dd0a6214943be86ca8047008c0d08160804724844b48023116e031c1b989650092259c7fa895508ca131468e87db0ae60eac3ec82f11f8e357c16c81c2809325a401188b7018e0bc41b989650d36090443a86790daa0ab4157804902723b3447684a102b2063c0b18d9f1066252c3048931081e1a94704895502aa3d3c20d8b83127d0dce17884e110ea11bc7b6849512ce13ec21889550982347454487d90fb617bc2ff90190ae6252c06b83ab03f7071c4f1402392d20bc40fd802312d20dcc4b28f6d0586259c476843112aa10b468e43738d360dcc216c7350fb10dce0118d1d1b6e25520fdc02312d203d417881fb12ca0dcc3fe41fb81ea07ec3fe43738f221e5c6fe8e1d085a2e4c4b3402392ba3ca44ae82990045081610283728edb08146c640dd8eda03723bfc2050efd1d8e3b180dc8f4f1e9c06e46638cc603723b8c2050ee11cb639680dc8193032406e485796be0372364c6c901b90a1e14380dc8d871b0c06e4263840a098a42ac2051f7117ce2f980dc816702cc06e4853840a2302427c2051d71030606080dc8177081405d484d840a387a12bc20504ad08ee102823a9097081470d4847840a3e6a0cbc19701b9211669580dc8f771eec06e46758cea037203ac07501b91ece3d980dc83af075c06e46958d2a0372419c9db01b920ae1028d7685d70bac06e4829939a0372412c2051ae5208e76280dc90432bdc06e4705840a1c1240ec2051ebd004610280108d5b08143564815840a388a408c2051cad203e10289e0901b081468d4789840a342a3b0c2051c41029605280dc8e4b3f3c06e46f78f120372374c2051cdd1af61028fc2854b0814152429b840a0a6a0a1c20502851a9610290288d47208406e466b840a19aa293c52701b91a2e8d580dc8d1308148b345eb8d1603722f4c9f901b917961028f7e8bc308146b345df840a3fe22eec2052139176683880dc8ba708146ce45cd840a36ba2abc2050aad16a610285a88b8f173406e42438486037211ec23d01b9072e0e580dc85d30ba406e4235846a037211cc23901b908de11b80dc846708cc06e4231846203720ffc1ff01b9070e0e180dc8ae3171c06e428f851e0372145c28b01b914062ec80dc882308142f443a3840a17aa069c20501a5093612680dc86f3177c06e43338bba0372172c5d301b907360e680dc848b091406e42d3840a1792144c28901b902f605e80dc8187030c06e41fd83fa037214cca8301ea15c212ccfbb01b909262f080dc81a3486406e402382c22574063825912ce21d40bd80d100462592068c95508d224fc26380f51ede1cd43e183ab03860374068829904922c4a12cc16112ba031c40883c912d2255407a817b05a62594241869b04b2067c5f484f105b2129c25480dd12e61af433e840f0ec21e9a169c2f30dc24664234851d1072208c825425982be121449f895509b61a6c71b8f170caa158c29d825902fa04e483286a312620ff41968e0b14b2389a12cc56309b60194199893106f2094692084ee804719e401140c7901a257445b880f102225a445b88ed018e3adc241817b02b20bcc49f89670d8e21d40c7894b04a2037416c841084a31a6c233816303860a244ed87250cda030c05e868b0c121a2420d86a50f4e14b2063c9691d6e259c36382f302b209448f491f70e0e20a40c18491107e0b4c6e682d92236037406b80c70906133c4b4817b09b6070c1448259048a18541c6872a84a305642418e3d099e3adc4b386c710ea136c2f7825105b2037406381c3051217cc12c85df0b9a06240c5878f05ca0e8c33686f684b3031c43a85f30bbe17340c7850105ca252c8e2856e84a30bcc75b896704a2124416988291066358c12c42d38d8e1a6c0ac88750906472437485af0caa0ab47cf818f1296058c6d0867b15f5094675b89670d8e056417984cf0eba063c138894b01ba0b4c1c689db2356031c128481182c22482407cc1512b9203645b816112ba20340cc896511da24844b4801d85e645ac81f86550e9600744f5480d82c216ee0918964874b031c06e416192ba3c8424b89690b76259c36388b711da0584724896482c3259c45b828701ba120c7fa8e3b0d361b040b086550ac62034786893f0bd203441d2480d916e462449883331bc224fa17bc2f70c251ff6003830c8ff7) (ReplayFast.packedGroup 6 0x41e4143819e827b133c07a80df04e603d406c80ef1df104d6031802681d30d9c1b68aa7041e2a72067c0cf1406283c1118a06819f033c10d82291471033e524821f1459019e2238a291492084c503406180c2133c06f838d050e34b4224881080c3002c07484ab1002002c033889900c2033c0db8927124a22ac34786c71a46055c6a884cd090a054434387bf029d03a60748061819e019c030800b1e2e248a074c0671132002c49280cf090a019c030800b1002249c45586c70d1e197420e83c908d2435c6ff8d230f86126c21f842312320634195881b122d033e067800b00ce067c03080e9115504be2528e8081d30a2c07480a723d645c442240e981fe421c86340cf80ce067c35288110193112427b406780c205ec14386a5102211241ae84f71da213bc5f883df0b4e019c1898e7880eb498c1154067a4c6192c1d1854521b9018603082870d4a3ca4408844906ba13dc5f8819b07be178464e82b280c3018431f877d01be029c25281d080c32264400817b00c2019c03a80a721421b246d2813480eb01d409783dc80eb01840bd889900ce01d422484f7033e1174364800f049a4214021817c80eb20046d2877c80cf1e5c3ce40618016033c0e186a503d220441ae8bf101f222aa005c00b014e019c03a80c901d201847c881df214205ec09e81c30d9104f600580a700ce01d407480611f22077c14540c98016029c033807501d201847c881df23d60bfc8b88233046e032409ac1d1025f129406fc4ef112613d2064c8011b4a07c2033c0670016029c267838d104620947814075825e0a3c06480751e5220b407a806705de002c06b8c1501be04544168067078e05ec09e81c3026904f666c8cb1060e331a09ac135194e334461d83070c5504d630d813518462aec58980390a6e0da41674135826a30c41838c24826b18ac0d583071645037e0bd8f4101bd04be00586a510221124097811909ed04be00580a70bb9032679480c881c3182435b40c98016029c06485e5104a190a064c28f019208dc32540c98016032407084f681bf0bfc06f90b308ee11d449940e1851e04540fb40c982f6019c147800b019201d417780d709b611142318483090a037c276864907ae286464f8c3519d22c940d58ce681bf0bfc09690b300ca05646948195128224cc4ab8759065a1d3c5df8be1060e05b2064c07500ce002c0648773014e05ec0ef882515da141c08c85ed068d032603a877300ce05ec147824d0cd2468a03ac00b00ce029c0db8a4103be01d408a8fc080eb0a3c5208481100205ec83688090e22147c026824d1b4a1cfa033c00b1486019c24083551012011c7868e53234204442f640678016290c17f8067099e0e3438e804700ea06d46a6921500160e348f584cf0e3a17b490881f080eb04441d285e52381019e00589cf05de029c06b817b036e366408880e71e823d0c2f6811308be019c32285e50bd613ec17f80750792048c4b54067825e002c0538d99022217b47a18f411ad6290c4e782ef01ae05ec03380c300861a942d48c1710220b243e583d5097e01d2033c12f0016029c6cc81110bda3d0c7a080e71486273c17780d702f6009403384bf00ea12140bc407585fe42cc0ac8123032a25ac4a0893312ae1d5c23a832d0ae62fb45f086e30845019e00580a71b32044427a400b80161a941ef85e1001e17341ee84491a62127c03a80670c7a3ca469683490546250a033c00b093e01d413886a51a6224d40fc83df07ba112422d85cd00ce0bbc2f080ab0b4e113c87d81b7019222ec5a8879f0596109a064c129033223c441a87c112d501d60fc849f00161a941ef8d3107ba112422d85cd00ce0bbc2f786c705b209c453f406790020bbc2f7817b12de09c416c806712da37847948945172a256c2de9091192218f4667406785fe200418587910eea42fc45e926111e60cf403291c28017127c17f8801036e0aec22e845b06ba0d541459051001625b44b7813f00ce133c1c680c880cf25b449b82ff036e25143cf88bd24c223cc16181fd00ce052c4ad40679cc204e4345400b90020bbc82882bb06aa0d4424f81f90f76002c347877d0bde2d7441c883b107a20fc2b987771b9a3ca43e790bf061e305445d88af115a2b2c459400b8f76414414582bb06aa06dc4a089330f3e22e4005819909f601d2005c2ef20a2127c4b587bb1282132c15d835512660a2c1ad835d036e23bc23a81fd03fe0b1409a80e101be23bc499847502b225043cf88b909961b1c43e887908b611741628d631bfa47a47718f4b0bf617f40c286930016052c4ab400b899604f43e687c70e5220bc033800b1e6619642dc413d865a11d42658425084604f487542c58f86139412c89568297052c1628377024d1f3e0ac84770fde3b8a0a7c151029e3d1a3cfc2770f3d1eee15d835d08920bfc0db84cf071a38f4064c8571046067c27d80c88f3f03641fe8b528e9b072c12642bb87ba1294277848508f21204231844d08960f742528f5907c2181c1ca8d35093e20040bd82bb09e913f603483fd065a3e3456642bb8bde12e425b82ff033e0c3c16884fd05da0aea187c8f311e223bc47188e911ca47a418744fd858625ac4b68957079247a43e1825885770a3c15d8efd198a36fc1e48159051e17bc0db88210f7613f409b86550272349c3a6849d12b6397c4ab449f9da2))) (q (q (ReplayFast.packedGroup 6 0x23ca1bbc2870d5a0114069809f1ad614b2188c9cf050e0d1c16f828724c6047c188434785be304218dca9f041e2aaa0bcc179043610bc54c431186220c6a18cc50f0a0a0c6218fc9f713d208a44f9431988fa0b9a076c57704ad00ae0768d3300550ae661e822919f90a165c58bf304522f8a09ac453089e106c09a406388921134031406d80da05ee0bd8217045230320bdcc7b041e30fa0a9ca97042e2a82077cb2f042a31ea03ac28700ea03bc0a9926281df01d4143817b21b901d624b826f015a1a9c14380750822203c72a82850ac64614425873f01de008c09e8a5d115e22c484b8072850b0a1c03a9263015a05ec142916d05710a1614390cd050a0a1a15cc287015a01d4208926309a205ec26d86b10d661be4259828704ae0d1a106c4110b3e3ed42a0920c80eb0a1c0bd807483431a9450c40718a3201c2056c0ad02f60c7a0b6c5a10a8a0e8a056c16d041a05ec18c819d01820a1c15c8061015a168441280ab22620b2c1b283a3034214e4324436589a2103476842b9833a0304143926302f605b478f420d833a0304143926302f6083403086471602169c898861882db0c4c0b681d9057105b60b6819d01820a1c931819b02f63ca41158825193a0aaa0b6c31302d90d8e10b8b38850b0d1c1428b04868f0f8c143434589a20a1c26d8a11131a095a18fc293063d0cfe24587448403326c1008b1285f70bec5f4433d9f92162c2438de7008210841d4890086570bd486b87d9218212442478ae686472fa4601822917210c3e07a926286170304931430587160f9c17780e3086e06543c0843f23290c06261922880373ca400d42e99e5201aa0e2c21103890b9e36b87f885af0bbc3ca410b8502042a15dc57b1db50ade0db82d6848b05ec37e41978ae2065a06ec2e901b9042e201810a830b0b64295413da126008a035c06b00ae03d417f839c80d7006c02b80c102f601ac005813d11d22394471832d07fa3e5c67880af23460b9a09ec06b0036015c07a82ff018205ec09e8185048a22644a14245858611dc3478057003605ec1228863126a13442e582f104ee1a8474885aa848b0ff4663418f9e3e09120c2c96b12ae2504499916f0d3904f600d8057018204f40c2895709fa24ca0c2c7b500ad04f602b80c10f6a2502035c06b00ae03d417f80c1033e04f41d0818511c904f600d8057018204f44948493128104f609e8056830b2b6c1798388827b0fac5fc406b8036015c49588e7129a01a414c401b85fe015c07a8fc1033e1fa40c781850576006c4a3894d05e604f200dc18f056e0b647e08e5b094a128c240805701ea03040bd84db001634c4520835521f6006c8508e531e9201ac34f87110dee206c173c82703710ade15d818f1cb612fc4188fed128e253418282b70d56377a0c2ce5b097e3b64060893b0fd2061215dc18f0d8e0bbc09d418f9db2015c0608943031e253c1f5894f01ea0cfa0c7cfc100ae03d417f8fed033d015e8288056830f12a4253840e8277038c2ff87d680af04ec0c7805705e63ca460a88e910a20304472817b030e134476c8ed10b9645bc4718449065a33c41f288e700161a847c886f90e36103c25c90fa830f23a409e88f08277063c06088af05e60bfc44c8f29117604f445940578d1e0bcc81f88172006158c16181590e96429c14c8065106a09bc79486490bde2d7441d883f1b9a1f3c88d8ee306a20c8c02b8365030e41ec430813b1259063e45c8c1511de056415d89331db2396c4b584a709521b1c207818f0016253215dcf2912ae03044a082bb0eae15cc02e82f908490aee60a88ef02b20bcc88d8ee301ae060c15d894d0016103c25382cf896e0b1674084ee85770f1c38b42b394fa446a151c6070f050a660ac82f3207e475a126caed0499084e06c80e311ad04f609e851d027216f43454185928625042348485030a06644578849233206ae41c818d8ae609620c2d1490279052628681b30a360e8c604413d8e3e0f141808e96818303040a4813d1f3222aa060c149099e170478a8925031a061406084cf1e2a05240d584ab1cea084c78689168427056432e84c9082611dc14a87950fa61cbc81f83631ee106ae0c280c102b2133c78a86c70292216c024854c831b37840a484cf1e2a248a0c2c13d1cea22f40a48e75099e3c544934149830a030473a818d052a37844b682c3029217044b782d902f609c4645418d830a03042e08de1031a25ac14a86c702920b6443d84cf02f605641798271031e3b7c3ae8bbb129a17bc0c180491e1a1c0c8818fc50ba21d1c0888aec831b05240608271106906160a480c1027a39d46f085c1117222ec45e82c305b23a6a0a4c13d1bc217040a480c102ca22e417388ba8293140429240c182f606ac06081491d5e1a8a0a4c18d018306ac0608149030a04f473a8de10b82441c45c88bb117a466441c857309f622e410988b308d209ce26482588427210c1a2802703a3057436f41ab8292061409e8e751bc217040d59107117222ec44688bc835705240c28e751bc2170447888f3111a23ba0c6c13d114d052609e84cf1be60524453418591c204f488388aa82f32ac454c416d82f60b3209ec0f5099e04f41c68f0d05320a1c6968f29089234d485085df0fc5016e1c684cf00b5053e17a85ff0f921c220a5c28b038601ec8b0413d81ea04f426784ef090a) (ReplayFast.packedGroup 6 0x88c274421985be0d8c10c431398fe0854599430985be135c2eb83090ce21be2184c2df0bae14a475142fb8d563222068c2df059a0bec06842cd868a135c3948e2d01a20b7c15582cd06260c222ddc2df05f50d1675a834486bf0b7c6698c79041e30f2101c1a304050d1616f80d118221b34068834510f60b7c86c811f02450d1616f86cd068a17243a2858701a2135c36a86f90e36436435b83b307721cbc062811d023e365c35090790c120d7c2dd81e11baa1a8c0118381068516ee3508383068616ea366c2df0e8a03447448c108cb3047c32c434585be1d1406681b901a20d1416f86cc8e8b0b7c06885d50f5d1d0e1c68e248e7f0b7c5f1472f818a332c22787e48e530b7c3d780d08d9b1b3406846b78d6e28a2000c2df00011c5e16f90d88e2b1fac4ad470f85be26ba171c2df21b2209405586a509ae1b541d6822713a60b8a381cc83042a2cda076c2bf0a8a03b42bd46fd8402115e22b8369155e082455d449f8402115c1b38cb70412320a22bcca7041231da100ccb1041231fa056c0ad1cea127c45541bd85be08040de84568dbf0b7c56146a985be326a17fc2df18ad03f616f8c3080f713ec03d40f185fe22d203ecf0d00a237841ec80f0807b05b40608a5a804b39d445e805709c2031c75588af004a437c456803d0d3601f45a288b280fb3c4470386bb00ca04e42b18de2807b375c45d8e75117a015c27080c71d5622bc26585b30d8e00f2012cdd7117639d445e805709c2031c75588af099616cc3638025007b19546cd402580fa375c45d8e75117a015c27080c71d5622bc2d986c71086384c706803d01fa009c01288b10d52390a012ce0d1aa636c425384a9004a103a07ec26f01f90ea616f83a92191173e2f2815486130b7c154830921b90ea616f83a904360884579451d85be10643fb81b70b421482184c2df05520c220a1c5d5047e0114069809f0a3a002493181b30b9e07742c78f2d011a438c44d814306ae175a35bc2df1426083c52846a382260474031453396e614cc5dc46a185be310c66c820f18fd1a7e16f8be4879b0b7c1e6469d85be115a15ac2df056a1eba18bc2df034a0c5a15ac22b0142211c15a432385be0c8a349c5cd0c891a1e16f87ae8ccb0b7c18b465985be1b32115c2df04550d8e1b18c85045a2c121b1c21506c518ae16f82008c3f0a2c0fb4619880610044ae45fd9af636ca2fdc28903ed081e5db8b91040e2f222f1c62d17911746325864710420ada26fc4df1a7e42e22e5cc930e8632622e0c50d0a36178c24b444b88963fda2dec0c1002116e62a0857a8b57007c35285a9031212f22bdc5a105a513b63298520840313b4100457784422cda0d7cca704422caa077c1af01de08b410b8afe885b30dc566423b8b9208ec33c842c829306dc0a4456b844229d22a6c223045a29ba297c209155914ae4d989ef044227ca292c8271e1e1d1a238c47108de23ba28ec5d500551466147864a8a0b09e44b344fd81861d32276c4ed044b089411085b689db2ce411184bf85be2c8a24fc05711790c760d4831c89370dac681439f873e32ec65e861f196101be016806f2221125e0d981b70199124e490891907d2246a1d4c3a91615122e3d58985081225ea17ac2f5027511f62f688b2807f00fc8084153808a2152049c09302a608a41078aac889b310c1138b32888f25ac16c8922887f15ac38744378e2a1aca217ccc9045a2c5a17fc8bb05fe22f2213c22713a108466268c8704222cea211c0a101a510863588413042e320a20ec215176d104e7ab83e79a2e1aac687425b83d61b020cec19d04b608841138a0287c71ee41e943d78b4e166c06642ff85fe138445381a5027e22e470381390e023b944598a890fd617dc32a922300450f560af8fcd0556076c054407b80f6009a1a2c11f1d110b1e49b8a89125d0afe0ec82c683bb114422982bf089e11140ee81db070d0c56227844522f10a5e14b89c31396088c4df4297852e2b445164297844208b451c426583ce1b02109c2211d0d067614b825a83370ffc20588ae80570b7c14382650056066c78f4075960601d4588419b8056084c18a87f280eb0824590402b805601d4109819d050e066c93785a1068a0a1c90983a2833700ac0cd84d1050e136c13282e393a2095a03ac075015a43b20cdc5a1050e0e8c2a28541056a00ac2d08287074615042a18a4d0426066c64e8824805716841098265050e00ac171831507461514158402b903e00aa1d6ca13142a12f214bc9bf043626da015c29704ca43b41d685a1050e104472a920d0a8214e4876880f04ca443c90983d524de36b40158b3287ab1ac43598227184a313c3558c48852f168414b8287241a227c1d143c5878a0884317862519ad0f161d486231932089c61043a99926089c60d4297852e0b8c2a2826505220eb214bc265050e104414b8545073b0a1c158c2df21b9084e16f82b10b420a1c33283a30a8a09943c282b10b420a1c33283a30a8214e42088265052e18f488786a507be484c14388f924de084a1bbc21b15e10c461888929080e22ba188c40107f222b2109c21315ad0ac614382df04ca3c7c14382650522499c5744265850e498c16f83111ad6011440e829106ee1e4c158859b000219240ee826504121e8465e426598a22d3c1328c8686ef0a1c188854505be203c1bb43898a5e)) (q (ReplayFast.packedGroup 6 0x17b4035d00900d50cfe2718b7908660b6441c857304e60cfc459427388d609ca19fc15905450b7620188a48547371421940438056010c15184e305ba238c0cf80f500ae24c42e88933067e0b6475b8934867f00ac16e88e30086067c15dc4e301ea015c49885d11266120c431869b1d6e24d423385f723ee060c41981c3051219b415d87a70a590b7602182a3033222b41cd893105ba24cc19f84e3018224a417988631d6e24d436382d90ff624ac71d81970add0b7601584e3115a0364347814f05ba24aa1cdc4e321ae200c06c8277090a0bcc2fb839b12661a3c4bf8691030607e43e98935136a34b4494439b9d6e24d4054919b039e3a82021c02b09c61c040218385126624c42fb81a3058e05a449642a389c60e6c1518f8112610a8e27182a315b6015c06080f51252498c05884be8737138c2f4892f0bf624c402b839b09c517ee2718b79126917a627189350d8e13841c28e83126117464e084e28ab70a2c32544e38056245a021c4e3125e156c49a8043126210c47c2892c8ab729a449744e391c627040218930892b16340e1861e870b39d40218933070a3fd44964385925e0a8c49a89370d8e11948dd83850fb224a41638d390bde035c7e282f512550e1623286c7098a46ec3ed85731bca41cc12c42a3808638bc499415585e209dc92c40438d4e39d40218933125e24dc19588ac808724dc49984e3005624bc1798f6d126a048c24a82950546010c06b81112032197c3ec83851251010e015908d01121b5443184dd125e05541ee83df1faa17bc0218a890c12382449642a385e60a8c7b6893510c612941c9879a89c724cc49b892b07431a3c071814e868700ac74442c1805606a215ecbd300563fd40d290d1057a25ac8e58ee507410af617982bd0e0242bc181828b0582008a186d0d711750c1e36a82d485bb002c0c380de82f31f343da836d02f21fa214ec02b03521b9a143c02b0fed06ee17982bd0619056e3a18d751f89051e0ad814702f9069e1ff84051251031e1a1893112960fb44ae40b384e202cc063826f038606ec11f85e9034e19c42e841bb84f22572063c02b01660b7424a896312c20bcc43880f504de02240e1872503ee0a1c2ad8279018e06ec2c18197060e14842988e670c9e254a059c02b05ba1254237839d053a02cc4b791c7098a1f6c2b9815f01120a8427140b38166251426185fa853b0a7416e45fb88de139c3ed85730b7310c4271c25912b50b7601581a504de0c0a0ddc271005612541798089053a070c35b8abd0bf630942b1858f037624bc3b384730f1a2df436382dc853b00ac14e8494888314c430487a7081d0e76015839d088206946ae829d85e6022414e868f08de070c15688190bf511061ce86e705e6008c14e8f6d0d1e11bc41981c30caa2e4416e86af0f161594899439d873a00ac0118123117a0a0c23790070fb2358c09f896f05de03648cb9005032a23cc24884411d7a138c49b439d805606946ae815f01121a2c41982a10272195438a438f856200ac0048549048218ac2bd85a109ae1bbc3c48345871e1d3a17bc20505110a46352840e850f25844b189490d8e0bd2015c71300560a4414382e38e1e03f210fc4d7043e0b8c3ac42938daa273c3f79262805700ac38982870d0e1c4c143881f00561a6210fc34501a100ae389828700560bdc10f85b90559087e10f82930e260e72015c02b09ae1c4c0688587050e087c1a2c25705c61d3a17bc823043f273c17b40fd8d520d1410f80fc868b0d148b146a98d520d1465d48238e261c5c143481f8142211c15546ab836e1c5a34cc2870e2608aa274d2630455108635d86c10d3215ba209c4b9081d0d8e358841306c613a435584209037085463247fd897a1bbc41547f996722da407b8ad28d03133c696838d08f21f8a2e5c6810f1e0ca216fc2df0b9514ae16f852a82930b7c0a4423b85be08ea2e0c2df0b8113f616f84fc8fef0b7c587442185be1082181c2df0605104e16f841280eb0b7c03a449785be125a0bcc2df02f1067616f819c819f0b7c06743c585be0f12077c2df01dd1fce16f890087af0b7c1eb428585be0a1218fc2df063d019e16f8066867b0b7c19e409385be024a038c2df00e101b616f806c841b0b7c10642d585be0b523f7c2df1d451fa616f90f48bb30b7c2ec41a785be069a102c2df0409142e16f850a882f0b7c20b40eb85be03aa3b1c2df0ec51dc616f87708fcf0b7c3f3475585be1d52271c2df09c51b2616f86c88d870b7c36146b185be1ac2059c2df0165094e16f825285a30b7c16847d785be2bd23e9c2df1525029616f80a48f9b0b7c60f47c985be289a126c2df04991f1e16f89d88f830b7c8b747bf85be44e234bc2df0d2d1eee16f90da8f6b0b7c60e47af85be287a3d5c2df21451e8616f9032831f0b7c0c7479f85be39e23cec2df1ac114b616f852c8f2f0b7c58e479585be2c623c9c2df157d1e4616f8c908f0b0b7c5f046fb85be1bea3c1c2df19ad1e0616f8cdc8eeb0b7c61441b985be06e2066c2df01991dce16f8b748ebb0b7c523475985be294a3a7c2df14a11d3616f8cd28e970b7c649472f85be2a32394c2df17a11be616f8cd88d9b0b7c66f46b785be330a351c2df16b5087e10f85b68a5f1a8c2978ab88d47085c1118aa28a53153455c429785be0a5a274c21719110d8e16f8f56868b) (q (ReplayFast.packedGroup 6 0x246bd40378052003401b80ce801b00a42e28543006e0034038870f021a1aac3c785310556012c049825b00fd043600680370d5600a42a1800d0baa14c415686691b9501c63208070801b00a42a180370182043414a81690c9215e4006824082d300ac14a85cf048104360148543006e04343a3816904820b2c34141798d66084c35841698366163c0ec81e50c7a05a4298416f8d661ac410a843705f61c0a0b4c5611b29043601483b5006e030419b8043021a079c0f28169204a3a740158049035223e20b4c02b055235e40b4410d895a12cc086824082d306a45ff8a9506da2fe2086c1a10d0500a608680290b1a02e47db864b04ca19fc0f2844b0e8d00a601b810d0c3618ac0ec81e703ca05a425f82ff0dbe1b342db86f90052041419241698056043401b80b71d8618ac0f3864300920024099842f02d208642f085e50b4e3b1c26987471b9634dc0df41698d6608b41f3410d806e08aa067c0cf13a628541138758819f0ebc04ac22b076a35ec1d684270e9d024e2438c8e80ff3a9c6ca842a80e31c3c05b4067812601b41b68070806f00dc1dc829500ce152c29e86930199019e1dc803700ce0a543258579001a1a7201bc067095a12cc1dc83b7018201fc06781b50d3a079c0ec81e5021a00dc33f80951fe100de2a5804702de1afc2d1844b0e8e05a42ef803682df1634173410d805601241b182a91af20c7201bc02b035200dc81a8b47173d033e03f81b507721a7403f80b90772079c06783630091033e03f80b900ce0aa432884290fa6078a03fc3b9008e1dc41dc80471a9a1a1a033c3b90762011c1db840d021a113c20d84150266019c06781b701420ad40138ff100fe3ffa067c10d019e04ce20a81dd0e8d033e1dc80cf023e0c7a086c02b07620edc00484bc8217135433b8e308107022c021407d82f201ae1c1804280d3129425b86fa80b715bc35d89730afd013e5ff8bf906ce2fba024c4e3066a2534024804f00b62004174896c80b701ac45c8965009e23bc0248335129a01a478680430812016a034c4e30092013c477896504f201ac45c8941080600ac17780d9033e04347e08069008501ae271896504f2013c4778049066a2534177806b090201f47e082f71cb501f67878d371cee044406b81150bde37e488d906d0b5e1d6c2b1850280d7138c4b2806b12da17dc19a894d00920bbc50e880304f2010c794808312820e3483c8d2d00fa014422483d907ba2bec08a811901aa07d2041c3fb1e4e0a24658406b8056138c4b282790092010c794895700d625041fd832d19621be467882890f82111a035c4e3066a253402482ef099e0e3483c8d2d088a11241ee811102321a0464f81c704ba063a027c049182a012419a894d09c622e413b806b10020304027896d12820bc400d804301b20ff4658810b19d101ae041806b09c622e406c804920121e74085c00516c9020e4b288b909420122035c049090a34b4035896509c622e413b8049090a0cd44a684dd1282100c5198bc101b22d4c850810b0086020c1968957099a2c7c7a3816f22e9042e27188b904ee259403585631282100c02482ef0216019406c8b532142121419a894d06aa3ca47a4410b86e22ad4047c08f008501ae4b284e3117209dc0248485066a253472c8043081232a45e080d916a64284035894101060cb41b589571e262ad2041c04308122d4c0858ca1216e1b0a035cd2d0091013e0248335129a138c40085ed00d625b2024c04912ca257c041896b009e1f646a1855c809f131443d83010f0e34748dd90531282010c4ab8471009e22e2041c04912ca257c041895708621b5419a894d10f623bc3e8896d234e04cc306866b0f65020e27182ef12ca34743ec8d631a8625b404188ef03623b8a041c9651a3a1f646a18dbd12d9012673a82f912ae064c2f7895f09c625b415e8049068211b423880830085012619a894d10f6130c0244341866a2534271887b09ce1f6469c80d70d6a0f841ef835d072a0e4c27242f9832617bc4af8335129a138c68e87d91cea25b469c80d71a663f1402189411e9e0be4531419392be157427182ef066a253443d8a8923d2255c3ec8341107e373433088ef0326036445c808300863bac024c0491281020e19a894d08fe21ec1aa8d811482020c28f8710832706540c9843b1c510d0638487070872418a19ac3c71cea0cd44b682f585ea12741a043e39e1e010a1a0c0e305ea2e9c29184990eb610f41f1408388f6020c7ca42f79a7a3ca417b811523410bde240835501060e04026804706760d0489584a509a23ec487f82f70499138e015892280b703d4021805b23bd1286201840912823c34021439b9f82010a1c2c38d067f3ec402142c78daa1bea091c02b02450aee0e181f685330a3c323426783960932122c0d7002906161778e148153195412240439d52138c0c288e3008624bc1c287d11261010e01584e3030a238c05480431bae24cc41a829902461744456918904fa2b6a0c2c0a90862010c5ea84e3125a1c041c282c70bee24c2054c39b126a138c49885e9015224bc7fa84a1125902a605480430bd902a601585e909060e6c2718931126a010c380818511c60b5c13c88370bee20f43bb80a9039e099c0fc818709e106162718935073624c41798159030a0aec19f45e9926a010c271813f12650e6e02184e3070a) (ReplayFast.packedGroup 6 0xc4424e836f115d03864e0873481bf120402140cf9cb6010a064c3fb067d016602c80410fcd029e0a88eec80e322dc1fe893e80c31c8c03080fb020e2d62030ce0516c9016e06784cb036100f626d8250801700f4038805b001602b4030828f049a046c0a94061801602b401e807100b60184060884d0d4a0934408812101910186066811d0371002e005804301ea016c038803d0182018424083551ca61cca005c0f501be002c05340df80e200f406681b906160a2a053c36101ea029c0b2805b00e200f406080df24a20a2c12640a781ea016c038803d0182029c06f80e080c301840dc40e1810a0a2c36440df80e200f4185822a814f0d8407a9251037e09341fe822e80b70a6402180df1e52029c00588010182016c2248483102a01242558adb01c2158c05c810f0341038602d844905ce0382087c3c90cba1a3c101405b8532037c79480a700e200f4060805b00a618fc087828f00c1043e02182050fae159c007836d06ce0d243c98a9d044e29c202dc0a705d213bc25384a900c200f405380df00e209342e6860315b60d7422e86071e52002c0db88010bd61bcc176813700b604e4255810f03410ba6038803d05ce093417484ef09ee12947f042e980c2029a173c0df014e2054145429981be3ca4038803d01820d5424088091e923404023824c81bf029c06f8060845f159c14542039cd60cb40d840df807a037c25283df09f2054e7a081230091037e01e80a700e2037c3528298821f012438f80b881bf0f6c1ef844909e20464088824c814f01c401e81b9019a03040538659051d029e931828a80e301c40c38061021e037c01e829508b2049c05385dd0385043e01e81e903ca192a06fc0c11ad6061c038c16901be01c401e851881bf037c060815301ca043c0a980df00e200f414a820282a700f403880df0182054c3218203045e0862101c6450bca1162015c02b04050b5e015831685a300ac24542cf8056124a165c02b11550ad601590f6855700ac1e5429f805642ca14ec02b0be5099601582d684c700ac2c0425b805641f2003c02b000d08d60158978834b00ac0d242138056216a0d1c02b0345082e015891a83c700ac4c141bf805623ea0dec02b123d06c60158918835300ac47041a1805624920cfc02b10b9064e0158858831300ac4c440df80e200f4325802b03120a3c06f418983ca076416781b3038e13bc3be844900c6205416a40e1807a192a038c0c100e20b141ca80e1015a07a40f3865b01f1038603882c5097212dc060829503d2049c6b5840e80e314fc0d9803d018201c4301863f072e13d40b480e7022211642f284fd01c105a6277848509ea04ce015819e80e304cc0388060826704cc01e81e708b104ce03880c1008a42d2038c03d00e2191a087c04501a5043620d85ab046901c608c84f4807b00f431d877d00e208fc36a8ed10dd2112420983da80e30434038803d0c7620041768f290b5e043c1ed84b70972103c005812f8056098a087c02b00e2200408682ed1e5216bc22484ef030e002c131410d9eb2129425384a90f8e103c01e863b07b6116c87d85390b4215bc08640718f3e01c2086c01f0ca61e9a03ecce706d233a2038c03d0c7613bc22482d107b500f6015803d0c7a1df48878071023200143d580de80e313dc27a8449053d00f603881f7007a12a4251807121621924303859b0a8a04bc296403d80e242c4324859b20da030479491a309de1114224807d0a1200f4097915d005613bc22484f521621b7406f840f097206241ee8737041609040e5403d80e2030432484ef0892111427a803d09b607c408689cf05920b2c532812700c104360c7820b07ba12dc209407d8c0e166c03e403d8c92181c2cd80c100e241b479491a3021a00f4277844918e601f637b8521102a151403e403d89a212a4253810d0c92181c3e387ab0dee00f40b4410d80e2192430984190a12166c09781f680e3043408780710366090c18585bd0ea2046c06489c4821f00ec06082e50616046c27b80d308922712086c10d021e04cc1458061031d04ce0e1810f8182064c08781b303ca19242cd86070aae04cc1d1410f832603040d0863d0b36063c0ce810e832715140c981a18efa19248878716832715140b4401f8b42077c374800f003e278a086c10d0a8a0b940b4877d022e19220b4c63d0e1d0436060810d03660794324859b0c0e148409983a3038504ce0d986d109a21c6c718412f818208dc087c10f0745043679480c11e4a279c2d7880100fe0454090877d0d6a03ac0c785ef0b3614840058419021e0e8c0868695090615bc35c410f89b608fc2688256821b12ac024802b01722494078c68f0cba1324067c6c714aa3e9205cc02b124d01fe027804280e301c4087811b09ee04bc27a40719e5203047928071201219bc15540719e5203047929250806f00ac07888aa801300dc2e283b90052002425d84af096a12a43c48240806f00a43158029006e03342e68646806f00a40de86468053002401b8047013e00a201bc037016a002201bc037001212ec25784b5095203041dc85c50c821e2403881e5052a01fc015804902de0aa46bc81a3053a024e20e8ae880ff02e42104071895e12d425d84a90f121c5a01bc1b3036e00dc0d981b70d0d00de1dc871680530a540b8400d892e0ee407540098052003401b802b0266))))) (q (q (q (ReplayFast.packedGroup 6 0x10c14a816f03d2127c358416f88ae00020b1c7350d7a0f7c117415182a21bc415641518282134426b84a501fa13a414a8735045e053c7d88f752256044c102414f8086069c1fd893c8283050405784d7029e1be4110844d062632c42a281d9221e0a6c62d414f828200041168d068283135c59984d50282010c22f8cf10df2053c350820103ce079424d8acc829f273c37c8d070f7e08a46b58c42828f047c123414180022ccc0a084d705c635ac100414189ae498c26a8295023a05041a7838303ce14e44f686a08283498c08e811f02820e0c0f38284828300044138047084605ea087cb091652088c3ca40dba4da05bc02440bb964e29cc5968383021d026e10086f8810f044422c403d87f232c201bc151046900560a0803d009200dc00a81a105e60f443478007010e258400580c1129e39fc4a14087834200f4024801507a20cac003403d806e39d44b781a1002a3d044b0803d12b234743ec8d3901ae1f6c2b98a890982119412c858d061a0eac13882951d962cfc3a38bc30086076c84d403d806e16342a74037802a259c01b894f1cea26844b740379cea00dc0038967002a06844b78505007a25845e4808712862fe420280431a6e045c3e883d111e23c440244087a3b20c0201ec96f12ce17dc0d08505006e001c00a90791a860f444a1880300923d5401e804307f62f0201ecf550512010c1fd8f78806f39d44b7803d12c2259c00a81a105e2021c6a188030f8600da043c0490e820e6a01bc015090638f44a185ed0806256472385631dde195433e8036807b259c205801517f1006e0cc8006802b005404380070332258400d80431cea25bc3b58967002a00f40af80871e12001a04bcf8f0d75021e73a896f0342021c4a78097091a258204bc087129e00f434d8e7512de06841e78a8112cd021e01e8015003639d44b7808b0086002c4b384090d36435c4018086811703d40d24087a2323fbc2b18e4712cd00f601e80071cea25bc024868f010e253c06d814e810f068473a896f007a069400380490036010c0058a8f12cd00f600d8043009211cc73a896f0d1e068400a815f110206644b082f301120a844ac84c11a3a2a243ec87db0bde13ec6fe90190ae627d406b83ab03f6253a00dc01502be39d44b781a11102122401e80490d1e006c00381990116258404381470542256468e8a890fb217bc6fe809713ea253a00dc1a11cea25bc07a81a50036259c78683cf0506250c4a784031a7a1e740028cb0807b068473a896f002a12240af869b0136001c0d2801b12ce0f3c4a783550079026e00a819912c2022c2448e7512de068444090f1010e051c4ac8a890bde17fc04b894e802b0684177813301ea068c4788881063e1cd42828325058601242418e750d3625bc0b185f71a860bd43e1894f1eaa010c23a832712b20054771875b0ebe1ddc4208707091e1b1412c83ab038e0b540fc80bb048a09aa00acd430f861a6c233818309221274726883f1b9a446c06b801504b202ec207852d096e026a193c67f0cf50c960d081a3026603d418f8735086a050218fc05702810c76110822718310c5e171816d0c5507360e6824c86231224021430b8a620b5217fc56f0f1e13b217dcc730fcd01f603e8ac485f32f245fc862f17fd0bde20183f712710bae2ac855507c10ba65f98bf50c422f02173cbf90bc6300a15cc38300860ae4166822908590b364478cee85970b2c1b68367153a08a456342cb859608a461c8c47153e1c345a642cb959e0da4679421786da0d9c5638217154d0af686986e6810b271c113826080f7021403d42a799420dac6544299824e07063748240805b00b429b836903810a3e013806316dd09fe22784190c0a0e1a128c295000d08be30e893d07d22522101c9cf01a106fe1718d6b0d390586253859d0bae05820ddc24d0a8203820d5c129218e001a0cec73f0f0a0d9c34f416796f6088c394877302ce1cba0a9c3830fd2010a09dc20b07de0b3c1f980431e1e06f209bc5ed0a49043e1b580428217063c193819d04ad03861269155031d02b60718b60806f3c9402e8042804b0d5402140078596009401b80ad0e6a001c73a88bd20b63b7a012c037015a1cd40128e75117a04cc17980e111761b1c16c8d4302761f0c4588037015a1cd434588330272054432a88b30c9a1f140218e8b0091038601281331cea22f401b80ad0e6a1b54070827f1d6e0124218868f116611a482d8d4305ea205c40188b101f618cc054c6af0b5e02a207dc5630ad2396402140e18266057c01b80ad0e6a3adc5a0843109f619d402488b305d611a46a181d70f86070c12c82cd098e22ba012c0251cea22f2012c037004a22ec26880e109e6229a070c0371bae012405680e0804b00dc37082d9004a229c07d847c804b00dc01290d081f711ac2648037015a1cd40d58432806f39d416588b5117a03ec45d803722261f643ed85731f8e0af415388b305b209ca07dc0fb1cea0b2c421810b0e6a1f845bb88af117a22d44c088b1067a1f041888bab19e1042e07d86d51cea0b2c45e88b520b62a2408588b281f703ec73a86d514da22cc39a82cb117a22d482d8a8881f739d416588b5009222f407d91cb114d03ee73a82cb116a10c445984c1117a0bc442181a51a3a2a243ec87db0fba17fc6fe8fc70ae61ea44588ebd0cce3dec0dd87490086) (ReplayFast.packedGroup 6 0x28e030810b012501fe03f808d012600a414c407f80fe136c049802900c213bc22280a280ff01fc0d1807080ff010c014843101121d1c00080bb035e0dac03f40d399522adc1b48ca2817732dc2bb86cc80ff2aec1108a7680e300a403883cd00e202ec03f80291ad6199203fc071005203f403f8fe70cf20aa40bb829f02ce14ca03fc071005202ec05f84970ea20f3401480fd0b0e01840864071817601fc05f882500fe02ec1dc8071005203440f48089011a010c83c849f050d01fe05d80710076092c0698545011a00a40f4910b00fd034e014834680e302ec03880d281b7011417140d38176034c27f8043000200a437e40d3817600a406d83b9008e1bac06940db817601c41c1802901b61b4c36883470366181206dc3830a7202ec03080db0366043c2be8308821f0774087412184362e2207bcb8d04362f0a076cb8b04362f0206dc029040d02ee014856d005201842c392650a56095a055c02900c20d14051c2570481021e6b7874680c70e0c0318042810b0ae400040718142209201fc00106be0e0c0218aa9041e10b2014c06100e20a54042803f24c605d42ea802901460ef201fc001007e0c4c36a86a5010a00fc03080871fca325c2a480ab009a1a1438c40ab83ce036c0f2800102f202ec021822d0599021e01f8071052a02140f28acd0daa079c2ea910f04a603b2042c071052a00fc03080870daa02ac37d80850df102ae03882950525021e3a292630f5d01c61a18071015600fc0a380ee80db079c0364071815603dc06881e7010e03dc05580d103ca00fc1c183b900e1021e02180f7033200fc39a80870476457c02440878156021c07bc0f7038e048209ac1a3175e0854572412181ee151415f80610d12203c2eb810f03ca0484129817901ed04860f380ab007e010c1a58062821f01142c3870481ef02ac01f86a081db001c0bc80bb008603dc53d40db8a1633f2055c0ab00c21b544e786fa8157018404980ed0126000401f8085904a02ac36a86a500c2098404282271392095a063c6a509ba1cac1ee83df0c16113c3c4407186260002031c00100c602ec10a8aa880c71d34596821518f100fe0318071007e03041a1403f80e200fc0218063000e0fc4204840700c225742ea80290c2e2522038c03f0086018c003816f007e010c031800707e20ff42048071001624e2031c06301260a54063916d0d12203c01f80430e6a0fec1f7814f1272165c6d6801e818f036c0498063052a00fc02180610e6a031c0a785390a863adc07480490242048a074c00101d2043c1b48c39041e31d2087c31b000103a6074800081b7024c031803f008601842a280c7852a48342cf829b0e6a058c1fd83ef12720f7c1ed81191d81018e031809380c20b1a043c1e701a1018e36a803f00c2021c04984b5095e12e406390791e52047c3f18c5d009a018a063c199052a00fc03080db018a1f9406340db807e317410f86850e8d024e0438199012613745c18db9071a106c15f879902863172049c295007e031c1488364810f0184718406384ae034201fc10f02aa0a540468587010e00fc03180d103ce0e0c1d783b90a960afc03087fd01b5018e0aa808d021e021c06881e7070600fc1dc81d900020664146875300c60464049403f821e021c0aa87a5007e02dc05a840e807f043c04380d102aa02340f3803f03b20664089828f00320c1a043c10f02aa02342c3819900c21a9438e833b010e11142298451089e0c5413f8cf503c216843d28134810f043c03086a50e3a0cec0aa808d0b0e06642d582570f4a0f0c6c9811f010d06660d981b701a105ee10583f30379055608783430baa00a42c7904307820e0c1c8884e82871bbc04a410f9db2050c0879263000e01840a08e2f009205440bd893d10ce0fd449c8fed0d2e23944a282c302a905ee003806101620fac200894909ba3fb452082c11366431436a878882873b640878007028605460d884010379050e0878ed90282498c0038061028602c44e889d304ae2f4c38b882702f1050e7178049127a219c1fa8efb127225147f68155058623920a0c0070c3224f40cd893e821f018472d82950e6a08bc08781191eea0834034410f852a1cd411781231eaa0122030c4a509ae13440a0814300c20a5439a822f029e3dd41aa8119022e021e09191f30091018603084d509ae05444138141010e06840cc8043034e0d9c087817b044a1e420d3c417044a1fd43cb419989ae05040a884d5104e018404381990286129426881a10ada04547ba822f034b192c39a41a180c2135c0a0815109aa209c0438199028635ac08d83cc833300041c18043033235ac10b87f0810f018426a84d702a2209c0a081e9010e010c0df8199800205ec1b485290a9a15aa0bdc10f044a08b4652408782a207a40a1806109aa135c413814109a212947968d3b0e6a01241178fb11eea179404381228287018426a84d702a2209c0a084d1000e498c0b7804302f218aa030c4d509ae0544413814109a2050c003926302de010c030817983ca179a030c007048243b4030858f0c91018612085e500c105be20383fd1279050e0a885450de2135c0a084d1094a050c0b1824121da38bc024816f03d205e20b7c5450532058e14a829b0e6a08bc7d8814e828705442a286f109aa135c413814109a212940228d6b103a058c71781430092)) (q (ReplayFast.packedGroup 6 0x15946018c05006608bc26c90ff004a06442a1820080672ffc1cc83bb076a2ba45f7806b00660cc40f287a3057a2e443b4825e830f129400a861b00922fe40c38c050886189c5e481e1174606b42a981ab0732134c1dd83b515d22fbc1908033040e087c6e5823d0466301c5c88bb70a6a27fc32b85990fd9081e09881e7057a22945c841ab8886012400a81210c362fe4117915107b604c40124187802a069402481210c362fe40c390ff18060b9c2da9049081609c20c3c555002a04c41cc8187043a0eec1da8bef114a2e440f381e90207040c0034187802a2fe460182e70b6a07ac1388a95020a061c0298ae8834b1b9c29c853b054904c602481210c362fe4204840507f6438449e85390a7a0a1c601412197f217b427a84f7094a133c22480df0ad20fbc1fd8bff127224ec1ed865d0aaa301c29d8166819b03341dc818e81fb1d940984081800e0234040803081db0be40d240a1814203b489b800081db273c37481aa814303b42b683cd01421784153829b01ef074439a40ed81fa03b409082070cca1684112822d0b0603da090c0fd01da08842b68121008a0724018422181fa03b4011816d0a8a49940228031044208240004221975a0d9c1b48bb103d22a12076c0230e7e03b4111820917e605b45d740fd81fa1cfc111820904422fcc5d789cf15c903f614f80fd0ada0f34050812100121cd42f082a682430484111800082432fec5f681e906d22a4207ec12101fa06aa090c29f077204840ce82090552273c5d642a986ce273c5d8412183d22a541b48bee81ef150c07b819d06ce0482153c2e91a9e2f1c3168c00854b300c3718c0681ff03fc095429f8e1e199214dc2af0c8a1cd214cc02503f5071e0e38734852b02bc13542938a8608fa014c2010052010a148c38d0259080e0208202851f037c27842878b5e16d4143428d892a1cd2053c47f014d08ee011827d04750a262a3820c850f09f41e0428585161cd2140c175040109fe0b88025008504ce0218f3b03f504b601283dc81eb03d40994007825a001a092c125000d04a60948006825704ac003408d811a001a03cc079000d020e041800684fb0e9400340c5818a001a08fc11f000d044608880068227044c00341198232001a08ec11d000d0206040800684e30a24003407780ee001a073c0e7000d02f605e80068187030c00340bf817e001a08dc11b000d03960728006822b04540034117822e001a135c4cb1f65050601183168247048c0a040b381660122124c24906e506660cc867281ef03dc34f40ed81da1cfa00fc1b7003d098636b85ca84af31cc30042538a5e00020b6c16d046d092e011857a8493008c39c4247804616b2122c0230bb108fe011876c8477086c64b423580461d82116c023074508a601182d28293008c0a442258046104206ec02301b9087e0118852843b008c152421b8046092210bc023047d083e0118332841b0d841a6420386c20d22021c387008508061bf804283f70e0402141f9866e010a0eec33b0085076e1bd804283b30dd402141d18b1e010a0e3c58b008502360468042836b15f402141af8672010a0d3c589008506862c2804283370df4021407980f2010a0c8c47b008505e61ac804282eb0d5c0214171890e010a0b4c0231051059e005859282c7285c79c41618f3e1d520aac2d90001053e7a08048824f164402140a98d1e0d4c2b484730f6e3ef440587d50d8a02a207cceb70029036e7868d0907de010a00cc01903a10226044800681a31b1436380150046149a055c3eb2105028e0118ada813f17fc17a40939c5e1cd203fc6ff000d01c62188023042602e42558d1d0fb2198c27d82ed00e219d47c9407181720e84105406180461d8a023c0f90077049c003402980821fcc0c88bd313cd008e04985870156273c038803b008e001c014806101b606642ea80d10bb60ee41d981e90b0e01fc0b8809f101a08ec3fe86cf0092008c1408e8680ff07a422781dd14520e9c1ee804300fe09f410482d10eb901fe25a84b3146228cc1b386ca80e301c4023806102d101c603f8071008e028c1019262814701c4023802905ad01fe0388029014501c6023814f036a053c038806100fe43b4163407f80e200a4030807e829f00a412081b3008e00a40e4869d24c60ee42e48309021e14440218605070501c6038809281fb1ba493240db808e498a038c5d5008e498c2c380aa808f00a40308093008e01c407580fd01b5051e02686090bf9036e03880290482036c014807101260184876807f871e38e2038c09300fe13fc0218071023600a40a1c9cf021f1bf400040fd8b8615e43cd40db80521c3c049407f808e15f404980470a7201fc0cc830880ff00a404980470a72036c07e858700fd036e0ee851c80ff00a406d807e81fb024c02385390052175c0d982e280ff01843824047812601c403f811b01fa13fc1dc834f008e150c44d8ac908aa0d5c356847b00c20584382410d95520d9c1b68aa6821731e463a8369155503f6038807f0236000401480d304120e0c021809301fa042c0868369139e31e2086c9cf18e9042e08d80010412144a07ec11b000208241c1804301fa0d9c1b689cf154d03f608d89cf1551034e1c1804301a603f41538ab481fb0d9c1b68ab281a70e0c0698042817702ec18e8377161102ee3ca8775043a1e4203fc02900fe) (ReplayFast.packedGroup 6 0x51c0bc8043010e037c0bd8134807f08d4079806a806300c400680090782090437481508063008c00a800d0e6a09d4018803f008e03b41c282d902462c4465a8215078a00d46324047801a00c401f821f112a091c2cd8291031e03940ef403f801a116414d85e502a100c639a8275004600542da8031078202d422c860f052e16dc51d819b008e17943bf82d9035d00c639a82750046005429c821d04960e1400081550246206c03a400d84fa008c00a800d007e014c0e88735006216d413a811102aa0a44105812301c62d5c10e8b548063014c01f800d04fa008c00a87350b6a09d40188cab043a0e14033403184fa00fc02983e30e6a01b40068199043a00c2036c02302aa0052033c275004600543a58cad05b2048a029c05317f2014c01f800d04fa008c00a80bf023604440aa80670e6a00240a186470bc21efa033c023002a16d413a8cab043a3f140918cac80a700fc006827d0046005405f8053023604440aa80670e6a0fbc1058fc50bc2087434e4067804600540aa80c10012042c7e285e1021d014e01f800d04fa014c033812b03d20a7a033c0c104fa00240118015017e031406b800102aa00cc109810b098a039c01384fb035205840ac8df105da1b62029c27d0046005439a8405000241e4019403f801a09f40118015017e0944089811f0e6a055401f813b05220e341ee8405089238f40de403f807e3f141058123114500fe2f0821d00d9003613e8023002a02fc0e2819d0e6a0034089811f023a0554033803f03922fe4202813b037a3f1411f8ee8807f000401f8053139e0b2c0424067804600540aa87350b6a0edc1dc807700ce16a4063820b027602b203bc0010046005409b8ef30065003613e819d0e6a09d401180150b6a071405f80c5039603fc1db800d077203346598cab0a9615a41b6820d0092094c03b87b081ff09f405f80ff0397273c2f0829a833b09f41288009017e072c07fc0d30236071424f819c81a70004069820901fd072e4e785e10c89071613e81c50012023403541c584fa008c00a80bf0e6a0234000815500d60edc0fc827509560714089811f05220a3c09d81230aa200ca0e2c06b07720a6c2f0869c835f133c0cc419d833a02320d6c311010607ea0d5c4a309620efa0d2c0df03f506660de8405070a05ea0cbc1c3037106461f7840504f2078a0c3c62b048e0ac205dc3a901760d9c3dd4175849609020b7c35d01ce0f7204cc1c30499000e04c800282cf192439a40fd8c9203f20a8c08d007504c62a1853d0535048e2fc820a824317dc05c410d8cfe0a22076c0ed05be18bc3138780821706f41f6820a8213297c51f862714d5041e0e981d50881041612887348207068c01641018622037c0d140ff80d6043408540fd8dea1cd2005c1b102a20fac005820a81e7150c11440ed85be1d34312878281d3037c23c820c817b022c5fc40b183a2028604782ba8103030c133406f8f8e0bfa034c0df004a04ca02fc5f5015101760058734809f34743ed85730fd6017409c83111ba23bb40458082807f00fc074806a807305d402140358a8a092c11b4031879a17342b64007811a001a016c02d006205c40938ed4806300b47a086e717f200c439a8409080a0fbc1fd8949127a0e3411d8015006606f413c8271179100ce16c81bc806300c4019805f0012013a019c031005a3d0471780150dce2fe42808c030dc6301c019825107e2101c4388949071a065c87d856e806700b42c6864a806300b47a08bf902de094405088210b1a00c4027402d806600b439a8bf900be01a45e4882103a202c45c8806f1806140401a803117de14dc01c83030ffd00c601880c3010102c65e48bf903d2072c54a810906d2001c5f7827d006101be0348033005a1cd402f86e7060603f2034c02d0e6a00cc145805f814219040f38322806700b439a803300d2017c03780a181422f22037c00900d60e640f281910646273c15e405f80be1cd2034c02d0e6a00cc027800900bf14042ad405583620f941054033805a1cd45fc8033179203b405082e5006a01540038081009e023202acbf9179200d439a80ed01420b9411c80c3017a2edc02a824f011a2e8c07f806b1136017c01280f280ab00c40274035821204040838a95065e2d2a019c02d0e6a094414586e700460c3c00a8ae905b202c40d8402d97f200b40118f4300660be45ff86291806086c138840b080624f2019c02d0066086c5fc8f430c36048c0244033805a1e8401189fd13f62fe422182e700d21f242aa82710332102c1fb84031272059c49e402d80922fe400a8121006600d4016844318060b9c2aa85b50b6209c409881e703d607842058b91152a2f7c5d1805500de0b0c0de402d802a01240198035034a186c01690ff2472167c0d5402d802a01240198035034a2fe41cc802d179202843138c050aaa04c40828b91114a2fbc1dc819b020504165e480a103d2090c081402d8732061c0828bef03ce07ac5c8802d1529061e30d840921c2087c138410587722ba40cd81d903b607e454a8cfb020a0af4138403593fa27ec30d8bf905f22ffc31486230ad215946018c05006a2edc0c38399032206bc1dc823f15d208f40e28b9083232fbc03581e5172216ec45241878c3643fc112914d0a8609c45c882dd17dd00ce02480150242186c5fc818705f22ffc31486230ad2))) (q (q (ReplayFast.packedGroup 6 0x1c40b58014801304140088031006e002400f803300de00f402240338022070a00fc011020a002401980eb006200dc17f801f0a9e0154000869b09c206c40d1804f0caa0ca202ac0310955011600a80b9009209947b6403d85fa01da008c105016200040088105037d004600081050292008c018803d02da1514116859b0482044402280110136059c4f1805501ed00f6082870e8063025c0828031009200dc01e8e7504ca3db400a8067092e008c27d808101ba01d4013403d800239d404b8037006201242378105128a130c27387db0ae600f401185b8807b00044a284e1002a0554059803d0131025e01b84e1034500c601b84e1034602240828031012e3f4202bc1050106071c15d4037800202b401b801b00ba015c05a8e7509062514479895101c60994159869b038e1b0205ac03700923ca400080ad006e015c00d8e7511e60b0c0ac894500c600544ad8e61027209946e1868a816300040a08240801300240e6403383fe00cc22c4037800202c402481a3127a02b40828dbd12c602d400a9199016620e491985730d16026401b8139084a254a05ac1a31b7a258c27d815f10e2008c5a0866701ba19d40eb8027013e1f4c4a484b902dd02c60d18093002a02b41ea817302aa0a32056c1bd0002017473a81b104ca02e410580a30bfe0e2c071870b0eb61d7c3dc884123de0f4a000c0ad099e3a4c05684cf000203d427a40ad8002022e045802c814b037c100400b80161cd2051c0d10e6902660588734812b186c09e40918c3606ea043c61b01c1021630d839c80fb186c2e040798c360b3a02bc0570e6901de12b873480eb052c39a406f848a1cd2035c61b0449019e10b873480c7028c39a40598c361652028c61b07b1013630d8d86808f186c052403f8c36455a01dc61b228900e630d913e806b186c6d640338ae21cd2018c58d0e69007e2ba8734801b186c308400985ca1cd2001c2790379000600f80090006094439a8001001a00c4091820b07de09c410f88d116621e0c10a822718fa00d46204031803e086c00a800300570554138401f8002000c004801f001a0f04128873504e2008c00a85b50b6e0b64091820b07de33f4682856701de15a46a580cb009a0124106810d0631007e004800304a21cd4000800d04e2079c0118567002a0fbc0aa820a801300240018001001a007c1e08c630a7a0834026822b04e1007e004838d0476005400182510e6a00340f3853904e2055410e824b1f8a1ebc08c91c1033100261c6823b002a000c128873504de0004006800900560f041df84d3006209c40a98155006612ac20280630aa217bc00f403180120224081402b800600ac138800303ca045c7e2804104a2000400680310526318a018c289055900ae1c6816f0006094401c803b0a8600ac0d981c3043e00fa015c003001a049488782510062003400480031e8a112422e827102fe00aa01dc00d0072049407280090002318c023820d0096013401d8f450f96040a01dc00d0076000a023c00d024a000c283854b0372174c1384039871a13740068039016e02d4023854b012a09c40014047801a00e4631800302323f14000820d001e013401dc20504e100e600181191f8a09442a18031847e09c2004c38d0006133c83c81190589000e0068e75001200e401d84cf09ea00c42a180030c2a08fc06a8da502b6070c08a81f0807f150c01a804d0615000e01c800d0076133c01885431a5a3ca402880fd01d243e4001403b807239d400680090e6a03ac000803b073e04c4084803f01fa0ed41d781751f8a05bc7a2810303861174227835b031e286402c90e105f6012c7e6403b801239d400681870132070c02340399cea000401c803b04ca098c044807c807700e473a800d0012133c1df8265071a185409e8cec807300340d58e7500121cd401d818f0072136c2678a19071a185409e8cbd01b60a7201cc00d0076063c1e0803906f2171c1348e7500120004164804701fa00fc7a2835b00de4382023c0d51b4a07ba01fc735027a32f40c88d08807700341e0800904d200d4033840e807300341e08009008e0002004c00d018200e400483c1007e00ec04481a3038204a201fc00d007200241e0870f048207a401f40678952092439640478482168401a823501e602ea01dc03b0dd2034a01fc6e9007500e62808098806311640488098800726e401d400180061b6c001800d000200fc04c803106f2171c075843e800700040e18031070a003401f80990a020e6409e8b3b00063132018c001001a00fc04c8501008e133c06f803903560efc25c838d02c600c41404039808e037c000800d007e026428081dd00ce225430a8031007201e43464067801a000401f8099075e077402380df07c6133c2808a1706f2171c0758291004a039c08a80430c12155437640478002003401f80990a020de4075804705220e3401280e700a60c4404181ad0086070c06681dd076a15544ba8da504ba0bea029c1a3000d011e01f8001001a00c4046806b038626ec066403f800209c2018c0cb19fe155415b8895032d00060068023002a00c413782510e6a02340008155007e0f040fc84ab04321a941e184cf0066011c2f7855102f617941484047804600541c281990246154201fc023002a0554109858700021cd401f859b0b3a16841c281230422079c15f806b03f2) (ReplayFast.packedGroup 6 0x5200fc03d02aa39d408b80e50f86007c038801d009209cc419867f00e9007e01e8027022e03943ec809f00ba0bbc0008155003603cc8dd8f6d021e118c00f4027804e0c0c01e4027807a0086000802a802739d407781168007009c01081550026000413880031919009e024802102aa004c37080930586009c47582710112029c0018833007232ea013c001004306f4009c09300ce004c010802d033e064c00784cb00ce380c3ee87d50fb637943ec8dfd08de009c085402d80d6341a013c0e90f160b6a010c0131cea062400cc105002f03943ec40138092055473a8084801f39d405c400d80020554138800c801300f4037806700f200240de400d800202340fb4009804a0292002c65502d10006016808b00023a5400a4001805a01b433a80090002026404b8058800300b4370806d0386004c0458009001a000428785070a2e1e9c296818b00f61214185815d02fa04e400c818312b602fc80289510eae3904034400180da070c00b84eb0dc201b40e18013006200b400480930116121400081b903fa01ec17787f9000a00ba000c02d001213ec370806d0386004c023800d01260004007809d13c6009a00bc6e100da070c0098047006200340048093010200841188001002e003c04e830b0e76009e04a80d916cd0006036802d0cea0002010c02d00121b8404084fb00da070c00980310126022c24281b903fa01ec17780210cea009a010c081000b1cf467580050ff1004e2868021002606dc28d8001010206e2023c00d008e145428d800a808f002404986e1001a01b402880b5013217bc05d8805009a00b40458065008e14842aa8d0e808f01440e1809300c6143c0ff8047015e09ac32a86370002062c29640659bca1eb402680510136070c04980630ac603ec0248e1300ca143c02380af1dea09aa032c4cb01261484130855f0caa07cc05886e5011e0cb4363895a806301b40e1802d001a002404986e100c6022c04c8031197a0f5c65d8051010100c603681c3012a00c42b180fb014207dc0248e13022a2b7c04b895a806301b40e180930dc200c440280650caa0a54048406580da20ca004c009001b36f4016400980120034016806d022e1b1c06380c5021a032c2b9849102ae10ec0328259054201d2016c02d01560052016c02d1cea23cc038809901ce016605d8eb101b900fe2a1803f016a0cfa016c02d0ac601b402c8e750156005405980f50f86358c0c240f58a9e09cc4ad40db89063bba059c0ab002a056408640ab80b23adc045405981560162014c0df005102ae0458049005a013c06f80f51b91016600a804901ea04fa016c02d0156036c00680991cea047401880b300b104764028573100637f473a80db002a00b4036883304e619fc06e895a81b7022c75b802d0157465c024402d9cea23cc016800d0116026475b804905de02aa016c071001a026400a80930062200c6fe8e7501ba23ca014c025005100260168015001203cc03880db01c739d408b40db8132003406d805d01c603f675b804881c70bcc07d80aa8013005401680711cea045c006843101fa1f646fe800901c60122004c00d086203f43ef880700ea0f5409c87eb0caa1aec2b180b28007000c004411b82420022054c0a9001103ee07d8008800300044f2405f80be002208bc001128904560008202812b02540044029800200a2089c001026501a60008068812300240008090821f1dac00440c98192002202dc00100b5021e0048001010d02160428008821b0a8c004410b89be002203ec009000201f203cc009000201e2084c38900110416180800881ff0004155406b800201ac00440fd8002107a07bc5bf001103ce000893c81df1f4400440ed85c2002202cc00100b20022074c5f10011039e827800881cb350c00440e3a44a0022070cf2f001101460288008809b01340044047808e002206ec4330011036e1e7800881ab000489740d38e4e0022068c001104d033683480088197497400440c78e420022062d013001103067fe8008807f00fc004403b800200ec0044039800200e400440bf940a0022039c073001102f68658008817726d400440b79e16002205ac009000244b2059ce47001102c60a28008815b20dc00440ab9d660022051ce4d001100d601a80088137447c00440998506002204bc5f70011024e2d9800881030004409800880ef000438c4075800224ea038c00111c901be1fd800880cf0ffc00440638806002202ec0011271015e318800880ab18d4004404f8ad20022022c5f9001100f600081b0806f09e4004403384f60022018c639001100b60068bf902ca03d2006c02d01ea002400084090806102c49e800d05ed007e0248009004a13740af869b08c22e6420d8419096212d419f83d5029a103c02881d6801b000406f8025011e3bb40af81a500861694734925f1e75002e00680098062000400f800b001100c60008e75003e02e40d880090062082c15a85ff23f21f6401981bd055642ec049846f009100ce000801f036239d405c800901561ee441e80a304ca4412018c00900ba02f200fc01f0116002200fc063002a0174004827701b21dec3518b5905b20a12008c08300a500260168001006e138401880110012046c0d881a3003e3f4402b81391e9e43c4255401f800200c401b84e1034639d405c81b10986012486087d91bfa)) (q (ReplayFast.packedGroup 5 0x360008015001a39d4479810911ce005c05480fc803700040068e750016134400284f11d6e006c02488f311ce005c02f4015800239d400584d1000a0a3c00d88f3013e239a009c0230003000400a400380260c1400140218026034c001401f80e6004a00ec0bd002500668018002802f0e2c00940118986004a006c06f0025001e1778002800b000c002800b00da09c2002c0170002001406f8ed10029001600080050016005c0128015011a008c061810308620072002c0170002002c0068019049a005410780eb004a00440298007020200140da81ad00c2035477640198002005426880cf002f004c037800f19610036001806d0385000600180010006006401b8cb10026000c01086e1003e00ec037801900fa0554006808d03da069c00b80c3020d008600181550385007e00980030032024c01b8cba803300840014017810e14e40fb400f806e000a005c0010005002608280128007000c00740058622023c02140038026000c00c81bc8007000c2688009000a01fc0d4400980261c04132811b000613440318033058e28742d7880300a9000e009870102360054049800304ca466c41e8807001200cc05d4009800a06a400d8009010617b40bb8731035a012c00e4009802600140d4801b00de03040a74003802600543638701000a06a40de80ff000600240058eeb0fb237f4051400b8106007a004c013012e00cc07680f70ede200a002c00502ca068c004809f0415002600580090e02046c684400b8bde0024380802b00921a3c00b802d107620fc6e6826502b21f3c88d802706a20f741c9800b0aaa00a402780cd04aa157c62c402d8d1e1c0413280e08057004c38080511d6e005405a80931a0d005e009868f0d4e0054049805b1e52096a004c013000a1c040378079004a05640048eb70052012434780170726009c1f082eb0015009e38080d704ca06540c080e0802f004c0378063019204b42aa8119022200d46d284588013004c03780df00f200540498009009213bc79484a5095603242f780f080133ca4004867d002d0026009806f024e004c03c806f001209fc0208076802f004c03781a10012034415640058026009c002806f073500160098701004e099408d8005002a024c26586c7015a20e441e8de5100e1b9402b86550ac617b406d812e800b1c0401382650dc2134400b84770d1e038441d828f0faa013c00286ae804f03bc0de401f802605c414c803f016d004e009803c803b0c440894017802a375c024401380260004079801f00e239d408b801d002e012200fc01f002a134403f4017803e03e2009c01300e2009c03a80e3002e3472013c01f0862) (q (ReplayFast.packedGroup 2 0x464440b4009800e03f400040058002001c07e80051cea00844a8400782060594001c005001a001c475800311cd001e00384310001001e0098007001e002c0448271001239ec4a4801d008a007c3de85630ef209b40e781f48013004c00880030012251c3ed84650319003600a8485000a003200ac01b0029) (ReplayFast.packedGroup 0 0x2001c768800301be001a001c003000a0024027868f0032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30287 : (runProg 6 (evenMask 217) (s30287,get4 s30287 0) p30287).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1958 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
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
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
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
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [40] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h15 h16 h23 h27 h64 h78 h79 h84 h87 h90 h91 h93 h104 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u89 := (R u93 (R u91 (R u90 Z1281 90) 91) 93)
  have u26 := (R u90 Z1307 90)
  have u92 := (R u91 (R u90 (R u84 Z1441 84) 90) 91)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u43 (R u15 Z2395 15) 43) 45)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30287 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1088 93),Z6300,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2064,(R Z7392 u16 16),Z2064,Z2064⟩,Z2815⟩,⟨⟨(R u84 Z179 84),(R (R Z4182 u14 14) u78 78),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1217,(R Z6764 u16 16),Z1217,Z1217⟩,⟨(R u107 Z2273 107),Z7623,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z2989⟩,⟨⟨Z363,Z5024,Z363,Z363⟩,⟨Z1626,Z6967,Z1626,Z1626⟩,⟨(R u49 Z2499 49),(R Z7835 u104 104),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3211⟩,⟨⟨(R Z617 u92 92),Z5763,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R Z1885 u104 104),(R Z7293 u16 16),(R Z1885 u104 104),(R Z1885 u104 104)⟩,Z2666,Z3553⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3863,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1109,Z6424,Z1109,Z1109⟩,⟨Z2175,Z7431,Z2175,Z2175⟩,Z2844⟩,⟨⟨(R u65 Z226 65),Z4708,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1279 u26 26) u29 29),Z6789,(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u109 Z2313 109),(R Z7667 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u107 Z3042 107)⟩,⟨⟨Z396,(R (R Z5153 u14 14) u78 78),Z396,Z396⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7006,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2521 113),Z3325⟩,⟨⟨(R (R Z825 u78 78) u79 79),Z5960,(R (R Z825 u78 78) u79 79),(R (R Z825 u78 78) u79 79)⟩,⟨Z1958,(R Z7318 u16 16),Z1958,Z1958⟩,(R u113 Z2714 113),Z3635⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1138,(R (R (R Z6532 u64 64) u89 89) u128 128),Z1138,Z1138⟩,⟨(R u43 Z2224 43),(R Z7476 u104 104),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2879⟩,⟨⟨Z283,Z4811,Z283,Z283⟩,⟨(R (R u91 Z1411 91) u92 92),Z6852,(R (R u91 Z1411 91) u92 92),(R (R u91 Z1411 91) u92 92)⟩,⟨(R u45 Z2330 45),(R (R (R Z7704 u64 64) u89 89) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨(R (R Z482 u14 14) u26 26),(R (R Z5169 u14 14) u78 78),(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨Z1773,(R Z7055 u16 16),Z1773,Z1773⟩,(R u113 Z2553 113),Z3395⟩,⟨⟨(R (R Z907 u20 20) u26 26),Z6056,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R Z1992 u104 104),(R (R Z7337 u16 16) u104 104),(R Z1992 u104 104),(R Z1992 u104 104)⟩,Z2757,Z3691⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4153 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u23 Z1164 23),Z6676,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u107 Z2241 107),Z7573,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2963⟩,⟨⟨(R u23 (R u15 Z317 15) 23),(R (R Z4911 u14 14) u78 78),(R u23 (R u15 Z317 15) 23),(R u23 (R u15 Z317 15) 23)⟩,⟨(R u93 Z1547 93),(R Z6920 u16 16),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨Z2435,(R (R Z7793 u64 64) u128 128),Z2435,Z2435⟩,Z3158⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R (R Z5185 u14 14) u78 78),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1837,(R Z7159 u104 104),Z1837,Z1837⟩,Z2626,Z3488⟩,⟨⟨(R u84 Z1022 84),Z6160,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z2047 u104 104),(R Z7363 u16 16),(R Z2047 u104 104),(R Z2047 u104 104)⟩,Z2780,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3830,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1097,Z6316,Z1097,Z1097⟩,⟨Z2068,Z7411,Z2068,Z2068⟩,Z2821⟩,⟨⟨(R u84 Z184 84),(R (R Z4188 u14 14) u78 78),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1239 84),(R (R Z6768 u16 16) u89 89),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u107 Z2277 107),(R (R Z7632 u64 64) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z2993⟩,⟨⟨Z372,(R (R Z5095 u14 14) u78 78),Z372,Z372⟩,⟨(R (R Z1648 u16 16) u64 64),Z6975,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2508 113),(R (R (R Z7841 u64 64) u104 104) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R (R Z3236 u47 47) u64 64)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5787,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1889 u104 104),(R Z7300 u16 16),(R Z1889 u104 104),(R Z1889 u104 104)⟩,(R u84 Z2670 84),Z3582⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1113,(R (R Z6446 u64 64) u128 128),Z1113,Z1113⟩,⟨Z2195,Z7454,Z2195,Z2195⟩,Z2852⟩,⟨⟨(R u65 Z233 65),(R (R Z4753 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1353 90),(R Z6812 u104 104),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u109 Z2317 109),(R Z7673 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3061⟩,⟨⟨(R Z403 u104 104),(R (R Z5157 u14 14) u78 78),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7018,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2525 49),Z3339⟩,⟨⟨(R Z829 u78 78),Z5996,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1966,(R (R Z7322 u16 16) u92 92),Z1966,Z1966⟩,(R u113 Z2725 113),Z3654⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4016,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1145,Z6586,Z1145,Z1145⟩,⟨(R u107 Z2228 107),(R (R Z7482 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R Z2891 u104 104) u128 128)⟩,⟨⟨Z292,Z4874,Z292,Z292⟩,⟨(R u93 Z1506 93),(R (R Z6868 u64 64) u128 128),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 Z2335 45),(R (R (R Z7765 u64 64) u92 92) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u45 Z3113 45)⟩,⟨⟨Z489,(R (R Z5173 u14 14) u78 78),Z489,Z489⟩,⟨Z1779,(R Z7065 u16 16),Z1779,Z1779⟩,(R u113 Z2557 113),Z3420⟩,⟨⟨(R u90 (R u84 Z924 84) 90),(R Z6080 u104 104),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z2006,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2006,Z2006⟩,Z2768,Z3712⟩⟩,⟨⟨⟨Z159,(R (R Z4160 u14 14) u78 78),Z159,Z159⟩,⟨(R u23 Z1171 23),(R (R Z6700 u64 64) u128 128),(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨(R u43 Z2245 43),(R (R (R Z7596 u64 64) u92 92) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z2972 u26 26)⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R (R Z4915 u14 14) u78 78),(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,⟨(R u93 Z1554 93),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z7807 u64 64) u104 104) u128 128),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z587 u16 16),(R (R Z5189 u14 14) u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1850,(R (R Z7169 u64 64) u128 128),Z1850,Z1850⟩,Z2645,Z3495⟩,⟨⟨(R u84 Z1031 84),(R Z6234 u16 16),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z2052,(R (R (R Z7369 u16 16) u64 64) u128 128),Z2052,Z2052⟩,Z2784,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3848,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1101,Z6336,Z1101,Z1101⟩,⟨Z2075,Z7419,Z2075,Z2075⟩,(R Z2835 u87 87)⟩,⟨⟨Z189,Z4588,Z189,Z189⟩,⟨(R u84 Z1244 84),(R Z6775 u16 16),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u45 Z2301 45),Z7653,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u43 Z3007 43)⟩,⟨⟨Z381,(R (R Z5099 u14 14) u78 78),Z381,Z381⟩,⟨Z1653,Z6979,Z1653,Z1653⟩,⟨(R u113 Z2512 113),(R (R Z7847 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3260 u128 128)⟩,⟨⟨(R (R (R u15 Z747 15) u16 16) u47 47),Z5805,(R (R (R u15 Z747 15) u16 16) u47 47),(R (R (R u15 Z747 15) u16 16) u47 47)⟩,⟨(R u109 Z1925 109),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u84 Z2674 84),Z3614⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1124,Z6466,Z1124,Z1124⟩,⟨Z2204,(R (R Z7460 u64 64) u128 128),Z2204,Z2204⟩,(R Z2861 u64 64)⟩,⟨⟨Z263,(R (R Z4761 u14 14) u78 78),Z263,Z263⟩,⟨(R (R u90 (R Z1357 u89 89) 90) u92 92),Z6820,(R (R u90 (R Z1357 u89 89) 90) u92 92),(R (R u90 (R Z1357 u89 89) 90) u92 92)⟩,⟨(R u109 Z2322 109),(R (R (R Z7677 u64 64) u104 104) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u1 Z420 1),(R (R Z5161 u14 14) u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1754,(R Z7024 u104 104),Z1754,Z1754⟩,(R u49 Z2529 49),Z3357⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6032,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1976,(R Z7327 u16 16),Z1976,Z1976⟩,Z2745,Z3677⟩⟩,⟨⟨⟨Z88,(R (R Z4050 u14 14) u78 78),Z88,Z88⟩,⟨(R u23 Z1151 23),(R (R Z6598 u64 64) u128 128),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u107 Z2233 107),(R (R Z7500 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z297 u78 78),Z4881,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 (R Z1515 u89 89) 93),(R (R Z6877 u64 64) u128 128),(R u93 (R Z1515 u89 89) 93),(R u93 (R Z1515 u89 89) 93)⟩,⟨(R u109 Z2358 109),(R (R Z7781 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u90 Z501 90),(R (R Z5177 u14 14) u78 78),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1784,Z7110,Z1784,Z1784⟩,(R u49 Z2579 49),Z3437⟩,⟨⟨(R (R Z960 u20 20) u27 27),(R (R Z6098 u64 64) u128 128),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨(R Z2021 u47 47),(R (R Z7353 u16 16) u92 92),(R Z2021 u47 47),(R Z2021 u47 47)⟩,Z2772,Z3719⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4170 u14 14) u78 78),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u23 Z1203 23),Z6724,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u43 Z2249 43),(R (R Z7604 u64 64) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u90 Z2979 90)⟩,⟨⟨(R (R Z351 u79 79) u87 87),(R (R Z4919 u14 14) u78 78),(R (R Z351 u79 79) u87 87),(R (R Z351 u79 79) u87 87)⟩,⟨(R u23 Z1581 23),Z6939,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R Z2483 u104 104),(R (R (R Z7822 u64 64) u104 104) u128 128),(R Z2483 u104 104),(R Z2483 u104 104)⟩,Z3201⟩,⟨⟨Z596,Z5478,Z596,Z596⟩,⟨Z1862,(R Z7175 u16 16),Z1862,Z1862⟩,(R Z2653 u20 20),Z3506⟩,⟨⟨(R u84 Z1038 84),(R Z6248 u16 16),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z2056,(R (R Z7383 u16 16) u104 104),Z2056,Z2056⟩,Z2789,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3859,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1105,Z6368,Z1105,Z1105⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7427,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2839 u87 87)⟩,⟨⟨(R u1 Z200 1),Z4620,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1251 u87 87),Z6781,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u45 Z2309 45),Z7657,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u107 Z3033 107)⟩,⟨⟨Z387,(R (R Z5149 u14 14) u78 78),Z387,Z387⟩,⟨(R (R Z1673 u92 92) u128 128),Z7002,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,(R u113 Z2516 113),Z3318⟩,⟨⟨Z821,Z5828,Z821,Z821⟩,⟨Z1943,(R (R Z7310 u16 16) u92 92),Z1943,Z1943⟩,(R u49 Z2694 49),Z3619⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1131,Z6478,Z1131,Z1131⟩,⟨(R u43 Z2213 43),Z7469,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z2866 u64 64)⟩,⟨⟨(R Z272 u14 14),(R (R Z4765 u14 14) u78 78),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R (R u91 (R Z1407 u89 89) 91) u92 92),Z6825,(R (R u91 (R Z1407 u89 89) 91) u92 92),(R (R u91 (R Z1407 u89 89) 91) u92 92)⟩,⟨(R u109 Z2326 109),Z7682,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3099 u128 128)⟩,⟨⟨Z459,(R (R Z5165 u14 14) u78 78),Z459,Z459⟩,⟨Z1769,(R (R Z7033 u64 64) u128 128),Z1769,Z1769⟩,(R u113 Z2549 113),Z3378⟩,⟨⟨Z883,Z6044,Z883,Z883⟩,⟨Z1988,(R (R Z7333 u16 16) u92 92),Z1988,Z1988⟩,Z2751,Z3684⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4149 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1158 23),(R (R Z6650 u64 64) u128 128),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u107 Z2237 107),(R Z7552 u104 104),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z2952⟩,⟨⟨(R u23 (R u15 Z308 15) 23),Z4892,(R u23 (R u15 Z308 15) 23),(R u23 (R u15 Z308 15) 23)⟩,⟨Z1534,(R Z6895 u104 104),Z1534,Z1534⟩,⟨(R Z2381 u78 78),(R (R (R Z7786 u64 64) u104 104) u128 128),(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u43 (R u15 Z519 15) 43),(R (R Z5181 u14 14) u78 78),(R u43 (R u15 Z519 15) 43),(R u43 (R u15 Z519 15) 43)⟩,⟨(R u107 Z1819 107),(R (R Z7117 u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2604 113),Z3463⟩,⟨⟨(R u84 Z1016 84),Z6124,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2041,(R (R Z7357 u16 16) u92 92),Z2041,Z2041⟩,Z2776,Z3758⟩⟩,⟨⟨⟨Z174,(R (R Z4177 u14 14) u78 78),Z174,Z174⟩,⟨(R u23 Z1210 23),(R Z6732 u16 16),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u107 Z2269 107),(R Z7618 u104 104),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u90 Z2985 90)⟩,⟨⟨Z356,Z5012,Z356,Z356⟩,⟨(R u93 Z1602 93),(R (R Z6945 u64 64) u128 128),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u49 Z2490 49),(R (R Z7831 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3207 u128 128)⟩,⟨⟨Z613,Z5495,Z613,Z613⟩,⟨Z1873,(R Z7183 u16 16),Z1873,Z1873⟩,(R u84 Z2661 84),Z3543⟩,⟨⟨Z1042,(R Z6280 u16 16),Z1042,Z1042⟩,⟨Z2060,(R (R (R (R Z7387 u16 16) u64 64) u104 104) u128 128),Z2060,Z2060⟩,(R u23 Z2797 23),Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3826,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1091 u87 87),Z6302,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2065,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2065,Z2065⟩,Z2816⟩,⟨⟨Z180,(R (R Z4184 u14 14) u78 78),Z180,Z180⟩,⟨Z1221,(R Z6765 u16 16),Z1221,Z1221⟩,⟨(R u107 Z2274 107),(R (R Z7626 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u90 Z2990 90)⟩,⟨⟨Z365,(R (R Z5092 u14 14) u78 78),Z365,Z365⟩,⟨Z1627,Z6968,Z1627,Z1627⟩,⟨(R u49 Z2505 49),(R (R (R Z7836 u64 64) u104 104) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z618,Z5769,Z618,Z618⟩,⟨(R Z1886 u104 104),(R Z7294 u16 16),(R Z1886 u104 104),(R Z1886 u104 104)⟩,(R u84 Z2667 84),Z3559⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3864,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1110,Z6434,Z1110,Z1110⟩,⟨Z2176,(R (R Z7433 u64 64) u128 128),Z2176,Z2176⟩,Z2846⟩,⟨⟨(R u65 Z227 65),Z4716,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1350 90),Z6806,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u109 Z2314 109),Z7668,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u107 (R u91 Z3044 91) 107)⟩,⟨⟨Z400,(R (R Z5154 u14 14) u78 78),Z400,Z400⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z7008 u64 64) u128 128),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,Z2522,Z3326⟩,⟨⟨(R (R Z826 u78 78) u79 79),(R Z5968 u16 16),(R (R Z826 u78 78) u79 79),(R (R Z826 u78 78) u79 79)⟩,⟨Z1959,(R (R (R Z7319 u16 16) u64 64) u128 128),Z1959,Z1959⟩,(R u113 Z2718 113),Z3639⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3978 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1140,(R Z6560 u92 92),Z1140,Z1140⟩,⟨(R (R u43 Z2225 43) u47 47),(R (R (R Z7478 u64 64) u104 104) u128 128),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,(R (R Z2887 u104 104) u128 128)⟩,⟨⟨Z285,Z4868,Z285,Z285⟩,⟨Z1432,(R (R Z6855 u64 64) u128 128),Z1432,Z1432⟩,⟨(R u45 Z2331 45),(R (R (R Z7740 u64 64) u92 92) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨(R Z483 u26 26),(R (R Z5170 u14 14) u78 78),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1774,(R Z7056 u16 16),Z1774,Z1774⟩,(R u113 Z2554 113),Z3399⟩,⟨⟨(R u90 (R u84 Z920 84) 90),Z6066,(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨(R Z1993 u104 104),(R Z7338 u16 16),(R Z1993 u104 104),(R Z1993 u104 104)⟩,Z2762,Z3707⟩⟩,⟨⟨⟨Z139,(R (R Z4154 u14 14) u78 78),Z139,Z139⟩,⟨(R u23 Z1166 23),(R (R Z6688 u64 64) u128 128),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2242,Z7574,Z2242,Z2242⟩,(R Z2968 u26 26)⟩,⟨⟨(R u23 (R u15 Z320 15) 23),(R (R Z4912 u14 14) u78 78),(R u23 (R u15 Z320 15) 23),(R u23 (R u15 Z320 15) 23)⟩,⟨(R u93 Z1549 93),(R Z6923 u16 16),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R (R Z2456 u47 47) u64 64),(R (R Z7795 u64 64) u128 128),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3176⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R (R Z5186 u14 14) u78 78),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1840,(R Z7160 u104 104),Z1840,Z1840⟩,Z2628,Z3489⟩,⟨⟨(R u84 Z1025 84),(R (R Z6168 u64 64) u128 128),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z2048,(R (R Z7364 u16 16) u104 104),Z2048,Z2048⟩,Z2781,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3831,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1098,(R Z6326 u104 104),Z1098,Z1098⟩,⟨Z2069,Z7414,Z2069,Z2069⟩,Z2827⟩,⟨⟨Z185,Z4340,Z185,Z185⟩,⟨(R u84 Z1240 84),(R (R Z6769 u16 16) u92 92),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u107 Z2278 107),(R Z7643 u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z2999⟩,⟨⟨(R Z377 u16 16),(R (R Z5096 u14 14) u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z6976 u104 104),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2509 113),(R (R (R Z7842 u64 64) u104 104) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5788,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u45 Z1892 45),(R (R Z7301 u16 16) u104 104),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2671,Z3601⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1114,(R (R Z6448 u64 64) u128 128),Z1114,Z1114⟩,⟨Z2201,(R Z7455 u104 104),Z2201,Z2201⟩,Z2853⟩,⟨⟨(R u65 Z237 65),(R (R Z4758 u14 14) u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u90 (R Z1354 u89 89) 90) u92 92),Z6813,(R (R u90 (R Z1354 u89 89) 90) u92 92),(R (R u90 (R Z1354 u89 89) 90) u92 92)⟩,⟨(R u109 Z2319 109),(R Z7674 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3067⟩,⟨⟨(R Z404 u104 104),(R (R Z5158 u14 14) u78 78),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1731,(R (R Z7021 u64 64) u128 128),Z1731,Z1731⟩,(R u49 Z2526 49),Z3351⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6016,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1967,(R Z7323 u16 16),Z1967,Z1967⟩,(R u113 Z2726 113),Z3656⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4036,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1146,Z6588,Z1146,Z1146⟩,⟨(R u107 Z2229 107),(R (R Z7485 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R (R Z2892 u104 104) u128 128)⟩,⟨⟨(R Z294 u78 78),Z4876,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u93 Z1507 93),(R Z6870 u104 104),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2337 45),Z7772,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u90 Z495 90),(R (R Z5174 u14 14) u78 78),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1780,(R (R (R Z7067 u16 16) u64 64) u128 128),Z1780,Z1780⟩,(R u113 Z2558 113),Z3432⟩,⟨⟨(R u90 Z926 90),Z6086,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R Z2017 u47 47),(R (R (R Z7347 u16 16) u89 89) u104 104),(R Z2017 u47 47),(R Z2017 u47 47)⟩,Z2769,Z3713⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4164 u14 14) u78 78),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u23 Z1172 23),(R (R Z6708 u64 64) u128 128),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R u43 Z2246 43),(R Z7599 u104 104),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z2973⟩,⟨⟨(R Z348 u79 79),(R (R Z4916 u14 14) u78 78),(R Z348 u79 79),(R Z348 u79 79)⟩,⟨(R u90 Z1563 90),Z6933,(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z7814 u64 64) u128 128),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z588 u16 16),(R (R Z5190 u14 14) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1853,(R (R Z7171 u64 64) u128 128),Z1853,Z1853⟩,(R Z2650 u20 20),Z3496⟩,⟨⟨(R u84 Z1034 84),(R Z6240 u16 16),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z2053,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2053,Z2053⟩,Z2785,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3849,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1102,(R (R Z6346 u64 64) u128 128),Z1102,Z1102⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7422 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2836 u87 87)⟩,⟨⟨Z194,Z4592,Z194,Z194⟩,⟨(R u84 Z1245 84),(R Z6777 u16 16),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u45 Z2306 45),(R Z7654 u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u43 Z3011 43)⟩,⟨⟨Z382,(R (R Z5100 u14 14) u78 78),Z382,Z382⟩,⟨Z1659,(R (R Z6981 u64 64) u128 128),Z1659,Z1659⟩,⟨(R u113 Z2513 113),(R (R Z7848 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3261 u128 128)⟩,⟨⟨(R (R (R u15 Z748 15) u16 16) u47 47),Z5807,(R (R (R u15 Z748 15) u16 16) u47 47),(R (R (R u15 Z748 15) u16 16) u47 47)⟩,⟨(R u109 Z1930 109),(R Z7307 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2675,Z3615⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1125,(R Z6470 u104 104),Z1125,Z1125⟩,⟨Z2205,Z7464,Z2205,Z2205⟩,(R Z2862 u64 64)⟩,⟨⟨(R Z268 u14 14),(R (R Z4762 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u90 (R Z1358 u89 89) 90),Z6822,(R u90 (R Z1358 u89 89) 90),(R u90 (R Z1358 u89 89) 90)⟩,⟨(R u109 Z2323 109),Z7678,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u1 Z423 1),(R (R Z5162 u14 14) u78 78),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1755,(R (R (R Z7026 u64 64) u104 104) u128 128),Z1755,Z1755⟩,(R u49 Z2530 49),Z3359⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6038 u16 16),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1979,(R Z7328 u16 16),Z1979,Z1979⟩,Z2748,Z3679⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4052 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u23 Z1152 23),(R (R Z6600 u64 64) u128 128),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u107 Z2234 107),(R (R Z7511 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z2942 u89 89)⟩,⟨⟨(R Z298 u78 78),Z4884,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1516 93),(R (R Z6880 u64 64) u128 128),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 Z2360 109),(R Z7782 u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u90 Z505 90),(R (R Z5178 u14 14) u78 78),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u43 Z1789 43),(R Z7112 u104 104),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2588 49),Z3439⟩,⟨⟨(R u91 (R u84 Z970 84) 91),(R (R Z6100 u64 64) u128 128),(R u91 (R u84 Z970 84) 91),(R u91 (R u84 Z970 84) 91)⟩,⟨(R Z2022 u47 47),(R (R Z7354 u16 16) u92 92),(R Z2022 u47 47),(R Z2022 u47 47)⟩,Z2773,Z3722⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z4172 u14 14) u78 78),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u23 Z1204 23),(R Z6725 u104 104),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u43 Z2250 43),(R Z7612 u104 104),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u90 Z2982 90)⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R (R Z4920 u14 14) u78 78),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨(R u15 Z1582 15),(R Z6940 u104 104),(R u15 Z1582 15),(R u15 Z1582 15)⟩,⟨(R Z2484 u128 128),Z7823,(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3202⟩,⟨⟨Z602,Z5490,Z602,Z602⟩,⟨Z1863,(R Z7176 u16 16),Z1863,Z1863⟩,(R Z2654 u20 20),Z3517⟩,⟨⟨(R (R u84 Z1039 84) u92 92),(R Z6258 u16 16),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z2057,(R (R Z7384 u16 16) u104 104),Z2057,Z2057⟩,Z2792,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3860,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1106,(R (R Z6400 u64 64) u128 128),Z1106,Z1106⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7428 u104 104),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2840⟩,⟨⟨(R u1 Z206 1),Z4624,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R (R Z1275 u26 26) u27 27) u29 29),Z6784,(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R (R Z1275 u26 26) u27 27) u29 29)⟩,⟨(R u45 Z2310 45),(R (R Z7659 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u107 (R u91 Z3035 91) 107)⟩,⟨⟨Z390,(R (R Z5150 u14 14) u78 78),Z390,Z390⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z7003 u104 104),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,(R u113 Z2517 113),Z3319⟩,⟨⟨Z822,Z5843,Z822,Z822⟩,⟨Z1947,(R Z7311 u16 16),Z1947,Z1947⟩,(R u113 Z2708 113),Z3620⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3883,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1133,Z6480,Z1133,Z1133⟩,⟨(R u43 Z2214 43),(R (R Z7473 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2867⟩,⟨⟨(R Z273 u14 14),(R (R Z4766 u14 14) u78 78),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R (R u91 (R Z1408 u89 89) 91) u92 92),(R (R Z6828 u64 64) u128 128),(R (R u91 (R Z1408 u89 89) 91) u92 92),(R (R u91 (R Z1408 u89 89) 91) u92 92)⟩,⟨(R u109 Z2327 109),(R (R Z7684 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨Z463,(R (R Z5166 u14 14) u78 78),Z463,Z463⟩,⟨Z1770,(R (R Z7035 u64 64) u128 128),Z1770,Z1770⟩,(R u113 Z2550 113),Z3380⟩,⟨⟨(R (R Z904 u20 20) u26 26),Z6048,(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨Z1989,(R Z7334 u16 16),Z1989,Z1989⟩,Z2752,Z3686⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4150 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u23 Z1159 23),(R Z6660 u104 104),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u107 Z2238 107),(R (R (R Z7556 u64 64) u104 104) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2957⟩,⟨⟨(R u15 Z309 15),Z4894,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R (R Z1540 u14 14) u26 26) u29 29),(R (R Z6900 u64 64) u128 128),(R (R (R Z1540 u14 14) u26 26) u29 29),(R (R (R Z1540 u14 14) u26 26) u29 29)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7787,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u107 Z542 107),(R (R Z5182 u14 14) u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u107 Z1827 107),(R (R Z7144 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2605 113),Z3464⟩,⟨⟨(R u84 Z1018 84),(R Z6128 u89 89),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z2043 u104 104),(R (R Z7358 u16 16) u92 92),(R Z2043 u104 104),(R Z2043 u104 104)⟩,Z2777,Z3759⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z4178 u14 14) u78 78),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u23 Z1211 23),(R Z6742 u104 104),(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨(R u107 Z2270 107),(R Z7619 u104 104),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z2986⟩,⟨⟨Z357,Z5013,Z357,Z357⟩,⟨(R u91 Z1605 91),Z6959,(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u49 Z2492 49),(R (R Z7832 u64 64) u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R Z3208 u128 128)⟩,⟨⟨(R Z614 u92 92),Z5754,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1877,(R Z7184 u16 16),Z1877,Z1877⟩,(R u84 Z2663 84),Z3546⟩,⟨⟨(R Z1067 u29 29),(R (R (R Z6290 u16 16) u64 64) u128 128),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2061,(R Z7388 u16 16),Z2061,Z2061⟩,(R u23 Z2802 23),Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3827,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1095,Z6304,Z1095,Z1095⟩,⟨Z2066,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2066,Z2066⟩,Z2818⟩,⟨⟨(R u84 Z181 84),(R (R Z4185 u14 14) u78 78),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1227 u20 20),(R Z6766 u16 16),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u107 Z2275 107),(R (R Z7629 u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u90 Z2991 90)⟩,⟨⟨Z366,(R (R Z5093 u14 14) u78 78),Z366,Z366⟩,⟨Z1630,(R (R Z6970 u64 64) u128 128),Z1630,Z1630⟩,⟨(R u113 Z2506 113),(R Z7837 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u45 (R u15 Z631 15) 45),Z5770,(R u45 (R u15 Z631 15) 45),(R u45 (R u15 Z631 15) 45)⟩,⟨Z1887,(R Z7295 u16 16),Z1887,Z1887⟩,Z2668,Z3560⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1111,Z6440,Z1111,Z1111⟩,⟨Z2177,(R (R (R Z7452 u64 64) u92 92) u128 128),Z2177,Z2177⟩,Z2847⟩,⟨⟨(R u65 Z231 65),Z4720,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u90 Z1351 90),Z6809,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u109 Z2315 109),Z7669,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u107 (R u91 Z3045 91) 107)⟩,⟨⟨(R Z401 u104 104),(R (R Z5155 u14 14) u78 78),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7015 u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2523 49),Z3328⟩,⟨⟨(R (R Z827 u78 78) u79 79),Z5976,(R (R Z827 u78 78) u79 79),(R (R Z827 u78 78) u79 79)⟩,⟨Z1962,(R Z7320 u16 16),Z1962,Z1962⟩,(R u113 Z2719 113),Z3641⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3980 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1142,(R (R (R Z6568 u64 64) u92 92) u128 128),Z1142,Z1142⟩,⟨(R u107 Z2226 107),Z7479,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z2889 u104 104)⟩,⟨⟨Z286,Z4871,Z286,Z286⟩,⟨(R (R (R Z1437 u20 20) u26 26) u27 27),(R (R Z6862 u64 64) u128 128),(R (R (R Z1437 u20 20) u26 26) u27 27),(R (R (R Z1437 u20 20) u26 26) u27 27)⟩,⟨(R u45 Z2332 45),(R (R (R Z7753 u64 64) u92 92) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3105⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z5171 u14 14) u78 78),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1775,(R (R Z7062 u16 16) u104 104),Z1775,Z1775⟩,(R u113 Z2555 113),Z3412⟩,⟨⟨(R u84 Z921 84),Z6068,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1995 u104 104),(R Z7339 u16 16),(R Z1995 u104 104),(R Z1995 u104 104)⟩,Z2763,Z3708⟩⟩,⟨⟨⟨Z141,(R (R Z4156 u14 14) u78 78),Z141,Z141⟩,⟨(R u23 Z1167 23),Z6692,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u43 Z2243 43),Z7575,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z2970 u26 26)⟩,⟨⟨Z330,(R (R Z4913 u14 14) u78 78),Z330,Z330⟩,⟨(R u93 (R u90 Z1550 90) 93),(R (R Z6926 u16 16) u104 104),(R u93 (R u90 Z1550 90) 93),(R u93 (R u90 Z1550 90) 93)⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z7796 u64 64) u128 128),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,(R Z3179 u64 64)⟩,⟨⟨Z565,(R (R Z5187 u14 14) u78 78),Z565,Z565⟩,⟨Z1847,(R (R (R Z7162 u64 64) u104 104) u128 128),Z1847,Z1847⟩,Z2639,Z3491⟩,⟨⟨(R u84 Z1027 84),Z6184,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z2050,(R Z7365 u16 16),Z2050,Z2050⟩,Z2782,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3842,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1099,(R Z6328 u104 104),Z1099,Z1099⟩,⟨Z2072,(R Z7417 u104 104),Z2072,Z2072⟩,Z2830⟩,⟨⟨(R u84 Z186 84),Z4352,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1241,(R Z6770 u16 16),Z1241,Z1241⟩,⟨(R u45 Z2299 45),(R (R (R Z7651 u64 64) u92 92) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u43 Z3002 43)⟩,⟨⟨(R Z378 u16 16),(R (R Z5097 u14 14) u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6977,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),Z7843,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3255⟩,⟨⟨(R u15 Z736 15),Z5791,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u109 Z1918 109),(R Z7302 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u84 Z2672 84),Z3602⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1115,Z6458,Z1115,Z1115⟩,⟨Z2202,Z7456,Z2202,Z2202⟩,Z2856⟩,⟨⟨(R u65 Z239 65),(R (R Z4759 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u90 (R Z1355 u89 89) 90) u92 92),Z6814,(R (R u90 (R Z1355 u89 89) 90) u92 92),(R (R u90 (R Z1355 u89 89) 90) u92 92)⟩,⟨(R u109 Z2320 109),(R Z7675 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3072⟩,⟨⟨(R Z405 u104 104),(R (R Z5159 u14 14) u78 78),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1742,(R Z7022 u104 104),Z1742,Z1742⟩,(R u49 Z2527 49),Z3352⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6020,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1969,(R Z7325 u16 16),Z1969,Z1969⟩,Z2731,Z3672⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4043,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1147,Z6592,Z1147,Z1147⟩,⟨(R u107 Z2230 107),(R (R Z7487 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z295 u78 78),Z4878,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u93 (R Z1513 u89 89) 93),(R (R (R Z6873 u64 64) u104 104) u128 128),(R u93 (R Z1513 u89 89) 93),(R u93 (R Z1513 u89 89) 93)⟩,⟨(R u109 Z2356 109),(R (R Z7775 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u90 Z499 90),(R (R Z5175 u14 14) u78 78),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1781,Z7077,Z1781,Z1781⟩,Z2575,Z3433⟩,⟨⟨(R u90 Z927 90),Z6088,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R Z2018 u47 47),(R (R Z7348 u16 16) u89 89),(R Z2018 u47 47),(R Z2018 u47 47)⟩,Z2770,Z3715⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4166 u14 14) u78 78),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u23 Z1173 23),(R (R Z6712 u64 64) u128 128),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u43 Z2247 43),Z7600,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u90 Z2976 90)⟩,⟨⟨(R Z349 u87 87),(R (R Z4917 u14 14) u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1572,Z6934,Z1572,Z1572⟩,⟨Z2474,(R (R Z7816 u64 64) u128 128),Z2474,Z2474⟩,(R Z3184 u64 64)⟩,⟨⟨(R Z590 u16 16),(R (R Z5191 u14 14) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1856,(R (R Z7172 u64 64) u128 128),Z1856,Z1856⟩,(R Z2651 u20 20),Z3498⟩,⟨⟨(R (R u84 Z1036 84) u92 92),(R Z6244 u16 16),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z2054,(R Z7379 u16 16),Z2054,Z2054⟩,Z2786,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1103,(R (R Z6348 u64 64) u128 128),Z1103,Z1103⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7425,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z2837 u87 87)⟩,⟨⟨(R u1 Z195 1),Z4596,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1246 84),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨(R u45 Z2307 45),Z7655,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u107 Z3028 107)⟩,⟨⟨Z384,(R (R Z5101 u14 14) u78 78),Z384,Z384⟩,⟨Z1665,(R (R (R Z6991 u64 64) u89 89) u128 128),Z1665,Z1665⟩,⟨(R u113 Z2514 113),(R (R Z7850 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z3262 u128 128)⟩,⟨⟨(R (R (R u15 Z749 15) u16 16) u47 47),Z5818,(R (R (R u15 Z749 15) u16 16) u47 47),(R (R (R u15 Z749 15) u16 16) u47 47)⟩,⟨(R u109 Z1931 109),(R Z7308 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u49 Z2682 49),Z3616⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1127,Z6474,Z1127,Z1127⟩,⟨Z2206,(R (R Z7467 u64 64) u128 128),Z2206,Z2206⟩,(R Z2864 u64 64)⟩,⟨⟨(R Z269 u14 14),(R (R Z4763 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R u90 Z1359 90) u92 92),(R Z6823 u104 104),(R (R u90 Z1359 90) u92 92),(R (R u90 Z1359 90) u92 92)⟩,⟨(R u109 Z2324 109),Z7679,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u65 Z437 65),(R (R Z5163 u14 14) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1756,Z7027,Z1756,Z1756⟩,(R u49 Z2531 49),Z3373⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6040 u16 16),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1986,(R Z7330 u16 16),Z1986,Z1986⟩,Z2749,Z3680⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4130 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z1154 23),(R (R Z6628 u64 64) u128 128),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u107 Z2235 107),Z7536,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2946⟩,⟨⟨(R Z299 u78 78),Z4885,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u93 (R Z1517 u89 89) 93),(R (R Z6883 u64 64) u128 128),(R u93 (R Z1517 u89 89) 93),(R u93 (R Z1517 u89 89) 93)⟩,⟨(R u109 Z2361 109),(R Z7783 u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z507 u78 78),(R (R Z5179 u14 14) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u107 Z1815 107),Z7114,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2602 113),Z3460⟩,⟨⟨(R u91 (R u84 Z971 84) 91),Z6116,(R u91 (R u84 Z971 84) 91),(R u91 (R u84 Z971 84) 91)⟩,⟨Z2035,(R (R Z7355 u16 16) u92 92),Z2035,Z2035⟩,Z2774,Z3733⟩⟩,⟨⟨⟨Z172,(R (R Z4174 u14 14) u78 78),Z172,Z172⟩,⟨(R u23 Z1205 23),Z6727,(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R u43 Z2251 43),Z7613,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z2983⟩,⟨⟨Z353,Z4960,Z353,Z353⟩,⟨(R u23 (R u15 Z1592 15) 23),Z6941,(R u23 (R u15 Z1592 15) 23),(R u23 (R u15 Z1592 15) 23)⟩,⟨(R (R Z2485 u104 104) u128 128),(R (R Z7826 u64 64) u128 128),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,(R Z3205 u128 128)⟩,⟨⟨Z609,Z5493,Z609,Z609⟩,⟨Z1866,(R Z7179 u16 16),Z1866,Z1866⟩,Z2659,Z3536⟩,⟨⟨(R (R u84 Z1040 84) u92 92),(R Z6260 u16 16),(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z2058,(R (R Z7385 u16 16) u104 104),Z2058,Z2058⟩,Z2795,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1107,Z6404,Z1107,Z1107⟩,⟨Z2155,Z7429,Z2155,Z2155⟩,Z2841⟩,⟨⟨(R u65 Z221 65),Z4632,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R Z1276 u26 26) u27 27) u29 29),Z6786,(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R (R Z1276 u26 26) u27 27) u29 29)⟩,⟨(R u45 Z2311 45),Z7663,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u107 Z3037 107)⟩,⟨⟨Z391,(R (R Z5151 u14 14) u78 78),Z391,Z391⟩,⟨(R Z1675 u128 128),Z7004,(R Z1675 u128 128),(R Z1675 u128 128)⟩,(R u113 Z2518 113),Z3322⟩,⟨⟨Z823,Z5956,Z823,Z823⟩,⟨Z1955,(R Z7315 u16 16),Z1955,Z1955⟩,(R u113 Z2712 113),Z3632⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3884,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1134,(R (R Z6490 u64 64) u128 128),Z1134,Z1134⟩,⟨(R u43 Z2222 43),(R Z7474 u104 104),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2870⟩,⟨⟨Z276,(R (R Z4767 u14 14) u78 78),Z276,Z276⟩,⟨(R (R u91 (R Z1409 u89 89) 91) u92 92),(R (R (R Z6847 u64 64) u92 92) u128 128),(R (R u91 (R Z1409 u89 89) 91) u92 92),(R (R u91 (R Z1409 u89 89) 91) u92 92)⟩,⟨(R u109 Z2328 109),(R (R Z7686 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨Z474,(R (R Z5167 u14 14) u78 78),Z474,Z474⟩,⟨Z1771,(R (R Z7036 u64 64) u128 128),Z1771,Z1771⟩,(R u113 Z2551 113),Z3392⟩,⟨⟨(R (R Z905 u20 20) u26 26),Z6052,(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨(R Z1990 u104 104),(R Z7335 u16 16),(R Z1990 u104 104),(R Z1990 u104 104)⟩,Z2754,Z3688⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4151 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u23 Z1160 23),(R Z6664 u104 104),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u107 Z2239 107),Z7569,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2958⟩,⟨⟨(R u23 Z310 23),Z4896,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R (R (R Z1544 u14 14) u26 26) u29 29),(R Z6917 u16 16),(R (R (R Z1544 u14 14) u26 26) u29 29),(R (R (R Z1544 u14 14) u26 26) u29 29)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7788,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u107 Z547 107),(R (R Z5183 u14 14) u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u107 Z1828 107),(R Z7152 u104 104),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2613 113),Z3465⟩,⟨⟨(R u84 Z1019 84),(R Z6132 u92 92),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z2044 u104 104),(R (R Z7360 u16 16) u92 92),(R Z2044 u104 104),(R Z2044 u104 104)⟩,Z2778,Z3760⟩⟩,⟨⟨⟨Z176,(R (R Z4179 u14 14) u78 78),Z176,Z176⟩,⟨Z1215,(R (R Z6747 u64 64) u128 128),Z1215,Z1215⟩,⟨(R u107 Z2271 107),(R Z7620 u104 104),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u90 Z2987 90)⟩,⟨⟨Z359,Z5015,Z359,Z359⟩,⟨(R u93 (R u91 Z1611 91) 93),Z6962,(R u93 (R u91 Z1611 91) 93),(R u93 (R u91 Z1611 91) 93)⟩,⟨(R u49 Z2495 49),(R Z7833 u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3209⟩,⟨⟨(R Z615 u92 92),Z5757,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1879,(R (R (R Z7187 u16 16) u64 64) u128 128),Z1879,Z1879⟩,(R u84 Z2664 84),Z3547⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2062,(R Z7390 u16 16),Z2062,Z2062⟩,(R u23 Z2805 23),Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3829,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1096,Z6314,Z1096,Z1096⟩,⟨Z2067,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2067,Z2067⟩,Z2819⟩,⟨⟨Z182,(R (R Z4186 u14 14) u78 78),Z182,Z182⟩,⟨(R u84 Z1238 84),(R Z6767 u16 16),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u107 Z2276 107),(R (R Z7631 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u90 Z2992 90)⟩,⟨⟨Z369,(R (R Z5094 u14 14) u78 78),Z369,Z369⟩,⟨Z1636,Z6973,Z1636,Z1636⟩,⟨(R u113 Z2507 113),(R (R (R Z7839 u64 64) u104 104) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u45 (R u15 Z633 15) 45),Z5774,(R u45 (R u15 Z633 15) 45),(R u45 (R u15 Z633 15) 45)⟩,⟨(R Z1888 u104 104),(R Z7298 u16 16),(R Z1888 u104 104),(R Z1888 u104 104)⟩,(R u84 Z2669 84),Z3581⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1112,Z6444,Z1112,Z1112⟩,⟨Z2178,Z7453,Z2178,Z2178⟩,Z2850⟩,⟨⟨(R u65 Z232 65),(R (R Z4733 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1352 90),Z6811,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u109 Z2316 109),(R (R Z7672 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3052⟩,⟨⟨(R Z402 u104 104),(R (R Z5156 u14 14) u78 78),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7016 u104 104),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2524 49),Z3337⟩,⟨⟨(R Z828 u79 79),Z5980,(R Z828 u79 79),(R Z828 u79 79)⟩,⟨Z1964,(R (R Z7321 u16 16) u89 89),Z1964,Z1964⟩,(R u113 Z2720 113),Z3653⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4012,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1143,(R Z6578 u104 104),Z1143,Z1143⟩,⟨(R u107 Z2227 107),Z7480,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R (R Z2890 u104 104) u128 128)⟩,⟨⟨Z289,Z4872,Z289,Z289⟩,⟨(R u93 Z1494 93),Z6865,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2334 45),(R (R (R (R Z7758 u64 64) u92 92) u104 104) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u90 Z488 90),(R (R Z5172 u14 14) u78 78),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1778,(R Z7064 u16 16),Z1778,Z1778⟩,(R u113 Z2556 113),Z3418⟩,⟨⟨(R u90 (R u84 Z923 84) 90),(R Z6078 u104 104),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1996,(R Z7340 u16 16),Z1996,Z1996⟩,Z2764,Z3710⟩⟩,⟨⟨⟨Z156,(R (R Z4158 u14 14) u78 78),Z156,Z156⟩,⟨(R u23 Z1170 23),Z6696,(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨(R u43 Z2244 43),(R (R Z7577 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z2971 u26 26)⟩,⟨⟨Z333,(R (R Z4914 u14 14) u78 78),Z333,Z333⟩,⟨(R u93 (R u90 Z1552 90) 93),(R Z6928 u16 16),(R u93 (R u90 Z1552 90) 93),(R u93 (R u90 Z1552 90) 93)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z7802 u64 64) u128 128),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,(R Z3180 u64 64)⟩,⟨⟨Z579,(R (R Z5188 u14 14) u78 78),Z579,Z579⟩,⟨Z1849,Z7167,Z1849,Z1849⟩,Z2642,Z3493⟩,⟨⟨(R u84 Z1028 84),Z6220,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z2051,(R Z7366 u16 16),Z2051,Z2051⟩,Z2783,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3843,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1100,Z6334,Z1100,Z1100⟩,⟨Z2074,Z7418,Z2074,Z2074⟩,Z2834⟩,⟨⟨(R u84 Z187 84),Z4576,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1243,(R Z6774 u16 16),Z1243,Z1243⟩,⟨(R u45 Z2300 45),Z7652,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u43 Z3005 43)⟩,⟨⟨Z380,(R (R Z5098 u14 14) u78 78),Z380,Z380⟩,⟨(R (R Z1651 u16 16) u64 64),Z6978,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2511 113),(R (R Z7845 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3258 u128 128)⟩,⟨⟨(R (R (R u15 Z746 15) u16 16) u47 47),Z5792,(R (R (R u15 Z746 15) u16 16) u47 47),(R (R (R u15 Z746 15) u16 16) u47 47)⟩,⟨(R u109 Z1924 109),(R Z7303 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u84 Z2673 84),Z3613⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1122,Z6460,Z1122,Z1122⟩,⟨Z2203,Z7457,Z2203,Z2203⟩,Z2859⟩,⟨⟨Z247,(R (R Z4760 u14 14) u78 78),Z247,Z247⟩,⟨(R (R u90 (R Z1356 u89 89) 90) u92 92),(R (R Z6817 u64 64) u128 128),(R (R u90 (R Z1356 u89 89) 90) u92 92),(R (R u90 (R Z1356 u89 89) 90) u92 92)⟩,⟨(R u109 Z2321 109),(R Z7676 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u1 Z414 1),(R (R Z5160 u14 14) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1745,(R Z7023 u104 104),Z1745,Z1745⟩,(R u49 Z2528 49),Z3353⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z6028 u64 64) u128 128),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1975,(R (R Z7326 u16 16) u104 104),Z1975,Z1975⟩,Z2734,Z3675⟩⟩,⟨⟨⟨Z87,Z4044,Z87,Z87⟩,⟨(R u23 Z1149 23),(R (R Z6597 u64 64) u128 128),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u107 Z2232 107),(R (R Z7488 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u49 Z2911 49)⟩,⟨⟨Z296,Z4879,Z296,Z296⟩,⟨(R u93 (R Z1514 u89 89) 93),Z6874,(R u93 (R Z1514 u89 89) 93),(R u93 (R Z1514 u89 89) 93)⟩,⟨(R u109 Z2357 109),Z7778,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u109 Z3134 109)⟩,⟨⟨Z500,(R (R Z5176 u14 14) u78 78),Z500,Z500⟩,⟨Z1782,(R (R Z7106 u64 64) u128 128),Z1782,Z1782⟩,(R u49 Z2576 49),Z3434⟩,⟨⟨Z936,Z6092,Z936,Z936⟩,⟨(R Z2020 u47 47),(R (R (R (R Z7352 u16 16) u64 64) u89 89) u128 128),(R Z2020 u47 47),(R Z2020 u47 47)⟩,Z2771,Z3716⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4168 u14 14) u78 78),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1201,Z6719,Z1201,Z1201⟩,⟨(R u43 Z2248 43),Z7601,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z2978⟩,⟨⟨(R (R Z350 u79 79) u87 87),(R (R Z4918 u14 14) u78 78),(R (R Z350 u79 79) u87 87),(R (R Z350 u79 79) u87 87)⟩,⟨(R u23 (R u15 Z1580 15) 23),Z6937,(R u23 (R u15 Z1580 15) 23),(R u23 (R u15 Z1580 15) 23)⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z7819 u104 104),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,Z3189⟩,⟨⟨Z592,(R (R Z5192 u14 14) u78 78),Z592,Z592⟩,⟨Z1858,(R Z7174 u16 16),Z1858,Z1858⟩,(R Z2652 u20 20),Z3501⟩,⟨⟨(R (R u84 Z1037 84) u92 92),(R Z6246 u16 16),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z2055,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2055,Z2055⟩,Z2787,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3858,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1104,Z6352,Z1104,Z1104⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7426,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z2838 u87 87)⟩,⟨⟨(R u1 Z199 1),Z4616,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1247,Z6780,Z1247,Z1247⟩,⟨(R u45 Z2308 45),Z7656,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u107 Z3031 107)⟩,⟨⟨Z385,(R (R Z5148 u14 14) u78 78),Z385,Z385⟩,⟨(R Z1672 u92 92),(R (R (R Z7000 u64 64) u92 92) u128 128),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u113 Z2515 113),(R (R Z7851 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3317⟩,⟨⟨Z820,Z5819,Z820,Z820⟩,⟨Z1939,(R (R Z7309 u16 16) u89 89),Z1939,Z1939⟩,(R u49 Z2688 49),Z3618⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1128,Z6476,Z1128,Z1128⟩,⟨(R u43 Z2212 43),(R Z7468 u104 104),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z2865 u64 64)⟩,⟨⟨(R Z271 u14 14),(R (R Z4764 u14 14) u78 78),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u91 Z1404 91),Z6824,(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R u109 Z2325 109),(R (R Z7681 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3078 u64 64)⟩,⟨⟨(R Z455 u89 89),(R (R Z5164 u14 14) u78 78),(R Z455 u89 89),(R Z455 u89 89)⟩,⟨Z1768,(R (R Z7030 u64 64) u128 128),Z1768,Z1768⟩,(R u49 Z2532 49),Z3375⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6042,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1987,(R (R (R Z7331 u16 16) u64 64) u128 128),Z1987,Z1987⟩,Z2750,Z3683⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4132 u14 14) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u23 Z1155 23),Z6640,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u107 Z2236 107),(R (R Z7538 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2947⟩,⟨⟨Z300,Z4886,Z300,Z300⟩,⟨Z1519,(R Z6885 u16 16),Z1519,Z1519⟩,⟨(R u109 Z2363 109),(R Z7784 u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u109 Z3143 109)⟩,⟨⟨Z512,(R (R Z5180 u14 14) u78 78),Z512,Z512⟩,⟨(R u107 Z1818 107),Z7115,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2603 113),Z3462⟩,⟨⟨(R u91 Z982 91),Z6120,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2038,(R (R (R Z7356 u16 16) u92 92) u104 104),Z2038,Z2038⟩,Z2775,Z3756⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z4176 u14 14) u78 78),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u23 Z1209 23),(R (R Z6730 u64 64) u128 128),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u43 Z2252 43),(R (R Z7617 u64 64) u128 128),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z2984⟩,⟨⟨Z354,Z4961,Z354,Z354⟩,⟨(R u93 (R u91 Z1599 91) 93),Z6942,(R u93 (R u91 Z1599 91) 93),(R u93 (R u91 Z1599 91) 93)⟩,⟨(R (R Z2486 u104 104) u128 128),(R (R Z7829 u64 64) u128 128),(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,(R Z3206 u128 128)⟩,⟨⟨(R Z612 u92 92),Z5494,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1867,(R (R Z7182 u16 16) u104 104),Z1867,Z1867⟩,Z2660,Z3540⟩,⟨⟨(R (R u84 Z1041 84) u92 92),(R Z6278 u16 16),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z2059,(R (R Z7386 u16 16) u104 104),Z2059,Z2059⟩,(R u23 Z2796 23),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3862,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1108,Z6416,Z1108,Z1108⟩,⟨Z2173,Z7430,Z2173,Z2173⟩,Z2843⟩,⟨⟨(R u65 Z225 65),Z4644,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1278 u26 26) u27 27),Z6788,(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨(R (R u45 Z2312 45) u47 47),(R (R Z7666 u64 64) u128 128),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,(R u107 (R u91 Z3041 91) 107)⟩,⟨⟨Z393,(R (R Z5152 u14 14) u78 78),Z393,Z393⟩,⟨(R (R Z1677 u92 92) u128 128),Z7005,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,(R u113 Z2519 113),Z3324⟩,⟨⟨(R (R Z824 u78 78) u79 79),Z5957,(R (R Z824 u78 78) u79 79),(R (R Z824 u78 78) u79 79)⟩,⟨Z1956,(R Z7316 u16 16),Z1956,Z1956⟩,(R u113 Z2713 113),Z3633⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3885,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1137,(R (R Z6492 u64 64) u128 128),Z1137,Z1137⟩,⟨(R u43 Z2223 43),(R Z7475 u104 104),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2873⟩,⟨⟨Z277,Z4806,Z277,Z277⟩,⟨(R (R u91 (R Z1410 u89 89) 91) u92 92),Z6849,(R (R u91 (R Z1410 u89 89) 91) u92 92),(R (R u91 (R Z1410 u89 89) 91) u92 92)⟩,⟨Z2329,(R (R Z7687 u64 64) u128 128),Z2329,Z2329⟩,(R Z3102 u92 92)⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z5168 u14 14) u78 78),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1772,(R Z7054 u16 16),Z1772,Z1772⟩,(R u113 Z2552 113),Z3394⟩,⟨⟨(R Z906 u20 20),Z6054,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1991 u104 104),(R Z7336 u16 16),(R Z1991 u104 104),(R Z1991 u104 104)⟩,Z2755,Z3690⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4152 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1161 23),(R (R (R Z6672 u64 64) u104 104) u128 128),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u107 Z2240 107),(R Z7572 u104 104),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2960⟩,⟨⟨(R u23 (R u15 Z314 15) 23),(R (R Z4906 u14 14) u78 78),(R u23 (R u15 Z314 15) 23),(R u23 (R u15 Z314 15) 23)⟩,⟨(R u93 (R u90 Z1546 90) 93),(R Z6919 u16 16),(R u93 (R u90 Z1546 90) 93),(R u93 (R u90 Z1546 90) 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7790 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R (R Z5184 u14 14) u78 78),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R u107 Z1830 107),(R Z7158 u104 104),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2614 113),Z3467⟩,⟨⟨(R u84 Z1021 84),Z6136,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z2046 u104 104),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R Z2046 u104 104),(R Z2046 u104 104)⟩,Z2779,Z3761⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z4180 u14 14) u78 78),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1216,(R Z6748 u16 16),Z1216,Z1216⟩,⟨(R u107 Z2272 107),(R (R (R Z7622 u64 64) u104 104) u128 128),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u90 Z2988 90)⟩,⟨⟨Z360,Z5020,Z360,Z360⟩,⟨Z1625,(R Z6965 u104 104),Z1625,Z1625⟩,⟨(R u49 Z2496 49),(R Z7834 u104 104),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R Z3210 u128 128)⟩,⟨⟨(R Z616 u92 92),Z5762,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R Z1884 u104 104),(R (R Z7264 u64 64) u128 128),(R Z1884 u104 104),(R Z1884 u104 104)⟩,Z2665,Z3550⟩,⟨⟨(R u93 Z1077 93),Z6298,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2063,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2063,Z2063⟩,(R u23 Z2807 23),Z3817⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30287 ok30287)
