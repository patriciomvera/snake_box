import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s36671 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359063) (lf 127555295051826) (lf 57349)) (node (lf 1279072873654468620) (lf 7600923328666862616592) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 11953940559313576148996) (lf 1144024264971190330) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257831) (lf 855761998687109134) (lf 15638257831) (lf 15638257831))) (node (node (lf 40133852274697) (lf 107212047859728) (lf 40133852274697) (lf 40133852274697)) (node (lf 31339370061861) (lf 9371864807339775852568) (lf 31339370061861) (lf 31339370061861)) (node (lf 59928820162573) (lf 1004403883113906214) (lf 59928820162573) (lf 59928820162573)) (node (lf 1958119) (lf 801730904363253796) (lf 1958119) (lf 1958119))) (node (node (lf 918828891447050372) (lf 1144021518340046878) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16040583335) (lf 138546787385372) (lf 16040583335) (lf 16040583335)) (node (lf 16443482261) (lf 846766899026231304) (lf 16443482261) (lf 16443482261)) (node (lf 139104664527037) (lf 855774093315014692) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1220629) (lf 918844288233209928) (lf 1220629) (lf 1220629)) (node (lf 4362543145) (lf 900812290893873192) (lf 4362543145) (lf 4362543145)) (node (lf 2072797) (lf 8707601870102859120652) (lf 2072797) (lf 2072797)) (node (lf 3522847) (lf 97867943788586) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1335443) (lf 3162467) (lf 129754720993336) (lf 1335443)) (node (lf 8191210140627843104918) (lf 900803493189877784) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15503794375) (lf 927847082797678656) (lf 15503794375) (lf 15503794375)) (node (lf 15638241481) (lf 1062937482922655764) (lf 15638241481) (lf 15638241481))) (node (node (lf 110511187435657) (lf 107212585041944) (lf 110511187435657) (lf 110511187435657)) (node (lf 101716168319113) (lf 92362869375004) (lf 101716168319113) (lf 101716168319113)) (node (lf 130306960629901) (lf 14966734898) (lf 130306960629901) (lf 130306960629901)) (node (lf 7852679219) (lf 1044928582776586282) (lf 7852679219) (lf 7852679219))) (node (node (lf 113810124972175) (lf 107213927219244) (lf 113810124972175) (lf 113810124972175)) (node (lf 11215908654132547092496) (lf 9371720695450234617886) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 2023641) (lf 882780298319101960) (lf 2023641) (lf 2023641)) (node (lf 1148555360443678942) (lf 8560118002699601379364) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10268893319) (lf 684626310076760080) (lf 10268893319) (lf 10268893319)) (node (lf 94905178124557991190806554) (lf 94564442914860) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 876647) (lf 801717702841729036) (lf 876647) (lf 876647)) (node (lf 3457325) (lf 107763548586026) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 127556100358206) (lf 11074084997)) (node (lf 1351843) (lf 7084306412609045069848) (lf 1351843) (lf 1351843)) (node (lf 99135754527527676485877768) (lf 122606285062156) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9224444023324234301610) (lf 9002776801278559600660) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476770955) (lf 13086703644) (lf 11476770955) (lf 11476770955)) (node (lf 26941055131685) (lf 1144008871808172060) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092566125297862) (lf 936856480203276356) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 138554908754148) (lf 11946688562) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 44531361882121) (lf 139646432870435) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339638464533) (lf 864777996316704798) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777817) (lf 114358336749576) (lf 1777817) (lf 1777817)) (node (lf 3293449) (lf 9003074047650059616292) (lf 3293449) (lf 3293449))) (node (node (lf 88520954929289) (lf 1143993478645252112) (lf 88520954929289) (lf 88520954929289)) (node (lf 69823216705567) (lf 109955995090996) (lf 69823216705567) (lf 69823216705567)) (node (lf 1990819) (lf 7674674273965792755724) (lf 1990819) (lf 1990819)) (node (lf 3522871) (lf 1062950674377408560) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10134560903) (lf 3441021) (lf 10134560903) (lf 10134560903)) (node (lf 1368103) (lf 83569326587928) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443769480) (lf 114359947386960) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16980484301) (lf 846777894947979284) (lf 16980484301) (lf 16980484301))) (node (node (lf 81000833945388945089052676) (lf 878296495940796446) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130303739125901) (lf 900825483422728220) (lf 130303739125901) (lf 130303739125901)) (node (lf 12396576851988690042896) (lf 76974940848136) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523833403) (lf 747687701318516772) (lf 8523833403) (lf 8523833403))) (node (node (lf 114909770817673) (lf 138551552344122) (lf 114909770817673) (lf 114909770817673)) (node (lf 1515577) (lf 92362869473320) (lf 1515577) (lf 1515577)) (node (lf 1810587) (lf 9002677717688710758412) (lf 1810587) (lf 1810587)) (node (lf 3375385) (lf 127554489745446) (lf 3375385) (lf 3375385))) (node (node (lf 7969822186296669536392) (lf 9297933711458680799248) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115691421857) (lf 1135019264605519924) (lf 106115691421857) (lf 106115691421857)) (node (lf 15638241477) (lf 127552744914956) (lf 15638241477) (lf 15638241477)) (node (lf 3293509) (lf 15570108464) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1106053) (lf 3359067) (lf 855787295641944120) (lf 1106053)) (node (lf 10551960965571011592206) (lf 918813495263854608) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 112713432342661) (lf 113256140750906) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577781927) (lf 7674674275065304383502) (lf 16577781927) (lf 16577781927))) (node (node (lf 79791760605864921497911300) (lf 107212048171024) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57728185999397) (lf 756691601501437980) (lf 57728185999397) (lf 57728185999397)) (node (lf 100344237589254090412032012) (lf 1004407181917274154) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17114718443) (lf 882795697656070180) (lf 17114718443) (lf 17114718443))) (node (node (lf 43432789811215) (lf 864783498371137576) (lf 43432789811215) (lf 43432789811215)) (node (lf 130854635782310) (lf 756691602306826270) (lf 130854635782310) (lf 130854635782310)) (node (lf 134155184308372) (lf 747672308155727880) (lf 134155184308372) (lf 134155184308372)) (node (lf 1139548161054703804) (lf 1098968476816900132) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10182728842672787832836) (lf 927853686511222860) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 105565532782744) (lf 1134999473396383784) (lf 105565532782744) (lf 105565532782744)) (node (lf 1040479) (lf 747674507178983436) (lf 1040479) (lf 1040479)) (node (lf 3309861) (lf 9002839863767970807850) (lf 3309861) (lf 3309861)))) (node (node (node (lf 872488965) (lf 3211625) (lf 936856487249707076) (lf 872488965)) (node (lf 88521357598865) (lf 1143997876691763224) (lf 88521357598865) (lf 88521357598865)) (node (lf 8486430125394151096454) (lf 9371873840927309676616) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 6567779561946705330196) (lf 1925227) (lf 1925227))) (node (node (lf 7379382255801213173892) (lf 107212987154460) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 828755251310133384) (lf 927833887449874460) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8707854109071898132620) (lf 1062972119954849848) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577880243) (lf 97867272699952) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671480967) (lf 105564055535668) (lf 10671480967) (lf 10671480967)) (node (lf 92487031319405306755432466) (lf 918821190502875166) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 2023623) (lf 846777894142672904) (lf 2023623) (lf 2023623)) (node (lf 9408965512754617893054) (lf 101166076067876) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1253401) (lf 9371630615761105649680) (lf 1253401) (lf 1253401)) (node (lf 138551351550124) (lf 7527136367765052981292) (lf 138551351550124) (lf 138551351550124)) (node (lf 1925349) (lf 882782497342357516) (lf 1925349) (lf 1925349)) (node (lf 3309873) (lf 129753781469226) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221601413) (lf 3375481) (lf 114362363281476) (lf 13221601413)) (node (lf 1351717) (lf 774702702281457688) (lf 1351717) (lf 1351717)) (node (lf 128107132035271) (lf 1004407179904008204) (lf 128107132035271) (lf 128107132035271)) (node (lf 13429788191944845590604) (lf 855765297221992468) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 13624270987) (lf 107215269134364) (lf 13624270987) (lf 13624270987)) (node (lf 59926403964965) (lf 112155286732828) (lf 59926403964965) (lf 59926403964965)) (node (lf 8781650092016033906830) (lf 5239505895649074839560) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852597305) (lf 104466222415934) (lf 7852597305) (lf 7852597305))) (node (node (lf 10035389073414974177288) (lf 105557411708963) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11363446580124630417428) (lf 9298059819944828796958) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1007709) (lf 720654015100207116) (lf 1007709) (lf 1007709)) (node (lf 3244301) (lf 846770199574429734) (lf 3244301) (lf 3244301))) (node (node (lf 101715631349909) (lf 711647912404434960) (lf 101715631349909) (lf 101715631349909)) (node (lf 140200686117023) (lf 138546787074100) (lf 140200686117023) (lf 140200686117023)) (node (lf 7315726437) (lf 855787292689154060) (lf 7315726437) (lf 7315726437)) (node (lf 3506491) (lf 107764756545584) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208351879) (lf 3359103) (lf 11208351879) (lf 11208351879)) (node (lf 1035920284480454790) (lf 900803493190123544) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7181279307) (lf 1004393987374891044) (lf 7181279307) (lf 7181279307)) (node (lf 139104127393965) (lf 9002839851673342902292) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 81000834017453136398098436) (lf 107212987334686) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 846771849111306380) (lf 1135012667535654940) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027448521) (lf 7010402333927667777544) (lf 14027448521) (lf 14027448521)) (node (lf 17114816755) (lf 91270471270436) (lf 17114816755) (lf 17114816755))) (node (node (lf 936836693155233932) (lf 900827140743299136) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 466997) (lf 927833887449972776) (lf 466997) (lf 466997)) (node (lf 2056395) (lf 87970325856268) (lf 2056395) (lf 2056395)) (node (lf 3490073) (lf 828755793683021866) (lf 3490073) (lf 3490073))) (node (node (lf 2080612379) (lf 900799095143563280) (lf 2080612379) (lf 2080612379)) (node (lf 106115624304824) (lf 1144027563506122804) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906676901) (lf 81373390077966) (lf 15906676901) (lf 15906676901)) (node (lf 3424585) (lf 16375513136) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 12617973816) (lf 1597573)) (node (lf 86441664369572064459407374) (lf 1143993478645809168) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 13758931077) (lf 1144052852273938490) (lf 13758931077) (lf 13758931077)) (node (lf 7047274569) (lf 1062952875682791438) (lf 7047274569) (lf 7047274569))) (node (node (lf 84122371432583) (lf 878288798956634136) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727649128457) (lf 864777994168942620) (lf 57727649128457) (lf 57727649128457)) (node (lf 130305886871693) (lf 122608297689136) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040927441) (lf 11007164452) (lf 16040927441) (lf 16040927441))) (node (node (lf 9961593097067841052682) (lf 94568939159596) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 26941055115281) (lf 756691605259616286) (lf 26941055115281) (lf 26941055115281)) (node (lf 729159) (lf 765686706665242632) (lf 729159) (lf 729159)) (node (lf 1139544861982818492) (lf 7010564478907416199204) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 83572884127876) (lf 113262784675918) (lf 83572884127876) (lf 83572884127876)) (node (lf 105565532782744) (lf 900814488306352172) (lf 105565532782744) (lf 105565532782744)) (node (lf 1826975) (lf 6789167508031340363788) (lf 1826975) (lf 1826975)) (node (lf 3227943) (lf 936852087995236394) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409392645) (lf 3178861) (lf 1062963873886077008) (lf 1409392645)) (node (lf 88521290481808) (lf 7084261376612771282968) (lf 88521290481808) (lf 88521290481808)) (node (lf 57729259986953) (lf 1826899) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 7674584206371291693076) (lf 16040960235) (lf 16040960235))) (node (node (lf 7379454317793767399556) (lf 107213926793244) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1044936279962452104) (lf 94561490010140) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 44535523139599) (lf 104466221785150) (lf 44535523139599) (lf 44535523139599)) (node (lf 8389566579) (lf 127554087092272) (lf 8389566579) (lf 8389566579))) (node (node (lf 1187857) (lf 112163272884276) (lf 1187857) (lf 1187857)) (node (lf 133052920774802) (lf 1144001175226843166) (lf 133052920774802) (lf 133052920774802)) (node (lf 1777753) (lf 936852085713534984) (lf 1777753) (lf 1777753)) (node (lf 3260675) (lf 1044938478649671716) (lf 3260675) (lf 3260675))) (node (node (lf 10330428896601853558792) (lf 79168327090192) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362592315) (lf 9371810775139363586092) (lf 4362592315) (lf 4362592315)) (node (lf 1925351) (lf 1098955282677366796) (lf 1925351) (lf 1925351)) (node (lf 3277107) (lf 882803388063301680) (lf 3277107) (lf 3277107)))) (node (node (node (lf 7231862348606289805445) (lf 3473785) (lf 129757942218856) (lf 7231862348606289805445)) (node (lf 88255274378863047984037892) (lf 774702705234247704) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107668971721) (lf 122606956314666) (lf 128107668971721) (lf 128107668971721)) (node (lf 110016824868412175078228012) (lf 9932505108) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1155085) (lf 113262784528412) (lf 1155085) (lf 1155085)) (node (lf 59926672416781) (lf 139646432870428) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535523155985) (lf 6272523563778688778248) (lf 44535523155985) (lf 44535523155985)) (node (lf 1693417238545760312) (lf 1540256) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 88520417992845) (lf 109964249595962) (lf 88520417992845) (lf 88520417992845)) (node (lf 3825623079) (lf 1144001175227203614) (lf 3825623079) (lf 3825623079)) (node (lf 679963) (lf 7674485122781442850828) (lf 679963) (lf 679963)) (node (lf 3293455) (lf 855775192826642470) (lf 3293455) (lf 3293455))) (node (node (lf 119309428007061) (lf 756683906128085008) (lf 119309428007061) (lf 119309428007061)) (node (lf 35738356228145) (lf 927847081589604404) (lf 35738356228145) (lf 35738356228145)) (node (lf 7852630117) (lf 1062952875548573708) (lf 7852630117) (lf 7852630117)) (node (lf 3440961) (lf 130854501072944) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7305658333200028598407) (lf 3506559) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 22542605918217) (lf 1143997876692008984) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758980235) (lf 1004403882979688484) (lf 13758980235) (lf 13758980235)) (node (lf 69826438291535) (lf 12617678868) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 95117487743109) (lf 878307491057238046) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062952877763625100) (lf 109957605818396) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 114912724066449) (lf 81372987424776) (lf 114912724066449) (lf 114912724066449)) (node (lf 14020088513050675347548) (lf 846770199440212004) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 3422724115) (lf 927848738507571264) (lf 3422724115) (lf 3422724115)) (node (lf 3825541145) (lf 864783491727310888) (lf 3825541145) (lf 3825541145)) (node (lf 1810525) (lf 1062937482385784844) (lf 1810525) (lf 1810525)) (node (lf 3473693) (lf 1044928579018031146) (lf 3473693) (lf 3473693))) (node (node (lf 3959676955) (lf 1143993478645448720) (lf 3959676955) (lf 3959676955)) (node (lf 1597507) (lf 900825483422728250) (lf 1597507) (lf 1597507)) (node (lf 7449944167) (lf 10738581518) (lf 7449944167) (lf 7449944167)) (node (lf 3457357) (lf 9002839868166017318962) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597575) (lf 3473761) (lf 104465953177656) (lf 1597575)) (node (lf 105014166282383) (lf 774702701744455704) (lf 105014166282383) (lf 105014166282383)) (node (lf 1630279) (lf 9371846814931498893376) (lf 1630279) (lf 1630279)) (node (lf 7047028777) (lf 134149948997646) (lf 7047028777) (lf 7047028777))) (node (node (lf 84122371432581) (lf 107212584730648) (lf 84122371432581) (lf 84122371432581)) (node (lf 128104447402149) (lf 1134993975837704220) (lf 128104447402149) (lf 128104447402149)) (node (lf 121510062301325) (lf 1826864) (lf 121510062301325) (lf 121510062301325)) (node (lf 130857723298000) (lf 801734202898137130) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 113809185431691) (lf 107213926907948) (lf 113809185431691) (lf 113809185431691)) (node (lf 1369129474381414440) (lf 774706001218994206) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 581655) (lf 801715503818473480) (lf 581655) (lf 581655)) (node (lf 1720444884831944766) (lf 97867541135396) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 204823) (lf 138551552344160) (lf 204823) (lf 204823)) (node (lf 11585104751532957909034) (lf 1144008871808237612) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1585320401457348688) (lf 8560054939110678544396) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195179) (lf 12617859114) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630683653) (lf 3342701) (lf 15570796648) (lf 4630683653)) (node (lf 303139) (lf 9371657641756916432920) (lf 303139) (lf 303139)) (node (lf 57729259970569) (lf 122604673695752) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 765693303735009300) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033271307) (lf 13086654492) (lf 5033271307) (lf 5033271307)) (node (lf 90068884532266470469812234) (lf 918828887084204060) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100949364644900102929465358) (lf 1540191) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852564533) (lf 828760198708920370) (lf 7852564533) (lf 7852564533))) (node (node (lf 26939175854089) (lf 10939531316) (lf 26939175854089) (lf 26939175854089)) (node (lf 64325255864371) (lf 86867861520414) (lf 64325255864371) (lf 64325255864371)) (node (lf 729161) (lf 12617580552) (lf 729161) (lf 729161)) (node (lf 3350935) (lf 8707718976887310499876) (lf 3350935) (lf 3350935))) (node (node (lf 10330573028832560971784) (lf 918813493921284112) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8523358271) (lf 9371864818334892130348) (lf 8523358271) (lf 8523358271)) (node (lf 1990891) (lf 9002812825677532119052) (lf 1990891) (lf 1990891)) (node (lf 3359031) (lf 103366441500720) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617368583) (lf 3219847) (lf 2617368583) (lf 2617368583)) (node (lf 1026915284316102818) (lf 864774695634239512) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 8560262142083443769540) (lf 122607895838776) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 139104127639725) (lf 7674647256766074994708) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 42333143965709) (lf 138551552344092) (lf 42333143965709) (lf 42333143965709)) (node (lf 95119232770189) (lf 113254932627484) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750395977) (lf 7010393326728413020168) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523849851) (lf 15570567272) (lf 8523849851) (lf 8523849851))) (node (node (lf 114909770817679) (lf 10939531322) (lf 114909770817679) (lf 114909770817679)) (node (lf 1396149973103820838) (lf 7379472340983537303592) (lf 1396149973103820838) (lf 1396149973103820838)) (node (lf 104576584825608356753915930) (lf 666609713886167052) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3391763) (lf 101166210285606) (lf 3391763) (lf 3391763))) (node (node (lf 119309428007049) (lf 774698304637599760) (lf 119309428007049) (lf 119309428007049)) (node (lf 175926223028272) (lf 109957605818420) (lf 175926223028272) (lf 175926223028272)) (node (lf 7852564517) (lf 104463000387596) (lf 7852564517) (lf 7852564517)) (node (lf 3178821) (lf 12751192112) (lf 3178821) (lf 3178821)))) (node (node (node (lf 40133852209159) (lf 107212047613968) (lf 40133852209159) (lf 40133852209159)) (node (lf 57727649128487) (lf 9371810764144247308312) (lf 57727649128487) (lf 57727649128487)) (node (lf 1679437) (lf 1062972118612672548) (lf 1679437) (lf 1679437)) (node (lf 16040943823) (lf 129752305074196) (lf 16040943823) (lf 16040943823))) (node (node (lf 774698310208405636) (lf 89620801650718) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819193999) (lf 112156629106716) (lf 12819193999) (lf 12819193999)) (node (lf 942163) (lf 10738532360) (lf 942163) (lf 942163)) (node (lf 139105067245805) (lf 93469494558756) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10403094675) (lf 107215269396544) (lf 10403094675) (lf 10403094675)) (node (lf 4362543157) (lf 864783493874843688) (lf 4362543157) (lf 4362543157)) (node (lf 8389369933) (lf 6567779557548658819084) (lf 8389369933) (lf 8389369933)) (node (lf 3408159) (lf 6789203553321033809962) (lf 3408159) (lf 3408159))) (node (node (lf 86871821664394) (lf 1134986279256539152) (lf 86871821664394) (lf 86871821664394)) (node (lf 1630403) (lf 1135012667535654970) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 846770197963816974) (lf 6912794663) (lf 6912794663)) (node (lf 3457359) (lf 1098981675117740082) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 90117) (lf 3408215) (lf 9003074055346641010738) (lf 90117)) (node (lf 10478164980977407000588) (lf 864770299735310352) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11953940561512599404548) (lf 112156629106746) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577847527) (lf 936826793187737614) (lf 16577847527) (lf 16577847527))) (node (node (lf 40134926016521) (lf 864780748316999696) (lf 40134926016521) (lf 40134926016521)) (node (lf 26940786647049) (lf 1134990677303361560) (lf 26940786647049) (lf 26940786647049)) (node (lf 51132458639373) (lf 1044957720237375526) (lf 51132458639373) (lf 51132458639373)) (node (lf 17114718415) (lf 828752502127525924) (lf 17114718415) (lf 17114718415))) (node (node (lf 918828891648401540) (lf 774711505823563816) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16040386703) (lf 139646433230876) (lf 16040386703) (lf 16040386703)) (node (lf 16443285653) (lf 8560027915313891016712) (lf 16443285653) (lf 16443285653)) (node (lf 139104664395965) (lf 882795691481890852) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 15944596496403) (lf 927851487487967304) (lf 15944596496403) (lf 15944596496403)) (node (lf 4362543129) (lf 9371846801737359360040) (lf 4362543129) (lf 4362543129)) (node (lf 16980353229) (lf 9002749775282748817420) (lf 16980353229) (lf 16980353229)) (node (lf 3178789) (lf 846777896424374314) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597587) (lf 3309923) (lf 134152767569976) (lf 1597587)) (node (lf 8191210140627843104910) (lf 918817891967795224) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13490512007) (lf 1135012667535917120) (lf 13490512007) (lf 13490512007)) (node (lf 15638241449) (lf 10738630676) (lf 15638241449) (lf 15638241449))) (node (node (lf 110512261177481) (lf 1135014318682636312) (lf 110512261177481) (lf 110512261177481)) (node (lf 128105521160357) (lf 864783491727163420) (lf 128105521160357) (lf 128105521160357)) (node (lf 8707854109071898132676) (lf 103366441721912) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577896691) (lf 1062942981286101034) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892722831) (lf 1135001675037114412) (lf 13892722831) (lf 13892722831)) (node (lf 1466419) (lf 86865311334430) (lf 1466419) (lf 1466419)) (node (lf 1777815) (lf 1044909887320358920) (lf 1777815) (lf 1777815)) (node (lf 1148555360443547838) (lf 8707691955289546227748) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10671546515) (lf 5829855753602429288464) (lf 10671546515) (lf 10671546515)) (node (lf 139101174472877) (lf 1135001672419328044) (lf 139101174472877) (lf 139101174472877)) (node (lf 843843) (lf 828739301008605196) (lf 843843) (lf 843843)) (node (lf 3178801) (lf 114360618450986) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221568645) (lf 3178869) (lf 129755123646526) (lf 13221568645)) (node (lf 1368227) (lf 7379454317788934766616) (lf 1368227) (lf 1368227)) (node (lf 99135754527527676485861384) (lf 1004392886252634124) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1941613) (lf 93468420816916) (lf 1941613) (lf 1941613))) (node (node (lf 13624254603) (lf 105557411520540) (lf 13624254603) (lf 13624254603)) (node (lf 26941055131661) (lf 3892740124) (lf 26941055131661) (lf 26941055131661)) (node (lf 8191291231262545068174) (lf 13154017348) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114783987) (lf 103366442352696) (lf 17114783987) (lf 17114783987))) (node (node (lf 44533509398541) (lf 139648916504628) (lf 44533509398541) (lf 44533509398541)) (node (lf 64325255864357) (lf 9298023791147809767454) (lf 64325255864357) (lf 64325255864357)) (node (lf 14564270233) (lf 127552476479496) (lf 14564270233) (lf 14564270233)) (node (lf 3326217) (lf 129753378816036) (lf 3326217) (lf 3326217))) (node (node (lf 101715631349911) (lf 711647909451644944) (lf 101715631349911) (lf 101715631349911)) (node (lf 8523341855) (lf 112155286782004) (lf 8523341855) (lf 8523341855)) (node (lf 1597603) (lf 8707691942095406694412) (lf 1597603) (lf 1597603)) (node (lf 3359035) (lf 1098979471933243440) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208302727) (lf 3473789) (lf 11208302727) (lf 11208302727)) (node (lf 10847144904496058220550) (lf 1134990677303001112) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8560262142083443753096) (lf 134155385176180) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16980484269) (lf 7010591491709087449108) (lf 16980484269) (lf 16980484269))) (node (node (lf 81000834017446539126980612) (lf 86864908541982) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915460010125) (lf 918839882200645660) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858317001) (lf 720654014831771656) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114833147) (lf 6789149506826970382372) (lf 17114833147) (lf 17114833147))) (node (node (lf 720655664502898824) (lf 139648916504634) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 4362543157) (lf 864783491727261736) (lf 4362543157) (lf 4362543157)) (node (lf 1827019) (lf 81373255860236) (lf 1827019) (lf 1827019)) (node (lf 3408153) (lf 129753513033766) (lf 3408153) (lf 3408153))) (node (node (lf 7969822190145161576584) (lf 9371720687753653223440) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 106115691389089) (lf 1144026463994478644) (lf 106115691389089) (lf 106115691389089)) (node (lf 15638241445) (lf 9003074034455920082956) (lf 15638241445) (lf 15638241445)) (node (lf 3342661) (lf 1099008059235991600) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 936852088934760504) (lf 1138821)) (node (lf 10551960982613777399830) (lf 9298077826646756917264) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15369576645) (lf 1135020364117164090) (lf 15369576645) (lf 15369576645)) (node (lf 15503777959) (lf 101164599672846) (lf 15503777959) (lf 15503777959))) (node (node (lf 79791760605869319544422404) (lf 1135014318145765392) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727112224777) (lf 774706000279355420) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114947084) (lf 122607492284464) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114718415) (lf 1044925284241702948) (lf 17114718415) (lf 17114718415))) (node (node (lf 43432789794827) (lf 878307491728326696) (lf 43432789794827) (lf 43432789794827)) (node (lf 130853293572238) (lf 756691602709479454) (lf 130853293572238) (lf 130853293572238)) (node (lf 134154915709076) (lf 6789149491433807593480) (lf 134154915709076) (lf 134154915709076)) (node (lf 1139548161054572732) (lf 11006246948) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10182836931262867980292) (lf 112163273048140) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12886417576) (lf 1144006672785342504) (lf 12886417576) (lf 12886417576)) (node (lf 778271) (lf 8560036924712169029644) (lf 778271) (lf 778271)) (node (lf 3326245) (lf 101166478721066) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1409359877) (lf 3228009) (lf 1044942878306795588) (lf 1409359877)) (node (lf 106113677910169) (lf 6346391613663047041048) (lf 106113677910169) (lf 106113677910169)) (node (lf 1646665) (lf 1135019264605683788) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 6789140490831622602772) (lf 7449976939) (lf 7449976939))) (node (node (lf 7379454313395251101828) (lf 92369915805724) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1044936279962468516) (lf 92365419511836) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8707854107422429315212) (lf 1099000916973879352) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846315699) (lf 101165807632432) (lf 16846315699) (lf 16846315699))) (node (node (lf 113810124955783) (lf 107215269134388) (lf 113810124955783) (lf 113810124955783)) (node (lf 12013813906) (lf 927828389891833886) (lf 12013813906) (lf 12013813906)) (node (lf 1630359) (lf 8560117987306438590472) (lf 1630359) (lf 1630359)) (node (lf 3162371) (lf 855787294299766820) (lf 3162371) (lf 3162371))) (node (node (lf 31337759301641) (lf 711647907975233552) (lf 31337759301641) (lf 31337759301641)) (node (lf 16912982188) (lf 7600923344060025405484) (lf 16912982188) (lf 16912982188)) (node (lf 1990885) (lf 936825693676109836) (lf 1990885) (lf 1990885)) (node (lf 3326257) (lf 134151828045866) (lf 3326257) (lf 3326257)))) (node (node (node (lf 11074183301) (lf 3408249) (lf 129755526299716) (lf 11074183301)) (node (lf 29140078370853) (lf 774702702684110872) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107132035269) (lf 9395920908) (lf 128107132035269) (lf 128107132035269)) (node (lf 13429788191944845590572) (lf 882786895388868628) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11476885643) (lf 109964249595932) (lf 11476885643) (lf 11476885643)) (node (lf 59926403964941) (lf 113254932578332) (lf 59926403964941) (lf 59926403964941)) (node (lf 1712209) (lf 720652915320127496) (lf 1712209) (lf 1712209)) (node (lf 206715971502168) (lf 114361827065936) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 10035389090457605750796) (lf 105564055535674) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11363716797751741530132) (lf 918821191845249054) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 761883) (lf 639588116121894924) (lf 761883) (lf 761883)) (node (lf 3293453) (lf 8707628905994274553894) (lf 3293453) (lf 3293453))) (node (node (lf 119307817394325) (lf 9297870661063897497616) (lf 119307817394325) (lf 119307817394325)) (node (lf 17114325151) (lf 139646432919604) (lf 17114325151) (lf 17114325151)) (node (lf 7852597349) (lf 882808890453426188) (lf 7852597349) (lf 7852597349)) (node (lf 3350935) (lf 114361826410544) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 3383707) (lf 13355835527) (lf 13355835527)) (node (lf 1384489) (lf 918817891968040984) (lf 1384489) (lf 1384489)) (node (lf 5167996939) (lf 1004396186398179364) (lf 5167996939) (lf 5167996939)) (node (lf 9298226494919463764140) (lf 101165002326036) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 95117487743115) (lf 89620801339422) (lf 95117487743115) (lf 95117487743115)) (node (lf 1062952877763674276) (lf 1144019866924613660) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 114912858284177) (lf 78074452492296) (lf 114912858284177) (lf 114912858284177)) (node (lf 17114816747) (lf 765702099828031524) (lf 17114816747) (lf 17114816747))) (node (node (lf 936836693155233928) (lf 918839888039215168) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 4362543145) (lf 92365419610152) (lf 4362543145) (lf 4362543145)) (node (lf 1663131) (lf 103364831576076) (lf 1663131) (lf 1663131)) (node (lf 3375389) (lf 103365501911082) (lf 3375389) (lf 3375389))) (node (node (lf 3959660571) (lf 918813493921480720) (lf 3959660571) (lf 3959660571)) (node (lf 106115624304800) (lf 138546787385396) (lf 106115624304800) (lf 106115624304800)) (node (lf 16443547845) (lf 765699907113009166) (lf 16443547845) (lf 16443547845)) (node (lf 3457353) (lf 846777896961245234) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 7231979461982978293816) (lf 1138823)) (node (lf 88521357615255) (lf 9372080975723843518480) (lf 88521357615255) (lf 88521357615255)) (node (lf 125907840311429) (lf 7600959383852160712768) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047274537) (lf 12617629710) (lf 7047274537) (lf 7047274537))) (node (node (lf 92918464454791) (lf 878296495538143256) (lf 92918464454791) (lf 92918464454791)) (node (lf 57728185999369) (lf 900806791724777500) (lf 57728185999369) (lf 57728185999369)) (node (lf 121510062301381) (lf 114354779979824) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906709713) (lf 765703206855852070) (lf 15906709713) (lf 15906709713))) (node (node (lf 9961593097067841052678) (lf 107213926858796) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 35737416605713) (lf 9297915704756752678942) (lf 35737416605713) (lf 35737416605713)) (node (lf 729111) (lf 6789167505832317108232) (lf 729111) (lf 729111)) (node (lf 2089087) (lf 7674647265562168016932) (lf 2089087) (lf 2089087))) (node (node (lf 1237015) (lf 1135020368882270286) (lf 1237015) (lf 1237015)) (node (lf 105565532782744) (lf 918828887084269612) (lf 105565532782744) (lf 105565532782744)) (node (lf 12986944728738600517712) (lf 846770197829599244) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309863) (lf 1044938479052324906) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483134469) (lf 3195245) (lf 1071971073140834384) (lf 2483134469)) (node (lf 105563922088088) (lf 7526983234382605828120) (lf 105563922088088) (lf 105563922088088)) (node (lf 57729796874309) (lf 1004379691844468744) (lf 57729796874309) (lf 57729796874309)) (node (lf 16846266603) (lf 8707601874500905631764) (lf 16846266603) (lf 16846266603))) (node (node (lf 1138699) (lf 3489947676) (lf 1138699) (lf 1138699)) (node (lf 1400875) (lf 94561892663324) (lf 1400875) (lf 1400875)) (node (lf 61028331806735) (lf 114361826435152) (lf 61028331806735) (lf 61028331806735)) (node (lf 7852679221) (lf 129753110380592) (lf 7852679221) (lf 7852679221))) (node (node (lf 9346855575561) (lf 113260637044788) (lf 9346855575561) (lf 9346855575561)) (node (lf 133052920774802) (lf 864777994169171998) (lf 133052920774802) (lf 133052920774802)) (node (lf 6510288969) (lf 1044938476770623496) (lf 6510288969) (lf 6510288969)) (node (lf 3285391) (lf 1062952877159186468) (lf 3285391) (lf 3285391))) (node (node (lf 10330573011789929414664) (lf 79168729743376) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35738356244511) (lf 9298059827641410191404) (lf 35738356244511) (lf 35738356244511)) (node (lf 1990887) (lf 9395634188) (lf 1990887) (lf 1990887)) (node (lf 3326259) (lf 1062947375842476080) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1006706695) (lf 3506553) (lf 134156257230956) (lf 1006706695)) (node (lf 88255274414891845003001860) (lf 9297933715856727310360) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 119311039013001) (lf 10738098224) (lf 119311039013001) (lf 119311039013001)) (node (lf 16980484331) (lf 6789203541226405904404) (lf 16980484331) (lf 16980484331))) (node (node (lf 42332338626571) (lf 10939531292) (lf 42332338626571) (lf 42332338626571)) (node (lf 59926403915789) (lf 105557411708956) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750412361) (lf 630578717843881992) (lf 53331750412361) (lf 53331750412361)) (node (lf 206715166064696) (lf 12751994942) (lf 206715166064696) (lf 206715166064696))) (node (node (lf 114908697059469) (lf 112163272884282) (lf 114908697059469) (lf 114908697059469)) (node (lf 4228325415) (lf 9372080983420424912926) (lf 4228325415) (lf 4228325415)) (node (lf 1007691) (lf 78074720927756) (lf 1007691) (lf 1007691)) (node (lf 3326223) (lf 1044926379994775590) (lf 3326223) (lf 3326223))) (node (node (lf 101715631349897) (lf 7527028265980833103888) (lf 101715631349897) (lf 101715631349897)) (node (lf 1441187619047669808) (lf 105559559241780) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7315693637) (lf 1098981672567603212) (lf 7315693637) (lf 7315693637)) (node (lf 3506497) (lf 134153036005424) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1122313) (lf 3539327) (lf 1122313) (lf 1122313)) (node (lf 57727112241189) (lf 7527136356769936703512) (lf 57727112241189) (lf 57727112241189)) (node (lf 15772278987) (lf 122608164306980) (lf 15772278987) (lf 15772278987)) (node (lf 1648386740300103782) (lf 8707718968091217477652) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 112709673787525) (lf 900827138461597726) (lf 112709673787525) (lf 112709673787525)) (node (lf 12819194023) (lf 1135017065582231580) (lf 12819194023) (lf 12819194023)) (node (lf 14027432081) (lf 765699906710355976) (lf 14027432081) (lf 14027432081)) (node (lf 1711436586065756252) (lf 7010528450110397169700) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 3422740499) (lf 105559559241763) (lf 3422740499) (lf 3422740499)) (node (lf 466985) (lf 92365419659304) (lf 466985) (lf 466985)) (node (lf 6510321741) (lf 10738565132) (lf 6510321741) (lf 6510321741)) (node (lf 3490077) (lf 1062942977795948586) (lf 3490077) (lf 3490077))) (node (node (lf 3959644171) (lf 864770297587777552) (lf 3959644171) (lf 3959644171)) (node (lf 565315) (lf 918839882200645690) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 738668407435853838) (lf 7047274567) (lf 7047274567)) (node (lf 3359055) (lf 101167015591986) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204363) (lf 3490145) (lf 107764488110136) (lf 1204363)) (node (lf 87421577519247) (lf 83566373601304) (lf 87421577519247) (lf 87421577519247)) (node (lf 5302198343) (lf 918839883542921280) (lf 5302198343) (lf 5302198343)) (node (lf 13282128667113555558440) (lf 738678309751390228) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 92918464454789) (lf 864780748853870616) (lf 92918464454789) (lf 92918464454789)) (node (lf 101716168335497) (lf 1144001175226662940) (lf 101716168335497) (lf 101716168335497)) (node (lf 130306155323533) (lf 1004403883919212594) (lf 130306155323533) (lf 130306155323533)) (node (lf 15973843152) (lf 828755800662409258) (lf 15973843152) (lf 15973843152))) (node (node (lf 87420906365063) (lf 864785697394393132) (lf 87420906365063) (lf 87420906365063)) (node (lf 1369121227708629008) (lf 7084324430306089467934) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 12617996333166321254422) (lf 828737101985349640) (lf 12617996333166321254422) (lf 12617996333166321254422)) (node (lf 1720444884026638398) (lf 846777896021721124) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 253975) (lf 139648916504672) (lf 253975) (lf 253975)) (node (lf 11585104751532957909018) (lf 864785690750566444) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1585320401457315920) (lf 8707628891700623392780) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244331) (lf 8707718980185845383210) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630814725) (lf 3162479) (lf 15839232108) (lf 4630814725)) (node (lf 319523) (lf 6346436649659320827928) (lf 319523) (lf 319523)) (node (lf 57729796874249) (lf 1004403881100640264) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943787) (lf 6567806583544469602324) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885804043) (lf 3892600860) (lf 2885804043) (lf 2885804043)) (node (lf 15772000427) (lf 927836086473162780) (lf 15772000427) (lf 15772000427)) (node (lf 100949364644900102929432590) (lf 1827004) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13724936101522781798452) (lf 103366039699506) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 44531361898505) (lf 6442999860) (lf 44531361898505) (lf 44531361898505)) (node (lf 29140480991253) (lf 1134993975837933598) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973286937) (lf 8707718961494147710984) (lf 5973286937) (lf 5973286937)) (node (lf 3178761) (lf 104464611000356) (lf 3178761) (lf 3178761))) (node (node (lf 88520954929301) (lf 927820693310242832) (lf 88520954929301) (lf 88520954929301)) (node (lf 69823350956063) (lf 1135001672419639340) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925315) (lf 97865930522636) (lf 1925315) (lf 1925315)) (node (lf 3408183) (lf 855785088431358000) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2617434119) (lf 3375485) (lf 2617434119) (lf 2617434119)) (node (lf 8412490009117514285188) (lf 900803493190074392) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7969930299079227113608) (lf 12617777235) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16980484325) (lf 8707664924895688933396) (lf 16980484325) (lf 16980484325))) (node (node (lf 42334217707533) (lf 139648916504604) (lf 42334217707533) (lf 42334217707533)) (node (lf 130303739125925) (lf 6442926108) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388905489) (lf 7674476113383164837896) (lf 44535388905489) (lf 44535388905489)) (node (lf 8389615675) (lf 15839002732) (lf 8389615675) (lf 8389615675))) (node (node (lf 88520417976457) (lf 6442999866) (lf 88520417976457) (lf 88520417976457)) (node (lf 1396149973103820822) (lf 7527046293573482151976) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 1827037) (lf 6567707499954620760076) (lf 1827037) (lf 1827037)) (node (lf 3178773) (lf 936852087726800934) (lf 3178773) (lf 3178773))) (node (node (lf 6789122479188201341064) (lf 7084324422609508073488) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1441187619047669808) (lf 1135017065582231604) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6778560549) (lf 107761535320076) (lf 6778560549) (lf 6778560549)) (node (lf 3195205) (lf 936856480001851440) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13745036271621) (lf 878288798419763216) (lf 13745036271621) (lf 13745036271621)) (node (lf 31338833174537) (lf 9371846792941266337816) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928551710733) (lf 1099000915631702052) (lf 59928551710733) (lf 59928551710733)) (node (lf 1958123) (lf 134150351650836) (lf 1958123) (lf 1958123))) (node (node (lf 918813498284261508) (lf 107212987695134) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040583339) (lf 1135019264605519900) (lf 16040583339) (lf 16040583339)) (node (lf 679955) (lf 6125057697579801018376) (lf 679955) (lf 679955)) (node (lf 139105067245757) (lf 801730896981262372) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12013707411) (lf 1135012670153392192) (lf 12013707411) (lf 12013707411)) (node (lf 31339638497305) (lf 9371810772940340330536) (lf 31339638497305) (lf 31339638497305)) (node (lf 6241755165) (lf 6789140486433576091660) (lf 6241755165) (lf 6241755165)) (node (lf 3440927) (lf 846774597889441834) (lf 3440927) (lf 3440927))) (node (node (lf 1279038238836817932) (lf 1143993478645497872) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1663171) (lf 1144019866924613690) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 93468018163726) (lf 16040927463) (lf 16040927463)) (node (lf 3539279) (lf 12617924658) (lf 3539279) (lf 3539279)))))) (node (node (node (node (node (lf 90119) (lf 3424599) (lf 129754318340146) (lf 90119)) (node (lf 1279072873654419468) (lf 9298023783451228373008) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 13758963909) (lf 1135019264605519930) (lf 13758963909) (lf 13758963909)) (node (lf 16040911047) (lf 9529851918) (lf 16040911047) (lf 16040911047))) (node (node (lf 40134926082057) (lf 878307490117713936) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727649128485) (lf 1143997876692320280) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928551661581) (lf 1004403883382341674) (lf 59928551661581) (lf 59928551661581)) (node (lf 2089199) (lf 103365100175396) (lf 2089199) (lf 2089199))) (node (node (lf 1171471) (lf 92369915953192) (lf 1171471) (lf 1171471)) (node (lf 16040583311) (lf 1144052852273938460) (lf 16040583311) (lf 16040583311)) (node (lf 134155184308420) (lf 8707601867903835865096) (lf 134155184308420) (lf 134155184308420)) (node (lf 139104127525053) (lf 1044925280483147812) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 15944596496389) (lf 109964249792584) (lf 15944596496389) (lf 15944596496389)) (node (lf 3825541145) (lf 7600977385056530694184) (lf 3825541145) (lf 3825541145)) (node (lf 794719) (lf 90169349013516) (lf 794719) (lf 794719)) (node (lf 3195173) (lf 7010591503803715354666) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7158066364012550996100) (lf 3342691) (lf 936853188714823742) (lf 7158066364012550996100)) (node (lf 8191210140627843072142) (lf 83569326391320) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15503843527) (lf 1144019866924875840) (lf 15503843527) (lf 15503843527)) (node (lf 15638012073) (lf 6272631656766815633428) (lf 15638012073) (lf 15638012073))) (node (node (lf 110512261243017) (lf 1144021517937393688) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104447385737) (lf 900812289282998300) (lf 128104447385737) (lf 128104447385737)) (node (lf 8117504253868195217548) (lf 855785089840693304) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16846332147) (lf 1098971778305130538) (lf 16846332147) (lf 16846332147))) (node (node (lf 10671480971) (lf 10939220020) (lf 10671480971) (lf 10671480971)) (node (lf 3959857203) (lf 864777994169122846) (lf 3959857203) (lf 3959857203)) (node (lf 1827015) (lf 9127198728) (lf 1827015) (lf 1827015)) (node (lf 1148555359906676926) (lf 8781478931584518651940) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10671546503) (lf 684626311687372816) (lf 10671546503) (lf 10671546503)) (node (lf 12886450348) (lf 1144008871808286764) (lf 12886450348) (lf 12886450348)) (node (lf 106994141370981130044981282) (lf 103363488645132) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211569) (lf 8707908131370195288106) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10000375941) (lf 3277173) (lf 130854635290686) (lf 10000375941)) (node (lf 1400995) (lf 756688306724732952) (lf 1400995) (lf 1400995)) (node (lf 128106595147973) (lf 1004403881369075724) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792478797) (lf 801722100888240148) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10403045515) (lf 105564055535644) (lf 10403045515) (lf 10403045515)) (node (lf 59926672416811) (lf 105557411659804) (lf 59926672416811) (lf 59926672416811)) (node (lf 8781650092566125297806) (lf 13959323728) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114783975) (lf 1044936279357980728) (lf 17114783975) (lf 17114783975))) (node (node (lf 44533509398537) (lf 139646432993332) (lf 44533509398537) (lf 44533509398537)) (node (lf 64325255864341) (lf 9371810767442782191646) (lf 64325255864341) (lf 64325255864341)) (node (lf 761939) (lf 129751499767816) (lf 761939) (lf 761939)) (node (lf 3178765) (lf 134151425392676) (lf 3178765) (lf 3178765))) (node (node (lf 101715094462601) (lf 711647909854298128) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953575583) (lf 113254932627508) (lf 12953575583) (lf 12953575583)) (node (lf 8929278100447367282850) (lf 9002839847275296391180) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391803) (lf 12348489776) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355786375) (lf 3506557) (lf 13355786375) (lf 13355786375)) (node (lf 11342766215) (lf 1143997876691959832) (lf 11342766215) (lf 11342766215)) (node (lf 1663051) (lf 1310803) (lf 1663051) (lf 1663051)) (node (lf 15906480301) (lf 7674674278363839266836) (lf 15906480301) (lf 15906480301))) (node (node (lf 81000834017453136398098442) (lf 89620801290270) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 130304812884133) (lf 927847081589604380) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027448525) (lf 639585917098639368) (lf 14027448525) (lf 14027448525)) (node (lf 16980599027) (lf 846768000416923684) (lf 16980599027) (lf 16980599027))) (node (node (lf 7674566190327676371080) (lf 139651063988282) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3825639465) (lf 900812289283096616) (lf 3825639465) (lf 3825639465)) (node (lf 2056415) (lf 738678309214519308) (lf 2056415) (lf 2056415)) (node (lf 3424537) (lf 130853024677926) (lf 3424537) (lf 3424537))) (node (node (lf 7969822190145161560200) (lf 79168729939984) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 106115557171361) (lf 113256140750900) (lf 106115557171361) (lf 106115557171361)) (node (lf 16443613413) (lf 129751768203276) (lf 16443613413) (lf 16443613413)) (node (lf 3293511) (lf 15838576688) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 1044938479991849016) (lf 1204357)) (node (lf 10551960982613777399822) (lf 9371864802941729341456) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 13490495621) (lf 138546787385402) (lf 13490495621) (lf 13490495621)) (node (lf 9076870068535266164902) (lf 855787292823371790) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 79791760605869320014209030) (lf 1144021517400522768) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 31339370061833) (lf 86864908501020) (lf 31339370061833) (lf 31339370061833)) (node (lf 114912724082885) (lf 122607894986800) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040960233) (lf 1062939682751217700) (lf 16040960233) (lf 16040960233))) (node (node (lf 9961376916589078724614) (lf 92369916264488) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 130854635782286) (lf 7084306415907579953182) (lf 130854635782286) (lf 130854635782286)) (node (lf 134155184144532) (lf 8560036922513145774088) (lf 134155184144532) (lf 134155184144532)) (node (lf 1139548160517701820) (lf 6789203550022498926628) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10268876947) (lf 1135019269370642508) (lf 10268876947) (lf 10268876947)) (node (lf 12886417560) (lf 94561892728876) (lf 12886417560) (lf 12886417560)) (node (lf 1827023) (lf 91268860657676) (lf 1827023) (lf 1827023)) (node (lf 3162407) (lf 855787294702420010) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483101701) (lf 3309929) (lf 13154877508) (lf 2483101701)) (node (lf 106113677910161) (lf 711652307498156056) (lf 106113677910161) (lf 106113677910161)) (node (lf 44535120453701) (lf 1144026463994642508) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742763) (lf 846766899831537684) (lf 7315742763) (lf 7315742763))) (node (node (lf 7379454317793297612932) (lf 107213658325020) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1044928033423917192) (lf 1134999473395925020) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8707854109071898083468) (lf 12348710968) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1126035163149394098) (lf 12617777200) (lf 1126035163149394098) (lf 1126035163149394098))) (node (node (lf 13892837519) (lf 109964249595956) (lf 13892837519) (lf 13892837519)) (node (lf 16241811618) (lf 86867861471262) (lf 16241811618) (lf 16241811618)) (node (lf 2023575) (lf 101164197019656) (lf 2023575) (lf 2023575)) (node (lf 3187075) (lf 882808892064038948) (lf 3187075) (lf 3187075))) (node (node (lf 31337759285257) (lf 756683904920027152) (lf 31337759285257) (lf 31337759285257)) (node (lf 138551351550124) (lf 864785692898099244) (lf 138551351550124) (lf 138551351550124)) (node (lf 1876163) (lf 1044912086343614476) (lf 1876163) (lf 1876163)) (node (lf 3195187) (lf 828760191729549360) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13221666949) (lf 3424633) (lf 134153572876356) (lf 13221666949)) (node (lf 24741763391493) (lf 7084324427007554584600) (lf 24741763391493) (lf 24741763391493)) (node (lf 114912455598217) (lf 9396019212) (lf 114912455598217) (lf 114912455598217)) (node (lf 13429720636300764741676) (lf 1062930883168043028) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 13624500363) (lf 112161125400604) (lf 13624500363) (lf 13624500363)) (node (lf 26941055082509) (lf 6442876956) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523156041) (lf 6051162634893771505672) (lf 44535523156041) (lf 44535523156041)) (node (lf 206715971502136) (lf 129754989854828) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 10035389090457605734408) (lf 105557613084730) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11363716797751741415444) (lf 9298077834343338311710) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 778267) (lf 6789041407241773760524) (lf 778267) (lf 778267)) (node (lf 3326221) (lf 828753594659766310) (lf 3326221) (lf 3326221))) (node (node (lf 101715094446217) (lf 6346436645261274316816) (lf 101715094446217) (lf 101715094446217)) (node (lf 139650863194270) (lf 900825483422728244) (lf 139650863194270) (lf 139650863194270)) (node (lf 7047258181) (lf 936852085981970444) (lf 7047258181) (lf 7047258181)) (node (lf 3375425) (lf 127555966140464) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208417415) (lf 3408255) (lf 11208417415) (lf 11208417415)) (node (lf 26940786663461) (lf 83569326637080) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893214411) (lf 122606552743972) (lf 13893214411) (lf 13893214411)) (node (lf 1957999) (lf 936852086518841364) (lf 1957999) (lf 1957999))) (node (node (lf 112709673787531) (lf 107212987383838) (lf 112709673787531) (lf 112709673787531)) (node (lf 1062944631225090188) (lf 918844280247222300) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027448465) (lf 666607514862911496) (lf 14027448465) (lf 14027448465)) (node (lf 1144052860663513322) (lf 6567806592340562624548) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 936836693155217544) (lf 918841539252813888) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 4362543129) (lf 1134999473396023336) (lf 4362543129) (lf 4362543129)) (node (lf 2056347) (lf 855771899526365196) (lf 2056347) (lf 2056347)) (node (lf 3391773) (lf 855777391849898026) (lf 3391773) (lf 3391773))) (node (node (lf 2080595987) (lf 79171280076816) (lf 2080595987) (lf 2080595987)) (node (lf 106115624272032) (lf 139646433230900) (lf 106115624272032) (lf 106115624272032)) (node (lf 16443547813) (lf 87970460073998) (lf 16443547813) (lf 16443547813)) (node (lf 3375437) (lf 7674674294856513683506) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 8707718987882426777656) (lf 1204359)) (node (lf 88521357615247) (lf 711652306021744664) (lf 88521357615247) (lf 88521357615247)) (node (lf 15369543813) (lf 900825485033406528) (lf 15369543813) (lf 15369543813)) (node (lf 7047258185) (lf 104463134605326) (lf 7047258185) (lf 7047258185))) (node (node (lf 92919001325703) (lf 89620398637080) (lf 92919001325703) (lf 92919001325703)) (node (lf 101716168335525) (lf 918821190502694940) (lf 101716168335525) (lf 101716168335525)) (node (lf 130306155323589) (lf 127558314950704) (lf 130306155323589) (lf 130306155323589)) (node (lf 130857723298000) (lf 11141382182) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 87420906365067) (lf 94561892663331) (lf 87420906365067) (lf 87420906365067)) (node (lf 35737416572945) (lf 9371702681051725103134) (lf 35737416572945) (lf 35737416572945)) (node (lf 680007) (lf 846770197561163784) (lf 680007) (lf 680007)) (node (lf 69827243663423) (lf 8707664933691781955620) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 1677910035) (lf 1144027568137027662) (lf 1677910035) (lf 1677910035)) (node (lf 34638576115755) (lf 94564442865708) (lf 34638576115755) (lf 34638576115755)) (node (lf 12986944728738600517712) (lf 7010528436916257636364) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326247) (lf 1062952877561839658) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630618117) (lf 3244397) (lf 13960183888) (lf 4630618117)) (node (lf 105563922088080) (lf 711652310450946072) (lf 105563922088080) (lf 105563922088080)) (node (lf 44535120437257) (lf 1004392885984198664) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726059) (lf 9002749779680795328532) (lf 15906726059) (lf 15906726059))) (node (node (lf 1006739467) (lf 10939170844) (lf 1006739467) (lf 1006739467)) (node (lf 10994736881380184383522) (lf 864785690750451740) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 100949364644900102929465414) (lf 129757338894444) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389566565) (lf 134151156957232) (lf 8389566565) (lf 8389566565))) (node (node (lf 26939175854093) (lf 113262784528436) (lf 26939175854093) (lf 26939175854093)) (node (lf 31339638579237) (lf 900806791725006878) (lf 31339638579237) (lf 31339638579237)) (node (lf 794713) (lf 1062952875280138248) (lf 794713) (lf 794713)) (node (lf 3293443) (lf 1098981674178215972) (lf 3293443) (lf 3293443))) (node (node (lf 10330573028832560988180) (lf 864770297587531792) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 69823350956091) (lf 9371846803936382615596) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892547) (lf 6789203536828359393292) (lf 1892547) (lf 1892547)) (node (lf 3391797) (lf 1098976173398310960) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2617319431) (lf 3539321) (lf 2617319431) (lf 2617319431)) (node (lf 95119098552453) (lf 9371720692151699734552) (lf 95119098552453) (lf 95119098552453)) (node (lf 128107132035209) (lf 14966587440) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726093) (lf 846774596413046804) (lf 15906726093) (lf 15906726093))) (node (node (lf 42333143932939) (lf 13087014940) (lf 42333143932939) (lf 42333143932939)) (node (lf 11068532859376786243596) (lf 109955995090972) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 44535523123217) (lf 6789032397843495747592) (lf 44535523123217) (lf 44535523123217)) (node (lf 1693417238545760312) (lf 13154648132) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 88520417992841) (lf 113262784528442) (lf 88520417992841) (lf 88520417992841)) (node (lf 4228276263) (lf 774711498777133096) (lf 4228276263) (lf 4228276263)) (node (lf 614427) (lf 720657313635139596) (lf 614427) (lf 614427)) (node (lf 3457297) (lf 11140464678) (lf 3457297) (lf 3457297))) (node (node (lf 119307817394313) (lf 756683908678221840) (lf 119307817394313) (lf 119307817394313)) (node (lf 1441187619047669808) (lf 1135012667535654964) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7315693605) (lf 12617613324) (lf 7315693605) (lf 7315693605)) (node (lf 3522881) (lf 1540144) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13745036271623) (lf 13086703651) (lf 13745036271623) (lf 13745036271623)) (node (lf 31339370061863) (lf 864774697781821464) (lf 31339370061863) (lf 31339370061863)) (node (lf 13893197963) (lf 1004407181514620964) (lf 13893197963) (lf 13893197963)) (node (lf 1648378493627318350) (lf 104463537258516) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 112711552868493) (lf 918841536971112478) (lf 112711552868493) (lf 112711552868493)) (node (lf 11476983951) (lf 1144024264971190300) (lf 11476983951) (lf 11476983951)) (node (lf 14027399313) (lf 87970057420808) (lf 14027399313) (lf 14027399313)) (node (lf 1711436586065690716) (lf 8707628904894762926116) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 82814444134824463330082835) (lf 105564055797824) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 466969) (lf 1134999473396072488) (lf 466969) (lf 466969)) (node (lf 8389402717) (lf 6272631652368769122316) (lf 8389402717) (lf 8389402717)) (node (lf 3522845) (lf 1098971775351783466) (lf 3522845) (lf 3522845))) (node (node (lf 10671579283) (lf 918813493921529872) (lf 10671579283) (lf 10671579283)) (node (lf 581699) (lf 927847081589604410) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 846766899428884494) (lf 7047274535) (lf 7047274535)) (node (lf 3408207) (lf 855787295239290930) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1335435) (lf 3514795) (lf 127555697705016) (lf 1335435)) (node (lf 105014032031895) (lf 83566776254488) (lf 105014032031895) (lf 105014032031895)) (node (lf 98531217785703672605851654) (lf 9298077853035035983936) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257865) (lf 765699907515662356) (lf 15638257865) (lf 15638257865))) (node (node (lf 110511187370117) (lf 878307490654584856) (lf 110511187370117) (lf 110511187370117)) (node (lf 128105521160359) (lf 774711497837576220) (lf 128105521160359) (lf 128105521160359)) (node (lf 121509793800333) (lf 1062972119552196658) (lf 121509793800333) (lf 121509793800333)) (node (lf 15973810384) (lf 103365502828586) (lf 15973810384) (lf 15973810384))) (node (node (lf 9731956871) (lf 878307491996762156) (lf 9731956871) (lf 9731956871)) (node (lf 1369129474381414416) (lf 774706003769131038) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1827033) (lf 103363220209672) (lf 1827033) (lf 1827033)) (node (lf 14093884496544365527102) (lf 7010591500505180471332) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10268893331) (lf 139651063988320) (lf 10268893331) (lf 10268893331)) (node (lf 11585104751532957843482) (lf 900814488306401324) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 843877) (lf 9002776796880513089548) (lf 843877) (lf 843877)) (node (lf 3309867) (lf 104465013653546) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9463472261) (lf 3285391) (lf 15973449838) (lf 9463472261)) (node (lf 352291) (lf 756688303771942936) (lf 352291) (lf 352291)) (node (lf 99135754527527676485877828) (lf 1044957718224109576) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16846250155) (lf 6789167512429386874900) (lf 16846250155) (lf 16846250155))) (node (node (lf 9597722763) (lf 10939219996) (lf 9597722763) (lf 9597722763)) (node (lf 1053936882281627786) (lf 94564442800156) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 131405666967695) (lf 1062972120357503038) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980549875) (lf 855781796473192498) (lf 16980549875) (lf 16980549875))) (node (node (lf 44533509398543) (lf 13087014964) (lf 44533509398543) (lf 44533509398543)) (node (lf 64324987412517) (lf 1144001175226892318) (lf 64324987412517) (lf 64324987412517)) (node (lf 729113) (lf 104462731952136) (lf 729113) (lf 729113)) (node (lf 3211529) (lf 107763145932836) (lf 3211529) (lf 3211529))) (node (node (lf 84122774184073) (lf 79171279880208) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228341791) (lf 1144008871808598060) (lf 4228341791) (lf 4228341791)) (node (lf 1925283) (lf 846777894411108364) (lf 1925283) (lf 1925283)) (node (lf 3424567) (lf 936849882931986480) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4765048839) (lf 3391869) (lf 4765048839) (lf 4765048839)) (node (lf 1026913085091496068) (lf 918817891967991832) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8560226109437932765320) (lf 104464342736958) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676941) (lf 9002812830075578630164) (lf 15906676941) (lf 15906676941))) (node (node (lf 42334217805837) (lf 139651063988252) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915460059277) (lf 138546787074076) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750395921) (lf 8559919828922833928200) (lf 53331750395921) (lf 53331750395921)) (node (lf 8523833459) (lf 15973220462) (lf 8523833459) (lf 8523833459))) (node (node (lf 114908697043081) (lf 13087014970) (lf 114908697043081) (lf 114908697043081)) (node (lf 1396146674166186006) (lf 774711501327269928) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 1810635) (lf 6789068428839538032652) (lf 1810635) (lf 1810635)) (node (lf 3195157) (lf 12617826342) (lf 3195157) (lf 3195157))) (node (node (lf 7969714099905612644488) (lf 7600833256674315042832) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 175926222979120) (lf 1144024264971190324) (lf 175926222979120) (lf 175926222979120)) (node (lf 15906709733) (lf 8560226075896518934540) (lf 15906709733) (lf 15906709733)) (node (lf 3227973) (lf 1062957271447273520) (lf 3227973) (lf 3227973)))) (node (node (node (lf 40133852209157) (lf 89619861766160) (lf 40133852209157) (lf 40133852209157)) (node (lf 57728185999399) (lf 918817893310365720) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928820162629) (lf 14966620196) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114718439) (lf 765702107344224292) (lf 17114718439) (lf 17114718439))) (node (node (lf 7527046280383705464964) (lf 1134996726899245086) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040419471) (lf 1144026463994478620) (lf 16040419471) (lf 16040419471)) (node (lf 16443449541) (lf 738665108900970504) (lf 16443449541) (lf 16443449541)) (node (lf 139105067180221) (lf 828752495148138532) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12013756563) (lf 1135014321366990912) (lf 12013756563) (lf 12013756563)) (node (lf 3825639465) (lf 7527172394363048755240) (lf 3825639465) (lf 3825639465)) (node (lf 8389369885) (lf 846766899294666764) (lf 8389369885) (lf 8389369885)) (node (lf 3473695) (lf 8707664936990316838954) (lf 3473695) (lf 3473695))) (node (node (lf 10478164980977407000588) (lf 7379562399781945344016) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1613893) (lf 109957605818426) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 828740400520232974) (lf 16577798375) (lf 16577798375)) (node (lf 3293521) (lf 8707718984583891894322) (lf 3293521) (lf 3293521)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490135) (lf 134152364916786) (lf 77978150488493595035746308)) (node (lf 1302559) (lf 9371810759746200797200) (lf 1302559) (lf 1302559)) (node (lf 125907840344261) (lf 1144026463994478650) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911015) (lf 97866064740366) (lf 16040911015) (lf 16040911015))) (node (node (lf 79790579942186610048679940) (lf 918841536031588368) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31338833158153) (lf 9372080980121890029592) (lf 31338833158153) (lf 31338833158153)) (node (lf 100344827939109294114947140) (lf 122608164356138) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958095) (lf 855774099891798052) (lf 1958095) (lf 1958095))) (node (node (lf 17043571204107) (lf 107213658472488) (lf 17043571204107) (lf 17043571204107)) (node (lf 104465014505614) (lf 6346436652957855711262) (lf 104465014505614) (lf 104465014505614)) (node (lf 120960776175764) (lf 90169080578056) (lf 120960776175764) (lf 120960776175764)) (node (lf 1139548161054703836) (lf 1062939679261065252) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 29139004497941) (lf 1144024269602144328) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115288604825) (lf 9371864816135868874792) (lf 106115288604825) (lf 106115288604825)) (node (lf 778319) (lf 6272640659568023879692) (lf 778319) (lf 778319)) (node (lf 3227941) (lf 8707691958588081111082) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1089541) (lf 3178857) (lf 12752224318) (lf 1089541)) (node (lf 8191210140077751713934) (lf 1134990677302804504) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13893165191) (lf 9372081002112122585152) (lf 13893165191) (lf 13893165191)) (node (lf 1049465172316979368) (lf 738671705970737172) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 6198790635083801870468) (lf 89620801110044) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521160329) (lf 918826688060915740) (lf 128105521160329) (lf 128105521160329)) (node (lf 8707800064226900869260) (lf 936849883133509688) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16443662515) (lf 11409817642) (lf 16443662515) (lf 16443662515))) (node (node (lf 113810124955787) (lf 13086703668) (lf 113810124955787) (lf 113810124955787)) (node (lf 7718002739) (lf 900806791724957726) (lf 7718002739) (lf 7718002739)) (node (lf 1826967) (lf 97865662087176) (lf 1826967) (lf 1826967)) (node (lf 1148553160883421374) (lf 9002839860469435924516) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 711652314142883974) (lf 684626312090026000) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16913006781) (lf 7379562415175108132908) (lf 16913006781) (lf 16913006781)) (node (lf 1892581) (lf 855760899175481356) (lf 1892581) (lf 1892581)) (node (lf 3244337) (lf 9003074050948594499626) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074117765) (lf 3252619) (lf 134153170223166) (lf 11074117765)) (node (lf 1466531) (lf 9371702677753190219800) (lf 1466531) (lf 1466531)) (node (lf 110514274869385) (lf 122608164110348) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792233005) (lf 828743699055116308) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11476787339) (lf 105557613084700) (lf 11476787339) (lf 11476787339)) (node (lf 24741897609229) (lf 109955995041820) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125265038) (lf 16376389748) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139654554599654) (lf 12349341752) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 10035244958226898321416) (lf 139651063988276) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 64324987297813) (lf 900806793335734302) (lf 64324987297813) (lf 64324987297813)) (node (lf 761931) (lf 134149546344456) (lf 761931) (lf 761931)) (node (lf 3195149) (lf 765703199339659302) (lf 3195149) (lf 3195149))) (node (node (lf 88520954912905) (lf 7084261372214724771856) (lf 88520954912905) (lf 88520954912905)) (node (lf 17114341567) (lf 6442926132) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 101164465455116) (lf 1876069) (lf 1876069)) (node (lf 3440955) (lf 104466221613104) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10134610055) (lf 3539325) (lf 10134610055) (lf 10134610055)) (node (lf 15503532199) (lf 864774695634288664) (lf 15503532199) (lf 15503532199)) (node (lf 5302231115) (lf 1826976) (lf 5302231115) (lf 5302231115)) (node (lf 139104127590573) (lf 8707691946493453205524) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 81000834017453136196747268) (lf 86865915314206) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130303739076749) (lf 105559559241756) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912858316945) (lf 846754804398145544) (lf 114912858316945) (lf 114912858316945)) (node (lf 16980599019) (lf 8560036937906308562980) (lf 16980599019) (lf 16980599019))) (node (node (lf 936828446616682632) (lf 900825489529700416) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 3825639449) (lf 918826688061014056) (lf 3825639449) (lf 3825639449)) (node (lf 1826971) (lf 765699906978791436) (lf 1826971) (lf 1826971)) (node (lf 3473689) (lf 801734195516145706) (lf 3473689) (lf 3473689))) (node (node (lf 1269787) (lf 864770297587728400) (lf 1269787) (lf 1269787)) (node (lf 869299194305118368) (lf 1135020364117164084) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15906676933) (lf 134149814779916) (lf 15906676933) (lf 15906676933)) (node (lf 3375433) (lf 15972810800) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1335429) (lf 3539291) (lf 1098981675520393272) (lf 1335429)) (node (lf 10551960982613777367054) (lf 1134986279256850448) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 15369609413) (lf 139646433230906) (lf 15369609413) (lf 15369609413)) (node (lf 1908841) (lf 936852086116188174) (lf 1908841) (lf 1908841))) (node (node (lf 79791760605869320014209028) (lf 107212584484888) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57728186064937) (lf 86865311154204) (lf 57728186064937) (lf 57728186064937)) (node (lf 112713566560397) (lf 14966816816) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040960209) (lf 1098968479770247204) (lf 16040960209) (lf 16040960209))) (node (node (lf 9961593089371192508422) (lf 107213658783784) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 130854635749518) (lf 7379454321087469649950) (lf 130854635749518) (lf 130854635749518)) (node (lf 729171) (lf 91268592222216) (lf 729171) (lf 729171)) (node (lf 9335178535360133824700) (lf 846774597486788644) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10268876933) (lf 1144026468625399884) (lf 10268876933) (lf 10268876933)) (node (lf 12416516248) (lf 864785690750517292) (lf 12416516248) (lf 12416516248)) (node (lf 2089183) (lf 765688905688498188) (lf 2089183) (lf 2089183)) (node (lf 3211559) (lf 882808892466692138) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630585349) (lf 3342697) (lf 1044949475376562256) (lf 4630585349)) (node (lf 106113677861009) (lf 711652307900809240) (lf 106113677861009) (lf 106113677861009)) (node (lf 57729259987013) (lf 1144052852273938528) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449960491) (lf 7010501419716539875348) (lf 7449960491) (lf 7449960491))) (node (node (lf 7379454317793767399558) (lf 94568939094044) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1044936279962468488) (lf 1144006672784883740) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1695823) (lf 14966784056) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 104464342564912) (lf 2007157) (lf 2007157))) (node (node (lf 7600770206283894702214) (lf 112161125400628) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 133052920774802) (lf 1134993975837884446) (lf 133052920774802) (lf 133052920774802)) (node (lf 1108007568620961942) (lf 882808890184990728) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3252619) (lf 936852087592583204) (lf 3252619) (lf 3252619))) (node (node (lf 48932092846089) (lf 774698303697944592) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564735) (lf 9298023798844391161900) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 1062926485121531916) (lf 1876131) (lf 1876131)) (node (lf 3227955) (lf 855781789896425520) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13221798021) (lf 3449251) (lf 129756331606096) (lf 13221798021)) (node (lf 88253503491431971867082756) (lf 7527046284777389129752) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 128106595131529) (lf 122606553661476) (lf 128106595131529) (lf 128106595131529)) (node (lf 13429788191944845393964) (lf 1098959680723877908) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 7453250302387237781643) (lf 112163272884252) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926672416805) (lf 138546787024924) (lf 59926672416805) (lf 59926672416805)) (node (lf 53331750412365) (lf 6124949611188743929864) (lf 53331750412365) (lf 53331750412365)) (node (lf 206715971371064) (lf 134153036365940) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 79724190736521) (lf 107215269134394) (lf 79724190736521) (lf 79724190736521)) (node (lf 4228325427) (lf 1134993975838244894) (lf 4228325427) (lf 4228325427)) (node (lf 680011) (lf 7010402336126691033100) (lf 680011) (lf 680011)) (node (lf 3162383) (lf 103365233475622) (lf 3162383) (lf 3162383))) (node (node (lf 119307280490633) (lf 756683905725431824) (lf 119307280490633) (lf 119307280490633)) (node (lf 1581121) (lf 918839882200645684) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 1044938477039058956) (lf 7047258149) (lf 7047258149)) (node (lf 3408193) (lf 129754989428784) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13356032135) (lf 3441023) (lf 13356032135) (lf 13356032135)) (node (lf 31338833174565) (lf 1134990677303050264) (lf 31338833174565) (lf 31338833174565)) (node (lf 15772262603) (lf 1004400584444756004) (lf 15772262603) (lf 15772262603)) (node (lf 69826438324303) (lf 1098981673104474132) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 112711552835723) (lf 864780749256523806) (lf 112711552835723) (lf 112711552835723)) (node (lf 1062952877763674252) (lf 927851479636181020) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14027432137) (lf 846758102933078024) (lf 14027432137) (lf 14027432137)) (node (lf 2072701) (lf 6789167521225479897124) (lf 2072701) (lf 2072701))) (node (node (lf 1543675923) (lf 927847087293972544) (lf 1543675923) (lf 1543675923)) (node (lf 532537) (lf 1144006672784982056) (lf 532537) (lf 532537)) (node (lf 1126021967398912154) (lf 936836692819181580) (lf 1126021967398912154) (lf 1126021967398912154)) (node (lf 3440925) (lf 882798990016774186) (lf 3440925) (lf 3440925))) (node (node (lf 2080595979) (lf 1134986279256490000) (lf 2080595979) (lf 2080595979)) (node (lf 106115490054304) (lf 1144052852273938484) (lf 106115490054304) (lf 106115490054304)) (node (lf 15369543845) (lf 936836692953399310) (lf 15369543845) (lf 15369543845)) (node (lf 3391821) (lf 8707691962986127622194) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1335431) (lf 3440993) (lf 9002866893062316474424) (lf 1335431)) (node (lf 105014166282395) (lf 756688302966538264) (lf 105014166282395) (lf 105014166282395)) (node (lf 8412634141899923931268) (lf 9298059838636526469184) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258153) (lf 7674728318260832927758) (lf 7047258153) (lf 7047258153))) (node (node (lf 110511187370119) (lf 107212584681496) (lf 110511187370119) (lf 110511187370119)) (node (lf 92919941079177) (lf 86867861291036) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912724033677) (lf 679984) (lf 114912724033677) (lf 114912724033677)) (node (lf 15973843176) (lf 93469226172458) (lf 15973843176) (lf 15973843176))) (node (node (lf 9731956875) (lf 94562496757804) (lf 9731956875) (lf 9731956875)) (node (lf 11215908654132547092496) (lf 774706000816341022) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 679959) (lf 8707628889501600137224) (lf 679959) (lf 679959)) (node (lf 1720444884832075870) (lf 9002812838871671652388) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 2080579607) (lf 138549404860512) (lf 2080579607) (lf 2080579607)) (node (lf 11584834533905444192282) (lf 1135001672419278892) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1585320401457348696) (lf 7231889365801174908940) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3162411) (lf 1098981674580869162) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483200005) (lf 3309933) (lf 1062977068025610344) (lf 2483200005)) (node (lf 105563922038928) (lf 9297870665461944008728) (lf 105563922038928) (lf 105563922038928)) (node (lf 57730333745221) (lf 1004393985495842824) (lf 57730333745221) (lf 57730333745221)) (node (lf 16846282987) (lf 90169885884436) (lf 16846282987) (lf 16846282987))) (node (node (lf 2885787659) (lf 4496719900) (lf 2885787659) (lf 2885787659)) (node (lf 10994736873683535806474) (lf 900814488306286620) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 100948774286038799349235726) (lf 1540179) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8389566517) (lf 1310768) (lf 8389566517) (lf 8389566517))) (node (node (lf 44531361898509) (lf 6442876963) (lf 44531361898509) (lf 44531361898509)) (node (lf 31339638579221) (lf 927828389891883038) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510288921) (lf 1098981672299167752) (lf 6510288921) (lf 6510288921)) (node (lf 3318163) (lf 12617809956) (lf 3318163) (lf 3318163))) (node (node (lf 10330573028832560988168) (lf 900799095143366672) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362592287) (lf 9298077842039919706156) (lf 4362592287) (lf 4362592287)) (node (lf 1892515) (lf 8707664920497642422284) (lf 1892515) (lf 1892515)) (node (lf 3424565) (lf 11945787440) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4764803079) (lf 3187075) (lf 4764803079) (lf 4764803079)) (node (lf 774711505958748292) (lf 83566776451096) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 128107668906121) (lf 101165807853624) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726061) (lf 7010564470111323176980) (lf 15906726061) (lf 15906726061))) (node (node (lf 24740957921293) (lf 138549404860444) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915460059301) (lf 112155286781980) (lf 103915460059301) (lf 103915460059301)) (node (lf 53331750412305) (lf 846753704886501384) (lf 53331750412305) (lf 53331750412305)) (node (lf 2056315) (lf 13959954512) (lf 2056315) (lf 2056315))) (node (node (lf 114908697059465) (lf 6442926115) (lf 114908697059465) (lf 114908697059465)) (node (lf 4228276247) (lf 7084324435803647606824) (lf 4228276247) (lf 4228276247)) (node (lf 1007643) (lf 6051198665889813790732) (lf 1007643) (lf 1007643)) (node (lf 3522833) (lf 8560118003799113007142) (lf 3522833) (lf 3522833))) (node (node (lf 119309428072601) (lf 9371702673355143708688) (lf 119309428072601) (lf 119309428072601)) (node (lf 175926223028280) (lf 1144019866924613684) (lf 175926223028280) (lf 175926223028280)) (node (lf 7852564549) (lf 8707718963693170966540) (lf 7852564549) (lf 7852564549)) (node (lf 3547567) (lf 1062953972912341040) (lf 3547567) (lf 3547567)))) (node (node (node (lf 22541666164743) (lf 13087014947) (lf 22541666164743) (lf 22541666164743)) (node (lf 26940786663433) (lf 9298023787849274884120) (lf 26940786663433) (lf 26940786663433)) (node (lf 8634004080183119200394) (lf 1044957720103157796) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 17114718443) (lf 107762072190996) (lf 17114718443) (lf 17114718443))) (node (node (lf 112711552835717) (lf 927848736225869854) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040419495) (lf 927853678659469340) (lf 16040419495) (lf 16040419495)) (node (lf 941365585509941392) (lf 855771899257929736) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1711436585663037532) (lf 9002776810074652622884) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10134659219) (lf 105559559266368) (lf 10134659219) (lf 10134659219)) (node (lf 35737953542169) (lf 1144006672785031208) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510321693) (lf 738667307924226060) (lf 6510321693) (lf 6510321693)) (node (lf 3359007) (lf 11408900138) (lf 3359007) (lf 3359007))) (node (node (lf 10671579275) (lf 79171280125968) (lf 10671579275) (lf 10671579275)) (node (lf 1614019) (lf 105559559241786) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 90169483231246) (lf 7449927719) (lf 7449927719)) (node (lf 3440975) (lf 936852088532107314) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1597579) (lf 3539297) (lf 9003074058645175894072) (lf 1597579)) (node (lf 8191075032088930599054) (lf 864774695634042904) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13893181639) (lf 9371864829330008408128) (lf 13893181639) (lf 13893181639)) (node (lf 15638257833) (lf 87970862727188) (lf 15638257833) (lf 15638257833))) (node (node (lf 92919001391241) (lf 918841536568459288) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104447402121) (lf 92362466721820) (lf 128104447402121) (lf 128104447402121)) (node (lf 130305886822541) (lf 1099000916571226162) (lf 130305886822541) (lf 130305886822541)) (node (lf 15839592656) (lf 882798996190953514) (lf 15839592656) (lf 15839592656))) (node (node (lf 10671497359) (lf 94568939520044) (lf 10671497359) (lf 10671497359)) (node (lf 1369129474381381648) (lf 9297933719155262193694) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1777863) (lf 855758700152225800) (lf 1777863) (lf 1777863)) (node (lf 140204578889967) (lf 7674674287159932289060) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 10671562903) (lf 1144052856904466556) (lf 10671562903) (lf 10671562903)) (node (lf 11585104749883086422042) (lf 918828887084318764) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 876645) (lf 93467883945996) (lf 876645) (lf 876645)) (node (lf 3326251) (lf 8707746001783609655338) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10000343173) (lf 3342703) (lf 16376103028) (lf 10000343173)) (node (lf 417827) (lf 756688304174596120) (lf 417827) (lf 417827)) (node (lf 99135164195684672269221896) (lf 1004380791624548364) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15772246187) (lf 8707628896098669903892) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403029131) (lf 4496769052) (lf 10403029131) (lf 10403029131)) (node (lf 1417261) (lf 1135001672419213340) (lf 1417261) (lf 1417261)) (node (lf 131405532717199) (lf 14966833214) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980549861) (lf 1062947379332612146) (lf 16980549861) (lf 16980549861))) (node (node (lf 26939175837705) (lf 138551552344116) (lf 26939175837705) (lf 26939175837705)) (node (lf 64324987412501) (lf 7379562407478526738462) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777865) (lf 107761266884616) (lf 1777865) (lf 1777865)) (node (lf 3227913) (lf 127554355527716) (lf 3227913) (lf 3227913))) (node (node (lf 101715094462613) (lf 1134986279256293392) (lf 101715094462613) (lf 101715094462613)) (node (lf 8523341883) (lf 105557411708980) (lf 8523341883) (lf 8523341883)) (node (lf 1990851) (lf 7010591487311040937996) (lf 1990851) (lf 1990851)) (node (lf 3506487) (lf 1044936275599491120) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9597689991) (lf 3416479) (lf 9597689991) (lf 9597689991)) (node (lf 1026915284114751620) (lf 927825091356950552) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8560262138234951729288) (lf 107762877620292) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676909) (lf 97866467393556) (lf 15906676909) (lf 15906676909))) (node (node (lf 80999653353768227677749252) (lf 756694358199435294) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304812884139) (lf 139646432919580) (lf 130304812884139) (lf 130304812884139)) (node (lf 53331750363153) (lf 8707493781512778776584) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523833451) (lf 16375873652) (lf 8523833451) (lf 8523833451))) (node (node (lf 114909770817677) (lf 138549404860474) (lf 114909770817677) (lf 114909770817677)) (node (lf 1396149973103722518) (lf 9371720700947792756776) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 2056413) (lf 8707529812508821061644) (lf 2056413) (lf 2056413)) (node (lf 3293461) (lf 104464745218086) (lf 3293461) (lf 3293461))) (node (node (lf 7969822190145161576596) (lf 774698307187736592) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106115691421881) (lf 112156629106740) (lf 106115691421881) (lf 106115691421881)) (node (lf 16443580645) (lf 114358605185036) (lf 16443580645) (lf 16443580645)) (node (lf 3260741) (lf 13153894448) (lf 3260741) (lf 3260741)))) (node (node (node (lf 22541666230281) (lf 107212047810576) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727112241161) (lf 9298077831044803428376) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388872717) (lf 122606686961702) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911055) (lf 90170691289124) (lf 16040911055) (lf 16040911055))) (node (node (lf 918828891648401546) (lf 1135014319085289502) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12819161231) (lf 113256140750876) (lf 12819161231) (lf 12819161231)) (node (lf 16443449493) (lf 6789140484234552836104) (lf 16443449493) (lf 16443449493)) (node (lf 139104664527069) (lf 103365099257892) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 801725406134829203) (lf 1144021520621748288) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 3825639449) (lf 7600959370658021179432) (lf 3825639449) (lf 3825639449)) (node (lf 1810637) (lf 7010501415318493364236) (lf 1810637) (lf 1810637)) (node (lf 3490079) (lf 9002812842170206535722) (lf 3490079) (lf 3490079))) (node (node (lf 1279072873654468628) (lf 7527136352371890192400) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 97926681079912863791333380) (lf 1135017065582231610) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257863) (lf 103363622862862) (lf 15638257863) (lf 15638257863)) (node (lf 3342673) (lf 104465550524466) (lf 3342673) (lf 3342673)))))))
set_option maxRecDepth 524288 in
private def p36671 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x205c42f884f0eda1d94199856d0442088c0c9819f023e28ec4e6820106ea06dc892c13f1d6d0cce76985910e461c9429686c30d12088489282bd03ea3a9c19983951d812d5e54e8b5d16ae0dbc2c285350aee165c40d881d0fa62d548edc3b107ad463e5ae85890a6a15dc2cb881310d621a48c783bf16a9463e2c487190dc22d521acc36f0772162429a8577231d05ce1ac835f02e60ca28ecd05d0049475e27684c6a3ab1b648ad51d3830e07fa8e8c3bf0e31473e32986e70e0d45b62f18258a24f449c8b651b78db246dc83151cd8a66137c2ca51cb90d621a48ae51c98aee45628e3c11f046d45f63e687d310d620743bb881b22fa082a8e2d159032e207c10587818fae1e028e1c56d0e15470642787bca37f15dc29b9159036a46f640b91bb909e1d928dcc86b22d946de840915aa36b1b848d751b38f9a1f4c435881d0eee206c105854b0b2d46c689a820aa35f0ee48abd15722b944c68988868a35b1f341ea51ab8b1e0f24110856d0e45469e0cc83bd234d46a62ca9171a2e21dda8d3c5370b0a07c48c2820aa34b1bac37485c4a34701140c8801b02011ab637486aca34321ac3bb8666a33f0484261519d8afe14228cdc4050a0946660cd914aa32f03441005195820a08048c9c0d102c5464640e881aa31f459c2cb518d833206d28c5c1eb03fd46260ff9187a27a1d8a895c1e9032e44ac1055185a10e06d28c1c58f079602c63428726815f02bc00480b0a3030db41eb517f8eee21ac3e683d8a2fb144c2cb517b864a3fea8bcc3bd16a945de36d86f29feb0c947fa51758cee19f42e251738b1245ba8b8c86b102545b62c4916ca2df165c409886b22db21a438c516b83ee045410f5169864a41fa3e0c7d70f81459e1eb9165903620743e95163902645864358868a2bf160c330870ca2bb16241dc8718a2b716241e18718a2b314dc2cb515790d221ac3e683d6a2ab0eec2ba9146a2a707c436d91518b16066c19283bd07361f1442f87790415453e20f8460a29b217c42e514b8b160ecc0f8820aa293217c43651478b121b64897885d10be21b438c51459026165a8a1c6f30b2e424e849885ca283155c379477f903a1dfa89fd09503fd44f642f876ca2771b3c89cc81b103a214a89bc3b70cce44d61eb91338eee44c643587cca25f1b64379512d83d2199c895c1ff22531ddc893c86b0ed544960fb822084a300ec12851238afe1014283478d870614f40db460b81121e3442b873a8c13182c304852ea1ef090c30590f6a233091488c5121808a04023b4c853103a1da23ccc79910b21e9418e511f853a0e2a88ec7a50635446e12280c105ba0af288cc63501820b8415e4839862e20e43c241038e02179433540ff81fe002c0814331848e0cc288bc5eb0d8144563179110a227019c297433182f60cc2888c0bb056d443e1f984850805443612383308fc320443f0510b892212842b7510988421182883c701075944160bd9103808a0642880c423004910061f98400a1ff1e1441c8318a1fb05ec195432f848e0cba87dc0b5026a037a87cc6570b8943de03782689057211c415474790b21d1a87ac86b10911cae3958006a1e704d418b50f18f1a215c3d18316a1df18f42b750ed908e20d2875c7050dfa4172874d0cf063d41661209058a1cf14fc28448458ad212a2388c62b0be2192c2d2883110ae2082384c7090abe1c4241ec06f0a5d1f7e1f984030d761f7c41e8844a1cb192c18c90e3907220ca870c241008e0b8c12b472d8c5a08f439650df863a42c63a3883990b21e92396c0b7090a1cb23cbc24121611cb632688310e5a1e5c15b47398e7220e286ec8570f19436e05b8485216a0ae286cc241009e17bc12e50d78f2e1cb43d1836306311e46418864c8e5f1cbc3c850d58b4a1ce441250d38f2e1cb43d18318a1a30c64867c78d10ae1e8a85cc24121711ec642c87988e671ccc3d850cda1961d123afc3f7009e17bc20b47378e6e1d7a865c8570f2d43263c787ad90b21eb2256c57f0945129e256855d094d431e07390c5906e1d2e408874aa1871d24860c8470fb90cc63538330a17f090402785ef04b542f641a8787908e1e1a85dc63f019a0af285cc5ed0d4e0cc4006825ea16f0bf434e50b58c9a42ce3cb8857106142c6195832d001a16ac12f50af847a016413150ad90d61dda855c5e70e0d42a628d877b109e2012853c0550bea098a852c0cd0add351e69686c91a8d428e33f85c4a143213442787d090a321443f5c8410fd5340e13c826d1a05427e1238332a13b41dc113846383ee009222ec4630a3e117231cc6390c6e15ba84dc54303c542660fb80cea12f15dc0fe8595212b1db4849c85f102942462338488a11f163420f846d09c6130a846c41f098d422e23684a2a113342468d827d1a45421e3bb886b0ec142162c581f10dc20834841c71921031dfc40e8870a0ff07ac1cd41e58c7e15ba0edc1e50a46076a83ec0cb057941ee316864aa0f317c43178674a0ef068c0fa8226a0eb0de41eb46678b1607a483446598cb2199c2e2507386c60ec4838c32506b541be294852120db029422f506b8a7a0dd43675069876e418a833c1dd03be419604f838aa0c7066c10550618ae61374244505f8ae6161426e85938a6e164a82ec0bf018615ba82dc5bd0b524166025825e865f05ec19750578472094282ac04501f5) (ReplayFast.packedGroup 6 0x19b4307869c973b0e045ce9073974246d45de4b9d8702161429a8b5f103620743e983dd062a2e744f191cb13b12e7611480a109ea047c0b547bd8dc648fa3d9cb9d06661a543d98ba1176a2c748cc819b0ef6213c3de907317292ed6371925e973b0ccc34a87b324c62ed45ce83812369498e199869517422ef430c853907021b841da92618da646e442447b38b0a1ecc8f0c58f0dc60e045af881b103a1f4c8f083d6a4bf163c34292628f671ecc5da8b9d0a6a472e2bb85850dc2165c8e588128f5f211c3d747b38a6616141c08b5f0c321eca8a4c5852392204c435886916ab1b845aa47c5a2921f128b9c5770dc207ac1e091730a26420a920c6e1077e45a26b7cd6f13b546a6114819f0b22047c0b5821f0122026438ac1f508c51a561998695175a29341c2853d0e2a2e6a3d9c7b310351c562bb819921121d8c42f876d24222e3a34ac69506662eb45cd81eb0aee2e6c58d924717621b8c29a858b1236247492f823513b61c545d392611756135c8d49240a4c3163c341841f09d21c84260847316ae188434e525f8dc62c6c2c5925d175649043bb886b102616542679266a4831b8c920525d8b1e1a0c39085290246475a923c5350dc20f048b946958d2a2eb28cfc591083e13ac8cf47f390362074429923a8d2b1a545d886e306660dcc29a85770b0a16445cd81eb0fe6276c923925d174e497c5d584d70b2a205442f876d23ea499a92fc68309d2423292ec5350b0a1b8c48d891d0c32473440d8817103a213c42987e90da248a43578bab239e1c1c341865b16ae1c82923c9db0a6a15dc2c281eb248d1fce0cf82290fe6150c050838b03c51fce37192611756497c114833306e614d42c2819f0b222e9c30c925d083649942798ba908ce49a443587f3096e04141e58224a4d3212436886af074a1c2a932c6e324c22eac199837324d21b8c9308bab174e106c199861924ca19b425a87f310d621243f387ed0da2110435780730e0e190c3308ba902da49ae068848aa4d3119c933cba9074a457a932c6e30b22498e1e58724a4c3164434181210e4214a48eb525f8452067c2c8856107960882846c5912119497626585911236247426c84d317522eac330812108da087c26184a903ea07dc213925b81e600928a2c5350aee240a846c12d21191a565d68b9b06661a541be8b8e8d2b14d42bb86e10b1207ac8a2886b10d21c6438b92590cda276c2cb88151036217c40e876d10a61b4c3078619174e1a5427791f517511a564ed925b0d29451629a85770b12451292dc661175203fc06c84dd1bbd49660cf82290b220ebc08f8224a4af106c220520f8af6483a92ac6af13991cd600388110e69494e2bb81e9238b162c8e25251832e06d24e6c5811399493e05084f502d546862c58b5f2342204a8f0c3af23c1493603f81b6977303645dc524b8b160f0c831524986e61b3a6b7cba901fe036426e8d6ea483162c920471598ce14d42c586190106473426f8813102e21ac427877710121fa491484411756106428c85150412082c08283af24621a1c5d884c908ca3b7438a8558a48f160c5d480d909ba1654922c8152487217c3b68200a483418c91fc3af246148f630c923b86e61b4a91cc543014205b40b580bd02020124022845b246f14ac0ee52359ca207247e247578fae1d5a919c86b0fe506e682e803d01f106c60dc8513036148c62c791e0a45f155c2a481fea45b0cfc0ff522b8a260d7a914c6190a72020c20d84d50881489e1dc83d6a44b16145af916520e9488e2c186610e0d48862b78707239e198423b521f8b061c1a54ec585153948762058504a11306d4412c187171d1ece40e88530da51b7e7a98293211105ce30983810772457483a83db0dba1b7c13c85a502e620943e587b2953b2a745af51b18b1646c2900c6cf2297480442e51338766065c1eb91332295474e2be818723a6486e8c381b4a4331b8490bc3c12107162484152058a7a481290ac6d924271adc8f6521183d6474a907c0d903f94836236856ea41715ac25552098d7a1712903c46d0cc212a28b7c5850aea1b648b75205836a1da436752038ed60802900c85f109547fe3b9881d10c947f636d91fb8d6e1bca841d083041547962c791e4a3f31a1439451f7830207fa8fac0d90401464e0829192a27f161489f8b5ea3e7028484d51f18132024401251ef83e245e28f6c5850a6a15d48a1517986b60e6c89ac7bb21eb217c3e24b5d90d61ee2344c68916ad2d6e87a87b896b34584424480190d6200428d4b578d861b142e24b07876e44d48cc4a9da2ca0f6a51dc55722b527362a085088fab1f5c3ea47f990821fe23b2c66109e612a2199ca9d06662d5c3b28b0722f22d723b2c22d045627345ae8a3b0b0a14d42bb859703320dd440a881b102e46fc42f881d109e06043b687ef10a61d9436781b70d5e02045ac853f2246142c5ad91eb87fa03648f4d06123cf155410051e58dc61c8a8f1c081036d47762c291dca3c31a1439251dd96be206c40e87d306de0f5a199c333160e47745ae51df81fe03646b951b78b160f0c8db51dd953a45e60f4858b0a6a15dc2cb881310d61ddc8bc9062a3a31adc367507186d241c28c7c36f226d2d7e29a85770b2d2d562c491d09207161437083bf22dd0cce54e8b5716ba463c5af83c90b22240c2c285350aee2d540f58597102a)) (q (ReplayFast.packedGroup 6 0x68c0bf5089949a0dd4844529d875e089a844cab5149a2eb40cc91d7102e46ec29e9088a5371cd440352998862200294bc5e1082d4a561ba9131901a44c2949c57d22ed4a460608100a51f1abc835528d8e561d6a945c63b05794a2602792878bde097a93ad0ad1026166a932c6e30e41489e9348720896b119c25a51d78aee4a0a8e6c4870aa61bd28dfc04d082d46ce12f82b0a2fb11b4261516d8f121d2c0745085a10a1a723b6c76d156944ae0c0919ca2230dc493a510f807e010c28350db8d5e429e0c0850aa147012c285509d8c861bd284bc54122d9421631890a29a07174c86d4b5f8b0a46fa435c5852365217e2c5912a90b316148be47df8bae1f7a42bc5912139213e2c29096909b150c932484786de489a420c53512051cb6165872c907f0f04842483b8b1a475a419c585239909462ed8250905f16145af482384764442410c5d3221d207613b8d02902309fc853420d8b1608322cdc5850b350ca611f832884c708ec13142b7847a0ada15cc23d05710ad611e82b487ff0fcc1ff440387e6100a25bc587096d16662c285988e33162438c42118b160842104c58b0411083e2c5820e8e2f162438b471d8b121c7225dc587097512d62c384b48973161c25c42538472094a127c239049d201640e88048eb320743ac4773903a1dca39fc8470e7d1f6e42c87da8ebb21643ae478590b21e12407c85910651fc642087f08f4321043d0475590821d5228dc84f0a352036427884c8f6f213c3db47e590be1f920bac85f02e91fbe42f87ee8f6b217c3da480390d6200a3e1c86b0f851f2e3e5883e90171f2c41747ff8f961ffa3f1c7cb0fc51076408841c8ffb20443fe475190221d423a0c8110e81169642b85a48e57215c395480990ae20ea3a7c8570e9d169641085a4900f208c2d24559901e1562402c80d0ab1200e40485588fcb202c2ac451b900a146a3acc8070a351cc6401851a883b1f9420e41758eb205d2003c731000d485e37081f1242d4a160cd820b8b16082a941c5370b2b16142ca52818036427a8cdc53f0afe466a93fc19f04411c6e2c4871aa0d3162c834521d8b0248728ccc54323312e762748b9ca4fb1b8c91850fd848e43f288ac23d2229097e120825e84bb090412e507d848a41f212cc24104b1096e120825a84af090412b4269848609a223bc3fb08ed105e1fb841689871634261442987f210a215ec245057913162c684c48983163426044c78b1a131a264c58d09911ca62c787288e43163c39047258b1e1c92195c24706550cb6123832c844b1644112421f8b22087a110c5910441088e2c882228e47163c39147278b1e1c9a356c6c30d5942ee12290baa0ef164483b527b833a077293cc043014d089e2c882268163163c1d780b0a4ef107c2758460a4eb06642c9c5370b0a06dc8de8592a4e711b4254527196b21b3a933c4cb09de13a49338ba8a4df058405751ad8aea1b648d6526d83320d7a90ec6bf243949a635f86bd22e9480e3298b56a3f317f431351c9868a0d1c78d51b7a1ea1de28b6c1df03c606348f8516b8b2245aa3bbc77710d6480a8accb55173543b632687dda1da1f728a1c57d2315418e0f491b6996707a40ff4c5b8db215f437948698b0a450a3b6c173175e15f41999063149a1db429f8bad174e206e2c2915910362074429886890bb16148e4476d82e62ebc8318a4d175a16148e4881510be0ccc40d881d10a621a45d3885d0eda204c43588090afa316c11b84f507522e6c0f586db03fe080437a818122462ea423d84811966156208ac1150236009262dc173175e418c52685852392205442f8333103620744298869174e21743b6881310d620242be83a9173607ac36d81ff0402316c37a8559030211ec8918ba890d314f41c28868a0c705cc5d7857d0666418c2988543175a2e9c30c916ca0c7418c5d6516d8fe6165e2c28596a0c70ccc0b98baf22da14d42c2857d0b2e204c40a881b10d6217c40e87770eda214c5cd81eb24ae07fc10086af030214248ce855f175248ec06c860f0c32276c5d392650b1e08a427a80a1163611840f490630a520ebc8fc5267a1222eaa932c4f5014207742958460a35b14d48d65263903620744299248a4af1b6c8f651e1a31206c28b6d16d1759472e36c857d0d6e46b6367884b10be2174379516d976205cc5d786d924262e3a898c53d0da541ce2c5819704152a76269925693bf09048b6491fa37606da48bc1810a11245689883d490d3186436947e98dce1b942e247d7909e1fa23dcd1bd03611ece32d92628eeb1f441eb4695903e462c30bc7d70ee905ce34a833313be0e043d981730c2e2e840f58bb5123d185e8f08173870241cc1c08585153a245448b8ba50a6a2d7c409881b10d620743dc88690fa6214c369861702e52a761c085770b0a2d7c8da881514aa217c3b692111731277e34a83330f662a748e591e1174207ac1c0891f97422c741d9858b1242247c371858f0d0a1c8436186c524ca41a44ef877710d60c548d6526589ea1a7434d862124c7194c2e251e18b0a47828e5c6950f662ed454e5199833e08a405081dc953b2a74199508d83d2492a5cec68721192a761c08b9d20e60e042c2853516be204c40d886b103a21a43e9885323962e9458c83bb153a0e0418a89d909ea46628e5d1cb07ae0ecc5905199974a2c641dd871b0da6) (q (ReplayFast.packedGroup 6 0x203483552f9a27241aa96ed0c307fd4b660848208a4cf0a0c7e251b380fe44426b7c7e30f152ec628485050e0e063c5d6c5e7082d2eae0f4820a975310a42974ba78336485a3acc75910a52e3e28d886e956b1dac856923313b74bf4104484d8b661b02412c19b04111db623884aa82e71db45c7817306d23b1a3b6cbad156a15dc29a876d0d5e2e9a3b6c825175621340c7876d175a14d42c085410a0a4cd455a85770b2e204c8b0932f176121365d68825175614d45c785810a8214243579325175a2ad42bb853517351db65d6876d0a6a05cc55a8577109a165c40b880d13b61abc28192dc93b72eb455a8577104a2eac3b6853502e621342cb8815030216042a0919b0a0a2ea46b783fd099613d497c89da909b2eb455a85770eda20940528625175614d42c081730a82141c2849123109a076c1fe86af175235bc4ed930d01b2212c3f79266a2b31e0442a4def99662ebe84a859697572ebc0b98bad17562e3c1d683691d852eae2ba8b8f0a6a1adc5d3d30d1737214c58dd1910b2d247635286c0923704246f74173975a209448d891d1636160455a8173264e063c0e381c923662e9c99b86bd0d7e140c12f8b9b09be13644ed8ba90cc24b625cdd327156a2eb42bb91b3174e14cc2cb8815227a06045cd933317512e6e4128b1b264e063c99b86bf04be140c35e8bad156a15dc8d98ba70a66165c4099161246607240e3818102e6160448d891d0cc2422c5d5841b25b208d48ac84ab01a2213c0f58b9aa5b313cc15884a30c3e4b6299bc8250a822c6c2c08505156a46cc99381c9038e063c0b99337082e1d7c2f082b0a66f2c6c4129327031e46cc2a085810a0a4cd448e891b156a05cc20793370c3e1fa43835337904a2c6c993818f0a821604282840f04be2ad40e481c7056205ca99ac6610cb6105a8d9c825264e07240e3818f16362ad40b98541243a18948d95327975a2ad42bb8b1b104a2e3c2c085410a121abc29a93270b2d4bfe05e80f8a3cf20343674b1b975a2ebc2ba92ff174e14cc2cb8813102a42b489e8ab51636479c0c08b8f245e484a58dc8250326067c58d81e904160ef45cd51e7975e1db497f8ba7175a14cc2ba8597102e203499a8ab5102a45343f7913d104a15040f0809f13b6137c8f392931735479e41285410d5e46742858ba907fa03648f38488a66b4c3435b8b8ea5ff1db45d68575104a150431280a50a6a165c40a8817227a203455a92ff171e1adc909930d245e06040f05333904a32cc1028b1b01b208a44ed52dda61a20942a080a525ba426a998c3690da94cbe37183a50e1d4cb620f84c0a65745ac84b5329812a06840ee5327902e2034992c3690d9d4a9e89e914d254d4c8e35786caa643154c245531fa3221662901c65b24054c762338802a637148429681dca6331984279869ea62f15ac2545315883612d2989c227024b04940948024a623139423692bea2b320940cf84650ad6456425b508b89ca422a3c8c5a50f214c3e40686caa61b0d84367530b8d0e20ea984c26500e14c1e8b88594a60b027c0ed53038c8612aa980c5910a521ca410b856ea57b064c1044d6f956a4af46b752ff8a8614ac0cf846109ea08d297ec519096d4b7629592dca5e70ef40f89284a5bb117c30786caa59f0ff43578504a3bf44f40fe4a4d8a7e160433084ef2246101496e4825949a2eb429b882513b62ad497991d7102e46ec8ef8ba7251f020496251df975a2ad441289db25e64b3c94791df17514bee29484c8a5f3036496f528f949a2ad45d691d7102e2034947919aa5ef012420b52f58b1206643ac88710e2d4bce265882513b6137c26e84d7174e2ea45d5841f08da4bc634384c0a5df02f407e52cd8a5a088221fc7d7087d110e29d86af0a1a0ff422192cd087d4bb606884aaa5d7122c3f88770a5d3017c05452e7802a0642972c7f90ef94b8e3f4856ea5c30dfc36752df8af644f43f781fd0aaa122296ec4a3094e11c496dc04501f14b6623785c4a49742b48b08a3b9476492a33cc6af0a1111ce239867909814b5e29e837f23954b562f8862b0b92186c326880f10514b4e36c8716a2b7456c5ac906aa5a3006c0c84769a58a1da483552cf904a08da966c5190d9206da965c0130151245e37087188c731abc48b44bf8c7212fc23b52c986ea1b4a8acc10522b2089a963c47109494b160cc8375036d4b0620d84b6a2b30f2c5d8d15917614af6051862502da05ac22e8049211302f4080508782461312412d08909961db45d68825175213642678ba71756028c84392b7824605aa843d089175a20945d484d9174e132c3b680a30c4a11742678bab0466467c090847502ce01240804825975a42242658a4d257a2e9c2698bab08da4b0455a92b700e620945d786610b0612a40a792be904b11b44129086a587065c0f48208a56f15dc29b816b020a048458d8197256d4b068448bad257a2e9c2698bab08da132c1198121257f1a1c26252bd8eda422426580a30c4a101422e52bb8dfa15ba95cc577256f165c0f48813215a0822843c5750a6e4adc08281211636065c0f481b3210e0822894d12904114ade262866d0d062ec436c85971026458438b52b596ba41c2959c26105594ac640a8594a55f0dd40da52ad83460092955c6d90e314aa62b584c8a54f48bc37952a58bd6105a951c83920ad4a862aa84b6a53f) (ReplayFast.packedGroup 6 0x5102a26c53f2336448c3578181271108fe11d823f06b9512e3088736a32b465410454498c3e1a0434e54478aea1652a22c3af2509510e29e81b4a88314f48358639036950d68318a2ca8671a9ca18c5e50d813f1e2828fc70a1131761c3943118ba0f9453081990a7a24f449c8361286a2fac5669441030250cca1c8beca88306d43b1913d22862f1aa1ad27d286a2fb2a1ec139096d317662e9431178e50f45f6943f286f3f5481394371ff550fe19686ab0d521c8aa1bc355072a3d747cc829b286d50f61df9026a86f0bd469c81391c2542062bf850c8bd71b042f585069f8f01340c84c5d927224f4a1889ed1f8e2cb462e8761215a4bcc5e34fc7845a50da76ec3c32102423262ec38714c20d840cc853d036e01cc0da818113da50c449e89391f8e50e45f685891dba1a1c5f2943f178e0efc370871d10de21c428d877f18ba4bcca1e543f8832106c5ec853f208b13d431284609dbb24e449e9431070e29840cc83610a7a06d40c0943917da411476e83c3287b08b45964b598d9e2d6438b543b8fd22472a1cc68528713f1e1c38a6103320d8429e81b5030250c449e89390cda3f1c5f694398e4e1c9429086c50abe141c28485eb23493f1e4f69431127a24e47e383e51da60f0c5969437a84204527e3c38714c20d840cc853d036e27b4a18826b07d608b45668b2d07863f1aa1ac3e528673b4c1df8bc69f8f27b41b083cf07ca08b4596908d0ef647041af80550bee098c86e8fc70f460c7aa18c3c5078e2cb4a17cbed285b2e9c5e344db81b2136c0a4542b8a7e448aa14c53f08c1509e2c093c30a421422a10c3c5023e4f6c11194210a461584a12c0450092141a08ad3ff0229508e3f4870ca44f1b8c9019226a1df0af485d90ee822b0454231d3ff044a088c0d28462a8434ffc9ed811f034a088c0b181f701360092a0fcb570e4d045e08b811d0049507604d809300494e5e0239396a7371a0c236869d0982187c311852926694c8639186898d121c92403c4df27351bc637880db264111a6194881106b910762a7846708d2200440380570839506e29b85969bdb16ac196473789b215d429b85850b2606d4015843100f210e4400854f09f612242438645100e1cdc6f6541989e63312a0bc61b10161e2aa0ac22d27b5504e26584cf09b2297c52d86830c4a1a72a08c6e12371503e2b484a2a81b128c2b49222a81741ac89c885ca8130b3c77954079652133c59552b3833246ec8e081b706be01cc95953f7a7ee47929d8c0a3276150161f18ed0a807066c9c3cb550f824e1aa00c3e51ff54ffe0fa81a304414ff66b783fea53f13d40b6514b83ea4a7a3dfc3bd03364ee40f887bf0efe084237bc6cf22961bda9fdd3bd15b54fe60cb9370a7ef480c34f53f58332486a9f9c61b01124fc63a0882ca7df06649b8521b830e15dc90d53ed83ea15ba90dd21b242112e623384b8a7d71abc90253e98cc61c329ded3b9277a4bca9f3c68b14bd4f969798a56a7c715a439252ad834a4ab29f0c11f04454f7e0f49184a483490487a886d16a94f0e37193c2a7bb0f7c38553db878a4f6608f8224a7af148429191aa8eb31d6436953d58ac2157c1e492cd27a70f2439153778a7a4dda9e8c3c504494f3e1e493cd8a421c8a9e5c6850d2d4f2609c8eb6a78f427434b53c583d241ca9e1c70b07be47929e0c0d90af60802947c53d251d4ee60cd93b8a77f11dc2b753bd8efe1efa9ddc6b724ad4ee61de9070a76f15d490053a3a74636c41638f74a76b1e1c3a453b38c8e1bd29d8c62509ea1172900c6b7240146b635b91aca75f15d442053ad8cc60bc29d5c3bd16614e969d293ad27563daa9d6c2c1059a364a9d5c2c71b494e9677f93a51de14ea616082cf1f294e9e1648fcea74b0b0c6be53a385820b346ce53a180964e7e2f6825ea73b198c1755185832e4614839539b8102164a228c5490b2d112622884490a5d17f62ff85fd0a5d4d562ef9354a73308f41608250a71b40fc7fd833d1e6d3b3e9c68ecea37346e42ca53978bd20b9c12f5395833241c29c9d1bd0b2d456e36c86b722b549c635b86d924e21c629c8c6cf271f44e42ca53798a7a4de29c6cebb067a3a129c5c54b0a92420a3e0c7c110e54e260cc9204a70f0efc83853858a4608829c1d06b27032d645aa5201a40247f289ac199064a0efc920913506b51ec63d887a49bdb062c06a87349a9307ac2be820099c73524671813f1bd94dfe29a884ea6fb15dc9bdc535175d32ce2bb8cb290d70edc0cd886b07ad4de62ba86b725f2165a9bbd1bb25894dd61b391d2a6e71ddc8465371830e2d7a9b7c7390c9942ce85982b6a6db07ac100536b8786494a9a4c18726914da6330908aa6cf0dcc19953658cda1a5a90cc19703d248629b1d0ad25e62e8a8dcd1b910254d862c1866109454d7e856908ca6bb06645af535b830e4d6a99cd3390ed54d6e1b38b5ea6b3011c07c5357818e00929aac5dd0e114d4e09684c8a6a3425442e534f8d0e1a729a6c4dd23654d2e272869a84c30984157534986ce06d2926c38524994bf635792fca68f492c409534596ba1d829a1c3fb0add4d063428726a67f4ccc2cb533d8d061302840d0810e354cee98392f2a67342b497953378a5a089a99ad1a50e414cce1de81f1265f204c856928494771efc8e0877f10de28ea993c04704bd4c3613282a8a5fb)))) (q (q (ReplayFast.packedGroup 6 0x317429b80b106c209ac02b8a8d116a22dc45989b1192e06642a28ac71026205440b853f289a10345ae880d23765104564906b25924b140da85610ae2160426e807b00ea2b3c358841d06ba0d7c0b883af03164ffc11182210eb6019c39580b30049153e0958c5d0a6e0d842a78131192e06642a28ac7102e14fc40691bb20d6436c0da454f82562512234c5730b2907be2a7851a8257317442e88172376015c4a08537258a2034964819902161614095853f03de27a2095cc5d06c2015c4a0819916be217440b853723764b1405889c3021609aca2093d508d227c2093c12b024e00924a0cc5d0a6e0d8442e8817237606640db808116be060408580b128161abc89189410a16148c8d55123a81614dc42e8817237606640db808116be060440a87ef227a2c9c29f944d22462ca24a0cc5d06c2066429b885d102e46ec0db810b224a3174a0586af06c206645af81811282148c8ce810b0a6e217440b91bb036e015c91f5277809247aa91fcd73009203ec75b80bd23eb04e46f8494186c23174085853710ba205c8dd8199036e0204a0586af16be06048d585090ac2250411051eb817a03ea8d5c5770a4214fc5e0884123562f728f4c8150fde44f42bb91e8a3cb030407d512381b215dc357850b07fa47a220ec7ef0b0a172c2fa841d0c36121c41386450b49325e29b84df0102166c8de92c4928b015c4d8487f89ee12f634f84bd0d2d042e0cc805718ba0d840858ac313ca15142bb940b16be205440b86af030244f43f791bb251e2f0429f91230a1647ac5e1410b80ae317429b8361021615144098815102e458489e880d23762d543678ad113e21abc2bb81eb251e2f748cd91f517c5151629b885d0b2e166c4d8857309be2b24a268ac682170f9462e853706c2042c3698853232221742cb859b10fe22d445c857109961b8c913870a8217066462e85370c1e15140c0810b10a6464442e859b10fe22d445c84cb244e509a2a2c3e318ba14dc1b0944316be46ec45a88b9102e166c43f84cb27ed042e62e853706c21b3c357860f07c650fc1f28057284e21fc40b91bb258a042c0398545287121fe29b885d0b2e15d4567454584860904156410ba86e21fa02bcc5d01620d8402b810b07c608b454688e911ca06645af81812871042e0cc810a89f3012c286410b80ae317429b80b10b0a0d840858a8d0aee502c42e8b5f1026205440b81810fde20348dd86d3258a01cc2a2853f288213e44a0c3df1da1151659381ef886207ba27cc5cb0c1e1abc47188e70abe15fc2c093cd16522cbc28586b107fa512c59392771656501c84880d1253d042e02b8c5d070e0f249ff93db0a4614b48f2854507ea13e408545f38096013c283454580ae0f242b093e089f30044a1043f58b5e003c2e081910d821422085d3ff022a06441fb88b90a1a1abca05405798ba14dc1b0826b02160fd402b92c52376205c42e84f887eb0664a218b5f237613e202bc1310a6e0d8423484f9101a1b4c8e0819906c2015c2a284fb10820fd227cc86f16aa2b0a02bc02b033214dc2c2880d0a361b3c2f980570862172c9f944698056066429b858506c215dca05885d03062104409881716ba203436985cb07ea146c2f9805708624fca1fac361047e0f3c27c8c97063e1e9c3d7872f08d1042e0cc8c5d0a6e02c42c2836104d62cc4568822d0aee502c5af885d03061abc0c08185102a205c3f7880d23761b4c0db810b03df319428d410b80e6183c4a089450262106402b843117ba022429f944d24ee1cec285846117c62fa439583fd0996035484840b198ba16141c3836104d6081c29a819b07ea15d405881ef2716165c4a289411026205440b90ad0fde20348dd86cf0da6510c0db86b50d62183c0158ad103d2060c104923f02162f74308843b08621cdc28d941917c5042e098805300e625044a2842b0a7e49dc0448be902161cea91fc9f104624f220f7d453016331741fa8575033614d42c2836128aa16544098817215a2d748dd823f27ca02c4a2181b70abe48fc0f753e586c231741fa85350aea0e1ca2a8595102642b49f25413a8262972a2ac4cb0a6a165c40b880d0da6183c342869c94bf225444b91a714be134c26b8a5b134a4e6e20293b08163066c4098b5d047e205c8dd90ad0a6a1614a209443036e148405881eea34f13949cd43f587ea31741c38a63234e217456751a7902642b49798bc887eb0fd4a2991a728a631749c5885d15a14e2e0cd853507864e2c9ee54538336317429a838714ca0f0ca28938b0b2d5146409916116aa295a9eed3470b2d469e62e819b0a6a16141b08813102e42b45ae91bb25e608fca2181b703de0f0c5e543f58336317429a91a70ae651442cb93dd102d07be0159073041e15440f481ef03da014c28d818b07ea4a32913d269244e1a6aa28cc5d0ae614d41c3933f14ad469e1c391a7112a225ca288a5ca7bb16041b0880d288241ac29086af2785469e37191a722be4ace1ef927ca34f515462e86e30b0214d41b0892f12622f0c8d383bd25e606043bd880d2566183c31186d10d121abc9ee52b38b024acc3af94530a19515637185810a7e48743129455125e24c434483df28af1c34913870aa8ab13bc330869ea8a7489c93486968d131b8c34491e4a8a31b8c911915f24d20f7c392410b82161caaa27c5750ae62f82a20c80d2376) (q (ReplayFast.packedGroup 6 0x26064c084cf09b2260a4c0c98909a626029b0c3f707f64d82a75c3f707f202842a1845aa9d30fdc1fd85830cc212aaa73c75b1a463c141388f52a9cb475c84a9210a9c72d6c9dc44758706510a08cc11908ea130a1ccc60f0d2d0e5e1cc8557072d18de2fd86370b89209640990ad10494e069a38598991f15242ab91c4990f14f49c092c898e7323c6398c86a9c3134c57050cf8d0219ec2e248e186020aba449c8b1112623849298920992b016486748118476204261ecc3d1929537e0ae80f8a9bb091415e85bb004931ce1608c72a9b7003c0804cb5996a323c1678c72a9b3054418553f7808e4fda628cc4f18aa0b0462854d78bc6011c12d54d582b608d2a69cc8d05a232a2a67c6a10651320e6418333188f311ca678c72a9a30a141668332a99f0b3464754cd83e241caa65c5e3054a5326020825aa98f0a7ca6354c18e821e22a3fc2c328fd31de54c8b0127162c1261ed4c1187a0a0c63b54c1850a530261dc60704d130e63468308986b30ec61a8c6d050e30e261ac28d050230d261dcc8d18e20a0c61d54b588aa02aa64acc6d18720a2c64a54b18c0209a2640c06300be0c2a63fd4b529622d12634cc69191a31b41378c7e98d3532463482811901532613a826d18e11cb62e9872ca98f1804a62c06304d1530e31682b6a9830a4461a4c37986e31fc61c827118d930de61b826d04ee30d261bcc37050631a2a5fc62b0c99320ea5f94c118d20a1464154c184f209b463b54bf98da32541398c7ea97b15942ad93e8a977058434e54b98266014c04353b5a76a037aa5bc74b01bd52d61e183bf166552ce02a949ca9630ef45fd54af81760adaa56c43b0c3552ae31782b6a95304c418d54a78be2186aa52c1450635528e09880faa9430164a4e549f80b2098aa4ec5f704c551d63179474a93718bca45549980b217d413141fd83d215dc0fe5497a48a1662a4ac5910469524e044873f0f4d5246131948f8c3652364058794a91702eca3ad475062d5226019824ea90f0d0479a5485806a0ffc86180e0a90700b482b406f80de01a426154818baa51f485e864ca82f17c4a0b547f816e51daa0bc5cf282e51f60199056a8f71d7c20b8043056151e6226875ea8ef18bc18d94758f620adaa38c05928e151ce18d90b101c551c62fa90cf8636433c131546f8b3a1684326546d811251ae3f18742a7c302dc15b513586ce44d2732c3c51cc949d60c3837b16bd3fb608484d724ea083278fc41b09a612da732c22d27c138c67188e651e3e0cec7f64f13807a053c8f54e5986820cdc77d4e319c6239641a08f129c630cd419b8e30a8d351a41a083371e2951a6791833b1fdd519e7118e9106823b1a212c67f084a1302a32c57f08da139432e9463881e128a971c58325c55186299945f89a61652062c179018a0092a23c533288d5176299859a8e231724388545b8a8202640c781dca8b3369477f82d31f9d515602185e1089e105aa29c2d9008e0402684c2db021533ee007801d0b0604023adc75b050a09e41488cfa8eb71d6c14582731a115146a288fd48eb71d6c67e54519e6e0b346ea5437801a03eaa13cf931e620b047e654219e62373c1668fcca83309cc13c8efea827007c0088100973f276455980d9173d501e0e380a6a7ef17a412d53f58eae207a9f3c22b0441053606c814ca7cb17b412c49f5a7ca037406b89f4a7cb26cc06d8ad6a7b73cbc6e682cd1f954f360238256a793015c1c753c781824a2a9c7c63b22354ac61928ff2a47f4c1c1044f859e3a0b047c2521b9e3a36fe80a93971b7d478616082c505863c347f793971b6946ae7ec834f1f6d44961ba8a56a247417496d50ab9f6e3f1419c8337066a3fa472893a11e1540062c086bf215614127cec53506fe065c90d4f7da27a4ac27a0c241048a3be278bcef71e820b147844d839b063d041688f089cbb0cf473d4e539e1636141688f429c530e547534c5d9d8e297e19a8e9093d33e2c19a8ef8928b42ec31d8941a0fa15ba45bcef9067a0b3c7d587011f5122ce7ce88979fb20b0416282c31e76410c9cb8dd8912b4e3c369475b84fe3b82344cfb71e320b3c8024677877a3ffa058c1f127720ef4058454f8a6e486a2a2c5450a9e3ecc1608f148a9f0b141648efa8a8b3df47b382cf1dd912e62bb818723c1107629a93f4882b4174a1280f8840b081420a8f17068a38a220ac34306823972102cff11ca60d1c78641fb9fe6401c3649000821717a412c40b18f7643d41cb407b9742035c4fb407583f6152c102405798ba0e1c02b8535016228b40858a630aea105453283c900ea157c2b0857f27aa4f4c3928a5d045a14b43368597134a089c40984dd020a48cc25c93e680eb02c41c38057145a105453283c918ba042c53185750a6a225c44a836100ea188c20e8595102e203436786af2796179c282807b279d107652f9412882b015c1c38c5d0216298c36c8415102645841b08535102e2034369860f0e2e19b440a914d0aea4f1a20ac057070e042c5318c5d036b15d40c5c5350b2d042e62e838700ae14d40588a2d112e22541e2810b0d12286c532857728a2165a095c5810cb61afc383410b8b02196c35f87070e1215b41f293ff0442148c2828509082a064203dc55f0a0a14848c1407580ea1c9439386c5234901d633b867d16ae46949e940578a9e0ff41fb812b0216) (ReplayFast.packedGroup 6 0x548c4638ae8a8374ccca9648c7aa4606a4afa8ad29187231c461537986ea3b1a463c3750a6a56fc40a913d03d2205c8dd8813215a15d446348c3aa46287c9bc85752a46287ca0d8817237620340cb838d0a6a162c4618ae106ea4b149648c5700e6183c28d853f083213d423048c3aa46287c1ba88c282cb13d48cb8164a8971abc28548c7a32e53aa461c57515c6231c4618a1f09b2065ca0d8813102a205c9c887ef101a46eca2554eb83d2065c0db94eb041157d60f88a1f2be70ef48e255f1a6a23522af5d5eb10a54c3e987886eabdf027c0b655cf86fa573aaf6c63520f957ae8c881b4a22701ac88951c58aea4712a94c5752a5157a69798bf0a8974b2435886b5289546de8db839ca47b14e491e55e789e605b2228c4510e31579614286d2abc715ec06e8200abc313cc25355dfab962b6aaeec209036e0414aac4c618afa44f48a682010dea11ec2408c610fc9576e207850cabb313cc0b455d7900a1f22aeac7d5108d574e18983d8aba3035c100517f86521dea206d42501f50146206910f284a17cc028420ba2fe082a98ac4cd2629571640995c52105573e30c86ccab9b03d40b65523aa46572c8c78ac2ab970dbc58355c9a2ce56faae3c2a121c10fd601083f4887f10fc40b5523ab56548c1bc9137160157162a58596ab8715a42af891d081e179425155c18dae47b2adfc5750b2d56f63e5878aab7715d49c8c5352721548e1db86b706f20f5c3e8880d2b72548c2a591b0ab73144c36755b7879e0e9c76855b5a77a2b7288bc507222e14228e6c579239947fe8ff8200ab671a1c34b55b189ea1a7aad7ceb719f20a0c7484ab58212119c55a8200a3cf144c8f3518981b24bac9e04475a31211d2ad6c381062a0f6aad5c53506de21aaad4c36913cd564e23395929c0b36cc69281331c09569e16c9550ab4b15e49d955a3879a56867ff8e7506763ceaacfc37903e20eccacf85132361567e1d9837920ea479c3e8559d8e5e1d22acdc379236956663ad8332a647183c991526b85d60ba4321926a8c7f18fc23b559789a24242acac2b30739564e26884b6a2030fe488055878fd2561a967c7470e791b5640687d70daa4b3c21e55918d0e1a62ac7c6250d3156361608f36a1930dbc3674329870620348dd91c1259241ac23a878d06b60d7c35081710651182e40880550c150ca619490c910211eb63c787ad0651515e3719456ab171cd43c955898dc64fa2ac3c70d0e161af432c5217a42e309225ac4672466200c28a84b4ab0b011caa6484d8b4e2132ac1c5ad0b7e1b02ac0c60904d155fe2da85bf0d8e545a94fc0a1253d1c6e8b0871aaafb186437083c124c155ee025825c947728ec1e1835aaa4342b48b09520aaf3012caa95577a17615baabac635057955ce120824505d155c61de83c3181d4566835915925e54a5e2259296aadf17a412e51f599f247d475b556d8b5216e4360556b821212daab4c05f014d4b660cb92d89cb751a47338e33066a396aab3c6db0db2303aab2c51d0add558e3539534aac317942f3850caabf1484394555da2a62dcaaadc6b72a6d5566039816aaaaf133c234555586d249c2aa9c5e904bd554606080fcaa9f190c177554d8bda0972aa5c4ed098955261e39026aa8f1b8c386508789da1a1c8435545a0460f9476f5543818e0c3aaa0d09322ed54cea99885aaa7f0b04748553d888e4d02a9dc3c1122d543e274950eaa730f1c1f455378a6a165c40b880d25c1046620f8118aa6b17b43605533a2c24aaa378d14d0fde15e432386f0aa6313648dc552f89ba11a25adcb5b20e154b62b9941aaa570f04a085529a4a246f4a0d5527a21e0772a92c3b907622cf2a91c3d723621f3c2ab914d23f5548638c855720e5547e30f86232349547615e85a904bd545e1fc852e95df545c2678aeeaa37163c2c086e320b9546607580f1004949ee2a0818d24f5545e26684d915fd53467948fc5203a53446e34fdda03640842428dc69e2f3c5c7cfcf9f059e0b047d34f9f9fc60b247ba4f6f9ede0b441618f9e9edf3f741658f6eaa2b16a42d88626aa2706740bf5309834201c208ec11d08464c2295bc4ed256d355e6af8d57059e356291bc51f246d53e62118070a9e30284a7c94f0aa23017c01e80aa811f21b487a839a811b0234000808eaa1f1a1c996550d8d6e451aa85c8fd11fe0092a84c1a1012e0772a83c6e30e464c842909000898f048c34584c6a9030b4ca40547184f251c2a82c57727b92e7e4fa8b9e81630c94058515183e245429a4c1992691540e29e924c8ed314f43b440c98aba0322a80c53d2a01521e16193e0a80f00fca035453868a521a9d3c2c1274d4b2629e92c8a58b14f4962417589f605d29f3c19f27cd09460609452847308e41284821806a208290ec53f243912fe37083b50e31111e36286c3234a45d439240c9819212fa032c065088e10a2a80c3750da153fe114819f03c645ac8f854fd88ce3c7aa7dc3c724f953e62da85ad103a189aa7bc3c707d953d61fb85bf0b5a1504a79c6c10a0939a637086d912c138d61028e69066a38d2a75c10500e6058aa73c56d0e19207627a94ea8eb71d6ca73881d1dce0a0c68654f187ee0fe42a1845ea9df0e8c1f754ed8022007c07c810126c313cc9b04f87a0da3e1c1678f68a0db0b041648fc09313150c1fb83f90c4a41b24c1c4e526c1))) (q (ReplayFast.packedGroup 6 0x36926becf331afa5162758ceb1050a0a047624eb19d620a24755565f8c122ea242fc18710bd4a369468188acbb067c115909a93b748cc85689daacb715cc26e8598a63b161c2b9931cacb3160437187069cf739ec81183411e89595e0bc8190a7934f241c656558a56087ab29c55104215946006800b05ae0af42dc909eac9f10e41ff406b85b6554a033c06700d614bc0e8838c84170edc0cd81e9041559363ea91daa76f14d49db564b832e4d6a8b8d2f322e206d2b23c5770b2d54962ba8598841b135c107881304190476051811caa230edca9240c98ad60322918c3c7246154260a79510a89b150ca845221a6864882a20c37528814b8629e92e0976316045d8537586ea5132681c19926e908f611e8d02aa8315d441952fba5f61c9a972c69d092a1a5a320c46f0c81420e2ba95412b7d151e0cd9082841b042426b96470b36152c2a38511041a4b94ab5564989be5172b23c4d70b32083c40956458842116232ec65d0d3d590e177956f05d135f61688d7cac83099c15755c5ab8a3f52aedd39f2bb6097ab1fc3fb07ee12aab1ec6d90de9380e6a8813f1c0557161678f36991f14dc0cb83c327ba323c2a59082a63f045c0b352a1a63e21c2107d233215a0424107820d0a324a82a90c37506d229628b2d1650b35114629a845089d7323c0cb85352a425712263c4eb098d58ee30186c6823313ac08c52698c4249a2b1cc0472b4d494629a9250ac6f15d48fe52698c3a1712067c471019d246633489189827071c157471b8e36204a4fec9fd09ae304a00bc6e30e421a0c33e858f0a8249a429780170851280626f84d3140158d633084ef094558ce23684c4ac6319a4387562f8db615d4adf962da1261bd2b15c265261147461bc91d0ac5311b427284a8ac4f01cc0f0562586fe46b2906c58d2419588e2088506a7d750ac8cd818127d5588624d84910981587e3ed882889c711b4271932ca4a30dfc92849db8212276a99ec46d09ca4cf2b0dc625217d5776276933cab97057c34f5227883e20623b2c5830ec910fe269843f28c12ebe2bb8baf03f947660d091d8a34f19b418551858c320df4369517d8d5e4c926f7d5cb102642b49798bbe94e715dc6f746ad8dc604ac93486ad22e90596ae59185234e29d429a816511362274539922722f95386371915ea6430344aee5217801e00840c84a73a34e572c8c28a7514e614d42bd8597102642b49798a66a30b469c8c281972b96485c29e81972b964d6ca828bd6a4a741740805185a34e14f40f495cb02ca494c4bc897517a60dfc0c39185075e541a929c1652b96494c1de9320a42f485c5fb53218dc6252c5fb894f0256494c1d79320a99b028c8ca5295a52a205a8d3c165299a572cb0d8ae7234e4e2c57551a795ce13cc46488c5234e4c6476b8ae50c4a5382873c6af21cd5336ae594cd15d64e2c573552d8a12143429f875ea99b572c5718a1f15ce54b440990ad2b96059456987bd2999489e3719226a4bb1b8c92e561bab96586ab0ec37306ea2902b0dc3911d8e287c1c28aa2ac33133c76b56179d2209b474a56158a824ca428384110049584e35790c8ac23455caf483d6ac1f319c2b7560daa32058ab05c2d31d65582615782a90c46097a913c4f3244e488a228c84908a2214ab03cc0f277a2fb2b02c7cb0f29580e0c0918aac03141c952850896372c6c3e94b9ba4c21b4c2a48b9aabff012c12b55fdabea0f5aafdc37907020e0c51e55f999f23a441388e94abeb14d4afa55f78a86063c02851f7a3ee1422afac7cd0fa611468b0919108a157760b1816d020a132c25b55cbab56572caee55e98f9e44f491755dda31e2b6aae6d38b15bd55668b8882e90b321641eb54eba2ce166aa0dc1e9030e4612985c27729654af6acd8a28898f107c263519589e25732873c58121cd464e37192229033048c98547eb8fd620620b2d52302ca308c57485770a6a165c40990ad25e62fe2629c0d1253d231e03482688ab349ec01242098bce17942824165918e548c629836102ca0da45e9416583d21564a9185352b7e204c40a8817215a44f440692bd02ca150404f930503c606040c981fd23260822630c1811965314e463952318a62f4c9de8bf698a71564a9185352b7e205c40692bd0a82314a0b2c57d03d20e2c8ca80a123e631840b251958ff22f3491e8b6298a714d4adf8815227a204c856857d03d232cc6298181013e419c0c99194a57b1fe452c517daa0a29e2630c1052579314e0f485352b7e204c40b90ad101a066c97982090da62dc40828619249e57a2463d523118e230e29a95bf102e203429a8ac50ff31adc99245598ab2548c4618c228efb461c92847598a7a0dd43ac45598ab213cca0d81e9118614f40cb952306ea1df49798bf68efb15f43bc877b227a46ec8cb917d036d1566a0d88c32a46306c1ba857d03d214f4098858b17ee1b6c63092f3077a13d427687790ef61df43c08c15184244f487a880d0ff248f423393151a920e742ac947f18a5506e46188c6a2fb01cc0b64c618db607a40cb858b18c21de43b195dc918f548c57348c3aa46230c8be8c1d118e07a40cb885d102642b41048105102e46ec2799559258945f6461952328362fe2273c4e722f9230e46381e90aee217440a913d29d6230a1d4c2bf075153ae8cb8197102642b410481052bb1230e0d488c2918f) (q (ReplayFast.packedGroup 6 0x14c09892ff1bd55bf615f85ed264e5beeb7496e6adf3010c5d656f7a1ba2042364c6c91d3555b6380956d0cd55bd6b7a8d6705823592b7ac2cd058639f2b79d6ed1ae63adc1618ea6ade31b2475056ef8b7219aab76c2bf01fd5bae355909eadd35ba416882cb1d2d5ba675182c31d655b9e6b48d71058a359a8c6c82f102e46ec29e918c8eeb44c43ba564d8fa246ec8c64c0795fa0dbc616882f103e593460356e58a6a44ec4175497833251029f4c57703d6035ca4b4d6f9ade08e227cc04f09f14c861d193e8a123106c233932121215b8e04f81628977106c26a84baadc34be40c553b38afa4eca758c57701ae0c4c75841658466059238dc71b10b9443e08f8115284a443c0b155a5abc6155cad256df86f6153aaadc57d2ab54d469a88cb2a7c7155c10052fba7c64beab6ec01301f55b6e039853f08b5565e2bd844381b2565a0d9c56d043d06ae2218181036206cc36481aaadb307ac9e056d78b0215bab6ac3af07d92ebe0c080d1175d46560cf822922d646548f84eb19d62166255ac1e901b2134455a56d3832656e41b081deada3138c182908ead9f125c93b56cd8bda55eab27c5cd2c9d5a2e2fb862f2d15208e86e90cb215e168441156cb8c322252b64c57f080a128ab63c3cb025a1ca42b4856d099214ac113509b814a426ab62c12505f24ffa3dcc7b90b2d250685d863512815b0e233857b09155b0629b885d102e46ec9a452b5817e03ea801c335200521464289228a3cf067c10f485b8db61adc1bc832523ce152c8fd920110b6144c95a51e7873645e48f387c699eb35a40998cf4a753430c07351d9a3b239fa9d3c2cb1dd5476674b82c71ad13cce0ce91d887b357d41ec4ef19de24ea49d38f6a9de33bfc79982c51de11dde84680d70eed4c3e07f858320b94726987953a9e3740fc36490389cc347247304f0f9e360ce41a18f0e9e373c6c19e8feaa393472480756bf86c644da5d4c091014207145d456bd83ae070c29756bb8baa0b4ca3e56b98d6e408ab5bc3c507d55ad61d78718ad670e8c1f4408f8dc20efc192808f16a94cfe2bb933ea0ff1b6c83f56b19fb20f7c7e255d5abaa207ab57c53522dd594e87a886d0e311fde1b791ae80ef01dc94d47818b161fdc3fd851b0f02594a1bbc377030e0ee4b08485590aa5ab63ea96ab86de476ab54c5750a6e2c6cb2e56a7860a1a72957c199255d5a961b691aea9d70ddc29b94eaa66f4cdc39456a3870646d2b50d14d2c7910fe299841b087d5a7e8879600ad3b03bc07b8024a63b133c234931d1025471e11091c7044d5a6e18c87a70e5e5282ab0d5610a1a142424f853f25ed52be31694aead3311f421a83fead2f12cc2704e8f86760cfc74756958cca129a036d0f704d201b4297444f889e478ab49c5f704da325279ac2db2995115e22b8e2d1e6a0cfc787445788ae395419e8e6e88af0d1c19d8ff8815f076422b80ae84a717641a3803704a5530601794c101115a463ca879f2d17098c00282b6ace715b4113565d86da476a8c6c36d23194cd63418b57266948e611781fd2471478e2f086268a7714ec8f155f98a864404012809708b557de1e4927ca58f04842769672a47f07c4370832522f146560ab8ecf83ea087a278c0a10a8615fc202942b09e257dc22d818d220203b49634e299da638a476047df87be0e32350c6a10fbd24be497834106763fca497ce6b066a397a138c27105063d52482ce2306763b02472cf371ce20cec7fd48df9a7210e481648258bbe1b023dfc17903f1131e2bb81e9104a16620fec22f01425a2cb47929f249e03440829691098e426c0ed965d032606044728ecf0746237c0fe87bf1179237e46f88fd11d60dcc9db48e591ca07f445a44c7ad2208bc927810501425a2cb4791952cea2414472892f116a066c91f938b099e250c2638932920b2414767c5c1048a09042d7824705d6198c3608ece920b0d841d1890511d64edc47e49058482090c3df95f912095a46117924f020a5a2c49c96912cea23e2b48c7bf12b15a3e1208243070e0aa2b45c81d2d155a3646083bd11515306a608238a25315ec2be8c2a912b14d444a41fd83d244a40fe568b814208bc93d968b01e208bc08b924ead1708bc94f523f83d214d42bb923ead13063c08b55bb8d6e56eab43c53525714fd6b2d8eb1a7ea052a745ceb11d1551ae2e68439011a51ac1ff567d96de2dac54f85772cf95a1684a9142ad0708ac0cf83c9044215b491840c583c6077c02f803f01893d7e7ec8f5f04f209dc13690411a7a3cecb40c0412cff178c12e567d90822d82b3dd305013e41641545679878a0fb295dc70525754f460cf822b27a1549e2a0818f2a4d59de353832caceb067ca0a5673833e45ac10f816b03ea47c2108c1f103360ef41084f7d8af203647be8d48a413160409592090e0d59c6029802902660222a56c5c90bea52b2aa1c5cd10220ffc3ed878eaa4b074c0534ec589ae54926becec51af91466aa182bc835714ec28c81ab0881014629f8050a25f185c433912eacdf18f415e566d9ff23cd419a900e9fef0c947fb566b8a6a166ab34c53d07061b3a2f5c5410afe17ac8ce566785ae594484f801b2a395996142947cacc702d4071566180c60a5c0564f219dfa3c8413c8ee29d1739fc741828f1d155166715833f1e4d3b167629459059a3742762c2d3059e) (ReplayFast.packedGroup 6 0xfdc0f590a7241d25fe4bc88d129e25ce4b9d897eae73134c267896912da4d844be92570d5e466a4bfd2a112fd5c4e1df91b8a9e324ac468971311e253c44b484d32e7225f42ba973cae7314d49b0897112d953c6b8988f129e20592b89c90b2e2625a4a7884f5113a0e145da89690a6a0fdc1fc897d0aea14fc22d807324ae436c3dc57139216134c5da897d2e26511a495c8d12e7222144bc83f7276225a426985352e7e204c495916116aa25fab9fd73b0b2924ae1fb93b112d2134cb9f88f1102a45344958bb512f924ae2ba892aae7f14d4999859aae735ce44bf88c9228a25e2b9cc97911a2135c29a973b2e7226244b4973d12fa165440990ad25e62ed4478573da88e20548a6892ba3fa24aab9cd73b07ee0fe444e973900e602044b486250a7e117ab9dc57711915ce644e88d109ae4a0cb83d377102d59b6371858f0b064cb2b26c1eb0aee475c06b9244a5b307c496c545987925c1a71ac367064a3fba102ce35040a0ce419e94589de7204caab4d959b2a3c0477982c31afd3c3e787966ca7870ef41df8900a5434a845aa513f845659e2793d307175526560f881eb115126462b6870692e34cccaab4955878a4f9a47bc53d2c9a5aaa468c99111ee25c4468882f103e1f54b558954926b150428348f7926a25542df8023213e23da4c9c1eb0aee44fa47bc369064a23dc4c995830d6e3c9c7f848f7a77a23dcafb89949e4f0da41fb8991276e264c2c085050a424f0c4cad739132938d61028e35066e0cec7935681854a5a02b9cd24111a15cde2b2852eae6b156c2fe4a9d8a662a7285ec62b0baa192c85e94829b2b365416682c71ed936566d382c11b29539e2b094e6ae67092c77e50af8a7a0dfc857477d8efa01d2b98c37d06fe291ab97c5f32cfd5cb62c091cf0a0a0fdc2e2572b8b021412b94c15f01fd5c9e005800d03f1283606e80d7141943e632f90f8ae4b1f2c3cf5723a05a12146ea572185f20fa2b8fc2a12a995c763169486ae3704d47094ccb826a332a6c8cda31af60b046c8571783320dd4a2191bd03155c562bb91638dc21c648b1818aae1f1abc9c856e38cca1a6a9cad4691ccd4a2e1e2806d8b22047c7329415251607dc291852d00da16c430382bd06194a2e08f8e65060e0c3c0fb928aa6c70914121811f078a0c1a976c2811ea94a66111822508c61584291809b284a058a8cfc3bf156542565609095156250540b9959b15651f061df87c0a12b2ac40c9938715651f063e08b549777087c2b5919e977304fc03a4bb793c62ee45604bb3825a4c425d7c26f1f7d2e5e2b584a294a7061c659469597761a545298b9706ce0664b874ba3a882205a3e0c7c127292afe0cc92c925324b124f0d6ad103d248e32192ec8d2b2eec49189e1157e2e8c0f58695176e2c7e84a965a8d2b2eec2bb8b1f176650ac0c08695105e2eea58fc92313c22eecb248815227a2afc5d78b1f2e260ccc9b1971502e54d8e0cf8bbb0aee150411583871746580c0ef4bafa6c6204a491cabf2e3a2c7c0cd8bbb12462ecc299971702e65c6cb2392b9102e0414406923d06660e1c9828baf2dc5248eb8b8173124613c491c571dae2e59d40b9571b845e5c5c0b9571986de1b4ab8bcabf177620bcb8ac81f0faa5aac5d15713902e5c46406923cae1f4dc455f570d833e047c10f47f78dc21fdab85c5232829597e2f9939e907b20f4b2f5095a12a4f029b4c58326d1474e0cd91d2ae131ed43b1523f86ce48fa67fcd1b1a1609b467f441d86ce1072b83c22d07d95c1605e9054adfb08bc1f756f18d860cb2b27c02f2c9d1976310865cadcf3d5c1428f4ca47f0f0c0cc923ea99f14dc926c199249948e627a9238a59b0f2491891830ada4b323bfc77f25e5523e11282230a5a15b49e953438a8216440cf93d12a4e55fc092532d803e008c0fc934289d313a499654578b66189a94bc3e324f947be08593e50e112ad62bd8ab49feb0ec47fa51d3864a47ba857c1e9032e474a752c58128ad3a862bd885e9d3f125c94b4e9b8bc24bda74cc1ad0056022a749c5f50c3652348574e7d832238762a085049acf09fc679408d811a0b1475b4cf38bea10e42e9948f1021023674e96e71d365c1474f85d3011a533c73e8643057e5bf46b382a1054633cc75096f12e0d359e752825721c20964004800d009601046b385a70b56178c70e8cf3090a3a8474c970904fe09a47495709a3362d9ab81c1ad14795bc6b818828adcf533c73e8643057e5ba4b738047273e3a9499385e32de15c16a678e7d250f013c15f9286ae071f6cb824e99867e427c74c46c98afe13e2046d4cf1cfa190c15f96e92dce011c12b82bf299e39f432196e92dce011c9cf8ea50ba25c0c679808d20b2178c2f78ea11d3e5c143f0882d2e0e1b22b82c02f08721002046c2bf299e39f432196e92dce011cb818cf31c3a023474f875f093a576a046c02b04d60afca678e7d0c865ba4b738047273e3a942e897050fc21f8c41687432e0e3a6c0d6808d08723a842f19326ae0f09ac14a82a31d263a842fa84390c355c1601582bf299e39f432196e92dce011c9cf8ea50ba2100421c8ea10bc6097ab81d4cf1cfa0afc02094cb1d424e7c752970105421b22b80c2bf2dff010412b54cf859e0b2474b549180c2071405347dd84e617d402c94908c931f743244deb82e2533a046c08b011a))))) (q (q (q (ReplayFast.packedGroup 6 0x44f422d81ff113e0604840478190ba20542bb883f0f021f9a41fd13d03d60fdc1fd84f312d208023f3c577102a44f490889308f0315dc40a913d24220fdc29a893f08b7453489e857703d61b6c6a4931d0dea1214661445983de15dc0f5853507a623441fb845908b6222c36d81b5102a44f48a68d4922861bd40c087e710ce221c27b8981090a330498e445b8aee53ec420888c88b307bc09783d311a211642bb853509ae165440a913d102642b41fb845b29ca4b643c0893f24ae3df48a186af0302142c28685210abe15fc4c793d311e91e062c082110a3a1e04afb89468f0325fc480445b914a163c22d88a309071604afb897e88b715dc29a8595102a453489e83f707f61b6c7be8d49113e1bd4068857f260511668a281ee888314fc108c58107ee004401181910a0d07be09783d307ee00441fd8019111e07bc2b885730aea084446788d910f253a4b1a94ed119602a41d18ddc83df04bc44783d311a207bc43c84d72506204c40b90ad25b222a41e2884111ba4d049188521041f157ca4b41ef911e0fdc0f788cb276222b41c2820f132a22a492388dd29f62364b4691c4841f13d429a83f707f2120ca0a820f0a4623741df84590c1e4982107c22d09ea0fdc1fd83f907924f549eb948f08b611640a7860f094a225426788ce83df07bc46e9461102642b4918856d1cca2654454968d20e507be26992a0825f0f4c468812f103a083c29a84411196134c0f788dd042254acb3a88a8842315cc2ba88cf26c223620f7c81d119614d41179683003216d4454968d03de041434283c729ee0c3c1c3826883df066c20d858704221e043bd81ef1e3d1106107812f07a6234441f84410aee14d440e88e91202261c97984d3260d23a62bb85350dc245cc47984d3278646e243dc6e12e2520feb41822f103a16fc011909f107e23a4192836927763aec75c92b311fd20fe2bb853525e64ef4856892d1026517a107c3d3025e59d447d93bd127904be1e9812f078a276a097c20f025e262c44488d111f604244b8883f1339083e09788d110f6110410783af1aa249f41de8ab49aa34f0c107c4d70a6a35442bb85951026083c47a8ab52cda50444804d51932a14d47f688a8956b12dc47a44418882276e1e9822b259a008c2e193e70ac24d0a43dc3d3025e221c4ed887b04564b34446914510f1276e43c8577040e491c4468971acda12da097c8d1025e276c29a897093b7235455a8888825f04bc2a183d31aa2276c43d4d51825e150c1e98d5111f6276e2c889db0ac248a4a7a4d51825e150c46883d30a6a555c40a913d2db222a42c889db0ac2483ca7a49dba14e246e1e493e689071b8436d88dd2bee2362097c47907a6234400f801909ee246c1158995025e120c454887b11e623ec26885391efa483c47f44838022007c23c80fb08ce0fdc92484d10212276c6a88e171026120c06c88cb1066235248dc47909ee4594468801f0032081c097891b249321e444485770a6a133c99d491b89a2246a8b2c8d107a64594907c8d107ee15042c08507030248a443d84d1241d48a61e98591033e57dcabf520f932a22a447d80d926fd4596a7a854122ca21ec47988ff11f6134429c8f7d115145962ad93d5214d26269d295989217157c3944441878a0f4e220890b11a214fc1e984ad0a6a16fc2e185b50b5a0dbc1d88989111e5aa49ba88d9119e5cb42b984cf2e1d26264c4881d115a21e426b91652b590f4e46a920f03d60fdc1fd88a106de0ec44c4881d121e222418a83d30f9e44f49e0898b0afe58d425b520f8a7e0fdc47b96ab03021f4497e850aa3e708a40cf920ea2ef08a40cf91f2931b1f3cb55486783d60fdc29f942b0a161abc949888b2782263230bc57d2286185c4339176a41f0f2c9ec51b384524f623acc1990eb1429e0cf957e9bbb020469c497f8dc64cb2220c90b0882232c25689848fcf0fdc44592570d5e4202220c8d112161f9c22048779f323f54162903a8fcf134c29989e10b3512b64f0882e888311044c587e709e64d844cc88d5095a0fdc2be83fb10ee25a6068857f094912b62be86db07ee0fec37a8643095921de0f591fe8ff713cc07a96948fcf262c29c890b11121f9cb5587cd0fa2458440684bf133a43243579193096d1f9e45080810fce4ddc3e847e7acba228225bc57f29e91106468890b10ee234423c84f70882183c44487fb099a119c98a866d11aa07ac2bd80d90d324f0432192ea8883222426684670a72106c4b4897f08821f9c9199161262a12dcab584bf0cda041447d899d07963504a63830e92ff133420d888908ce11e4008801f11aa03ec0f580d927821dac919943d1b5525a644484790022007c46a80fb01b2377243bc877121e5aac850923c90ef235443b918f11f521de46a826b12d208a445087fb099a119c43b841b07e24c5425b83830af607ac1d896ab033223dc3e687cf030606145ae913d06be080402c94a101aa562a4b4c4cd08ce106c3fd84b712d204142918193033e22841b796a323b626743e89441079615841114969899a119c20d84b7020a08941e587f713391feeb5687fa925713bc33296c8921725e4468897f110a135c495890b2e7625a48d9889c92d325fc442892b121623444bc853509ae5cec2ca88170fae48a44b4880d102a0fdc1fc854324764924307845909de25b446486af227a) (ReplayFast.packedGroup 6 0x58d248cc0a32089241eafd961c9203012c0c848f58076100a479c2ab03a60ab233fcec71d6e0a3433f94c719f119fe75b8ec704ea3a52204c4e30cfe11b484785830cc24da42548409080e4bfc3f4932091db15dc79348e989ba4fd2468c1e92ba104560cf945b0229232e29a8577265e165a44fcb9901ae227c4f848a5807a4bfa44fc0d101ba2f8c330876521765ba2446c03d0182537a445c2a32a9922262ed93fd0471221e024849f28522eb2440c5d520ad05f60be910c90eb0b3c1688d6490cf09dc13a8cfe813b0cec19f8f4480a315fcb114037806e0144135967907be13f43c682bd0b5216c431a863b013920fe79186df85a235ea13dc27b107e1b7c147828d1a1920fe13d8d0b1e9a0a447ab427b84f620fc13b82791a5520fe13d8d1b04fe3efa13dc27504fa09ec691481d907e2074790827504fa3c1241fc83f2dce0a041448f52907f3b8c770828f1dcd20761368273175d1e3612293ff09fa537400c812908c5193e2c183aa8c9318d408146299cba38da27ec2450016007c0638462849f096412b85a90447002c15e4051806e42ec1e293ff04460bf4063812d0252047cb3782bd29ba16c42dc86290c6a093c1d593ff213e0142214cd5d1ac20ce46ad421b944629ac9208a8080a349f437780270b220fb402b86c70b0215bc3838051043610a429784fd0d2e1a6c15182a709ee11e43c686491e8639e419d90048c93193c32488351a7e3cf43c387e78baa520a3c6c78d0c923a241678fb10676392a324c5d30c92100a3c6ce211d7e0cec7464737a48226a230bd5150d2d185626b93e8849f00dc11180c7057a18d42d885a9078a4ffc09494dd05fa02761f68697071e067c3138543013a0772111c3c5006e164411185610ada2514187403785be0b5c16e82bf1d2a0f149ff80370c2e093c1e7826d0c2a0cec1e293ff06563b0230bce1f1cfe0cec1a38ea9221a3ad201bceb7079e093c13680370c2b35547108611a1fe5aea127ce8706aa0cac740403784da00dc87f824e8b0f1a2cb6344d187961a2c09692fa898f1a2c0cf83cb025a5b1c1138529255112268c89648890700940d0909688bf4ffc1958ebc825f0c941de81f103360d9c42f854922f102a635b88b880fb13d4313407981522574054807d129e01e48d088c080fb01e405488d112ba01f444088c10212135c263407d8152257403c88d100fa08bc4608899025e254426991d7102a44f45298926825f065c29a83f7276213d44838385025e133c4a9936112c254a40c0942a825f15dc1fb83f92db6164a03ec0a912ba234403e895109ea04bcb0c8952825f20743f3407d8152257429a807911a2134c10385870b36319476b8c67102613cc4a984670ae623040f488030dae48c499689650b0239a203cc0790152257203cc4830b2202a42df85b500f201f40cf812f12a2150ca8b86c72d0601f2097c07d0a6a02a4468967527a20f14440810527ce23042b081e70aee165c4098815246644f4a7e8f1f12a6154c100812f01a2035c4b089192c7d01f605488d100fa22644a884d30332325c4408e65282a23042b085231746475a1f8c19910010656ac181910a1901f605488990a6a0fdc29f88c110ba205c40691bb09a101e629a80a911a20fdc1fc894f0c2e22641c1807900fa01cc0ca8597102e14fc22f860f226106562bb88c080fb23041c1853507ee15dc41787b9102e060440691bb0f1a14fca2595b880f325444a7889910ce134ca2e8817101a14d486488c109a62264a2e8535107e205c8dd83f70d5e01e42868181255d01e62bb84d328ba205429a843900f201f430a8611102e46ec406914d0fde204c919838310ea0fc42c0857f12c2254c8e886b1239a119ca7e84890e6e191405a81952535219e269929528b920fe269970728b91e060cf91b28c2f02a44a788c1105e205c4068535219202a435783f7124e1adc4b085811c39134683590db255d12d629691c6890702a4476445b86de0ee4afe44598a664c549198ef288830604b1343d38a6a4cfa0f7c1810d5e185a097c57d07ee0fec89e914d0402248c37a40a9825e07bc45088d507a60fdc00883fb003e006422c88890882262c22d80f9090626642c19635074602a44c28081114223540088023032224f40c38cee8907116c068888911420fec6a4876f125646ec947898488b7222445083f700220fec00c857f094a58fc277866501522614490808101ae3382220c1ef08b2222446a812f11422344008801f08f2036426880fb08b6120c22089988907134406c857b08ce07ac2c386db1a9246243b5876f0c8612d440191bb0cda145c34b95030c4a243a22dc8891142004400c80a909ee26140408cda88b307bc46a812f11420f4c46884591332116c47d90af1279116e0f589990afa1b6c2c383f7045a120c22d899d255621b489e914d107e352437a898b090a119c62f87e488b708b41fb85bf0b5a116a241c22d07ee16fc2d683bf133a116e9ea93d729e511661e9812f03de116447d970b042111660f783d3025e2284241899d243223520f7c12f07a623440f7845908b61e04241c58f09051e069b087810aee45144c784cf29ca251a3c0c535113e53ec45286e103d64c746328c31045a1604448932d22e61b8c452445b8f02116c45147e78022008c0c8942a88b715dc0f5853507ee495c0da86af102a)) (q (ReplayFast.packedGroup 6 0x265a75fc1e912ba2564375855f03fe1dac8569285075e265e3428ebe8977265c107c4470e3e083c52b856d12362c8c5e381e906d70dac417420f8e3e15b45e3885d1026205c9198f6b0792083c29085230a7e4f5c3938227178208b43368683020a279425d8bc49ed71c7c5e3885d102e204c856855f164607a4a2293410a42525a75cc4212d791c7e223871f15862b6c461c5350d6e57ac992471f91862b3438f9171088d230e38f9153088d1c7e2b688c30e3e246c2238a8d27762a5a38fc71f088e286c9dd8a24918702e438f8a1f0dc61ba42af88c3065e3bca461c0b9158a2b4c37183a722f51dfe1b38eb88e3f1c7c3bf8acc8e3f1dfc0d484470dd2157c4618f6b15b61adc1bf8fb1065a0c9438f4fb18dd21b8c36085e50bbe4f2a7bed0d52d213dae3bf8447152e454c56d4f57aa8a40fa5f3d01907ca409a461c77f01722b9a3bfc4470172230c2238997158615d42af819906ea2f9c546877f045a06d44d88817100e525c29f8ac697cf07c4af9477f86ea06640d486e90dc615b42af83c90efe08843578523222e06049024997888e1adcae0477f8ada157c11093ff0a463f1a38fc3c91fe23fe41f293ff27ae3f1a223c6e30e3e1dfc4cb8add144e2c049de8a9901722ba42b68e65137e111c29f8c9715e5111e371877f17ce235c46c855f0d0a4d045ed84469e434ef454c4be78dc61dfc05c83c715d1265e371877f01722ba42b6891b15322b74790871e8eff15b43bf89971236265c1e5871f01721b8c5fc8997064a1ba419683a70efe067c2b6855f04423bcc1b481c91fd5265e4cb8be70e3d3c8636b915097cf1b8c36b8be6932f02e4371899716860f1c7904f5386d23fca790c6e3132e23fc47e877f0d0a1bac2af85411d7f507c5edc2090d2e17842ef8504932f1dfc9be86e90dc6157c4cb4b5f8cbe1a5a4cbccb303023bca3bfcbdb132e1dfc38f83670dc615dc0c3885d16be20540cb913d24222cea5edc9970e3e1dfc3718bdb1819265e3bf871f01721b8c4cb83a70dc62fe4374832d06ce3afa4cbc77f0e3e1a14b6083c90dc630344cb8999030e1bac2b4855f0e4e507c290820914d61d8c89e921100ea25fc068840f09551dfe342871f01721b8c53b8a830aee1dfc40a86e303162a0a3bfc6e314de1dfc51b83c9150615dc0f586e90abe44f40ff8181222e1484393477f8dc629bc36b83bd0efe45a2771d4011fe53af61a08f1097cf30348a88b4e97c315b47324bdb825e2d3a3f2c37f28851c7e05c86e3159e2f543f28ee3165e3c8437189ef0ada4f9c5318beb0aee1ba42af81990e3e0dd475e880723762f6c40b905f25062f8426b84e317cd3af69478a6b1d7a2f6a38fc71f26813c8637180b917aa15b47718e65165d3b8e3718bc9159e0f4c5f54ebd830214fc88b47e58dc602e41e38bd4841715dc41940b98dc63af405c8acf04160f2c8c78b2e84171b8c75e80b917920f3c1d3820a869f063c0c6931281731b8c1e783a71d7a02e42af8f210fca1ba41968ffb0ada1b5c8c183cb0a4249fc813834f23da40443578ee28fcb2f1c1e5820b8762409a05ccebd1e9a3d5c3f28ebd0dc60f3c1d380b915860dbc7a940b98dd20cb47fd8cb9196e1b5c05c81e90afa44dc105866706a21de47ae913d05fe5c6c10047e59d7a1bce5468f4d23ba2cb21b5c6f3102902e60f4857d226e082c333912d06d61de489e914d0fca080437a80b908f600c416894729eaf1b8c1e783a7204d3c8637183cf074e0dbc7904f5387622c1c81383cb15193d361d883b716451bce2a086f29e4f0cdc7384f05864a2dca75ecf050dc60f3c1d386e90abe0de48088ebd0392075c88b4f21871a404278fd1f103b93c1637195b69deb1adc8fd8861101a4b82779c541222d3b9e90b88e49dc707242844ee186063d72379c57d0dae157c89e914d03fe18e43794ebf871a3ae275ec6e306c60f3c1d39011079e0e3275dc7c30f991dfe3bf87c89d730c947f54e898db607acaeb839c9d0f04fc0744e6fa1620c6a734c1351929398612d800b2ae9397631584850c99392e56083c3151538b613c94989c43016411d90dd0e56168ca4f4e17826a51c26f5c2ab103a0cca6efc5a1056d37761b680869b23010415095249b031f8441b882d28de186a6bad61f0c353596151967e9ac3173c13985f50c352ec621c8bb09ab704fc18d4d5580a604e40444d518bee5284b0286749a5708a40b44d238f261d440874d1b9f9e36941658f6a9a1b343416682d105863bd2686cd0d1b020b046cd4d0d858a0b3c6ba4d0b8686400a67fcc07183d33be6778ddb209212048254cef99de413c23f8de499df11f42428dde99b73984a298e2d068639ba661d3bb1839330601481410111319e219888898bf364462f8efd05863bba62fc2cd058e3da2618d6f523b12ec60179542975f00bca3546a1867e1a825d1c4dd1ef92e6e29a8b9a911300ec4444ab5805252e2535c53d255d28ee2b9934c93b70254b1549958ba65a624c7c2cd2cc908f6165823c91eb176c47a4987858a52ba4c2c33f1bd5260e0a996ce815f0a9c057498180825982412c6a3104925fe2bb912892e31bbca91496980825c7a4b2c2df2bd9254e17393f68c7f033431f4951930601e236ac5390da925162bf9614927f15045d849318afe576a496c5392309248e0cd8a3a847b18b411e49218b06) (q (ReplayFast.packedGroup 6 0x410c5ed82d1059e16a46ec93271e753ce616682d11e713ebe0fd89f507c20efc7d78be6a10307c48db92f29f5f27d40fd83bf1f5e411a82ccba71519411e1ba8a1b04562b349c58a8c9ffb178c82c4faf87c2411c5f383391ffd3c0620d82bc93eb2b0c1b489f507c22f9a4fac3a3156607ec1f283c3151e08ac1168a1d13662b6c7e28f010cc227d407f8dc69e032acc5618c97204237b456a82d126ea371c1288f9a9d7b392419b8fae9c5f38bc7fe8f0118ea3ce41688ebd1bae42ec060905b0add3ff619a8faf059e3ff282dd123045a1efa80ac37b1c553e6e81082cf1e513c461608f9a9d7b0b14a044e578bda4c9a71acfbb202a0b3c78e4e2f9c5e3af472b4e2f866a0cdc7174deda1563e2c16082c505863ca481093971b8d236e14c89de83f72f841f283e107462b0456f81fb11b637b471a8a289c7f0b0416291e105860e5490d4e3595a20c9471f836723c23de26f6cbe115a22b7c1158c3fa77a2a6a46dd0fd17c20f941d18ac115a242040fd8c3f1bda237446d85810a1a14242a0853f14520dfc62f956125ee125c383869b0d3e17ec3f44c3f87461e5a0fdc3a303f630ce196832b0b72006c15e41fba1022f845688adf07ca0f841d18c33187e07ecb3782bd243e3c445688adf1582416c12883251c7e38d416884291b6a0d146dc41fb95a22b7c00590a704be178c19281faa14f3c44568455b8ab615943834c3f98660e8c5f08ad115be0f941f095750016554c7884c33874642ec8408be115a22b041f28249040a216416682cf203e44644b29575018e106c11781c7257627046198139187d407e6858fef067a407a840cbe115a22b7c1d18ac107ca0f843809081214e0b3cb3b8e34a14f2b4456f83e507c259dc71f506d9ed20d0471c82c91c993da68368f68a1030e8c1f083e517c21c045688adf158259dc1b483251c6a38fc78882d1273e011c6da4e3f864a3ebc8408fac9c6b0c947fe8e351c7d3c461928f0d1e2242061b38e3f877a28a41158a9a9c4b38fc71c82cf1c4941ce33090498d0e4d2a682ce5121560d041a28f0b21723fa23bec37f030e14f43be4cdf99be0b3c1688ccc99bf34141668cdea08b051409c8e029baf375c1678d7ea007394c16782cd1bc93fc620d9657277d3fb689c966a9f9f065c29b88ec9f87006ca1b4fbf8b0658c27dac53526490daeb588f3b06d60d0c1a09047066239d27d8d3ff065638a275dc22f0132076a3c8c5d10f212db61b491ca930b1bbc5b64735876245a475d90748e670efc8b74007a8160dd49648183258a014c00387350e661e4c1aec98510220d727b5c5f525352db65b68f459e8a2daa5b6cb6d11862dd49de8b1296db2c245b6917116c13d165c4955d16211db62bf876c9e1308bc04f967b0552178c1574f078aee4442758c5772ba2574c75881e7020a4a72782c1e103b6067c11a44758afa11d26d7cd0d1e0e3dcc1638dae9d7f36ec78c82c71f01395619a83391e89340e7828b6a97c30f8493e4bdba0fa55da5afd05d2241216642c8b5f1f6a0cd47844b5f86860ce477d48599f863bf419e8fac876707c41d98858963b15f495349e987ca3ada4cbc5d3006a0ffa47dc5cf0516415a47cc27f0c151ed62c184a88c1700a430547b18afe4832172c5e905ca41623b3c2c50272261c3d8831a8e3f3c4c69c46e98ad2157ca3144db9d6e0f847ea444797ce3b4a1fac39513d10daeb588f3b066a3ffa1a5c1eb0afa47fc94941958486091418440b9817206548c1852109a201e41b583f4841f450c3b3876e832b136c1b5871f041e111c37486e3032a0d2c5af812f16be061c1968325083a395458e841b0d6e59bc7fc86c12a6a1794778434ba792265c1ba9010832b02e426d836b0abe1b8c0ca834b0dd74f24a9c434b86d6083c38f834b088d136e1b5820f0e3e111c371855f0756065447d834b96be04bc0c381eb0dd61b5c192841d03320d9c47c86b7069645e43da83af10965404342860f09b52d7e8a993bb146923ee2af86e306d60654223820f11f6265e516917114c10656011801107ee065247dc36b279202e447d852126f20f849a048fb86d602e41fac6e30abe0fd44cb4767a37629aa2a8c03b2545153600492e689b72d7ca0f436b888e1c7c10784db03d60daa26dc55f0172136c49e89390dd60f1c3429341283e13a62908bda89b702e426d856d123623e447d8541132d136e2239153041d12ee79483371e31106e00592d081731b8c1d3871f088e02e436b84bb09d214c429f84db0a9a29645e9841b179a16144098817196e20348dd8abe8a9b061c9098a7489b702e4223871f041e12ec0f5857d09b513a625d86e30172111c38f820f03d615f4374855f222e060426dc1ff227a205420d871f088e15f410781eb03fe1dbc8dd80b90d6e495c5358a748977157c37186e90172111c38f820f074e0cb40f5857d1de606040ff913d102a45ec20dc1b517a5083e22380b90dae083c5df921317ed083e25d84470e3e083c75f853d215e2ce45f08d031d7e42bc0c38b39079215a44fb841b0d0613a497d872717fa0414294808114d64cf43b38c030eaa136a20dcebf030e0dfc4fb85691812106c5fe8a6b0ec644f403a807b01b224ac601441b8aa2153429e8081083606c41f887609d7f29b42be856d1236157c59c86e90dc6150477981811d7d265e375855f078e) (ReplayFast.packedGroup 6 0x16040c68a470a9e2a04207884e8a9f08b45c5854f162905360a581b903f62f841d190db029a08bc1168191008a1d544eb8a4717163e7458a454f832e153a4ebc3e50d1230d41be858107ca092c16890eb1e45053686d814b037207ec5f083e507460534068840f1066278c506824b05a2198466f828d1e4520ce09f8d07050234b2207c9d701ae0cca0a6d0db0302052c0dc81fb03d62f841f28075227a2054207868913ae05344198b86909f35ec62290eb059e370a419c181171614d426e884e829b06e45f083e5029606040fd8075227a205420790db0d120e8c0a646898d1235ec1418cd48d130a041468ccc881f06e40fd8be107ca0e8c07f80450c9e03e40c8801d003e15040e381bb029a30d498786fb0a0a103c3f484098c1217f440e414d93ae2e2c2bb8833149a2e0a0a5c1b903f62f841f283a30296102432786890efa251c4eb80d7029a2a045b38181008a01d40c8876b045642b49798b1496cf2d9484f910d0d5655843834b6596ca2d9c723833b1f592d9e1a083351c892d9677e8e591c4d2a0600d800d01f1251e1f283a30efa0f944a1c24b06ca3bf23bec3331e1642ac7e28d05066242ba344c22f045a1a243aac75516411a263be8773148e2e2c0cb97310a9d1026204822f0d1208b4590877d94722c541bd97328d13102411786890eaa03743b9877d148d1dce12597311df91d565de8a550666065c93a468995022e1c61681972dbd102607f814d141a2eda0a6cd771b460cd41a183411b4236c41988d58829706e40fd81eb17c20f941d18b9916de0e7c5988409045e2fb44f8857701ae08043b8913d0eaa20541058bdd029603fc5f18d771b461374143814c82971a240a584d720e62fa2344c1050212423c5f4440983722f840fd83a317320e7c5988bed26662174532439f9286251c115822d14ca27c45f6964d0996135c26e84df17d22f8c2048bdc849b0f8463a83a31afe36548538f3883730f840dc83bf1e7506e61cf83e5074606e45588333172a45cc58b822b149214dc42e8817070a2034af28fc483730e7c1f0824d0e0a1c043b981b9153e1a2458483c116ca0b0464887c896cb4464380870507c232243e4cb5f2ac106e6126877322321bf438283e507461f2414082c1050632140dc8d128f9309343b98f9b050e326437e870507c20e8c1df81b91a3d1dce12686fd0e0a0f941d187730f92317c14089f59eee0b1c6d947c98f92273e64c89408f930a041668c4512811dce1cf86e107c22a7c3448b090782365415990808d1308ac1168a3d139e2dacb2684dd0cc22d9a126c39f07ca0e8c344877307823e1412687c9153e2c24115822d147a273c5b5964d0996137426b8b6716d2193c93947c985023f941698db2849b0f941cf86890ee63e141e083a30f9227d4143824d16ca056c6924b658ee60e8c37780ff08f2487c37286e722363e7c5b280f90036427c2a283951eed2d960068045007a012484f8d1919da1a8469049f5953e2c24115822d147a03fc4e78b6b2c9a487c26b84df0ad22da4a878b648f930a0454f8b09045608b451e80ff139e2dacb26904909ae2da23b9c3e507c20e8c71a8773243e1f2472980ff045e056c8d189f5059e0a0469d97031ce527d668f8e49050e5c0a3e4cf3905a63f5a3b9c3e107461b9c3b982cd197a375c060966e8ee73f5c16982c91ca6446c7b64689873e2f841f083a30e061bec3b98689064627d41df87c91c5e3d4414082871fae347c1698e530373056c0dc4f51961245cc5b54f11882a15041184e539bae369a717c22b045a59f4140826f050e3f5c7a88d1f05a6018c053803d1b4d331e9bd82008d1359dc3444cbd859e3c423e4ccbd059e32421cfc6e120da06047ab8cc70e020cc44fa8e2f0ee60cd42a282b3073d1dce1f28f84873f07ac1cf87c90ee601d416682d31f6538be8368cc706621c0437d87031eae0f941f083a31c5e394c63e8f1920ba0fd482d95769c5f38bc71a4cc7998e3c2c2c08cc720da3d5c7cd91170e0e1b94373832f203e0ce478a854505a2446c6bc501f9e2e446c6c14cc7a0da3d5c7cd8343198e407a891c0c12241407e80f858122461c1a80fc3e50dca407c19782cf10b1448e1d186fd12822d7c9d1511798fa1bf47ab906d074625045af91119b0a3c2c1618ef896bf1bf41d18b5e9e4b3bf47918f250dbd43ae37e90eaa03f1b9437e832f203d43ae1f283a31282317c5afd0eb16be416c8854f9b87ca0e8c7948fc5195e0b047cd8f8b214f1c1437e89409eaf41b41f283a30666429c8888f571e523f1419e82831fe634b40bd90daa22339548578f0b1e320a340bd8d0721b7071c858c03f032142be1a182811fd1429e8368331248227d2836c3e1077e39d65f38e7506823cea823cd571ca60d047cd8da2a0870df4199501785660b048364f859f363f12792cefd1e4a3c8c1628f84907f20fc77e4faf85a23c8a73dce7b1e3b3c741a183451c6d3e169c78eee9e3b39ac1a38f289d7b160c07f4e6386f63ca265fc9f50656003400d83a318661e5c87e967703f60f941f08cbf15622b0c1df90471f0a3eea65fc369197e0efc1e18ab3151e317c11680f8997f405c73183471e3927d60fd89f5077e3ebc38086fb0e0607ec4fa83e107462f9c7ff8cbf208e38bc9d08ebc9fff2ac41928ffe997f3ebc38086fb0e060f841d188b3197e)))) (q (q (ReplayFast.packedGroup 6 0x4a241b4818b1fe6406c5f3881706ae0d54406935b1eb21b3c3698a69139e1abc21c8d4687eb27d429f854107ea295c5e08bc726d606642bb892f1646201c11689e487eb1e5c4f186e103d60efc8a28a6117b206641ba83f521020e7459687c7045a46ec29d89ec93eb1604944965f2e55278e4f18b8d228a2e524f1d24117420da49c58be71fe62c641ab822b26b6292a4ecc5810a1927461618e451c9e0ce472349cf80820a5c12b4947928e38f47c4833f1ef1251e4a38e41066e3dfa4a3c345067238ea4a1cf751b3a0b447d34897868a371a427c84f05860b2c726484f9ab20b146af43f59f760b141618dbe858f15dc663424d8aee449c100414b97c20e8c0a5824d171a2e645588b9522e62c5c115914914910936163884f049a03440a58be107c232fc1fa8bcb073e07ac59892f30ef244f41008549112e4202126c24d059a250a1faccbf07ea07ac42783e10dc222cc15996530739250e42783e1074636547298c49214d0fd61fa814b125f0dd452b822b178e4e2c591484f97c2052c65f877307ea0efc1e18b2304564492419c2c1058a3d0a3e4c2c1059a367a3bbc9f51e150b1e41987770e021c1464c8f0b1eee0b1c3e48db290671ddc37e87050746273a3dccdaf0f720b4c9d347b99aee0b246c747778eee3c2c7bb877d85923f923bbc3a307ea30cc1f091aa86e33e1c1b8477397960e7c9d543f582962f841f083a31f362f9c5c683bf1731052e0a590fd02960f94b3b8e7a86e33bbc1628f22829b38941628e328297052c1b8814d07ca0f8425d83f50a8a328475f870516bd052e1b8814d029609ac1f283e107460f3c37790ab07ea3c647718f810686401c38087770c5a175487243f587ea3cec1fa833517cd1a263448773188512ee49784bb1c6d1dde810833520091dce3b982cf193a0cd46544773991a0cd46454689a9a61a2463c82d118d91a2619a82d3193919de102841b0b0255d4b3787068a9f1b94940966e897330cc920840f96420c9433b4371829a0f941d18c3303f70c947a941b9878242020a6ccbf029a06e40fd8371081e08bc9be8cb300ea035c4e2440f837207ec1b88577029a062c7cd881506fe44f46598a2e86f729c459e8cb3230e49421b8c1fb0aee06e40a683e5074606040c38371045e28bc0f4818b1f3639ec68288150e02400c89e919686e306040dc814d0b020f941d182310a82142437d870106e23e6c8018d0486e306042848a81082a509488680f916ca51a406082c5059e31aa0fdc14d0b020f941d181fb0302061c536822f0a8227dc03d85090a0e1bec3809047150203fc20a910d2856125c2c68bfd1c62135460441fb83722f841d181fb181e29b459c822f00f6153c03a41fb86fe3e6c0a641b9829a08ac0dc81fb14d906e61f2822d029a0e8c0dc837103023e6c73d8341066e361478c8a8122190dc62bb937b00e906e6115822d029a035c0fd89a6829b0f941d18ba10aee0534115822d149627640c3885d0a6e20541bf913d1f8a2ee43dc414d87462e8458c8be1174a0534659818107c20f0c73a414da4961daa0a5cbe10746052c0a68aa106662d845bb81b9147e07ee1b38f9a837308ac1178b7316160dc44e8414d82960e8c0a681b9171a2b0c0fd822b045e2f1c59189e506e315dc0f4877683f7052c0dc8a5707462e341b88f9a83730f941d181b912861df20dcc37d07460f840a5814d06f608b40dc840f1f3607ea207c2810506092c5598a4b17422c640f484b886f706e40a583e507460dec140826d0506092c5598a4b030e3d646968e6b00c6501a1bdc3e507460dec7318a4a86f70c444d3837b1f3506e60a6814b07ca0f841d1822b045e251c0dc840f03f60c444d989c513ee07a42bb93728a9f4d7c3b5440f850209b41418dc71eb234b407f8063007a293405541b9928e08bc115814d02960f841d181b9059a0a0458c83c317cd06e61f083a3037207ee58c83c31e7506e61d18b9f01a21984801414d82962f841d18bcb174a053411789fb0622251a0a6cbe102962f2c1d18ba504960f943b9868906220df44fd85810a9e31c4875414b97c20f941d181b903f607ac0a5814d17322dbc1cf8311166227c41178a6517da15dc1c2840f030220cc10095e305a20b344278be29067160429b81970ed61dbc89e90ad2376205496181b723ae041403982830996059c2a786df8e025582207c1971966461ca21414d829606e40fd8be107ca0e8c0a686df1066291c0c3840f045a2e2c9a88b14881f291c0c38333081e0d9c7158d5d059e03fc3308e66906707ac115822f17162c5420785772672080236fc14d029620cc4f1824b045e08ac1f283a30b021504284837d0df61c046388f231e221b7a4f1c833045605340dc8be107c20e8c59083bd1ce9275e2fe8626906705340a581b903f62f841f283a30d122ef452a8f1d0aee54da344c1fb17c20f941d1831104961a244d4858106fa31c42a787010dfa55844a08c5e8d13061c80a454f9e463c94168866d1af6057c34d414d829606e40fd8be107ca0f841d1814d003605ec0bc854f06fa28342c08689045a1d541258e3f18e243bc777468987460f945f081b9029605342a780151502501c34489d71066278a506c22f038e2a04344883313c6092c1688a0d109f1984791454f829a06e45f0818d2e620e8c199814d029606e40fd8be107ca) (q (ReplayFast.packedGroup 6 0x160459087070d7a04ac0428c9d217615dc29b824529f631ac34d84cb0b2a205489e8ca903ce07fc0c08187192208845234ca98b0201ecb074ca58016032c20d95652c012c860428c9d00f6160485d856d0dc61b9cb3786fb1cca446c20d87652a5a0fd45904c9d8b02539c384870d2a8e399435f966f0016030412f8d7d1643291c58ccb2124822c62648c07b010a00dc179851a96cf16545b388169737030415e40858746198ca738e65010a0e8c12294fb17360ebc1f586630e120e3c38586bf19220a8c5ad4c918746198c38486bf0e164eb40af869b175709146354b9b810a0d841d186630e121abc122870b0d7e4f24228860f16b731ac34b44ebab9a2a3a228c4eb173614dc0cc8b5b08a12e6e29a8b9b193a29c2275c4eb0ef72eac53644eb833214f45ad8adb0ef62ce2042c3a30cc61c2435794e7297a0acc12283e907de0ebc11694fb05f60aec34d86970996057c27984f509da183c9aa93ad00f218fc2c0870b0ade171436b861f2e5e14c404284eb14da29845d5d3bd146913ae0cc84eb21022d6c596477b83322eac3bd8b67901a5402275cb73178e2b6c59c836528350216648808508a354044248451215a2b7c9e28b3c810b0664a808b5b08a213ac5b38bdd010a3c1a648cc91193b1b2c4248451215a4bcc51c4c9194ae29c42289330991b1b848404b5b96b64cc2645c69b0bf61a7a644c15f2b9617ec34d470b8b021b9435e870a990b3d241608f4e8f730fe43dc807898f3106c00d800b0b023f1c4ec853f175931d68d195609223091c773891098db11443674c6b8d0e01e48674c578d3a05641874c49803a536a622c4ed2109310e7e98dd305863e5a61ac61f0fd13006600827904ee3372600cccf0522362a5f3ccd31b1209fc6d64be182ce0bf434d4bb9858637525dbc569084a1fa25c3cd1b170e2edc1618dd0976f3e545c3c2d1058a364a506d397141a554a5bbc01b001a04025b7ce25202e05360a68e2696d31c0428e44eb96de28f45b584eb16112d9e50d8a8d09d62b425afd5af06652c5619e833f1c6d2c2e1998eb71d2a293413c89df1db12936b0b8eb6948f2e545cc8ab1171a45cc58b4a3fa1c2095c506c04102c5278e7bb82cf1f51273e77c88331e1518564e7911b271e446430a49cf935205a444f84f5001655d415e867b0c2d26a606382fd2aea185415e489f82d2058c27a80ad0026018c15e867b061d1ee627684c28a37047ca0a936300da148c108929886e30d84ab88187058d0936a7d83ed2cf20ebc1268adb167229b40c38367058f14f49ef424d849a2a145a8812f160509369208a97247e2892124c3710f71088603d824d049224cc0f5851b04420e8c44f8a2d165a15dc9bd8b2d0aee578c1008b2901a20b1a44fc07b049a092449981eb0a3608841d1889f14c2273c4d4876b2bc601d45ef818109e6198416380f30d3624c49c7851c935342b44d449cf81a203741638bde913f09244999173113d0b1e27993190cc257bc4ef83f4849b0924499851b113e088403d83a3139e09344e1917313d909360f580d7049a0b1c596424d81ae07ac37083c1049a07ac4d48779227a43d4af1839d17be0acc330854113ea14724e7ca2d22e629824d4d2f3165924ce44f82490442416244fd4fb0442092403d83a316622b440f88bed0aee4bcc3bc889f248524be28e80c107e921f606094dc90eb3eb478682cf1fdd118e09284628f733da477e47738a8227d23b1c2572bfe3aea29dd0dd29651476046853b0a3a3aca28dc1a92792146a3b0c03d0201185634d869709ea545229dc08d1d4514761608e8c8a3701ec9bc41b98dc206e2216cc8f16dd103e1d189f50a3a1bec9cf97270add0fd61fa88751d1a0b346b843f59cfe582c6b44221878a088403d93c907d90e7e090954a86f701ec61843579a1a1ee2110c3c5033e092403d8225044222d449c9415025a21f430a8932844301ecafb819f044215849ff934284930e8c03d824916462f1cafb8bcb15860d5c52b819f0aee062c4098815102e458489e880d073e08041bd80d700ae0f7c03689e4873f079c2ab96b527cd0dee0ff82010302035c0ef81db13ca150c04f8bc1247a2d821abcac3074601ec1248b23178e15dcafb8bcb0b1214dc1ab8bc30c9e062c4098815102e458489e880d23760dec0ff818128562f0440d8b6100ae0dd462b8abe86f7079c2ab8719075e4e14a4b435784922c8c5e38ac306ae27942bb818b102a44f4af181e71cc90d5e56180dd074601ec5e3857720be137440a913d0fde578c03a81e70aaa0604830848b07fa02342c0850d0a0e42ec37d956484932b0c0f483a304921de4856913d1026578c5e1864f178e15dc6598201030203441ab942b17810d5e29985950996134c9038bc4869311b4212424983d2423494287bd1795052e0a583bf07862c620a5c40f174901ee65f83a302964a241248be107ca0f844fa85310a8214fc03d834917da29945ee8bcb17320dd42c28199073e1dcc5988ca520264bcc7e7877b085a146a1a4c34914e2303c6008367030e06642bb837b100e08b44fd4349864a0d5c5428367030e4d24b84834886af07ac20e857714aa29ec9de8a39045a26a406b9245041501ee1d1814b13ea14fc2a08531197e0f941f083f524820d5c536818726921d843b190ad227a423403a8b39045a01ea1abc5770f2e) (ReplayFast.packedGroup 6 0x535a13dc69309da01e40428b8704f60fbc1b882a3071d0dc61f793550b021c341c78911186909ee3498085170e13b403c9355045a05842c0870d2a8e291c05889111faa1fa430f8601071e0ccc82188671eb102c61208c3504b102b61fc83fb00f213b497840858b02021405880ad071e093413d83e305f20bec499876102c509ee0568085016209141f5827b2aea007c3b2427b8e16160412287090e1a1afc373966f1756007c28c86970c021712126c0c1223259bc3864223aae22ce41df8b50815b021405894fb015a11a41f483af078a0acc6198223049a29b456d8c031d422ce2126c77f0ef5088e5968bed191a2f1a058c0ad010a01ec058824d036308845ca40b18b0202b404282b30362047c06382fd2aea0af434b91cf0c1e1abc9e4822314da02c451a4223a7920f7c93e8361015a088c13d957108a1088e1ef927d06e106c61ef81b10e021af435f8bab071e1a5c14e830e83630f7c93e836100f61604056808508d20acc8e7911b20fa0af40b18e65003631e420780731f8e1c1c02b85310dae06c4111837195b60dc459c4223844609ee54b913516a1088e0cb81f12ae20e7448f87c6836329b48a88a34815b021423481b109d6088c03d8c3304f616048e794fb223641f415e8e650026002c00d80c7083631e47e381632a5a14fc28d80ad07be12e402b451b8cee088443d440f80160304063889e84f7021411190bb00f611a438086fb0e06294c27a827b0c76103a13dc085044601ec3808a5309ea1c0c37d90bb08d209ec2d8840f994a0af213dc223010a01ec38190bb04f62834b3c840e84f7088c04286fb00f61c0452984f50d2e53ec12284ed00f24824a8a84eb036209ec1ef8057053a146c187815309730fd425c8a4a84f7088c04287030df611a485d807b0e02294c27a8ca5186606c41f6967905e60aa44468ca907ea1efc43d42238b02088c386911904f521ee25d8a488ecb196c1c7870b0f6631ac30f826718ad09ee111870d010a11a485d957504f613d4652427b810a1c34aba80130036007c0058245263e09eca248c9c84f71c340568c9d0d02187434e4223810a091437286e72cde004c005801b003e030411187b304f61a4c934861f015a4c7a13dc22312660214122966f0dca196c5d5801f0f661be42b68e650026006c0d3909f0182002c37386e30aca13ac0d8869d099605843b283e305e60abc13d824f1e1e28f23b2c5770a32099c304825b0a62165440990ad0eca4bcc8468a708ecb51445154223810a59bc060801f0ada399437386e50dc606c438482230d2e1afc5d54223844635f452a938b14551d86153869689d713ac49981b129f628a411685b9a7162852275c08508d213ac0d884f5144214cc26594fb1452288c2b9887b143913ae04284690d360bf4275816902d615c6060876089d701ec65e446989e6198485d869b278e1d920d8c08508d206c43578661164106c623494fb0cc232440d8822d09d62a549c58afc89d715ccb704469992213ac0d88537010a1c243578cbd099613cc276815f08d201e46be8cbf0d2e183c2dc82230dce1c342b88b6684471c242f682450b8a187c111825a8b7316e4111939e997f1c242f6870b175532f604282450d361a7c645863b05fa4d549e38167299635f44588cb38e161712648c4eb036202141f5893319220bec34d4c919922030415e86e70b021c32648c4f309961c2435783ef08d235f48f782a312d21a5c17e816288d314dc55c92f908d124ce04286610ca6446415e80c7019a05a427a858118f21be465244eb810a01ec64884eb223255d434980c702d118561fa8b0a89d73244042807b14a61a444998a0d07be49f40d88c330c2a0a7428d830f02a613aa648c07b048a324438086fb14a61a5c276863b0d0201e49044c91a63224cc50683df24fa02140d88c3300f616048e7911b20fa0af47328c7909d70fd42758e4b1ffd28361ef8085217601ec12782a30a364c642c0840f239e3c04a96493380f602141f682f912660bec506869b0d2e13cca65825102c524ce04281b10eaa0d9c042807b03621d5461986770e02294c27989331d5632447919395059a468c6e14c91810a01ec0d88755186624cc1678e8292672acc1b392b08eab24cc55841b1810a1d5433081b10c922c8663c9574836302143aa86530cb6091488c9575003e031c64881b102d20f8c3858b20836332441b080850eaa55d400580130aee14dc26584f50b2a205c8dd8cb300e602b40d8818700ad32ce3aa868f09ea32440429575018e4464329865b0cc2058c1f185192aea007c85d8245071e099c2c08c7928763292648c755010a55d400591190cb60fa41f782f319221a4c0b0827b055e0ccc12d945099231d5404283e905f655d400980c7003e002c88c81670d3a194c1228c91015a187c64ec70b0f653246385926896431714635830f0c021a72529c69b05fa4e3c0b447559642081c04282450b02294c384870d0e16551c35f966f18d6002c00f80c10d361a5c9cf87e9099635f430f8fcf148e0f0c3aa4a53810a160485d8b21032e081c2bb807b1866294c37186e72cde1bec88d80c708361d940b481632a5a132c03983f50b26291c1b084ba94a701ec2c090bb040e15dc29b82450e0e04ac35e840f29f631ac654869b019607e426584f3001a1654080881507ea44f45298a469643))) (q (ReplayFast.packedGroup 6 0x926124833716dd13e678b8b150a8913aea76802116ee1fa491140c9865a0cac372801b001a488c08040b1807601ec04283cf02624a243cb80b101924f944ef8257021628fcaff80410d2e0c0c5858221047a05dc4a182af04e63d9c19f8e38855f30046c7423d909e08f415782c519a636246d48dad17ce33ca157cde3067e36da11ec2c305963ecc19f8fe2819302c401d8797251201ec04280c905460f7c98c82af1c523b6c6b98ea7047a3b52157c5810ca6554c08184f882ef05dc7b7803504e63dcc7b88d111e8e174c21c84da84e70b447d28f4b0efe345a0bbcd9b1b3233446c38cf31b2d032601d9289016201ec04283ed01920104025816d2bce058c0bb869305fe0aba0bbc07b09d6388c76d8d7319f23b1c76a8485035a293a064c03b25124ec4058807b010a04c412f95530bc61a5c34f80c91302055c03d817709d609cc76c44eb80f65bea139cdf128e23a520bbc07b1d6d03260b183032c1102c694493271cae178c98c91a313b100ee064803b008e01b6aa9939f0e1100ee01d806d016203240bb931909d61d9434e82730c0e1d6a3b2c15f1cfd13ae042803b00da3bac05880c902ee11dc778865b0c86509c068931904e633f427584cb09ea13b40af815325ee0fbc1f58df31e060d841d785cd08723a4c3b244eb816203240bb8477010a3bc432d93190d3a53b4624870b219d09ce0ad8e7e843b09e4108406d810a02c498c80c902ee11dca138ef10cb600ec10e83cf026209cc68082910efe3b94036815f1d0901b687b869d0602221c93e806d1e561174275477f852243a44084273a84e0f3c098815b02ba053c1f5869d1bea0c0477294190421087621592f71e5a10cc21c8f2f02ba340201dc085016203240bb84771de2196ca139319043a0b0401d842b25ee3e3c21984391f22057468a403b816203240bb8477043a0b0404294271de200ec27a869d04e6321487b830107d6056c3bdc88708b909ce14285cf0262358441390dd293237e40a78d15005a136a01dc0b1010a03240bb8477284e087414282c10b9e3bc432d931902624bdc7c7803b04e61a743bd8c8509b6358468a8827029e4374a4c8df88ef70c0493e806d1f1a13ae5c183c3161d09ce0af8e9c843b02c404280c902ee11dca1385cf1de2196c32180d1263204c410e82731a3a00b427584cb09ea13b40af92f707de0fac1b083af1f9210e426d876597022dfc5218b7d08ce15cc0cc848b0fda2d741af44eb810a02c4064817708ee09cc68e802d284e08742e78ef10cb64c64098869d09d6136c64286078c0e09a4302c00900260402275c42b087610e497b8fda89b701542fa93f284e70214a13821d1de2196c98c815b02ba053c1f5869d0602321474b85cf1bfe13ac749842b08664bdc7e4421d84e60a2c10e8c8488ef0ccc23b84db1fc209cc1458f55043b087469244db850a0a0c1368d43043a3d8223bcf3f1e160a4413c8d071dd208760ad815d07d60c0434e4211a1d252620bbc0b102ee1c2c02b80c92632468c47281a796ee427a0bbc3ef0ef60fa2064c0b1010a03249d284db0e161d94197877f00ae244420d938d0d7e13fc10881a70df250ec302869702ee181ca0e82ac834f032404293a509b602c43858765065e1dfc02b8cbb271a13fc10886bf083624442c093190e1a194c62287b308ee3fc42b78009001a026c1568609034e08b410e83ea8c0b1be4a1d86970c0a180cb9b477f8162032404293a5071e1d961f783e91bd61dec18083330d3a13d49378287850e3cfc68382911e15136e04280c9274a02c4385876509b60fa43bd936729a11dee15582b1060252ea3b2c0c90e160fbc26dd3c9065a2392064c0b10482136c2f680c906130c2434b40c989b617b412f8041002247bc12080b10ca603241f7816d052a1a3c38589f50b8a147c290860c819302c498c84db0bda097c00580410ca6032437f86f9001a08b40fc87648193158c23b84ed0d3a03240b34765aaca597a26dd2890e1255e44ec43098e1631aa13dc3fb0f71055621c88f88163021413d815529960c2405884db06e20f8c0b38b870a3630e23b0c2591fa9146e14c840e89b705540589355010a236c9938fd517721e5c7c18f4906a23dea12ccbb91f3102c613d8155061208b412093550b021c2c26d83e9075e224c12c80b10c3e1ecc38644db854647ba184d4cb07de0dc40b6415586120e3c0aa440f8c02231a184c155010a103c9d2827b26aa0a74153870b02da0f8c4888c6b06110556042840f274a04c41f783e9045a0ebc44985810e161b9c199851b02aa531c1e784db06421e8c8658e131f3244544c388231eca1a347b146e78dce0a1ca63826f1f8a09b47ac426f84de4bb2373cf291e160a3413a8d070cef531c774440f810a103c1f794ed02b612e42c0870b0a360ccc298c2871e523c2c1468d06850f0a1c69682811a490a1e14392668a374d5430f82a904861ecca1144eb9f220b047e5440f810a12e420744c18c02531c463816a89733e64ac68fd4881f1c2c207866104f6194c34684b918920ccc2289355010a171430094d9149912e622893550c3e1c2c62485c488a30fe41fd84c100f1103e13d8709071e015c2c0870b0e1a0cb42b488e50a06128c8d1427b810a1a4c13d815f02ba0fbc1b8840f1de22d7a207c27b02be0fbc0a98691010a0a7418543718546) (q (ReplayFast.packedGroup 6 0x15a4252455b817248c227cc081087d13260f595d0898b0e8c1f544c189e646a223bc2351da111a6264807888af44f48a682010dea0344aa7440989de563a1edc0ed24b50dee24b82f0838b0ee41b6853703890c261b6830886d71b7413b87ad29650c261dc853707ae0c24b52432381ae01d20e2c1c507b60c262a48b1a855f46f4a67427390924c92137c18703320ec483893450fc9092605282b083b344cc8bf41c5a2ba0db448a41bd900a21948fe41a79ade23d20bbc0472cfd0536123824108ad052e13d941d02d502161b18367148100ee343812109da131441d856b2ca9009e0d3803b045e009c0a681770d2606f40b691192dfa0e1c26080850cc6042c0a5836109720ccc61b81c5271a09ba0d3c03b045e05340bb8693037a05b401396fd070e021432d86270b66198c0a581a6838b198c37f86f9049106f60bb803b004e5bf41c38085029a196c313814b013207340e281d92e6a58020bbc027029a198c0de803b2dfa0e1c042836102960ccc0bb826f972a2e4c5c884d90ae65b2a0bbc03b004e5bf41c3814d0cc6042c0bb938d0e160cb20dec1bd029a198c01d80272dfa0e1c0859450837b0534331803b004e5bf41c3810b223206f20bbc14d0cc600ec01396fd070e08bc085814b07d6021437f86f902ee06fc1378c3d066631cc88c8c4684df49ec2db85b5049205b40b1868f2d1248dc98d82ff0c1909262a0942524a505de0bb803b010a009cb7e814b029a1bfc347822f07d65a9c0b581bf839a0764b4f4177829a1be437f86630076009cb7e83870216194c0a5869d09da05dc88c82bd0c7e004c0658269190615ba0bbc69d0076009cb7e814d0cc60e1c117810b02ee231c134809102c606f625c847682ef0c2c0a98157131105362c0803b045e009c1f596fd029a1a7c27681770d2e1c241c3870d2a8e159437286c7060a06f40b19585029a1a5c01d822f004e0fac34f84ed0e1a5bf40bb9547060a159437286c7037a058c17d83871de24e7423b41bd83b22ea20bbc6810d2d05360138709029600ecb7e8387045e0fac042935523f2189c2da85b70bfe16042a08ea52e5e1c34b3b9737037e07140cf96010a0e01249d6827311ca291a0a5c03b004e5bf41c3808509e64c643308c8b0299009e042803b004e13cc98c86611916052c33083870299052e1d180272632198401d822f09e6322c34d808507da09240a64027804e0e8c042803b045e1bbc0bb814b04de06f428e912307e90a0614080b1059e342a140c3350672360a139c16305f20d5a137c03b045e052c1f68177004e0e8c7fe87630d2e09261808f08837b08bc1f681a9079e04c40de826b013e3c241588623237e092479e8f431e16341c2e98321005e1e9c3d2873f101e021c83d80531df20be46fb424984920c843d38787047234fc3f3904a84933f9469285d50fce42f43c58fe70e720bdc83d8f76837b08bc1f683af066614c404881bd039e092413996b1193209bc204826884e70924298828104da0a147ac94c7203909262988f291e160a3c13a86771e7d052e01383a300760f7c1c381cd24fa57fc87e8249066659d4523814b1a7a0dac1418f3a849300ec117802707460e1caff81cd02ee092489080c10a3909260b189a906ad05de1d1808502ee00ea081d0fd01930dec7f98f190686401a013c0270ca619841d1810300760214064423d8ca61bf43828bdb186105de329810301931bf449f4027807606c41d1822f01921a5c013938f049e0bdc30a40b19af23bec1688f14804f032434b80b109e600ec0d883a304920f7c01381530c0a30ec1834027807608bc1d180b101921a5c12483df24fa13b40d883cf02621bbc184816306060c8c110835725124f9412b8797004e08f40bb82af128609cc7b78f671ee638e424286a086470ccc7af875b0f2e11a2184c1c5013207640ab8257044a0d5c5238323065a59dc35485b30ab62ea2124c1b1045e1d8c1f681db060205741ab8dea819300ec11783a30362277c0588691010a0c2411080c9049213e4303820507be54544d48519298e058a303c4f9061208841d181b113be1bec38185df0c0e1a24a8a8bda8c0f0f7ca8a86270c02146227cc1b12a2a446a124c03b074606c44ef80850612032411080b10d220d5c2a2815304920f7c18640c9986659dc064835686130e8c0d889df06120f7c93e9675148e0c8c19685ab28ad0c8e0a595a0816300ec0d883a3010a08bc34f8c8b14a6277c31385ab0bbe0c8c1ef927d09820cb405883331ebe11a6b3a814b148d0c8e1d189df06120cb411082490a890c263738332836308bc1c39304829b160c31391e30bbe5032042c03b045e4a7c04280f509ea197499384690cc24c6431284c10a3a2c2a058c4f90441021691c803b80760e8c042939d0482198c17780b119121c242f6815104f61fa42c0932081e33c9c7fd40b180760e8c042939d0cc61c242f6824105de03c4a77888b061100ee042803b00f602c40a681b106463a44760967721fa13ae76f83471c4506c63aa81b114922e348a494fb17310c8e03d8c5d064601ec1b083df1d220cec7148ba114964d74559437b9caa3ca419e9022829b00ec058808506f600ec303814d0cc21c1463a414d8076181c06482210162021478b8545067a0cfc0a691a3008a13cc911819119161ba42754607807602c403d808516d1) (ReplayFast.packedGroup 6 0xd3e114819f22d60f3c1c59177069e12fc920886f16d65c445ec434f92ba256484b41d787720dbc3dc91b507ae455cb0887cf0fa2155c36c81810f6644f440693c10a821604284850718061abc2028b0b0d9d051e5ca808f174101d6423814703ae01d45da834e80eb01d458d8b1524b2489203ac82f103e1d5c3ea8815227a15dc0cf8eb106265744ae984d709be0f740f383af06c2089c082812d00ea150c61441d7908e075c1d6840b23e627b42a085810cf227da205d1f314690eb6423814703ae0c4c06b82bf176a0f2c8f98591079e0eb405c86850e523694290841483af2fb42a081d70b0219e460741d797da30bc42d8c0e828f211c0a381d7176a075c1a7c3cb098e47cc4178817101a20543f7913d0a6a12b486486af069e27943fc89f8869f01e42bb819f0a82219c113834f118624945e281c50a1646741fe959717850d3e2a0807912be302c0e2850b233a0ff4acb8c0483af075c0cf85910a821604abf8b15244a0ebc2a0882f102e203440a913d0aee14d40cf84ad2192258c3578867069e14220ebc3cf105e205c4068815229a15dc29a8b15074e56dc39a83790a8240440e49613233a142c60383fd10f5051e0a381d7108d10262b0952683af47cc0eb89f713da2afc51a41d786de0f2c1e78409172a2e841d2885b07624024764869503ae294a204c3cb098e115c5da83cf074e1c341b783dd017201e43428729032a1b1436190f92d560f3c1d38c09178e303435b85eb10961fd48e886cd0a2214e43078bfd20de0294204840b18061b04ac981391a6d115e1e58bb501721c8c1e783a70d860cb441e83cf074e1f3c2be85eb0db6115a2f5c57d229a44f45e391fb0d6e48bc44981810bd6300a386c36f079e0e2c7dc83150f2e2dca0a3c847181e26744cd8bbd033e051c508822922d6219408f81f523e2058c06880f5180e15ec3864147908e2fb40f596ab0f9e44f49e08c07229a277c61785830a8219e203ac0d7028e01d22acd45b0ab11efe06b87be882b03fc2bf8414946b28d44f64b1d975a0bc23cbcb8910b62daa39ad5b70f2e08a439a47978f2e27c258dc4ad13f52c562568bca962707246094b0f9d220cf47604b0b8a722ff255fc54114a7160433c4a3593ee216c50749df8afa47f2423ca35105e207c3ea884713bd28d64ef8a6d2b3629824efd18f13be28d452984ad145d10f630c843c94a72ed45294a3593be2a145da8a34942703d4af349df94a60f3c1d389df06de0e3450980b9046e2afc29a8577105e205440b881f227a20343ea83d7075e047c3429077266e0cac0f38feb03fe1b3c19f91db14ad2afe5418a6d10b62982529ca71095a2a12509ca35146e230c5164735942647f44fd41bd8db606f233cd6ab0f9a1f445ae880d06f20ec439a9071030219e4adc4a4f87ae4284b34411584520452506c3bd141919d62fb8674949b0dbcad44a478f8e46a2521c5c9297d265e0a892fe84ff09fca5647c787f21f1a47dc02d11f5229624289968c93053c45242df85be19224cac02f1329263e2e7898e80a315040284a4180923a7a194c199065128fe1159342945714f455f44cd899a42420d5c5390355283636d91d28a4f149c79943f18a7a0fc23eec5cf0fb917962f2956c94130914b62485b8762216a4facce319ea04e466549df879e0e9c1e7838d06de3b0a4d4d10108c126363538ef29313417420646bb826a33aa23ac3830d6e1aec0c38557163a11d442595b893030f2ca9e4441823e110488749438cc6596249fc661126713bc48a96c8923f452c488491588e250ac20284ef031a57e2463c467118d24460cf822922d63c7a3e3c5ad0b7e1f1a47cc3cb0d0a047c39348f7a34a1ca2474c3cb2a0d236e0cf822920cd2346357912a918f13349604051831e014244fd06317d9224e89e914d22824f023d9c7b31819060e1b6937103051cd61d887352bd241d243dc0d923d2596a38dc6af23390dae8b3965a838b06340c78124836f29b49208a608307217440b91bb102645845ae853707720db40cc81c5231a0d7c8ae871b06b606dc0c1836a90cf15840f391f690cb08a4b86484f831a544a421c04f08b920f66068ff517d5130e261807890774a2485141efa85607bc8cd44418486091418341478882051a3f2d2b702d6045e03c81168f8f31ac1fd935300f11efe06e8a0888af0ec40f590f52b2a115a337c66f0ce243523dcc9ed248227da3d9d24117d51eb63a8810c8f2f08a4adb43d1a04e0f4480845878796161c9ff807908c5161e1e58587025a14b4112477f85320c3e1e5830e8e4f1c9c392852d2ce51d96175958505dd1126224883c8ec71a2c03c91748eab261458946138cd2487a273c12109cd01de30980768e1b4db489e898c8dff11e478946bb8afa3bd22e5c3270b961aea37cc5492ba107660f4836d03325afc83483b703b11aee35d96f710851ba60cc857d070607ac36d91db076223dc8bc87cd0f9e1f440c28183064e2d743e1913d229a20348dd835f073a352494986f525924b1402a80b70d6a18b47b546c7852248ea354d1e505d5078e0d081e28d430024b6e4689a672352233bc0d911d119768dd924c8ca7453489e95a485ab0c4416a463f8cbe4f2a30ac1eb2bc518361e283e88c0f15f446886b7225d17fe1df83c5204d16de1de954881e3404473880f1068a443481f45b58abe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bb20a3c4fd2ae901b60a3806d058e01d40138bd2828f01b416382d5036606a40a382bf05a6106c96d8dd501ae0374139866113d50b4e15f89ed01ae375407f942b08e901b616382d50366051c15f81871ce21604169804500da093425c42d3857e37541c18273857e40ec38482d304e50e0eabc945086ef3ab46b582cd1d090b1e1d683dd03660b540a38377058e08b41c183ea86ef06a415f89ed01ae375407f847506ee50aa23ac9ed03522f640408d39007a4b2c07c43dd875a01d45e943ad88ea06ca1c1c075078a2f4a16ac147057e0b541ee822107490b560a381b305aa0f740c381a906ce14f425687df075a0e0cab893de875b01ec0d493ff075912b603d8ec6890f09dc77443dd8652051a1d6ce2313d224040c88e91008a0b346b9437788364b6a194c2bf07550b5622b8146836f0b347d741b3865206dc0d98a612cea0b521a6c2bf04420eaa16ac027036e0b1e1d68b2c84975bfc12b804b03b506de1a681b703660ca41638147057e5bf41c382d50496150479b835ba7ca20ec12b434d828e0ca415f83ab004e06ca16ad24116e509262d596ee83b3067484b41b383660b1c0a38487095906ce0d982c707ba051c3df82bf01fe076419482c7049208845e383bf078a3722124c1470f7e0afc07f8329036e07641638147057e1604284924106d2371c1c3834d16e506ce16387b903b20ca4163814703662cb411085ff178d06ce0a382c7065206dc12480d706ee07642c181b706520b1c0a382bf033e490416a83870a8201442848b7303660d361258d8485ab067c15f83690a8201440d98dc6849308ac1ee41d9858e051c0ec8511058e1ecc16386d9028e07643df82bf01fe06dc194834d13920afc5968b4b0d6e191c9d9836910c61e8412483871622092c16a42499b8a36f42f28dc283b30b1c1ad89ed141e07641e181b706b627b41248a0e86b70b1c3d98147036e0b1c263832904920d6c596424986520b1c0a382bf069a15fc2848248869b0d6c19442498d6e2db41b48c5b0a7221845a387b7101a50ac36681810c1e0d341258b11070e0922288c7bf12fe07a49b945098a824a24b2f8e1c898f181c1d6432980ea2f4c19482c68367164420a92ff0365121e0f4924b069e1dac37c4457857e0e92163d607058d06860769097033a06841ed432780a224ca062c0c504490b1e03a8c2506b62d42139d3a11e6d051e1938273028e50b2139cbed028f0c9c0a3818706fe55c4163414784e6051a1f1c3e3202109ce1398327090e55c422b83a307c512b63dc8a10890f50bc22b83a306d2404222bd5712c0e0eb40ec87b287c75014813435f8a820d7a1d6c89f17d50d7e4c6850884e70c9c03a8c2514ea0d7c5e9854106d21604377807512e625dc0b981e9069e492c76e89230a92154c36e88490ed61fb4336922f245a060413986cd0a0e14e4307871107fa3054a158c1b090e132c331869886bf01d4611906318490d5607a95d8869f0f0c2a34273a49609ca193c3ad064e0d3c1aa8b2d17da2e541d181a927920d7a1aac3ad064e0d3c0a38367074606a4808838f1da20e8c0c38e7121fa40441f1902706fe40447fd819906aa48147ae86af052a4e32193c3ad08ae12b4596832703524f22193cbed17d60c9c1afc3c5178e0efc1ba9008864f2fb436c857d126e24ec5e381eb077e2d5443690f5229a41fc1ce8c5b0dea0c9c2e8862d16aa21bc8e083bf03320dd4643835f2d6217d413c8f7c895b0eb423ac4750f6630ba23ad2d70afa14f41bf9201181d115e1d6807518462f4c96b8c2488170d9c0c386b727110f761bb8b2c87ab2144ae74147977a2e840f58146875b0d3c1ad8b2d07072d441bbd24116710d6e0db89550ac207d451f89591336490449c434f80ea2f4c6128329a4822fda0dbc1b7150909beb408d38847f15f48a341d98afa54320c1c3b7236101d60c184ad00ea07640c140758dde060c03a853d070609bc0cc96ab0762293c3e687d116ba20348dd835b06be5c642e592c483b301d41c1826f03325aac3e68b5d047e01d45f5893b0dd1060e0c1834f00ea06640ec882f26b6205c3de832883b301d40ec8183069e2ed459c434f830601d40cc8377105e4634a05935b102e0604357832900ea06a41e78f4d0d0a0d3a1bbc075181a11d45e3434f87960d3c8e385230a5a242c284434f8ac215b4aaf8508830701d40cc834f26b6060c5e5434f80ea303c1bb8bc684f7054413d411da86612ea03ac11d105e204c856866700ea0474417881f0faa0dbc1eb95111e9a1ef408e8075095a230c59d411da31e047403a834e86b33edc19d8f0a823b463c03a811c869f211c59c8abf1659075e60693bd17d504765a78b3910b62cb203ac07506b201d4423836f03ae21940f38781075e047c114811d057e0d3c04f816302d6034426583ad0dc212fc920886d10e624e449e90f50fde1f541ce83d5058a13049638bdf2d862f921d6c11f0452027c0b1819f22d625744ac945b0982040208ec1d70452047c3c083af10ca15840f381472b6e1bbc1b781f5033e0d3c04f816301a203d408e84bf248221b449c893d17be44f4b06857b0406276c0c09236823b027c0b584cb02c603d4068895d12b2255c4ad8c032c1a15ec08e89db17fa147c20c9237084e0604604820308ce1dac3b787712466458436a87f1262a1c6424586dd0e21) (ReplayFast.packedGroup 6 0xa4426d8f5d05ee1a5a2bdc5a10cce1684789803d1faa40ec03f80ff01f6030406182eb0af619d481a83ad1372133c95f89ba8b433f5481d8d390b4209440238f9910ee23e4505903905221d9c3604a0b8b42011c505826b2cfd282e81d8fd51a7216841288f9910ee011c47c863d206a04c43b38e130d360c0c7ae805512ae0c6c21587a70f461cfc86580890006530a47cc0fb016602f4709813900a6261c3ce90cb0ea21e8c0868207063a0f3c23b45a19a723f5481d8f37005a0a0c16787e70f121f843a088f90c7a3f542d0842b13ef355436048f99a7240ec7ea8f37059e0a0c3f3878b10161e243a087e1005a03fc17580c101f601248168995206a23e481e86912072237c6b08d55100127ae1818e1291f334e416782830fce1e143d2878321ba23e2386c70d1eb9277e2e785f51ac2209c41490dd0f0a098c000905693b752ac00190568dd30b847cc82bf28aa40b437489c98d1a40f2374c9c90856276c13686e893b74e64444878509ba44724e4c03d133a09ac13680ab00c63d724ced3990f064374865968b222a3d74709829f2a11266e79b8fd5007a05744ce9551133526760ae82e113373e6442d898d8d2640e42e78285131a10ac22694a7205a20a43c29398931b1a4c81c828509ee5be4257902d20f256f49cc497f9a7240b446f802f0b9a35549f894a692c73cdc2e78d3900a63f54141802d205a237c6aa94c10e761d0c25c90dd101638b4a53890b9eba0bdc81e486188560a0c016868d0c4a40f419982e11f3251dc18d800529251f3e3c1800505c2432c3e7479b8b9e0a0c430476f9e6e173c69c8fd5050600b4347903d0daa40b446f94a7104e20a441690dd0f0a1d0411c8d550972242c709403987fe00e4738467584d600f465d815d2b4e3e6433a903904f20a3c7ae901100c6114ea4880ab08a6560233ac62d02ba11544ae84f72a12018c34884af1c263d7481e89872e4a19d22bdc0fd0d3e40d481d9455054a40b423e869b13a6135c3438b8481fb3f5401e903b02ba51e481685d32b4e3e6443b857b0856115407e90391c26261c749879b21963d7441587a300c63b44a5383191b2240f418083d08af7057481d84f7095e1dbc70995b3054a257434880630af5257601e815d2969256e23e888892af1d7c362902d005e51b44ca40fda07640e42e48047017a054c07e82d91f3218b449d8f5d127b0c0c34b493b8bea186c405969090ff054c43f4937808e1d9cad38f9892674c2cb0286749247529481a490ba616240617a8f5c91f34c2c7ae870d02720c6a2d0d03b206a26548168e9b0d3d167e18d87a70f4620ac86582b70b3e168430d471f80521d2c3a0871f01bd227e01485e5259e3552449c74101be0014044487b9f3202dc347903d29561e6c860840090973f546ea90350286212c15f8761299640e434e86f905fa02d4709484b88fe050c01a885101d2167c2e687452072432c79a93e11f31211e21585ff0ba6229416887f10fc221444258135106e40d405b8e13108e3e62433d03d0bd63e62431c98f050a21863c5880b294e216e347903c90a300d40a1847f25ba03a2425c03527520ffa423c45505fa40e4521903c907b0a44415873f294e02246aa903d10770154400cee11c251fd62158d39027e1fc481d803507fa40d422e847f01d21d243a290c121960ffc2cf93e11f32189468447f1806a0b4424288a5218603a23f6cdd51faa04fc01a8f3728a20a0c11c94c10f120014a5b47df85fa40f23e7d4ab1f311ee605a8e2d00b2348a3dbc157015505be11d83f30a6610bc400805b02de4a323cbc0350cf21e5c3a487452182432c3db90390b9a10cc1ff47b78d1a3cd481e87b39f3202dca5546ed9e6e08e44c786ec8f4352ac81e4797828619e40744771a076174c7ea82d1006a13dc3b78e1321f61d3439c8e5d0d0e40f23b7c04100be12f415280aa8ed705847684735a06a00a409f82d10ba6121407487490e9a430439c964f1cba40e4393c69120791c7e0028cc087770eec8134711852204fca3f8f99005210e42e694a709b620b47ae87412ce21c3617a8e128df310cc23f85cd29091bb613690390dd3531c7ae46d58bce4bda362c43b086a40e474d902c8d83384c0a88ed08cf3120423f903b2df240b2333c15b1da118f60af8ed08c0f034481d82f1090a16da2ffc481090a40d42fcc44d2059172e24085ca8bd70bf470945e5816a04cc06f45cb828226e22dbc75f205915ee81e8f5d0c5635422a9d2892059131e21584f680bb17e402e826288eb0f2c342872680ff01fc56d84751da208b41148ae7144a23e4263407f95b611d44de8fd5075a40d42a98ed10432409c094812d09ee01fc1d88ae680ff26f47ea822b07d2289403f8aab00ae1f0458184fd8172497a03fc07f1a7211546c884fc8aa73f544de84751c2604e409a8ed11a72375401e80fb002603042a98ae7046e074c80883631599154e11583c5014e0fa414d83068a8f51c47ae452d85fa1a5a288c51107620ee456f451195a60efc575450991be40e2263d6a3160511d654b84752bbe2b9a1d6c143027a05141d64475898e11d227ed039050a3cda137c27904da09dc81c826f1e6d131e56d85b7152d12b63e08a8c88eb2c0c54b8ba715b50f7656d8ba716050eb6709871f1ba90e0e17c902685a74334a55427381ae037450541b38c7a)) (q (ReplayFast.packedGroup 6 0x590a0b7c0df1baa034c81a847f20720464129875f0cf240b42198aec81bf034c23f811904a612f417389530c0a028c07f40d388fe40e41298119008212f42f49479205a17342db8dd5006a034c21580df0d1e096c81e826b0be2186c41487db0801037e069842b04a60464a3c902d097a16dc6ea803508fe40e42e682bf05b621ea069c2530ed612f408c85e901be1a3c81e8fd504a6010412d82971eba11fc81c82a104d616dc6ea84f7095e034ca3f87b91f32384cb9082f907a226d2069c07f04a6046402084bd0bd2037c12d82971eba0a842db8dd528f240b423f90391faa32dc65c81351da2384c97481a9038e39c4069825901b60c4cb908ae281a700d455b8ab92c92034c0b7881281bf12f412981190b6e375416d8f99016e0afca3c902d006a11fc81c868f207a52ac3ce879f0e961f2c06f9079026212bc27b45b785ce057407f447f82323f5412984bd2996515415f82e7205a37542db9035109610ac3cb41199faa094c25e8f370b9640d408c8dd528a200cc23f902d28aa5be481c842b131e0a14a0b87890f1640f43a5880b21f63584400447f9e6e00cc1d6825308fe03a42ffc7490f0e1bb208ccfd50b9640d41d68f3704a612f403f8f13007a384c2ff90390b9e0a14302842b0c6203fc08080a30232195a318c2bf05c23e6405d831b0f4e1e8c41590cb1bbe186a302d0352072094c25e807f2df240b42198aed269e2bba2ffc2530b9640d479b8fd5097a01fc33386e901fd172e79b8fd504a612f44cd8dd50b9610ac22a90390b9e218a2e5cf3704a612f44cd8dd5006651447ea96f9205a1bb43c487850d261a3c3a587a5207240f487d82851c26055c4c68f991da20be418c83cf07a216860e98236883f00b49da88fa84a734e425e807f1faa094c20f8dd50b4240d42e586312072117414883f70a7e453c23084210bfe18142ec863504b117fe2e5842b027e0afc2ff46319a72094c20f8dd50b4212f47ea863102ce1b043628259018e55d2362c5a1206a3f543608d3904a6107c6ea85cb0fea586c81646c19a72094c20f8dd51faa04fc01484bd057e0b6c06f8f990e8a02dc86594ab139118c681a85cb1faa04fc25e89b908fe40b402786252add172e3af902d08fe10d457645a19a723f54129841f1baa16dc81c84bd0b421a3c81e87110aa5168609f8029097a0afc16d80df1f321d1405b90cb0d1e1e8206fc2bf05b6037c05b8f98883f094c7ea8d39097a0944173804712a63e64a0990891c26107c2d090350b96117444384210c0a181e318869c8c0b17a41208cb30cd5176655c84cf1575172e3468299207a3d7431784b31265168612984bd05ce18f407f441f84a612f417380470202030c07f8d3900fe18f481a86c515da421c57742539faa34e479b8283083e04c4129842b0b4240d42e58dd528a21fb438f902d0f1251f4a4485d9207e140cb3b88e48b9734e420f82530b4210ac79b8fd50c0a40e422e80490b960afc94884b88b970a0c01685cb11f518162d090351faa3cdc14184bd00fe181c15f84b918922ddc30294130182009402493b1244e195e55384cf1551181e09888611e6d172e3c4874113ed168621581311faa3cdc141802d097a16846ea94510fda40b422590390b9e263c41e87890e92224a2d0cfd51e6e0a0c01681531c26355439d873d0e8643743c2880b0d2640e42e788fb1c5a529c48584b884a7107c0988d391faa3cdc14185a1206a172c6ea945102ce094c81c843b131e1c7c3c44253a8a237540988fd51e6e0a0c12985ff8e3e1ea418d4253897a17740988283005a01fc26c84d3086a23344678aa701d22ae457b902d0e921d2c32b86630242187c8df87870f524cd457d8a951ce2094c190915515f9172e2d090351a7201fc3628aed15de4d3c2d090351a721b147ea8f37083e04c425e868d207a172c2f2d1190971172e25e86d5205a0a0c55b82390f9e53022d0c41f1a723f5479b802d097a16846ea94510b6e40e42e5898e8b6f1a4c25e45a182621b540a98e130d26258c81c441f9a723f5479b8283097a107c6ea9451027e26bc4d685a108561fb481685b7206a1c7c3c4898f0c4a40e22dbc42b089616da2d0c07f137215cc25e8643136e136429990350b2a205434986630fde453481c89bf0872473220fcf371faa34e425e807f01fe0afc2d0842b0bca40d41d689b9099e26ec20f88610ef5179679b8fd50d2616de81c879b11f516867ea8d39097a168481a83ad0d8a26da2d0c6930ede40e22bdc44b0ebd12f62bd8dd5207601fc7ea82d10b4240d4240869b0d3e12f4a2a902d0ba62144269868715ed12f62bd8dd520763f5416885a1206a120455c82f10d3e178c34d84bd026234e40b38029060603a47ae874904ee4304553899504aa189420b902c8b4312f42d0876b1a71168626584bd026215ec6ea903b1faa0b442f285b708561fc4816844b20720a442d0889f1c2516de2bd8dd520761cd42db45e59baa00a481d8fd505a23cdc14196bb0b971e243a585e51c2616860ac8ed0897b3f542bd8dd5207612f481a83ad090226e225ec5a11a723f542bd8dd5207612f41789479205a211c3b844bd8b4234e42bd8dd520763f5416889af157204d424285ff1c2640b427b9455097916862bd8dd520763f541688029027e172c4dc89af206a121430382ef205a10ac22590390b92) (q (ReplayFast.packedGroup 6 0x9d413c823b0be218ac1f985c925aa290c21b842f10621ce486e88090b4a1eac13186730dba0c641dc805b171e1c6201cc15d008240ec7ea8063052e02ac053842b007209d615f888d10ed00e62e492d514860a3c41a90112182073401c40af84a6034c03f82a5015e09d42fd8691089e129a13ad03d0d3640ec7ea80af1baa034c12994cb057e0a94020807f08f211542578f5d0bee12f470980b5026a325407282750e9a404439c8969297e174481f44bd80be1eda257c45500c613cc05540af81a6094ca6582a50bc63f5403f80f5298e3d742578275202225a4abd80af233912be0698253095e1a4481a94cb054a01fc07a89ad0d0e2aa426b8aaa895f094c06994cb05b20a9434d80d31902257223fc143006645b44c744039f3209fe316936f2d21094e81d8fd504a640d403f8f37059e175423c827f1eba09b41dd903d0802384c17e8f990c5a1934418883521961e1ca6180031101100609e8c950636438ca3743bb84da0b3c2ea94bf106220d486e8787293a0004440427fa0763f5479b82cf0baa01fc23c827f06060bdc7098f990c5a42d44c3427f8d36094e81d8fd51e6e01fc23c82531baa09fc7ae836d20720a14a40862b0c5a40f417b8f9884ff00cc7ea82cf0baa01fc23c826d11021e0c3c4878b21961d2c39c971d04fd0db6a6380d284ff43eca5f886684a740ec7ea8f37059e034c03f8479092e40b41299039050a069a129cf3720763f5416781191eba07b613681a683070bec813411980c60a7c4ae40d39faa01fc23c8d3901a604640f682bf030640d40a282531baa096413f9039052210ec1b68e1305ea182c7ae436d805202d4b3892cf01c109fe69c807f1faa034c08c81ed057e060c81a82531baa00a412c814508f232dc65c860f04fe3d7402a827706da40f417e8e13016a03843a4872f0e7e01743ac808686db09dc02a807f04a63754014814508f24c2c3c7879321ba1d1c3a087a301c2330418f80b5086a384c81682f9217e0a8c1e8427f8bd20a647304253828a11e424f8953205a09ac017843504a640e42e68baf09b63d7414a90111e3606b49d08e7084a700bc1358371053240447ae805501121cf43ed83ff0bae40fc1a890b91ff5060e42d807f0936375424a902d0e22060a0f6c11901a634e47ea807f08f207b481a814504a6375401480e90e921d14397873f219609fc1b69039052210ec660889f10750db608c807f01a63f5469c81ed04a637540148479206a051407487490e5e1d14865868d04ff375469c8fd5207a4c2c7ae87b3207a3f5469c9035028a0b6c17a8e1302ce58cc25989dc84a734e40f69035028a01fc23c849f05ce254c816843504a6117455b4253805e09ac14c8f5d00aa022439d873d21ba1f6c1ff859d04c507b603f8479092a126c8168dd5005e04fc07487492182593c0c1c693207104660698d391faa01fc23c903b0232375401482d1027e03a43a487450e9a1d2c397873f21961ce43d4971d1f32060c34d8dd505a200a403f8479027e03a43a687390e8a1d2439790cb2e3a3e64a3782f71eba09dca4f85ea830711e4168816f207a1d3c09f802905fa384c02980b505ee3d7413b8e21010e0c5c086819903da0db40c1416fa97e4c2c52185d31eba40e481686010532112c8f14119a076034c69c8fd502320afc43b83bb206a05bc17b82fb1eba094c81c8811291a09fa129d02704a63d720b7cd39077640d40a2807f08f240f4315816f217e09ac20090390b9210eca538827105a43743fe930b2d2e1c32200c26b028a0dc414c8f5d261624cc86e84b30f46384c18f82f907a10eee69c807f08f2125c816816f207a0bdc17d8f5d204e2ec481c825386e20d4c808416fa05a174c69c807f08f205bc81c829111be593cb0f94a682df00bc2e9807f08f2535c14c8f5d26161e3c3ed8402823340ec0b781190d361a7c0698d391faa535c1b8826b075a4f1c7cc8767060a384a08ccfd51a7205bc81a81452076034c03f80f505b23e6434d869f0232384c029898701761d9c3ce90cb04ee1d443d186851eba043418e89c106020eea08cc0d31a723f541818f5d04ee26b41518305023105be81d80d31a723f5403f8479092e40b42e9816f04a640e414888df1b02593a129cfd52076037c81e8497205a00bc02394d706e209ac14c90111eba01549e38f990c5a094c1d683051c26522c411873b1bb90eb67ea83d107d205ca129c13102724bfc709416f80fe125c81685d301a634e423c82d91f3218b40b7903921da593a0b7c0d300fe3f5469c80df0e4d04667ea83d107d226d206fc497205a174c23c94bf106220d486e90cb21824c2cb278f5d20720a64a6b82d91f32261c28d8e1281a734e47ea807f08f23cdc016828301a6037c6ea9451027e03a43a587a91ab5037e7ea8f37050600b423c849b093e40d481681450bb610d444483ff09721f8c3a18d550112384c02a890081a734e47ea8f37050600b403f847920760b3c44087890e96034c7438dd481a73f5481d8f37059e34e4016828311021e143d2892300fe11e47ea903b1e6e0b3c69c802d050622043c487e1092e23d4816407f84a612f403f8fd5023217a4020847f01a640d41d6816f01be096c05189b9099e1a7434389ba81bf046406f80d304a612f40b7842b1baa3f5423f9039206a0eb402082bf05b63e6405b859f04d6) (ReplayFast.packedGroup 6 0xc844ab43bba0763d747ea81831c26000403a826b1e6e0b3c0b982eb086234e4789847905fa0eec81e4431859e000403a8353875a1f7a0c1c00100ea09ac2188f37054a0a8c69c90110ece04e47cc831f0f4e1cbc985903d06a6060a218c00100ea0b3c2ea83190f4e1e943c3872f101e520c11c949f1a7240b4a37847928a9100e1509720880338441628df887ff43a498543f3808e2a040c8893087e3030416c9358864311e4a37426f87fe3f2a017c02f1eb901fe09c948a805f3f5481d807f20721a7c34b85f504f200bc13780fd1baa0b4419982ef05fa39a470940fd807203f2137cfd504f240ec00080751e6e0b3c19982eb05fa384c059d0d11c5900be7ea807f207209e481d85c90bea1a7c69c826f016604c4ad884f30ebe40b446f802e816701fc81c869f0bea3f5413c826f1a720154265903b0b9232dc65c800100ea02cc6ea813f00520b444ea84db064215dc29a84310f4e165439f881307e2021a059cfd5207209e481d85c90bea1a7c059842b09de186c128880b1f3221dc23f40b3808e3f5481c8279207617242fa80b31c264bfc43f82bf05b211e420140b384f202cc49b426f9a7240ec2e48fd5000201d479b82cf005a23ec19992a30f160bc409c880b1c26186c4c188de80ff3f5481d800100ea09bc2d2807f1a720fcc2fd8691089e40d4816847d0802384c81d8fd50b4a1a4481a85fb089e40b4b40833320763cdc178895b085654221f9d03b1faa1694199800100ea1a6c81e84552d36384c25e950900820bc203fc5a5066601541d6903d0d2240d40a283210f4e1e8c3c3873f21961f9c79b83f3085601fc0448dd500060b64a618f988b4b0afc16882cf1baa535c79b426f84de3f52017c02f09b5167e86888108b3b0afc07c45478ac22e5a297c55f1089146e2b09316844f067c11344af8b423b4213ac5bf07f61d8c13a447f8c5a5a42234c469205610ec6974469886610d4699442f852e0a5421743ff827637fa0eac1d5038214ba1dcc3ff0771114e9568226886f0beca9e442f91c20fa21ffc145027e37321f9c5fb0bc6189a073c0e71a6204f467343d1930a2ab2074c047009e12aa072c0e5000603a21dcccd7028635021d6d0d126150e0e1c18d33051a40321c1c291051e34a21b6c2cf206d0c6e031803d02ba114a169c2d31a020a4479842d3850a0a0c699427587f211a2129c42b082d039e0a281391c1d034e0a883ee815f193486280ae816711e424b8bb1205902be05b82cb01cd01fe21590c10e7e2294660902d089640d202dc5f11a7211e424f902d11be17346ba964e8067531c69c400180fe11e47ea80d300b602bc81a8033016601042f48253207209d415f825b04d60a5c1508f5d000240b424f8dd504b2050c17e8e131c5a43743d1831f05f60f42000c5f50b9a10cc00042759faa02bc81a8253207202cc019805b01a601fc23c82751baa050c1698f99016e03943a587a9063609ac13c8f5d00c630ea169c5e900820b6c17e825b1c260a5c2a3427588f2127c4a9902d04d60a5c2e684331eba17d4000c61b104e20a486e87db04c600041ff40b3806602bc81a805b00fe3cdc12990390166514425c82f705fa127c7ae8e13205a10cc3ee40b39e6e3f541299039050a02bc81a805b00fe11e4059425380b61a34019c0af00b6034c01982bf01c2532c34e40e18bca5142019c0af207a00cc34e80af206a016c0698fd500fe11e479a94cb1f320b9c3178dd527c2050c05b82530f3900ce057903500b63f5403f84791e6e00cc81c8285016711fc6ea849f18ce40b2019cf37015e40d47ea903d0066384c09e836d2d263d72019c0af206a3f5481e805b01a601fc23c836d1eba09b40198dd5093e02cc8168f99111210ac4ce40338066050c73780e881670b8419982f9054e0eb2057c05b01a63f5403f8479092a126c8168dd5006a02bc02085e901660afc12c94cb04b640e414b8f5d04ea40f417e8e13016a04d40708e2c84eb034c057805b0bd2010405982bf04b60a5c7ae826b00fe126c6ea8495205a00d47ea847904ea384c05a813529420386ace80e084eb034c057805b0bd2010405982bf04b60a8480882971eba01fc24d8fd504b20be41a990268167016c42d805b015e17a4069804100fe126c6ea8495205a00d47ea847904ea3e6431a82db04b609ac15083ad057a0be40598e13026a51ca13ac0b705a6039a057c05b00fe126c6ea8495205a034c7ea94510bfe09d481e805b00fe126ca288dd5092a40b401a8fd508f243ec0738e13016e02ba13ac05b00fe126ca288f371baa1254816803501a63f5423c86ed0f061e2486e874b21f6039c7098005016e3e6417a8f5d04da5272129c74b01c902be17e8f9880b702bc02d869e814f1924709405ba07602bc81c85c91faa094c069807f08f200e46ea82d1014e40f402d8f5d04f217d413f8f9905fa385c70940a7a07601fc0698253015e00e46ea80a71faa0b4481c84790c5617c45218831106e1ce486e90cb10121d2c3d582751eba09e4716968b0ce60c647098f9907720e0a13ac04100fe11e40318297097a02ac7098131016a0392053c0d31faa211c2fc4039a07640e423c8497007209d42e48fd508f2016c7ae82790bea09fc7cc82d9014e0a8419940a785b20bec1d6405b80c60a5c61d4039a05a40ec81c8fd5196e32e481e80391eba)))) (q (q (ReplayFast.packedGroup 6 0xa4347868d206a40e421d80890e821ea418f41ad9faa34e40008075005209ac0d68211207a06bc098813f028a375481a849b130603fc349902d057e0b8417390390b9a3e640698f36835f016c0d68d39035e098c81c4211835a0c0c02d41ad84d63f5402d8d39000201d40148e13027206b481c8211207a1a744bf8495063e08ec3d387870e7e09bc79b802d131e35546ea828588561b52137c04f00d508467098fd5027208440d6c26b00521a340d6903c832f065c29b92b883073f540148f99030651fc4a98dd484c73f54148800100ea0bd417f831f07d21e9c14a87871e6e12e447d423b9faa000403a8f99030602eca3a8295057e0964b9483ee84233f5481c8291000201d417b842f09723cdc41c88fa835f016c14e82ff07d106b614c829d07d20bcc0c1cfd5000201d47cc84b92935016e7ae8d39000201d40148fd504ee060c81c81ad207a1a7498583ad21ba0afc3d1831f027e3754768805b2e5106b67ae8d391faa060c81c85f504ee0154000807500521a3c81a81450422384c0d681ae830709dc000807500521a34349903d030640d20d7d0f104c506b617e84b9272e0962044c029198202246ea802d12a63cda0d1c2bf1a723754a289671217e237a0c1c14507fd05d617f83ea81fb11a407e40df81be234a0b7c68b00f2091421b411986ea29d2086ca8103f103f68178d31087240a2073c04104b9037e03a89748167068c767407f87f20fec2614039877234746d281411f9500ce9019264805300a401c82f7006600a403f82990d2d01fe014803905ee00a4019803920763f5481e800100ea1a5c34d82f50b4a531c7098d3902720c743d387a50e5e203c0b7847904a215ecb914033807200a417b903b1faa00cc1358f37059e000403a80290d2e0a7c69c90ff0fcd00ce79b903b1faa0b3c01c802900660ccc178903b1faa175416782f7000201d403f403380663cda03fc6970d360bd452081191c2640b469c81390aa100ce0198fd4807300a4059803904d601f414b82951a720fa403f82ff1c2501f601c826b016640ec7cc800100ea00a479b82c90baa3f54069807d2079034e18c87a70f461e1c86589da80fb01f414d830107d101f61358d3900fe27aa01cc8771faa034c0598f99000201d481d802901be0bbc01c82ef1faa1a5c34d807d023240441f48d3905fe0a3403f8e1281bf3f5481d862d000201d485f902d0ba6037c1818e13130e1cb43cf90cb1baa1ce43d1864d063a11e409880fe81bf42fc816903b0d2e535c3968dd481a740ec7cc80291e6e0b247ea82eb066600ce1418285006502ce01480d304d602cc14c82971a7201fc49e8e1281a73e640008075207600a40598fd510ee05cc17780d300730c0c709898721961e8c18c831d027204f469c90350d2200e433a40d38166000403a887702e60bbc7cc802901a6404403ed03d05de21dc7ea903b19761a5c34d86010bc60c6c69c94b101be01f43504033806640e2069d03d008e3f5481d80290d2e1a6c08c8d39051a037c3b3863d23d6384a059c00100ea3e6481d8f3705920bac0b940a78d4654d2043c3831f9a3ee41498d1c80b30b4c77f8d1d05163f32017c0e704de3472014c02f04d6000481d8f5d00ea021c7ea80a701a637541688029207202cc709805908060d4a014d03b1faa375413580291c260164151972080b340ec7ea8dd505a2000403a86111e6d00a6168823b000201d465b8cb904d6016409a80b521e61e9c3d187870e5e1cfc3a796bb293e01740868f370b4607a40cd82a5054634e48088029156a0d4439581af035a05d439840d39faa000403a8f5d207609ac069903901fa384c0c182b707e2053c19042b7a0723d741358f37055a0aac0a7803d070e277c21592e8830709ac7ae8fd5207203f470982bf059e192479b8d391ace154a07ec00100ea08440598139027a0afc69c888d2069034e81d8fd504d6060c70980d31e6e10c469c82a72e41034e1f882a301a5029e7ea800100ea40ec017826b1f3221dc31680a71baa434ca4340a790ee3e647ea800100ea3d7481d802f04d6029c81c85f50b920c5c059827f1a721bfc70940a7814e0bac7ae8fd510ee021c0008075005e09ac15282a31a720fa403f83ad1c260c1481e40a790ee3f5400080751eba00bc13580fd20720c5c05980a71a7103f643b8f991faa3d7481d802f0c5a000403a826b0632060c3d387a30f4a384c3c3872f2196203c32480bd056e34e400287e704c63cdca37804708f20402043c00100ea3d7481d808720723f5407e8dd505a2385c0b98e130a5a0bba1a9ce171c26000403a832186a634e207ec087005e09ac19083bb01fa1a7a1ddc321010e40e481d8fd5000201d47ae802f04d63cdc15582cf0166384c0a784ae8643021c81c8fd5000201d47ae802f04d634e4156831707e204c4108852d1c250c5e7ea800100ea21dc2cf407f9faa000403a903b1f3221dc316807e810f000403a903b005e09ac7ea83211baa0b440b982f1054a34e409f80870f4e0c5a043c00100ea3f547ae903b06423754168802f04d605cc17882a51a720eb481e8029027e0154177873f010e06a43488ed117c208da190c02f1eba0eec1528d3920763f540c18e1304d6189419083f105fa054c34d432180aa3f540008075207621dc1d68319207a1e9c3d286910e5e203c81a8263028a) (q (ReplayFast.packedGroup 6 0xd841cf850b0a6a20bc40b881f101a1d5c2eb850f0d9e472c36986af16ea18645ff919b180a052408293d08baf08ac0cf8927124a143420489548aaf15542ab821b0456067c76885812a4e0f7c1d1878d1f61155e0f5821b0456067c2bb882f102a44f40ff81810b1625542b08ef32a4e17042864555a27e086a296ca5f1d81143e4618c108a1727e428589e48a1b0f14069450b8bca27ea282d6cd21b214121cfd6750437086c1cf84f9846e16941c68ec6888733e475b813f1ae5086e2ad821b0a6e217440b91bb269215dc1cf821b0a6e143442e88170886143c28584f88a1f217440b8c970a5a2f72285c57709d2086a27ccc970a5a2f02270c4b9049a5142221c21b0886217440b91bb0a6e4d2429b85771792240c5f744438436217440b91bb0a6e4d24270821b10ba205c8dd84f914d615dc42e88150fde06048a48199192e0dd4b708bc10d5e14fc5ce93eb0a162f145e183fd08851386270821b0a6e0e7c2bb850d93ca240c4f842b98c5a42d415c44f9aab6217440a914d227a14dc2bb8bcb174610bc2648d4925262f8c0c08b9901a21abc2bf81ef0a1a1994b148bdd07fa13e45f444e1ad82086a232c8c30d29086e2ad850f14e20e7c23285770a6a1794417836914de204c40a881722c244f43f7880d264a1b4c357860f04360ebc38c83e309c21b5c1d19223173d086e53889a70aee175c2aa85570e2e19b434b869d0c86198433184cb173e122c10d45d78aee57441008a4b01a2175a287c465073e15dc0f5850f0e6e2c7c10d85f10a6a20bc40a8817227a2034264932514aa1abc1d185da8be3490423245d787465acc33193ad000225a4384450f88ca4eec9208a8688cb0e7c52b89a508ca02e4afb8a6324ae14d4357842f1746060452e93cf233911961cf89a514ae29941df86e103d615dc2c28b5512064a8489388710a1e14cc26e84c9100a175c52e8a4908ca24aa1cfc39f0bd616949f785eb00ea0e7c2f88a67277629dc92e85eb00ea0e7c53393bb14ee1604192838d0b4a17c405c85911fe60cacb3b801b03ea48821cfc5eb00ea296442e88130be216142d2838d0bee2f44341925d073e11942fc45f780ea2174a0586af177e205489e88130b0a17dc5e7861508ce05cc4a185f980ea2efc5ea83a719460c122fbc07528161abc8c984f326ea0e9c5e684d3201517c62f585f12d8201d453c924114cd17c603a8a5917ae45245df45dd8aee17722f5c22d007601e41ff45e58a6a2db22eec1ff245e079c94e871c8bb719a438445d794b629ec9208a688ba71d7c58e45d18ac2470a2e7c6210c7d17360ca8a868b971ad4358866e86bb1ebc397835c8293036426e85350cee1b1c0a443ff845a0f14a0a83ff1cc916fe13382f711ed0c162be830486cf15d41b3411986de0462086c0bf0219154e1fd85528aa325442a845b786ea49b22d2c36f2a41168e2e494a68b3f127c36a458b8b861f1a003c00714d5120e24181908af70afc6f6455380a224522a8c051127d13063e384c0824b04b403c81248a5b160429f949689d314dc48144e1902620548b0913d27c61c620c1ca6f03065c5451344db86ea0efc80c40c5833e031493f44c391aa01d44bc44bd953601d45a244af90ba20542ba914d2c7a190c409916109e64b4c336869a88ff01d456f447d8c5625244a6847917661e443388bf488d32784adf44318eee1f24888428396aa21b489e90f5229a0a0c218963c88c714dc3994455968201d454b444f8ac2482a220cadb00ea2fda21bc309144d10c61658d48885f5a14adf440f877a4202201c57510d10ffe2b0852308810eee17e82ec877313ccb7143ad95ce25c454b4165840e05921cecec71d6e19fc1478ed8870723540ca4367ac5a06d21a9c6830d3502360468eda832b1a141e3819506a31a1491883c7268254f40d5c55f09d102060da925709be020440b87d7237606aa199cdc71f8a0b4481043219bd2381c19d8df6863b4ef4548431b8e023f9218bced5090a3b6a182c6db03d6200a181d59b14390b4e35d8ce0856f162c0cd90a925e50a7e0f88ad285272d0c03a8a988523386409a8fe8851b544463f428ba2a62b42142cb55183d0a0e370839c80cb01940ea426f80ea2a3a131c9f300ea26ca12cc9c700ea26aa11dcb3f00ea2a4a108c367143d06be0f48b32835b0da454641a39d5e35b409f8cf6830729bc1e08a3682eb287c5758ac50f822b4a087c7c1144d034e9ff84628113047c0b1405b80ea0f3c67f91b515ad00e61e19554805b04f40a18cc8805305046a5400180b634e4000807500523f540d6802d05060a4479b903912a6180434686931baa40f481a80390112384c17a8f9904b218bc3cc93e0811317a403a8053016a12cc08787530e9e1ffc3d1831d01ba13842158626805b06b47ea805b1a72000403a8029005a384c181903d011204c409f81451baa40d424d895301fe1a4c79b82bf05c240e42e780d31f3102260ba8303207a103c34e815905ea00044ea85770996166440a87ef227a3f540148f9928fe3754100849b12a603fc2aa926b13a500b60d68fd51a72000403a8029027206bc81e8183063e1e9c3d187870e7e1d3c044903912fe4b941088f37005a23ec6aa82850345084616d90be8113014c01485dd0d2640d42598089021e10ac21a80b5205a375424f92f6835f04e4029800100ea) (ReplayFast.packedGroup 6 0x20447e88ff0aee21041a88b5281030f4c0374077814a0982037c031002e2cec4af896127160d44608403183061b6c040806f002e15dc2c2853524ae4eec1b381b5085e1ad43588b290c8a204c40a881703022e8c89e87d71386352401880d5090a11ec24083050a2a01dc516923903622c9c21e8b0880ef13ec28b93bb11ce238c03b8b0900ae0dd46564077870a164c03b88948307020400b8182810345c40da881311860ef2037c55b010207bc037408183de080490a850e80df3044040806f0aee54149c08edd0a66135c3368bff09c6302a100c1ef0102418c5e541ef8ab607bc0409173277a2fba0f7d1710103005c0408b3b0307230c5914081802e020459785770402150429a882f102a205c89e880d0bb6462a040c18300de15fc00b81ef27762c9c0408a2c831703d433284f30ff60ee41aa95ef21b20eea037c53500de12dc0c5831904ea0c640c5806f096e14d4b238817101a204c3fc924b07310c660c5806f0a6a005c2bb89c5167623ac2788b3509e62c8c35b85e506d22cf4add86f709a6190c1a98b36831714d499f806f096e005c18c819503150c6603781838a8214d418c406f8a6a005c03781831676258413ad505032a30420c1c18300de20bc409955b04ea0ef69258927073306545e54275aab6005c5914183802e01bc29a8899145e065413a406f8306217440990ad25e601bc0c1885d102e46ec4068813002e16144e584f326ea4b149648b4908763314515406fa2e2060c2bf86db06ce190caf880d12c52161442e88130aee07bc40b91bb101a107400b8b271036261402b806f165613cc1ba8a2b09a6329a0c1c0170732060c45185cc873345c429a80170aee2244481819514710c8e1de83e28633420c468842e850b0b447e54275aa0a29c210dd3dd1731082e9c589f0840716b413a418b83162d4a100c017146e1074597418ba4822cba037c017138610744d14017802e052403a806f17f6062c5da8bf88317005c0a4807511862efa093c7b1084e1c52037c713002e052410d85910aee01d44a582010a6a0a14098818b102a205c406806f177e082c5f984dd024d01be00b814900ea15dc142818b102e203440a81310a6a252c3898201129e086c5f884df177e24b45b8820300de2fcc093c0d922fa15044e6972b03020ff496f406f8a8216040cf859100a211b4a32866109ca10942548bb725c6105407781f5004a049c04a842700de01c2101c017029201d42bb821b050a062c40b880d0e2608045f8854109be20543f781310a6a2fd41018bf309ee565c06c846708b20ff4245866d2e56190c99186988407005c0a480750aee086c142818b102e20344a58713040216045df8bf1125a2fd42a084df102a44f440991610a6a253c4a68949033e19841018181038a0c8c1b493250da61abc35c86b30c1e5cac2ee83fd0cda19bc23e843f0d321eac0398497063227d40e48fc0840715048ce85070d5e0ff41019390850b005c0a4807512961c4c100821b0aee27cc2f8894f033e08a44a5916b212e0d842a0858117e200ec5fa946109a61304409881527222fcc0df92330fde1abc26683fd2e55080600b814900ea2fec00b814900ea2fe42f28bbe82431364a23401783d605242bb80750242005c1008883105e2c7c40a855512d5080629a8017024207ac0a4821b0b2215dc03a820b073220bc4098815102e458489e880d099205cc1008663050a59643578b1f264a2f3a142c1eb00ea2c7c142420183d601d458f8cc304010e662c8821b0242005c1058543029215dc03a888513ce27fc52693bb24820c945028a070b0202e47528989074a198cb2c86af2cee4e446dd84812009082e2a1855109de15fc202919b0aa61294ae1892b0829080603a8bd503de2f3a00bc12103d605242bb8075002e0904122888312ce137c1058b1f27d220544b58173227a199410080d105d9005e0a4821b0aee01d429a8017105e205440b913d101a13240b9854108e602e428585810cc6400438386af0d7a1d8c1cc86ca8a1720bc40b880d102a44f429a81eb0aee01d458f81ff030217dc9dd85d7183911ce10d8075029215dc4178815227a205c40685350a164eec8c585d10ab1080e1b09627087d005e09081490436067c2bb8075110a279c5269241277615045038a0501723a9480083a50cc659643578017272214a45ab84cb08e6080a2fbc1eb00ea2f5458f92570e362f3a2acc075228a309a101ca0113f904860f581490436067c2bb8075045214d42ac9199024206042f8896f0bee25acaab8815227a314c10145f7a2ee4e6c1c545f189ea291a2acc21b0a6a08a40a48075007617c42ac8243048a259c4b5896f2aae204c91988c7262a04148d34559843608a401d80790a8214d40cf916b03d605242bb90970716236c04f8181031a156408d814b02c6132c068859523be20522f8c21b045200ec0a4857700ea13cc2f882471252259c4b7946109a6205c406892d1212027c50983a51fed17c6260821a8bb706042ebd17d233917460c08557a4aa4c922aad13d2c0650aa285c90317ad14169208a06898b1aa4178412182422eea0a4c1492d06086a1cfc9e91fa9052610d822b0aaa0e1c2ab81490a6a20bc40b880d073e4c942c085410d5e273487e8505161d0e7e1b0822b0d9e1abc4aa83c50ba213141a68b8c8293155c10d8555070e))) (q (ReplayFast.packedGroup 6 0x43c56e427180da2c02107cf0f21fa336a0f1c09503c503561dd80d483df025498640d58ab603545818acd03070da41dc8ada829354ccb1b40d58ab603540a480d30306083c11581ee841f15d41a8834e83df08042ba819f213648545618ac70a6a0efc26f9410838b083c1bd40d58ab6052406981c500ef2a5c5818acd23aa0f0c01c80d506d221bc29c91c115e248ac3128076838b156c0e241ad835a07ba0e2c575118614d40d8cad127ba2a320c9c39d1355060e4de89b3277626c20a4c19302922ab40188b88829307140c981b104e208ac0a4818284e3064c1e841b18326156c5578aab0aea21045504193838a09c40d48231032613f41c141938362071413883e101a6156c0d48193021e0d4c26d8b0286a706a42ba8351a7760d520c9c19315b509c60e282710ab60e0c1a8822b085d0d4654b8a99151a09d69dd8a8e84e307140d883e101a6156c1c1827106a22c1456783c106fa111a0d8c1b100620d4c03641b186a606c41c281b106a60d9c13a8a271476325c57d937515e509d613a85751082064a1b3c367137d09d64e08b050aea09d20d8c353038a08ac0d88a9715362a642ba8841151d06c60e28353045606c21ced38b13810d4e0699538838b034c1ce8473038a2aac1a9846c838b00c4239839d038a285c5568aaf0a6e15d44818aa088e70e7406983d107930f241f6446d85aa0f9a1c2ca2515b626f41c28b0288cf0b54768439d81a60e721a9c3c507a109c61388ada86a30d445818acd07820df480c43518aea4eec9238ad084e32b0c1be830483e30f1406241c584e207143aa81f10062034c1a883c900d90d46486890f06a10716233827101a6071446b8a9911b20f141a8c541018907161b9835101a653dc1a981c486a30d4456d43d19e8a00c41e8427184e2119e06994f7070509c610380d329ee06c62048271266606c222fc57322c5061e9de8c0c81a7034c0c38057004e0eec013842707fe1166138846d27763c8221ed5f700d9109e46a88c1277623621f1d40507d5061e0698027030d0ef62ad82c6830f061c1ddc55b070700c4036428b821e0ef4145846715990a2e1de83bb0aea491c1454187830e0e3a107c57527762b449238a8c838b2b341dc8b02831709c429a818b276e2c14a018a9883172b44546957d158d061e0699675030e09c421380d303fa062c5678af31532538c496418b81a608bc1b0857527762b1c30c889509b2062c564418795b62b741c78ac301a60d840fe822f15aa56ec26c818b15ad034e21e80d3070611640c383a30b025624036418787c6015c0c381c5226a156c1078c2e838b06a40e243e386c22dcc7a2847307c60f7c1f28d0308bd11ce48783bf032a2e2a22cc38308f600c21c1c43d01a61164555805715b60e0c2334459887a0d8429b845900ae11f41d186630b020bac38587092b124c8435f8473065a1abc19287c11f6e27043b4906b028a3fb2239c6d70d5e23042398ade88fb116402b843d08da1f042ad93bb160911b64618adc88b310f406989ad154211641d186630e121abc23695f727062aba236d1591511116655088ab115a06641b08aad07a215d44038aa508b2118c55744598792173ca9e443d887a0e8c236845908f70e8c33187090d5e0d84b72446d887a0e8c17580d308da2aac1c38a2488db0e8c33187090d5e0d8423683870b021afc44785352b124c8451486d708e750ec5ac861f26c911b61b08aa1153e14d4367884916ba45849dc8b55151257dc557443d81a610f4018846d070e22840ca82c688db10f40188f45148a08ac96682c688cf1f04581445980da4a5c76841c5838a303221ec427085f289c5128a1b27762872213c38703e32a845568a9f27762aaa069c0d30ab607c403683a30cc61c2435785770a6a498c2cb4415802e01b21d0d38b138907c6135838f0ab6034c1d1836103e208ac20486630e121abc1d08415152d0e862128535077e31b20f8c0d30ab60e8c135836107d60ebc1e284090cc61c243b286af05660bec34b860f084e2a5c5668b0303e24ee419286e10f7643d41d044278a6a1b444249161122e109661f8ad0882b4ef4566440995be2b6c9c58a8e85d700740078241048a55cc07d866505d50ef650a8a0d14350a2e1458a9a877712b454d43b9877e4e1c2899270838b29b42058bc681a7034c0e283998ab601b21c2cb550a7a197443741c581a62b6c135838516062d54437880d247a2bc429f8b0115b62d54437880d11a623541388acd071e4f4411586b7270e0714b69438581a609ac4698271071e246c115819f0812161a1bdca1d15be5894561436783264ebc4e043538aea4eec1a9410f960a043c5674355943613a45684275945214dc9c994ce832728744d9827515b9034e2ad803104d60d841c7835106aa2c1446c8acf11ae4e2c9c38a9903260f1411593e70812034a1aac03106a215d429a93b712062b421a9c84115a10d46018834f95ba230c561430595ba2b7c8d68ac284e32a5c5808adb22a62b32136c26d060a09c424343199fb234f409f8dd884db0c14683826d1a1d0c1669282711e150abe24a837a84eb0abc0da4261960a2a646478a268403230c56841ef8a6a49c20d8c5350b2e06d42a58549069e2c120c1cb6b148a2aac2058b8881ab2c0c512915b1601020600b93ef118628da037d09f1e1d00c60378031002e) (q (ReplayFast.packedGroup 6 0x9ec46a933d08cd080e00880230b86007c00c82cb11b2005ca85938b0336267c1019686859700e40188353060a233c2ba8535007205cc03c82cb099613b42ca8879102a02a4378430580f20fdc1fd830486a701e400883fb07f2007ca0980f9096e139c44788a9191e577446e43058afe0c12165c2cb00f10a461488de684070414101434f913a01d4447432790f201d4442430589ca1292177cb8705de05ca165c68708a10ade1709290841b0ec4192820d07ad0a2e29a821b87625aac192820d8f9a1f4c3e19191056e165a08bc11702c506564828e9082e708340ca821b058e083405c8075246205ca10dc20d00ea05cca7d820d00da06561068017032a2c5c2328b1900ea53ec0b94195841a14d4b238813215a01d40b9938b25e60654a7d8ba4832b08342bb85352c8e205c40686950ff201d40b98913032a086a106c28b02e608341d88ab285170a2c560919f0419083e1d583ee841b083c55e820d004e1a5445896af032a2b02107cabd1566083c2658173041a22bc1d295ab15160b2cb548a4714310b2e10695ab15161a5484a820d24ba53842ec420f841e14dc2cd881f0faa46040b942b78a9615241cd420f82e6083c5608a19056e56ac54542b7a3e60832107cab102e6083445794eb1432083c2998ab709e22ae42b98713041a4e0484a8a8a841f1c4c10690950b364d1c545420d957a083c545938b1582083411a828b91620652107c20f041b0a2c560820d056e134454542b7956626bc55e8c6505162b0429a820d25e60adc856841910264cf4a978ab885172af429a820d135e2acc5aa83bf10e24644a978ed32c922ae4b688ab6841b2af41068abb135e135c55e88b115660a2c5608b5510e24644b35428b832a05ca106cabb135e2af426b820d15825754b35420d935e2aec55e820d15162acc5da869513c23b12106c3b7041909d67098219204d083e1458abd0a6a26bc55882751572596c40b880d2376083c1158a1914d6230c64b932503021a548738ab6841f0a2c55e89af04ea2ae4b2d8817101a08dc558853511864c9434a86af0ee627340e483a5041d09d61458ab1135e2af413a817315660e94acd93bb1582538434a42758456286464b8274851701d400b8173045629445ca840b087a1a5213ad375156d09c600b88c4844724a403a88b483fb242403a88aa838b071409a813d1b81071670481431a9906b66be8ef11d7a09320c1ce911d6e0b04753414986863b7a097c8152d422b7a06ac3f301fd01de1fa80770a39034e1658f7680ef030496d403b8a6e14cc51040398076035401380d300722b3403b9459070501de2ad803b00722b345968bed01aa009c8318bea807300ec06a802700722c0403b828b169d01de01d803901aa009c138803b01aa009c01c8b0106a630340978a82807300e406a80d328b200ec01382c7030500e601d803900ee156c0a48223035a15f489a834e835b2a5c91f8ada8293156c01d812180da2c0a03bc0390076035401383bd144900e601c80d501a60d4c01d8027058e01da01dc0d5004e052401d8031159d00ee06a8027006215d40a4855b15a21b640a48121143614dc01c80d5191e2a34116803b15962b0c1df91b909a6133c193414981aa009c01881490ab60484087414981aa04840138031035a071413a822d01a60804b6a8535029249c41bf8a1c838b03540138031035a048410381c4835b0354013803101a6516422c412181aa08bc01c809f1426009c0d6944f03fa5a3c1a980311586048456788b9060a0ebc1e0811515190c165638ad1159214d436c9530835b03540138039045e027c50981fd00620d4c0908427060a06b41d78781077e2a3a0d6c0d5004e00e411780d3013e0d4cb47818b03590c16090940306d20c121a9c0d5045e034ca7b435180da2b32145c55b01aa034c116835080730a2c1cc8038851700e406a80270061062e0cf932a807300e406a802711aa2c045558acd06a6156c1be86b716061b3c424916115b654ec1ff8a96807303542f580d5004e156c1e883730a6a00e414581fd031500e656e8ac315be00e4547435381aa14f429c8a2503fa2bc20c1c0d5004e2c04069945903062c0a0d6ca99151a06b454d4121960a2b4456f8af515fa15d48fe909302410d461e2846c869f29b442f8b38824715fc70e41178246045a193cac7299a2b22040c37f2c960202175c5812b0d07a6568801717d9064e2a090d90be6553470e40d5869e064c06a83a301a61834118419381aa064c0f494fb00d907a60c9834f0456035454b94fb07b9064e0f480d50746064c38585810aee034c1f483af29f60d3c115866305d64c8438486d70d5e1afc635869b09961664409881722c2203438c8fb5166107a606a81930746034c1f483af03d2232a0c9c0d50746034c1f483af29f60d3c115819308120d4445388a9153614d448189170ae621c454a866323220c9cb248a9286a30d3c11580d529f610241d185350e16198c17587090d5e1afc63586970c1e4724212434f81a653bc06a42d39c0a07c61698139027e354a0ebcbef030f323c59740d581aa061c2ad834e830f07c406a80d306a6075c1e4818683e3035406983830a82235c46c8c77045607c20c3c351030e2d3a1a8c03106a10d4e06a8acf00622faa0ebc0d504560d4401881d7169d0d4656795b515310d3e1388031021f) (ReplayFast.packedGroup 6 0x2762085c709001301ec0858027001201ec01c817304e209a46278e81044208f41fa422180f6313c01c8173044203fc086824f0c9e386c74787010df655dc28e4271807205cc619832b150230c2134c07b007205cc11082691d520cf419d8eb51c3e1c0403b4269807205cc110800900f60b34482807b007205cc03b86fd0e0a093c6188c411281093e03d80770dfa00e40b980ff021a4464628910a80ef00e403b8172828f0c944d9410b807205cc08593cd049e5bea07fc039004e03fa004c00900f6051c01c928b01fe193c06f83b7008a1b7a004c07b028e002401c93cd04e1002606f8039223603041db928b0b624b6c0048269006d0b261648eed1dee0ce477741478072051c85f95ff27ca27620a3c07b059600e40b983f500720f140a342cb80f60b2a1e8c9d5002e26b21e4c0bf23cd0f068188f2f059e3f2a1dececd1d0a0b3c75642eb9436298c53280172869014617b829d0d2d00c6018805080230044175418b8022062a093c011024d0eee008891e87730044b4e43b7802214321d5c0110b7d031600880c48067004401943a58022114a1d1c01113010e7600888e8873700441ed4399802254f208ac01102290e560088482870b0044752437f802246521bdc01125590dd60088a0886bb0044293435b802257e21aac01124110b1e008894484c30044356424b8022547a117c0112a31083e008863684030044a1d41df802250e20ecc0110fd106660088b56830f00448d2410f8022215a048c0110cb1020600885c4804b00440124051812200840368a25159a1f0456d403180620f140108017021e0084048801700a2485450d4051812208b401c80212c4a4f241d583e6806300c401080910b7201440488081030e07641ba81990aea16241e78131036a2104b708813102e2d7440691bb26ea4b2453592c515260d7440d8a2b087613cc3d3831f192507662578090830f323c04840818102061c048408181220084b12808104c102460488c2f160a005c5a98021150e592c5f7409181220b1c581409180620802028c051185a00c457e4051812207646158afb002e01420ecc1d915f217ac8318b4a83b3024464785eb00622a520d0cac9002e2ca2048c02114fa29fc511801720c628ca028cc2b15f64dac5a64021845e00841c380270072083a010c0210022077c02884f3045e02440d080ed03b249ec3f241d98022077c2bf802706aa07348f8835f22960f42048c01103be15fc2a0802706aa08bcaf38091039a0d7c48f83d0812308bc0ef95e7012213cc0b48051007205cc1258c310022031c0ec80ac849708bc01c824a83bf0d6c1178541004e0d541bd81df033e0f421bdc01106b6150406f818d29fe009c1bd435b802200e42a0802706aa037c1ad837f070a04541e84385807205cc1ef80e086ff00442a0803906b6037c013817306a63bc46be80c116ee4484488837b86aa0f421b6cf3106da3f321b3c03917350d9601c945102e50d561a9826b00720d54127807e86ab09ac11783eb007205cc25c835505f2493a1aac03902e612e4a2880c122320af417d861686a7009c0a6408586ca0212193c235064e3b1a1a7cf0b1f8a0cd47db4327846a14b2182ccaf18fa0cd465041499d8e052474842cb80720c12111c94704460b2a18dc31b1b8a0cf46da431b866a0d0c6dc4305986205ca111c345067e088a165c9d108510b261648f89066a3dfa164c343067a3de2140cce105a2349213dc0b11f660b346db42718a3a05ca123c03906ae05ca0dbc859050221d40db8dc5067a35ea111d1e11f5907e6331817281bf00840fc80df1252088c44d837f118a005c9fc88ee844700840fc80df04e207e401088ef044625ec06f8535125223144178815102e44f4406917d18c22732111c02103f224a446180de84073a44760833d1dbd07e60f380df00420a2c11141e780ea22f204ec09d0c51037e01080de81f309141209573274a05ca010c0f904060f7c0f3803902e608841228241086222cc67d8c49048e00847858f77067a0b2418d8fe88043091412088b70482008400e883305820e5437e849118fa256445e856f002e07e2123c2450482091c78c8f8105823eda101c1e701f200e40b982210482091c0648701048a15ec8558545066a20cc7a041e781f2053601c83aa81f30914120803902e64e9477885af0b7a03e4335849f03ce1704a18814d0246485a0f3c1e701f3009c07c41e7916a00c449c40f9807205cc1228241001e007407c93a481bb157ca0740ad802209149ab40a99f8a3e2c162902080ff042c12b804705dd01e624f812280470cc419786ab0e1d007e5e980751599006604781e712a900461fc8079103201fc03c858d0032004437d85810b164cb2008c07f0b020fdc00880231cfa276200cc011003e008c00c80a929ba00e42c584768153004400f807f12a203ec054866305dd02a6008801f00fe254407d876102e501fe06e807f12fa01d446c407f81ba130c29a807f00ea2304054908280ff03742618535015a0c9c03f896d11922e8c4a7407f860a080c06e84c3096e0d3c29e807907f2126cb10807f0cda041413d88d92b7e204c8b092d30d16237213dc075002e065c47842038afe01e41fb908a81bb09ec101803902e616ec2d6866b2826266446a898b0c8e03741d58dd084f7080c01c807900220fe400f830501f2))))) (q (q (q (ReplayFast.packedGroup 6 0x716177846700f904ee17783f9274904de0e28da31bfa04dc7de40cf8bd25142016c505136900a60148d41027600b46724029819e00a225dcd351a3a0b3c68042db888e0b6a259c24f094d129600b8aa280d302f4034802486670ccc231c369003d10a66dd83371ac50cce231846d07fe01042148333052a0a8c2598fe5097611b41ff80410852118c1998295054612cc9438fe1094a3f7a25dc46d07fe0104214846306660a541518d25096712cc1408d4489674a1c2598de5027e3d8c8288155209512ce1688de11bb60b44258cd671b1912966b38f548947367c1628de489230ccc1f2846d08c611c66b98edb05a23ada199c46d08c60cca016d0450059118e380832887630a84b80433d8762572211ec23d2dd90ae650180171369000e32682b9106a000c3c388808637160438342c985920d0c19a8c9e859331ec19c8c6e840b32ac19e8c7080f33c3c125885900f2030418d80cd12ca31c495d83291e1d01e642c8f0f049608141648c5f058202fc0618c7108364aec1d4802100f25bb218dc2cd063510de2ef89d6885f230c00f440b8a5a3b1a1d9c1c7046d0e961c5838d039a0ab21cdc4bb003d04ee09e813719a5033e09d80ce8053380c0a2802887330c3400f437f9512052c551435980720e321a6c3591ca10c3e14695a28603065400f409d813a3c641809006861b13ac7484301868e397a141c0752b362c0a044c089023e34aa125c03903f20e9a10fc039074d07de0a58ae683d315cc1d941a1989e31541668c40830f0aec040416b831a00920a5c075003e56ac9fd401f82d6052c00f416b829605ac0c38bbf07a62b120b5c18702d6005c5624187879e0e9c1b783cf030e06840f491b5025d06861e7812f030e081c29a96ab0fa21f4c40691912192165c3578573232606820c3c36f0a6a21ac0b5c14b0de62c920a5c34d007104be5618075177d033e8228e03026636aa044c22906fe022201dc22107dd0056279811f002a0edc07a81670076005486c842e80c30bec1d2403b854a1a7a00ac0150cc200ec94395e080774a1c27980150cc2160c01380dd08da115c3874015823e13cc1208015045a02cc0b4816b00c2052a00ac12f00ea005c611803b0d0e04bc00b807509e6047c1d480150afa033c15982fb184a2fdc61083bf0b1238348128cb109623a22067c12f0afa13cc120801700ea047c1878015019e30945fb81eb030e0e941d78282830f0904279811f061e033c1bd814b0ac215ac2b68217094a061c183414b89e6047c18782410296087c1ee84c50a8d04be1208015025e13cc5748a47086e2c02097c12f007613cc08f830f04820bdc067837b06020e9408785610ad6061e13283dd098a128a067c0ed03ee033a097c11f075200ec00a812f01da07dc06782fb0a22409a097c4f30482291c01d867b023e005415e8307075e04bc5738ad315d6118c50f412f830e04bc5124187ad5e28a4b548ade80c301841cd403b89e6047c18782410496052c116803a829713cc0b480ed029500ee2798241023e0c3c1258015030e0e64076814b0452124434d86432232127c9d8830d075e00ea1ccc4f3023e0c3c1258187002a059c1f582970146027c34c86430caa0e64238909908160ebc01d849195ce2894580812f9606559cb52403b807604bc575916f15d104be21b85752b7e58bc0974437886e2c121ccc297088e0c2a187c0470082059a125c4c504b6178c34c4187802e01d4279811f065258cc6108e13206a12cc81e414b8166052a00ac4f3023e0c3c00a86850d321dfc1f3401581e603b408f84f3048216442f484a1098a1244125867d0732061c252856f002a085c0a5424b848213141bd84f3099a133c125869c899f047c2798241094a005404980712602052a266c4f305321a72187c11f09e6059c02083eb0d0a0c3c34c82970989132603a8017184513162f4825b076d12962c893ed048200941cd804f09490afe6dd8d63067e379a104c20905e1075e0eb8a62847b0afc11e44c3857e2e6a124c2bf049101fe15f807e835b0afc43e4173857e06b2008c01102e50ee61dc8172898313140b942af855e05ca01cc03902e512de2e98172895f0afc97744ad857e1382245c2bf0ae1035615f80d4890f0afca64410d857e0432241c2bf0ee511f615f92da88f7184c0b94477857e31221b8c2bf06e1093615f824c88e70afc2a7446d857e395a233c2bf26b1119615f8a8088b30afc6194453857e2502228c2bf132d111e15f9574887b0afc446443b857e57fa217c7fb02e510a615f93e4884f0afc8834425857e4c9a20cc2bf2cdd102e15f851888130afc49843ff857e4e7a1fdc2bf2aa50fe615f957887ef0afcaa8422f845e05ca1f9c2bf2a390fae15f94ca87cf0afca6b43e1857e42aa1efc2bf25fd0f7615f90be87b70afc85d4091812205ca173c2e702e5095612a817284bf0afc12f42e385c605ca16cc2d902e50b7616e817285c30b840b940f781ee05ca16dc2db02e50b5e16b817285770aec0b940ef81de05ca12dc2bf04b5095e15f8256876f19940b942f1857e19aa080c2bf02010af615f82bc85db0bc40b942e985da05ca165c65f02e509c6174817281d703ac0b942699f7e05ca127c66902e503d607a8172847b4b6c2bf905c84430a84000410b801200e408585ed29920002085c039217e042c2f4825b0096) (ReplayFast.packedGroup 6 0x37c154803f02ea006401280950321006601f801f066207ec307817903ca0b941b48511038e08dc80c816100310d46118835102050d9600f83290462040c198834f060a1bec381824b0072037c0ba816b042208e21a8c6010df6092c06f82bb06a90cfe12582e8853f0df40f541fb802e07ec22041038652040c00f41eb803e0de411041af853e07ac0d7429f853e2a420f2c6fb0e06177c06f816f03ca06620b5c18f02d508e61258f292036069c11c84791fba1e1482a87a529510cde119840a8653007c191ce7b2cee0e6a18ec64d218a039212fc0470bc6097a181c7c5072d06e65758ad303722a42175c31d15a50986130801e859b0fd4497847c85931104581959b15cd05d682e8174857f164415f417581960ba209bc0df02f2085cb2b81e3077100661d780df003e0f3420a82f906d204dc00c8a4702ea1dd41818a28857f007c11a8c63189e0d0c62c427b833e0f32108c3790421098612c814b04c1095eb788728816302c45b242058592081464d4155882a0884550959b155d015e8018057094637946ea801f06664a1c6f382bf04f6376c12f85ab0bc6599c6f08dbb0672371c1d882950962338202bc2d1058640ec7d4801f0666414c02b804b2ca2055202bc2d120764a1c825833320a6007c1618fa904be095c2d585e32cce4144802833920420ec414a8d4500ae3d8a13dc01f009609ea15fc01f04ae10ec13dd651057d02c613d8e5b107e02c416883371aad09ee16682cf1b860cd413d42a3866611b4177416f82de1c82065c0cb2149054e11887010df6037c03b845705d61afc35e8b5b0c3e0a8c1aa82bb02a50bae03b838a85cb0dd405940198032270214ed0c1104101de118870106c200e424883e500ed054e118870102a60ba203bc02700ed054e37d870105ca1a5c34d82eb02a60a72175d11f06150a7606f838b0d2e187c14e835506161904b8242e58e021bec06f86810cf60d5216fcb7900ea2aaa16ac241048a01f2139c29729890926377824884c30ae44e393bd13e500b65018a07057200b2124c9f3140a280c15c9171138d08c6194821e845701044214223808e12ba037c38b00dd05ce1c88907202101be0b9806f004108862528b7884172dec58681b916e10556802833f1cf1053600c8a0700ea270209dc04705d5042e2c780b91311033e7e48d1d1f9a2ec47a7405f80be0092016d38b04b1006608580cf003e1c4c0a6813b002e1f044d080192b3600b20a6c10b2806007a09dd2411355042e06789b3002e0e82067c71305aa26f203fd59b003d01e614c83e680a7261c09c80530f5a1e7202bc13f02a9003601c810b001a08ac0a6807900f610bc02b400d86a600e410580cf004e0084124943104e201fc09d8c430bd2097c110800d213e088a0a6c7bf15f2036c4de410b80f2082c11583e51b8e042c01c814d0456097c006807900f60924172801f0416427c214422b8072082c0678760829b17a4085c0cf041610c401c40cf841600e431a810b05e205340678038821701e403d822b078a0fa401c8581021612b202bc05704e62bea115c63500f2082c01c823100f60bc42f4822a84630b7c31a80390bd20bc403c8261090608c2130c63500f2082c19185e904c201ec1b242618c6a0c8c2f4820b04c10c8e01c802705e1098601c822b865251420b9c17302f60336787802080f300e403c8329045618d401c807905e217a4105837680f308ac31a826100f20334005865b05d60b7e1058364819b0b7c004838718f101e6115863504c2032c066800b00720fbc00f82df00d6116403c82c9257508ae01c822b04161d82175c25f007108ae01c96f3004e0ca2085c2210215082e01c822b0916082c9cb84b884570004105c0ff0652092a0b9ccdb004101c628f852300e1015e13980db137d00c62678ac48043015c01080310072007c25c40578062008401c801f09a50086018817300ae0d84105801f00422c241918b608043008401880390622007c7ea41b189365bb20b9c031007205cc0d884830062156c115422d801601aa0b9c031003e0fa400f8021026200c411682ed02e60f1c115422d806200e400f863506ce5142115c0310706082c5618a8d174e2b420b9c173007106c601881b100ae082c0108131003e08c41f741b1804200c401c820b036208ac1888131003e08c4756422b96d62c242168a3c82e7030422381728417082c018801f2d6d082e105803100ae007c306420b806208ac00f83c5071e0fa203fc07f04e1075e34982ec836300c400f86ea8063133c5628bd3002e00840988235003e3b42010c021099e2f4c01084cf158a005c5928def105d008610583e30ab6009c116802106a2075c17585750a6e06c4018835089a721dc9cb87608063008401c801705d621740eb88150ca600c21f1c01f07c60fba105c20b138627b400b89b08417133c4f384d313de53ec10589ec89a726c426789e720c6156c4f844d1823e02ca267c07506de133c54683cf160e04ba267c07509fa2b441e787f7025d11be202919b1242487435e846f01010e7e1cf8eaa831708a40c54427884e092a100c0df040106ce35581b2899b0544b824069848601a21abc35705d1098615e803882571b8c06f826102561a9c3b1427f858a09fa13cc27912750e5606f8394898b1ef428842ed9afa0bb2138d3a504e10f761ee84c5094d)) (q (ReplayFast.packedGroup 6 0x24218403581a20104b4080d3049602c412e90d90b8e039406c806b026201dc057803519dd01de09880b720a2412c37c904f006b058401a406b81ca039c31680e3016e0104058825d0b8e436406880d30072061c03b806a81cf034402080d30072038c1d980b12a9a092c00f90531cf20d140c3806a81c70394068804101a6092c05890d904ba171c06c8034815f18b418e40359db63b543168035090a02ba06cc04101a2034c10f80e501a20104069824b0162436412e85c701c6039c76d862d0072036405b86ef21661942073c0e30162034402080d3007216841ad806a81b301d406c82b9046a0c5a071c0d12d020104069824b0162436434f81611d6e3b54098807501ca010405890d901a2034c125803501c6121467781611db5038e05b90df01c5039602080b121b20344069824b00725a040048fa91eee039c7d0803501d203fc07280750206055c6fd90df2cc5040e00482b9046a3a9a07fc009008202c4aa68fab1eee03440698039003e04c409a8ea71bf655a41d981d31c860d1403540e581ca0a743a440e984961a7a073c00901a20104069824b1f5211e424084851f4651e47d040d387f6009a058c0d10542118c03540778082241caa6835b038e01dc01a8485218e193203bc01f209a0d1473b406b80123f147c582c304960ba48109681203a01ac86c872d203501ae81085c90c5a09ac14b8f590bea09e413f842b08f21d7c7ee4057803e225c6b140518542039a01bc009139e20cc3be40278012015c7f280d31b650026013800900720e2c013807700120b5c00c881d05ee0142013c037004e002416b82dd0072037c05881a300d6006415380ff032203a44fa40ff804e002416b806b00320a9c0588039006e068c16e8229029a0b4c074c2f9063101ae01380090162067c16b805100d60bdc47940b1816203a401b806d0aee00241188039035e009c16b801f105e205489e81ff03022734b3b830e81d300dc0048039056606e2058c037034901de01b800900720acc03b820b00ea0dfa03bc009007200dc0aa801e80d70bf417d8224804f08c40138bb5001200e4013801f082a0b240138415001200e415981ed004e1054035801f001200e4108807703162b7a03bc027082a0c24035c0090072009c00f8a1d257a00fa028c00904961a5a013c00904620b5c1258039004e160402881530e0e1b94197836480a300240138037007208cc16b82b3003e006474581a504160ac4858817b066d00de11880090496037c37196590d7e0aec0cc816e804f009c00482d7007259dc1c68102804f002401c823305ae0c02004c457001244640048037004e08c4028822d05b50146004801f0e0a1c0422984590409009e004802707f20f940d08009001a15fc01b8452804f009c004800d06661b2403540378dfa08c2013c45907ca0c02004c231001201ec05883870b02009c07f80370e0e106420d952d07e900de013823101fe01ec19983f4804f08c400480b10b0201ec1ed80e901824e3c20c921f00ee1a6c24b85072aca009c0288037021903a6118858101d20fd2058c23100f600241f682cd0b0603a41b38373003602c488684730e0d02c600f81b7060602c21b9c231059a160c1ed800900f60fb41b384ab01d2007c20c921f08b2140c05843678462160c074938f05e60aa421e869a81d30f6c94380e9095603041f942cd8462160401380ff00f60fb400480df003e0bec22c86970c46187c0ec870706660b3405840158466005411b4365803e08cc101433b9a4e0cec678435b80ea0da41b98b628097012c6b242698b6616ac0ec826886a3125c02483f6869f015c7ea430581be0f340a983ba8607140c3b642e583460a32155caeb07862a420d1c51100ea005c61283bf0881044e2b08990822307240e681a2800b0444002811281031af435f808084732ab400b8b888247048c20d420d82d615040f141f780820fea001c5d50c5a000a0f7c1f708a907b6288801f15a62bac192830316a901fe40e82ab15462abc03f8aa083cb01d45a089931665023e047854b22c506960a58075003e2a3cacd8a9a832302240a6418f80ea0dac1eb87d32bea464457e964923362bd20c5c5370419061e0e982a1071105e670e9104810b13bc0424009801208c20bac5352c920de489d406185fa0182042c53f08de101430e9644807f287c00b8a748033037c00f80390652040c198830500320cdc042832702ea00fc0dd81cb0a0606340c7843709ea0d6a01fc01f065200fc08141758462040c37d824b003e0ca419883050e0605d2042c01f065208c40818331060a1bec381824b02ea007c01c832902060cc400c8337010a071c06f930d02d5021600f803f8662102a00cc01f065208c40818331060a1bec381803903f6006482e834f007e09ac04282110a0608e2042c03f003e0ca411881030662006418287030df6417406f81ef02d500fe06f83290032007c118810306620c1438186fb20ba00fc022837b09fe05ac0c585fd086e11bc350403f8652007c0818331007207ec2a685030dce0d9200cc32902060cc41258039003e0cfc1a78351003200fc04285031e523d647ee81ed203500fe19482310206007c1988305067e00fc37d87030496037c0ba816a807f177c06f81a50d7a13fc2fe818680330cfc1a8801f065208c40818331060a1bec381824b0072) (q (ReplayFast.packedGroup 6 0xd400480370b4a014a01bc01906b1007e00f8181008a000c013801900d6037c8a5822f006e00e402b82650715015e00f8181008a000c013801900d6037c8a5822f023600dc01c803500e20eec1c640458006009c02284d1065501160018019004e00dc01c8229071900de00f81810651007e00f8369006e011401382070032092c00180350012015c029d0211a5a3e2c08f8fc51c1602ec0294057a1fa08c4125803901be0e340e8886502260c1408a4045803200e400f8369004e000c735838d0452388a01bc231176a009e013803700322a3c01c801f15220a2c0f74037803200e4013801f02960baa013c0190072007c03a802716824ef422040278a6a01d400c8039003e10bc4178817101a009c1498b3303ca10740c085571461009e118853514e6060400c8039000605944178817101a155c00f401988ae0d4c001c0090006006401c843101a6009c19986c90019006601b82350032105400f82c9003e0da41d38037046a006420a814d000600d40d18057008a07c410c831880af068c20a801f15a6023c575404581be0dac1eb805b0fa64644042964907b22bd200cc003006e08d401a801f00320b4c15c826300ea0a2c4de4019806e08dc11a801908ae0864a1f804501721c8c2908037046a50fc0018237006a007c78281fb03020da491a8dc71a5a3fcc09f8146808b08540cf80df03920e2c0bf8255024900de0048ea7000635cc00f8231006e00e40468c3105861c041fc839f1dbe0d1471140378462115c01a8cf9000635cc75b813f029a02e401b87250796098201bc24b0256596200cc06b000700d400480570032000c22b823104961bbc7538cf91d2256bc76d87e70baa1e2c39c907a8033115c171400380ae08d400180df073a08c2001c04508f2017c1258057046a00dc01a8009003e105403b81c9003214c4158822103d62abc7c58f292042566c001407780ae053403b8235006a007c03d82192cee0d3405881390676341a03dc07700ae08d403d9677229501ee02b8077046a007c88681a32b41011603b8057006e1504022807f0215011601b8057046a01142a08fc300ee053403d80bd081a01fe38183a680f7150420a801f059200d40cf81e106c214d4357801f221a0d3405886cf027a3fb2022c6a100ee017c01b8057046a067c01a80df008a072c0e484cd003214c4087850105620f4416f8221075e042c0f5836b2bfa301a03bc05f006e015c11a819f006a037c03b86a100fe01140e484cd20aa0064298807b021e546c15883d105be08841d781eb031d01fe00f809d00ee3f0c195407780ae01dc1d3407b806a007c00c8531056202bcb5c823880ef017c01b801f08f61b9403b81c9065e032203bc01f065a027202fc45700af017c03d8230806f015c02f80570072119488183e500f6035400f8037023a39ea02fc039001202349cb80e680af002411b805700be0b8c9cb808c80bf007c1c6946680af08dc01a801f0836441423e905505c611e4ad78e910406069c2818ed4806b007c05b80d9006a015c07280e300be4414205405f81b200d407280e300ae02dc00f814900ae02dc07480d9006a0394071801f00be01dc193405f81b200d407280e300be02f41e4405f81b200d407280e301be073c05b80c50d5e02a402b801901d200f400f905500be05f40fa8137004a07ec04b8063103a0f4416f822102ea2a9202fc0d9006a039407180df039e02dc06280a900ae006400f91e700be05ec0fd83cb05fe01fa074c0d9006a039407180a900ae00f405b801f01d60e540bd840a81cb015c00f80b7064502a602b803700ae00d4054815b01cd02a602b803501b202dc07283a901521c0415f40e580ae036405b801f084e39ea054c3a90dfa08f202bc035016e00241719397015200d4171939708da039400f834501fe015c01a939705c611b406c80b7003e394407483e081ff007c01a82e3272e11b407283450672036473c900501d30ea40bd96eb0635015e00f803505c64e5c23680e5068a0ce421285a90b4e036400480df058a390c7c083a902f65bac1aa403581b202dc01a8009003e312c6268d9f1b8e03a402096811b66034c6f0824b1bca03fc6c682972a9a379c02b8907038e35ca07fc5c90c5a0a3c2fa90d72d2209fca6182b50e7211ac0f9864b0af206f2074c035016e371c00f8d8506820cd46b18dbb02f6436c6b940d9816e00d4004801f007203646e380e91b0a091c1a183351bce3afc380943281d3036401c804101a5036601c803d01b211b494380e908ce5bb4091840881d3036401c93970012056c04640e580123eac82982c51fd1036606c80370071036605b800d0942127c06c801f1cf605e406440d98e0208c205bc0b72b8e036401c83e501cd00de00489cf006e278a06cc0d920ca0392073c0090305039605b80d902b6053c09895c700123a9c7488df11d6e0e4c160829b054e3a54a388ed880bf00f405e805e81b302dc2d080e52b8e036400f96770329039607285a1003e036405b95c70619039605b95c701b2056c1cc40b7806a039405b839303a635ca035c00900d503960048039076210c206cc1cd01b20e32071c15b076503661b0800900720f941d88ea72a7e0e7a05bc009054201ae218833e806b0024068806b049600d417440b18642007a057c039053e007a03bc01f0662519a035c0d1006a) (ReplayFast.packedGroup 6 0x42e10e842b031e1d7c06240db8b0610640ba40d7805a07ec086810b023a0a0418980d701b602141388141892a1a4c0a040fd810a07ac162963901f903fe09880712dda06c4277808500fe0b3c16280ff02a505ee277807e828700b405880b703e604e411180ba828313bc0e8807e8247042c131814681ff03fc1f880fc81ff0fc407f843902f504360a18123025605040864123828a04fc0914143821635040a1811c8267347c6d381331c01058e0b189f50059054e0f581bd0872054a131c43902f109660958147086605e210ec21d03a1092627a807e805b092401680751382116c4de424985720a7429a8269054e098c12c82490536066c01942b980ea26f413195ab04b1098e15c8075137a098c0548535057201d423489be85c70a7c00542df8d320bf40d0400180020b9204ec001013900560008014835f00040d7427b800209ea108c00104210aae00082aa807f000401f406f800201ba15cc001057100b6000802c849300041244031800200c216ec00107490b6e000844085af000422a412f800204ba16ac00129290b4600084c4859b000425e42c980020eb20b2c00102c90a4e0008292851b000414642c380021692131c00104c5096600082588233000408c42c1800233fa033c00100cd0afe000838a846b000411a42b5800225da157c00112e50a9e000888284670004119429f80020e3214ec00114050a6e0008a0485330004572429780023082147c00118450a2e0008a748513000456942858002253213fc001129109f60008bf284f3000453342758002252a139c00115cd09c60008ae284d300044da426780022ba2132c00115d509860008bd284ab0004599424d80022c92125c0011461091e0008390847b00045fd423b80022fe211cc75b055a0332110c22100fd063e11c849f031e15b42b3856108a6068a11cc019092e1a6c33d84c300ad063e0c792870189063e0c78018841f07c4352869f041e1a6a0c7c18f093e015c0608418831f127c247849d0ade4a1c0c7423780022bac00b8c248463028403f407180e208b622e807e844b000456c807517e9088676c8ed708663b5210fc0a500fd082e3f58a9c836b2154b8c40a981be0652044c685041501fe044807500fe06d4579407f800201fc0548bb5047502a604495ab043d01fe03f8221011101fe03f808980022b844b3821f011208ec29a819b271630640198c1722e22fc2019c68524fa00cc1d780a9099623b203fc00100ea2b541da84bf10e61f5403f422180ea2bd210fc001182a01d457841b580ea2bc40da881f0faa5aac56a41fd800208da066c001019a087c03a81fd0fee2aba0fec00103fa0654000821f00ea2ab416f836f0a6a0cf4066421f80022dc40008aa304420b7c4178813215a4bcc586421d8d2605f210cc12b021610d40bc4137807a010401340d980021324574408980020362043c14701d2021c13e82890276022409b420b80020f2c25a8728840b0004a6a41ff829a0d1c07241fb816204fc0734191a21a06420bec17d016e10d403541f5800213e20f9c0c5007702c401d815482e7099c1834039807205ca0ddc1cb162606ec3044003800609a20f8c00305a9033e00180ce8047000c011406f800601ba0f7c0032a8d07b6001837683af000c0eb402f800600ba0f5c0030975071600181c483cb000c12641d1800614220e7c003078106f6001836c81f3000c07c41b9800609d2008c003002106de00184c0834f000c15741a5800612da043c003010d016600180588347000c3b040f1800603c20d0c00305dd065600183848323000c472418f800632d20c5c0032841061e00182708307000c8af41818006373a0bfc0031b9505f6001902c82f7000c7c7417980063f220bac0030e1d05ce001903082df000c819415780063f420aac0031e6d054e0018f2c829f000c7fc414d800639c20a5c0031cd905260018cb6828f000c7e6413d8006403a09dc0031e9d04de0018efe8257000c7e5412580063d6a091c0031b9904760018cd68237000c75641158006402a086c0031b49042e0018d1c8207000c7c840ff80063e4a07ec0031a2903a60018fb881cf000c6ea40e5800640fa071c0031ff502ee0018e12808f0b44042403b859e021201cc003050a3732005c00320210006000800b000600e4ae280848017000c000803910ee0d3c26185a902750006001803900024464223945100160fea006c0031faa5c6c6ea40018006038c00680390ec212e44a98047093600ec22880011faa384c81c9035052e02ea071c00300721a3407287610972254c023803b0532038a072c00300724464a2883eb000102ee00183cf0175038e228830a81c3000c81740d9982a005c57040d58cc2014a069c0031d9503365b88075154103260018ec2818b000c07040bb9eba04f410e40b7800634e2058c0031fa902be0018f5c81531a1434d409d800605ca03ec003008e0bf403e4097892e0124257408f80920f7a044c04104e60a5c2d3825a810b000c81d407fa0ea00c203dc00327b501de001945080e3000c07e406b800640d202fc0030971016e00184011bfd015e001887680a7000c03e404580061c2201bc003019900d60018ed0804f000c176401f80060ef200cc003069d00262a0942506b9000e00c801f0006009c00480df05c60222004c019004e081c12580390006)))) (q (q (ReplayFast.packedGroup 6 0x45a042c4df00e101e624a825280c70304091405b8182528a019c52f00f20eda003c12b051200cc16d8017012e016c04281a9000d012e0cc804a80670b6c04f812b0512005c12a819b035e00ccb438105021208949888b1f014100ce01a80f3012e0b6c0958289271602440978535012e066c031803281d7003407a80ea825701d416d836f025602fc05482d12bfa0242095c12b05b504be05f812b918604ba009c013005a03fc11940ab826202aa092c131098d048e098859c823f04c411a4117826207f2016c16d005904560b4802c8223092401640a3814600b2087c231005903d607a802c821b13cc016410b82b200b2083c15f005904060b0802c8137026c01640ff823e00b2049c093005903b6076802c81f7056c01640f3845200b204cc099005901861228060802300340084003801a000a078c00d096503ae3da80e1801a093a055c42b015501fe230807e81b7112c03f40c3889a01fa05ec62500fd028e051807e814b101c03f40a184fa01d456b409f84f201d450e409784de0952048c47f0479021613f80751175018e0f3827480b70a1403a88be8097090c02d400790ba205c8dd880d10262d740cb819b0aee5c5c0b28185005a041c0034039813e00b201bc133006e04e409f8d4e806f336409a8ce8804700340ec80368013008c004829e806f02440ba40238ebe008c31290d8804717bc120800d0022008cb2090d8805300a4009c16700590026011875f002614fc00481e1033a03c4010400980121d7c2c081930a7e00dc292891905a900de0118241009e17bc3af8581002654b40428009006e07bc0d086bd009618ecb1d80388097013c2c080132a5a0214445869680733ae40404037806e02f40a880fa806f070c0c982952a5a222c042824129f200dc00d803901023f0c0af867b0d3100e629f910902be03ea01bc53f001a009411792b501860b54b6b820108425cdc30186968013008c027875f0bde160400980850a7e064ca968241001a513493d81dd004a00dc16c80eb24ee0024a8d827b02e6080201bc1a1015a058a009c58103261d7c31280130a0616040c985ef0b02090400681f902ea15940dd81d880270634281804f0b02064c3af853f0482008c00680390026078c0258295012e26a44c1803703f205d201bc18d0a7e078c04b800d0dc600dc1ba82f9022e0a34088802c80730904011800d02d600e4075927723ea00b201cc00d02c6031c01bc1f90341008e01c80230ebe16040528192804700e4021800d00464a940fc800d006d008e00681f90072010c0068023006f02840db4023807216040df89cd004600da01cc03928aa036c03180e102b603341238e8a81c300e4042802680c7036c066803928aa49e403182471039036e0428039008600340db8039008600340518417254a06942d5815b0042080c197830c80170b0c0054085801a07e201cc75f0bde010c0fa80a304b9003600685810072079402b40398032003601c802d010a036c31a82bd018e003206dc1a3010b198404240cf8c3e2d6a042d6ed00730214067803900ed031617a82388073040401c408d842603fa01cc08d004e01142f68039018a13d416f822b02ce028c12d40c5811a011e06b80268073023401380c5010a01fc3af80470072035c0704039886600e2062c08d031e5782046c0cf010b0214046808502160314128801e818b042c079808501da031408680da818b042c042858100a60a8c9438175018a0372086c3ff003d0216330810b0076057401e82b700be17a44a980a307d60214a3d8220821711c40f6810183ee00ea07fc215042e043a07ec27109ba09ca023c17f008e05e2070c147008e060206cc1f301af0fac01d40cf82b600ea062c15d007500e601c816102a502fe05f8075051e556405f807501b20a4c979823a817f2c041338add0a6a086c018409788464c2414f408f83fe0552042c2a112a501f61588287019901e60c785b480b70bcc1d5403b81ae00ec02d8049093e167c2f3853f08ee040405f80c300f201f42928421088a042cb6b810c80fb035c01d805b093e5bb42cf853f00f2246444383e7018901e606b803b00b6167c24f84f5028501c614b807515fd016e02d803b01ae087403f84f500e2031202dc03b01ae00b402d802f017a119c062405b807606c406b403b80b601f406b803b011e01e4091808500fd01f603e814101ae125cb76405b81ae00ec047807900fa050401680ff012e125c1a8805b027203f2047c0d702825bb406b807d092e0504016803b08f2097c06b80ff019d021606b807d028213bcb76407d828200b404280d7005e02f4047846707be07140f5804900fa05140bc8157132a0bd43ec826d0a7604ea047c08f0856035c0a0802d005e02f4042812b1a82073c18882c508fa040c0a582fd02de0bd4092805526161e4c3ca874110163a642d1811506e20382047c0d7028200b401780bd00fe023c23381ce811f0504047802d01ae00bc05e814508ce07aa047c02d005e035c0478218807f00fc125414182a6035c0a0818f02fa07cc03f807180e24ec41f3415389e6050606b81f304a2015a06bc0d70031047630e807e81af035c0d1410d8c0e0bc2085c55f0c66076410440d78216035c08684f5028201fc0f9875f0439043685b8166821702dc085807f01ae1a4c0b382f50c4a02c405782770199) (q (ReplayFast.packedGroup 6 0x7e4618070803b16448fa806900ce209405382dc803708340ed4019802e0054008849b001a07c42728003093203dc07780010012047c2c8837b0032006c15882a9126a072c22488251c39006600880150932000400c801b839224d200cc00d0022126c0f880ef0012005c00a80030932000408f8591004224d40e58e1d02d6029c8898369012e3f1200bc015002212640008017038e24d200bc01500220034077849b093200040f88021002e0a841068934802f005c1069466802f073449a4015820a0022000c00d0001002e0058013800602fa005c4cb001205ec272800b0069004601a800d0012047c00083b70342113c0bd81170026089c09482fd0d2e07ec05b80110029004e08f83af0025002e04181170c32002c18a83811a4a074c7e24015826e02aa009c0b101ce04d40dc4011854a009a006c011001a00ec0fb807680230064006c00d087a00ea006c49b00ad002e030803f0416511a004c10d0012003401d8035046600e4005803b019a08cc102810f01320f7430c818a801b00240c7800d017e004407f800700761b6c05180390126026c29c8013094e03e401981150c860234b178089007e048408c91ae802703fc07680fb016606b4012824100bd004607f800b00121a7c0f9801112a600a2008c69f018207ca004c3b70011002e00580d9076d002e004800b002200ec07d801e8023035c004400b808e002607a8015094d000600880db0186002400d80c50012006c15d80130022036c0618017055a000401682450095000600d80110186036c0048017055a0bcc009800b00020b8401b4017802e033200dc009005e004c00880db0186061c024804300fa528c00d91f501220072021c0091306061a017c495092e0d5a00bc0090022030c06d805880270444008c009006a005c08381010216061c07c8027002601340eb823905e6077c0008010805b0b2c0054017805a00d408f801700921044092812d05a500b60218016803b00840c8808e802f004c005c009034e002a00ac009004d004e2f3807880233cec6ec8e15208234f405a806e8017009c029804900b5002600485ef0022014400540118012041400880f5021a00540164011a1b20024082804f0bde094c0518111017a1a7c17380128013002400e8011091a124c24b84950bde013c86c8241021a05ec0d0853900aa01740d080bf00421adc08f859100ca0254017856f123a005a032c591011a15bc0d9891d109e02b4148405d803a004424b80730885015605f80210d6e163c05c856f019600bc0b58025000e0d7c8a586db080601c2017c0950886047c10a82d28023004400480bf00ba0082008c01d076e17bc0048503123a029cab1801d002201542bf804f0a824364032932900da444c014802f01e901b62c88563023e03d42544055a1b200e403980550b22047a032c24100ca03d407783b9008a452c08f40658482146c04e809e80ab007486c804f048200e403981d500ca049c08f402ba542001a00ec03521b217bc0278253043e002405f80210a8206a413586b7010a0de405e801d014a0a540e480e5029a02dc057956300560154071808b02e21cf43ae806c814b04f428181e0803b067c00e811f0221021600480bf0042230c01f400980060022039c0210bde013c86c83fd00e600e410f805104a6000c05f8085014a59242998575102e10fc40691d109ca0182052c03f06c60322042c039043e0a940698085076e5642050c381062a03a204fc84f004902760d080c70051025e70581391a59001600280fc810300141084075800a0aaa038c005059101be002841e80db00140c44061800a0a6201fc00504e500c6002827080470014132401781ce02dc09f8fe88023005c2d980030c3e2134008817700dd004603684a68007000c00880750c3e01c2008c01100060d240708023023a005a011c0110006038400680f701ea169c2c180df010a00fc107803106ba150434086990c3e18042fe8177019a0afc63440178d021a62001c0110b06038400680df0102000c91180170226008c29780dd01d6104c2f785e101de029406a86992b220184042811f01a5020600880e1012e1a6433d80df0101025e06f85df03b2060a042c4d5010901fe08f803480eb0384008869e80e3004407080f100db43640134031822e034a008c0050022033401f86af00620df40bd810d09ca186436683d510a61224038401181c200fc06f81830dca1afc0678010808b49ec163403f81c2011200ec52b038201fa007c01d001e528c07c40178aba15a40ba4005802e01d4002828b007e0f4c003405d8d6e039200bc017012e0b5c02e806c812f01d41308415176a0f2c34280b9017e1ca435b86c3000e095c192834b029e03440539431004d017600380a9017e15f436d92f30d12103c3bc80d10566453484e81a0802f15042bb882f102a453400b80bf000e47f40104017800e20bc40990ad0b024bcc4178817101a205489e85350aee005c03a824d231618e499240058352001400b8096800b027403a81090162052404f82d701fe02ec135853d014202fc15782b508ea0c7c11b87a70f461eac36c872f0e9e00140918719047e21bc2e591c125ea01742db412381fe11d400041098352041608b8034813b06a404e40c18bd2121a050c09f05ae2ed404f841505ad027e0d48207012f08cc01a40918392) (ReplayFast.packedGroup 3 0x8b40048311019a087c082400b831e000c000825900260024189803f09be550440a914d000e004c0048313007e15d40c780010db600ec37a800b0c860b1425380630205002e020803d00f5000e001800d048e000c00581d30069002e05b8009000201ac0a280b08007000c05f860f0012003406680a1007e15d429a800b0fe61652005c03f0016002426b8bb300c1003605e8539000e183c0068003017e001c9dd8020801b06d401f400b80fe0022000c00100160332000c011001a126c07781f1002a005c00c80450022003407b849b03e203bc0048003017e008400c8015002e006c00f8499000249ec70e801d02d5))) (q (ReplayFast.packedGroup 2 0x26004802101020b8a004c0f30007001c01080df000602fc0ca8001001201d4018802308be00fa004c00106f2566c160812103d20b32001d3bb0d6e00fcacf82d6800300040048003076e1a7a004c00b0002063c001822d006a00240e9821f019a00340434009801a002408b811a801b00040c780030016) (q (ReplayFast.packedGroup 1 0x160008007000a0022003c00d0006001c0058020801b14d4010821b000d000e000800324be460c004800f07461a140d54009801200d2005c283007d) (ReplayFast.packedGroup 0 0x2001c01880030046001401f85730055)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36671 : (runProg 6 (evenMask 217) (s36671,get4 s36671 0) p36671).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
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
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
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
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [33, 39] [40] 0 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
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
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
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
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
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
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h27 h30 h60 h64 h78 h87 h88 h90 h91 h93 h106 h112 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u42 := (R u106 Z2155 106)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have u105 := (R u109 (R u107 (R u106 Z2129 106) 107) 109)
  have good : Claims4 f s36671 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3716,(R (R Z7726 u64 64) u128 128),(R u1 Z3 1)⟩,⟨(R (R Z695 u16 16) u30 30),Z4861,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R Z1755 u42 42),(R Z5724 u93 93),(R Z1755 u42 42),(R Z1755 u42 42)⟩,⟨(R u113 Z2605 113),(R Z7110 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z159,(R Z4008 u93 93),Z159,Z159⟩,⟨Z1000,Z5035,Z1000,Z1000⟩,⟨Z1959,Z6364,Z1959,Z1959⟩,⟨(R u120 (R u87 Z2820 87) 120),(R Z7296 u16 16),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨(R Z298 u78 78),Z4252,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1192 87),(R (R Z5185 u78 78) u112 112),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u106 Z2200 106),(R Z6784 u30 30),(R u106 Z2200 106),(R u106 Z2200 106)⟩,⟨Z3202,(R Z7426 u88 88),Z3202,Z3202⟩⟩,⟨⟨Z459,Z4592,Z459,Z459⟩,⟨(R u60 Z1431 60),(R Z5385 u112 112),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6942,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3467,(R (R Z7587 u64 64) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3765,(R (R Z7765 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z773,(R Z4912 u78 78),Z773,Z773⟩,⟨(R u107 Z1818 107),(R Z5769 u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u120 Z2666 120),(R Z7184 u16 16),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z185,(R Z4104 u112 112),Z185,Z185⟩,⟨Z1029,(R (R Z5077 u78 78) u93 93),Z1029,Z1029⟩,⟨Z1989,(R (R Z6532 u64 64) u128 128),Z1989,Z1989⟩,⟨(R u49 Z2902 49),(R Z7327 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z335,(R Z4352 u112 112),Z335,Z335⟩,⟨(R Z1227 u56 56),Z5221,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u107 Z2229 107),(R Z6822 u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3258 u128 128),Z7448,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4733 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1492,(R (R Z5459 u93 93) u112 112),Z1492,Z1492⟩,⟨(R u49 Z2495 49),(R Z6971 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3531,(R (R Z7617 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R (R Z7811 u64 64) u128 128),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4942,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1862,(R Z6040 u16 16),Z1862,Z1862⟩,⟨Z2731,Z7225,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4148 u78 78) u93 93),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1096,(R Z5101 u78 78),Z1096,Z1096⟩,⟨Z2043,Z6629,Z2043,Z2043⟩,⟨(R (R Z2994 u90 90) u124 124),(R (R (R Z7352 u16 16) u64 64) u128 128),(R (R Z2994 u90 90) u124 124),(R (R Z2994 u90 90) u124 124)⟩⟩,⟨⟨Z366,(R Z4465 u90 90),Z366,Z366⟩,⟨Z1321,(R Z5272 u112 112),Z1321,Z1321⟩,⟨(R u107 (R u106 Z2272 106) 107),(R (R Z6873 u64 64) u128 128),(R u107 (R u106 Z2272 106) 107),(R u107 (R u106 Z2272 106) 107)⟩,⟨Z3357,Z7484,Z3357,Z3357⟩⟩,⟨⟨Z596,(R Z4767 u78 78),Z596,Z596⟩,⟨Z1588,(R (R Z5599 u90 90) u93 93),Z1588,Z1588⟩,⟨(R u113 Z2519 113),Z6995,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3579,(R Z7648 u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3876,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z936,(R (R Z4986 u90 90) u112 112),Z936,Z936⟩,⟨Z1888,(R Z6269 u16 16),Z1888,Z1888⟩,⟨(R u120 Z2774 120),(R Z7248 u30 30),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z269,Z4196,Z269,Z269⟩,⟨Z1131,(R Z5148 u78 78),Z1131,Z1131⟩,⟨(R Z2072 u56 56),(R (R Z6730 u64 64) u128 128),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u45 Z3121 45),(R Z7399 u88 88),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z397,(R Z4548 u93 93),Z397,Z397⟩,⟨Z1413,(R (R Z5341 u90 90) u93 93),Z1413,Z1413⟩,⟨(R u109 Z2317 109),Z6915,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3432,(R (R Z7560 u64 64) u128 128),Z3432,Z3432⟩⟩,⟨⟨Z615,Z4811,Z615,Z615⟩,⟨Z1654,(R Z5630 u90 90),Z1654,Z1654⟩,⟨(R u113 Z2551 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3639,(R (R (R Z7681 u64 64) u88 88) u128 128),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R Z7733 u30 30),(R u65 Z19 65)⟩,⟨(R Z746 u16 16),(R Z4878 u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1770,(R (R Z5733 u93 93) u112 112),Z1770,Z1770⟩,⟨(R u113 Z2616 113),Z7131,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z164,(R Z4032 u112 112),Z164,Z164⟩,⟨Z1004,(R Z5057 u78 78),Z1004,Z1004⟩,⟨Z1965,Z6420,Z1965,Z1965⟩,⟨(R u87 Z2828 87),(R Z7300 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z309,Z4274,Z309,Z309⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z5195 u90 90),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u106 (R Z2204 u105 105) 106),(R Z6794 u88 88),(R u106 (R Z2204 u105 105) 106),(R u106 (R Z2204 u105 105) 106)⟩,⟨(R Z3206 u128 128),(R Z7432 u88 88),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z481 u42 42),Z4624,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R (R Z1460 u90 90) u91 91),(R Z5410 u112 112),(R (R Z1460 u90 90) u91 91),(R (R Z1460 u90 90) u91 91)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6947 u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3495,Z7595,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3794,(R Z7776 u30 30),(R u1 Z36 1)⟩,⟨Z808,(R Z4920 u78 78),Z808,Z808⟩,⟨Z1833,Z5801,Z1833,Z1833⟩,⟨Z2681,Z7191,Z2681,Z2681⟩⟩,⟨⟨Z189,(R Z4124 u78 78),Z189,Z189⟩,⟨(R Z1036 u88 88),(R Z5081 u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1993,Z6556,Z1993,Z1993⟩,⟨(R u113 Z2934 113),(R (R Z7332 u16 16) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4430 u90 90),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1279,(R Z5239 u90 90),Z1279,Z1279⟩,⟨(R u107 Z2238 107),(R Z6839 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3263,(R (R Z7452 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨Z565,Z4750,Z565,Z565⟩,⟨(R (R Z1569 u78 78) u93 93),Z5465,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u113 Z2507 113),(R Z6975 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3550,(R (R Z7629 u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,(R (R Z7822 u64 64) u128 128),(R u65 Z68 65)⟩,⟨Z883,(R Z4953 u90 90),Z883,Z883⟩,⟨Z1869,Z6072,Z1869,Z1869⟩,⟨(R Z2755 u56 56),(R Z7230 u88 88),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4152 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1102,(R (R Z5119 u78 78) u90 90),Z1102,Z1102⟩,⟨Z2048,Z6713,Z2048,Z2048⟩,⟨(R u60 Z3067 60),(R (R Z7362 u16 16) u30 30),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4513 u93 93),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1328 u30 30),Z5283,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u45 Z2300 45),(R Z6885 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3375,(R Z7492 u30 30),Z3375,Z3375⟩⟩,⟨⟨Z603,(R Z4779 u112 112),Z603,Z603⟩,⟨Z1608,(R (R Z5606 u90 90) u93 93),Z1608,Z1608⟩,⟨(R u49 Z2523 49),(R Z7001 u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3595,(R (R Z7653 u30 30) u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z986 u91 91),(R Z5003 u93 93),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u45 Z1898 45),Z6296,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2780,Z7255,Z2780,Z2780⟩⟩,⟨⟨Z273,(R Z4204 u90 90),Z273,Z273⟩,⟨(R Z1142 u88 88),(R Z5155 u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u120 Z2081 120),Z6740,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u109 Z3143 109),(R (R Z7410 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z403 u88 88),Z4556,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u60 (R u27 Z1417 27) 60),(R Z5345 u90 90),(R u60 (R u27 Z1417 27) 60),(R u60 (R u27 Z1417 27) 60)⟩,⟨(R u109 Z2325 109),(R (R Z6920 u16 16) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3437,(R Z7568 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u45 Z622 45),(R Z4829 u90 90),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R Z1673 u88 88) u128 128),(R Z5637 u90 90),(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,⟨(R u113 Z2555 113),(R (R Z7052 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3654,(R (R (R Z7687 u64 64) u88 88) u128 128),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R (R (R Z7740 u30 30) u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z750,(R Z4897 u112 112),Z750,Z750⟩,⟨(R u106 Z1775 106),(R Z5752 u93 93),(R u106 Z1775 106),(R u106 Z1775 106)⟩,⟨(R u60 Z2636 60),(R Z7141 u30 30),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z172,Z4056,Z172,Z172⟩,⟨Z1008,(R Z5063 u78 78),Z1008,Z1008⟩,⟨Z1979,(R Z6464 u88 88),Z1979,Z1979⟩,⟨(R u120 Z2872 120),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z324 u23 23),(R Z4318 u90 90),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1213,(R Z5203 u112 112),Z1213,Z1213⟩,⟨(R u43 Z2212 43),(R Z6806 u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z3210 u128 128),Z7436,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z4656 u112 112),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R (R Z1464 u91 91) u124 124),(R Z5434 u90 90),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6961,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3501,(R Z7599 u30 30),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3810,(R Z7783 u30 30),(R u1 Z40 1)⟩,⟨(R (R Z825 u78 78) u112 112),Z4927,(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨Z1847,(R (R Z5950 u64 64) u128 128),Z1847,Z1847⟩,⟨(R u113 Z2708 113),Z7196,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z193,(R Z4132 u78 78),Z193,Z193⟩,⟨(R Z1041 u88 88),(R (R Z5089 u78 78) u90 90),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2000,(R Z6569 u30 30),Z2000,Z2000⟩,⟨(R u60 Z2947 60),(R (R Z7338 u16 16) u88 88),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z353,(R Z4440 u90 90),Z353,Z353⟩,⟨(R (R Z1305 u90 90) u93 93),(R Z5246 u90 90),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨Z2242,(R Z6850 u30 30),Z2242,Z2242⟩,⟨Z3323,(R Z7456 u30 30),Z3323,Z3323⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4755 u78 78) u90 90),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u27 Z1573 27),Z5472,(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u113 Z2511 113),(R Z6980 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3559,(R Z7636 u88 88),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z87,Z3862,(R (R Z7845 u64 64) u128 128),Z87⟩,⟨Z906,(R Z4961 u112 112),Z906,Z906⟩,⟨Z1880,(R Z6244 u16 16),Z1880,Z1880⟩,⟨Z2759,(R (R (R Z7237 u64 64) u88 88) u128 128),Z2759,Z2759⟩⟩,⟨⟨Z247,(R Z4164 u78 78),Z247,Z247⟩,⟨Z1111,(R (R Z5126 u78 78) u90 90),Z1111,Z1111⟩,⟨Z2053,Z6718,Z2053,Z2053⟩,⟨(R u60 (R Z3076 u59 59) 60),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u60 (R Z3076 u59 59) 60),(R u60 (R Z3076 u59 59) 60)⟩⟩,⟨⟨Z381,(R Z4520 u93 93),Z381,Z381⟩,⟨(R u27 Z1362 27),(R Z5306 u112 112),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u45 Z2308 45),Z6895,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3388,(R Z7504 u88 88),Z3388,Z3388⟩⟩,⟨⟨Z607,(R Z4788 u93 93),Z607,Z607⟩,⟨Z1630,(R Z5610 u90 90),Z1630,Z1630⟩,⟨(R u49 Z2527 49),(R Z7005 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3616,(R (R Z7657 u30 30) u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z139,Z3885,Z139,Z139⟩,⟨Z992,(R Z5011 u93 93),Z992,Z992⟩,⟨(R u109 Z1925 109),Z6312,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2804,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2804,Z2804⟩⟩,⟨⟨Z285,Z4216,Z285,Z285⟩,⟨(R Z1147 u88 88),(R (R Z5160 u78 78) u112 112),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2088,(R (R Z6763 u64 64) u128 128),Z2088,Z2088⟩,⟨(R Z3179 u64 64),(R Z7414 u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u1 Z414 1),Z4564,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u27 Z1421 27),(R Z5363 u93 93),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨Z2329,(R Z6928 u16 16),Z2329,Z2329⟩,⟨Z3455,(R Z7573 u88 88),Z3455,Z3455⟩⟩,⟨⟨(R u45 Z634 45),(R Z4837 u90 90),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1678,(R Z5708 u93 93),Z1678,Z1678⟩,⟨(R u49 Z2576 49),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3675,Z7695,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3761,(R (R Z7747 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z758,(R Z4906 u78 78),Z758,Z758⟩,⟨Z1784,Z5760,Z1784,Z1784⟩,⟨(R u60 Z2648 60),(R (R Z7172 u64 64) u128 128),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z178,(R Z4080 u93 93),Z178,Z178⟩,⟨Z1019,(R Z5071 u78 78),Z1019,Z1019⟩,⟨Z1984,(R (R (R Z6492 u64 64) u88 88) u128 128),Z1984,Z1984⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z7321 u16 16),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z330,(R Z4328 u93 93),Z330,Z330⟩,⟨(R (R Z1223 u23 23) u56 56),(R Z5211 u93 93),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u43 Z2223 43),(R Z6818 u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R Z3234 u59 59) u64 64),(R (R Z7443 u64 64) u128 128),(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z4704 u112 112),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R Z1488 u30 30),(R Z5442 u90 90),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6966,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3519,(R (R (R Z7604 u30 30) u64 64) u128 128),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3817,(R (R (R Z7790 u30 30) u64 64) u128 128),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4936,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1853,(R Z5984 u88 88),Z1853,Z1853⟩,⟨(R u113 Z2719 113),(R Z7215 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4140 u78 78) u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1067,(R Z5094 u78 78),Z1067,Z1067⟩,⟨Z2020,(R (R (R Z6599 u30 30) u64 64) u128 128),Z2020,Z2020⟩,⟨(R u60 Z2961 60),(R Z7343 u16 16),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z359,(R (R Z4450 u90 90) u112 112),Z359,Z359⟩,⟨Z1311,(R (R Z5263 u93 93) u112 112),Z1311,Z1311⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3328,Z7464,Z3328,Z3328⟩⟩,⟨⟨(R Z591 u16 16),(R Z4760 u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u27 Z1579 27),Z5487,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u113 Z2515 113),Z6990,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3572,(R (R Z7643 u30 30) u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3868,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z931 u90 90),(R Z4981 u90 90),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1884,(R Z6256 u16 16),Z1884,Z1884⟩,⟨Z2769,Z7242,Z2769,Z2769⟩⟩,⟨⟨Z262,(R Z4184 u78 78),Z262,Z262⟩,⟨Z1127,(R (R Z5141 u78 78) u93 93),Z1127,Z1127⟩,⟨Z2060,Z6723,Z2060,Z2060⟩,⟨(R u45 Z3108 45),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z388,(R (R Z4534 u93 93) u112 112),Z388,Z388⟩,⟨(R (R u27 Z1382 27) u59 59),Z5318,(R (R u27 Z1382 27) u59 59),(R (R u27 Z1382 27) u59 59)⟩,⟨(R u45 Z2312 45),(R Z6905 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3403,(R (R Z7530 u64 64) u128 128),Z3403,Z3403⟩⟩,⟨⟨Z611,(R Z4802 u93 93),Z611,Z611⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5620 u90 90) u112 112),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2531 49),(R (R Z7015 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3632,(R (R (R Z7666 u64 64) u88 88) u128 128),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z150,(R Z3980 u78 78),Z150,Z150⟩,⟨Z996,Z5020,Z996,Z996⟩,⟨Z1943,Z6336,Z1943,Z1943⟩,⟨(R u120 Z2816 120),(R (R Z7289 u64 64) u128 128),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4234 u112 112),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1188 87),(R (R Z5167 u78 78) u112 112),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z3189,(R (R Z7422 u64 64) u128 128),Z3189,Z3189⟩⟩,⟨⟨(R u65 Z437 65),(R Z4572 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u60 Z1426 60),(R Z5377 u112 112),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2337 45),Z6935,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3462,Z7578,Z3462,Z3462⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z4857 u93 93),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5715 u93 93),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2591 49),(R Z7098 u30 30),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3684,(R Z7703 u30 30),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3718,Z7728,(R u1 Z4 1)⟩,⟨(R Z696 u30 30),(R Z4863 u112 112),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1756 u42 42),(R (R Z5727 u93 93) u112 112),(R Z1756 u42 42),(R Z1756 u42 42)⟩,⟨(R u113 Z2612 113),(R Z7112 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z160,Z4010,Z160,Z160⟩,⟨Z1001,(R Z5049 u112 112),Z1001,Z1001⟩,⟨Z1961,Z6384,Z1961,Z1961⟩,⟨(R u120 Z2821 120),(R Z7297 u16 16),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R Z299 u78 78),Z4254,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1193 87),(R (R Z5186 u78 78) u112 112),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u106 Z2201 106),Z6788,(R u106 Z2201 106),(R u106 Z2201 106)⟩,⟨Z3203,(R Z7427 u88 88),Z3203,Z3203⟩⟩,⟨⟨Z460,Z4596,Z460,Z460⟩,⟨(R u60 Z1432 60),Z5389,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2363 109),Z6944,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3488,(R Z7588 u30 30),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3773,(R (R Z7768 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z774,(R Z4913 u78 78),Z774,Z774⟩,⟨(R u107 Z1819 107),(R Z5781 u112 112),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u120 Z2667 120),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z186,Z4116,Z186,Z186⟩,⟨Z1030,(R Z5078 u78 78),Z1030,Z1030⟩,⟨Z1990,(R Z6533 u30 30),Z1990,Z1990⟩,⟨(R u113 Z2921 113),(R Z7328 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u87 Z336 87),Z4362,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1254,(R (R Z5236 u90 90) u93 93),Z1254,Z1254⟩,⟨(R u107 Z2230 107),(R Z6824 u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3260 u128 128),Z7449,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u107 Z551 107),Z4734,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1560,(R Z5462 u93 93),Z1560,Z1560⟩,⟨(R u49 Z2497 49),(R Z6972 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3545,(R (R Z7622 u64 64) u128 128),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3842,(R (R Z7814 u64 64) u128 128),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4943,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1863,Z6044,Z1863,Z1863⟩,⟨Z2734,(R (R Z7226 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z227 65),(R Z4149 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1098,(R (R (R Z5116 u78 78) u90 90) u93 93),Z1098,Z1098⟩,⟨Z2044,(R (R Z6649 u64 64) u128 128),Z2044,Z2044⟩,⟨(R u107 Z3037 107),(R (R Z7353 u16 16) u30 30),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z369,(R Z4466 u90 90),Z369,Z369⟩,⟨Z1322,Z5275,Z1322,Z1322⟩,⟨(R u107 Z2277 107),(R (R Z6877 u64 64) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3359,(R (R Z7485 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z597,(R Z4771 u90 90),Z597,Z597⟩,⟨(R u27 Z1591 27),(R (R Z5600 u90 90) u93 93),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u113 Z2520 113),Z6997,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3589,(R Z7650 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3877,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z959 u23 23),(R Z4989 u90 90),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1889,(R Z6288 u16 16),Z1889,Z1889⟩,⟨(R u120 Z2775 120),Z7249,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z270,(R Z4201 u90 90),Z270,Z270⟩,⟨Z1138,(R Z5149 u78 78),Z1138,Z1138⟩,⟨Z2076,(R Z6732 u16 16),Z2076,Z2076⟩,⟨(R u109 Z3134 109),Z7401,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4550 u93 93),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u27 Z1414 27),(R Z5342 u90 90),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u109 Z2319 109),(R (R Z6916 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3433,(R (R Z7563 u64 64) u128 128),Z3433,Z3433⟩⟩,⟨⟨Z616,Z4812,Z616,Z616⟩,⟨Z1657,(R Z5631 u90 90),Z1657,Z1657⟩,⟨(R u113 Z2552 113),Z7032,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3641,(R Z7683 u88 88),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R Z7735 u30 30),(R u65 Z20 65)⟩,⟨(R Z747 u16 16),Z4881,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u106 Z1771 106),(R Z5736 u93 93),(R u106 Z1771 106),(R u106 Z1771 106)⟩,⟨(R u113 Z2617 113),(R (R Z7136 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z165,Z4044,Z165,Z165⟩,⟨Z1005,(R Z5058 u78 78),Z1005,Z1005⟩,⟨Z1967,(R Z6452 u88 88),Z1967,Z1967⟩,⟨(R u87 Z2833 87),(R Z7302 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z315,Z4276,Z315,Z315⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5197 u93 93),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u106 (R Z2205 u105 105) 106),Z6796,(R u106 (R Z2205 u105 105) 106),(R u106 (R Z2205 u105 105) 106)⟩,⟨(R Z3207 u128 128),(R (R (R Z7433 u64 64) u88 88) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4632 u112 112),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R (R (R Z1461 u90 90) u91 91) u124 124),(R Z5411 u112 112),(R (R (R Z1461 u90 90) u91 91) u124 124),(R (R (R Z1461 u90 90) u91 91) u124 124)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6954,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3496,(R (R Z7596 u64 64) u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3795,(R Z7777 u30 30),(R u1 Z37 1)⟩,⟨Z809,Z4922,Z809,Z809⟩,⟨Z1837,(R Z5830 u112 112),Z1837,Z1837⟩,⟨(R u49 Z2682 49),Z7192,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z190,(R Z4126 u78 78),Z190,Z190⟩,⟨(R Z1037 u88 88),(R (R Z5083 u78 78) u112 112),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1994,Z6564,Z1994,Z1994⟩,⟨(R u113 Z2937 113),(R (R Z7333 u16 16) u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z344,(R Z4432 u90 90),Z344,Z344⟩,⟨(R (R (R Z1301 u90 90) u91 91) u93 93),(R Z5240 u90 90),(R (R (R Z1301 u90 90) u91 91) u93 93),(R (R (R Z1301 u90 90) u91 91) u93 93)⟩,⟨(R u107 Z2239 107),Z6843,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3317,(R Z7453 u30 30),Z3317,Z3317⟩⟩,⟨⟨Z573,(R Z4751 u78 78),Z573,Z573⟩,⟨(R (R (R Z1570 u78 78) u90 90) u93 93),Z5466,(R (R (R Z1570 u78 78) u90 90) u93 93),(R (R (R Z1570 u78 78) u90 90) u93 93)⟩,⟨(R u113 Z2508 113),(R Z6976 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3551,(R (R Z7632 u64 64) u128 128),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3859,(R (R Z7829 u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z894,(R Z4955 u93 93),Z894,Z894⟩,⟨Z1875,(R (R Z6097 u64 64) u128 128),Z1875,Z1875⟩,⟨(R Z2756 u56 56),(R Z7231 u88 88),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4156 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1105,(R (R Z5120 u78 78) u90 90),Z1105,Z1105⟩,⟨Z2049,(R Z6715 u16 16),Z2049,Z2049⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R Z7364 u16 16) u30 30),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4514 u93 93),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1330 u30 30),(R Z5287 u112 112),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u45 Z2301 45),(R Z6889 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3378,Z7497,Z3378,Z3378⟩⟩,⟨⟨Z604,Z4782,Z604,Z604⟩,⟨(R u87 Z1618 87),(R (R Z5607 u90 90) u93 93),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2524 49),(R Z7002 u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3613,(R (R Z7654 u30 30) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z989,(R Z5004 u93 93),Z989,Z989⟩,⟨(R u45 Z1899 45),Z6300,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2785,(R (R Z7256 u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨Z276,(R Z4210 u93 93),Z276,Z276⟩,⟨(R Z1143 u88 88),(R Z5156 u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2082,(R (R Z6747 u64 64) u128 128),Z2082,Z2082⟩,⟨(R u109 Z3145 109),(R Z7411 u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z404 u88 88),Z4558,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u27 Z1418 27),(R (R Z5347 u90 90) u112 112),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u109 Z2326 109),(R (R Z6923 u16 16) u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3451,(R (R Z7569 u30 30) u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u45 Z628 45),(R Z4830 u90 90),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R Z1675 u88 88) u128 128),(R (R Z5645 u90 90) u112 112),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u113 Z2556 113),(R Z7055 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3656,(R Z7688 u30 30),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,Z7741,(R u65 Z24 65)⟩,⟨Z751,Z4903,Z751,Z751⟩,⟨Z1776,Z5754,Z1776,Z1776⟩,⟨(R u60 Z2637 60),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z173,Z4064,Z173,Z173⟩,⟨Z1009,(R Z5064 u78 78),Z1009,Z1009⟩,⟨Z1980,(R Z6469 u88 88),Z1980,Z1980⟩,⟨(R u120 Z2878 120),(R Z7307 u16 16),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z325 u23 23),(R Z4320 u90 90),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1215,Z5206,Z1215,Z1215⟩,⟨(R u43 Z2214 43),Z6808,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3211,Z7438,Z3211,Z3211⟩⟩,⟨⟨Z512,Z4668,Z512,Z512⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z5435 u90 90),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R Z2456 u64 64),(R Z6962 u30 30),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3505,(R Z7600 u30 30),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3811,(R Z7784 u30 30),(R u1 Z41 1)⟩,⟨(R (R Z826 u78 78) u112 112),Z4929,(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨Z1849,Z5956,Z1849,Z1849⟩,⟨(R u113 Z2712 113),Z7198,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z194,(R (R Z4137 u78 78) u90 90),Z194,Z194⟩,⟨Z1042,(R (R Z5091 u78 78) u93 93),Z1042,Z1042⟩,⟨Z2006,(R Z6577 u30 30),Z2006,Z2006⟩,⟨(R u60 Z2950 60),(R (R Z7339 u16 16) u88 88),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z354,(R Z4442 u90 90),Z354,Z354⟩,⟨(R (R Z1306 u91 91) u93 93),(R Z5258 u93 93),(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,⟨(R u43 Z2247 43),(R Z6851 u30 30),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3324,(R Z7457 u30 30),Z3324,Z3324⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4757 u78 78) u93 93),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1575,Z5479,Z1575,Z1575⟩,⟨(R u113 Z2512 113),(R (R (R Z6981 u64 64) u88 88) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3561,(R Z7639 u88 88),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3863,(R (R Z7851 u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z907,Z4964,Z907,Z907⟩,⟨Z1881,(R (R Z6245 u16 16) u88 88),Z1881,Z1881⟩,⟨(R u120 Z2762 120),Z7238,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z251,(R (R Z4170 u78 78) u112 112),Z251,Z251⟩,⟨Z1114,(R (R Z5138 u78 78) u93 93),Z1114,Z1114⟩,⟨Z2054,(R Z6719 u88 88),Z2054,Z2054⟩,⟨(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R (R Z7376 u16 16) u64 64) u128 128),(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩⟩,⟨⟨Z383,(R Z4524 u93 93),Z383,Z383⟩,⟨(R u27 Z1365 27),Z5312,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u45 Z2309 45),(R (R Z6900 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3390,(R Z7507 u88 88),Z3390,Z3390⟩⟩,⟨⟨Z608,Z4791,Z608,Z608⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z5612 u90 90) u112 112),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u49 Z2528 49),(R Z7007 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3618,(R (R Z7658 u30 30) u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z141,Z3886,Z141,Z141⟩,⟨Z993,Z5013,Z993,Z993⟩,⟨(R u109 Z1930 109),(R Z6316 u30 30),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R Z2809 u23 23) u56 56),Z7268,(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z286,Z4220,Z286,Z286⟩,⟨(R u87 Z1185 87),(R Z5163 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u120 Z2091 120),(R Z6766 u16 16),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7415,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4569 u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u60 (R u27 Z1422 27) 60),(R (R Z5368 u93 93) u112 112),(R u60 (R u27 Z1422 27) 60),(R u60 (R u27 Z1422 27) 60)⟩,⟨(R u45 Z2331 45),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3456,(R Z7574 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u45 Z638 45),(R Z4849 u93 93),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5709 u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2578 49),(R Z7070 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3680,(R (R Z7696 u64 64) u128 128),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3762,(R (R Z7753 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z761,(R (R Z4908 u78 78) u90 90),Z761,Z761⟩,⟨(R u43 Z1789 43),(R Z5763 u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2651 u56 56),(R Z7173 u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z179,Z4082,Z179,Z179⟩,⟨Z1023,(R Z5072 u78 78),Z1023,Z1023⟩,⟨Z1985,Z6496,Z1985,Z1985⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R Z7322 u16 16),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z331,Z4330,Z331,Z331⟩,⟨(R (R Z1224 u23 23) u56 56),Z5212,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R (R u43 Z2225 43) u59 59),(R Z6819 u88 88),(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,⟨(R (R Z3236 u59 59) u64 64),(R Z7444 u30 30),(R (R Z3236 u59 59) u64 64),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z4706 u112 112),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R Z1489 u30 30),(R Z5454 u93 93),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6967,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3521,Z7608,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3818,(R (R (R Z7793 u30 30) u64 64) u128 128),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4937,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1856,Z5992,Z1856,Z1856⟩,⟨(R u113 Z2720 113),Z7216,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4145 u78 78) u93 93),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1072 87),(R Z5095 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2021,(R (R (R Z6600 u30 30) u64 64) u128 128),Z2021,Z2021⟩,⟨(R Z2971 u42 42),(R (R Z7344 u16 16) u30 30),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨Z360,(R (R Z4451 u90 90) u112 112),Z360,Z360⟩,⟨Z1315,(R Z5266 u93 93),Z1315,Z1315⟩,⟨(R u43 Z2251 43),Z6859,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3351,(R (R Z7467 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z592,(R Z4761 u78 78),Z592,Z592⟩,⟨Z1582,(R Z5501 u112 112),Z1582,Z1582⟩,⟨(R u113 Z2516 113),(R (R Z6991 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3574,(R Z7644 u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3873,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z932,(R Z4982 u90 90),Z932,Z932⟩,⟨Z1885,(R (R Z6257 u16 16) u30 30),Z1885,Z1885⟩,⟨(R u120 Z2771 120),Z7244,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z263,(R Z4186 u78 78),Z263,Z263⟩,⟨Z1128,(R (R (R Z5143 u78 78) u93 93) u112 112),Z1128,Z1128⟩,⟨Z2062,Z6725,Z2062,Z2062⟩,⟨(R u45 Z3115 45),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z390,(R (R Z4535 u93 93) u112 112),Z390,Z390⟩,⟨(R (R u27 Z1383 27) u59 59),Z5319,(R (R u27 Z1383 27) u59 59),(R (R u27 Z1383 27) u59 59)⟩,⟨(R u109 Z2313 109),Z6906,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3412,(R Z7533 u30 30),Z3412,Z3412⟩⟩,⟨⟨Z612,Z4803,Z612,Z612⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5623 u90 90),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2532 49),(R (R Z7021 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3633,(R Z7667 u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z152,Z3984,Z152,Z152⟩,⟨Z997,Z5028,Z997,Z997⟩,⟨Z1953,Z6344,Z1953,Z1953⟩,⟨(R u120 (R u87 Z2817 87) 120),(R (R Z7292 u64 64) u128 128),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4236 u112 112),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1189 87),(R Z5170 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6779,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z3191,(R Z7423 u88 88),Z3191,Z3191⟩⟩,⟨⟨(R u65 Z440 65),Z4582,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1427,Z5381,Z1427,Z1427⟩,⟨(R u45 Z2338 45),Z6936,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3463,(R Z7579 u30 30),Z3463,Z3463⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4858 u93 93),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5716 u93 93),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2602 113),(R (R Z7106 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3688,(R (R (R Z7704 u30 30) u64 64) u128 128),Z3688,Z3688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3719,(R (R Z7729 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R (R Z697 u16 16) u30 30),Z4866,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u106 Z1768 106),(R Z5730 u93 93),(R u106 Z1768 106),(R u106 Z1768 106)⟩,⟨(R u113 Z2613 113),(R (R (R Z7117 u64 64) u88 88) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z161,Z4012,Z161,Z161⟩,⟨Z1002,(R Z5050 u112 112),Z1002,Z1002⟩,⟨Z1962,Z6412,Z1962,Z1962⟩,⟨(R u120 (R u87 Z2822 87) 120),(R (R Z7298 u16 16) u30 30),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨Z300,(R Z4270 u93 93),Z300,Z300⟩,⟨(R u87 Z1194 87),(R Z5192 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u106 (R Z2202 u105 105) 106),Z6789,(R u106 (R Z2202 u105 105) 106),(R u106 (R Z2202 u105 105) 106)⟩,⟨Z3204,(R Z7429 u88 88),Z3204,Z3204⟩⟩,⟨⟨Z470,(R Z4604 u112 112),Z470,Z470⟩,⟨(R u60 Z1433 60),Z5390,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6945 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3489,Z7589,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3774,(R Z7770 u30 30),(R u65 Z34 65)⟩,⟨Z775,(R (R Z4916 u78 78) u112 112),Z775,Z775⟩,⟨(R u107 Z1827 107),(R Z5782 u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u120 Z2673 120),Z7189,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z187,Z4120,Z187,Z187⟩,⟨Z1031,(R Z5079 u78 78),Z1031,Z1031⟩,⟨Z1991,Z6537,Z1991,Z1991⟩,⟨(R u113 Z2924 113),(R Z7330 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4426 u90 90) u93 93),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u27 Z1255 27),(R Z5237 u90 90),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨(R u107 Z2235 107),(R (R (R Z6828 u64 64) u88 88) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3261 u128 128),Z7450,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4738 u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R (R Z1566 u78 78) u90 90) u93 93),(R Z5463 u93 93),(R (R (R Z1566 u78 78) u90 90) u93 93),(R (R (R Z1566 u78 78) u90 90) u93 93)⟩,⟨(R u49 Z2505 49),(R (R Z6973 u30 30) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3546,Z7623,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3847,(R (R Z7816 u64 64) u128 128),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4947 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1866,Z6064,Z1866,Z1866⟩,⟨Z2742,(R Z7227 u88 88),Z2742,Z2742⟩⟩,⟨⟨(R u65 Z231 65),(R Z4150 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1099,(R (R Z5117 u78 78) u90 90),Z1099,Z1099⟩,⟨Z2046,(R (R Z6669 u64 64) u128 128),Z2046,Z2046⟩,⟨(R u107 Z3042 107),(R Z7357 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z372,(R Z4467 u90 90),Z372,Z372⟩,⟨Z1323,Z5276,Z1323,Z1323⟩,⟨(R u45 Z2298 45),(R (R Z6880 u64 64) u128 128),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3372,(R (R Z7488 u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨Z599,(R Z4773 u93 93),Z599,Z599⟩,⟨(R u87 Z1606 87),(R (R Z5601 u90 90) u93 93),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2521 113),Z6999,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3591,(R (R (R Z7651 u64 64) u88 88) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3878,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z968 87),(R Z4990 u90 90),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1890,(R (R (R Z6289 u16 16) u64 64) u128 128),Z1890,Z1890⟩,⟨(R u120 Z2776 120),Z7251,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z271,(R Z4202 u90 90),Z271,Z271⟩,⟨Z1139,(R Z5150 u78 78),Z1139,Z1139⟩,⟨(R u120 Z2078 120),(R Z6736 u88 88),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u109 Z3137 109),(R Z7402 u30 30),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z401,(R Z4552 u93 93),Z401,Z401⟩,⟨(R u27 Z1415 27),(R Z5343 u90 90),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u109 Z2320 109),(R Z6917 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3434,(R (R Z7565 u64 64) u128 128),Z3434,Z3434⟩⟩,⟨⟨Z617,(R (R Z4827 u90 90) u93 93),Z617,Z617⟩,⟨Z1663,(R (R Z5633 u90 90) u112 112),Z1663,Z1663⟩,⟨(R u113 Z2553 113),(R (R Z7033 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3649,(R (R (R Z7684 u64 64) u88 88) u128 128),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,(R Z7736 u30 30),(R u65 Z21 65)⟩,⟨(R Z748 u16 16),Z4882,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u106 Z1772 106),(R (R Z5745 u93 93) u112 112),(R u106 Z1772 106),(R u106 Z1772 106)⟩,⟨Z2626,(R Z7137 u30 30),Z2626,Z2626⟩⟩,⟨⟨Z166,Z4048,Z166,Z166⟩,⟨Z1006,(R (R Z5060 u78 78) u90 90),Z1006,Z1006⟩,⟨Z1970,(R Z6456 u88 88),Z1970,Z1970⟩,⟨(R u120 Z2867 120),(R Z7303 u16 16),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z321 u23 23),(R Z4294 u112 112),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R (R u87 Z1198 87) u88 88),Z5198,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u106 (R Z2206 u105 105) 106),Z6801,(R u106 (R Z2206 u105 105) 106),(R u106 (R Z2206 u105 105) 106)⟩,⟨(R Z3208 u128 128),Z7434,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u106 Z489 106),Z4644,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R (R (R Z1462 u90 90) u91 91) u124 124),(R (R Z5432 u90 90) u93 93),(R (R (R Z1462 u90 90) u91 91) u124 124),(R (R (R Z1462 u90 90) u91 91) u124 124)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6958 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3498,(R Z7597 u30 30),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3799,(R (R (R Z7781 u30 30) u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z811,(R Z4924 u90 90),Z811,Z811⟩,⟨Z1838,(R Z5831 u112 112),Z1838,Z1838⟩,⟨(R u49 Z2688 49),(R Z7193 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z191,(R Z4128 u78 78),Z191,Z191⟩,⟨(R Z1038 u88 88),(R Z5086 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1995,(R (R Z6565 u64 64) u128 128),Z1995,Z1995⟩,⟨(R Z2942 u105 105),(R (R (R Z7334 u16 16) u30 30) u88 88),(R Z2942 u105 105),(R Z2942 u105 105)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4436 u90 90),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R (R Z1302 u90 90) u91 91) u93 93),(R (R Z5242 u90 90) u112 112),(R (R (R Z1302 u90 90) u91 91) u93 93),(R (R (R Z1302 u90 90) u91 91) u93 93)⟩,⟨(R u107 Z2240 107),(R (R Z6847 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3318,(R Z7454 u30 30),Z3318,Z3318⟩⟩,⟨⟨Z579,(R Z4752 u78 78),Z579,Z579⟩,⟨(R (R Z1571 u78 78) u90 90),(R Z5468 u112 112),(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R u113 Z2509 113),(R Z6977 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3555,(R Z7633 u88 88),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,(R (R Z7832 u64 64) u128 128),(R u65 Z70 65)⟩,⟨Z895,Z4956,Z895,Z895⟩,⟨Z1876,(R (R Z6099 u64 64) u128 128),Z1876,Z1876⟩,⟨(R Z2757 u56 56),(R Z7234 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4158 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1107,(R (R (R Z5122 u78 78) u90 90) u112 112),Z1107,Z1107⟩,⟨Z2050,Z6716,Z2050,Z2050⟩,⟨(R (R u60 (R Z3074 u59 59) 60) u64 64),(R (R Z7366 u16 16) u30 30),(R (R u60 (R Z3074 u59 59) 60) u64 64),(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4515 u93 93),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1333 u30 30),Z5290,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u45 Z2305 45),Z6891,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3380,(R Z7502 u88 88),Z3380,Z3380⟩⟩,⟨⟨Z605,Z4784,Z605,Z605⟩,⟨(R (R Z1621 u91 91) u93 93),(R Z5608 u90 90),(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,⟨(R u49 Z2525 49),(R Z7003 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3614,(R (R Z7655 u30 30) u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3882,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z990,(R (R Z5007 u93 93) u112 112),Z990,Z990⟩,⟨(R u109 Z1918 109),(R Z6304 u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2787,(R Z7259 u30 30),Z2787,Z2787⟩⟩,⟨⟨Z277,(R Z4212 u93 93),Z277,Z277⟩,⟨(R Z1144 u88 88),(R Z5157 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u120 Z2085 120),(R Z6752 u88 88),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R Z3153 u93 93),Z7412,(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R Z405 u88 88),Z4560,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u27 Z1419 27),(R Z5350 u90 90),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u109 Z2327 109),(R Z6924 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3452,(R Z7570 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4833 u90 90) u112 112),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R Z1676 u88 88) u128 128),(R (R Z5646 u90 90) u112 112),(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,⟨(R u113 Z2557 113),(R (R Z7056 u16 16) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3671,Z7691,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,Z7744,(R u65 Z25 65)⟩,⟨Z752,(R Z4904 u78 78),Z752,Z752⟩,⟨(R u106 Z1777 106),(R Z5756 u112 112),(R u106 Z1777 106),(R u106 Z1777 106)⟩,⟨(R u60 Z2642 60),(R (R Z7151 u64 64) u128 128),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z175,(R Z4070 u90 90),Z175,Z175⟩,⟨Z1017,(R Z5065 u78 78),Z1017,Z1017⟩,⟨Z1981,(R Z6476 u88 88),Z1981,Z1981⟩,⟨(R (R u120 Z2887 120) u128 128),(R (R (R Z7319 u16 16) u64 64) u128 128),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z328,(R Z4325 u93 93),Z328,Z328⟩,⟨Z1218,Z5207,Z1218,Z1218⟩,⟨(R u43 Z2216 43),(R Z6809 u30 30),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3226,Z7440,Z3226,Z3226⟩⟩,⟨⟨(R u43 Z516 43),Z4672,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1477,(R (R Z5438 u90 90) u112 112),Z1477,Z1477⟩,⟨(R Z2457 u16 16),Z6963,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3506,(R Z7601 u30 30),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3813,(R (R (R Z7786 u30 30) u64 64) u128 128),(R u1 Z42 1)⟩,⟨(R (R Z827 u78 78) u112 112),(R Z4932 u112 112),(R (R Z827 u78 78) u112 112),(R (R Z827 u78 78) u112 112)⟩,⟨Z1850,Z5972,Z1850,Z1850⟩,⟨(R u113 Z2714 113),Z7200,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4138 u78 78) u90 90),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1064 u23 23),(R Z5092 u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2017,(R Z6588 u30 30),Z2017,Z2017⟩,⟨(R u60 Z2957 60),(R (R Z7341 u16 16) u88 88),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z356,(R Z4444 u90 90),Z356,Z356⟩,⟨Z1309,(R Z5259 u93 93),Z1309,Z1309⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z6852 u30 30),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨Z3325,(R Z7459 u30 30),Z3325,Z3325⟩⟩,⟨⟨(R Z588 u16 16),(R Z4758 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1576,Z5480,Z1576,Z1576⟩,⟨(R u113 Z2513 113),Z6982,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3564,(R Z7641 u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3864,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z921,Z4965,Z921,Z921⟩,⟨Z1882,(R (R Z6248 u16 16) u88 88),Z1882,Z1882⟩,⟨(R u120 Z2763 120),(R Z7239 u30 30),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z256,(R (R Z4172 u78 78) u112 112),Z256,Z256⟩,⟨(R Z1121 u30 30),(R (R Z5139 u78 78) u93 93),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2056,Z6721,Z2056,Z2056⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R (R Z7382 u16 16) u64 64) u128 128),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z384,(R Z4528 u93 93),Z384,Z384⟩,⟨(R u27 Z1371 27),(R Z5316 u93 93),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u45 Z2310 45),(R Z6901 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3395,(R (R (R Z7511 u64 64) u88 88) u128 128),Z3395,Z3395⟩⟩,⟨⟨Z609,(R Z4794 u112 112),Z609,Z609⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z5615 u90 90),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u49 Z2529 49),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3619,(R (R (R (R Z7659 u30 30) u64 64) u88 88) u128 128),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z146,(R Z3930 u93 93),Z146,Z146⟩,⟨Z994,(R Z5016 u112 112),Z994,Z994⟩,⟨(R u109 Z1931 109),Z6320,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2810 u23 23) u56 56),(R (R Z7271 u64 64) u128 128),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z289,Z4224,Z289,Z289⟩,⟨(R u87 Z1186 87),(R Z5164 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u120 Z2094 120),(R (R Z6767 u16 16) u88 88),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7419,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z429,(R Z4570 u112 112),Z429,Z429⟩,⟨(R u60 (R u27 Z1423 27) 60),(R Z5371 u93 93),(R u60 (R u27 Z1423 27) 60),(R u60 (R u27 Z1423 27) 60)⟩,⟨(R u45 Z2332 45),Z6933,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3458,(R Z7576 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u109 Z657 109),(R Z4851 u93 93),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5710 u93 93),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2579 49),(R Z7073 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3682,(R Z7697 u30 30),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3763,(R (R Z7762 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z762,(R (R Z4910 u78 78) u93 93),Z762,Z762⟩,⟨Z1807,Z5766,Z1807,Z1807⟩,⟨(R u120 Z2660 120),(R Z7175 u16 16),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z182,Z4084,Z182,Z182⟩,⟨Z1024,(R Z5073 u78 78),Z1024,Z1024⟩,⟨Z1987,Z6520,Z1987,Z1987⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R Z7323 u16 16) u30 30),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u87 Z332 87),Z4332,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R Z1225 u23 23) u56 56),(R Z5217 u112 112),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u107 Z2227 107),(R (R Z6820 u30 30) u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3237 u59 59),Z7445,(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4708 u112 112),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1490 u30 30),(R Z5455 u93 93),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u49 Z2490 49),Z6969,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3524,(R (R Z7611 u64 64) u128 128),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R (R (R Z7795 u30 30) u64 64) u128 128),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4939 u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1858,Z6012,Z1858,Z1858⟩,⟨(R u113 Z2725 113),Z7217,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4146 u78 78) u93 93),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1093 u93 93),(R (R Z5097 u78 78) u112 112),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2032,Z6616,Z2032,Z2032⟩,⟨(R u106 Z2978 106),(R Z7345 u16 16),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z363,(R (R Z4452 u90 90) u112 112),Z363,Z363⟩,⟨Z1316,(R Z5267 u93 93),Z1316,Z1316⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z6862 u64 64) u128 128),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3352,(R (R Z7473 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z593,(R (R Z4763 u78 78) u112 112),Z593,Z593⟩,⟨(R u27 Z1584 27),(R Z5502 u112 112),(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u113 Z2517 113),(R Z6992 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3575,(R Z7646 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3874,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z933 u90 90),(R Z4983 u90 90),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1886,(R Z6261 u16 16),Z1886,Z1886⟩,⟨(R u120 Z2772 120),Z7246,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z267,(R Z4188 u78 78),Z267,Z267⟩,⟨Z1129,(R (R Z5146 u78 78) u93 93),Z1129,Z1129⟩,⟨Z2064,Z6726,Z2064,Z2064⟩,⟨(R u45 Z3117 45),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z392,(R (R Z4536 u93 93) u112 112),Z392,Z392⟩,⟨(R (R u27 Z1384 27) u59 59),(R Z5322 u112 112),(R (R u27 Z1384 27) u59 59),(R (R u27 Z1384 27) u59 59)⟩,⟨(R u109 Z2315 109),Z6907,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3413,(R (R (R Z7538 u30 30) u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨Z613,Z4806,Z613,Z613⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5624 u90 90),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2549 113),Z7022,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3635,(R Z7669 u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z156,(R Z3998 u90 90),Z156,Z156⟩,⟨Z998,(R Z5031 u112 112),Z998,Z998⟩,⟨Z1955,(R (R Z6348 u64 64) u128 128),Z1955,Z1955⟩,⟨(R u120 Z2818 120),(R Z7294 u16 16),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z296,Z4246,Z296,Z296⟩,⟨(R u87 Z1190 87),(R Z5171 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u106 Z2195 106),(R Z6781 u88 88),(R u106 Z2195 106),(R u106 Z2195 106)⟩,⟨Z3193,(R Z7424 u88 88),Z3193,Z3193⟩⟩,⟨⟨(R u65 Z449 65),Z4584,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u60 Z1428 60),Z5382,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2339 45),(R Z6937 u30 30),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3464,Z7584,Z3464,Z3464⟩⟩,⟨⟨(R Z693 u16 16),Z4859,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1731,(R (R Z5720 u93 93) u112 112),Z1731,Z1731⟩,⟨(R u113 Z2603 113),(R Z7108 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3694,Z7708,Z3694,Z3694⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3722,(R (R Z7732 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z724,Z4867,Z724,Z724⟩,⟨Z1769,(R Z5731 u93 93),Z1769,Z1769⟩,⟨(R u113 Z2614 113),(R (R Z7127 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z162,Z4020,Z162,Z162⟩,⟨Z1003,Z5056,Z1003,Z1003⟩,⟨Z1964,(R Z6416 u30 30),Z1964,Z1964⟩,⟨(R u120 (R u87 Z2823 87) 120),(R Z7299 u16 16),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨Z302,(R Z4272 u93 93),Z302,Z302⟩,⟨(R (R u87 Z1195 87) u88 88),Z5193,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u106 (R Z2203 u105 105) 106),(R (R Z6792 u64 64) u128 128),(R u106 (R Z2203 u105 105) 106),(R u106 (R Z2203 u105 105) 106)⟩,⟨(R Z3205 u128 128),(R Z7430 u88 88),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z471,Z4620,Z471,Z471⟩,⟨Z1456,Z5396,Z1456,Z1456⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6946,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3491,Z7593,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z35,Z3793,(R (R (R Z7775 u30 30) u64 64) u128 128),Z35⟩,⟨Z776,(R Z4919 u78 78),Z776,Z776⟩,⟨(R u107 Z1828 107),Z5788,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2678 u124 124),(R Z7190 u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z188,(R Z4122 u78 78),Z188,Z188⟩,⟨Z1035,(R Z5080 u78 78),Z1035,Z1035⟩,⟨Z1992,Z6545,Z1992,Z1992⟩,⟨(R u113 Z2928 113),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z341,(R (R Z4428 u90 90) u93 93),Z341,Z341⟩,⟨(R u27 Z1267 27),(R Z5238 u90 90),(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨(R u107 Z2237 107),(R (R Z6838 u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3262 u128 128),Z7451,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R Z559 u91 91),(R Z4740 u93 93),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R (R (R Z1568 u78 78) u90 90) u93 93),Z5464,(R (R (R Z1568 u78 78) u90 90) u93 93),(R (R (R Z1568 u78 78) u90 90) u93 93)⟩,⟨(R u113 Z2506 113),(R Z6974 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3547,Z7628,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R (R Z7817 u64 64) u128 128),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4951,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1867,(R Z6068 u30 30),Z1867,Z1867⟩,⟨Z2754,(R Z7228 u88 88),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z232 65),(R Z4151 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1101,(R (R Z5118 u78 78) u90 90),Z1101,Z1101⟩,⟨Z2047,(R (R Z6712 u64 64) u128 128),Z2047,Z2047⟩,⟨(R (R Z3047 u91 91) u124 124),(R (R (R Z7361 u16 16) u64 64) u128 128),(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4468 u90 90),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1327,(R Z5280 u112 112),Z1327,Z1327⟩,⟨(R u45 Z2299 45),(R (R Z6883 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3373,(R Z7489 u88 88),Z3373,Z3373⟩⟩,⟨⟨Z602,Z4774,Z602,Z602⟩,⟨(R u87 Z1607 87),(R (R (R Z5603 u90 90) u93 93) u112 112),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨Z2522,(R (R Z7000 u64 64) u128 128),Z2522,Z2522⟩,⟨Z3593,(R (R Z7652 u30 30) u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3879,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z969 87),(R Z5002 u93 93),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u45 Z1892 45),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2778,Z7253,Z2778,Z2778⟩⟩,⟨⟨Z272,(R Z4203 u90 90),Z272,Z272⟩,⟨Z1140,(R (R Z5152 u78 78) u112 112),Z1140,Z1140⟩,⟨Z2079,(R Z6739 u30 30),Z2079,Z2079⟩,⟨(R u109 Z3139 109),Z7406,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z402 u88 88),Z4554,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u27 Z1416 27),(R Z5344 u90 90),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u109 Z2321 109),(R Z6919 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3436,(R Z7567 u88 88),Z3436,Z3436⟩⟩,⟨⟨Z618,(R Z4828 u90 90),Z618,Z618⟩,⟨(R Z1672 u88 88),(R Z5636 u90 90),(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R u113 Z2554 113),(R (R Z7036 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3652,(R (R (R Z7686 u64 64) u88 88) u128 128),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3741,(R Z7739 u30 30),(R u65 Z22 65)⟩,⟨(R Z749 u16 16),(R Z4896 u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u106 Z1774 106),(R (R Z5746 u93 93) u112 112),(R u106 Z1774 106),(R u106 Z1774 106)⟩,⟨Z2628,(R Z7139 u30 30),Z2628,Z2628⟩⟩,⟨⟨Z167,(R Z4052 u78 78),Z167,Z167⟩,⟨Z1007,(R (R Z5062 u78 78) u93 93),Z1007,Z1007⟩,⟨Z1976,(R (R Z6460 u30 30) u88 88),Z1976,Z1976⟩,⟨(R u120 Z2869 120),(R Z7305 u16 16),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z323 u23 23),(R Z4296 u112 112),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R u87 Z1199 87) u88 88),Z5199,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u43 Z2210 43),(R (R Z6805 u64 64) u128 128),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3209,(R Z7435 u30 30),Z3209,Z3209⟩⟩,⟨⟨(R u106 Z500 106),Z4648,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R (R (R Z1463 u90 90) u91 91) u124 124),(R Z5433 u90 90),(R (R (R Z1463 u90 90) u91 91) u124 124),(R (R (R Z1463 u90 90) u91 91) u124 124)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6959 u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3500,(R Z7598 u30 30),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3800,(R Z7782 u30 30),(R u1 Z39 1)⟩,⟨Z820,(R Z4926 u93 93),Z820,Z820⟩,⟨Z1840,(R Z5868 u112 112),Z1840,Z1840⟩,⟨(R u49 Z2694 49),Z7194,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z192,(R Z4130 u78 78),Z192,Z192⟩,⟨(R Z1040 u88 88),(R Z5087 u78 78),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1996,(R (R Z6568 u64 64) u128 128),Z1996,Z1996⟩,⟨Z2946,(R (R Z7335 u16 16) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z348,(R Z4438 u90 90),Z348,Z348⟩,⟨(R (R Z1304 u90 90) u91 91),(R Z5245 u90 90),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u107 (R Z2241 u105 105) 107),(R Z6849 u30 30),(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,⟨Z3322,(R Z7455 u30 30),Z3322,Z3322⟩⟩,⟨⟨Z585,(R Z4753 u78 78),Z585,Z585⟩,⟨Z1572,Z5471,Z1572,Z1572⟩,⟨(R u113 Z2510 113),(R Z6978 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3557,(R Z7635 u88 88),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R (R Z7839 u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z904,Z4958,Z904,Z904⟩,⟨Z1879,(R Z6236 u16 16),Z1879,Z1879⟩,⟨(R Z2758 u56 56),(R Z7236 u88 88),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z244,(R Z4160 u78 78),Z244,Z244⟩,⟨Z1108,(R (R Z5125 u78 78) u90 90),Z1108,Z1108⟩,⟨Z2051,Z6717,Z2051,Z2051⟩,⟨(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R Z7368 u16 16) u30 30),(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩⟩,⟨⟨Z380,(R Z4516 u93 93),Z380,Z380⟩,⟨(R u27 Z1361 27),(R Z5305 u112 112),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u45 Z2306 45),Z6893,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3382,(R (R Z7503 u30 30) u88 88),Z3382,Z3382⟩⟩,⟨⟨Z606,(R Z4786 u90 90),Z606,Z606⟩,⟨Z1625,(R Z5609 u90 90),Z1625,Z1625⟩,⟨(R u49 Z2526 49),(R Z7004 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3615,(R (R Z7656 u30 30) u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z991,(R Z5010 u93 93),Z991,Z991⟩,⟨(R u109 Z1924 109),Z6308,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2801,(R Z7263 u30 30),Z2801,Z2801⟩⟩,⟨⟨Z283,Z4214,Z283,Z283⟩,⟨(R Z1145 u88 88),(R Z5158 u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u120 Z2087 120),(R Z6755 u30 30),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨Z3158,Z7413,Z3158,Z3158⟩⟩,⟨⟨(R u1 Z408 1),Z4562,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 (R u27 Z1420 27) 60),(R Z5351 u90 90),(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,⟨(R u109 (R Z2328 u105 105) 109),(R Z6926 u16 16),(R u109 (R Z2328 u105 105) 109),(R u109 (R Z2328 u105 105) 109)⟩,⟨Z3454,(R Z7571 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u45 Z633 45),(R Z4836 u90 90),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R Z1677 u88 88) u128 128),(R Z5652 u90 90),(R (R Z1677 u88 88) u128 128),(R (R Z1677 u88 88) u128 128)⟩,⟨(R u113 Z2558 113),(R Z7062 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3672,Z7693,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3760,Z7746,(R u65 Z26 65)⟩,⟨Z753,(R Z4905 u78 78),Z753,Z753⟩,⟨Z1780,Z5759,Z1780,Z1780⟩,⟨(R u60 Z2643 60),Z7152,(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨Z176,(R Z4072 u90 90),Z176,Z176⟩,⟨Z1018,(R (R Z5068 u78 78) u112 112),Z1018,Z1018⟩,⟨Z1982,(R (R (R Z6489 u64 64) u88 88) u128 128),Z1982,Z1982⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R Z7320 u16 16) u88 88),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u87 Z329 87),(R Z4327 u93 93),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R Z1222 u23 23),(R Z5209 u90 90),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u43 Z2218 43),Z6814,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R (R Z3232 u59 59) u64 64),Z7442,(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4702 u112 112),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1487 u30 30),(R Z5441 u90 90),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6964,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3517,(R Z7603 u30 30),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3816,(R Z7787 u30 30),(R u1 Z43 1)⟩,⟨(R (R Z829 u78 78) u112 112),Z4935,(R (R Z829 u78 78) u112 112),(R (R Z829 u78 78) u112 112)⟩,⟨Z1851,Z5976,Z1851,Z1851⟩,⟨(R u113 Z2718 113),(R (R Z7201 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4139 u78 78) u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1065 u23 23),(R Z5093 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2018,(R (R (R Z6597 u30 30) u64 64) u128 128),Z2018,Z2018⟩,⟨(R u60 Z2959 60),(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z357,(R (R Z4449 u90 90) u112 112),Z357,Z357⟩,⟨Z1310,(R Z5261 u93 93),Z1310,Z1310⟩,⟨(R u43 Z2249 43),(R Z6854 u30 30),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3326,(R (R (R Z7460 u30 30) u64 64) u128 128),Z3326,Z3326⟩⟩,⟨⟨(R Z590 u16 16),(R Z4759 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u27 Z1578 27),Z5486,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u113 Z2514 113),Z6988,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3566,(R (R (R Z7642 u64 64) u88 88) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3866,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z930 u90 90),(R (R Z4980 u90 90) u93 93),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1883,(R Z6253 u16 16),Z1883,Z1883⟩,⟨(R u120 Z2764 120),Z7240,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z261,(R Z4182 u78 78),Z261,Z261⟩,⟨Z1126,(R (R Z5140 u78 78) u93 93),Z1126,Z1126⟩,⟨Z2058,(R Z6722 u30 30),Z2058,Z2058⟩,⟨Z3105,(R (R (R Z7387 u16 16) u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨Z386,(R (R Z4533 u93 93) u112 112),Z386,Z386⟩,⟨(R u27 Z1372 27),Z5317,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u45 Z2311 45),Z6902,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3399,Z7526,Z3399,Z3399⟩⟩,⟨⟨Z610,Z4798,Z610,Z610⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5616 u90 90),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2530 49),Z7012,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3620,(R Z7663 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z149,(R Z3954 u112 112),Z149,Z149⟩,⟨Z995,Z5019,Z995,Z995⟩,⟨Z1939,Z6332,Z1939,Z1939⟩,⟨(R u120 Z2815 120),(R (R Z7277 u64 64) u128 128),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z292,Z4228,Z292,Z292⟩,⟨(R u87 Z1187 87),(R Z5165 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R Z2097 u112 112),(R Z6771 u16 16),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R (R Z3184 u30 30) u64 64),Z7421,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4571 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1425,(R Z5372 u93 93),Z1425,Z1425⟩,⟨(R u45 Z2333 45),(R Z6934 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3460,(R (R (R Z7577 u64 64) u88 88) u128 128),Z3460,Z3460⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4854 u93 93) u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5712 u93 93) u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2588 49),(R (R Z7081 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3683,(R Z7699 u30 30),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3764,Z7764,(R u65 Z30 65)⟩,⟨Z772,(R Z4911 u78 78),Z772,Z772⟩,⟨(R u107 Z1815 107),Z5767,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u120 Z2661 120),(R (R Z7176 u16 16) u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z184,Z4092,Z184,Z184⟩,⟨Z1025,(R (R Z5075 u78 78) u90 90),Z1025,Z1025⟩,⟨Z1988,Z6528,Z1988,Z1988⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(R Z7325 u16 16),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u87 Z334 87),(R Z4350 u112 112),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R Z1226 u23 23) u56 56),Z5220,(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u107 Z2228 107),(R Z6821 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3248,Z7447,Z3248,Z3248⟩⟩,⟨⟨(R u107 Z545 107),Z4732,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1491 u30 30),(R Z5456 u93 93),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u49 Z2491 49),(R (R Z6970 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3525,Z7614,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3825,(R (R (R Z7796 u30 30) u64 64) u128 128),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4941 u93 93),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1859,Z6032,Z1859,Z1859⟩,⟨(R u113 Z2726 113),Z7223,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4147 u78 78) u93 93),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1095,(R Z5100 u78 78),Z1095,Z1095⟩,⟨Z2038,(R (R Z6628 u64 64) u128 128),Z2038,Z2038⟩,⟨(R u106 Z2989 106),(R Z7349 u16 16),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z365,(R Z4464 u90 90),Z365,Z365⟩,⟨Z1317,Z5268,Z1317,Z1317⟩,⟨(R u107 (R u106 Z2270 106) 107),(R (R Z6868 u64 64) u128 128),(R u107 (R u106 Z2270 106) 107),(R u107 (R u106 Z2270 106) 107)⟩,⟨Z3353,(R (R Z7482 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z594,(R Z4766 u78 78),Z594,Z594⟩,⟨(R u27 Z1585 27),(R (R Z5598 u90 90) u93 93),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u113 Z2518 113),Z6993,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3578,(R Z7647 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3875,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z934 u90 90),(R Z4984 u90 90),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1887,(R Z6265 u16 16),Z1887,Z1887⟩,⟨(R u120 Z2773 120),(R (R Z7247 u64 64) u128 128),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z268,Z4190,Z268,Z268⟩,⟨Z1130,(R (R Z5147 u78 78) u93 93),Z1130,Z1130⟩,⟨Z2067,Z6727,Z2067,Z2067⟩,⟨(R u45 Z3119 45),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z394,(R Z4546 u93 93),Z394,Z394⟩,⟨(R (R u27 Z1385 27) u59 59),Z5326,(R (R u27 Z1385 27) u59 59),(R (R u27 Z1385 27) u59 59)⟩,⟨(R u109 Z2316 109),Z6913,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3418,(R (R Z7545 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨Z614,(R Z4808 u112 112),Z614,Z614⟩,⟨Z1652,(R (R Z5627 u90 90) u112 112),Z1652,Z1652⟩,⟨(R u113 Z2550 113),(R (R Z7026 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3637,(R (R (R Z7672 u64 64) u88 88) u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z158,(R Z4000 u90 90),Z158,Z158⟩,⟨Z999,Z5034,Z999,Z999⟩,⟨Z1956,(R Z6356 u88 88),Z1956,Z1956⟩,⟨(R u120 Z2819 120),(R (R Z7295 u16 16) u88 88),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R Z297 u78 78),Z4248,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1191 87),(R (R Z5173 u78 78) u112 112),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u106 Z2197 106),Z6783,(R u106 Z2197 106),(R u106 Z2197 106)⟩,⟨Z3201,(R (R Z7425 u30 30) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R Z455 u105 105),Z4588,(R Z455 u105 105),(R Z455 u105 105)⟩,⟨(R u60 Z1429 60),Z5383,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6938,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3465,Z7586,Z3465,Z3465⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4860,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1754,(R Z5723 u93 93),Z1754,Z1754⟩,⟨(R u113 Z2604 113),(R (R Z7109 u30 30) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3696,(R (R Z7711 u64 64) u128 128),Z3696,Z3696⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36671 ok36671)
