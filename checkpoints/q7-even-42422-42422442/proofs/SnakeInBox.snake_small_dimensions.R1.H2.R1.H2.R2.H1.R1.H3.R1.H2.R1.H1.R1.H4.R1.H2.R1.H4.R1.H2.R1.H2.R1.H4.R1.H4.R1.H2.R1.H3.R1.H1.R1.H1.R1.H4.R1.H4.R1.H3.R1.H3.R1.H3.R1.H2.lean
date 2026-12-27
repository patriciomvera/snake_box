import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s30152 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107214597963804) (lf 57349) (lf 57349)) (node (lf 105014166282383) (lf 918839882200645660) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115691323553) (lf 116009617260582) (lf 106115691323553) (lf 106115691323553)) (node (lf 16040911047) (lf 8707655926492527198244) (lf 16040911047) (lf 16040911047))) (node (node (lf 110511187370119) (lf 954865381221548067) (lf 110511187370119) (lf 110511187370119)) (node (lf 90068884532266470469812234) (lf 8265006130714777223212) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 130306155323595) (lf 765699906710355976) (lf 130306155323595) (lf 130306155323595)) (node (lf 15369674933) (lf 1071986467645784144) (lf 15369674933) (lf 15369674933))) (node (node (lf 711647915559436422) (lf 7084360451406527102992) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 401425) (lf 1135020368277913658) (lf 401425) (lf 401425)) (node (lf 123709085573265) (lf 8707628891700623392780) (lf 123709085573265) (lf 123709085573265)) (lf 3359007)) (node (node (lf 83418980840616371656237060) (lf 7822257240352062128152) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4228341803) (lf 1004407179904008204) (lf 4228341803) (lf 4228341803)) (node (lf 2056395) (lf 130851816669204) (lf 2056395) (lf 2056395)) (lf 3473761))) (node (node (node (lf 1335443) (lf 878300893987373086) (lf 1335443) (lf 1335443)) (node (lf 123708011454617) (lf 138552290164764) (lf 123708011454617) (lf 123708011454617)) (node (lf 112713432342661) (lf 950363986791481392) (lf 112713432342661) (lf 112713432342661)) (node (lf 9224444023324234301610) (lf 8707800042780114944038) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9597722763) (lf 954870336271843392) (lf 9597722763) (lf 9597722763)) (node (lf 59926403964965) (lf 7822257255745224917044) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854109071898132620) (lf 7231916385199915925512) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2072827)) (node (node (lf 44533509398537) (lf 1135012668877832208) (lf 44533509398537) (lf 44533509398537)) (node (lf 133603213615283) (lf 8265096213702441074752) (lf 133603213615283) (lf 133603213615283)) (node (lf 12544200349672429731908) (lf 8707800028486463782924) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3244331)) (node (node (lf 3691192343) (lf 1135023664531144728) (lf 3691192343) (lf 3691192343)) (node (lf 4362559517) (lf 950363984509779982) (lf 4362559517) (lf 4362559517)) (node (lf 16980353229) (lf 792727003643379754) (lf 16980353229) (lf 16980353229)) (lf 3457393))) (node (node (node (lf 13221568645) (lf 138551552737324) (lf 13221568645) (lf 13221568645)) (node (lf 10773132750418740527108) (lf 1135007172259135518) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1646665) (lf 1062965523287736382) (lf 1646665) (lf 1646665)) (node (lf 16040935654) (lf 936845484885475376) (lf 16040935654) (lf 16040935654))) (node (node (lf 42334217805837) (lf 138552692867107) (lf 42334217805837) (lf 42334217805837)) (node (lf 95119232770189) (lf 8265096207105371308084) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405532717199) (lf 936823496263729160) (lf 131405532717199) (lf 131405532717199)) (lf 3187075)) (node (node (lf 114908697043081) (lf 864774695634042904) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339638464533) (lf 950336496316022792) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728663) (lf 130851413622798) (lf 1728663) (lf 1728663)) (lf 3244349)) (node (node (lf 84628054252196339615170568) (lf 864785690750451740) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4362592315) (lf 122606553661476) (lf 4362592315) (lf 4362592315)) (node (lf 942183) (lf 97867272749106) (lf 942183) (lf 942183)) (lf 878285499884830736))) (node (node (node (lf 11208351879) (lf 864791188510081078) (lf 11208351879) (lf 11208351879)) (node (lf 15503646887) (lf 1135030262003662878) (lf 15503646887) (lf 15503646887)) (node (lf 13893214411) (lf 5239505895649074839560) (lf 13893214411) (lf 13893214411)) (node (lf 16846315699) (lf 8707800049377184710706) (lf 16846315699) (lf 16846315699))) (node (node (lf 918828891447050372) (lf 819734300642738192) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3288653839) (lf 1135020368009478198) (lf 3288653839) (lf 3288653839)) (node (lf 53331750412305) (lf 882793497290637324) (lf 53331750412305) (lf 53331750412305)) (lf 3293453)) (node (node (lf 10134659219) (lf 1135001674298261528) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 130856044789768) (lf 100617327796375) (lf 100617327796375)) (node (lf 1007691) (lf 6567779561946705330196) (lf 1007691) (lf 1007691)) (lf 3391821)) (node (node (lf 12550660251) (lf 837769590141796380) (lf 12550660251) (lf 12550660251)) (node (lf 516127) (lf 15973638304) (lf 516127) (lf 516127)) (node (lf 1597603) (lf 936856485370658884) (lf 1597603) (lf 1597603)) (lf 878301993096364056)))) (node (node (node (node (lf 1106053) (lf 107215269134364) (lf 1106053) (lf 1106053)) (node (lf 8191210140627843104918) (lf 138551350525980) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115624206496) (lf 950356289807319082) (lf 106115624206496) (lf 106115624206496)) (node (lf 1621353597059760200) (lf 936838887815708708) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10268778629) (lf 1008913531397734458) (lf 10268778629) (lf 10268778629)) (node (lf 129205167022219) (lf 8265060173910305767468) (lf 129205167022219) (lf 129205167022219)) (node (lf 130306155323589) (lf 936836692550746120) (lf 130306155323589) (lf 130306155323589)) (lf 974903)) (node (node (lf 927828394321764486) (lf 7084369458605781860368) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12953460909) (lf 7527172407557188288576) (lf 12953460909) (lf 12953460909)) (node (lf 123709085524113) (lf 7674638245168773726220) (lf 123709085524113) (lf 123709085524113)) (lf 3490079)) (node (node (lf 99516071190661) (lf 7527136356769936703512) (lf 99516071190661) (lf 99516071190661)) (node (lf 138001528610995) (lf 1062965519932293132) (lf 138001528610995) (lf 138001528610995)) (node (lf 1810525) (lf 801730904363253796) (lf 1810525) (lf 1810525)) (lf 3162467))) (node (node (node (lf 872488965) (lf 864780749256523806) (lf 872488965) (lf 872488965)) (node (lf 1008911880453079192) (lf 6715389548831227346974) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 7822338331541218279556) (lf 130856045117488) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315497005) (lf 8707655929791062081578) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403045515) (lf 138551351337024) (lf 10403045515) (lf 10403045515)) (node (lf 3288703013) (lf 7527136372163099492404) (lf 3288703013) (lf 3288703013)) (node (lf 1504246261309063238) (lf 801715504221143048) (lf 1504246261309063238) (lf 1504246261309063238)) (lf 16980484317)) (node (node (lf 79724190736521) (lf 8265060158517142978576) (lf 79724190736521) (lf 79724190736521)) (node (lf 8929061901273753084066) (lf 7822338331533634011208) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14832804037) (lf 720657313769357326) (lf 14832804037) (lf 14832804037)) (lf 3457327)) (node (node (lf 10268893319) (lf 819741997224149020) (lf 10268893319) (lf 10268893319)) (node (lf 4362510381) (lf 122606285127700) (lf 4362510381) (lf 4362510381)) (node (lf 1826975) (lf 882798996190953514) (lf 1826975) (lf 1826975)) (lf 3252619))) (node (node (node (lf 11074183301) (lf 864790095440904244) (lf 11074183301) (lf 11074183301)) (node (lf 88255274414894044026257412) (lf 7379562407478526738462) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729796874249) (lf 950373883738456132) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407344877774) (lf 8707718983484380266544) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 81000834017453136398098436) (lf 138553498271779) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 130304007577765) (lf 7822257256844736544822) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781650092566125297806) (lf 720654015100207116) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 3293443)) (node (node (lf 97317584773257) (lf 954846689523630104) (lf 97317584773257) (lf 97317584773257)) (node (lf 12148170901) (lf 950350789967396872) (lf 12148170901) (lf 12148170901)) (node (lf 122059885166742) (lf 1071971070053580814) (lf 122059885166742) (lf 122059885166742)) (lf 3375425)) (node (node (lf 88520954912905) (lf 954857684640038940) (lf 88520954912905) (lf 88520954912905)) (node (lf 4362592287) (lf 122606956314666) (lf 4362592287) (lf 4362592287)) (node (lf 1925349) (lf 130853830393906) (lf 1925349) (lf 1925349)) (lf 878301992559493136))) (node (node (node (lf 7305658333200028598407) (lf 927848737836482614) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11879637157) (lf 1135006073687015468) (lf 11879637157) (lf 11879637157)) (node (lf 13893197963) (lf 630578718380752904) (lf 13893197963) (lf 13893197963)) (node (lf 16980533461) (lf 936856480001851448) (lf 16980533461) (lf 16980533461))) (node (node (lf 43432789811215) (lf 918813493921284112) (lf 43432789811215) (lf 43432789811215)) (node (lf 4228210703) (lf 7379562422871689527354) (lf 4228210703) (lf 4228210703)) (node (lf 6510223437) (lf 130852622270476) (lf 6510223437) (lf 6510223437)) (lf 3522833)) (node (node (lf 12013756563) (lf 7822230218754297856024) (lf 12013756563) (lf 12013756563)) (node (lf 100617260679318) (lf 116009215295500) (lf 100617260679318) (lf 100617260679318)) (node (lf 1827037) (lf 6567833605142233874452) (lf 1827037) (lf 1827037)) (lf 3539279)) (node (node (lf 1946329101) (lf 927841584031383580) (lf 1946329101) (lf 1946329101)) (node (lf 105015911309471) (lf 950356289404665892) (lf 105015911309471) (lf 105015911309471)) (node (lf 7047258149) (lf 130855843659856) (lf 7047258149) (lf 7047258149)) (lf 1008913529116033048)))) (node (node (node (node (lf 1597573) (lf 113262784528412) (lf 1597573) (lf 1597573)) (node (lf 88521357598865) (lf 1008916274136809500) (lf 88521357598865) (lf 88521357598865)) (node (lf 1663171) (lf 950363986388828202) (lf 1663171) (lf 1663171)) (node (lf 16846266603) (lf 1062939679261524004) (lf 16846266603) (lf 16846266603))) (node (node (lf 110511187435657) (lf 138551552852026) (lf 110511187435657) (lf 110511187435657)) (node (lf 8633913990596238000266) (lf 1135023665873322028) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130306155323533) (lf 7231862342004387381256) (lf 130306155323533) (lf 130306155323533)) (lf 1007723)) (node (node (lf 26939175854093) (lf 7084387473004291375120) (lf 26939175854093) (lf 26939175854093)) (node (lf 105564995944592) (lf 1135017070145634368) (lf 105564995944592) (lf 105564995944592)) (node (lf 1008921229187940496) (lf 7674647252368028483596) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3227941)) (node (node (lf 810731505810817156) (lf 1135012669414703128) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 138001260109995) (lf 116009215311886) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241820749) (lf 936838893184614436) (lf 6241820749) (lf 6241820749)) (lf 3211625))) (node (node (node (lf 1409392645) (lf 927848736225869854) (lf 1409392645) (lf 1409392645)) (node (lf 319523) (lf 6715425577628246376478) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 116010422960178) (lf 1630279) (lf 1630279)) (node (lf 139104127393965) (lf 130853292671018) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13624500363) (lf 1008916280780783688) (lf 13624500363) (lf 13624500363)) (node (lf 59926672416781) (lf 1135012671293751348) (lf 59926672416781) (lf 59926672416781)) (node (lf 1504245711217672206) (lf 74773770469384) (lf 1504245711217672206) (lf 1504245711217672206)) (lf 25636552766)) (node (node (lf 88520417992841) (lf 8265096187314162008080) (lf 88520417992841) (lf 88520417992841)) (node (lf 1482805) (lf 1135023667752370248) (lf 1482805) (lf 1482805)) (node (lf 974937) (lf 936836692953399310) (lf 974937) (lf 974937)) (lf 3195187)) (node (node (lf 10671546503) (lf 918821190502694940) (lf 10671546503) (lf 10671546503)) (node (lf 11658630516849915559964) (lf 116008409301012) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 193520556802136) (lf 130853293522986) (lf 193520556802136) (lf 193520556802136)) (lf 3416479))) (node (node (node (lf 1006706695) (lf 1008913530995081268) (lf 1006706695) (lf 1006706695)) (node (lf 12148056197) (lf 8265006123018195828766) (lf 12148056197) (lf 12148056197)) (node (lf 114912455598217) (lf 1062972121565462608) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047094321) (lf 8707746005082144538672) (lf 7047094321) (lf 7047094321))) (node (node (lf 95117487743109) (lf 684626310076760080) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062946280693907620) (lf 7600923349557583544374) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 44535523156041) (lf 6493920523659648335884) (lf 44535523156041) (lf 44535523156041)) (lf 3547567)) (node (node (lf 6493974569610265067656) (lf 7084261376612771282968) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 34638441930803) (lf 950357387037261832) (lf 34638441930803) (lf 34638441930803)) (node (lf 6510288969) (lf 801728704534691860) (lf 6510288969) (lf 6510288969)) (lf 3547567)) (node (node (lf 87971199107208) (lf 837768490630152220) (lf 87971199107208) (lf 87971199107208)) (node (lf 34638576148511) (lf 14966587448) (lf 34638576148511) (lf 34638576148511)) (node (lf 1925351) (lf 10738270264) (lf 1925351) (lf 1925351)) (lf 918841536031588368))) (node (node (node (lf 40133852209157) (lf 138550680248374) (lf 40133852209157) (lf 40133852209157)) (node (lf 96768164659336) (lf 7084387488397454164012) (lf 96768164659336) (lf 96768164659336)) (node (lf 59928820162629) (lf 720654014831771656) (lf 59928820162629) (lf 59928820162629)) (node (lf 2072789) (lf 130857722282040) (lf 2072789) (lf 2072789))) (node (node (lf 5301854223) (lf 138548129005584) (lf 5301854223) (lf 5301854223)) (node (lf 1360121175547920398) (lf 8265006138411358617658) (lf 1360121175547920398) (lf 1360121175547920398)) (node (lf 53331750363153) (lf 738667311682322444) (lf 53331750363153) (lf 53331750363153)) (lf 3375385)) (node (node (lf 15944596496389) (lf 7379517368183718068248) (lf 15944596496389) (lf 15944596496389)) (node (lf 31339772813337) (lf 950350790235832332) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810587) (lf 792714905257377812) (lf 1810587) (lf 1810587)) (lf 3473749)) (node (node (lf 1288063580369010710) (lf 864793387331960860) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 105565935583390) (lf 950373881590972452) (lf 105565935583390) (lf 105565935583390)) (node (lf 1941733) (lf 6494019616045590200356) (lf 1941733) (lf 1941733)) (lf 107212987154460)))) (node (node (node (node (lf 1597575) (lf 123158389325852) (lf 1597575) (lf 1597575)) (node (lf 123705863954577) (lf 1008918473160097820) (lf 123705863954577) (lf 123705863954577)) (node (lf 97926681079912863791333380) (lf 1062965521945559082) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040943819) (lf 7674638259462424887334) (lf 16040943819) (lf 16040943819))) (node (node (lf 1138699) (lf 918841539252813888) (lf 1138699) (lf 1138699)) (node (lf 26941055131661) (lf 7822239241346715402292) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306960629901) (lf 765686707202113544) (lf 130306960629901) (lf 130306960629901)) (lf 16980598971)) (node (node (lf 44533509398543) (lf 7527136352371890192400) (lf 44533509398543) (lf 44533509398543)) (node (lf 92487031319406406334308386) (lf 1135019269168922688) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1728707) (lf 1071961174314565644) (lf 1728707) (lf 1728707)) (lf 3162407)) (node (node (lf 954862087049461892) (lf 1135019266484568088) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1126004372998013082) (lf 950352989393338382) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101305037) (lf 792724804620124198) (lf 15101305037) (lf 15101305037)) (lf 3309933))) (node (node (node (lf 4630814725) (lf 138551552622622) (lf 4630814725) (lf 4630814725)) (node (lf 1368227) (lf 8264952079822667284510) (lf 1368227) (lf 1368227)) (node (lf 13490512007) (lf 14160822328) (lf 13490512007) (lf 13490512007)) (node (lf 1135037413930401964) (lf 1062942977796407338) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 24740957921293) (lf 954876383787122766) (lf 24740957921293) (lf 24740957921293)) (node (lf 7315234829) (lf 8265060178308352278580) (lf 7315234829) (lf 7315234829)) (node (lf 114912858267791) (lf 7674701293364533772296) (lf 114912858267791) (lf 114912858267791)) (lf 16980385985)) (node (node (lf 114909770817679) (lf 774702701744455704) (lf 114909770817679) (lf 114909770817679)) (node (lf 3557187621) (lf 1135030265090670668) (lf 3557187621) (lf 3557187621)) (node (lf 581655) (lf 1071950179332341774) (lf 581655) (lf 581655)) (lf 3178809)) (node (node (lf 31337759285257) (lf 138549068546076) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564735) (lf 116008409694228) (lf 1564735) (lf 1564735)) (node (lf 15101304993) (lf 936845490254381104) (lf 15101304993) (lf 15101304993)) (lf 3441023))) (node (node (node (lf 10134560903) (lf 138551552802868) (lf 10134560903) (lf 10134560903)) (node (lf 8412526040113556504708) (lf 8265060166213724373022) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114362699792520) (lf 15973638248) (lf 114362699792520) (lf 114362699792520)) (node (lf 202317119488048) (lf 1062946276331290672) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 774698310208405636) (lf 1134990678644949008) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288686631) (lf 7527172402059630149686) (lf 3288686631) (lf 3288686631)) (node (lf 53331750412361) (lf 765699906978791436) (lf 53331750412361) (lf 53331750412361)) (lf 3326217)) (node (node (lf 7674638256168252833928) (lf 6862963498122637312024) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 93696104730989123407855638) (lf 950373879711924232) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1007709) (lf 936836693356052500) (lf 1007709) (lf 1007709)) (lf 3293509)) (node (node (lf 3959660571) (lf 927840484519739420) (lf 3959660571) (lf 3959660571)) (node (lf 4228341791) (lf 116012436684880) (lf 4228341791) (lf 4228341791)) (node (lf 1990891) (lf 936853186835775550) (lf 1990891) (lf 1990891)) (lf 89620398440472))) (node (node (node (lf 9740205143286557491204) (lf 878307492936286266) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11812520072) (lf 7379562415175108132908) (lf 11812520072) (lf 11812520072)) (node (lf 100344827939109294114947140) (lf 7674485120582419595272) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1745077) (lf 1071971073274806334) (lf 1745077) (lf 1745077))) (node (node (lf 113809185431687) (lf 7084324422609508073488) (lf 113809185431687) (lf 113809185431687)) (node (lf 3288702993) (lf 1135017069742981178) (lf 3288702993) (lf 3288702993)) (node (lf 123709085573325) (lf 6494019602851450667020) (lf 123709085573325) (lf 123709085573325)) (lf 3375389)) (node (node (lf 46732801187861) (lf 1135007171856482328) (lf 46732801187861) (lf 46732801187861)) (node (lf 1405158271937331252) (lf 950356287794053132) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1826971) (lf 936830091722686484) (lf 1826971) (lf 1826971)) (lf 3318163)) (node (node (lf 88521357615255) (lf 954865381221548060) (lf 88521357615255) (lf 88521357615255)) (node (lf 4362592313) (lf 130856045019172) (lf 4362592313) (lf 4362592313)) (node (lf 1876133) (lf 8707628904894762926116) (lf 1876133) (lf 1876133)) (lf 107214463729692))))) (node (node (node (node (node (lf 90117) (lf 102265520603164) (lf 90117) (lf 90117)) (node (lf 87421577519247) (lf 927847081589604380) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575601) (lf 116009617653798) (lf 12953575601) (lf 12953575601)) (node (lf 16040911015) (lf 1071953479343669284) (lf 16040911015) (lf 16040911015))) (node (node (lf 13490004103) (lf 954865386523361338) (lf 13490004103) (lf 13490004103)) (node (lf 102815948431499) (lf 1135012670756880428) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912724082829) (lf 792721504474628104) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135040162306883764) (lf 130857722282088) (lf 1135040162306883764) (lf 1135040162306883764))) (node (node (lf 7600770206283894702214) (lf 7822230214356251344912) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4362477613) (lf 8265096210403906191418) (lf 4362477613) (lf 4362477613)) (node (lf 123709085556937) (lf 792710503989641228) (lf 123709085556937) (lf 123709085556937)) (lf 3408159)) (node (node (lf 99516071190675) (lf 8264979098121896673304) (lf 99516071190675) (lf 99516071190675)) (node (lf 3959840811) (lf 950367282910494732) (lf 3959840811) (lf 3959840811)) (node (lf 1663131) (lf 1071986463619252244) (lf 1663131) (lf 1663131)) (lf 3490145))) (node (node (node (lf 1597587) (lf 819744752982736926) (lf 1597587) (lf 1597587)) (node (lf 123708011454609) (lf 1008922871206674460) (lf 123708011454609) (lf 123708011454609)) (node (lf 117111478853765) (lf 950373882396278832) (lf 117111478853765) (lf 117111478853765)) (node (lf 1941613) (lf 7010555475006696325162) (lf 1941613) (lf 1941613))) (node (node (lf 10403029131) (lf 1008911880586788928) (lf 10403029131) (lf 10403029131)) (node (lf 3020251149) (lf 8264979113515059462196) (lf 3020251149) (lf 3020251149)) (node (lf 8707854107422429315212) (lf 7674638242969750470664) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16980599021)) (node (node (lf 10035389090457605750796) (lf 7527172381168909221904) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 102816619585683) (lf 1135023667215499328) (lf 102816619585683) (lf 102816619585683)) (node (lf 102762089264516544363790356) (lf 1071971069919363084) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3309867)) (node (node (lf 3691241495) (lf 1135030261601009688) (lf 3691241495) (lf 3691241495)) (node (lf 3959857197) (lf 130856044838926) (lf 3959857197) (lf 3959857197)) (node (lf 1135030266232471756) (lf 801734202898137130) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3482023))) (node (node (node (lf 10000375941) (lf 819754099167117364) (lf 10000375941) (lf 10000375941)) (node (lf 10773348927599370608674) (lf 7084387480700872769566) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 57729796874309) (lf 1062972120357503038) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407344877774) (lf 1062946276330897456) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 80999653353768227677749252) (lf 138552693514324) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739125925) (lf 1135023666410192948) (lf 130303739125925) (lf 130303739125925)) (node (lf 131405532684431) (lf 8707800026287440527368) (lf 131405532684431) (lf 131405532684431)) (lf 3195139)) (node (node (lf 97317584773261) (lf 900803493189877784) (lf 97317584773261) (lf 97317584773261)) (node (lf 3557072917) (lf 1004379691844468744) (lf 3557072917) (lf 3557072917)) (node (lf 1827015) (lf 1071961174448783374) (lf 1827015) (lf 1827015)) (lf 3277117)) (node (node (lf 10330573028832560988168) (lf 900814488306286620) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362592311) (lf 116009618112550) (lf 4362592311) (lf 4362592311)) (node (lf 942147) (lf 855781796473192498) (lf 942147) (lf 942147)) (lf 89619861569552))) (node (node (node (lf 13355835527) (lf 878307492667850806) (lf 13355835527) (lf 13355835527)) (node (lf 15503515783) (lf 7084360466799689891884) (lf 15503515783) (lf 15503515783)) (node (lf 15772262603) (lf 720652915320127496) (lf 15772262603) (lf 15772262603)) (node (lf 2072819) (lf 130853829935154) (lf 2072819) (lf 2072819))) (node (node (lf 918828891648401540) (lf 837748699420655632) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4228259855) (lf 8265096208204882935862) (lf 4228259855) (lf 4228259855)) (node (lf 5436465169) (lf 936836692819181580) (lf 5436465169) (lf 5436465169)) (lf 3375377)) (node (node (lf 10403094675) (lf 6715425574329711493144) (lf 10403094675) (lf 10403094675)) (node (lf 105015642742935) (lf 950337596096102412) (lf 105015642742935) (lf 105015642742935)) (node (lf 614427) (lf 738671706507608084) (lf 614427) (lf 614427)) (lf 3359055)) (node (node (lf 12550627475) (lf 864791188308672540) (lf 12550627475) (lf 12550627475)) (node (lf 106115691405495) (lf 15973736608) (lf 106115691405495) (lf 106115691405495)) (node (lf 8929278100447367282850) (lf 1062957274937262148) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 878304192119652376)))) (node (node (node (node (lf 1138821) (lf 109962102112284) (lf 1138821) (lf 1138821)) (node (lf 8191210140627843104910) (lf 918844280247222300) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 565315) (lf 1004399485335765034) (lf 565315) (lf 565315)) (node (lf 1925227) (lf 1062939679261130788) (lf 1925227) (lf 1925227))) (node (node (lf 110511187370117) (lf 138550947823651) (lf 110511187370117) (lf 110511187370117)) (node (lf 837764100167843978) (lf 1135019267826745388) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912724033677) (lf 1062937482117349384) (lf 114912724033677) (lf 114912724033677)) (lf 7986798647)) (node (node (lf 927828394254614662) (lf 7822239221555506102288) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11879686289) (lf 7600959383852160712768) (lf 11879686289) (lf 11879686289)) (node (lf 1008921229322191048) (lf 792710507210866700) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3522847)) (node (node (lf 117108257235077) (lf 7600923333064909127704) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015911211163) (lf 1062972117002059788) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321749) (lf 90170691354660) (lf 6510321749) (lf 6510321749)) (lf 3195235))) (node (node (node (lf 1409359877) (lf 878307491057238046) (lf 1409359877) (lf 1409359877)) (node (lf 1008911880453079184) (lf 6862963501421172195358) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8412634141899923931268) (lf 130856850423856) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13429720636300764741676) (lf 1071953479746322474) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 11476787339) (lf 138551350550592) (lf 11476787339) (lf 11476787339)) (node (lf 26941055082509) (lf 7600923348458071916596) (lf 26941055082509) (lf 26941055082509)) (node (lf 12322785372643846045710) (lf 7674647250169005228040) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 25636585590)) (node (node (lf 88520417992845) (lf 1135019265947697168) (lf 88520417992845) (lf 88520417992845)) (node (lf 8929043885775664726162) (lf 8265060189303468556360) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14295802005) (lf 765699907113009166) (lf 14295802005) (lf 14295802005)) (lf 3506479)) (node (node (lf 12282175639) (lf 837756396002066460) (lf 12282175639) (lf 12282175639)) (node (lf 4362510365) (lf 950349691261059092) (lf 4362510365) (lf 4362510365)) (node (lf 1843297) (lf 936842191719497770) (lf 1843297) (lf 1843297)) (lf 3449251))) (node (node (node (lf 13221666949) (lf 878307492533633076) (lf 13221666949) (lf 13221666949)) (node (lf 12148121765) (lf 7527136360068471586846) (lf 12148121765) (lf 12148121765)) (node (lf 99135164195684672269221896) (lf 1062965523690389572) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315726417) (lf 1071961176730484784) (lf 7315726417) (lf 7315726417))) (node (node (lf 95117487743115) (lf 138553498820704) (lf 95117487743115) (lf 95117487743115)) (node (lf 130304007577741) (lf 1135009372893036598) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781650092566125265038) (lf 6493893502061884063756) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 3326211)) (node (node (lf 114909770817673) (lf 1008889885857382424) (lf 114909770817673) (lf 114909770817673)) (node (lf 12148056213) (lf 1004393985495842824) (lf 12148056213) (lf 12148056213)) (node (lf 6510288981) (lf 738678309751390228) (lf 6510288981) (lf 6510288981)) (lf 3440961)) (node (node (lf 720660063086346376) (lf 1008900880973791260) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 532543) (lf 116010289201200) (lf 532543) (lf 532543)) (node (lf 1990885) (lf 104464342564920) (lf 1990885) (lf 1990885)) (lf 878304191582781456))) (node (node (node (lf 1122313) (lf 954870335600754742) (lf 1122313) (lf 1122313)) (node (lf 11208532105) (lf 6863008545114027376684) (lf 11208532105) (lf 11208532105)) (node (lf 8634004080183119200394) (lf 7231754255613330292744) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16980533429) (lf 114356189265976) (lf 16980533429) (lf 16980533429))) (node (node (lf 5301739535) (lf 927820693310242832) (lf 5301739535) (lf 5301739535)) (node (lf 4228177935) (lf 7527136375461634375738) (lf 4228177935) (lf 4228177935)) (node (lf 53331750395921) (lf 6272631652368769122316) (lf 53331750395921) (lf 53331750395921)) (lf 3391763)) (node (node (lf 7748434236364146507923) (lf 8264952076524132401176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 104465886920854) (lf 122606285062156) (lf 104465886920854) (lf 104465886920854)) (node (lf 1810643) (lf 792714902036152340) (lf 1810643) (lf 1810643)) (lf 3375445)) (node (node (lf 10478164980977407000588) (lf 954863182198259740) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 864796144299327646) (lf 1004399484933111844) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7315693637) (lf 129753110380648) (lf 7315693637) (lf 7315693637)) (lf 138549405089816)))) (node (node (node (node (lf 1138823) (lf 116559171977244) (lf 1138823) (lf 1138823)) (node (lf 106113677910169) (lf 138551887462428) (lf 106113677910169) (lf 106113677910169)) (node (lf 1613893) (lf 950367284923760682) (lf 1613893) (lf 1613893)) (node (lf 15906726091) (lf 130852890411044) (lf 15906726091) (lf 15906726091))) (node (node (lf 13490069641) (lf 900825489529700416) (lf 13490069641) (lf 13490069641)) (node (lf 1053944578863022218) (lf 1135030262943186988) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130306960629957) (lf 7674584199774221926408) (lf 130306960629957) (lf 130306960629957)) (lf 1007675)) (node (node (lf 44531361898509) (lf 7822257235954015617040) (lf 44531361898509) (lf 44531361898509)) (node (lf 1466419) (lf 7600977398250670227520) (lf 1466419) (lf 1466419)) (node (lf 696403) (lf 8707664920497642422284) (lf 696403) (lf 696403)) (lf 3260709)) (node (node (lf 954846693886673028) (lf 7527172385566955733016) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 855786745484361882) (lf 122606285078542) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6241820701) (lf 90170691747876) (lf 6241820701) (lf 6241820701)) (lf 3342697))) (node (node (node (lf 2483134469) (lf 954870333990141982) (lf 2483134469) (lf 2483134469)) (node (lf 352291) (lf 7084360459103108497438) (lf 352291) (lf 352291)) (node (lf 5302198343) (lf 1062965522482430002) (lf 5302198343) (lf 5302198343)) (node (lf 1135037413930598604) (lf 8707718980185845383210) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7453250302387237781643) (lf 138551888470088) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3020201997) (lf 8265042163909842763828) (lf 3020201997) (lf 3020201997)) (node (lf 131405666967755) (lf 1062924286098341896) (lf 131405666967755) (lf 131405666967755)) (lf 210014909153342)) (node (node (lf 97316511015049) (lf 1135023663994273808) (lf 97316511015049) (lf 97316511015049)) (node (lf 3825639475) (lf 1135030264822235208) (lf 3825639475) (lf 3825639475)) (node (lf 729111) (lf 1062937482520002574) (lf 729111) (lf 729111)) (lf 3227955)) (node (node (lf 12282224791) (lf 927828389891653660) (lf 12282224791) (lf 12282224791)) (node (lf 1423172670513905708) (lf 950363984912433172) (lf 1423172670513905708) (lf 1423172670513905708)) (node (lf 193520556802128) (lf 96767761121328) (lf 193520556802128) (lf 193520556802128)) (lf 3359103))) (node (node (node (lf 2617319431) (lf 138550545121315) (lf 2617319431) (lf 2617319431)) (node (lf 15369412773) (lf 1135012669817356318) (lf 15369412773) (lf 15369412773)) (node (lf 114362699792580) (lf 130856045379664) (lf 114362699792580) (lf 114362699792580)) (node (lf 202317388120144) (lf 936845486496284720) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 112709673787525) (lf 6346364587667236257808) (lf 112709673787525) (lf 112709673787525)) (node (lf 1062946280693907596) (lf 7822284278442500816950) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53331750412365) (lf 1071938084570038284) (lf 53331750412365) (lf 53331750412365)) (lf 3178761)) (node (node (lf 7674566190327676371080) (lf 7822131139562495524888) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 31339772796967) (lf 116007603994632) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288921) (lf 87970862792724) (lf 6510288921) (lf 6510288921)) (lf 3178821)) (node (node (lf 87971199090824) (lf 864790088797028380) (lf 87971199090824) (lf 87971199090824)) (node (lf 4228341815) (lf 116011228725310) (lf 4228341815) (lf 4228341815)) (node (lf 1990887) (lf 129753110380600) (lf 1990887) (lf 1990887)) (lf 1008913528579162128))) (node (node (node (lf 40133852274697) (lf 138550679461942) (lf 40133852274697) (lf 40133852274697)) (node (lf 11812520100) (lf 7822257251347178405932) (lf 11812520100) (lf 11812520100)) (node (lf 44535388872717) (lf 6493893499862860808200) (lf 44535388872717) (lf 44535388872717)) (node (lf 2072757) (lf 7674728344649111994430) (lf 2072757) (lf 2072757))) (node (node (lf 87420906365067) (lf 7084261372214724771856) (lf 87420906365067) (lf 87420906365067)) (node (lf 1360121175547887630) (lf 1135012671696404538) (lf 1360121175547887630) (lf 1360121175547887630)) (node (lf 5436416017) (lf 8707601870102859120652) (lf 5436416017) (lf 5436416017)) (lf 3408153)) (node (node (lf 29139004497941) (lf 7527091320773662916632) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953558553) (lf 1004393985764278284) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827027) (lf 1071953478269927444) (lf 1827027) (lf 1827027)) (lf 3539285)) (node (node (lf 1288063580369010702) (lf 900822184887795740) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 105565935550622) (lf 1004417077119418404) (lf 105565935550622) (lf 105565935550622)) (node (lf 15906676933) (lf 765702100364902436) (lf 15906676933) (lf 15906676933)) (lf 94568939094044)))) (node (node (node (node (lf 1204363) (lf 16912769052) (lf 1204363) (lf 1204363)) (node (lf 123708011454623) (lf 138552155930652) (lf 123708011454623) (lf 123708011454623)) (node (lf 97926681115941660810297348) (lf 130856045068330) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040943787) (lf 1071953479477887014) (lf 16040943787) (lf 16040943787))) (node (node (lf 1006739467) (lf 927847087293972544) (lf 1006739467) (lf 1006739467)) (node (lf 59926672416811) (lf 8264961099116549947444) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707854109071898132676) (lf 7231889363602151653384) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16846315707)) (node (node (lf 26939175837705) (lf 7600923328666862616592) (lf 26939175837705) (lf 26939175837705)) (node (lf 92487031301390908245950482) (lf 7822347334334842257472) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1990867) (lf 7674728317161321299980) (lf 1990867) (lf 1990867)) (lf 3211559)) (node (node (lf 954862087250813060) (lf 7822347312344609701912) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1126002723126591642) (lf 1004396184921784334) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16980386013) (lf 936839992696242214) (lf 16980386013) (lf 16980386013)) (lf 3342701))) (node (node (node (lf 9463472261) (lf 864785697394393132) (lf 9463472261) (lf 9463472261)) (node (lf 1400995) (lf 1135006072747491358) (lf 1400995) (lf 1400995)) (node (lf 15503843527) (lf 129756532932664) (lf 15503843527) (lf 15503843527)) (node (lf 9298226494919463764140) (lf 801737494453698608) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 42333143965709) (lf 1008919579315667022) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318390292645) (lf 1135019268363616308) (lf 97318390292645) (lf 97318390292645)) (node (lf 131405666967695) (lf 855758702970912776) (lf 131405666967695) (lf 131405666967695)) (lf 1843393)) (node (node (lf 114910844559503) (lf 810731499300290584) (lf 114910844559503) (lf 114910844559503)) (node (lf 3557187605) (lf 1135023668155023438) (lf 3557187605) (lf 3557187605)) (node (lf 974871) (lf 7674638246268285353998) (lf 974871) (lf 974871)) (lf 3211577)) (node (node (lf 10330428896601853558792) (lf 810742494416699420) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738356244535) (lf 1062965520469164052) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101206689) (lf 96767761514544) (lf 15101206689) (lf 15101206689)) (lf 3473791))) (node (node (node (lf 11208302727) (lf 878304194132918326) (lf 11208302727) (lf 11208302727)) (node (lf 1368103) (lf 1135019266887221278) (lf 1368103) (lf 1368103)) (node (lf 114362699776136) (lf 15973736552) (lf 114362699776136) (lf 114362699776136)) (node (lf 1990771) (lf 130853695717424) (lf 1990771) (lf 1990771))) (node (node (lf 918813498284261508) (lf 711647907975233552) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4228259883) (lf 1135017069474545718) (lf 4228259883) (lf 4228259883)) (node (lf 5436465225) (lf 792721504743063564) (lf 5436465225) (lf 5436465225)) (lf 3178765)) (node (node (lf 1204243) (lf 7084324427007554584600) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 1004417075240370184) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 761883) (lf 1062937482922655764) (lf 761883) (lf 761883)) (lf 3342661)) (node (node (lf 3959676955) (lf 954862082686615580) (lf 3959676955) (lf 3959676955)) (node (lf 4228309023) (lf 14161281128) (lf 4228309023) (lf 4228309023)) (node (lf 1925315) (lf 104464342908990) (lf 1925315) (lf 1925315)) (lf 107212584484888))) (node (node (node (lf 84122371432583) (lf 900827140340645946) (lf 84122371432583) (lf 84122371432583)) (node (lf 11812503688) (lf 7527136367765052981292) (lf 11812503688) (lf 11812503688)) (node (lf 100344237589254090412032012) (lf 666607515399782408) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16980418773) (lf 1071971073677459524) (lf 16980418773) (lf 16980418773))) (node (node (lf 113810124972175) (lf 1135001673761390608) (lf 113810124972175) (lf 113810124972175)) (node (lf 401453) (lf 7600977394952135344186) (lf 401453) (lf 401453)) (node (lf 114912858316945) (lf 7010528436916257636364) (lf 114912858316945) (lf 114912858316945)) (lf 3391773)) (node (node (lf 83417800140907063963435012) (lf 7084387477402337886232) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1405158271937314840) (lf 1004399483322499084) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1728715) (lf 1071961174851436564) (lf 1728715) (lf 1728715)) (lf 3375457)) (node (node (lf 88521357615247) (lf 1008908577555300380) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362592305) (lf 130856850325540) (lf 4362592305) (lf 4362592305)) (node (lf 15369543845) (lf 1071950180808736804) (lf 15369543845) (lf 15369543845)) (lf 100059182293020))))) (node (node (node (node (node (lf 155655) (lf 107214866432028) (lf 155655) (lf 155655)) (node (lf 105014032031887) (lf 954868679756480540) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575585) (lf 1062965521677123622) (lf 12953575585) (lf 12953575585)) (node (lf 15503777959) (lf 801730897383931940) (lf 15503777959) (lf 15503777959))) (node (node (lf 84122371432581) (lf 954865381221621818) (lf 84122371432581) (lf 84122371432581)) (node (lf 129205167038635) (lf 1135017068803457068) (lf 129205167038635) (lf 129205167038635)) (node (lf 112713566560397) (lf 87970057486344) (lf 112713566560397) (lf 112713566560397)) (lf 974963)) (node (node (lf 927820697673220230) (lf 8264952072126085890064) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3288702993) (lf 1135023666812846138) (lf 3288702993) (lf 3288702993)) (node (lf 114912724066449) (lf 7010555458514021908492) (lf 114912724066449) (lf 114912724066449)) (lf 3440927)) (node (node (lf 117108257235091) (lf 1135009370879770648) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015911276715) (lf 950373879980359692) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056347) (lf 765702107344224292) (lf 2056347) (lf 2056347)) (lf 3514795))) (node (node (node (lf 7158066364012550996100) (lf 878301993499017246) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 864779649745617040) (lf 138552692867100) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 117111747289221) (lf 1062965522348212272) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315742797) (lf 7674638261661448142890) (lf 7315742797) (lf 7315742797))) (node (node (lf 11476770955) (lf 1008913531800387648) (lf 11476770955) (lf 11476770955)) (node (lf 7315234859) (lf 1135009372758818868) (lf 7315234859) (lf 7315234859)) (node (lf 8707854109071898083468) (lf 792708308187611144) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2072813)) (node (node (lf 10035389090457605750792) (lf 7822320286348798918672) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 133603213631667) (lf 1135030264285364288) (lf 133603213631667) (lf 133603213631667)) (node (lf 12544200349672429731860) (lf 1062926485121990668) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3359023)) (node (node (lf 10268893331) (lf 774706000279355420) (lf 10268893331) (lf 10268893331)) (node (lf 3959857181) (lf 130856850145294) (lf 3959857181) (lf 3959857181)) (node (lf 1843423) (lf 93469226237994) (lf 1843423) (lf 1843423)) (lf 3506545))) (node (node (node (lf 11074117765) (lf 837768497676632116) (lf 11074117765) (lf 11074117765)) (node (lf 10773348923200854310916) (lf 7822257243650597011486) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120437257) (lf 130856045232190) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040935630) (lf 130853695324208) (lf 16040935630) (lf 16040935630))) (node (node (lf 81000834017446539126980612) (lf 138552692867139) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739125901) (lf 1135030263480057908) (lf 130303739125901) (lf 130303739125901)) (node (lf 8781650092566125297862) (lf 1071971069650927624) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3219847)) (node (node (lf 114909770817677) (lf 918817891967795224) (lf 114909770817677) (lf 114909770817677)) (node (lf 99517816152213) (lf 950340894362599432) (lf 99517816152213) (lf 99517816152213)) (node (lf 1826967) (lf 7674728318260832927758) (lf 1826967) (lf 1826967)) (lf 3309885)) (node (node (lf 10330573028832560971784) (lf 918828887084204060) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35738356211743) (lf 122606687879206) (lf 35738356211743) (lf 35738356211743)) (node (lf 106994141370981130044981282) (lf 936846589766008882) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 107212047613968))) (node (node (node (lf 11208417415) (lf 900827140072210486) (lf 11208417415) (lf 11208417415)) (node (lf 127005875298439) (lf 7527082324569524437036) (lf 127005875298439) (lf 127005875298439)) (node (lf 13758980235) (lf 6272523563778688778248) (lf 13758980235) (lf 13758980235)) (node (lf 1990869) (lf 1071986465632518194) (lf 1990869) (lf 1990869))) (node (node (lf 1171471) (lf 864770297587531792) (lf 1171471) (lf 1171471)) (node (lf 4228210727) (lf 1135023666544410678) (lf 4228210727) (lf 4228210727)) (node (lf 53331750395977) (lf 87970326315020) (lf 53331750395977) (lf 53331750395977)) (lf 3408145)) (node (node (lf 12013707411) (lf 6862999526919656341528) (lf 12013707411) (lf 12013707411)) (node (lf 104465887019174) (lf 1004380791624548364) (lf 104465887019174) (lf 104465887019174)) (node (lf 1007643) (lf 7674584206371291693076) (lf 1007643) (lf 1007643)) (lf 3457359)) (node (node (lf 12550627467) (lf 900819985864507420) (lf 12550627467) (lf 12550627467)) (node (lf 106115691405471) (lf 950352990869733412) (lf 106115691405471) (lf 106115691405471)) (node (lf 7315726437) (lf 114359947558992) (lf 7315726437) (lf 7315726437)) (lf 878307490654584856)))) (node (node (node (node (lf 1204357) (lf 109964249595932) (lf 1204357) (lf 1204357)) (node (lf 8191210140627843072142) (lf 927851479636181020) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1614019) (lf 950357389318963242) (lf 1614019) (lf 1614019)) (node (lf 7315742763) (lf 130852890017828) (lf 7315742763) (lf 7315742763))) (node (node (lf 13490004101) (lf 138550948683834) (lf 13490004101) (lf 13490004101)) (node (lf 1053944578930204834) (lf 1135020367338389548) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 130306960662733) (lf 130852622237704) (lf 130306960662733) (lf 130306960662733)) (lf 2056315)) (node (node (lf 1187857) (lf 8264961079325340647440) (lf 1187857) (lf 1187857)) (node (lf 106114751766673) (lf 7822320312737077985344) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008921229322190992) (lf 8707655913298387664908) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3178789)) (node (node (lf 117110136316053) (lf 7822284261949826400280) (lf 117110136316053) (lf 117110136316053)) (node (lf 138001528610987) (lf 130856850128908) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510321741) (lf 855774099891798052) (lf 6510321741) (lf 6510321741)) (lf 3309923))) (node (node (node (lf 2483101701) (lf 900827138461597726) (lf 2483101701) (lf 2483101701)) (node (lf 1008911880453030032) (lf 7084324430306089467934) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8412670170696942895236) (lf 950367285460631602) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130307900154029) (lf 1071954579257966634) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13624270987) (lf 138551552901184) (lf 13624270987) (lf 13624270987)) (node (lf 3288702989) (lf 7822284277342989189172) (lf 3288702989) (lf 3288702989)) (node (lf 1504246261309063182) (lf 882780298319167496) (lf 1504246261309063182) (lf 1504246261309063182)) (lf 210014909153342)) (node (node (lf 97316511015053) (lf 7822347307946563190800) (lf 97316511015053) (lf 97316511015053)) (node (lf 8929061900174174208146) (lf 1135019269705793608) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 990909030104334484) (lf 792721504877281294) (lf 990909030104334484) (lf 990909030104334484)) (lf 3522863)) (node (node (lf 10671546515) (lf 864777994168942620) (lf 10671546515) (lf 10671546515)) (node (lf 4362444829) (lf 950350790772703252) (lf 4362444829) (lf 4362444829)) (node (lf 1585320401323098192) (lf 93469226631210) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3187075))) (node (node (node (lf 13221798021) (lf 927848737702264884) (lf 13221798021) (lf 13221798021)) (node (lf 11611185285) (lf 7600923336363444011038) (lf 11611185285) (lf 11611185285)) (node (lf 114912455614661) (lf 116012436226128) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315726385) (lf 7674728336952530599984) (lf 7315726385) (lf 7315726385))) (node (node (lf 112709673787531) (lf 138553498271811) (lf 112709673787531) (lf 112709673787531)) (node (lf 130303739076749) (lf 7379562420672666271798) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092016033906830) (lf 7674485122781442850828) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3350935)) (node (node (lf 114910844559497) (lf 138548665876504) (lf 114910844559497) (lf 114910844559497)) (node (lf 99517749035156) (lf 950352988990685192) (lf 99517749035156) (lf 99517749035156)) (node (lf 5973385289) (lf 765699907515662356) (lf 5973385289) (lf 5973385289)) (lf 3506497)) (node (node (lf 87971199107220) (lf 138550008184860) (lf 87971199107220) (lf 87971199107220)) (node (lf 4362592287) (lf 122607358967856) (lf 4362592287) (lf 4362592287)) (node (lf 1876163) (lf 107762877497400) (lf 1876163) (lf 1876163)) (lf 864780748316999696))) (node (node (node (lf 40133852209159) (lf 1008913531129298998) (lf 40133852209159) (lf 40133852209159)) (node (lf 11879637129) (lf 7084369473998944649260) (lf 11879637129) (lf 11879637129)) (node (lf 1679437) (lf 7674476113383164837896) (lf 1679437) (lf 1679437)) (node (lf 16309199029) (lf 1062963868517138488) (lf 16309199029) (lf 16309199029))) (node (node (lf 2080497675) (lf 954842291477118992) (lf 2080497675) (lf 2080497675)) (node (lf 1360121175547920422) (lf 7600923351756606799930) (lf 1360121175547920422) (lf 1360121175547920422)) (node (lf 5436448785) (lf 6493992581253686394892) (lf 5436448785) (lf 5436448785)) (lf 3178773)) (node (node (lf 1220629) (lf 1135006072344838168) (lf 1220629) (lf 1220629)) (node (lf 855784546461073558) (lf 950349690724188172) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1810635) (lf 7010555462912068419604) (lf 1810635) (lf 1810635)) (lf 3391829)) (node (node (lf 1302559) (lf 1008906378532012060) (lf 1302559) (lf 1302559)) (node (lf 105565935583414) (lf 116009483042852) (lf 105565935583414) (lf 105565935583414)) (node (lf 7315693605) (lf 15973220456) (lf 7315693605) (lf 7315693605)) (lf 138551552573464)))) (node (node (node (node (lf 1204359) (lf 116561319460892) (lf 1204359) (lf 1204359)) (node (lf 123705863954585) (lf 927853678659469340) (lf 123705863954585) (lf 123705863954585)) (node (lf 46734412161093) (lf 950373881993625642) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906726059) (lf 1071986464692994084) (lf 15906726059) (lf 15906726059))) (node (node (lf 13490135177) (lf 900827140743299136) (lf 13490135177) (lf 13490135177)) (node (lf 1417261) (lf 6863008549512073887796) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 7674593206973476683784) (lf 121509793800333) (lf 121509793800333)) (lf 16980599027)) (node (node (lf 26939175854089) (lf 1135009370342899728) (lf 26939175854089) (lf 26939175854089)) (node (lf 32439284441139) (lf 7822338327135587500096) (lf 32439284441139) (lf 32439284441139)) (node (lf 679955) (lf 1062926485121597452) (lf 679955) (lf 679955)) (lf 3309861)) (node (node (lf 954862087250813074) (lf 8265042148516679974936) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1126004372998078634) (lf 950350790370050062) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6241755165) (lf 1062939682751217700) (lf 6241755165) (lf 6241755165)) (lf 3178861))) (node (node (node (lf 4630618117) (lf 1008913529518686238) (lf 4630618117) (lf 4630618117)) (node (lf 417827) (lf 7527082316872943042590) (lf 417827) (lf 417827)) (node (lf 13893181639) (lf 130856045133874) (lf 13893181639) (lf 13893181639)) (node (lf 1135037413930598572) (lf 1071961176327831594) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1155085) (lf 1008918479804039244) (lf 1155085) (lf 1155085)) (node (lf 7315234853) (lf 1135017069340327988) (lf 7315234853) (lf 7315234853)) (node (lf 114912858300559) (lf 130851010969608) (lf 114912858300559) (lf 114912858300559)) (lf 2072801)) (node (node (lf 114908697059465) (lf 1135030261064138768) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339638579237) (lf 8265069198701746569292) (lf 31339638579237) (lf 31339638579237)) (node (lf 680007) (lf 130852622286862) (lf 680007) (lf 680007)) (lf 3359031)) (node (node (lf 12282159239) (lf 954849988058529820) (lf 12282159239) (lf 12282159239)) (node (lf 1423169371576303644) (lf 950367283447365652) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 193520556769360) (lf 855780696961564720) (lf 193520556769360) (lf 193520556769360)) (lf 3383707))) (node (node (node (lf 2617368583) (lf 138550546030644) (lf 2617368583) (lf 2617368583)) (node (lf 99517413499013) (lf 7527172388865490616350) (lf 99517413499013) (lf 99517413499013)) (node (lf 936859236700815496) (lf 130856850686032) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 202317388120112) (lf 8707800048277673082928) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 112711552868493) (lf 7084234350616960499728) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062944631225090188) (lf 8265006136212335362102) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436465229) (lf 738678309214519308) (lf 5436465229) (lf 5436465229)) (lf 3211529)) (node (node (lf 7674638247921714299016) (lf 1134993977716752408) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 34638441930791) (lf 122604673761288) (lf 34638441930791) (lf 34638441930791)) (node (lf 5973286937) (lf 855771900063236116) (lf 5973286937) (lf 5973286937)) (lf 3195205)) (node (node (lf 1269787) (lf 900818886352863260) (lf 1269787) (lf 1269787)) (node (lf 4228341791) (lf 122608298491966) (lf 4228341791) (lf 4228341791)) (node (lf 1892547) (lf 15973220408) (lf 1892547) (lf 1892547)) (lf 138549405024272))) (node (node (node (lf 9739988966106397196292) (lf 138551552819254) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 96768164659336) (lf 8264979109117012951084) (lf 96768164659336) (lf 96768164659336)) (node (lf 59928820162573) (lf 639585917635510280) (lf 59928820162573) (lf 59928820162573)) (node (lf 1876181) (lf 882809987549134910) (lf 1876181) (lf 1876181))) (node (node (lf 113809185431691) (lf 7822131135164449013776) (lf 113809185431691) (lf 113809185431691)) (node (lf 1360121175145234446) (lf 7527172404258653405242) (lf 1360121175145234446) (lf 1360121175145234446)) (node (lf 6510223377) (lf 7674593209172499939340) (lf 6510223377) (lf 6510223377)) (lf 3424537)) (node (node (lf 46731190542357) (lf 7600878297068635340824) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953542169) (lf 950352989259120652) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827019) (lf 801722101290909716) (lf 1827019) (lf 1827019)) (lf 3424599)) (node (node (lf 1288063580368977934) (lf 918836583665713180) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 105015844192414) (lf 1062965521542905892) (lf 105015844192414) (lf 105015844192414)) (node (lf 15906676901) (lf 7674611236765148987428) (lf 15906676901) (lf 15906676901)) (lf 107213926793244)))) (node (node (node (node (lf 1335435) (lf 16913031196) (lf 1335435) (lf 1335435)) (node (lf 106113677861009) (lf 954876376337989660) (lf 106113677861009) (lf 106113677861009)) (node (lf 117111747322053) (lf 130856850374698) (lf 117111747322053) (lf 117111747322053)) (node (lf 16846250155) (lf 1071954578989531174) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885787659) (lf 927848738507571264) (lf 2885787659) (lf 2885787659)) (node (lf 3020251173) (lf 1135007173735530548) (lf 3020251173) (lf 3020251173)) (node (lf 8117504253868195217548) (lf 7674611221371986198536) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16846250171)) (node (node (lf 44531361882121) (lf 7822284257551779889168) (lf 44531361882121) (lf 44531361882121)) (node (lf 102816619602099) (lf 8265069192104676802624) (lf 102816619602099) (lf 102816619602099)) (node (lf 1728659) (lf 8707745985290935238668) (lf 1728659) (lf 1728659)) (lf 3309863)) (node (node (lf 1237015) (lf 1135020365996212248) (lf 1237015) (lf 1237015)) (node (lf 4362559541) (lf 950357387439915022) (lf 4362559541) (lf 4362559541)) (node (lf 14832804045) (lf 1062940782262845478) (lf 14832804045) (lf 14832804045)) (lf 3285391))) (node (node (node (lf 10000343173) (lf 878307491996762156) (lf 10000343173) (lf 10000343173)) (node (lf 1466531) (lf 6863008537417445982238) (lf 1466531) (lf 1466531)) (node (lf 13893165191) (lf 15973638200) (lf 13893165191) (lf 13893165191)) (node (lf 1135037413527748780) (lf 1071954579660619824) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 42334217707533) (lf 138552291123278) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318390292621) (lf 7822347327737772490804) (lf 97318390292621) (lf 97318390292621)) (node (lf 131405532717255) (lf 7674728314962298044424) (lf 131405532717255) (lf 131405532717255)) (lf 16913268928)) (node (node (lf 88520417976457) (lf 819738698689249304) (lf 88520417976457) (lf 88520417976457)) (node (lf 3825639461) (lf 1135030265224888398) (lf 3825639461) (lf 3825639461)) (node (lf 12618104419557378146326) (lf 1071953477867274254) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 3277113)) (node (node (lf 10330573011789929414664) (lf 819749693805658140) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362592315) (lf 130856044888084) (lf 4362592315) (lf 4362592315)) (node (lf 1013431976714698912) (lf 1062946279820984368) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3506559))) (node (node (node (lf 13355786375) (lf 864791188308672547) (lf 13355786375) (lf 13355786375)) (node (lf 10847144912192639614982) (lf 1135020366398865438) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1663051) (lf 130857723125868) (lf 1663051) (lf 1663051)) (node (lf 2056435) (lf 1071986465498300464) (lf 2056435) (lf 2056435))) (node (node (lf 7527046280383705464964) (lf 774698303697944592) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288686607) (lf 1135019268497834038) (lf 3288686607) (lf 3288686607)) (node (lf 44535523123217) (lf 87970325921804) (lf 44535523123217) (lf 44535523123217)) (lf 3244301)) (node (node (lf 3422724115) (lf 7822194189957278826520) (lf 3422724115) (lf 3422724115)) (node (lf 105015642841255) (lf 116007604387848) (lf 105015642841255) (lf 105015642841255)) (node (lf 1007699) (lf 130852622336020) (lf 1007699) (lf 1007699)) (lf 3424585)) (node (node (lf 10671579283) (lf 1008905279020367900) (lf 10671579283) (lf 10671579283)) (node (lf 516151) (lf 129756533358700) (lf 516151) (lf 516151)) (node (lf 1925283) (lf 1062953976402378814) (lf 1925283) (lf 1925283)) (lf 878288798956634136))) (node (node (node (lf 9731907719) (lf 918841538850160698) (lf 9731907719) (lf 9731907719)) (node (lf 1400875) (lf 7600923344060025405484) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947084) (lf 7231790284410349322248) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980418741) (lf 1062957271447568452) (lf 16980418741) (lf 16980418741))) (node (node (lf 113810124955787) (lf 6715425569931664982032) (lf 113810124955787) (lf 113810124955787)) (node (lf 4362477585) (lf 1135019268766269498) (lf 4362477585) (lf 4362477585)) (node (lf 123709085573321) (lf 7674611223571009454092) (lf 123709085573321) (lf 123709085573321)) (lf 3440925)) (node (node (lf 83418980840614172431630340) (lf 7379535382582227583000) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1531963) (lf 950357387305697292) (lf 1531963) (lf 1531963)) (node (lf 2056403) (lf 8707800032884510294036) (lf 2056403) (lf 2056403)) (lf 3408225)) (node (node (lf 105014166282395) (lf 138550947823644) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362543153) (lf 950352991003951142) (lf 4362543153) (lf 4362543153)) (node (lf 1892455) (lf 7674638258362913259556) (lf 1892455) (lf 1892455)) (lf 100066497314844))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 105564055535644) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8191075032088930599054) (lf 1008911876090232860) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953460897) (lf 130856045035558) (lf 12953460897) (lf 12953460897)) (node (lf 130857387475110) (lf 1071954578855313444) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 9731907717) (lf 954870335869190202) (lf 9731907717) (lf 9731907717)) (node (lf 129204227498123) (lf 7822338316140471222316) (lf 129204227498123) (lf 129204227498123)) (node (lf 130305886871693) (lf 855771899257929736) (lf 130305886871693) (lf 130305886871693)) (lf 974951)) (node (node (lf 927828394321764490) (lf 1135006071807967248) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4362477585) (lf 1135030263882711098) (lf 4362477585) (lf 4362477585)) (node (lf 123709085556881) (lf 7231916387398939181068) (lf 123709085556881) (lf 123709085556881)) (lf 3473695)) (node (node (lf 117110136283283) (lf 7379562404179991855128) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015911276699) (lf 1004417075508805644) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956932425629850) (lf 792723705108496420) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3539297))) (node (node (node (lf 1089541) (lf 878304192522305566) (lf 1089541) (lf 1089541)) (node (lf 1008894837821472912) (lf 138553498271772) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8412670172896167502018) (lf 1062972119417978928) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693645) (lf 792726999885283370) (lf 7315693645) (lf 7315693645))) (node (node (lf 13624254603) (lf 138551350525987) (lf 13624254603) (lf 13624254603)) (node (lf 59926403964941) (lf 7379562419573154644020) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695823) (lf 8707655911099364409352) (lf 1695823) (lf 1695823)) (lf 2072797)) (node (node (lf 10035389090457605734408) (lf 1135017066924408848) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 133603213598867) (lf 7600977402648716738632) (lf 133603213598867) (lf 133603213598867)) (node (lf 12544200348022960848916) (lf 1071986463082381324) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3408175)) (node (node (lf 10671562903) (lf 810734797835190300) (lf 10671562903) (lf 10671562903)) (node (lf 3959791645) (lf 116009215361044) (lf 3959791645) (lf 3959791645)) (node (lf 1827023) (lf 855777398426681386) (lf 1827023) (lf 1827023)) (lf 3539313))) (node (node (node (lf 13221601413) (lf 878304193998700596) (lf 13221601413) (lf 13221601413)) (node (lf 10773348927598900822020) (lf 1135009371282423838) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729259970569) (lf 130856850538558) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040902862) (lf 7674701315354766327856) (lf 16040902862) (lf 16040902862))) (node (node (lf 81000834017453136196747268) (lf 138552693776468) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 97318390243469) (lf 7084387493895012302902) (lf 97318390243469) (lf 97318390243469)) (node (lf 8191291231262545068174) (lf 1062924286098735112) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 3252619)) (node (node (lf 114910844559501) (lf 927825091356753944) (lf 114910844559501) (lf 114910844559501)) (node (lf 12148170917) (lf 116009215262728) (lf 12148170917) (lf 12148170917)) (node (lf 1630359) (lf 936826794798612494) (lf 1630359) (lf 1630359)) (lf 3350935)) (node (node (lf 88520954929289) (lf 927836086473162780) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362592311) (lf 116009886548010) (lf 4362592311) (lf 4362592311)) (node (lf 1892581) (lf 1062947379332612146) (lf 1892581) (lf 1892581)) (lf 878288798419763216))) (node (node (node (lf 13356032135) (lf 918841538581725238) (lf 13356032135) (lf 13356032135)) (node (lf 1035927981061849222) (lf 8264952087519248678956) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15772278987) (lf 6493884492663606050824) (lf 15772278987) (lf 15772278987)) (node (lf 1990837) (lf 130854634897464) (lf 1990837) (lf 1990837))) (node (node (lf 2080514063) (lf 900799095143366672) (lf 2080514063) (lf 2080514063)) (node (lf 2886000655) (lf 1135030263614275638) (lf 2886000655) (lf 2886000655)) (node (lf 5436448841) (lf 1062937482385784844) (lf 5436448841) (lf 5436448841)) (lf 3457297)) (node (node (lf 12013723795) (lf 7084360455804573614104) (lf 12013723795) (lf 12013723795)) (node (lf 104465887019158) (lf 950340894631034892) (lf 104465887019158) (lf 104465887019158)) (node (lf 12765696388744587329562) (lf 8707601874500905631764) (lf 12765696388744587329562) (lf 12765696388744587329562)) (lf 3490127)) (node (node (lf 837756402512576650) (lf 918834384642424860) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115691372703) (lf 1004396186398179364) (lf 106115691372703) (lf 106115691372703)) (node (lf 7047258181) (lf 1062963872007028816) (lf 7047258181) (lf 7047258181)) (lf 927848735823216664)))) (node (node (node (node (lf 1335429) (lf 112163272884252) (lf 1335429) (lf 1335429)) (node (lf 8191210140077751713934) (lf 954873077803057180) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630403) (lf 116009885696042) (lf 1630403) (lf 1630403)) (node (lf 16040960235) (lf 8707800041680603316260) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268844169) (lf 138550947897402) (lf 10268844169) (lf 10268844169)) (node (lf 1053936882281627786) (lf 8265096202707324796972) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 121510062301325) (lf 738665109437841416) (lf 121510062301325) (lf 121510062301325)) (lf 1007731)) (node (node (lf 9346855575561) (lf 1135007171319611408) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953460881) (lf 8265042170506912530496) (lf 12953460881) (lf 12953460881)) (node (lf 1008921229322158224) (lf 1071953477733056524) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3195173)) (node (node (lf 117110136283269) (lf 8265006119719660945432) (lf 117110136283269) (lf 117110136283269)) (node (lf 102816351084699) (lf 950340894765252622) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321693) (lf 882795697656070180) (lf 6510321693) (lf 6510321693)) (lf 3342691))) (node (node (node (lf 4630585349) (lf 918841536971112478) (lf 4630585349) (lf 4630585349)) (node (lf 303139) (lf 1135001674700914718) (lf 303139) (lf 303139)) (node (lf 8412670172895966150788) (lf 950373882530496562) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307497500845) (lf 1062942977796014122) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11476885643) (lf 954873085252239432) (lf 11476885643) (lf 11476885643)) (node (lf 7315267629) (lf 8265006135112823734324) (lf 7315267629) (lf 7315267629)) (node (lf 1504246261309030414) (lf 936823494652919816) (lf 1504246261309030414) (lf 1504246261309030414)) (lf 25636585534)) (node (node (lf 114908697059469) (lf 1135020365459341328) (lf 114908697059469) (lf 114908697059469)) (node (lf 8929061901273685835922) (lf 8265069196502723313736) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 729159) (lf 855771899660582926) (lf 729159) (lf 729159)) (lf 3162419)) (node (node (lf 12282159251) (lf 900806791724777500) (lf 12282159251) (lf 12282159251)) (node (lf 3557138461) (lf 950352989795991572) (lf 3557138461) (lf 3557138461)) (node (lf 1585320401323098192) (lf 1062942981286101034) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3219847))) (node (node (node (lf 7231862348606289805445) (lf 1008905283517022260) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15369347237) (lf 7822284265248361283614) (lf 15369347237) (lf 15369347237)) (node (lf 114912455614601) (lf 1062965524495695952) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315529777) (lf 882802290967740464) (lf 7315529777) (lf 7315529777))) (node (node (lf 112711552835723) (lf 138553499082848) (lf 112711552835723) (lf 112711552835723)) (node (lf 792728653582860428) (lf 7527136373262611120182) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1712209) (lf 720657313635139596) (lf 1712209) (lf 1712209)) (lf 3514795)) (node (node (lf 114910844690577) (lf 6641539518842936737816) (lf 114910844690577) (lf 114910844690577)) (node (lf 1499191) (lf 1004396184519131144) (lf 1499191) (lf 1499191)) (node (lf 5973385241) (lf 792721505279934484) (lf 5973385241) (lf 5973385241)) (lf 3522881)) (node (node (lf 84122707067016) (lf 819754091852234780) (lf 84122707067016) (lf 84122707067016)) (node (lf 4228341815) (lf 14161281080) (lf 4228341815) (lf 4228341815)) (node (lf 1876131) (lf 114359947362360) (lf 1876131) (lf 1876131)) (lf 878307490117713936))) (node (node (node (lf 13745036271621) (lf 138550679355427) (lf 13745036271621) (lf 13745036271621)) (node (lf 11879620745) (lf 1135007173198659628) (lf 11879620745) (lf 11879620745)) (node (lf 42336231399437) (lf 8707493781512778776584) (lf 42336231399437) (lf 42336231399437)) (node (lf 2072805) (lf 15972761656) (lf 2072805) (lf 2072805))) (node (node (lf 2080497671) (lf 1008885487810871312) (lf 2080497671) (lf 2080497671)) (node (lf 1360113478563840014) (lf 7822284280641524072506) (lf 1360113478563840014) (lf 1360113478563840014)) (node (lf 6510223433) (lf 7674584201973245181964) (lf 6510223433) (lf 6510223433)) (lf 3277077)) (node (node (lf 15944596496403) (lf 7084369463003828371480) (lf 15944596496403) (lf 15944596496403)) (node (lf 35737953558581) (lf 1004392886252634124) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056413) (lf 7674638249566820237332) (lf 2056413) (lf 2056413)) (lf 3424597)) (node (node (lf 1288046537603203086) (lf 138550679355420) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 864796144299327646) (lf 950363985986175012) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6778560549) (lf 130857722708076) (lf 6778560549) (lf 6778560549)) (lf 89620801110044)))) (node (node (node (node (lf 1335431) (lf 123156241842204) (lf 1335431) (lf 1335431)) (node (lf 106113677910161) (lf 954875276826345500) (lf 106113677910161) (lf 106113677910161)) (node (lf 55530505183301) (lf 116009886089258) (lf 55530505183301) (lf 55530505183301)) (node (lf 16846282987) (lf 1071950180942954534) (lf 16846282987) (lf 16846282987))) (node (node (lf 7379382255801213173892) (lf 918839888039215168) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3288703019) (lf 7084369478396991160372) (lf 3288703019) (lf 3288703019)) (node (lf 130305886822541) (lf 6494019600652427411464) (lf 130305886822541) (lf 130305886822541)) (lf 16980599019)) (node (node (lf 44531361898505) (lf 7379562399781945344016) (lf 44531361898505) (lf 44531361898505)) (node (lf 92484965266054652776169490) (lf 8265060184905422045248) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1745107) (lf 8707718963693170966540) (lf 1745107) (lf 1745107)) (lf 3326245)) (node (node (lf 7822230218758660702340) (lf 1135017067461279768) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1126004372998078618) (lf 1004393985898496014) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101305045) (lf 765703206855852070) (lf 15101305045) (lf 15101305045)) (lf 3244397))) (node (node (node (lf 2483200005) (lf 138549405138974) (lf 2483200005) (lf 2483200005)) (node (lf 1351843) (lf 7822230222052832739358) (lf 1351843) (lf 1351843)) (node (lf 15503794375) (lf 116011630624824) (lf 15503794375) (lf 15503794375)) (node (lf 1067481769849749676) (lf 8707800044979138199594) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 42333143932939) (lf 138552156905548) (lf 42333143932939) (lf 42333143932939)) (node (lf 59926403915789) (lf 7822338320538517733428) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405666967751) (lf 7231979435594699227144) (lf 131405666967751) (lf 131405666967751)) (lf 2072769)) (node (node (lf 97317584773263) (lf 711652306021744664) (lf 97317584773263) (lf 97317584773263)) (node (lf 31339638579221) (lf 1135023668020805708) (lf 31339638579221) (lf 31339638579221)) (node (lf 974919) (lf 1071947980309053454) (lf 974919) (lf 974919)) (lf 3522871)) (node (node (lf 1253401) (lf 1008893184392282140) (lf 1253401) (lf 1253401)) (node (lf 1423172670111186972) (lf 950373880517230612) (lf 1423172670111186972) (lf 1423172670111186972)) (node (lf 15101305041) (lf 882802294725836848) (lf 15101305041) (lf 15101305041)) (lf 3408255))) (node (node (node (lf 9597689991) (lf 138550545244212) (lf 9597689991) (lf 9597689991)) (node (lf 125906229502117) (lf 1135017067863932958) (lf 125906229502117) (lf 125906229502117)) (node (lf 110514207752328) (lf 129756532932712) (lf 110514207752328) (lf 110514207752328)) (node (lf 202317387923504) (lf 1071971072335282224) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 112711552835717) (lf 7822104113566684741648) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062946280693858444) (lf 1135012671427969078) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 44535523155985) (lf 747685508469276684) (lf 44535523155985) (lf 44535523155985)) (lf 3293449)) (node (node (lf 7674638256168252850316) (lf 6641602569237720039448) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 34638307680295) (lf 950367282642059272) (lf 34638307680295) (lf 34638307680295)) (node (lf 761931) (lf 882793497827508244) (lf 761931) (lf 761931)) (lf 3227973)) (node (node (lf 2080612379) (lf 918833285130780700) (lf 2080612379) (lf 2080612379)) (node (lf 516155) (lf 116011631378500) (lf 516155) (lf 516155)) (node (lf 1892515) (lf 882809991307231294) (lf 1892515) (lf 1892515)) (lf 138551552507920))) (node (node (node (lf 9740205138888510980100) (lf 864793393975787578) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11141415048) (lf 1135009372221947948) (lf 11141415048) (lf 11141415048)) (node (lf 59928551661581) (lf 7231763262812585050120) (lf 59928551661581) (lf 59928551661581)) (node (lf 1876149) (lf 936853183077679166) (lf 1876149) (lf 1876149))) (node (node (lf 87420906365063) (lf 1134993977179881488) (lf 87420906365063) (lf 87420906365063)) (node (lf 1450033) (lf 7822320309438543102010) (lf 1450033) (lf 1450033)) (node (lf 114912858317001) (lf 8707610877302113878028) (lf 114912858317001) (lf 114912858317001)) (lf 3522841)) (node (node (lf 46732801155093) (lf 7822239225953552613400) (lf 46732801155093) (lf 46732801155093)) (node (lf 11511056563710617616408) (lf 1004396184787566604) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 2056415) (lf 855765297222058004) (lf 2056415) (lf 2056415)) (lf 3391835)) (node (node (lf 10551816850382935736334) (lf 927843783054671900) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1581121) (lf 1062972118612672548) (lf 1581121) (lf 1581121)) (node (lf 1876165) (lf 765702103586127908) (lf 1876165) (lf 1876165)) (lf 98966985670684)))) (node (node (node (node (lf 1597579) (lf 878296495940796446) (lf 1597579) (lf 1597579)) (node (lf 123705863905425) (lf 1008919572671741980) (lf 123705863905425) (lf 123705863905425)) (node (lf 125907840344261) (lf 116010288349232) (lf 125907840344261) (lf 125907840344261)) (node (lf 15772246187) (lf 1071961176059396134) (lf 15772246187) (lf 15772246187))) (node (node (lf 2885804043) (lf 954868685058244672) (lf 2885804043) (lf 2885804043)) (node (lf 24741897609229) (lf 7084387492795500675124) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707800064226900869260) (lf 792708304966385672) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1135045111048913082)) (node (node (lf 44533509398541) (lf 8265006115321614434320) (lf 44533509398541) (lf 44533509398541)) (node (lf 102816485367955) (lf 1135020368680566848) (lf 102816485367955) (lf 102816485367955)) (node (lf 1744981) (lf 936825695286984716) (lf 1744981) (lf 1744981)) (lf 3162411)) (node (node (lf 2080579607) (lf 8265096191712208519192) (lf 2080579607) (lf 2080579607)) (node (lf 4362559533) (lf 116008006647822) (lf 4362559533) (lf 4362559533)) (node (lf 16980353237) (lf 130853025087526) (lf 16980353237) (lf 16980353237)) (lf 3375473))) (node (node (node (lf 11074084997) (lf 138550009159724) (lf 11074084997) (lf 11074084997)) (node (lf 1351717) (lf 7084369466302363254814) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 950373883335802942) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407344877774) (lf 855780690384846896) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 42333143932933) (lf 1008922877850550356) (lf 42333143932933) (lf 42333143932933)) (node (lf 130304007577771) (lf 1135020367875260468) (lf 130304007577771) (lf 130304007577771)) (node (lf 113813078204559) (lf 8707745983091911983112) (lf 113813078204559) (lf 113813078204559)) (lf 3162371)) (node (node (lf 97316510998665) (lf 837753097467166744) (lf 97316510998665) (lf 97316510998665)) (node (lf 3825639445) (lf 1135030265627541588) (lf 3825639445) (lf 3825639445)) (node (lf 1728711) (lf 1071954577378918414) (lf 1728711) (lf 1728711)) (lf 3178813)) (node (node (lf 10330573028832560988180) (lf 837764092583575580) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35738356244511) (lf 116009483894820) (lf 35738356244511) (lf 35738356244511)) (node (lf 876645) (lf 130853696176176) (lf 876645) (lf 876645)) (lf 3539327))) (node (node (node (lf 10134610055) (lf 864791194952532022) (lf 10134610055) (lf 10134610055)) (node (lf 12282290311) (lf 1135023664933797918) (lf 12282290311) (lf 12282290311)) (node (lf 5302231115) (lf 130857723224172) (lf 5302231115) (lf 5302231115)) (node (lf 1990835) (lf 130853829541938) (lf 1990835) (lf 1990835))) (node (node (lf 918828891648401546) (lf 810727101253779472) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4228259879) (lf 7822347328837284118582) (lf 4228259879) (lf 4228259879)) (node (lf 6510223439) (lf 855771899526365196) (lf 6510223439) (lf 6510223439)) (lf 3260685)) (node (node (lf 82814444134824463330082835) (lf 8264916047727113371672) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 105015642841239) (lf 1062965519663857672) (lf 105015642841239) (lf 105015642841239)) (node (lf 679963) (lf 6272631656766815633428) (lf 679963) (lf 679963)) (lf 3375437)) (node (node (lf 10671579275) (lf 138550545121308) (lf 10671579275) (lf 10671579275)) (node (lf 4228309023) (lf 129757338665068) (lf 4228309023) (lf 4228309023)) (node (lf 1990851) (lf 130854635700286) (lf 1990851) (lf 1990851)) (lf 878296495538143256))) (node (node (node (lf 10268778631) (lf 927848738104918074) (lf 10268778631) (lf 10268778631)) (node (lf 3959791659) (lf 7822284272944942678060) (lf 3959791659) (lf 3959791659)) (node (lf 114912724082885) (lf 7674512142180183867400) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980287669) (lf 130855843201104) (lf 16980287669) (lf 16980287669))) (node (node (lf 113810124955783) (lf 6862999522521609830416) (lf 113810124955783) (lf 113810124955783)) (node (lf 532529) (lf 7822347331036307374138) (lf 532529) (lf 532529)) (node (lf 114912858284177) (lf 765688909446594572) (lf 114912858284177) (lf 114912858284177)) (lf 3522845)) (node (node (lf 83418980840616371454885892) (lf 7527109335172172431384) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4228341811) (lf 116007872430092) (lf 4228341811) (lf 4228341811)) (node (lf 1728667) (lf 1071971070456234004) (lf 1728667) (lf 1728667)) (lf 3440993)) (node (node (lf 88521357582479) (lf 900825483422728220) (lf 88521357582479) (lf 88521357582479)) (node (lf 1441187619047669808) (lf 1004396186532397094) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7047274535) (lf 792723701350400036) (lf 7047274535) (lf 7047274535)) (lf 100060054863900))))))
set_option maxRecDepth 524288 in
private def p30152 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x174411e809f18f20184133834f06ba3cd277dc60b04aa324c117828107023cbc65c4cbd997a3bec6614f2f86ba3bfa77bc22f048132f604c8255016a188c16a4287826e3bda04cc295057e0af46618c6d1e5e3ccc32f82bd18da31fc0f48255192608bc14a82bf198617b40198caf067a092438887a90dba08f479b800b003e026414380c708da11dc65e85f708563c842f14f37847a191c6624f3599720fe41bc8cae9e670d240b28295057e330c15e8c6d1e5e3cc611e8eea9e5f0954649822f0bda00cc657833d04921c443d4874106fa0e1465c83f907653cb6055828e9e570b9465c4f0980123c2408047598ef21d62794c2550566324a793c5c70c813c962f48e849e47121c24c85869e4310dc22c4f1985660a7415a8c6d193a330c05286151e313c7e052828a9e3b18343154f1b8882182278cc2bd05213c5621c80249e2302740634eff847a17442ec8267002a0cba77ec23d0026006c13385d3065d10be2f882551926009c01c8037006632f463f8c6d081a14ac2174eb3813604440614cc180963bf2302c6050a911c860258eb28cb7183c31a42558e4209546518cc50c063304326865b0c813b2e0f281e300491c8639082551d953ba62ec86408d7f1afc003472184aa328c65783fd1e2a3bfc12a8ca3046e1c8465c8f11192a3ba400980a5015631b40aa8c79022223e4662861b0c060a341f182669e2f170c66147219dd2095465180ab0e413ba67838ee91e2b095465182c3198619346604f1383c60e5a788c2551e1f096c13c4f0d8bea18d2785c7a90e813c261008c889dff0a5412a8ca3046e0ab414b82af18da327466180a50b853ba611b828e9dbb18742c3472f881a10be24b842e8def1eb439746d18da21bda75ac58109411e262e287950f5a1e22532c40d085d1e6e03385488f1f08dc76e46cd8d9a1e6a38cc7ad0e311cce2e286cd0f1d1cc620780630986180421f472185c631e236dc6110c26161a363c60f0c8109962f1802504ca0094362c1b506d51b0e00d828306591b0611b85f90cbe0964006832a8cb7183c6614255995e196c63f833f04d209522e1c615051d095664a82310cb631fc12a8caf1dfe330c2e18c9d054a1b0c0138045009a31b465e849f03d2027423b8a65068e031c65586db02ba0d4c1c186c10e5e0c5a361ceff1986170c64e82a50c1a17e464a82310cb631fc12a8caf046e09641a38cab02ba0d4c1c183170e661b1c3908ee90501170e2fc8c950462196c63f8255195e08dc7858259068e3304655815d06a63c2404c80ab014a31e4636805500623ad438d86c50d861cc400385c306353c2e11b800b1e130a3c783c61b19893bfe2fc82550d4a3bfa782c40d009a17ec2154f03881a01342fd842c9e031eb438f4eff8c6a3bee3078cc49deb050c644465b8696196a778c013051d196e0248255094b08dc2fc8258893f12942b6849e84ab0a5416482c70576330c6368c9d0c1a027412a865b197a17ec778826906160c2464a8caf1dea31fc77d8efd8a56066277dc23302b60594655838306a60a0439087a906661ccc18b4ef988ca128277accc10bca1034636829502da07a40188ef508da10ac22c8547039e0b9c1728c8918f232e477bc20104493bd604e860d1dd93bce3cc862a9de3196c65e85fb0592330c1638c6d0576327412a860d052a0cc41a58c7f02fe0d1c6554eed8c56031c3cc86e18ef21b820bfc03103d2103404e823307060574140871f0d821b6c37680c702fe11b428f842e8cb70b1c63682bb193a02741648cc30c1a08cc14a85eb08ee196c1a38cab07060a04776871e9ddf1b743abc7a90ead196e1638c6d0592330c23b85eb057632743068295046e09a41858c95195e33042ff865b1ddb1b043ca862a8cb7330c63684770bd6104c205809d0c1a08cc38f878905ce0a042e28c7906fa0e0c32d8cc519560cb400a801b02ca041463f84c103d20cfc24f89d684ab02743068233052a08dc0068027009a09540248cbd18fe11dc0f480c70db61b0438f828106fa0e0c6558eeb8cbe0cb2774c2e51972027463682c71dcf027c63c812d1dcb0c44771c40119113b863d487109dbf187c05882909dbb17e432f832d001a096276dc2e718f13b6630d828e9daf1c7c3d687948c7b165c2de46398c72172431e4ed58dc63b4e3da8700821314f438287ab0ee9041e083801302113b4605885869d9f02ac30a82929d9b180c30786489d97325465182d919393b262d285090b793b1e2d28ec58a2e1522761c0a5057a0362760c61b0c853afe30e828e8c2f185c31f4ebd87361a6e34e869b0bc53aee74e820f1d73077c0124eb7886e10e41334eb58bfe0972759c40d0a5617dc21746178c32185c2c34eb18efa1dbe3d8876c8dfb1dbc3d586fc9d5f117c23d4ead88d213323b3c237047209da367c6cf0ecd3aae0c681ce9d5314ec3564ea78b4e10d423084f7098d3a962d284fd086a132a751c4350b4a13f426346478c360a4a322c6470ba21912750c7010f6a1bc274fc6ad072b1c243c287bc87270e542c283929d3b06b40ee820e9d373a6c4fd839f13953a6e1d083ad14e93a6618384ed0176048a749c1d71d253a5e0f082089d2b102c27784e908313a4e1e28e8e9d23152c2c585b09d1f068c0f84e8d89ea3a2e2a985b49d13154c2d640a38146029c2c34e8782ca0caa742c22f0489) (ReplayFast.packedGroup 6 0x1ecc7e0c69307ae1aba7dfc69307a61a243564fbd8b1e1a4c0ec83d91e833d047ddc5330a623e4a7dcc0bb19c53d660a2849a8ca7194c25486231eb13d7e2d4843509fe3d7a7dbc0d30049148e28985228edb05d43b64fb58ec61b8a7cbc5951f2d3ece10f8ec89f631a9424f46c9800e1de43644faf8b1e075c7ba4ed984763b627d6c19f037d3eae289816d0a491ba63a886e88ec71ed43b14fa98d323d2a2e1c03b01b1071611d85c28377071429981ba9f4f1bd43a54fa58176135c0914a638a2e298a3d0c7a30f413e8e3a483fe9f0b153c7c24fa1834e16a4108820703a2073407981831f151cb63a8872c8e531e8c3944f9f87b23e4a0c3c18f030e00927cec5a9036607841074f9b8d260f5c3564f998a8e0d9a7cbc0bb03d53e5623085869f273a7c0f84f918ade15c41cb4f1f8b523c7a7c7c1f1193b32741ff4f438ae215a47a14f8d812207427c5c08500f600927c4c513082a148239ac7b50e693c8e2b28f228e9f1d443a74f878f761d963d187649f0b05d40df4e8f87b63a3a7c1cf3d0b613e061f086ae8b5b154427785ac9eff03ec7534f7d814600927bdc64517c53de62a484c30c893dde03981bc8f0b16a43c24b598b520f9c5ac805704192d662d483e71e8a2d640ee80249ed33da47474f518aa213c42d7478587ca3a5a3c1c58f1e311c063a4874d0f6a1e1438087831ea207c27bacf19033e3dce3c381f10e171d443854f718b32141c2de4f6f8b1e154c78c8f6d837e3dae3bf86f58f561bd27b4c3951e453d9e3a4874d0f6a1e14380878303e2156c2d84c95992a1eca7a3cf470e013d9625d86429ec7010c0c88f61803603827afc0fb098d3d7627d846109393d6e6e583fd1b693d6622e84a29eaf1e143c14ea19d4206fa785c19f1e153d561b983fe9ea7039c0fa4f518a6616c23c8c7910c11199e33386770bc53d3e17f83fe9e9b0c741c94f4b863a0e5a7a4c37106b13d1e3da877a9e8b16a41f38f43836608227a0c5b10ef61ed438087b31de93cfe0ef80f3040d1db62a785130ed91cde3a887369e7b1dec79dc7b50f653ce608781ea9e6f06cc79ac31d06cd3cae34483c70d593c260bc8f089e531dec7484f2783860cfc0de4f238d120f7c3564f1f87d206cc74b4f198aa616c278bc43508b13c2e1df81db03e13c262c98f078a26152c2928efb9d623a423b6c525037e1bce3b687b10de53bd675481f09de31db43d887029dcf084c772c1a70399330e0d581cc997b198c33785e28e131e1438446fb8f621bea64ec701192b1ed43a44b5b834e3a5a31ec5a50c792d660ef8208848b00e41224a638b3a107429647a988d23a8a39dc0a51db11c7e30d86408e23010c0704287814a0362120c12d01b1026604c825504f5038e30a80a5058a0a4204cccaf04aa324c19e825519260a1c636803301c60264117873b06fa0e147948c9d0482027438687110f5a1ea438f86dd0502182c3068cc3198a298c23680c5021a3b92531cf270c6d1cee531873b1939298e04c823d1e0e0a3239dc0e3080602641888c89026e31e41738c95198a0d7477f842e890f02bc2c34287847a298c65e823d0132298c78f8c9d050e04b407180991dc90a1e5ac8cc314c61cec143870d0f5a1c7c0718099047a2d6c63c809f05ce32541ae8efb198a180c1338643002a019c19784c70b96121c31b4b5981c608f45ac801301423bd25acc0991dce038c5ac8ee714c6038c04c823d05ce32541ae8cc50c06099c00480dd061e0fb2773c60d04aa324c2f68a630e760a1c38887a90f2e11b43154a6381c602646578255192608bc1be8385193a0cf414e82870e1a1eb438f8a6319861834773828096b33bc463c4a6396b62d640718389070e3c8c04c8a629deb31e41738cc5192a180c1ae82669de304b478480dc94c73bd406f40e394c60954649829d193a298c7948c6d013208f412a8c93014a0ad478b40df81be002c0714edb876229c6785871094c73b6c5388cb9013232bc12a8c93067a0fe4531831d07ba29b2775c6030c363bc41334a7199720264657823d04aa2d6c13b83f9197a3b6c538883d07023274146828b1dfe004c00580ab07aa0d8475d8a2c9dc718541464edb880e322265ec2551e32324a39dccaf04aa324c1a0837b18fd026604c8cc486f708f47754099997a327414a82bf19860af46368099036e0954649822f195e0cf42f6803304921c3c3d7873b195e0954649833d16b63b6c65c83f906f53b6e30d823d070a0a4c3208645015602c430084c6997b095413b8cbd013206dc14a8caf04aa324c19e82870e1e1ebc39d8edb0e1a1eb438f8309047a08bc133806118f2027c1748cb9198a0fb41be82810c16190276dccaf04aa324c19e834f06ba0ddc1fc8cb8997b180c66240998132325465e8cc5085f180c320428784aa324c117842e8133026464e8f2b050e3b6a217c243048217b42178cc2850f3b8c1438c889e6702b425f8f2f8202017e02f85488e871e743a14eeb82ca0d247754cbd8132327465e8c6d1e5e32541728cb91e660b9c63c812d1dc63cd41f4822519113cd6644820107e13cce04c8c9d1e5e32541728cb9061232241738c7904020fca797ccaf04aa324c65e8c6d067a0b2c66185ed0132327414a822f0486182c14a8255192608bc38687ad0e3e3cbc140837d1df53cbe38787af0e7632bc12a8c93067a)) (q (ReplayFast.packedGroup 6 0x26fa4aec95f12ba154c547495f8a9e152c4af506783be03f4103506583ae07c282ac43f0a910f460d183d08f5741540f7444b8f56112a831c4151a35417e07381f2a05b119425150259eae16c280fc0a101b1404621a84c48897400c2254fd580fe06a40e54e8f9eae16ca541c07f0352073a540c047085129fe2c184a094fb17dc2164a7b81d207ca53cc4331e0d29b62c5854b09ca10548084a2d81f200924e0c42d0be612824adc06104cd23e60f48524907b023c0e9444b88962a0480f8a7914fe162c2a585ad0efa1dbc7d5883c8f131e24315483d94fe162c2d6877b1da6256c41e895b198629b474781d7138120f67728a2c9077023c0e8444b94fe407c53c8a810a9613bc2c585af0efa1dbc7d58fd50896256c4e0808f11f20224540901f14f213bc53f8a7b0a22037c21484150176346a225c95b1faa023c11588f900fe02240e3806b15062a0480f8a7909de29fc2a5858b0b5e1e043d087870dd220ec41e85a108961184812877503fa417c2668301024e195c05a8623094610b43aec5c70b921902225ca81203e29e42778a7f0a96162c2d7877f0eba143c53e84330896104c8165061834e073a7eac95b039e3f540d3810d04553f564e0895b14fe2a042a588f9042228b40eb901f14f213bc2c585af0ef63b4c7ea81cea0bf169c29f843b0b0e1a5c65e505d88c2133282dc5fb14c941663b28780a0af069c0e850558a7212aa829c4d31e0d407e540901f14fd3f560ce81ab1faa07c280fc95b012a162c2a585b10efa1dbc7d5901ea0a3158c0f75041886a143280fd01f039d256e3d5895aa00f1bec0f5495b92b6401a5acc0bb2081256e4ad8a810aa627040ba858f16b223e427a87ad1dd5413e3b287bb0d614136023842aa06b40d43dd504b89523e1c35550498f3a09ea7facff50a49407e2a3901f08ad0f460ed83d0a08f015c04b50458eca1c1a34ac6950b0d410e24d8047085941062ca86fb0eb607ac2b1847aa07f010c06c503d88c6178a81dc5610d5540e62b286aca06f108c22a4f239da63cec7918e8e8d3b078418e8f9d072e0e4c34e8f2ca06b1d9425650338722161a74fc0e707c23a7c0fa503183c2083a817c0ab1db140b63c087a10f0e1ba447c8301024e02d424f902b8c46195a814c0eb1a91409e232849ca04b0394811c301024940862f88634a03f104c290501d88c6161a3c6c1b50f192d663d58b58a0370f847d75019833e075c0f74eb19d6214825acca8116b213bc26f8a7914fa3f8e0498fe2a02f148c3b7877d0b61405625790139f0e1aba808c5230ede1df42d7500f835a0092806c20d2017081c0f083ec9aaf10546ab4b598f562d62804c06b0379401e53f90038ce21af25acd00316b229fa649c5f70855026604c83351925400e8018a810b16256c2a98ffea00b10cc257500392b605d44e043d18d260f447c9500188be12aa7ffc7ad0b5d3ff60d6816a9ff71dbc29145c58d9217127fccfcb1fef1c243de86b09feb1bcc0de46c584be1b127f9c04d0bf609627f8c77b0b693c1e22f84a89dd7163c7444ee3863a0d9275dc5ab0d792d663388a828f6b118426347b187ba1ac23d7c62309411eb63be876f0a49120624085868f571ad454147a3886a114a3cec03d008214b23c9c05d0a911e360d780248f1711e425487630ebd05fe19d817e8ef3183c31b477783662d623bac5a91d7517be2c58f06848b17bc122476184763b8a361c23b1dd50c6e00e86c2846b08d418d4319846a0c6218bc235062d0a0611982808833102c20c441b8816106a121c22f0485092611782488a4b144c29245218a261482293c5130a4d091e11782468d971ebc36547558f5e1d52387c7af0e1d1b9e3d186e68a7b1eac29e45678f62159a0afc7b102bd1d6e3d887608e4b1ed439247478e8e1e4a39ec7470eb51b5e3bc86d68ddf1e7439e46eb8f3a1bba35fc7ad0d7d17163c685c48d971e2c2e245678eee159a29ec7750a79057e375815e800f1b2c0034f9f8d26076c7cf425d8bfe08c6118825c9fdf0e1414685d90516006c1964fed834e08227b8c5a51ee12d6e2d48b5a9e5b08ec796473b84761cea767c23b1d9d1e3e1a3878e8d830d1c3604eb784723ada75fc6031d813ab611d8ebe9957169c75646478476191a12cc23704b1109e2068426885b1034216416b8a3a05aa133c23904cd0a2e11d828a8b7b16942de452d8a2e14b2235c41108d510a620684288857103421544c78b4e131a21fc40f087d0a4e11d8292851b08ec146429184760a42147c23b051d13262d384c8898b169c26244cb8b4e132a266c5a70999324e12a8c9281330264655432d847a0cb2197c23d065d0cae11e832a865308f41944e87847a3a1a7f5c1ab03a108362d4820c840f16a41034e978b523a5a104c5a90411082e2d4820a9f3b0fa47ce40e38476038a76fc23b1dbd3a762d48e9c9fd302d4093420f8b52083a7f3c4370a913f962b184aa9fc710d427f84589fc311842504fdf8b4e10d42a44fdd839a07440c28f8a9e7f16a479f4fdb87d206cc1b34fd988ba02d42504fd78b4a166428185bc9fab0f6c53640f781e603dc0124fd383ae3a3a7e8c2151e3d3f3e2d2821516b53f360c68cc29f97067c0f84fc9992a0ffa34ac6970d2a178a3aec7ab0eb91d467b581ba8dff1d4437f47b38f6a1ecc3564fc78f063f163bd8fc38f6a) (ReplayFast.packedGroup 6 0x2f025e8cbd104912e4e0748b92a2a32f548a7c3d7079616a41f08a42a29315e42bb8f4a84eb09d4615cb65229a45a213acb6504ea02d41258309059e10248a68c2b0156452260ec10f00a201d2174cc1d05d22e921e8c68907a145262d385a9229209c4098914ea14311042854ecd811e09ea615cba5188e0b8c6154c5ba2661aba5ffc551161928f61e683c7078228f25e8d0bf01852f2635286bc978b16942d4822a972f2f341fe8bd0969f162c8364b4b8b520fc213ac5a722a242845a5824b169e01ac17b8b9722b609d25cdc05304612e5e850824b169e0b1462d4b658b4a459a5a7c2f705a20b3c2d385a9172e0284085810700c204ac5e282d917912d2e85082f70496169c2d48b6505a20b3c5cb80a122be042c5a7806105b22d2a5cbc5a722ca3b345ff8b9b05b22e5a5ffc2dd17fd459660e82dd1749457e2d385a922bd2dce086810696cb42848b582c5171a2d0c2d385a91d9a2dcc1708b65015645928b5d0a1229a316e62f864d18b545a62028be2a2cb015c0855161821a036a850d16122ca42828b3c6730d79459615e85a722a319145c650a1a2c242848a89163a29a311a8a8c4030b5245441f95161a29a30aa8afc129020d428612585790aee0ee48af8399072e0c748508c2b22b609ca850c2bf057a0f841ee85a921420f2c51f515f8496457c8b082bf057a0f841eb85a9079642845215161a2be2dec05286471855457e2d3915f0c8a30aa8afc5a70c8a169c2d48b8d183a0ba45d2812d020d45468a883f0a2bb18b42f1515b8b4e3afa8acc0ab0c8d455e0eb858f03d545560e78228a2a71dec83d51518af215dc8a8507b8a9641ea8a8c31d07352ffe1708bfea29f015c081514d8b4e19128a5c0331ded45262d385a9228f02ac030810aa28b3a74202820694570f5c1f08a2a9ecb14ac1a64e858c2a0afc7964e058c1e180c7b24d7580663a126b1cd631aea0d0c7024d6386760ce46b15143843e3dc28a0c65f065543fe01d812921fd2c9e2748b26a27f135426d8b2a964f137c2778b26a27b183c31946958b421a5289dc5250dfa3e5a89cc55109b216ba054c1630152009289bc5510b693dce29785391ee616ba89ac1b307ce085c10644a989be44cc35585310a6e16bc82c84a8a2671eec3de87651eae12a429785aea26329e4344904ea25f02140c581caa25b1544277819aa2570a3414980a505ad44a630a85f5058618da6f6cdef1b7e19346f640e1858201140704e27827a052c24e4dff85260b3a6fbcdff052e0aa46fb4dff9bfe0a74713512785460a74677512599fa0acc6fa4e619cc20a8c1598df89cc3340414e8cf29a23344415c8e60a24704b40a384c6a243002c00d8192a23f002400a8192a23b07ec0548100a237007c00880e09c67446c71982a31a2d446e15282b919f522c645884db11753ffe2a58ffea2331ba43c351178176049a88accd9053a3352889c61b05194446044807f0049443e00d8198a21b010c0cc495b8c06256a885c04b0049442625691078aae16ba882c58d0b5d440e2c684e90b5d440607f80fd004943fe05080daa1fb0124026852c8c8717542ed8642a1f7422c2d850f987260e5c0f2828ea1ef08f411d83931089401e8038702a1eb1c0c05d8595200d43ce2b084a8a1e3078411350ef8ade15c41cc50ed87be3fdc7e950eb886a12ec22c50e98c0a099a873c5470362131c2348024a1cb07a468250e385ba36c2870c2e11b3d437e02180470a5903de86b80f71d73435c106820b03623ae203ec08700fa0092855c045215543760508104a1b7137c0cd50d983c2082a860c54708ad362621e80f9098d35466a8833b218135466a883431b11435e0ee81ad04113ff60ee8ffca1ab06b43c250d389761432868c03b01b5433e26990cd88be12b2865c0e70602048a330c6610655403e0d8900e94f3139c53c50c9886612a2863c4e71e0d431628484588edb164c0d0876ca187075c7e550c18672352a85fcee10db942f61678ecf05ad42ee85d82a9053a0acc67c50bba17633b41518df0a1770a5c1568ceaa173012425250b787ba0f841eb8a3c9d43067c7508fcaa16b012c53250b38ab216c2858c6b11e7a16ba857c58b0a4926562a5854f0a9a2652538ca71076d42b6344819b833616ba855c5f5059a0962854c0fb040d06fe0d081bea14f105429150a5872e3ab41c950a3858a0712850c30905ad427e14285e28e6f1cdc3df4c71999231c408d8d2ca11f13d42d95089a112114a7b7c1731edd41c60b9908e8f67068c838419b8f661dea0cac19b001a065284ec1751edd426e82c84ae9ff30f847fc50998016025a4aed09712b93ce60cf81d70a9e05d42c98ff50a4a1dac3b98ed30dfe3ce40f750978d76112a84acfd30e121ef41ef86890d613bc60f88ef10a49424e02280d8a12302ac0125079810600924aec44b0d6e257234ec3e70d3925764ae8a909e1b1854786495da0f225744b08a930f5b05d42c987ad0f05423e1b881bea11b0294147508b9e461dea844c04114c9421e2088586a10b03c40f750839eae3a42840c413093941fe3c3907d8dd204927a9c3e11ea541ee2c585aea0f3112c83bc6b7139941d618080e7024941ce23084a2a0e30f6c7a9506f8c3e02c41474fa983c23ea2836c1db07b21a4c7a0506b808a0962834c5f120a3183c2f14a8f81d24144256495f9f7e))) (q (q (ReplayFast.packedGroup 6 0xdb2928c1d702e63a82927c9dd0752272a8c8c25f2321493611e823b07254876282921ca4970f247a7524982ee2752908c19f2421491e23087aea48b0f840f9524381e212c2920c043032548fe3b4870b03dd48f6125830b05ad1ed627d87b4a477174431a52398bba18d291bc4250939017e031805ea46b015c012523393fa0f444f751fb95f247ec57e52319266249c20a892aa337078c8cd49c193821272917c08f061609ea916c0890312074a7c7c3c503463e3a915c5070c7948a676a8124a3ef47dc0f9522785fa0492912c46109f61282911c5e904914886141839aa43f092c49c442380c20402027c4230f3a437c87e804ea43b03540ac521b89f216f290cc5090c79485e1d589fca42b12dc2a45213879207ca908c1d7079207c22e2c06d0b89483e82d8456a003134c800520d8dd21dca06ec2c101b9482e2f984268cfb06ac0e7466b8cfa19ac2f1520985fa048a903c43509fa115278ac40f1e2948161428ebca4071b8c09252019a9216ec69a51ff81ce0c048fec6e30245422627e8435211246928fdc415160947e63a583fe88fb18a423e51f79daa048a8fac5011b1147ce280863ca2d70e6c8b58398993b0bf464e51f189aa03c486651ef8126116229ac5351e0d47562e391d4a29f175420785db0822453a8f6c1ab06d547ae02b8100a3d33cec358505b809a416a8f3c415130138fe1808e3ea3cb01248dd51e3814204028f0cc9317f5477e79d87b0816302c414951dd846e08ec1674265847a0c8c1324e3b867638ea8edc165072d47661c282ce896b12d42c351d78c2a18ca8eac5d10c65474e21c808308ad474607484aaa39f374c6ad81b9191547361ae832ea3970b2431c41af86ca0dac0d7832ca35f09cc8d7827aa39317dc0238a6486bf0d7c2a4490d860a24328e3c2cb0c7147162e585d90c65470e22f84d322661ac28e0c0eb219946fe21c8458a37b134c88251bb8bea096206ec0a501b928b607a8a2ca3730a0c1cc51b78b4e10d476251b595b601cc48751b386ba09ca820c4572082116a758c27d073130ae21a8c2a89cb139420a8eb10b5d46c626484cd086a14428d7c05b04cd46b611b834ca35715940f951a98f3a072a8d3c009001604028d2c4fd1e2d327607383c9193a07d283cc43b1d8d1b2e27e843508a6116402090788c4b189c31286caa347380414e8e28a343103c28c8548a33f18a432b519d81960344012519b863e465a8ccc5410395465e0d2816aa32b08f411c8368a327146c1968368a32310e403445138a2616442b3518f9026205401247fd90021ff4012441789ce189c20b8478a31b06ac41d4825869a197c197482390462094012518b906e20e4012518989fa16f28c3c5010b79429e2c890a6a28b163c87d5071834241c289fc4df227d1ec634487b09fff162c7ff4515835a45120afc51502bd2fde2fb8bf681c302940704fa981560a2a122c3e91f5108be1178244a30b069c8c250b9869642e2879d0f30d5d310e18e825304a2310a8c2c2130f09432626c90c8a3070254755478b88be1e2a8c0c1e10b521a642d08586a2ff0784103517d80e6408a8bdc211034e074479f8f8a89531a4c2544f5b9eb60fe41fd8db2a2c7210431488b6a2bf1a2489651558822176c20785d50a0245527bdc5051ef5456e3498890a2ab1904262514f8c821332893c40d081e115a892d127224945261ec8ef4a25714ec0f850f9847e0ad4730438b8716161a863d12b05a1397e2c98e5e94f70f6453d50a38aae12b27bdc40d081e024422a4f758a32103c0d585489de305dc0b988149cbf05e40eb8ef09c1b092c184827a9c0f381c19983391c19381e703833d1cbd3d1e44c84151141310e1b2825f04c23b2c34d8396985703d423484c6984f10cc2ca8555082a05d4291876b0ec6431a5fdc5970a592fde295842c97d73cf47df4bc1812a09ea514cbc1185628a25f3c5a71ef52f8e2d98f4703e52f7e3df86b097ab15642b28f74979b10b424d4a29a29a28a46234bc185d22e348b680a521462e025c6cb8d052e0aa45f34b8d97d60a746054b8197020aa415a8c2697032fac1578bf68e5f011c2f9872e96df176c1474b6b979a0ab45b5432180d6049a174c5a70af215dc1908b6f07720e648a78b810c8a0ba25c0c5a70b520c3c0834b6fa2fa458a190d17d229a0c846234a2b971a0acc5fd432196de28ac8be8a2904ea453430a828d0aee43e4190828f003e2e04052840722b528ae5b7840722fa2f545ef8a2917820ae45b58045061e3b0a514c2750b520f84514914914552e961a28396945316a41ee8a2896df09d45d28b6f0e762f8a5c0c6150476150c6214b6f974a45f42bb857917020e5c5b7914d04ea1854147801f064208ec2a1917b188717d42f182690c0d2dbe13a917908960d1c5b74b8184ea45e45c0844a974b09d48bc844b22fa2f140a18ba51703453c1468b810c2a0ae46214ba5978a05248be85790aee0e5c1a49154971703c45d24b6fa2be2dbc15a8b8aa2fb100c5b2517b84ea45e48ad844aa2f30fdc5b24bc197be0ad45e05177847a08ec1cd5175814a428a8b9c6210bc545968b28246a2e30294145515ba2b62daa8b7c137020d45b68b68b7b05522dba8b6c2b3055a2faa8aac5a50a8a16a48aa515f8566457a8b5c31d07e545a638a86d700e9459636b8714a2bf0ae45fb515b8566) (ReplayFast.packedGroup 6 0x4d061e59343267624c42d8853126824d1e38593458f7e45f29a1d33b1262163c476534192664cec49885b10a6623b41d083ab20ca244c481824511e94cfe29b84b0a67b44ac3a4501da03a178a99cc21526724bf299dc6b512654ce60548208a593137c81cd3090ef51c063a492c90e023cec29890389f7706a404081d08e473eec8a4877a8d931b2439153378a82073a649c79d19254cd606780d7004945ce28c851b0af615f48b95333852a18da998c37f0706369a997c60d0501402e80583f2a1c336fc8708d34a65b044c66d4e61874229da675ce6105720a94675417d82ba05f2995c5e9048d08d61a98234a65339e42dd8dde837f0dcc0df532781e2068c0fa53259e2a00940408454a6470f7c898532183ba081a8fec5d30659474607491d123f91eae3b18ed303ae1eaa0fbc50103ed494e048859d083a298c282925308aa061478a80cd204d0a861508f1c82f705740bd531fa082144298ec43708ad4c6e2fb904ca6330d247435317802a006c082504f89aa413a98ac24d03314c4e2c5858d0b1e285a988c5951671455e2c791570df61df42d94be383ae2f8a987c4eb017a4c367d291a9a232048a11ac7190dee2e6c2e08234815307440e68057007a02a2679c51d0a2e0662676c18b23510ca632f83288d03002c082466d99e633b20c3c3e326160c741c98365069a098412f81870d0219b414485e2a6170f8c62153098ec63cec29e53078c2a18441cc5305898a132421e8100a60700c40f480c2a603026c0624cf385520ad41598d0c99db33cc15782b919d933ce70082ad19e541563029054a5ff187414652e5834e084c0e847a389ee1e8a7dacea701ca0c1c9724fa58b1a13ac2d944d788be135c07584ad1f6a3e9296fc16303214a0e28b851b0d0545f61e586b0a27708540d3900b25f93d3e279917c8d5b02548d2455f89e24a0a2aec3c31e9d14f625784ad0a6e40ea0fbc0fb227608642b68571098e151c103410982121ab43dc87bd0a7a1c242af81f6821315942ae810903ed461e27091d10ef64b7c8c346b383ea07cc29c853b0ac615942588f870d654bf60d3821504194bee01485e508ee111c20c495b86ba256a97cc2c323754bde74787b0a5eb043494f84f3161d3e867d092f383ba45ea978c6151e594bbe10e918ca5db07441368408a533163c2d84ea9879a3aa2947c85f24ff06ac8ca4fbb83b61a4c7dd85b49d533cec7698ea8a47f07d40f9853324fd47463b18ed3151d442638391090eca14bc25751878b6616d42ab923e9fcb3f943bd91d0a19b1354866513b8432461a857c54b215d441e0f19298a14f152c9474eff8a9a429a28ac1dd0a2902c630f80b09dfb0d741c28efd1dfe0a4a621c2371885439e2c9913a82ff0a8c0bf4ff5835a439a7b9c54f1fe929ee1ec81db01d2138453d8f73220d18862318620a5d70d1c32f8682a5d31dec7a9c3e11ea545260ed8f3b1da61a4c8a452cd87c24b32973c3cd22554b9609180b520554b561cc836b2357180c38f4f539da646ac7a951d181d2138496a85b50ab6155c29781f3208a4742971c0ab084548fe299923ea5c30f847c091ab81ce46aa96fc55b0b6548fe074923f09594b761e482fd01ce0bca96dc4f525b33c8c96352d782da17ba754c1f303ea1594754513789e244da96ac4e10b663f943bd52d3886e114a968c37506e22b5a04cc099195d3db67b685b4a59f137c2d952cd8ef644ae7698f3b0d5e1ac42b2912aa59717e434152c9879a1d243a68f671e763d5c8598ea89ea73cec76983e11d523d4a963c77b0b654b167b581bca58717c434152c1882210342514265864a0992666cccd023634ea95fc51d0a360caa95ec6b10a6e43ca958c0f1256112ae82c84aaa5773a9c555527989de49e295cc3e117ab2f5435787bd256f3d5c3848f190ab63f2a7c9c553033e0f7c34490fb17aa156c7c94e8f9d1e1ef295ac43509ee11627f2c7631da603a40fa81f30a723f92959c19f03e948260739208985713fc61540dd808a0372958c3c903e94abe125834ca55b137c55e52ab88ca02ca843c519210d4aa60e48278a54f13d42da52a5816a0c82951d1e90ef54a8648b84e116154a7e27784f5122d4a7627884d912354a6e03f867ca5330c8c8cb51ad847a46b294bc9210cfe247294ac081039d4a4e23084c8a52314ac24f528f8b1614827cac5a71f291096212852ca51b0f84358528b86f6298a944c40704f540ae23084f720561282547c0e7151e14e425747af8cae02d43d7528781ce45f2942c46109ee4042941c0730249441e3838ed30eca1dec88384aaa5031ca4383527f8ab616ba3d5c45f01d21eaa93ec1ef151e156c3b1877b1d1144263838ed30eca1dec884416b864605aa93dc3a715e149e626f8b0a9efb15040d48f7ca09f413c78352778f622a5a93ac04b08a9470e2c691c2a4e70e9c22552718c62112a91ec1750a490f561ea8ac68a2718c406a923c88df11bc289526f81260c2c90e526d89de13a4584526b8be629927adc30b1eb549a60b29267809206625fbc04b17ed499612f8068a4c71d347ab9136a4bb13bc92e5261882a279a92fc4ef0b6949763bd9136a4b706ac1f74c93992614b292cc433226e1dec3b19052a04b40943a652578b4203543189224a3cf479c4bf5255821619240788d34a337060c8cd52538316013a1b6c23d0472)) (q (ReplayFast.packedGroup 6 0x4342db84f31f720c1c1fb8bde9d431aec2258ea1042a25843a5837306ea29bc5348f371cc13a8635d844b11f616dc18384f31f722f7e5ef84f926312f7e47d844b060e2a2c06f8f608e972f7c51793b10de21bd43b1874b1d4223ec18390b507fd3a8610c81f71ee216dc5468a7915152f7e9d781d7033e0f348328ea10e1614c45ef53b19cc20eac5348f3714de06847c2920ca75f05cc0ba8a69241b19e45484fb991f616f42cc8a8b139a037c7dc510b9e761d8c27192bca16b1aec1e5844a91a703947ce45b78d7642d4469844b2762442c9d786b51fae037c47d85b7231216f454684cf275916de7eb85b724194ebe28480911f1a151c22c510ba7624ebc8858fb2a75f23747eb89c508960f34276853d138e13f418893aea7634d640d386b5145d483647d920d15154ebe1838db8a75b0f3429e53a7834e3e32993c1a707da082229ec53d01d21aca469c8d3216b1ad45424f61817642d2469c6bb08963d844b0859b23123b244698307263319141888dbe9ec33f5c35d8f611d921ad406f844b1516273447d80bb060e42d61888cda9ec33f5c2cd910b0b6e4c642cb8a9102ea2a2c85a8fe3151a13546ac80431ec2064a85ac59b22163f5c2db93191516165c2b590b509aa3f8c54650b5952205d454586391bce338c6ac84771bc242d402585c70b92064c6f481611fbe18fa98cca8b01be23ec906c4ed1f71442e2cd89cca0ab05d477f4fad86ea05dc7d64f778aaa3dda826d0fd0949369611c823704e5365e10081068f371e6c82a476d86e61db26a6c17500e63bfc90691169903075c0738c8099cb197c98c4ce186ea354a667c0911f1a3eec0e981a52215320618080bb23ed2e6e047822a8e7b0f6c99346f38a0a128236cc04b08511b562a9907083831bcc0e046bf83ae3a82205c2fd09ad08ce982810682fb0df4197415d854a36940ae8da902fa11042058d850c460a541578da104de09a46408d97005e014c5cd823282bb102c6c2815d190209bc36a415d9b4a102c6c2804d052a17ec12c833102fa110485c83471a9a368c01581b9055e05746d082691b2e014c39e423582ba08d20bec40b1b0a0a5435f8c810daa09a46cb8da50db236a42fd804d04b20cc402685fb085a147c5fb83471a9a368c01581b902ba05f411a86ec8db31b542058d851b5a09a46cb86bf1902014c6d28295005e111c36c8b9b866242e41a38d4d1b4606e40ae873d80f208d436946d98c46102c1198d848d7f1afc36ac2af1b411afe205826f1b09102e31193a88563004c06c429b8882122c826424181420902119c295217217e4252906b004e013401f829b05624e9c13486d51b5e356c6f1939b1bd6473c6ce8233013a102c2ff805300f21b4c38c86bf173605741a786c11b8d1b561538d4d1b5236b46d28d97088e4bec0dc80530e7a1b6403c429b999e0a6c6738ce118c609a42f58ce519ae33742238053037201e436a87550c5210629ccd39919b20a9467353ab9b0a0a946ca53a9856a0a746d753a799160a9c64053a58bfe2e6a9d1c2a3056636129d0c5d90d054e7e352939d852a18e29cdcdeb088e378a9ccc2b9054636ba9caced7272a0ab49cbc29719b14e5676b8da10546336a76bc29501bd0ac676b82b1054e368276bcdaf053236f214dccdb19ce0a6c66c42a1850217b476b82a09cf7086478f4cc5998a111c73d453d8e161efc383876501d214f29c9d365072a3e02970c7b70e064b829c8c43320294e3e0308104a6f74dec77f538d845a08ac0d39030a717403c2a450759ea61b8c83a44dd8866137425753898d261aba81cd03920f54cfe2b0933ea7071a249c153878e5a1da29c2c0250a3a3f7a931d26307fd31663268c58a6bf0be49af5383a2721dec3b18f3b207740ec864538182ea148a9bfc3cd1f5d4df621a84ff08a94a8e9518782a6f71dac3b18a78a6f30c349bbc217081140ce1c79032a6eb164c91e4fa79f4e06ea9b9c2f708114dc62c9817503d54dbe2cf8586a6db0fdc35e536b834e08448bf536981d64c229b3c089039d4d960739244a6c70e4c1cc81e322814d868d485b2a413417c76a9208a6bf02e4093505f8792417a30cc3cb238511ae30c846aa3f31bd48fc48ed8b1a134c476533d8b0615c4282842101a6127299cc4bb0c89351e0d393389a8b08f411c83648b8317041184c799a8e31e42238d44a4974cf4925535d8b3a107424d535b87c23e041ca9064a6b302540e84183834a060c0e65357a1760b3c22547518ea216c29aac26908110a4676f8615090e0a429a9c51b06594d460568104a69f336c0878c829ddf3bbc063523b83521e4a5e8c2b70bda2f427bec5c724750176227805d087d12d60d28f7c840b081425a4f3787d23cda9a6c21f23194d2e0a1812d040d397e2a7819f1cbd4d2607d9134a687077c103516f840245ba99dc5ed056e35d295bc1a7042a45fa81ac0eb206a1aaa90dc7631e763c1c29b86aa98b706ac1b349338b32486a498c4e90b6524b66618feb007a0662492c5c70d0502a6054820c923b4adc3de8fc0921706640e748f59266235c35b891c91db117c62d48d791da235c47a933b12164d0c49892f7099e13bc26f8925125a4d0621a809508b123b647a933b121623b449889138f06240e8ef877a91eb0f2c9a0877b120644ac47a4903a692244c4768933048a0eac48153499f8a) (ReplayFast.packedGroup 6 0x21a484bc6bb212d446610c8f70a12f1ad44565083909a2282813c21115013e8e1e093889edf163c44e48bd8b1e162c44e48bb8a1e40a2434c3a1103a22741e093890f7a1ad443448b9919e19c445f489d8022008c00f8019231e21fe338881c90d33d5c1d08e911031216642c92d11ede233a426c40d0022008c5fd88318cf206423f3d0970fcd204634c90268fcf22f484187e71f46227445d855310221e0c9bf877f10621bd488c887f0d32409c2cf88b902ea06fc4348245109944667d183a11139420e84188bb212f1ad445e5083a10621a484b88b921eb240c74850978ce222f2841c8111f4622747ba9179109b0eac42650278b52078484350238b4a46827e6d3a927553e8e35b88bc9ec316a40d991a09ebf075c87a90648aef15f42bb85489e9346a42d74f45a232157a750c5f10bc539862fc92ea97d72fac74641c18a9a070477f4c818222318a340c19900121a02549c18d03992a461b881731aa52a3e852828f0bb20caa546c6b70b6d2a2e1878408950b16847ca4a81834e20ea53bc13b1bd10c562db83150d6e112a0cdc6930b1a13a42a9819a862b0f2c32a85b713960c5478f89bf1f821ef47ab8e910ce2272218ac9bd14ee26fc7df87bd1eae2a0449c83151d2226ec33f89c8950326f453b83f7034e1fcc3fa83ed041a03dc07280fb225e271c53489c894ef1ec43dd87bf0eca1d3c537893926d6039407d89c709be12bc256852f0ac2155c8564a6f86e61572534c4df2071298e1e983158d120c547df4a2f8d1227361ee91c292c3420c3de48fb840e160c7af47ab89da32023a5c307078e442c7d1473788b2116c2108f148cab1ad42db44b7896e19122dbc5b70f56258432a8a2f2036273232ac73714de1d2c53b8f9d01ca0fa478f81b30f5625844e687830f0e1ba479b8655042e0dac47d8a6914c6408a534c06111f61eac1fb895d12c201ac0398a85236e0414203867504f620fe00582588cab1cdc5378f3714d21eac4b0844b06ea19523a5c9cd0f563f1c4b047378b6e1eac4b0883f14d20dc40d0874a862b1cdc18a4a6389ea13a426f84ef11f62a2c5468f7f1509210634492a28b6f16dc549483f8f5625842db8a930aa627342c787830efa1dbc33c923d15210c560d083151e911eae5318a2f1502112c8c28a77107e29bc2db8a930f562fac748483f907e2a04225483f94c628bc0d38841107e084c1f380a91e89298e3d585b715263a8447d87afa5d23a423d5cea111f616dc54987af145e298c54584eb1f4a1dec5478a8d0f562732547c5b715263a8447d87af145e298c5458fa50ef62a447b08a850a2e3c8c53781ab1fbd298e3d78a2f15223d8454289cd0b6e2a4c2c78a63030a062c0b6859d083a3a8447d8841107e39842d991570ef602d47698763204e13dc5478a8c9cc33a8447d85b709ea2a4a3d7ca911ec22a140d389cd0f5e084c8c28a771f9a2a2c7308a629f9b07642db8a931d4223ec7d2877d0df6490c7cb47af88962a444e68fcd0f5d409e81393249f9b069c7b0918315093d8675088fb0b6e2a4c89b89cd1ec228bc7e690970cf229a284bc44b075627327e6c1a7230a084c53b81cd1cc306349064a818b6e2a4c75089cd150239827b0cea125d223ea750d0971d42112c7b08a6f0356491c5488fcd139a29a41d28a7707c64bb41b552479ec229bc0d585b71526425c923877d0ede490c85752478b6e3a44549524382da0732845c3e3035624b419183669ec327349218a2f0b6e2a4c2c7908b1ec1490e0d39097108220fc92180fb25e6081a921c5b7152627342c78ea10896461453b81a707ae1a4c84b8a8d0d5e1ef47ab91391f1a2a12906c3a514d142d634486189e534b9c7945097843a112c750cea113993ee69768ee29d433a843d74f618b6e2a4c41f8e910b6216cc5488551150a494c7b04ea18b6e2a4c4e6858f1d421dec74885b10b662a442a8818d150a298c7b0c4e915153a86420883f1f4228bc1e489cd1da63cec832853b22f92a064e688fb1d422a0451780e703ae0f240f98ed307561dec7b08a689d4316ac4e683f704563a8479b87ae9d431ebc7b0877b1e763a827b0ce9124193a865378bdf8d1245f2540c9cd150223ec0d38841107e45fc0728bdf233607340e88189031a015c54880251d2203f43bd8a8d09c24c225efc7af13992a06420883f1f421ebe1d58a6886b306842a985b50ef61dfc39a86f506b20cec0df474b9ede273232ac5b7152627349bf83a1145e29dc79b8a691ede0f2c29d92a28b6f1aec22582ff0d76112c2db87af11f6087c4b089cd043228bc1e481d7033e3f2c383876526b63fe42ac85610a6214dc32a9243151919564e685b70f5e23ec10c8a2f03ae087c4b093af0e061bec0f580b5033e1c1437a81bd0e0e1e843b786bb08961d2c1ba8a690a023f8c54286550cb2111c9c0920c8cab139c2248a8b0caa166492347af8d76112c4e685b7021a3a8451782250db22a343d784f30d5a2a123d7c9cd021a3a8451790b50f5e320454547af939a04347508a2f0d76112c7a9879f0b6e075c36c8a8d0b7616e423083070f5e482236cc4e3275916de2db88fb17be425a2dbc9cd0b6e3dc454584e7088242d47b08a8d0a0218f454884151bc21b645408d5903d2338a7b0c43314f244c482787690eca29bc29d870b0f7641943578a2f0d263c7c53b4bdf939a)))) (q (q (q (ReplayFast.packedGroup 6 0x1f2c27085ab0022007c3e8889901b6202405d85db0baa143431f8d228fa3136432187e70f9613842d580110bb6007c2ea887b0ce24c4c06d87d10a1a18fc2d9877b19d6219c1e3910a99d713846a080110046007c00c92f70ff921ee26c86430fce22dc67590b510e9190e2d582f5081a103c286864308a621ea6a0c0bb1a4521660d3801f0032216269bc3c31ea934a607883e122121aca3e8c5a91e3e3dd411647cb8fae1f9c3e8867111ea1f2c35b87ce8f97134c3e3d07b0ef61d8c82985370c31136669484d90fae19c447a87cb0f8e1f9c0788a688f971f2c26c84110a3246043eb4d298b561f9c2708865104e16ca45ec68920752166082917e904f4da43bd47e3820a1f9c0758d288f97136417a87e70f961384321887b10b21dfc37a88bd0fc6350469b88269a83154c206840f1ec2216c0d0845700d606f40b68d3f110e05d440248bd85ea136432188bd10f5216683d88870ce22242321c5ab05ea1f9c3e584e10882143c17a87cb0fce007c00c81050c8640a23eec63f1afd13663ee82f509b21f8c2a9880510621eb444344d98fba16ac17a87e71ef621ec219855109b22014432885910f216bc3bd87631e763504419885a9a833dd48bc83ab108d216610e918d0b560bd43ee88651ef6216c3f382f5270621ea419c3c721e5208e07892448fbb16ac3ee88650fce137c410d2cd0b651fc61f0912a8fbb2164411801100461fc4410918d0fba20c4419819302ea176c2ea863f1ab9208642c88231042216440f48218fe216ac41582291eea45e41d588209047208c3f385ab10ca370c43a8d410ce2218c794886a9b873c8c3bd92ce9a831adc43a482390b21f9c0088023003e00644118d41103e20aa6a0c5ab10ca0f1c6a08f7b105a10cc26c91390ef61d8c79d90f29a831fc43ee883103420dcc84e8832906310340088023106234fe2ce852c90b31f9c2ed85d51a7e192478f84110a32460442c881d1a82218c8c283e50fc243643c180e52591350e26f93089a83104428c918110b222b41f283dd1bbd216678f84110a3246042d58865103a21d442c87ed1ef64e0c459485990ea0fdc2d581a106e6216484e8679118d06fe0ba81be9a7f085c2d584110a32460435e4d39833e075c8424d37833e03a4270910924f933ae00f8019020a3e7262fcd5d18ab16ec6bf48ed919e23b445b4b939c560aa46fd4a7b9c4a0aa46fa486984224e9a3efc4df24b1178610c922a87a31034207806b00e6115c44a42f58fbe0f4417a86b70fd90bd63f382f50bc213842a985b50ef63cec7df91490fbe207c35b8f6110e9207e35b88388fbf21a445685e107a221a43f2855305ea1f9c27086711142162c83d8a7b0ef620ac79d915689cb152c27245e190d244bc2b445dfa662370a2b4d20d11490bd61e8912f10d21f9c34982f5114a1f942a9856910563d84431868907a6219486d456987a221a417a87e507b2076c7e5870b0f7e4e2217ac3d10bb617541eb86490bc2207c5c9856901ca3d841eb837d0bbe008c2ea8019065e1f8413386891f361eec39482f504fe1f7c1868c550706387262ac2d91c7a0d4c72242f58bb60df400f829305ea317c71645698bb60df400f82930bbe008c2ea8019226a0cbc3f082670ad231547168e1718bf0d4c7184c5584fe0b9c16e87df061a386a5c9c5d50bb619241be801f05260f443f380190fba042c0788c5f1a8634e413f87df061a33aa40fc5d50bb619241be801f05261f9c1eb912f00322e4c0858c5f18aa207c6a18d39080233ae69e838305b234fc1ae8d36903f176c1be801f052603c440f84051c69207e13f82e705ba207c1868e4b1c360d741c18e3c98bf176c00f82930baa006413383f51a86387c1738e3498ab2e4c2ed837d003e0a4c6d88d3504fe03c4871881f061a36fa5c9c3d7042e2e4c1f38dde9727085c1be85df0046175400c832f04ce2e4c6ea8dc906a6367a5c9c3d70d260044011801f003221b435787bd1eae1e0c3fe45e1972617843e34b93a25e1f4c1e887c1123b0f5c48e45e19ec244bc3e983d10f821f243448f9b0f7a3d5c3e287e709be3baa1e8c3d10b52069c8d045699a7e35041a98d3687a344bc43285690bc21f9c5c983d10ad12e4e41a87c709c222c245dd0f919d522c67478fbe8ad3178489788690fce007c00c85690f9e218c7ba8f611056040c1158b928ad3178489787e70bb617542b488bb1eea192445e850f18aa137c45848bd812a449a45dc3b90fce00442ed8023003e175400c886d0f9213847f288230426069c31f9359020a22ea2b4c7e7225e0df42f0856910da1f2427080110bb6008c00f85d5003222f44118213034e18fc9ac850f1bd115a620680110822176c2ef8023003e17542e681ab1eea0d9c2b4832d0d6e09d432480d90c6a128c8b18c5e917b0f647f248af8022008c00f8019106619c48c54865917a20642c988b88bc33f0c3bd912f0fce21a48a9821d241a137c83d8f6f0b5a12a42f0845f10ca06ac7b08f8d105a3ef4406486590ca3dec43345e19f7e137c83d85e10b5a44cc22f88af102a203c929880c915f3ef445780911ef64b9435b8a5a915f22bc33888b2a41b1adc4675153914a22b433888a10b16454c44a8f7b1132460e22f84a8a2a7229445686711142162c8a98f3b22ae41b441551579ec23efc4315153914a13648a988a0a25f) (ReplayFast.packedGroup 6 0x97460d834f06a630341958645098e16ec8b34cd38a2e14740e481929087150411e8239235a46546068bfd06a6210a5a4c2b5053a306247cc5170a3a49023b3cb4903722eb22dcc02d068206e48b48246884708d4369438d871a0ae41528cf8871b34341518e28815b04dc20080ad03e70a5418840ad815a0e348b78461040210041f98137044a06ac11590790a2e0fc42dc8d5d0b4e49fc0f9438d840210041f98137044a06ac8b7822b20f2145c1f885bb268216e46ae91a70b4e47840e487671b9207ce6ea86750d3502b61008401026e08ac35a8201026e45bc2008225045616ec9a083f3077202b48d38a7d01ca0c441c680a103e628942c888f11372284c970876f19d507ce2ca846d0846334c0f98ceb11ea1eac52741f38ed63b4c0f98a528847108c47c81f311ee295c05d84ed20c523e62ca846d0e061c1c3b786e71d32249c918854d0a41108e47a87ab14bd02b61008137234e45bc2008225045616ec9a083f30b72108c188838d014202b44e08b371632164c52d892b165a13cc97081d70a9a1dbc47c9208884745bc1008137234e100411585b90b7608949a084230482271423089c08847100409b8201044a108c1c683f28847080409b916f0802089411585bb268216e48d380a1015a270450d438d871a469c8f584230cfa09dc12581989bab15242c38063223937262d3857b1e65312623b8c489b8711d46254d5d8032007c0804ceb8a9a3e22669cb0913fe29243d58916897f169c29f84bf0b0d317e1ff8c950d5d3156588841516450e3600a801b02010e2e1c6838a983b0f349254bd185fa3d4c07392028ad30c142b4441b888e106a538ca71049105f61bc83b3069e05f2097c0a1025e12ec9c74701879a1c02391c03317a10efe1df872297c700a460e4bcd8a961eb25c5c54f270113962c684e4916f147445b497f85863c32476c54f26e9235e2c79310916706d445948bfa29e036a45cd15501b50be617e82f9089522de2a09192916b154492f48b38106464243ec6ab1f0e137243dc4eb261921b637186e71da61e0491f486b860e3e3c1ff855b0e9a219e7ab908e90c700ec80f4859837201e241ac60d0eb23bca212c59d08491fa62d485870a8208223f3c5c927411f8e11d800b003e02ac75c47c99f521f223f0cde708ee37823efc3d322bd1f763278d728fa725141d2897e8f93082c0ef828a8f8348ac2cc8fd7179919262c78be28c870f9407d90d88c7f03c490945698172048a205c59f1021040e9c690d881b7036c081840b0d6a20e2081c40b0d76190c20581030b3622b2081c6430816036c3f385db003e175400c86490c7e15a408187cf01d2138c90045698b4a15a43e08f751f66450c4318895264622622b4c40d0822103c26784d509b616f444c856911291f0684187e51012147c008802302ea064c62f46498d76102a321c40b0fce1b6432187e7079a102c811819d25621034208840f0e0e1c2c3b287bf0d6214dc87984cf09aa136c35a88b711663dc42cc85699c4e115229ec4e30a7907ce0eb81f289b3067c9ad440b89b215a420584d901b620d43f385db003e175400c92548817136440c80db106a0fdc3f385db003e175400c8229081621b47ba810b0c922e2a205c4d901b620d417ac3cd1fa61a247fb40db89b20bd43f384110a321f7c06d87c111121f4c40c88cf2302102c45a47c782ba36f23e0c7c7042a21347b080db0fbe1f9c2ed85d50c7e1f743e488d70f821db43e247d186e606843e847dd80220854011819309c60c1c62a87dd0fc21f6c1e3910b0dc603ac0f481228fbb1d2c400817510d51f1e06d87df0d6a0bd444886430d6a3d843f3885910ea1fb43a5c3730e95190e35a87d681b71f7c06d86bb05ea21e432188590fca1f3c0088023003e0064404884d1142064c0ba87e28c871f3c3f384e30022008c10a87e5109a064c40488a102ea176c2ea85bb0fb9036e26c88a509b2206417a8889230a1f7c3e984110bb614642ea863f01b61fa405d87c681b700442088519003e190c06d47e989b21f4c3f384e310321fa400880231a46143441888bf032605d4669485b880e343a3efc4d905ea1f7c84b8889114a0f94416c21715151f7e2ed85d5105a1f7c31f86b50022008c540884d03261fb440e86b51aba05d446347df905a0bd426c88891e3e21b440c87df15021fa2416c4d9043208443f488191ec221b43efc689078e0dcc0d088b90fa33e148f486f08f8f22d4321d181119d13663f384d90c861f1c3ef82f5105a1f44269858d08be44cc40f86b1078e3d8442d47d18fce0bd426988790fa21adc8ad482d89b2190c3e387df0fce134c2c6881f0c32470c1dc83dd105a0394417d309258d20b67ce90d9042e218a40fc4d30b1a14c429b85af20b23c1a3efc81f0fbd209e072936a903f137c3f347df85ea21f43f385db0baa18fc3ef88990796207c97b85b310ce1dec7ce80e52611207e2d585890ab2204447647df842e0f9478f8ddf07ba219a3e3c4d90f8e1f9c3e5c4df1a511f1e3f3882f103e20ac26987c7115d190e26c86430f951f462c6845f2266486c355877b0a6216ba3e5c7e70f9616ac206840f0a1a1f44074882f0fbe114c41647d18b56143400c801f02061f9c3e584e10bb6175431f8d488c8713643e587e70c861f448c286b709c222dc3f6858d104e3a223e8c4d90fce)) (q (ReplayFast.packedGroup 6 0xc45d5423f8a2e14fc12340c3818608fa123d26b2416010422c423f976e19445dc423988e6370a061c2210532027413e83310186313416d8c3f068e00c417b80b517e2488c38a86e126060c1c5ec840526ad030e0f4809d0062047c14c80c30dbe1d0c3288231866230e41fe83b6844308841188c2f0ca230c2118c22100ee0b7499c8b9c80ef01dc11883fd187908c61108bbd05b608e41be8230847307a40188299013a0cc41d887410e7e1d147708f010dc20a0498185bf023609245b0826b17f108c628d851d186a4734622422184fa15fc2be831307060e6c11c8bbd070615fc05a857d04fa0c4c1cd823917620ff48d6829905ee2e9c11086030461088628b8055047e0b4c539895d0bde088453a423f8a361464225935704ae41441694239853209f417b80b503d226fc12582ce84630b645d6407785b2301a02ac51b0a3241a2029c6030bc500060008be500a60d2c03b8053004e30240008be5046230641578054846300045f2807700a6009c6048541181e0ff41a38c0d046209ac5fe836906a61a9456b4231975e01dc0138c09181e0ff42a08b4d039e06e4352899080ef00045f28053068e014c2be857f073600045f2824b00ee08c42be857f07363034607802718121504608836706a20dfc3528a6b055e3062118cc0d181e1504608836706a20dfc56541978a2e14740c9407583d206e490f4055981e0ff4125844a80a700045f285170a3a499c28e851b0afa15fc029839b06560e641f1835d17fa01545ba80271812303c1fe8baf067e07a44e94055804e30240008be5046e015405082e1173101560008be5008a009c6048c0f07fa145c28e8b4d00aa065c5d781b9067e259a02ac5170a3a150448540538a361474196805300ea303c5ba8c0d00022f942a0833306d201541358b4c80a7014c03a8b7480ef10145e34075804e30240008be5215630643268c1680a7146c28e832d181a00045f28053169a09ac5fe8c0f06a60ccc1238baf03d2273a029c51b0a3a0cb4606805300ab01ac0008be50a82303c02a8baf039e07a40dc893a80ab145c28e926680a70ccc607402780022f9428d851d004e2d3403a82c716ea09a4184830b04962ff46078053065a22dc606805506660d4c19a88fc80a7009c5a6800117ca09a45fe8053182e01d412582c716ea00a41648c190afe15f428d85170a3a0e641cd833506560d3c12e871b0e3a1d5436b92fb00ee304c2208f0280eb009c5a6800117ca42e45d7802b04d22ff46078c1700a617fc03a8c13088e2164369871904620d3c1a986c1181901d6029800117ca42e45d7802b0a2e3c0c7f9844106620d1c42c84231819009e000826f17c9000660780751812305c013800117fa08e428d85191836180c834417d80d609ea03ac07504e200045fe8c1b04da2d340168603067a08fc2bd85170a7e05f41fc8bc7182202b42638641029e0c442dd860b0c1e0a5416a8c191dee17b438b86cd0c5611b48e4931e82fb00045fe8c1b0c0608e428d851920d200045fe826d169a00b419e8b491dee1c4c377874307660df428d851d06f205f41a783ed00a909c63228c1a80eb101c5e3405598220fe42a08c0d06ce0dfc1a88ac68073012c0c940278c9a3062002c5bb0a21000619e80270002015400280ad178d001601c8b75000a0d4c606823d00aa028412d823f04e1015601c8b7500aa01d409e8bc680eb01d45e342438806402a03acb9900ea0b846044075800200e45ba840106220a541658c190486305a02ac25b047e09da002cbc700722dd400287130dde1c3438c807506ee06dc47c8baf108606e45a680a100a901d6002870d0e3200041fe8c09015a01565cc8055063100e611f800500721c4c1598075181a1d0c28d851d062e0d245d7834f03d20cbc1be83b4869308fc00080050e1a1c6401c87130dde02d45e3837907ee0ff460480ad02922e6402a83110462306c16a85fd0d8d0c5e28b851d007a0d240cc407584b615fc2be85170a3a1504189835306d20e6c03a8baf007a064c0e48bc6848f00f467940758a3a05b40f48825139d00e60028075182600e438a86d70dc2000412d8b4d00a60cd403b8bc7169a111460a8335007208fc28b82b304e2053c05688f51732105498040758e2a1b5c1238b7506aa145c18b8075169a114421685c70b92190460d40758066000428b851d00a60cd42dc8075175e06dc0c94335821e0cd21aac0010082012c5a68baf00a606e42dc8be3066b046c5cc8bc7015a302218bc24716ea305418b804100962d345d78053023a16e218bc7170e8e15ec28b856b182e17fc3048441138210a2123c7170e8e0c5c60a8247182d0c5e02385170916305c21485ff1e35091e28b872f0c963062002c0270009000600080278bd2305a000c0010e361c3c2a0825b06d60c5c002c247004e00b401b8b4d175e334c5e340018a82096c1b5831718220d5400286f70e1a000418cc25d182d0006000932b182d0c5e1988335257e3032002cc1106aa150412d836b0afe15f428d851d067a0e641978c0d06fe0c5c18c80050b81090e203825b0afe15f428d851d0a82090c056839906d6304419783f906aa30341bf8ac684870cf42f682430e1a1c645cc8dc900aa2ebc12e834f06a6339460640a18076146428e80a12469372601b833d1dee1c3438c857b0a36147429f8b9900aa) (ReplayFast.packedGroup 6 0x2604607898d0b56254c608cf1f1f3a0fa4116813701f60f2c32282ff1c95303e35b89a092a7254c606c3e122561dec94c85330a62301e7fb90648dab1b546034c0b819a3eda537c7870e9e29ba604ca5f1d262c8a603cae5144a244c4d04c0389160b5a600cc011292163c97b8976980313d426f88f51336190e10b86428dab19cc36a4bfd9392144c47a4bc7878e0dcc2a98bc697f30f1c42046d58d6e285c5fc86d513b628144f583710d120f1c1ac83a909ea137c4e488f524ae287236ac6b717f21b5456983ab15311b563c187870e9e1dfc37a86d514de2ab25fcc949131a0eac4b44bef92064a9a5f6c8f517cb13d497b4be38dea1b5259bcfc51d19070e2a98f2b06e62edc0d087b90f7a1bd47ab81c3024216d258ac4f525d216ca50bca17162a1adc59b4bc7976e0ffc55bc5592049285e50b8b370ce60eac55b4bb79e560dcc7e44bb189e6039c9438ed520312ebe5d782b5057233c25d7cd25056638425d0d1710cd92e7e87e9048973b0a0c75e44bf8b323e52031c0630a7e161c25f93509733392c1008d3c972b223440d83a111510cbe55882ab8556277a18cc32f063225023a8c5530ea12dd606d85a7210d29ee53d829d16e92e3e10e883c96f7334463381b91a052dde34c839a96eb29ec14b8dfc969b2d3414e82a91b412d366c382971b092d262078411098a036a595cb2b16920a5c1578df8969338041528df096570aa415a91a296532ca468182af1a292ca615c82ad1c852a264db80f1143d2a1e18f8f1294eb1a6497f4a738b2233aa535d1e712f929565358a551ad529ae71d8a55867e0ccc6b44a3d947a2dec1518c0a947b0a5c1568b76871b0e3414b82af055a34024aec51726dd242e00a8009033123e60ae8dae907f02bc103428d851a0a2c2e4883e83cf05a40f348598036003406c48438016443a3f0c5f920d51d5617b8121022a33323a2cdeb1bc6110c6f3471d89ea41fc746471b89ea46a4746470f83563ee2386c5990b791bde13e82f08ddf19143ae90888dbf13b46a046dd8ba63ba236bc79f0cad19861c9866107311b4e3698d8b0686354a369c33d067e352a2efc5df26620e046d146cd8e161efc3d846c78d264e4a340c21d010a074a305c1a9252917f607590148153084c0d380a91fd917063b788ec8b7f4c5c34045b9861e11ce128827a887f160c2b880d309f603ec24e804102a510a688881d28847073c0e981a704550f6e3cd836887ab0a3c837828d03ca161a1e7ca3d07aa0f3c1ed8a4287ab0f5451f42b7842a3b92123c5eb006a106211fc0ab0209065e6dc8c890236338a062c26f091208fa013c549084610a409b85490266009c062804b03a2065a062c517027604cc062823f88b23c0a062c1370ad604b409d857b09423a14000846d021a091c04e8bdb177e0a7c0628f24804f10a409b85490276009c5ec8475047e2f72013c1370a9210a428b905b087e2efc14f82b7004e3a145ee443f887e04ec099851708b2109c2e4830b1e5910fe09b813b025a145c82d84130ad616f411f82d515122a1c4e293130a9616c43be81e91ff510a609b813b0a922f642a48423025a04ec2bd856b093a04cc22a81370b7a0c3c28b8b4717ae11142398b2916122cac59380fb1e522952211c12d026e2da21fdc5a109410ede09690dc86ff16747ca43798b3a3f820b5cecb0f1a05aa1aac7e119c50d2680f800921b90cd606a84a0818b42fc062433184c20daa197c17902e6263218cc17714090c5e1d28af2862713d448742df9e8a0b7a171c21d03563e3216fc58f1ea10aae1d08aa485333e2c0e5425d82ee252a12bc601087d08e65098fb5143508c61ce9216844314749a940c989f211848218fe081871e6c1b54077867e17ba02ac2391892313a018c0c3006201dc000823b0a36146429f80550c2a03241a68efd0c0e3a82064c031188a015419880c3048e08840648ef70e261d0c018807700020b8c5de8ba303d20fec1d8837d1d9d088615580c9818600c45fc40c3855a092c01880770002145c29f805500a6181c1358c3d266e0ff44ae40558062316462e40538476146c28c86150bea178a018c05300622ec2029c0c303d2014c03b800105ee40bc05a82d70d4a01540188053048e01dc000902f052a45641be82f7016a0b5c1988bed1dee3b6c77b80c908da4752064c7150dc20bf4064405580ee000411d82f7205e014c05a805505ad030e0f482ad00a6091c0188331173e3acc36e8ee122962fb2029c077000200c4125861b0476146c28c902f173e0b8460085f900a500c615680c300ee000430d823b0a361464018860304a6178a018c0c300ee0004198825706fa08c45d68c03044207a401887450dc23acc5ca902f05861934602423184ae030c03b80010a32092c817823107fa07a4225930b137a0b7c170835317420e145ce4257818601dc000824b222508c61708b8e818701dc000823b05ee02d406182d700aa180c1394221975a0ff40f483b0818701dc00082f7069a444c18e86c304e501de11080c300ee0b7499c8b8e844308c414c83310442095c8a587150dc20972138c60f0be21a9431a425d85320274180930284430d1c1104257816a09f417b82db07fa2fbc9ab8405177d08c61108231068e2fb2118c0c300ee2ec414c8033066207a499c8b9f1d661b7436f8ee10e86488c11842478066))) (q (q (ReplayFast.packedGroup 6 0x123c2c347ab8f562aea6a7c16d03d20c840e74d4b81d6138c179812504b601ac13b4d4187ee0eac1974d3d87562a7269cce93189934562bf82069a0715c41034d0192aa23643d5899899e30e841d5896499a72c0457c937b15f91ed607d87b499a30eac4b54ccf87422612626c3ab147531261d5896c988b419c07f8024987b2b8c1228ac08a6b117c26a859503b23f04349853489bb03ac26e4c218b3616f2582c3a116092f5607281029607138c9944ac39a9e16ec6b74815848a3e7407280fb0f061dec3b190cf07562af2387c30109ad1b5627180eb0cae12b409186231fb1018e031854885bf47c48228d3883871adc51286b705be205436a91850386285c38788f5017613ac7d287870dd2432c52f48c783560f8c79a470f8daa20548c28a5f17aa205436a870f043a422a387d18514be08743878bd4918706a40e848878c5216da340c1890d011dde7ba80a88dab1ddc61088150d761b5458147778d6e2b0c61088150d7623d41098ee725ca00f446388c3167e1ddc4434ac38d6e205461088c711860e947d08ac2986b4ba47d24c218d6e2c1452f86bb184130be125922e98433ef459f4c1f9b72306e6f3864d1bc930461f087aa8acf142426a8de88a6b1edc3dd85670eca14d240ac6bb1029303e34984d8902b1adc40a8a24980302ec43d4981a362143240ac6b7181e20544c08b3f18022cfc60787830ef63cec3d88ae4981f070c40a8981167e3c7c10b88f51f3a03945feca1717db02ec180887a930326044d04a058b02160c1cb498193022cfa40ac815144625242a989f91446070c50b8fc52205205635b8b05181e3f1c40a447d818211f2254c217061a12a24a9c1d71ff11c3e1f1870e91070f7471f48158d6e2cfa254c3e70811070e23681c305bd0efe0ed939285bf1adc35d8b3e8387285c16f82e30d260efc0e18949095227ac3448fbf0f7a3cec7ab8953140a220c47a8813102a3e845fe488389ea220c84792a7143a155c297904a8953070c4a483bf0d2612a450283c11f821ef479d8f5717da23d457b8bfd873a276a5f6c4f511064a9c50e852f0bf912a61df81c31292204c40a83e70151070e0e18b3711e9070e0e18bed140a28941e0869305fe317c1ba839f0952276a5f6c3bf03661a4c409881507ce44d49a4821701ee08240728a1d267a0f5c26f9391141d070e4f581c315ff254c50243bf936a2cec47a8953140a0efc51284df073e2bfa59dd1490ef64a9c29985311f3d2c6e048921c95ff287492b89c887770ea44ed41c3944a0eec3498a6303860e7c5fe89da8953144c4e442e385be285c17184a895ef16a493f8f751f4112a61d08b2324e63f142c785ad110a2c3425488f4910b163c84744a98c62035492b850507f62c6c22e84a885c70b7c171888511ea29162c784f511633f142d9488795ca163c27a88b0910b1adc8138fbd14bd0bbe46188c71f410b8e16f82ef1f8e0b8a177c2df1f8e303a171c3a113190b7e50b82df05c60bba441c4f50dc61dec3cf9137211e283c436c5891f690bbe4fc8953140a0bbc0d5888311ea13d443689b50b5207847ce83e906d6289450282ff102620542d08699182e018c60d854890db16ac0f683c901ce08ac436922700d63faa441c9f905de220c5128953140a19cc4ed83a91392495c3e58a1c85df27ac4a98a0505de23d451284f50b421a243d892f70f761ef42ac85570dce1e847ab9035226e28747da8a0e85df27ac4a98a050f620bbc3de87091eae068c95888b5143a3f8c5074883936a22061088f1e85df409c4da42e385de2214440858f05be285c1718a45110e2bbc44185b30ef61e04564cf3b0f421e2617f83cb0d620eb435786590cae1a1434386910bca1e22443c2e30daa2912441c4f509de137c47a8af71efe2bfa36ac8871106163c05483e715921ec43de8f570b5a2bdc4348bec85c72cec2c786d515920f84895877b0b6616b427a8af705c623d236ac58f1fa63b4c3bd8887110616cc2d684cf09ea137c57b88f515fe024410e84351856333c22a42ef85be285c6088c0d0daa3aec1778c1f146f19cc51b4c1f8d32168493f81ab0b5220440f08f1f1f3a0fa4108836b11ea018c17e8549182e306e60f83f91841305e34c831104c20e641428cbc85df1a640d5858f149e078478f8f9d07d20844072836b11ea096c27a83010b661dec3928eb105dd1b5675d86731836305c47a858f0da9306e60b9027146d305e2c78a4f204e305c47a4c1987562b0a36ac3ab0da9305e5f28ad29823304416f4c1581ce13d41808c1381724d82608cc1107c606ac79a8367064624b460991850d6e297a609c21d11ea2c562c78b1498231adc8c28a5f0d6e2f5684a8ae48dab2f9454c42df8daa0b7c4fc8953140a16ac6088949140a26d41e68bd492a71adc51242df85be254c59dcb05167619cc5504b3b87562bba4a9c2df12a61b5459d8c131e6e065479b83e916460f2c60a8ac298271b544a982df1676304c9bf8a5e9827406c5274b3b8b562cec78f8f9d048a0fa411680e501f606543c1877b18260f2c60a8abd255a4c2260ac17306ea35da609cd4316352cee339901b149e28de1d58a3685bf1adc16f8b04966301ac95a42df8d6e254c36a8a1718263c7c10b8f9d01ca23d41808e8d09ea1c7416f877b261201ac59892b51675304e4a986b71303406c52f49538daa) (ReplayFast.packedGroup 6 0xa040b681e911fe073c27a83208503069c2d4821122f60a040ee90a8896f1b2436580c907ee1a640f082ff079612dc748877b07561c9479d87b10a4e0fa44408fdb0da20e62293ce910f0e1ba40d385ef02da07a40e681cf042201ac47e84f5024d12de1e582ff03c21a640d385a907ee12dc93f83e91eea3e7478f888106d6039496a8c17173112de0d3902707560bfc54d89050f621edc3dd86e7075a299c25b816d03d2073c0358095024e13cc55944b78ede214442786990b261494293854d08262acc04a845b263a4c7c22b86a5197a12dc14286208dfb4cfc35746d78d5e15947cb46d184fa0e145ea82f08d971b2c36486d119a23a443c3874f07960bfc1ff8f2900ee253a368c6c90d9605d42f7854f075628e49738dc88d971b2c3648cf10d921b2c2a787ad083d1b2e0f080c90d321b2436586d119a23a443c3874f07960bfc1ff83ad00ee255c4b185ef07d206cc96a81e90732392c15e8d188da30eac34483c712d6258435846cb8d92147c0ca81750a9e1db43d683f707960bfc1d58a9b07d23e7478f883f1ad91b2633980c88c2f180430b44d789ea42c220fc3a107562a8a1edc1a900f60742144ce910ef63cec5ef40ef8b423d72064c0c926da03bc14483a105fe147c1fb89151a820f6c0d5841f148e0fc40eb936506d61c1c12d872925b9107e0d5888d1122085415b8feb030605b40c4806b083e2bf427684d7222e2c04372906716b200947dd91fa883f0f2c2cc89330b7a2c0426780eb22161b8c91343db911a224456583ed0d12351c8768a4685130e844c289151116223c0ba854f07960f6c35782890aca3e5c37e9374851305d41e5854f22fa1abc29d856526ea1dc43b987a10da21bfc3c481bd023a4dc20dfcd15247505f624f84a1083e40f2064c17d26da03bc0df80c9051231340eb86d90756215c4298abf26ca30447a9870b0f3e1efc3c484f30d5a2ad2144c1bf256e069c7e8821501ca07c614481d126b201ac0f842898dc63cec1d587b115390326077936d02fa06fc2b385a501920a246d786c9035649fc7ba831d1b460da4130825f0cee199c76592048d931b640eb886f10e62b849b28c111ea61ab4385879f15b61efc27987888513466c5208839106e06ac18e8da306d2098412f8667004a3b2c2e482891d7903260df8567060e0fdc1a783c70d1236bc1f9824b21da147c3d887bb0dce1ca43d08d4b14ba1ab452b84f32652195c3ae86230192296c21384151bae16ec73940c98b3203222e0c4e322161b5a2b3d19b1e6e3f3c95b81a7042a0adc1dc9057031201ac9ac80e503e21b8c79d910b0f622b844388875188907c61838e99024a133c27985bd0b322cb20dfc1f10b2606fc47b81d7212a243c18e8d3925ce36bc3b5847584960fbe7d5834c837f466c3eb87d51e6e4adc0d38215056e243c07281890f6231143dd892f0eca433449585991fae16f449384cf200905f6077936d02fa06fc62488d907ee3cdc1128955079a1b644ce89331a0106fe077936d02fa147c1fb8175037e0fbc0ca8475044a0eac62683cd033e1b647af8abf12662aea23ac5a507d23e740d983cb1af62ecc7bc43ef81de4db40be81bf1e6e3ce41fb82250796153c0ba88ed0ed63cec88586af14ba159449990e714b506fe0df81f18756241a0dfcf3703e223da0bed36d01de164c28f817d060e06fc4bc83c70d120eac4b68daf0f6243b43db87bb12aa1dbc37387290f42092c6a5899d07de266405d84ed024e01ac8d28ceb132d0fbe3f587ed0b3224cc27c83ef09e6265c75381ff01fa3f7c28e86ca87df118418386571f6a188c250849b01ae29f20dfc0ef26da05f418383f7037e11d41f7822514823f5c5d88ada88eb147c56e80bb09da135c6a68ae115b613f43778f171a4643fc75243ef860e06fc439886f08da0fbc476876b15921dc21f7c59910ea21c426784f309c616f456d8ae10f463a9c21081ff01fa03fc9c243db8b821eda0dfc3c7037e0dcc8fc417d91b21db448740ef81de05f49b6934d07ee409c1f7821f1eb636ba140c1a715ee330c49688690a3a05941ed417d81de333c1d0817501de4db40be8a4703e3075c1e687d11f9505f60fb821916023dc43228cd30ace2bf2077d36d08ea4d349b6847502fa29dc6d740ed83ae0df40f8935b0e0e1a3434887291b6a0da412d82f305da03bc07686c9050136d60da878d1d96488269cc3cd0a6614c49a381f094ef0f342c9830b14ee312418e824b22560d343b5816d0a4a153413d8093132d29de3e890c282fb4db423a8e7b12aa0f2c6d78c4d0a9e05d42c9824b061614943b58f3b0d6214ec0be8f728fa317043814475a6da0fdc3e89143043e34e456e83cb05fe29dc1f98db51bbe19143ae8daf0a0244f42de8dd91bba43bc23a82bd19bd29de8a18add043e07dc89d864515c236fc26a8a769a734db43e88dc30f621ef438483ad1a7230bc2db4dc3843e0fdc0fb913b0c8a0bfc6df813320ad1f469b687d112f2153c1e58dc3148244ac6e4c76b26e9370e0fb82190c8a2b847b88add184e13546e18ada8fa31a249b68dc921da1f426e4c1f7043219141d685b705fe0c2c6df41bf8a9e06fa3e8c689078e1f444aa4dc38a1237a2317c62f22b936be1d686549b4706249b34d778b3213e47f0483f826e08b2323c64722b220fa170cbc317960b845c84d698906)) (q (ReplayFast.packedGroup 6 0x297e141900e947316a49c54a37a01e083a4e6c2730c0646ba4cfc78d06d12676022804d094510ae220842a82f706e40bd499b8c3625c24bbc977217e35d24bbc0331e2125c615e908c85970b0439d40df828e0b2c06f406180c208fa491c4f5124525a601a8eef0831248e274892292c30534288492389de248a494c54f1f5912ee25d8ec0918b0f2c462492586020bfc472490594c6277247ed13f165e139c59a48c587ae27c2460c0b11db9221e4438b389167172c2ec8634911f187434f488b8052165458c488183224b7c8ed46b98d7207ca439c3e726ed21c610b8f1e90df0f847fb882290d7059488648698c522c62431d22f034a4c5242bc4f708a9215676580250d3646e21efc3df1ed1214e1f1840890a305e477f484f85ea0742423c6b5155d2116230935c85571a6c15547eb8a2e1faa192c3251fb51dde1f38d450b521dda41cd01321991f063c691b688eb0c7423a47ab849e0b5a3c4c0db01f622fa364c0b90d911dce12582728973002c25c44bf92e210544b944bd8826113a25cc46513810aae84f839880bb3f4402e423184620aaa20dc5e7083512d609d90d2846b0cdc11a402d805a3c92123c477048d04a60948862889f164c5c5435986ea0d621d6c5d312490eae28387c085eb151425a42058b4e081214cc4f3250d0456638934f022a32020f8cf1508b103a607491f6831f063c21241bb830a441a0b8c5070b2e145c23084bf23ea078c60592371d9505be1ba81ba82b7138441740ed89721522064c1a704223cfc14c4029889e07c406482f5107200a433286710cf20eac6a080ed269a241a076c3cd03563b1c2d28f7524fe19e436c87ab157e41e421e85a50ee500a60f8844f01920bd441c86790ce20eac42283cd0ce219e40eb8c4921861c1437a83ab1a720bfc0cf885510a6215c6a08daf075a21342cb830b173e00a40ad8bfb082636bc18583cd21861c2c3df87070f421c0c3ad819f26b615842ac82ff075a145c2d281e902e205bc07683230f12133c31e84bd01aa467498d812b116512f619190e516f6343c1af8387070a01f40988645097a02ca3c4c47b0f11056e6b981bd1ae22b0c322806b099e112478b8ab48053430c38286f50e061bec0cf935b0ab2075c0b68191037a07ac0ad8165005203b2422c3cd07ee0894483863d0db21eac27c8abe90831a347c0483f836a097c1b447738ee60db476542f5889e03240f8883905ea19e435a8d3c90731ad433c8c4c8fa3087c8f945678126116a064c44f0d6a03240f8844f0ace297c3e88b0503ae06ac60c831d06d2096c9a688f520be4a0496e47d194be075c6d78c19160a230446289a1063a067c69c935b24224b9c2ac870b0de21be43cf87bf04960d340b681bd03d601ac13d830b11ea304408e87888acf07c406483f715ca302438586892689113e9b681f1019219c441c8a37079a163c17184e90b661dec7698f3b20ca14ec94643c5878a21aa1d0c0db0b4e46821b6c18b084907c61d086b503e10bbe1e38bb680bb08540d3859719da18f441f85170b52408c93f8cc31fd63b1c0c281bf089e1e6c02e91fd06d107c606482ef074207c43e880c905de0e8458281f18ace0db40d38215256e3f4441f80e5075607c4483483f831a0ada1b6c5670cf221342cb85170b5220fc0d983e906da018c33a869b0c0a0daa41fc2ff189234f440fc689078e0dcc3d6c7ad07fd1b4698b8e9c8acf1b4447a856718311b464d086d11e6e306236bc503083a199496987728743032436b936d0ce219cc1d048159e620d9a36bc2ef01924db433886d680c707842d480628daf205440f88f5107e0b8c2758fa50ef61df43c38f3b0df61ba40d383cb05fa353c36b483f875630f240ac671103e069c47a883905c63e943bd877d0f0e3cec37d86e91e5615947cb82e309d6205241cc3ab0ce62b0240fc671103e0fdc1168f1f075619cc54c481f8ce2207c1d58bf90ce625a240fc55d133d205617e8d4e8fd718143b9c5170cea167434d901c8edb134c3b690ce85df032417787730d6a2c143e8c6791a811dce88c821903ee1ad473d87730fa24864813899d1332265c4bc83c722611f463b986b5204e26823b9ce7b0d6a1b443b986791a791dce10c9219223207dc35a83c70cf20eac55f8abb22622ad2368c55d15c90bbe06482ef0ce24db2177c2ef07420bbc3398b0487430e8436842ef8ee6285c3f582ef0fa220544408f9d01f618644cd481592ee12dc56f8619903e18623e8cae31102267a177c7eb0fa20bbc3b98a1707562b0440a8a988fd71f443b98a170d1215741d58ac112d212dc4e68abc8fa319cc177455d86e60f1c344855d0f5b325435842ef98323cdc57287ad05de26823d6c3c710822cfa3b9c77308da0b8c1d58ac08ee711b41718673167d1bfe37f80248ee349fc7ba8fdc8edb41642d946ff830a465a37ec04d08b51b461d58aa08d97131c06d462d8c5a37fa364c0c1125106fe0d385a920ce31140df802486430f2c37e917c8193032435a832080c7018c7ce452780920b5a25bc0fb26d50c861fb86cb0d920c842938e911e521dec1d58f3b0f6228c40d584b70bdd149e1d583f71472075c69c92e70ed6425454d81ab083e12de0b681cd1736073a20fc5930a490c8636486cb0a3e069c25b82ff083e3a441d0877b0f0e0eac4238f3b0dd221143d88a950bde) (q (ReplayFast.packedGroup 6 0x7843c087a10b520c941b58c3d102a46dc3f585b7124624ac17d919e8cc30a0c33048158a2e0f940f085a903660dac192860510291fb63f684f511221f743c1877b1e7602e447f8301074a1e0c3bf86f50aa641c456581b302e60ebc2db836706123cc41bd8d731ade4ce474e48ff87720f9c5bd48918fda02e43ee8b3715491fb63ee87830ef63cec10580b90fda20b61d289148fdb3f0447f437f8a2e0dfa3eec6b70fba082c44847dd8fba0f940f0820b0b5206cc7ce80e5064a35141b589850fda25943f58999105a30024b2c1c31e1225924c2c20b11b1259605c896c902b19d415547dd8fba1adc4c247dd874a02e435b896c8c8700a43388cca84171f7432187830efe1bd43bd8f3b0aa6082c05c802924ee41c440a8ad6905f16843da853f1f2920560148bcd0ce22b4a3eec0b90416190c75d87830ef620547ce8f1f01ca04e409b80fb1a8600a43228aab02e61f746bf867103291f7601484e9162619c40ca87dd1ae6360c17d9270902b02e410586431d761e0c3bd8f3b0052255c01483a518c21e0c3bd8f3b0ec602e440a8aed075e112c92b8aeb105e25663388aee905f0e940b987830efa1dbc2c78029089e01dc77f84130ea22ba4035937c902b06cc2c7882f01ca4af41dc8e9d1029255e7e08a9e8c8700a41058643190219c44c846438052082c2c7864312ae25ec7ce80e501f625944c549578052163c7e087bd1eae2fec2a586711319190e75d820b8d6e085c4ab87830ef625640f083e510e2190c10580e523be1e0c3bd8d4315c125664ab818f122602e43c1877b1e7625641d28aca92b33f0454a495792ae25641f2937892b302e44b683a51309255e10b80b9031e255c0f083e521aa082c079895892cb137c41749578172255a4acca8f0cc1255e4ab8959075e25924abc3a5074e255a572c90915ca2b42665cbcd15dd32565368aea97f716b45fd4c938f121f3a05cc673017132062c78029190225ba05cc5ab01721af25fcc02917f132064c6854b0f620f7434487bd21623d5c2778bfa97f30e9c579418788ea061c0e14bb786023202582c029249d10462088ff4948b00a45fc459180522eda268c4d10b2106d60da9264936b085482b4873838626d236ac3010da9018e0d9806282fb4b040be46d78b4a1b5a3b8c1ab0ee10a0693f8280906b0a9c41a476d8b1a1db2062c0c520b512a627a84a881731adc05c44a9860206c2239c4df1cf102e605c85b708e612a441687830ef63cec18089751f823cdc48a482d86022362254c2f70b1e21cc25446298cf2070a239c0b90b6e11cc31488910f061dec79d897509ea1e0c3c087a10f0e1ba4184824b036118a62db84730b1e12a69bc83b907ca324c1868979130a1a24349912d132e092c049827a88e73cdc2548c93130a291446c41b18cae188c13d92a505ad063e1f3882c81730bec0c7847303620f9444885530f061dec3c38f3b0dd225d405c84f50c52049c072806b21b240c4203854704f61ec45824c938cf230f65e681c2960b01ac8da80eb08ae1164570867909ee416a4bac7b1121d22462c783b712f111ce1f386c51a8a0a5434e81b3031e25d4203858f187a154c3c187870dd22c141d380b909ea3d2444880e5024e1dd40358472987b0e9c4c2497587ce0a5434e81b3031e083433c80e50386152c1d389150c53163c05c84f51e910ede5f288d88363163c0d883a717ca24520d8c3a71595063e10b8a8b07ce0f940c783a71879063e3c48217052a0e9c56587850c860f940d8924d21b203dc20480e50276063c1db863915ba03042748628831f063c0e18bcd14d225d221fc46109f636247ca81df03ba10fc0124c8181d60bc2638c15d1bb9318663084ef15d1318626f84e915da3dfc5754bfba2062fea257c2f1270e12ba380c3cd0e0131367c18fbe914b406c4c24819903200a44524c4995aa00a44f645b983563cd2043c0870b7126de5288029136d1c063a487011da63cec2ad85591de931169668e90987b244c4c24c198386305e7e28e9097f726245fd898697ff152c5ff4c09847642443ba4bfb910a16bc46a84df1efe262a278c4f109d62c223c5cad101d624222c8c4150b221e2a5fccbb712760dbc49e417b805605ea5eac67106312ede1b98375139d2ece34989fc9537147c014817515351e2e219878a976307246494b9b83560da20edc1db13e12e665108029163d294e529802913712e2e7e0897a96f71abc35886930d122b2a59fd0e904e5293e283849e8a9f153c0ba81bc9493188c77c49b5949e00a44da49ab805226aa471c9110052238a46dc8f30052236a4d7ca49005226ba59ac9170052239a597caa906e22b3a596d081089d2c9e0eb8a42960b0e9c48a47c198561f02580c42108a92bde9cd8c8a95cb138c98446298c523482571c119023e3182217c11d1995037e24880de8837183c217402f805e106a285c4570a15205e571881694bf08ec75c900b14be0fb247ecb2711f92b8e01488a28d9706b49904411881e10443654ac98c2a2b243b04adf80264262564c69907a92b0e16091709583242c54142b180120ac255ec295051d2ace05282c121252a8e22085108f2701643c94aa1a0de191438f902f153115be2b78eb495370c644b34a7f8ae229fa107c1a7041d2a6630084c694ef28e47974a6788023f324b4c09d12d10de678283791e05) (ReplayFast.packedGroup 6 0x1ec485887b7099e137c277876f14ba295c2918091086a104c22a43d38a96022c2c785b112aa1dfc37a8a3b20e22902081c1c325de022c08141dd863a0f8c771935507dd06fe18e83ef07c63d3423a930b003e2dba064c0c90386311404581bb8d6e23da064c0c9188a070a064c0c90386152c045858f037e06ec0ee83d30ce620da1e9c689043a0f6c0c1868107ba42c426784df09de148401283d318561adc52e43d38d6e295a0ddc1c3011606ea0eec6b7148106fe0e1808b07c616e40ddc6b702072f344aa40c99832032408181c30a96451435b8acb25de2452081cc1901161adc52340ff874a28ea064c6b70386022c60b88a5148d030e15c86568173069c6d181d1030606fa045c3d301fe032404580b905c63e943bd8f3b035a00a45fe88d30ee102e63ee80c9017213ac74887870dd21df43b7854b0116043406180ff035a163c2d5802917ca0c04600911701ca01ac7ce9041152e104c0bc8522817306b4045802901fe190c064858f17ca2b3c1228f091551022e06180ff03c206b405c802908da0b8c748877b1e76190c34c85a11022040c04587b1251d040e2c780c902b611b417186430b42043407f81ad00522f945688245087e05e455540c9818602e40d381ad005203243e682111f19030e07f81e10172069c0d685a90b1e00a408180c303ba145c25b84f10b661df43ad86430d32102c2cf895d08ba119c23481bb017611ec33d8669082614b40c2818b22ee178c0129101087618148bf8bb100d106ee0ee8643017203fc2058103018612dc01481ad0b1e225c5f281bb159d12de28b84612302190a0eec029035a03fc081858f17fe16c43bd8f3b096e3e743b881dd0c8e16ac97a87dd0b7d1dc63d88ad28c8f2f9456644b7835a040c0ee80e5096e00a42d592f50c8619cc5fe85bf80523ffc2728179155114862ea85db0c822d2225bc02917da2c220eec029035a040c06180ff0172190c25b846d05c6163c5ff81a703ba3e7481883b921621a243398fff02f22a5a0eec69903c216847ca851d08c220442c785b10efa1dbc05c81a7035a03940ee86311ffe1484209917702da128c880803b039d12de2d592f483bb163c014844b05f2304a061c3d30b56040c086850f035a00a43f680ff0172069c2d4864518a607741f480c283bb06b40148bff020604343f680ff0172069c2c784b701ca1e2c81886890772077225bc0290b1e16cc3bd810d17ca2b92081c0ff035a02e40148103096e324c3e689170192215c0dd89088207040c1e9c6710c85040e07f81ad017200a4064889b113e1f344138a6881ff0f4c0d680290c8625641e981ad00523a443be876f0fba2a7c0bc90ae819321d40d680b90052032408184b711ea3c24480408b886a168427b8ea71f2a03fc07e851d004a022c58041038c86032443a87eb005206b448d88f5020624642698a2f2072234c4844103805206b448d88f5120205e42c785a1087e24243448102887f1a647ce80630b7e19145de41dda4f242c2064c0b910ea0f4c0d681a70b1e00a443c88e315de2a7c108828102f2191c56385710afe16140ee80c9033222443b8843f192a2ba2448caed27062ba499e8a2f15d521d61e981ad017200a43c48911252e3cdc87a89088207152c2d58a6909be039485883b90205215e2c789030b5920b62d48f750377069c7ce81bb01fe03f4012818b26cd056e075815a8f131e247d047eda53a4a823f5d02701711f5e18080eb02490f4e1e987dd06fa06b401483a5120222143eb877a8fbb16ac0d691668c8706b475d43d38c8602e40d38211035a163c014867305020e941e9464784224c9a1e9ca971f7e1a241e986930f7a44b47ab8aa70c8e2aac3b8c0fb11f5191e26f907b0ce22ab2140c1a704223cfc2d487711eea0a02321c0b9035a0df40148b95074a2ac44568fa0835b190c20180b90fba022403f806b034e082c0d685a91dce1fac67990e90c8d1fae05c8213034e2a4c0e192d71dcd190e10587dd00d602e410981a7041a039432147dda5ca02e2323c0b9230a084c0d3888509ea0c043c3907d01ca366487082e70c8e3682321c88509ea1e1c37493730249082e35b80b90c864614105882d120d190e10580b9035a084c0d38a9303863a443bd8f3b12e9082e05c8213150106b63bb80b9841602e43ee8553005206b43c1877f0dea41c4321867115ad190e01481ad01721f743c1820b0aa61dfc37a9071179a2b4a105c5ab041606b41168f1f01721f741d286430d791f761058029035a2354442877b0fba3cec3d8896e8fbb082c0d6802911aa22143bd8f3b0b5608b478f8b8a817302e40d6802912ce1e0c3bd87dd1e7649da3eec1ad005202e44b387830ef6082c2d5822d1e3e1f5e79d89568fab3a7419646d1860235ca0d6c6b70fba1e0c3bf86f50faa02e43f687d702e60ebc2db855320e20f943c087a10f0e1ba410587eb11220c4c43a8301061206c412686d1035a40c40728f4f18021c7456d8add00d6107421a8856835b49340f081ad0cc2403a368c6450da206446b9489187ca49347b088148fd71f740b983af0b6e02e40e1819506020c2403b8d6a8faf1e0c3c386e90ef63cec2c783010f622a747ce80e502b63d3c600871d157e2ad45988aba8fab1fb410587dd0f061dfc37a85530172241c838890f1f3a1dec0728d43125e06cc3eb87d507ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28ec5488a408d9b25e484a89548d8f02e4186840907c6171c32146299e7a1aba2d1c6bb0a4e168c35d8527144d168e3c583df960e303c4d1438981720f7c1c4830d08120fd412591b306990f7e1c486bb07be149e0e1858b01fe27f4836878a875b02e4186840919860fd21c4c6bb0a4e06b42d183ad01720c3420492af0d8e0c7c1c3838901962dd403e8e0c875b02e418686bb0a4e10241f181c30772171c1d689950f1618a438f88208c5303249898628875b024c13c83ad1d6e483a293c0b9061a102406a85270d8f092c8ec92ae8d03035445f8f8b1d960a0c95545278a4e02e4186840907c6070c1dc86bb0b8e26543c588210e3e03242c58629a1f627ba2e3c83d0171149e93780b8897323b40e1416b9a8a12e40b5852c8973220406885268953358c19e833f06663582214c0e701d626ca19ccca90672323a05cc6b701710ede4a58983074a25aa193cfc113a10c4e27b884486131b343d941b1a4524aca0d6c5cf046e08ec2ee924d0c66100c16840b98d760c9c18481b1017212a407f824b160e24d40d681b307ce0dac1eb83011c96106c8d582d0835b0c9c18481b1017212a407f8b070d8e24d205cc6bb064e06b407f81b10172268c57381a1160e3efc3dc86f51c1a01ac2a78628835b1aec19381b104960c2418983e5035a24d457383dd060227347254313861202e4193822708120ee41db882681731aec19381b10cf203241898b0715ce3efc3de87091fa602e453043278d760c9c4fe88f10362289c25c8429144e19e43bb81c3169e26e225cca27064e27f447881b113de12e45f5894c8973092c1848bc10cf2284c0e1858b13fa2ecc3ef43278d7606c418483270953171c4294327944e23c44f78327129a11a64818e8c864f06c433c9185038611a43c541b18d7606c41ef8327036203fc47889fd08532cdc4a6432783620c9c1ef80ff13fa23c43bb87cc83630c9c18483e310a635140d8822721e206cc19283310852289c5628935119e268c15581730b92205432081950da110a619383e30612214c0d8822703660cc46a2808b103a0d9c40a86c5064610a20d8c309064e0f8c0d591850662316c362859f064612e43f5878b178210a449a8b3306021fc427986e30f3e06c2214c1c3061206ec748881d11e21e1c3c087eb09510c9e19385d30f560ee41f283b7144e0f4e5308ae713461a244a943b788520edc5208faf12f10ede2c783b70d023ebc1e947ab861210241138855035a2b1457389350f56268a42ac8f113de277c4a687ab86e2220a193c32706260f7c07f881b103a23c44f789fd16763efc4dc87bb04261f740d38ee70eca1eac509818b030a1374012906714410c4e8c28313144e209e530909515cd0c4e21483130b1e1a0496d83d28d03425447b442991e227bc4dc84f50d124b640d185591d3d0c9e19384290ba70f7c07f868113f910a641081c30ba60ee41f2878b08521c7e5138e5f1345174e0ca882103860c242148a2715ce24d40bc83dd060235b2214c1c30376162c4788be513dd0c9e0e1832707721014413842907be03fc2c5854b11e227bc27a8bb3215910a612785d3049a08dc5608309230a167c1338ecb0852210c0cc810102ca3af438f90e088d3152c2344429849e08dc0e681a51cc22e7421443df8cf6289a193cac1061210244138213046e093c126878b0ba60c9c1ef80c90cf50f7e47883df144d0c9e2cf83268ba7174c341482786120eb61d691ae9043277c0648ac4902323041494647881e10342294083810646fa193c6470d363b2c0128397064e0aaa3d5c07f11851bfe7658ebd05061bfa2e3c8c71e6e089a25cc1ab06621b1462d83230fd6493413d80890cea215205cc2130612092c13a92e50fba069c0c18679245a01fc6d291af04e6171c2e885d50c0a431c3198025017215ac99a850f097114b63d5852c8fdb27b448289fa89531ba43d084a88fd74934127824d10a91f7604a92e4887b1f742a3843d0ee91f7665584cd0b0628da1efcbb30fba156c1ef89ee8fbb41b496d89e08d8f29840ec86c68f9b2cec4dc43b78b1e0eda189ca41121e0c4c07387af87c219223c5ca61037626e2234c58b08d11d460bb87508ee303fc33d468193de277c531894c8cf72c1c1d28ac48cd3131c264843b0e3d19862448c028c8f079400d86608c8726e44a68f9313dd16fe1f0925088d311a487d890e8b73137c27a88ea8b3f357445f452da49a0b4c16b8283050a09342f184f18f1a0cc225bc553033e4b1478c447b917e04e429041dd893645d424e40ff8116077452380ff15fa163c205c4e9104107767de808b01fe296c2c784e9116103fe07f8b150376163c07f8fbd03ba2454446925308162be20eec1dd01ff022c52381bb011619e407f440ba59a16b20eecfbd114906ee35b80c983863c2406481c30a96163c0dd85b101164ba451d41bb8386152c06481bb0116163c23483d283770774463840b037511a697485b0887f163c96685b083bb070c06487af03b9102e0e187af019107760dd808b1476163c0e1854b0b56022c064810d044e16c43be876f03ba022c064858f07a72f9452041bb8386152c2c785b10ef63cec0458fc1148d03260e18c45011603240dd416b81a2032c0b5919c8193070c62280c8820716b452b40c98d6e03240e1810307a6022c2c78a3b148205e4344854b07ba) (ReplayFast.packedGroup 6 0x138632a89cb11ba13d483d84f10ce216da0adc9c711ba056c49c86551396461c27043959f020e5435944e18a5a26920adc4e301d613844e5815b26121b8c3cf85a310fa1aac81a89c30f76117c3b289c50b32140c36a45a381d613844e585a3134a056c29b86890bfa26f41e583d70366112c4df821b0f09138627085c58aa64c247f8415b8ab219540ad89ca8b47461c2afc655139514b646e80eb0a5a112c8c28777137e26f4349868910fa1f744e1452d91ba19544e5852789c20f2c0ad85590aae17f429b903489e3070c2258029139106fe0df820a89732c5c0148a1888df00a450a440b805227cc1ce89d487eb138c8e843e39146022c40343df909200a43fb43db8476427a1dbcaaf074a2bc2186c3af07460ea44f84287819a11941fd42759cb6395c3258e5c841739fc3278e82837f19447404005829e00120d6c3e11359063e0c782b50566339a0c7ccd505723652064c7c7052e23e205cc6b7017203fc4fe81ad129a03240c78b3711e103260d680c9017203fc4dc894d0aa627f42d5852720da45242c6877b143616d41d684ef1425032605c80ff137203244fe41ad817203fc4fe877713724bbc064cb3b11e1030e06182a9056a36f2061cd87055e365205cc6b70172030c43880c9035a19e40dd40b98192030c43881ad0192021c2db83af0171032697780c38186032433f81c30a96162c748877d0ede06fa064c08701861a741f18f4d1dc64b8c18e8f992356281426686790192070c4788a210b16056a061c6b7018504260ae87448187082c47880870b6e0f8c2d5830509ea030c4a68e8d0ef61e1c3c086e90f4204241138f9d01ca1c6c6a1855f261e02d45108a13143640ac27b9285154243ba061c8f109ea021c2db8305230a26e47a980e70dc61e7c061812284470a8c71141099e3e042210eccdb05523352105c6b7010e16dc105858f0116241c60a8a3a84170ebc2db419b8cda0a1c595418797422caa085d3a32229040e2a98551128502e6045810312d9021e35b86bb0172021c9bc83b907ce0f9408581870ba6066c51389a316f61edc3b786790971066e086820b13de25344fe8a1b0d12066a0f5c4e913e9042e05c830d010e4de41f383e5030e174c12580d50cf2042a0d1c3b70ee21fb20c3d027017105ae3b786fb26e211bc22740bf83ae401c861408782d602e4043822304ea08740d1816b04ea02e40438223043a232c53088cf1346061c0b580b9010e087411189a307b62ce4530827511ae2b140b9819f03ae233446483e10fe2254c26c82df21861bc437c875f0a621a1c34285610d222cf438181bd03d61afc05f80b70666057c7f18b33082e17120b5c275019219e41ed83f5106e09d4064851f115e021c05c821d0446235c07f83df0f061dfc37a8553061a28ec8388a4107c605ac8ea91c50cea1b141558571173e3b2a0b5c3e3106e147c45780b9043a0c3433a86650d8a14b40b580d1019613c434d43f584ea021c05c821d04460f6c46b901b07bf2664205895487b702e40438223043a09d41ef83db0345042e085801b224220921edc3df04ea0f6c05c830d01aa47740438223043a11ec53089a3030f0f84861870b0f7e1c0c3b7819f26b61ec44a9855915ce14c40c343df84ea0f6c33c80c887b702e4043822307b61dc451380b9010e088c1ed8771043a1b1a1edc27501720c3406a91dd010e088c10e83db1346233c1ef8a61158a0eb40eb819f02e62ccc7fc84d90fe21554344868d0de22b9c0de83e30d8a01ac332816b04f2098431743df838620843c583e10e3d0f6e13a80b9061a03548ee8087043a032441883ad07b6154c3c1877f0dea040c0b9907107be0f8c332852d0c5e0cc4130819d201209e21efd01b14810f6e4aa899707a71fc492e43ad883a14142b342758172021c1118275144d0e263f8876a84eb02e4043821d035b2534084d2b91371040e80d8a3a810f042408180870cf2168a0d1c3df14c1021e0d1810902060e2433c80b9010e064a0d1c0b9061a10241f181090712005428e816104ea092c59f410982061aec08487710da1042e31682d6821302e4186840907c6040c35d810907a6042405c830d08120f8c08183b90d9a1e0c7d7877f14762f8c52041098d76289c08180b9061a10241f186428207040c05c830d08124bbc1fa410381720f6c1c4830d08120ee435d83e30b8e06140c581090206042c0d688cf0345042e28b83db01aa167458d91dd075a19ec26784fb026a039406d810b03a23b2c23285450b0e1a3459993911679040e0c581850a3e02e4186840907c60f6c1dc8103035a068c29088bf099e039432488ae8207163c06a8b1b23ba19ec07283ad099e13ec3248a5d2592040a084c3890b8e02e4186840907c60f6c35d86810212289a340c51f01720c340d6889d0347062c0c2818d004a467414182cf05a6093c8ea91c51d0e1bfa084c3890b8e062c0c280b9061a10241f183db0772035458d91dd0cf603944dc881d13de284c51686890346154451084330211171e05c8c2f0b8d19ee06a868102a1171e05c838910c620ea1d6c08f02b10e2635d83890b8e0eb407f86790cf50eb61d685c70d761b4651386c7929a27f448e89b8875b0eb42e3c38901720c3420486bb07c6171c3638a270cf2268c5628a9115cd1b1e1c485c701720c3420483e307721b1c33c86cd1f5e)) (q (ReplayFast.packedGroup 6 0x37741a881e91279192615c8dc68c8f191c156829718c9191e63382a3192d190e04380c302b501e60dc916500f118e62db836a86230e9c583401180220c421edc01107b510f6008843c8c6f004499a463380224402317c011181118b60088a768bfb004452f45e38022267a2eec0111471176e0088a36855700441554171802205c22ebc0110dad17560088c0a81530044054407d802201f22e9c0111459173e008866a8b9b004480742f580220bd22e3c0112615099600882648b6f00443c645b18022310a2d1c0110d29167e0088eca81ef004407b455f80223ae2296c01119791486008869a8a3300443ba44f180223af2270c0110bc5009600880248997023c1878b8f010e42e413d44b78b9e48e223dc54103a10e861d082b5057233ba225c011027e034c427440f8946051c24d440d9cb20ae468543e5949600a44d843df910e289c04383d180522c921e2d279161e136c58e43a3a53e4bd448f4203a1b21fa41018e968743383c1598d20871b0ae467142fb810e0bec0ad430b97e22fcc2c342ef810e45c2168c0870d6e18e20c8c0111fce32f206dc03d24e9005e0ae8de6801f036c00b88a9002e036c007885f05a219c444f88070a96022c8a28828801f036c00b884905a216ac11b8021001e08f493f88070322022c1c641c18052200a00ece911ed624a200bc0170052206a00bc2ef038200a416885ab01b608dc010800f003a08f400b87ef06161ff493f8191071b08a46a8430b879a1c04014823706de0f147c983ff0f861f6417b8ecc85df00a411d823d06160bbc401430b81b60e741ef42ef83c22dda168c0db05de0b4435a88a885df0b4401486b510350b4606d8816851f08ec11b91dd2176056a13fc2d11656056a0e0c3df01b7021c0ad827f01b608ec11e81c107260e8c44641c181b6021c0ad85dd047608dc2e781c081b7036c201808702b608ec11b86a51655036e11d823d072609fc043815b01b60ebc40140db81b609fe043815b051e43dc2ee823b0bae190413f83d71c690a3e043815b0bba08ec11b85cf0d6e070631a8a67165506f669b8ab705dd0676008823b212105ae35b86b5155e00a44ee40db810e0e8c0ad401f880e3f32008c16b010e007c2ed85cd002218dc88d81bd09950046008819d01b505ae00880db02d6067627d852082d706f40b580110bb6175423d864105fe36fa0b5c19d0ce205ac40c889910122284274808b20f64b3441541bd8a42004409d88be833b05ac35e416f8616056a0b5c8b90021025e0b5870280230a3c22580110fca00a43ed4023888632ea00cc17702dd004614780190022008c43f8ef10ff219cc40e4023805205d40b988a10cf2212a00cc7c500521f3a008c28f0896036c2d380110a32103c00c802300d6025c32384cf09fa206443285530b5e1dfc37a81bd033a1522011c28f038200a41e880231032219404584b71055008e147844b01b610340088023109a481c0c9889518fa13cc7a384f918fd0706147844b01b610340088023003e0064404838d045a089442692071ec2064c8c7880d100201cc2798373034231fc0e084f9101d0e3622580db081a0044011801f00320e344268933240e064c8c7880f1aae20321c6c28f01b61034207881910ca423c3bf86f5074220341c6845487433ddc0ce83a0871b13dc820428f8896103400885db003e173404380d9051e14841f2884d106219c431982d3263e09bc1c643e58d6e173404385db0c6a1aec27080870bb6007c147801101b20b4c13785210b3e22fc0ad840d263e4b041f284f107ae38cc100939889e320140dd888887cb0f9487744e18bb6021c2e686b70c6a0e360438011003e03641c644cb851e0b4a234c12500d60742225c0db0b4e1464207859f034e15221c6c5db003e0a3c16a42d3871a0b4c0ad443b95de2ba420a8aea85ab0b5445d815a87cf118c36d849a86430f841e58a42862b152c2c585b10f0e1d3c183807707fd0c4626484cb08ce10ec333415b82b600a4546844a85f3477c3b5424583660f9c106415ba0ee112c1e58a8d0abe112c1228ebb02b626943388f2909e1056e0ad84df09d213bc4e389c51efe270a122c15b0fea1fcc17c8311134a09147d08938848b154c2da877b1e761abc35886930d1216dc4df824513790c4617c85b70cfe13c4966907a85f3112c4dd815b0fea1fcc18889bd05f2269469489c7062a152c2a884f11386154c3e084ff086a24e40429036862b4b342da42f982b60be429885b5073a1dec4df87631e763e7407280fb0642271a17cc15b05f224e42a985b50ef63cec8be43119376056c344835912720c4417c89a4862326ec1b78c1c85f3084418a415b8a5a13844d284691386237432a89cb0172112c89b877b1e760be40ad831107963f0435789bf0d1a07847ce83e901fa392c76c839889c311a44e188dd0caa272c974913688d32374270877b08d23d4c4d244698caa272c46e815b086a169c2d181a71d8a13c42a5846917de26f2234c655139611a422584e10f0e1ba43c087a102b6168c21a85a7034e152446e856b09ea3ed417c831118461dec79d8c2921a63e747e089be8b471954234844b09c21e1c3a788dd05f2056c21a85a7127208b469b89bd036615241888bca88d319544e588dd017226f4270877b1da63cec3d989a50b4611a449c45a3a30a257a296c9bd1206) (ReplayFast.packedGroup 6 0x3d5c3dd87a10dce10d442a89d70f6a237c27a886d211d21562c6893090a70fdc429484f87ee0fa442788538d6a0cba427c02913ba22d401483e90ef63cec193407d9e7e1b2c03e484d9f4e0ffa425cffd004918be0d983e91f3a0e641cb8057064618ba424ca230ce2289a0efc5c903bd168e1fb85a2853f0a7c4bb41ad879606b23ebc4e30fad05ee19b817a908b2af404342cfa1760b3a41ed1ad001d20de11e865f09c119b61808d4a8bfb021c2fe42aba49a0aaa1cac0f107290b5e33682d690672c2c0148a0c906338941738e1890570004413c297054a3092217c0d7085d05f611d85d10bb218540be481d80520ebc5584819942600a4588481580d20092407ccb3054a3262406c80d1be60ad4717480d853a0a94705480990122fa41578bf490130aa415a8c248eab015c0ce411182221d54664811f1a591d5608c932c822f1c7c36893048227045c12a8755022631ca217c24d05ad045e08b842e843b2024156821c901308741598d86865b05a419648079a420abc684480581561c0436348018b3e0e6a3aac8010eaa0952401cb411686161a400c75515c51eae3d58d3f25850c3618683b5074e0e7c4e947fd863a0d323fccad50116278a235c4b308d51fde67182b31b211fd6769877b0e0e1d948de852f20011fce3f98e3d1c8a0cdc6b947f38fe619346c08e63066e39ba3f9ce711cca0cdc6c147ef839208b228ac447088632ba089c1190226319a08bc1170a2910be6668121085d1fb61eb832085c700a41718b20891b169c90a4481891a1202088cdb919c6044469847a589d213b448f446f89d2137c23787a48fd71fac58e84e3123d1fae27a84df12351fa61e280290acd1e9627484df16251dfe01f84a48d1700a44f045ff830a00921adc68b0bfe0d6a37fc761094519ee33889da8ca73d5c2eace9113b50ed64e88029153d0ece1da8029076514563aa8ccd021e3422219caf1005227ea1e8c5f50c690eee17f8a02866b29144a089d306e2278a181c67b24f6281a105c3d1144d04d62fa865a81df17ac78e40cd96ee0e641f491408033006410b82fb01de13ec07d84610f6a36243348515019a17542a38d0281df00641878645042e36fa00cc20b0d6a04d400c808b0052093412883af155d00661058135066a0134338804501de159c00c8275140e280c4ff907b14d210cc3bd80e50ec63cec45e90f313c63e7446240198606082c09a804d008a03bc33883350f4a0bfc329804d008a03bc126902704a20eec2b3907b0efe1bd43be876f0ef61d8c2d086570c46128c22e90af214e0064924894280334324223894700322762329c135049a094437f4303841604d4026804501de19c419a87a50ace19643298303140d194e026804501de1fa43d285670b420bfc13a89ff20f610cc82c86528fd3280c181c30304991e962b3879f0ec63cec2ab8a07143e28447d18433261220cc4fd80e51f3a31222abc7a51eae1e7c3b1907b143a283c2d685572191159e2b38a1f09b628422b3c4ef09be283219ac135009a00fc282845a826b082c09a8505066a19cc3b08566866b14142d082370b5218c419a82870af6118c2e681908417446435e4135841608dc2d485a10bc218c406a84a3093e15ec23184650b9a14b40b7860504f201f40a581350d951f9608185b48bc319cc25245a3805231241b9894a84eb2bfc0458b2084173c0c2f09002837f09d40df864d04150ede014808b076d077e2e884630b45033606681df25551f8630384e08fbf00a40458b248fbb2fe43ee8a088bab08dc01285d5009a12723eec39f13f91f6e20987d99df6429a14ac54107a9036614a80d882b74abc0ad47cf852a29d232dc2950cb512de14a84b6830f0a540c34335866a056a1edc3db02b51f3614a904c83370a540cd47c9a17a056a31bc63702b51986330815a810f021c0ad47c7852a3df22e1c2950b851f1614a8aa085630a5415847c1852a2b222fec5fd02b51ece14a88868f570a54459478f852a40fa3b9c77302b50aae155815a88eb11d40ad41c5852a07123c6cc2f02b51e2e14a87e0851b0a5414643d5852a0f52094c29502511e1692b815a8ef30a5442c4777852a1f22148c29505211dd614a917084e30a541384349852a0d223b8c29525e1090614a82408ec30a547f9475f852a41aa39dc29525fd1c7e14a906e894b0a542524711852a4082380c2952149144e289815a8dff0a5458246fb852a46ea37cc29523c91bc614a87608daf0a5488946d5852a40ba368c2951db11b3614a901e8d8f0a547d446c5852a42e2361c2951fdd1b0614a8f628d7f0a5438846b3852a1b0a355c2950e750c6e18d815a8d3b0a5476f469b852a1de234ac2950f1d1a1614a86c08d030a5475642cd859a056a164c2c902b50936126815a84b30a5412c42c18582056a163c2c702b50b16162815a81af035c0ad42c38586056a15dc2bb02b50afe15f815a857b0af40ad4285850a056a33dc2951d35033e067815a8497092c0ad428b852a0a2a31dc2950c750b5e16b815a849f093c0ad42cf859e056a31ac2950c69032e065815a81a303440ad42838506056a318c63102b512f625e845a8cd71dbc59640d581aa056a06cc2b101b2167c05283988ccf4d0c012466580020a5c14e8be88cab0abc692425d84ba2772324ccdb055e339a1a8c64903a60ae46e98d5b239e))) (q (q (ReplayFast.packedGroup 6 0xba42488045005608dc28e853f08ae09bc41580a523a60092050c00101030a8c14b8b78805715ec2b5802b0946146c318851704964b0a015c2370a3a150431b802b0102073c28b851d04964432015c2c100020b3404382e90a06141423684410a2e1474116924101422f745eb8ba7168e17ac01584190eb21e6407740a1845a2f5c11b85170a3a00fc0c98bdb174e179c1a4835115660b1c050800117960b745c8435197ae11b42bd856b09462da4161800103d225a21a4c15d01890ba629f84528563070c4c680291291099e068896683472da45e78ba703d20cfc26940c58a2e14fc5b482b905460ab45ee8001179603141378e85168e2e440878b4717ae14fc5ed8457088e2cd20aec15d008a2acc366800117220a5c5e5826905ce2f0a0aec15d0ca6099a0aec1a3156605745ee4267a2ea0002111c4e909ea23a205ec6c9143202f44774117822e088a122c1171a0908ce5bc82a916d908361598dfc84071aac2644117855a0a5c67d401f803e002416786a5010e4e742488a7b04e237dc3288b93053a380a054c0090811007e13f8009861e02a42d386bb046603742018407010e3b5c1588461003e02944cd87751d861a043c7800923c6045c82e86d3091e14fc2c38425071e0d3406fc6b7104100263ba820321b2123c004401f810e101c06e8233003e037c3da8ed701521aec3528271250a0d4200fc08701ba007a054c6b7015106ee34c80d8815302a435d823301ba100c20380871f9a021c1588ed7014a1dd44b88ec30b861e3c2e485d10bb2011c69f81bb0a1e0d4439d41bba18209dc3418f3504cd068e5ee82b5177d02a635d823301ba100c20382f7010e188c8ba91c7096e1f1c248849709320d240dd90d7015208342af90d9048a151c01d804321be115441282e9034506ee05a81bb010e0bac3da41bb87ea02e40dd80ff0cea148433c936287eb24d453083f51679131630a87108467021c06e84070466042a1a8c35109ea13cc5994351924e13bc49a42e983760bac2ab8656846708cc04386150d6e1c4211fc75d0d3508ce04380dd080e063a101c71f0eee1f8c340820280131c7c11d86c7015608cc1748e970012151c262823e85cb192c2eb40dd880e100c06e835104d2021c2d882a51b3a021c1728c708b63101c06e835111f2021a28ac4490a2a39a21a8c26901ba100c20380870d6e04d46cf8db105ca377a175c7f50b72138c50f428b82ba473a06ec30f010e16c436a840708060a2c06e912904d21bc415c8cd7010e101c2018269051644a406e85b10daa1bc415c835105d63322378cd9d06a20bac69945b1810e101c14580dd225237bc1fbc2b919d10a2e187808715660a2c2ce867906cb1c7c1fb86fe86a3377415c8cde85d33a5c3f185cc851b0ba43e0428b810e101c137828b0d8a074a145c815010e101c2018ab304de09a42d886f105160a34890834706ca0d422d8c08708062acc38f85b107ee1d8425185a1107116c60438237080609442d883452242447c2cf87008b63100c2d88815156609bc35b897f1cc2100c2038351010d205635b808708062acc368800b0dae205438f897f0c8a1d7427b842d094620e67308f90902b021c2038403156609bc13488150b4216744bf849f0bf6013421687c512fe11642a3836b0d8a39841a8c35119d1205638f81dd09421d8430a897f038a0ba435180af07aa257429f80c48feb16e447747b59b560a746c8473b9b220ad46f346dd8a8214fc28e88148cf734841518e368ca70a745df463b8c7633fc15c8e388c770a941518d248baf349c1598e148bab2e241598bf48b6b18542fa863a890f1c7c39d84870515134e06889d28987070c5564473819211cc15682a9052e36148558cd888e73684151829d19b642ac6c343f7838a002c97c428d851a1bc40c7409783ae025c86143bd87f2391a1b3c3c707fe1d243a68f3b1eae42cc7954327814a2af2104c10d1dad03de22f84d3079203c43fa81f5247e14e425540d181ee00a4068877b0baa00a433889de81a3034401492e7134d03de01489df00521ad44ee40d1805203444e78209127603dc4ee8553064e29bc2da432789d213d427784df13ae237c4ea8f7f13b108260148209204e237a104c02901a2273c07b89dd09ea2f945f787b10a4e16242c685510f7627644eb89d50dce1e847da40f780521ad44ef40d1805208247ce81e101ee034446f867b036616a400783f7064e08b41e58367077a13b427986b513ae275494285d70eba1b7434143bda6524ce42618c3f0a910d9e4ec864516050c9e0d9867b06d6096c01482091fa227747ce80e501a2237c183800f0a4e0f2c4ec82f3105a194c3954209805203dc1fb80d111be214c4ee81b30cf608b462d822100520c9c29387bd13b23d5c7ef88b513a903de1fb8f1f076a00a41de81b30cf6083407280d111be0c1c19387bb0e520bcc12d836a81a319ec0d9800f00520fdc23983b507821a4c1b380f71e860824106858301ca03ec17f839f13b2191406888391c96275c09d832f0c6212821b3c02908e619ec0d982190422277449d855300520c9c3de8f57116a440c748836713aa275c94589da88e700a433d8f9d1e3e39ec07d813913ba276432283cb08e519ee01483e910a627741fb83270f7a3d5c3da89d909be41ec33d86bc8f6b00a41f4884f13aa214c4ee83270f7a) (ReplayFast.packedGroup 6 0x42bd856b0946285c0138511029e258423d86bd0ce60ac40ca91cf17ae11dc5b4402780aa2e0c5c48471170900160028c3904de2d4c28b802b1e0630dc0008447161a00a45074005800a09bc000851700563c0c013803100a606e45da8447005e2c343a9826906e61c649d2876680a709bc99b80010a2e0ac2018c26f059217d4352865b16c1009e1378b5d04de001499b80010a2e2ee40dc86a51341001636282c8800303740138005000209a4164857f0a821a541b4803102ba4d2c1f583cf17a500c600082c9028607ca002c0010592145c0158f030af615ac002849d273d001606e800500020b240a781f2800b03740008005004e0b240d186730fb9009e00080050592009c018807500a603743e38673034500c6000826f059208dc2bf857d008a42ac13482410dba0294018402780020b2411b857d004e01140a180d9080207ca013c001059217d4034869b0a2e00ac781857b0ad612740a7802680d3000416480690016071403ac0010a2e15fc2be839b0d4a3982034c001059215fc2be853f0df609a4303805300630d1c1cd4005800209bc28b851d009200140188143004e0b22018c47b032500160028000804f03740f94005846e0b24134853f0a8215cc1378049000a01a40188027080500c62bf857b006101a613482c90a7e014c36b8606800b150416486f9068a09a41b480490bea00ac2bf857d0af6145c29f856b174a0e6c74280530c0e1a6c4e0800903e6053c12140018a2e14740028069000100c605986dc800300141a380c100620b1c3af85c9054a25c400040318a3a146c002832b0a8201d4018800104d21b0c1b540758182145c0158f030af615ac251857f0afa001473085f90a361adc35a817d05c217ac110851d06560df411b82bb00020e64174860d06ba01d4123862b09721e543cb8f010eae4cbc001809f013a3a545b184b51709091e0158247082a09c2170cbb5067e30da138c029135e3ca450842478a2e00ac781824713fe3c245874247882a13945c18bb503d2281a0bec0d1154e2aa42728aae8183001428b8c3b018239841a380c517760cfc35b82e109a503163c582c68183145c28e806980920d140cc4005818230cc61d851700563c0c625857b0ad601a42518541000a00041348369180a0d4c06282e124c22792062c6c5057500166198c3b1712145c0158f03189615ec2b584a30afe15f429f827d00620e0c1cd808708760fe46208bdd000a02b402a84c7189e2bd426d8afa818309a406080490a2e14741a58198818309bc2bd856b0a2e00ac7818069094615fc2be933701820aec000839b018a2e0c5bf8b6716fa200c1c181b914d50316034857b0ad6145c0158f03094603042bf857d05760e6c99b854106d203140be8bb516ae06e461b417d85760004043851700563c0c23b824b02fa291459740c5810e4cdc062824b04cd05f661b8b531872111c12340c58ad64cdc2a083690af6145c0158f0309461f4c0628477186d0316062837104e205f45be4271866e0d4c5d6417d8a2e00ac7818c2d16a230c423b84471325031628b802b1e0603140be8177066e12fc616417d8a2e00ac7818bb517722d1423b844715b1031628b802b1e062e0c5b38177097d030699b854106d215fc2be857b0ad603140be827106a6030415c8b670372200a060c51700563c0c49e8973097e03045c1427185722dfa0bec2b916f9031615c8b7080d303141638045046e15fc2be851d0a7e15041cd8269014a0094137824100d1031616386c5018a000428b802b1e0609bc99b817d189630ec5dd8c3318ae2d7c22381b9070625f20bec2a5058d03161638045046e09a405286c704de1b72040c1c315dd01d629f83f4805700ac28b905b046e15ec28e8075018a020431883fb010618da040c53f08b200ac28b905b0af615ac137835101022acc35284a0818b14fc03a84590056145c82d85fb046e15ec28d856b018a09bc1a8826b01022acc0be84a109c209c430340c5805617ec28d851704961a0a03ac5170056416c281850508a2122c2a084070696073c0628087045a2f3c5a38b6900ea2e9a062c02b0a2e416c24585030a0a122407780dd045a0312203c02b0a3a33040158761010e145c82d85030a0a11442458541039e08b40d14403801207ca040c517000220ac397808086a314fc28291ee848f2dfc1238c3681df03bc5c482af16f103be15682b9184900ae077834b0a7e00ac22b4031854a0a8c5c4402b81de092c018835104de17e4015869b18510d46018835104de309441582b908062de21a8c24b01dd091e2f58477106a091a018c0ef05ee00c40008351080e209c1254407852e0b321a8c0ef0062000417b8081049500c61a880ef006217e4015853f0806101c5c48053058609ac34d8606880f03bc157824a880700ac07043f58c0e45ca0a0c14114490b865c481e9177505060148b2281df0d443bf808706a200fc0a080ef046e14742fc9283012a474c049826b0d4a1ad401282d3045a02ac17043518a7e115a174c57f0afa146c28e839907360fa419541418a7e0502077c53f01de0506137845681df00ac29f80ef010e115c0498ed681df14fc22b90ab005614fc22981411dae093c04a92830d6a08b45ee8bcb0c9a2f6a015c02b05d213dc2bd853f0ad603bc251845704de0204135800100a60d26322860681df)) (q (ReplayFast.packedGroup 6 0x1a9413f86b7013d03a635b802101d207cc07486b50d6e0084167827f092229ec0688aaf09ea2402074c6b50d6e008407482cf04fe124453d80d1155e13bc26f8b4d154e2aac0958ea681d300840b5812d02863f3435b8021092203a43da416b8d6e00840858137029e03a48924101867e0cf46b382a51abd03a60b580d109de137c95d8aa6813f07cc010c0e9013e008431882d504fe06440ef80cf01aa021c35a86731506003c2118637020209b40d78ffc83bf19cc0c880e50c6209fc01082f705aa035405a80870d6a08b436980d11202099c38d8aae832318c404f802105aa0354043819103be19cc25480d112020ed41338b37108d077e0c886310d4203a404f82d501aa021c2d086730cbe08841948f31059205a41128f950c8a1fb46ef41918c621a84074809f00420b5406b80d5010e16840c8823d0cbe0bd433983290592077a0c8c34d0d42035c06a80870b42003c17a819103bf1ad411581cc8323021c97e84a9007903a6339809f004218c416a80e901aa021c35a822b0da6034448083b514662cec55740e9801e027c010863105aa035c06780d5010e16842d485cd0d6a00f407481fd045a108c254832904421a840ef835f0f263e546b4819104ae091a074c0870d6a1b4c01e409f8ce61a64010863104fe0bdc16a80d5016a021c2d0809f0a3a078c1cc8f95077203a431882d5013e078c34c80870732003c06b801510020c8c1f982430b42008431882d5013e078c34c851d01aa021c5e28d691f2a0adc01e8645048f091c0668d7e84871a6404f81e307320ee431882d50b4214747ca802101aa09fc04382430d6a08b2121c2f7016a03a61b486d309a603444808a331556090c0eb80e8813f008431882d501aa021c04f867104c2089436984d304ce03444808a331e722ab2130c63105aa003c31b80212536027c34c9363010e0fca066c343067e382204fc69903c20332010c63105aa008433980d70ce20662010c6b5004100f626980d101162aba010c16300421474236863105aa0354067801502ca2ddc04f85a903be0584043803d0fde09dc302852c807b05940b180210a3a16a40ef8b770c620b54067808721ae0fb401e82610a59027e043822b02020fc42ef83211b4e36346ee8d2f0c1a027c150428d800217d4238828d06c900168cd8004825f180c09784bb05a90d4e0148a10865f1c7c808432788822fda18bc02914150c460f9840103e610243e083f485df00a447842358d6a23c2106c6c5041a0bbc16741a383460aa41568cee841b1a9402186c522ea4e7425b8711041a2e343328497093218441f380a302c600943328b8d0f2609ea118c21705a103fe04380ff062106e61978231062d05ee0dc8353046a1bb439c817b00520dda12cc04504b217241938472899308ac06144bf8baa0ad415c8b6c89070ebc513440f88c6103a23dc00b08f511ae241846a896316841b2449d84520064116448f84521b4a18bc317141100f62f1803d04ed06be32f81af0651006e00d871f090e1a040f1858688f71f9c55e44718c2a18d2225c67b05720a9467e4023804632e473984471ced008e0118cb7089239d2011c445004510ee62e8c591851106e15c8d0e88330ab46374415855e0ae463344079c4a0a8c68442d1801210541688407014a211430d8dbe882b101c1689175080e0b440528087108a186c1578dee85a3002404380c905a2101c2488b4d082a0a5c6d586511b5910560048087080e10541358d99083204a4696441980120b9c6d04415810e00240648279083636fa203c009010e101c204c409055a0a8c6d04409a72e336a203c087001210045b583f5043a25fc04386a90f8110065b482ad17950fd61fa8dbd055a339a1fac2b90c910d161a29268848b416c7eb8f02822f045c12243eb85a20a4404386c50cbe0d1c35292cb0ec234fa148c009010e0a441e7c2cf05ae0bbe30a86a50e210a461489175003d0a460048643010e0a441f58ed685230024043829104fe2e0440480a505de0e441c783cf15790fae09e9288879f186c1e742ef80120a44177827e879f00246b481be85230a44071801e8523021c1e78291003d0f3e3528405010e4c1c38842918b0a15e42bf8571071e0a421cac5210c0215da076c5a701d90a9e64d82a718d50dc62a98f6c86d3005486e86ca866f035416b43138d6e27f20edc9af166a282c2b381e1105d07660ed81d9164d076e0ed89ac8317062c2ff42eb811e4342174c16322190b860d3925a806b00d42f584771dd90b267ce87d48517050c225424785d600a43f542439556138c4804241815e3b42119c237047609fa106c4912739068e1068d0882fb05f447a8671124105f6472817d123e022c62288f283270f841ca417d8d6a24820aec03f0df90506174822081bb1a8434f40d989d6049c37387811f4903062c5875081670434201407584660ab41598be880d31d942584055903600a445440538ef62152018c8d911a200a435b88d4805f1a9418940278356073c18e87fd04d62e6a002c07f0049000628b8001038609bc0138005028607cc1634005804e001428b802b1e0615ec29f856b0062126c2de8053005e448c47e8bd880a7009c36282c6806311ec01385170a3a051c920802f804e0b1c0228005000211ec28b82b11d860a2a013c0010a2e009c35a8140804f00ac28b8f03000a) (ReplayFast.packedGroup 6 0x91e00489911646309c58f41f588b600720f7c00913ee00a45764095812a00720f1c3c901e2137c88481f50c7e48fc29c85630955064e0c9856500d1036e0eb858f221207bc2998539213616ba034c0f10326208c43785610e0e14dc034404f81b6013a0edc1e107d23d2a097c3a901a1042e125827a81d300240748a0282073814097406381ca004200ec10b003a102c33981e2803b078c35a81e3003a19c4133401d801200740858029048e0a0426980631e3e069c4f2836f038e20ec473401d8012042c01482470502134c0f1869900c6250c0818375003a26bc78f89e50d120f1c1b38359060e13a40ed401d8216091c0f18029003a19c450742818012042c014828b12860a444d782812572091a148c1e30d6a042c01480631e3e279412386790512283a145c009021600a440581e300c619fc507828b1e3e2d6c4f283b90d120a04123854b0b161e2426b8b348517078c33f86b504cd09c6035907484cf0024085802904e2283a130c00907d908c61ff8ab718bd08b60bb83751099018e1408009021600a40318271141e19c40f140638012042c014826113e6091c0318211166a149c0e38231045a27945f2836f0b16034433c8a0e845b0024085802910163cdc41684d300ee283a031c009021600a413089f305fe091c4a1822d178e27947ce80fb00c5098608582610052099c5094261850200240858029128608a4116810b048e09842a98029073e284c14589e5189a16342898a0a8517042c014824700c61e145058fc510a90a0608580290d6a284a133c0090d26099c10a821f135e0efc59a4267821600a412382610cfe305c507426182160df4205401f8a7e15ec5ec8c3f003e308a085c00916221ad4004810b135e091c4ff86bd1f7a2ba434c8009048e042c4d789ff1f7a2ba42c7889320361fc44c3877b0b663a4426783c5074606bc586846106fe0db46c4859e84af0f2c18a424780120d4c58742438fe247fa031c0290462284403182430ef5018e0148a11032200a4031907b141e19e42054063a0f6283c28b85b30fca284c2c482810d32018a121c0291e76350c7d180e51f3a27ca11ed1ed03561e6a118c0091065089e004822c84371a64400403b807600fc16b421380121f7c504410b8012042a0f1c0091031077e05882d2838f0c1c1e583ff18be1d342ac8866838706ac0d2832a83770024500808b097106be004926d09d213bc18b419180121fa207fc1fd20ad02b61e78009015a2f2416940ef801208ac20440ad80121af400480ff0e3e02b45b286c50cf209442fc828f0d4a1a8407784a30b0e121c21681e10b3e1bcc130831081ff002435386bc81bf090c20d8d0c817b00243ee40ad8d8a1d8405680bd0b3a0d9205ec6c50ec202b4258847b094902b616986a50f55021e67a82b91c41007e05684c68013064435d80ff003e002412b83930d6e25fc04340a9899a142a043c009017a1aec00f80df1516021c18780ff0b8e095c1c980a90d6609e40a587c48013007c05e8009059645d418782d1028a06fa004c1af003e02f4043800905a205140dd875f0eba06fa0ddc1910d7603fc1c98347003d06be35d80ff07d606ea00fc6bb0012007a05ccb6705662eaa00fc191003e1a9407f81af0172007c34c8a87017a132c16b867f24820a441a6401f85a202f400f82d7028a021c404827f035e02e405280ff145202f4265808705223e44502834d0d7e126c7b2801b2481007e04384c5003d06be11880bc8173064407f80b905a202f4265808705223e4450281af09520b5c0ca852b1eb21b0205cc0bd099602e40e181c7134e28c4489894e838f02f426592b912c6425449d41c38386021a05cc0870172070e35b823c817b1aec0e186b701fe02f40e3819105220e4a0e3c4c5010d070e05e800904fe0b5c05280870b8609ea0ddc191072502f60c880bd0d7603fa05ec087017a2acc1c981bb0b8e1a120ddc0bd008a08dc04386bb0ebe172c5598779072606ec19580b9047902f635d80ff04ae0e4c133861d010e1adc06f800907a2094c11b85c7017a0b4411380a90d660e540e38278817b0b44043821b042603fc12b90f107262014168821b01fe095c1c980df0b8e094410990f10d6e002411b80870bb6078c359827915be04d432287c50cf2077c75384cf038602f40458e910f021e8417d919f143502f63d980bd19ee343468983571219078e168821b015203fc12b839301be094c04386b708e102a600482470151077e004808703c6077a133c0090152095c07f8393010e0e5c0f286d1038a091a130c4a314fa1bcc305822684af0d1c06f4247810e085c42d8243855e349a10bc2b9055a397206fc0090d6e037c10b8483010d085e06f821703861adc043824300ee2ca2121c243010d037e10b80de84871f9c1e84217810e1adc11e80b9042d08f62418ac4842f085c3428086842f021c0c880ff1f221f32106c415194d07ce0f982b9100d07ce72a82ad1a41078e15c82ad1c91077e68282af1a2d03fe35b81df0172289c35b80fe83bf1adc16880ff144e27bc18992331f7e26e43de821704263d5c4788e8d129906be10684a883231014168416b8ce6027a085cb0f011627fa080c229021503a6014808b1639027e04f86a505a9027e35b8021013e1a64186409f8d4a008404f827f01d2003c2d08671051620340ca8100813f)))) (q (q (q (ReplayFast.packedGroup 6 0xffc3b580111266286c27680d109a606e41ba8f1f129a14dc13881d08163004479d87f11f8202c2068c0111266286c33c8a250cee034210ac321060e00441a7881f0f6225343dd81a7098a1b9c49980e5143613b423440b18a6e3c7c4fe40638b560c3a008c321002202c44f780630a6e084410a802f144e149c29c87b117de2f9427a87bb0aa216242c686e70f4208e2031c0b113de0044031821f061200ba031c0b103da27bc513822b1e46018a0eac21f005d02c600881d5005e084429b821f144e02c40edc3d30039075619081d50a72076c2938a2683b7075429c80110642085436c853683ab00440588321061e00742798307042a14dc1e6810d0aae06ac0738f5317a21e7c0358659039e16ec00f8bf70a92331439885c481630c84058853700220754017822b0db21ab429c41d5816214dc00881ab0642015410f8a2703aa289492991b7143603dc29c41d58022087c51380b10a6e3ca419040b1802208545138211005e06ac19083cb0a4e14e421a8fdf236e15dc0588a2503b63a444fe877b1e764e22058c4d3002208545138211005e0c8428b82571449018e3bd8e9110aa22d45128a1b075a0072008c01113de253419082ff103e0c82008c063016200444a68219005e0c8417e832107963e7407281e107d206cc79a84d306ea0ffc62f87490d1a1c9437b8398816300444a68229044e3e7407d853901ca106c5134011861e27f44a6832100aa0f0417f80111f8214dc05e81b90f7608640d986e70e521e840178677049619b429c80b1003a3f7c8db9089234a1474753808d0c6502c627980731e9e195c09380e50c4602d416a85bb016219a2031c53700232534190801113fa3c2c38587bf1f81004619083c903da0894114894d00aa0bfc2e9837509a60c7441f87f103261dac29c85011fc600742aa8679144a00447e587070e161ca43df86af0ab21a3423a83ef04a2200413e87c500c60bc2008c7f10ed60c7433b81ed03aa156c2b28f810f7a1c2495980e5002211d43e284bb09e2160454c45d3983a0c82268d0b71bb1130e2a48fdf0c2d0f461e884d1077d0c4618884d302ea130a168c9a900520b422e8c029126d172e13f82d70d5606fa2e3c673061d13260f084c8856b171c224844319220ad465f45c78b8e0ad470945c7998e111473e45c588b6007463c8449088631da011c02303e9170e5c282b30615001604480048b73162c80b446b9c9a111c72940a7814e11aa1d5c4850755063e0a7818e8acf115c00e446f88de12e426a83e787ce00a450f4513a2ea05aa197c6d5065d055e16b85f1037904460ab8111005d14462e9802e82a3054408a802e89d7069c167c6cb0ccd040609f8133029a05240b781010fee1c7c3348190848b18f412242919a5e043c66f4235888e007203ac2cf22da01d43e041bd85ae475c167417d80d6469400e40d1a11229cc00e4061886a0072017c02f02f900c61ba80d0805f00a411a829102fa00a447780310a221fc40f18f290ef623ac47a8855116a23a4017801c806305f401485130062034479b88e111de19e487a88f48063144c0f0869902fa00a447787c30062069c0de88e11f3a0fa41b5839900c246ac41683cb0ace399a0dec17d0d120f1c1b7817d005213ac3d640318a2605f401488ef0062089c2a98f1f11c213ac0de451382fa144c2dc839d01a116e6289817d005223bc33c88f50d260f043148e908acf01dc47a441b89be1712205c567083613d42054265850a0a0c13245158a2a39aa1f6c3ed005226ca1d4c94500520ea22d9c1930a6d0a9e225863b088611241538cbe801300243ef45b180122d2a080c0090201132600484c8893b002424e403d801200f20ecc00903b10b8600482e08b3b00248a8448f8012123a171c00905c5108e004842282fb00240be4055801201522c2c0090ff1134e00484d28afb002440e457380121fba13ac00904e910ce004843287cb00241f2456b801226da1ddc00907750ede00483b68acf00243d2446f801211ba1dac00907690c0e00483028ac700243f5420b8012082a19ac00906690e8e00483a28abf002440b44b9801212e22abc009178906b600481ac8a8f0024624454180122f5229cc009173114de0048a528a43002454d451b80123152289c00911c5144600488da8a17002444544eb8012249226bc0091189132e0048868837300240dc431980120c62262c009227512ee004916a896f00245b2422b801208aa258c009115512ae00488a6893300244144229801208a2112c009044912460048ad689070024430447b80122172239c009159d106e0048b168817002448c44058012280a1f9c00915550fc6004898a87db002452643eb80122b421f3c00916390f8e0048b2087a3002458f43cf80122c921e2c00916450efe0048b18875300244c44395801226421c9c009131d0dde004896e86db00244f8436980122b1a1b3c00915d50d7e004897a86b3002443b43578012281a1a9c00913c50d360048a00865700244a043218012282218bc00915610c4e0048aae862300244b3430f80121af2186c00907e10bee00489ac85df002452842d1801228fa165c00914850b260048a32856f00244a842a580120fca150c00915e50a4600482ef02f90a2e13586068057145c0158f0284b3030c12c83f4850300241f1426780124032048c0910039) (ReplayFast.packedGroup 6 0x1a40a6826f074101a635384030e3e013c00a8069012e09a436280a91a46021c12a82b91cda35f4628833f02f6121c8198d1081531a9c00a804f0806025c362826900d21c7c09d814f016216942a184b706ca1d8405440b18d4e1c7c243903301620ae46458d5b1b8e374c6ce833b02f502c61fb8ce6812f063c1d04069800212fa027c6450d4e169c20180690f9e025c02784fb0162186c1ea8001047e12fa058c403009e053427f801d029e04ec27d8069012e1f3c38f85a70d4e133429f87c107aa1724338842707ee2bda027c40300d2025c00a80b1026e04cc742832f07420de402782b91bcd02c638f8668812f1c7c0968147040501a6201801500d2050c0a386a5002d01a62018069029e1a949cc4069802a1a942254015802a007403484f3005d01a604b80150d6a01a204bc015099e1a9414380970da202c405b82e5175d02de00e84cf028604fc09680d325260ad40c885f7075502c626786a5012e0054353806d093e103c4b84097899e1a9400a801d02d609bc04b814302120054036409782d60074153806d9e0619fc3b0401b8d6a08a200ac6a500da006c0b584030126133c22d8761016e1a9c143801507f648942b78a7f08c6173c1a384370736431404b401580da006c0b584030126133c22d876102ba02dc3538143025a3b247538737012e005418f821a803701b4201835100da133c353871f03ba10842018093016202dc00d87c1050e07c2058c5a50b4e12dc05840b7846e08ec0b540b1825e02c41d783f309be0c4a058c40509be0d5a04bc30309be07bc1d3839f080901b604b86b900da025e35a8fe308dd020e20682ad0ca901c610684150831015602a82ad05723942036c02f081613b40148223097101a600e81af09ce12e2031c0e1019101760a1801680b3038406140559a0e0abc68e404f9a3631b468f801188b608d2003c0110052001c1e782130a6e076c0088029000e0f3c1098537087e00440148007079e084c29b901b072a013c24881ab03ae14c42a5886f00c60f12027c0110052001c10990950a6d001e008802900ba0efc0278539000e1c3c0174007809e14e43228011005201741df84d5000e14246f48193043214da027c00709fa10d4008802900ba0efc0278ea5202215b48c48459026243fc36f802e809f001c27e805d00aa013c3d48ea30ada15ec2c0858308ce19047ef8f2100b21bbc3ce8679082216dc01281b9054a059c1cb404f802200a400384fd086a01741df85a500aa1bbc8d285170b2e18f40278131005e304429b80fd0c59017600385a500aa1664281870d00d214dc02e92851d4e07ec0ff84c30a3a18cc21087a280bb017401780070a06166429c84e3060203ac32293091a92020c3cf810521ba292432b40698022075c03680690a7101b60f680070a061c3402e86ad0449017600385030e1a05f429c92851d4e04c48754007802200a402a805d0a7202c40fb85010a6e025c15080070b3211848a1839507c2430c036870b078a1efc420817080db05d42c990c3017e1c0c05a866a800f017429c80b103ee14dc00e801100520efc05d839501a2430c381876f000e41541e2400780ba14e405881f70a6e004401480bb072a034486187050dea1c0c3ad801d0aaa067c1df850b03ae12c425584d912a61584348868f0d0e105c3998679062e16fc0b98f27066602fc038806d02be02dc00340d180ba14e405881f707c214da05dc05d0a7202c428080110fa200a41df851b043e00742738de9043e1d742138de0812f017429c80b103ee14dc280801d002200a41be83d901760efc2738097072a1f4428d830d1ce639e43ae8426812f00a41df83d90d26025c1d283c50cf20c5a05dc05d0a7202c40fb85370d260044014914309b20e52058c02f003a02c400880291e763f0415087b109221fc429b81b307d23f440f08f371f3a0e542be80e51e9e1b943b78325066223b41558675078902c60178301003a13cc02e8539002200a4371879f0cae188c05880bb024e01ac03989b5072902ee01480b5017635dc1df40b1802200a429b8c1104860efc05a8d7680bb00742d280110052129c26d80b1078a145c068802f01d6137498487650dc61eec3d884910fae01cc1ca805d047a14dc1dc853c81a30044014817d077e29e429a876505421eec3d88491269a39ec1ca82df0a6d02c625380110052147c058802f01a205f41df83d109961e34123417da23216ca068c0b1005e147c253864509b60044014831702f24dec1df8507228606546bf40b18a9a00442c984db005203ac26e93090eca1dac3dd87b11f82124415088ed0a4a0e540b68179004e0c5a031d1b70a710046008832100c602c401780d113de05f429b8f1f05fe19144fe8dbf073e05ba0bec063032614e2068c32100c614e45ef87bf0e9e1ef438480b1005e0bfc39e8d370a6e409c4a640b180c614e400883210db214dc05889ef078e1d2c885894d0dc6069c0e8806b0fad02c6031853906421b6429b84e300223c7c4fe8fa30f761d9432284dd2382149c6f4801d1436140c5134063861e0c8417f8063005e00440fb85010a6e1c343f88a1b0f3e3f8c058801d09ce36e2058cfe302de0074273919e80c7018c51380b113de0c2410a8536816300444998a1b09da02c437180d1035606cc4a6853720ea0a640be40d186420f2c18380b10e92)) (q (ReplayFast.packedGroup 6 0xde01b80788003001c3388049007e21cc0148049007e00041648179016e17bc1774001800e02dc024803f0cf221cc01482ef1d221df43b7877b1e76152c2c78001002a3f0423a82ca80930124298853307c2301a024cc0d016e00f40038671071200a418983e302f2107a01fc0b70052001c00a8281000206cc01e83b707d2078434c8399050a0cc4296403d8ce6001a010c6250f21006600e8509005d0026813802e800b023c0174001816e021c05687b10f761ca437387650f6e1dbc1ee86890002001401481bb003a002433c8a7304e9002601481bb003a022c01e800710a219c41f14005815a021c014868907ba1ec43db87bb0eca1b9c39487a1000200740458019005e0e8c18084dd0cae03a431184610042001401f81a7039e012405a824b002a002205ac3b719e602ea01fc02f0f761b9c3dc86f500520e4c0d08f7700e607a40934005805e00a4140803f04de09ac002822715be411c2e68266800b01ac0028fe905a5001603f81a700d6022c014828104fa0bc407284eb0a324aa4130838526be295414180050625008604380ad00521ec43dc86f50d120f743db87bb0eca1b9c39487a10002007400c802f07460c0432b8623050202d4201802105aa09f417882ed01ca096c13b806b0172069c044807f04ce14642b98261070a0a0c42540b9805e022c0148393044e06847bb854f0bfa05b421283e280430af4010830e816b09fc13e82ed04b609ca00cc019000e0054318816f066d00063b7875b0052022c000902701260e4c05a81bb075a141425e8274816b3f8c1f3809308da165426a904f08be10c423e845702de104c7578479016a188c1ef803b05ad00063b78029005e0c0400081bb08161c3c88b80e9000e01ac78b931f08262d64338867304ea05e401e4001805e0c04014808b01720f9c2b180eb0b822edc2b48123095a188c13e80b508ba0b54169824b00020edc05dd181000d02e6045802909ee1e8c9a08413083a0e4c2278274815b021c056856b0f621ef47ab80b910aa0f9205cc0290ad61ec43de8f570f060adc442802f0b1e16b400e849908da494c74882e2815b4254043c029016e151c2c2808705a211cc029c7f100a5021e01485470b0a0b4404383eb015a001c00a87851d4e00bc07284f50f5d02de35a8006815b02b4168801d000e0f4c35a8546815b00a400386b50b090286281801c810f137c07880da80e301c46df4083822601f60aa802e80eb0b4c0ce815080e3323408d8ce880d30334034833d1ac901a60668d7880ab010433885f714c900ee338905a802b01a400a86a5007601540cd8069002a1a9401d85e080db101c156829719f901a635a806d00d2015403885131dad01c6038869900d2015400a86a7101209fc5c080750c3e13242c3407580d2005413f8b81101201c4353869907a901c60348015030e01b4034805501c605ac76b406d80d20054353807505ad01a60348055005e0054182808305a6191c351807d00e201b408980b1080e021c10084e3023a0e6408b81ef070233e2036c07d00d2005404182d30d46028451e806d090210242dd849d03f21b140e7407180fa01a400a808305a61a8c03680a100aa00bc1828237150a021c27c80710846069c07f804901da123421e4087822607ec058407d81060054034806d00aa00bc18280ef00fa13e40588407044a13cc356801c80fb03bc03e802f020e044a041c06d00d2015401780150d4e02b40438d7701060fd408984a1093e365c34e8a05068e1d82043c0ad00aa00bc0348015016e16ec04340b78ee2044a058cc83032e047466d40ad80da01a400a80ac810f1dc40a84071844e1022036c07100da01a400a9129147a028435385f526661b6c30986a30d36015405881e1016e14344c08303040a021a05bc06d00d20054894807d00e102c60368069002a44a402a80ef00fb16ec204407180da01a400a9129147a028435385f526661b6c02a802f02264e540fd86b501dd01b60348055005e0054169807100fa1b5403681f3023a0484687406d80d2005403680838b760fd2036c05500d901f60348055005e005408981150b7601b698f86730ec1016622d801d00b201b42358ca280db110c2248ca080b3116c02c801c80ab1a9402a405d83f201f202cce53194a11147274055802a017402a809300b213fc036821701bd01b61698ebf04f1016616981bf0daa055202ac01500ba0b5c0368059003a3c1402a80830886111c0f9814b00e101b602e801505a60b5c11980b10c3e01b452780ac80db11fc03687610b9e024c79040b1802a0b5c35384a30de601b202ec06900b2051400a85ca80b3005435280c90d4a0174058801500b102c6339805d002a034c35284a5018502be1548d8e8153364c1548dba812f36441548db880bb00541fa80150d4e017420484010f81021e04584d7022d017600a8b6a809f0a44643401588061a940278015010e017422540878d4a013c0a3814f273101f60fd81fd0a31013e00a8403009e050c0a391750e76013c034c6730f15013e3538069009e0a34894404f8d4e1f3c034807d0e3e0714057800b0c2a100c0278015010e053c51583d512ba19cc679812f233202e418c8310810f071405787cf0e3e1a9c18585c305662e1c3e0407d8c2a3a14201823b029a05241378093011e16f408085a9052a01f2034c403002a) (ReplayFast.packedGroup 6 0xce02a80170f6a36446d582d519c617cc6ba87130e2a1bac370803308da000414f4033802e364401980551b5602743da842b020e012c020851f1ab232241a181e9260601cc0c0401780aa36ac0228063002a005c151826f19c6004424b91ca80c701141378045058e338c64480bd1a6200441228de90c8a0c3c2608115007500466f28c8900223782022cdb9008a026c03182cd183d026e6dc80551b5609ac16c8d9a80ab029404d87f700aa0afc6dc8d9102221f241be8ce301861c4c3a18dcf067a0ff400083b0818700cc0548ef6817b0394087815280ab026c6c88dcf067a02f40528054817b029404d87f71b22373c19e8de719c64cec38987431bd245641be83b28137026c15d82c3183d026e04d80a5814a36e402282c5183502be000834c81530cf46e740a5933637a202acd310222015415d809b802a0e344bf8de680ab338c04d80011b221fdc01982bf1bce1c8c2f6810f0492322438a86e1018e11b41aa8055000d025e00084d280c7065c017404580c6011405280970812125c0fa809302520a5c6d581191a55025e8ba87710221018e04b80a900c60fd2054c0af012d01160548045012f4e7c06140458152025c1fa825901fe0114129842a812f02a404b8015024617d4204804508560a5c6d484431b59025e00a8097055e0a5c6f381231b5502a605482af052e0ab46f38dab22ea338a054c0a9014b0fd406480a50da202f207fc2af0e8902a605480af8bea046c08b82971b6102a610e80c3092e02a422180ae81ef36ac1c18dc4817b37a46df864f1bdd02ee6318c83005e047c64440b1816200ba05cc0a522c102d600081ac815b018407180fe80bf017c0da40818202015400e4029814216f200fc5b702f5006605b830f0ce2007c0c38019010202e4056401f816e10cc00f88b50ef63cec0c380290a76135c35840ad816e10cc00f84ef00320dc40bb803d0769007e05b8433003e07bc26f80ba803f061c01484d700c203dc05680bd030e0bfc05b8433003e02dc0c38175016a06cc2d48548803f15ec00f84c709ea03ea07bc0bd030e0bfc05b80190866154c0cf81e3079207bc7b383ff00c20dd41da867902021f6c04040bd899e02ee05b843300323a2c3c3874f0ef63cec0c382ff00520f2c3578bb307fe02e61ba80f680430bfc1e586af0d1e45f432c86570d0e1794010408b802a03547d8404981b6152200cc0bb01720064085808b0b560db40ba80b5009219f40b685ef0179042e000836d0b5605d405a804902ba3faa024c049017b05cc0404049800e061c03580bd003216ac27a854b0b1616bc3c386e9060e049407285ef02da330c0ae85a90112012402d87930ce622da024c0190356012428c83b9062a03de33983b4817b16ac05e80b4810327e40148080817b05d40c340bb816e10ca03ec1430215006600c800106da05d405a8005017a10cc0a1815502e227e40c280bb1fd604fc05680f703de062c748807d0ef60394754418b899e41ec3be876f14e6038a0c2c01900020db40ba80b5086600140c2814f03de078c056813f1fd50616003811303be04520b8c155000a02f40b8824d02860064000836d02ea02d421980490cfa3fac0c2813f015a062c05d818f03c607ba0c7c14f0a2201f20c5c005003200041b68175016a3fac09f80ad0cfa06140aa80bd02e209340a181ab0866012407b81ef061a0dac12f802501ea01f41e980e282ab001405e817102860064000836d02ea02d4219804901aa032c56181eb05fe05544fc818b1fd6097c0958145106234ea0aac0bd01aa05c4126824f0a3e2994000836d05fe001405e8143003205d405a815500b1062e0c5867c82e302f40a1800504f505560a28fea829b03540174019800a07540aa80bb02e200640a681ef1fd602d482b9323015905c60aa80bb03aa00142de85711fd607440c7817105c2139c268418f83aa00642de859b000d05560ea81550e19061e000836c81e703cc167417d8bee04120bdc0df0a9105e604a81d082eb10cc0148173051227e20b9c671000d05c61308fec82df018400e410d821a2a8a084c10d0211057e086850c82bb04341154159821a089a017c159005d054e0a9802e81d303a401740e381c600ba049c093005d0246048802e81ab035401741558a0e00ba0a7c4fb005d0536280802e827304e40174145828a00ba0a5c14f005d04ae095802e828f051c0174137826e00ba0a4c14b005d050e0b7802e81f303e401740fb81f600ba079c0f3005d032e065802e827b04f4017407b80f600ba09fc211005d0216042802e81eb03d4017413b870a099209ac51503e904ce2a18616806f0d0401b41318a420972097c54b0b71037632e80dc825b0784317412782264a42091c5b5058504762d8859c823700542384117802a04d208ac11307f502f600a80bc8227005431841098882143a083c441084d0416220842c803b116400e410188a6007207fc455003903f627b801c81e3114400e40ef883a0072076c421003903a6282801c81c713fc00e40e1889a0072049c09300390236046801c81bf10e400e40db886e0072069c00f09c10346239802913cd03361bb8029127902fe2e882b681770d9c01489f481730d7c014893e816b1a2c1b440ad93560b2a047c3f10052251a043c3eb005227a203cc47b00521fea024c1c106b100fe24180290ffd))) (q (q (ReplayFast.packedGroup 6 0x180c01a82d30c1e034c41b865d19520e0c00c880100ce01942a440358286327c01a82dd18e900d60958c848003000401a40bb80022a22058c0010775029600084d681430004538409f800227aa04dc0010809022e0008a1c810b000451140738002204a038c0011295017e000835280b7000457f404980020caa019c00105f5007608687210acd003e187800d801a1ad40898015003a19c4337800f0066012406a814301260b5c24e8072809300042698159002213d41ab8849129604c467040338066044c00a808b028610bc082403389e600ae0ac8010801f000400e866f0ce2134c0068113002a003c56080330af615d42c1846108c61194296804900b600ac03482d709e6050a02dc5a1022600541268025020a06947d88549058e04cc0df4049812a01c2019c6710b42044c00a81150936035c31b8105034a02540e7401d802a00cc06b8cf3001a168408986710d420654174805b1f2a007424d85750a9204cc0df80c5057a027a00ec485064e161c04a8543003900ce006800f024e3ec408a8843032a242c025857b0aea118c012852d064e0694024402b801a044c00a809f057a06fc8d58272803f0004269819502b23542006c0010ce200ac269801f001a168400a86a10d6a12a40ca803301aa035c15e82e919e609ec7ca8109012900ce2548113002a0b5c0a1803301fa191470340338b42044c084832720e500ae00084d3003e00342d08113002a003c16082bb0bf200ac126803301d2053c02f8671020a128c816857508c614b413c8ebf04c618143f981610049017e01980e9002a09342fc801f058200140a4826b0002134c00685a10226003c3388105032a40b42f18335013500ce00a801f05760b0400685a1022600cc251846100be19c435a8109012a029202fc113003e005416085a10066128c231800f010a017c29640858226007c00a82c10b4200cc25184610d6a0422019c015049a007c16085f90576044c042803300eb19c40824033814203c40198075015341840ae40759faa072c0d28074810b11fc00a801f058200ac2d0852b064e33040ca80a101e205840b186a10b0e16a40ae81d080670564019401f800205ac2fc8671003e00541268105010a00342d08113001e1a8435a810908c2128c26980c5014a2b0417a86370a3a3e5424682e90fe5029600084d3032a0c0452a409b9b820cec6a940858226005406a814305a5007e338801e80bf036c2b3401f81fa03a4050800d003e2ddc0f0815d000219145b984291a69016e0b08198803f03f40428113001e017c00f816b01fa044c06d805b05a6122c2b380950329007e35080fd0226003c00f805f8a5a1914310401f81b603f40b5800d003e016e1348348803f000426981130c8a1fca006c0010d42003407486b5002a017c04f80a50152007c15e84d30ce221ac04d8d69257e088406b865f0636003c191863701be0e1431c805b0acd02a600a865f00be027c18d800d0162059c054914106c2023413b40b18226168405284a308c615d42bd800d001e152406d852c8153003c0b385b72281029635a805f013e1a84006801501da17dc23f80e101e2029495f813b0441029600080150cbe027c18d85a1001e177405280a9070a45340d68c46815300041bd83290cfa123c26940a58b0e40cc0f3405f801a1684089800f014a00ac058899d094602a407080f10af205a4798914100be167a058c5f9001a03f432f800f08fe118c27080db0c8a0a2c2b340a9805617e4350800d01fa03a432f86b50b42044c00a800f0946161c07080f10b5202a413482bb229a18843f040a982260b4c13c914702ba0542015c5a1022615ec01584a2814b0004350800d01fa03a435a8113002a0314269801f0ce20d1404d8d690c8a10ea04dc5a90a8a05740e68b970a822ea200fc0d7019e003c2bf857902d2450400f8636801b1684089800f001a160c0b48f31228207941c78387013e26742cf825f0c7100360068699010b1a5c06e400d810a19c400084d3064e17dc32f86b5002a0414006804d00823cc48a0809f0cfa123c1c283db03660cc2042c6710d6a16840898085032a0594672886b068a128c16b84610212052c49640858002134c35a85a10226005433780850af64afc11084a301aa035c09d814102ba2e9c19f8bce810b197c35a8113150a0424042809b0c8a37b40a4849d0386073a04dc109002a050a042c0010226005406a84d305ae052c369407b835201ec0e84081830600940c4808503a501ce074814c804f009c00c407181b60072031c671020d01562fa811b058500ce038803326720542022c489085500ce00880bb016204840174029812600ba00bc00106ad00460148055002e1ed46d580331b72050c0318d9b05ce34c4022801100d643fc09282d50dd2188c3d38656808b05ac0224063805209b4008403385fe00ca022c70d061d00ce00b80551b2200a46f087b5045e1c4c3a18dab0152000416e82db05b20ec46988dd91bd2366c4ad80f68053005c02a804505aa17cc0148055002e0b54352913d1bd100a6022801700aa0b546f2803302d6124c01440459bca00cc02a8017008a05ac24a802980520c3a022cde51bd21d74023803314ca18f4322830f00c20202001c3b30e821cfc7708f012446000c9974033802e36442f48033008e01142fb842a808b015400b816b000d) (ReplayFast.packedGroup 6 0x36015815902ba069c006804c8057000c27a8011001a00ac0518061006a000404a8566805700ac00184f500220c3c016867104de19cc04b81950da500ae1838003006a13d400880011b6e0c3c016806b002a036423b86a51b79000e03e84ed060e00ac2b5800301ce0f24006802d00d602540d88070805b003401a804a805701f427683070b5200c40d9802d02b200ac051800d00c215242bf8bcb17c201e4103402d805a025c339820a805b00c40d9804d001a01f4276839d004706cc183802d005200fc8f68331008e02cc1368041013217dc09a83f90045011e1de8e40806300c40ac81a70a8e16a403e84ed009a0034027807f0392011c1378069007a025a023c3071c82308c023836f21d21dcc04b404f82b201340e7816d00fa013c04282f91dfd013e338830e809b02540e78035009601bc0fa404b8146000403085668063151c03e84ed00220034013855d00e1009e0d38178802b006400a804d038e4bdc1b7807b0cf2025a00cc0b700f9005600380150d6a01f200ac0a1000e00540328019182e19c403640198ce201b496b867100da009c12b8096802b013c05b8007001a028c00a8001014219cc018867100da0184183856700d60234350801900a2012c02f401980d60dd4116806707820062033c0670182017a006c00d0219029600690a0814700340af403b801a00ea050c00d01a102760068156811700342374087801a0baa040c00d07c901f600684b880f700349894079801a12d2037c00d0e4101b60068a1680cf003452c4065801a0ea2031c00d015d017e0068a3480a3003455c404b966e012c38e404f836e013400386b50055013600684ed09ea02dc25c4047801a0824023404b81ca00da00ec0910039011e006801500da068c09181f28063067c0188c9c808b0df40ec4019825a0062020c2ab003100fe1928018807345fc00c40379f3a0062016c1e1003100a61f48018801b02dc18786730019008603d8080803f0bfc00b401d845200a2007c0350285000e0ae8010800302dc00780f10086104c020804d008e0004001801d02ba069c00f81cf02da04bc295872101fa149c045401f800600740ae81a70b5203c400f85470cfa09dc12f804b01c21c842a480fd008a147475f83e7033a03ac5d1401f800600740ae81a705ee03c426784130786073c0b6801f07fe0dbc04b818d010a1c8407e804507ce09f40758bb7095e1c9c395852f0ede1b3c8518522803f477c3a4401d81e2007400f90570ad5007e0788feb0612151a00ec0f101c2104c82b81d302da007409780ef01fa21cc0f1808a800703c4001805f003e415c1848032803f005c0ae81a70826073c0b6812f0a56016a001c01701c203c4209867d1fd606ac0b6815d025e16a4762805a80030134020800f01e2133c021815900c6000400b80491d161dec3c387250dd219b404d85a701fa02bc001805f003e372c6438ddd1b1a01bc313833d0141000e2c68be48003018c00780f1008601040ac803706fa00046e58c871bb6363419e800300590006020815900022f9c00f400180c6003c07880430082013402382f70002133c2d18021019a477c3bd907b10aa0ac407783a88043133c1b98e8b007e01e43bd87870f021c9479d86e90f4219b404380fd00420342000c159000237446c58dd307fe071c2f2802d0e9201c42a387170e6a06843a3835b0c1100de0208159023a00dc130801f801e03c40218277008203841b1835d0a92147428b801f0072056a01bc063001e03c402182770082056402680e11b96321c6ee8ddb1b1a17946ef81031a5e013c028848b006e00746aa406380820f2c0ac84cf002e0124745877b1e7602d40318f1f0149018e3d8805e80af3c7c00c404d8d4a0c3a022c48909160b52020c00f01e2010c0a1827a801f010c03e800f028a052c3308062801f003c0be804b008202dc03e80a902b1003e05b810d008201f405b815902ba069c755800e808301f405b815d0b52056402180410392011441e85f702fa14a414d842b0a2e0b5423f806501561d5402b81fb10223ff41c8804c80cb010402180b700fa05642fb842b08fe011414d82d502fa14a40ae81090a2e072441e8041034e16a403f851900ba0e2c1bf80670cba223a031c2d70be6018c032407d864e02dc02186d300eb171c04b40478086198402340458be60112033c5f700e9011e16b827f008e02e2032c42b008e06f202ac229002101360ae85a900ba161a021c24b000e003401d4013802603ca01ac015000d0006000800680071c4c3a183b280031a9400a80551966000c16382bb0bf231a464c809d0c1a0004656803b009a00341a3834b195205fc63d4003996632c45aa8b53191e019464c82d502d61a8435380a30c9632d465780a70b0e000c1be8383195219cc331832c8007005401a8003068645840218c7a80cb32cc5a986a116aa1a9c120823b1962192c65a8caf0c360a4c13b8ebf0c0612cc2e790330672025a02acc9f060200d601a8c9900aa019c0328cb3058609ea032c06700ca327a033c067195e052c6424067806a326402a82bf1966192c65840658c9a32c202ac05500ca31a202ac03519320acc15c8c8f00aa32ca032c035193201944cd8cb480cb327c1579175196500d613e8035101e0a746478117196900d613e8143196a09ec11b8b5516a617e403e824d04f2)) (q (ReplayFast.packedGroup 5 0x1601f816d005a00140e9402b805e008a00dc01b012d009e0168026804700b400c8027004615aa013c13f0055008e01383ec8033038c001400f804602dc00780710f96023a007c035001e00c401681ed000a050c00c80bb07ce010c3b4872d1e1e0bca00cd2cd0031008e01680b70006038c1e980070ce202143f8876b0089005601180148097157400a4009802a186400440498b220052023c76d00110116539800880874334004404194f2002201fca6d001100ee23b80088067139c004401d89d2002200dc39d0029005e1ba8014801f0f2400a400d87960052001c0150006002400b800d027e0074273800f000e00d400d824b0ce2025c0ca80311c820cfc6b7401b801e005c003827b027a1a9416b400d802e0074003800d00360754017c56b02e6009643984e50011005e004801700390036006802d001d003605b800d005a0076049816e801b0024016800d006a032c0f684e700aa021c13d80430081003600e800d05ad007600e803b000d0076004802d03da007400b8007006600ba00ec0070d6a00740f68229005a00140f68229051e00b404180f501f200d41268025034a073a00ec00903da00fc00e84e7016e08a40e4804184aa005402c83fd02690076003802d03da02b435a801c807f0024003802d03da00bc00884e70067308400e403185fe0052016c003002900ae048905680332154004401789ce004200ac009002a1a4c05b80170b1a006401983d7008a3d0200cc0190092069c0048015016e005c013809b005601842d384e91f821ef47ab8ec520f6016a015c009002a02dc00b858d1f8a16b2013c0090b1a460a00ac009016e005c00a8053006500560138019009204fc00a4027801202dc00b84e90b1a001c1808c350066215497b87810b0a1e8433880370cae016c072887b08ee1f6200ac009016e005c2c68019009200543de8f570b5a009a00cc009003206dc05b8159002e08a42748553220a1dec3b18f3b005600b47e08036805b002400c80b7036e08a400b84e90b1a4bdc2c2402b8012039407d90cd0135006600386b5003200cc95c80168033002405b801709d2154c882877b1e7600563d88fc100ae1612009c0a5002100260318015002600640048064803302dc03e8553000e008c1ba8673012d004e009801880470bfc1e58230802702040b98c4500d9002e00581a700250036352809c800702dc03a802b02b20034016800309ea02640ae81a7009a073c1938135073a0dbc03b8023000e19c404f402d800600ac0ac815d034e013445a87870dd2003427a830700d601fc0e48089024a20f4072805d041e0ee493185c7012e0cfc034826f1add) (q (ReplayFast.packedGroup 3 0xa401b8057003e00b40018137027200347234009807a006a000c009045200f4018802d000600440028007012e005c35280350002374c6d98dcd0076051c66e400b806e02c407280468007133c001808a801306dc002c005016e01c4016800b00320024047400b800a003c05f802d016e01c445a877b0ec6010404780fb1e763f043d880370199001600780b7000e0014005856b002619c40124013800a002c2b5802d003200241f6400b805a04fc0d3803901f6009c0458012800b008c015802d027e00142af800b0abe00b40104005800e069c016813f005e0014833867100e60086010801a805f00cc016813f0025) (ReplayFast.packedGroup 1 0x5b8003000e19cc00285530002012400a4003800a00040258546800300240008057006e000c00e802d01f604dc09c86450016395a001c0010012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30152 : (runProg 6 (evenMask 217) (s30152,get4 s30152 0) p30152).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h30 h56 h62 h63 h64 h78 h84 h87 h92 h122 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u63 (R u56 (R u23 Z2796 23) 56) 63)
  have u120 := (R u56 Z2840 56)
  have u58 := (R u122 Z2946 122)
  have u60 := (R u124 Z3052 124)
  have u123 := (R u128 (R u124 (R u122 Z3079 122) 124) 128)
  have u116 := (R u128 (R u124 (R u122 Z3089 122) 124) 128)
  have u108 := (R u128 (R u124 (R u122 Z3090 122) 124) 128)
  have good : Claims4 f s30152 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4144 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z758,(R Z5149 u78 78),Z758,Z758⟩,⟨Z1659,(R Z6362 u92 92),Z1659,Z1659⟩,⟨(R u113 Z2613 113),Z7430,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z176,Z4529,Z176,Z176⟩,⟨Z1067,Z5468,Z1067,Z1067⟩,⟨Z1972,(R Z6766 u16 16),Z1972,Z1972⟩,⟨(R u122 Z2992 122),(R Z7837 u55 55),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R Z347 u87 87),Z4828,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u56 (R u23 Z1211 23) 56),(R Z5736 u62 62),(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨Z2084,Z6967,Z2084,Z2084⟩,Z3460⟩,⟨⟨Z485,Z5006,Z485,Z485⟩,⟨(R u30 Z1468 30),Z6072,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u109 Z2325 109),(R (R Z7284 u55 55) u116 116),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4204,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z822,(R (R Z5176 u62 62) u78 78),Z822,Z822⟩,⟨Z1770,Z6462,Z1770,Z1770⟩,⟨Z2731,Z7553,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z221 65),Z4568,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1102,Z5602,Z1102,Z1102⟩,⟨Z1993,Z6822,Z1993,Z1993⟩,(R u128 (R u122 Z3185 122) 128)⟩,⟨⟨Z372,(R Z4866 u62 62),Z372,Z372⟩,⟨Z1287,Z5774,Z1287,Z1287⟩,⟨(R Z2176 u58 58),Z7023,(R Z2176 u58 58),(R Z2176 u58 58)⟩,Z3521⟩,⟨⟨(R u43 Z522 43),(R Z5045 u62 62),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u30 Z1522 30),Z6138,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u109 Z2363 109),(R Z7320 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4364 u62 62),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z904 u20 20),(R Z5256 u62 62),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1837,Z6614,Z1837,Z1837⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),(R Z7646 u92 92),(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z267,(R Z4685 u62 62),Z267,Z267⟩,⟨Z1127,Z5638,Z1127,Z1127⟩,⟨Z2038,(R Z6869 u116 116),Z2038,Z2038⟩,Z3318⟩,⟨⟨Z392,(R Z4911 u78 78),Z392,Z392⟩,⟨Z1321,Z5954,Z1321,Z1321⟩,⟨(R u107 Z2234 107),(R (R Z7134 u55 55) u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3601⟩,⟨⟨Z589,(R Z5092 u78 78),Z589,Z589⟩,⟨(R u63 Z1576 63),(R Z6236 u16 16),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u49 Z2496 49),(R (R Z7343 u16 16) u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3976⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4475,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z971 84),(R Z5305 u62 62),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u109 Z1918 109),Z6713,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2937 113),Z7719,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4756 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1154 23),(R Z5691 u62 62),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2058,(R Z6925 u16 16),Z2058,Z2058⟩,Z3378⟩,⟨⟨(R u65 Z434 65),(R Z4964 u62 62),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1400,(R Z6018 u55 55),Z1400,Z1400⟩,⟨(R u45 Z2309 45),Z7191,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3672⟩,⟨⟨(R u109 Z660 109),(R Z5127 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u63 (R u23 Z1592 23) 63),(R (R Z6282 u16 16) u55 55),(R u63 (R u23 Z1592 23) 63),(R u63 (R u23 Z1592 23) 63)⟩,⟨(R u113 Z2520 113),(R Z7377 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4152 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z773,(R (R Z5155 u62 62) u78 78),Z773,Z773⟩,⟨(R (R Z1672 u92 92) u94 94),Z6402,(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z7447 u92 92),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u84 Z181 84),Z4536,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1088,Z5483,Z1088,Z1088⟩,⟨Z1981,(R Z6773 u16 16),Z1981,Z1981⟩,(R u63 (R u43 Z3018 43) 63)⟩,⟨⟨(R Z351 u87 87),Z4839,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u84 Z1238 84),Z5753,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2093,Z6976,Z2093,Z2093⟩,Z3465⟩,⟨⟨Z499,Z5013,Z499,Z499⟩,⟨Z1505,Z6086,Z1505,Z1505⟩,⟨Z2329,(R Z7296 u16 16),Z2329,Z2329⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4214,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z826 u78 78),Z5210,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1779,(R Z6482 u55 55),Z1779,Z1779⟩,⟨(R u56 Z2750 56),Z7574,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4582 u62 62),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u30 Z1106 30),Z5609,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R (R Z2017 u47 47) u55 55),(R Z6829 u92 92),(R (R Z2017 u47 47) u55 55),(R (R Z2017 u47 47) u55 55)⟩,(R u128 Z3198 128)⟩,⟨⟨Z380,Z4878,Z380,Z380⟩,⟨Z1302,Z5790,Z1302,Z1302⟩,⟨(R u122 Z2198 122),(R Z7037 u16 16),(R u122 Z2198 122),(R u122 Z2198 122)⟩,Z3540⟩,⟨⟨(R u107 Z547 107),(R Z5061 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u30 Z1530 30),(R Z6172 u16 16),(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7325 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4430,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z908,Z5268,Z908,Z908⟩,⟨Z1856,Z6630,Z1856,Z1856⟩,⟨(R (R Z2839 u87 87) u127 127),Z7663,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨Z273,(R Z4701 u62 62),Z273,Z273⟩,⟨Z1134,Z5657,Z1134,Z1134⟩,⟨Z2046,(R Z6885 u16 16),Z2046,Z2046⟩,Z3325⟩,⟨⟨Z396,(R Z4915 u78 78),Z396,Z396⟩,⟨(R u122 Z1343 122),Z5974,(R u122 Z1343 122),(R u122 Z1343 122)⟩,⟨(R (R (R u107 Z2241 107) u108 108) u123 123),(R Z7160 u55 55),(R (R (R u107 Z2241 107) u108 108) u123 123),(R (R (R u107 Z2241 107) u108 108) u123 123)⟩,Z3614⟩,⟨⟨Z602,(R Z5096 u78 78),Z602,Z602⟩,⟨(R u23 Z1580 23),(R Z6244 u16 16),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u113 Z2507 113),(R (R Z7350 u16 16) u55 55),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z4004⟩⟩,⟨⟨⟨Z139,Z4488,Z139,Z139⟩,⟨(R u84 Z1016 84),(R Z5441 u62 62),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u109 Z1931 109),(R Z6721 u92 92),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u122 Z2978 122),(R Z7748 u92 92),(R u122 Z2978 122),(R u122 Z2978 122)⟩⟩,⟨⟨Z309,(R Z4760 u78 78),Z309,Z309⟩,⟨(R u23 Z1162 23),Z5708,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u56 Z2063 56),(R (R Z6929 u16 16) u55 55),(R u56 Z2063 56),(R u56 Z2063 56)⟩,Z3399⟩,⟨⟨(R u65 Z449 65),Z4985,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1410 u92 92) u123 123),(R Z6038 u16 16),(R (R Z1410 u92 92) u123 123),(R (R Z1410 u92 92) u123 123)⟩,⟨(R u109 Z2313 109),Z7227,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3688⟩,⟨⟨(R u30 Z688 30),(R Z5131 u78 78),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1610,Z6302,Z1610,Z1610⟩,⟨(R u49 Z2526 49),(R (R Z7385 u16 16) u55 55),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4164 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z808,(R Z5160 u78 78),Z808,Z808⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6418,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2712 113),(R Z7479 u116 116),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z185,(R Z4548 u62 62),Z185,Z185⟩,⟨Z1093,(R Z5497 u62 62),Z1093,Z1093⟩,⟨Z1985,Z6786,Z1985,Z1985⟩,(R u63 (R u45 Z3119 45) 63)⟩,⟨⟨Z356,Z4849,Z356,Z356⟩,⟨(R (R Z1251 u87 87) u120 120),(R Z5759 u62 62),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R Z2101 u120 120),Z6986,(R Z2101 u120 120),(R Z2101 u120 120)⟩,Z3491⟩,⟨⟨(R Z506 u78 78),(R Z5019 u62 62),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1510,(R Z6106 u16 16),Z1510,Z1510⟩,⟨(R u45 Z2334 45),(R Z7301 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4228,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5235,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1784,(R Z6514 u116 116),Z1784,Z1784⟩,⟨Z2780,(R (R Z7594 u55 55) u92 92),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z239 65),Z4604,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1111,(R Z5615 u62 62),Z1111,Z1111⟩,⟨(R (R Z2022 u47 47) u55 55),(R (R Z6843 u92 92) u116 116),(R (R Z2022 u47 47) u55 55),(R (R Z2022 u47 47) u55 55)⟩,(R (R u63 (R (R Z3236 u47 47) u55 55) 63) u64 64)⟩,⟨⟨Z384,Z4889,Z384,Z384⟩,⟨Z1307,(R Z5805 u62 62),Z1307,Z1307⟩,⟨(R u43 Z2213 43),(R Z7062 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3555⟩,⟨⟨(R u107 Z556 107),(R Z5065 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u30 Z1540 30),(R Z6194 u92 92),(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z7329 u16 16) u55 55),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4452,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z923 84),Z5272,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1876,Z6660,Z1876,Z1876⟩,⟨(R u56 Z2859 56),Z7669,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z285,(R Z4733 u78 78),Z285,Z285⟩,⟨(R Z1143 u94 94),Z5665,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2050,Z6905,Z2050,Z2050⟩,Z3339⟩,⟨⟨Z400,Z4927,Z400,Z400⟩,⟨Z1361,Z5986,Z1361,Z1361⟩,⟨(R u43 Z2247 43),(R Z7177 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3620⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R Z5116 u78 78),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨Z1584,(R (R Z6256 u16 16) u92 92),Z1584,Z1584⟩,⟨(R u113 Z2511 113),(R (R (R Z7357 u16 16) u92 92) u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z4020⟩⟩,⟨⟨⟨Z156,(R Z4506 u62 62),Z156,Z156⟩,⟨(R (R u84 Z1036 84) u92 92),Z5454,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1955,(R Z6732 u16 16),Z1955,Z1955⟩,⟨(R u124 (R u122 Z2984 122) 124),(R (R Z7763 u55 55) u92 92),(R u124 (R u122 Z2984 122) 124),(R u124 (R u122 Z2984 122) 124)⟩⟩,⟨⟨(R u23 Z320 23),(R (R Z4766 u62 62) u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R (R u23 Z1172 23) u55 55),Z5712,(R (R u23 Z1172 23) u55 55),(R (R u23 Z1172 23) u55 55)⟩,⟨Z2067,(R Z6941 u116 116),Z2067,Z2067⟩,Z3432⟩,⟨⟨Z470,Z4993,Z470,Z470⟩,⟨Z1416,Z6046,Z1416,Z1416⟩,⟨(R u109 Z2317 109),(R Z7233 u116 116),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3712⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z5138 u78 78),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R (R Z1622 u87 87) u127 127),Z6326,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u122 (R u113 Z2553 113) 122),Z7411,(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩,(R Z4124 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4172 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z812,(R Z5167 u78 78),Z812,Z812⟩,⟨Z1754,Z6434,Z1754,Z1754⟩,⟨(R u113 Z2719 113),Z7506,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z194,Z4560,Z194,Z194⟩,⟨Z1098,Z5592,Z1098,Z1098⟩,⟨Z1989,(R Z6808 u92 92),Z1989,Z1989⟩,(R u109 Z3141 109)⟩,⟨⟨Z363,Z4860,Z363,Z363⟩,⟨Z1276,(R Z5766 u62 62),Z1276,Z1276⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7013 u55 55),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3498⟩,⟨⟨(R Z510 u78 78),(R Z5034 u62 62),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1516 u94 94),Z6118,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2357 109),(R Z7308 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4248 u62 62),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5242,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1819 107),(R (R Z6550 u92 92) u116 116),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2784 u120 120),(R Z7623 u116 116),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z261,Z4652,Z261,Z261⟩,⟨(R u30 Z1115 30),Z5627,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z2029,Z6857,Z2029,Z2029⟩,(R u128 Z3306 128)⟩,⟨⟨Z388,(R Z4906 u78 78),Z388,Z388⟩,⟨(R u30 Z1312 30),(R Z5830 u62 62),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u43 Z2223 43),(R Z7104 u55 55),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3581⟩,⟨⟨Z579,(R (R Z5071 u62 62) u78 78),Z579,Z579⟩,⟨Z1572,(R Z6214 u116 116),Z1572,Z1572⟩,⟨(R u128 Z2477 128),(R Z7337 u16 16),(R u128 Z2477 128),(R u128 Z2477 128)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4464 u62 62),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z934,Z5287,Z934,Z934⟩,⟨(R (R Z1888 u108 108) u116 116),(R (R Z6678 u55 55) u116 116),(R (R Z1888 u108 108) u116 116),(R (R Z1888 u108 108) u116 116)⟩,⟨(R (R u56 (R Z2865 u55 55) 56) u64 64),(R Z7678 u116 116),(R (R u56 (R Z2865 u55 55) 56) u64 64),(R (R u56 (R Z2865 u55 55) 56) u64 64)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4749 u62 62),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1149 23),Z5672,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2054,(R Z6919 u16 16),Z2054,Z2054⟩,Z3359⟩,⟨⟨Z405,Z4955,Z405,Z405⟩,⟨Z1383,Z6006,Z1383,Z1383⟩,⟨(R u45 Z2300 45),(R Z7182 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3639⟩,⟨⟨(R u45 Z628 45),(R Z5120 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u63 Z1588 63),(R Z6270 u16 16),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u113 Z2515 113),(R Z7371 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z4050 u78 78)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4516,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R (R u84 Z1040 84) u92 92) u116 116),Z5464,(R (R (R u84 Z1040 84) u92 92) u116 116),(R (R (R u84 Z1040 84) u92 92) u116 116)⟩,⟨Z1964,Z6742,Z1964,Z1964⟩,⟨(R u124 (R u122 Z2988 122) 124),(R Z7805 u55 55),(R u124 (R u122 Z2988 122) 124),(R u124 (R u122 Z2988 122) 124)⟩⟩,⟨⟨Z333,Z4803,Z333,Z333⟩,⟨(R u23 Z1204 23),(R Z5723 u62 62),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2077,Z6959,Z2077,Z2077⟩,Z3451⟩,⟨⟨Z478,(R Z5000 u62 62),Z478,Z478⟩,⟨(R (R Z1435 u20 20) u60 60),Z6054,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 Z2321 109),(R Z7251 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3756⟩,⟨⟨Z751,(R Z5142 u78 78),Z751,Z751⟩,⟨(R u30 Z1626 30),(R Z6338 u55 55),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u122 (R u113 Z2557 113) 122),Z7419,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,(R Z4140 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4146 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z761,(R Z5150 u78 78),Z761,Z761⟩,⟨(R u128 Z1660 128),(R Z6382 u116 116),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u113 Z2614 113),(R Z7431 u55 55),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u84 Z177 84),Z4530,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1076,(R Z5471 u62 62),Z1076,Z1076⟩,⟨Z1973,(R Z6767 u16 16),Z1973,Z1973⟩,⟨(R u122 Z2997 122),(R (R Z7843 u55 55) u116 116),(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨Z348,Z4832,Z348,Z348⟩,⟨(R u56 Z1216 56),Z5738,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2086,(R Z6972 u92 92),Z2086,Z2086⟩,Z3462⟩,⟨⟨Z488,Z5007,Z488,Z488⟩,⟨(R u30 Z1471 30),Z6074,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u109 Z2326 109),(R Z7287 u55 55),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4206,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z823,(R Z5178 u78 78),Z823,Z823⟩,⟨Z1772,Z6470,Z1772,Z1772⟩,⟨Z2734,Z7570,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z225 65),Z4570,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u30 Z1103 30),Z5603,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1994,Z6823,Z1994,Z1994⟩,(R u128 Z3186 128)⟩,⟨⟨(R Z377 u16 16),Z4868,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1292,(R Z5777 u62 62),Z1292,Z1292⟩,⟨Z2177,(R Z7024 u55 55),Z2177,Z2177⟩,Z3524⟩,⟨⟨(R u43 Z531 43),(R Z5049 u62 62),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u30 Z1524 30),(R Z6158 u55 55),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R Z2381 u78 78),(R Z7321 u16 16),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4422,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z905 u20 20),Z5258,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1849,Z6616,Z1849,Z1849⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7648 u92 92),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z268,(R Z4686 u62 62),Z268,Z268⟩,⟨Z1128,(R Z5641 u62 62),Z1128,Z1128⟩,⟨Z2041,Z6870,Z2041,Z2041⟩,Z3319⟩,⟨⟨Z393,(R Z4912 u78 78),Z393,Z393⟩,⟨(R u30 Z1324 30),Z5956,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u107 Z2235 107),(R Z7149 u55 55),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3602⟩,⟨⟨(R Z590 u16 16),(R Z5093 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u23 Z1577 23),(R Z6238 u16 16),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u49 Z2502 49),(R Z7345 u16 16),(R u49 Z2502 49),(R u49 Z2502 49)⟩,(R Z3978 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4476,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z972 84),Z5433,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u109 Z1924 109),(R Z6715 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u124 (R u122 Z2973 122) 124),(R (R Z7724 u55 55) u116 116),(R u124 (R u122 Z2973 122) 124),(R u124 (R u122 Z2973 122) 124)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4757 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1156 23),Z5693,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u56 Z2059 56),(R Z6926 u16 16),(R u56 Z2059 56),(R u56 Z2059 56)⟩,Z3392⟩,⟨⟨(R u65 Z437 65),Z4979,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1403,Z6030,Z1403,Z1403⟩,⟨(R u45 Z2310 45),(R Z7192 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3680⟩,⟨⟨(R u109 Z663 109),(R Z5128 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1599,(R (R Z6284 u16 16) u55 55),Z1599,Z1599⟩,⟨(R u113 Z2521 113),(R Z7379 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4154 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z774,(R Z5157 u78 78),Z774,Z774⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6404,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2681,(R Z7449 u92 92),Z2681,Z2681⟩⟩,⟨⟨Z182,(R Z4545 u62 62),Z182,Z182⟩,⟨(R Z1089 u87 87),(R Z5486 u62 62),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1982,(R Z6775 u16 16),Z1982,Z1982⟩,(R u43 Z3019 43)⟩,⟨⟨(R Z352 u87 87),Z4843,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u84 Z1239 84),Z5754,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R Z2096 u120 120),(R Z6977 u116 116),(R Z2096 u120 120),(R Z2096 u120 120)⟩,Z3467⟩,⟨⟨Z500,Z5014,Z500,Z500⟩,⟨Z1506,Z6088,Z1506,Z1506⟩,⟨(R u45 Z2330 45),(R (R Z7297 u16 16) u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4216,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z827 u78 78),Z5211,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1780,(R Z6484 u55 55),Z1780,Z1780⟩,⟨(R Z2759 u62 62),(R Z7575 u55 55),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4583 u62 62),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1107,Z5610,Z1107,Z1107⟩,⟨(R Z2018 u47 47),Z6833,(R Z2018 u47 47),(R Z2018 u47 47)⟩,(R (R u63 (R (R Z3232 u47 47) u55 55) 63) u64 64)⟩,⟨⟨Z381,(R Z4881 u62 62),Z381,Z381⟩,⟨Z1304,Z5791,Z1304,Z1304⟩,⟨(R u122 Z2201 122),(R Z7055 u16 16),(R u122 Z2201 122),(R u122 Z2201 122)⟩,Z3542⟩,⟨⟨(R u107 Z548 107),(R Z5062 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u30 Z1531 30),Z6174,(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨Z2435,(R Z7326 u16 16),Z2435,Z2435⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4432,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z920 84),Z5269,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1859,Z6638,Z1859,Z1859⟩,⟨(R u56 Z2852 56),(R Z7664 u55 55),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z276,(R Z4702 u62 62),Z276,Z276⟩,⟨Z1137,(R Z5661 u62 62),Z1137,Z1137⟩,⟨Z2047,Z6889,Z2047,Z2047⟩,Z3327⟩,⟨⟨Z397,(R Z4916 u78 78),Z397,Z397⟩,⟨(R u122 Z1353 122),Z5976,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u43 Z2243 43),(R Z7173 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3616⟩,⟨⟨(R Z613 u108 108),(R Z5097 u78 78),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u63 (R u23 Z1581 23) 63),(R Z6246 u16 16),(R u63 (R u23 Z1581 23) 63),(R u63 (R u23 Z1581 23) 63)⟩,⟨(R u113 Z2508 113),(R (R Z7354 u16 16) u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z4008⟩⟩,⟨⟨⟨Z141,Z4492,Z141,Z141⟩,⟨(R u84 Z1018 84),Z5443,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1939,Z6724,Z1939,Z1939⟩,⟨(R u122 Z2979 122),(R (R Z7754 u92 92) u116 116),(R u122 Z2979 122),(R u122 Z2979 122)⟩⟩,⟨⟨(R u23 Z310 23),(R Z4761 u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1165 23),Z5709,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2064,Z6933,Z2064,Z2064⟩,Z3403⟩,⟨⟨Z455,Z4986,Z455,Z455⟩,⟨(R (R Z1411 u92 92) u123 123),(R Z6040 u16 16),(R (R Z1411 u92 92) u123 123),(R (R Z1411 u92 92) u123 123)⟩,⟨(R u109 Z2314 109),(R Z7228 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3707⟩,⟨⟨(R Z693 u16 16),(R Z5132 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1619 u87 87),Z6304,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u49 Z2528 49),(R (R Z7388 u16 16) u116 116),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R Z4114 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4166 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z809,(R (R Z5163 u62 62) u78 78),Z809,Z809⟩,⟨Z1731,Z6422,Z1731,Z1731⟩,⟨(R u113 Z2713 113),(R (R Z7480 u55 55) u116 116),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u84 Z186 84),Z4554,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1094 u87 87),(R Z5501 u62 62),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1986,Z6787,Z1986,Z1986⟩,(R u63 (R u45 Z3121 45) 63)⟩,⟨⟨Z357,Z4853,Z357,Z357⟩,⟨Z1254,Z5761,Z1254,Z1254⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6988,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3493⟩,⟨⟨(R Z507 u78 78),Z5021,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1513 u94 94),(R Z6108 u16 16),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2336 45),(R (R Z7302 u16 16) u116 116),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4232,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5237,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u43 Z1789 43),Z6518,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2781 u120 120),Z7608,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z244,(R Z4616 u62 62),Z244,Z244⟩,⟨(R u30 Z1112 30),Z5620,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z2025,(R Z6844 u92 92),Z2025,Z2025⟩,(R u63 (R (R Z3237 u47 47) u55 55) 63)⟩,⟨⟨Z385,(R Z4892 u62 62),Z385,Z385⟩,⟨(R u30 Z1308 30),(R Z5809 u62 62),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u43 Z2214 43),(R Z7064 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3557⟩,⟨⟨(R u107 Z557 107),(R Z5066 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R u30 Z1541 30) u62 62),Z6202,(R (R u30 Z1541 30) u62 62),(R (R u30 Z1541 30) u62 62)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z7333 u16 16) u92 92),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4461 u62 62),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z924 84),(R Z5275 u62 62),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R (R Z1884 u108 108) u116 116),(R Z6662 u55 55),(R (R Z1884 u108 108) u116 116),(R (R Z1884 u108 108) u116 116)⟩,⟨(R (R u56 (R Z2861 u55 55) 56) u64 64),(R Z7673 u116 116),(R (R u56 (R Z2861 u55 55) 56) u64 64),(R (R u56 (R Z2861 u55 55) 56) u64 64)⟩⟩,⟨⟨Z286,Z4736,Z286,Z286⟩,⟨(R Z1145 u94 94),Z5666,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2051,(R Z6914 u55 55),Z2051,Z2051⟩,Z3351⟩,⟨⟨Z401,Z4931,Z401,Z401⟩,⟨Z1362,(R Z5990 u92 92),Z1362,Z1362⟩,⟨(R u43 Z2249 43),(R (R Z7178 u16 16) u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3632⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R Z5117 u78 78),(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R u63 Z1585 63),(R Z6262 u16 16),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u113 Z2512 113),(R (R Z7358 u16 16) u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z4032⟩⟩,⟨⟨⟨Z159,(R Z4507 u62 62),Z159,Z159⟩,⟨(R (R (R u84 Z1037 84) u92 92) u116 116),Z5458,(R (R (R u84 Z1037 84) u92 92) u116 116),(R (R (R u84 Z1037 84) u92 92) u116 116)⟩,⟨Z1956,Z6736,Z1956,Z1956⟩,⟨(R u124 (R u122 Z2985 122) 124),Z7797,(R u124 (R u122 Z2985 122) 124),(R u124 (R u122 Z2985 122) 124)⟩⟩,⟨⟨Z328,Z4774,Z328,Z328⟩,⟨(R (R u23 Z1173 23) u55 55),(R Z5715 u62 62),(R (R u23 Z1173 23) u55 55),(R (R u23 Z1173 23) u55 55)⟩,⟨(R u56 Z2068 56),Z6942,(R u56 Z2068 56),(R u56 Z2068 56)⟩,Z3433⟩,⟨⟨Z471,Z4994,Z471,Z471⟩,⟨Z1419,Z6048,Z1419,Z1419⟩,⟨(R u109 Z2318 109),(R Z7235 u55 55),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3715⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z5139 u78 78),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R (R Z1623 u87 87) u127 127),Z6328,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u113 Z2554 113),(R Z7413 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R Z4130 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4182 u62 62) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z813,(R (R Z5170 u62 62) u78 78),Z813,Z813⟩,⟨Z1755,(R Z6438 u55 55),Z1755,Z1755⟩,⟨(R u113 Z2720 113),(R Z7509 u55 55),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4562,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1099,Z5593,Z1099,Z1099⟩,⟨Z1990,Z6811,Z1990,Z1990⟩,(R u109 Z3150 109)⟩,⟨⟨Z365,Z4861,Z365,Z365⟩,⟨Z1278,Z5768,Z1278,Z1278⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7016,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3500⟩,⟨⟨(R Z511 u78 78),Z5036,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1517 u94 94),Z6120,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2358 109),(R Z7314 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4330,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5245 u62 62),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1827 107),(R Z6554 u92 92),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2785,(R Z7633 u92 92),Z2785,Z2785⟩⟩,⟨⟨Z262,Z4656,Z262,Z262⟩,⟨Z1122,(R Z5630 u62 62),Z1122,Z1122⟩,⟨Z2032,(R Z6858 u116 116),Z2032,Z2032⟩,(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨Z389,(R Z4908 u78 78),Z389,Z389⟩,⟨(R u30 Z1313 30),(R Z5841 u62 62),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u43 Z2224 43),Z7112,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3582⟩,⟨⟨(R Z586 u16 16),(R Z5089 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1573,Z6218,Z1573,Z1573⟩,⟨(R u128 Z2481 128),(R (R Z7338 u16 16) u116 116),(R u128 Z2481 128),(R u128 Z2481 128)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4472,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z936,(R Z5290 u62 62),Z936,Z936⟩,⟨(R (R Z1889 u108 108) u116 116),(R (R Z6680 u55 55) u116 116),(R (R Z1889 u108 108) u116 116),(R (R Z1889 u108 108) u116 116)⟩,⟨Z2893,(R (R Z7679 u55 55) u116 116),Z2893,Z2893⟩⟩,⟨⟨(R Z295 u78 78),(R Z4751 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1150 23),(R Z5678 u62 62),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u56 Z2055 56),(R Z6920 u16 16),(R u56 Z2055 56),(R u56 Z2055 56)⟩,Z3372⟩,⟨⟨Z406,Z4956,Z406,Z406⟩,⟨Z1385,Z6008,Z1385,Z1385⟩,⟨(R u45 Z2301 45),(R Z7184 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3641⟩,⟨⟨(R u45 Z634 45),(R Z5121 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u23 Z1589 23),(R (R Z6274 u16 16) u116 116),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u113 Z2516 113),(R (R Z7372 u16 16) u116 116),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z4052 u78 78)⟩⟩,⟨⟨⟨Z172,Z4520,Z172,Z172⟩,⟨(R (R (R u84 Z1041 84) u92 92) u116 116),Z5465,(R (R (R u84 Z1041 84) u92 92) u116 116),(R (R (R u84 Z1041 84) u92 92) u116 116)⟩,⟨Z1965,(R Z6754 u92 92),Z1965,Z1965⟩,⟨(R u122 Z2989 122),(R Z7820 u55 55),(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨Z335,(R Z4811 u62 62),Z335,Z335⟩,⟨(R u56 (R u23 Z1205 23) 56),Z5725,(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨Z2079,Z6963,Z2079,Z2079⟩,Z3452⟩,⟨⟨Z480,Z5002,Z480,Z480⟩,⟨(R (R Z1439 u20 20) u60 60),Z6056,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2322 109),(R Z7269 u55 55),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3758⟩,⟨⟨Z752,(R Z5143 u78 78),Z752,Z752⟩,⟨(R u30 Z1627 30),(R Z6340 u55 55),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u113 Z2558 113),(R Z7420 u55 55),(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R Z4141 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4148 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z764,(R Z5151 u78 78),Z764,Z764⟩,⟨(R u128 Z1661 128),Z6386,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u113 Z2617 113),(R Z7434 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z178,Z4531,Z178,Z178⟩,⟨Z1077,(R Z5479 u62 62),Z1077,Z1077⟩,⟨Z1976,(R (R Z6769 u16 16) u92 92),Z1976,Z1976⟩,(R u63 (R u43 Z3011 43) 63)⟩,⟨⟨(R Z349 u87 87),Z4833,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u56 Z1217 56),(R Z5741 u62 62),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2088,Z6974,Z2088,Z2088⟩,Z3463⟩,⟨⟨Z489,(R Z5010 u62 62),Z489,Z489⟩,⟨Z1503,Z6078,Z1503,Z1503⟩,⟨(R u109 Z2327 109),(R Z7294 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4208,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z824 u78 78),(R (R Z5181 u62 62) u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1775,Z6478,Z1775,Z1775⟩,⟨(R u56 Z2737 56),Z7572,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R u65 Z226 65),Z4572,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u30 Z1104 30),(R Z5606 u62 62),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1995,(R Z6824 u116 116),Z1995,Z1995⟩,(R u128 (R u122 Z3195 122) 128)⟩,⟨⟨(R Z378 u16 16),Z4870,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1293,(R Z5781 u62 62),Z1293,Z1293⟩,⟨(R Z2178 u58 58),(R Z7027 u116 116),(R Z2178 u58 58),(R Z2178 u58 58)⟩,Z3536⟩,⟨⟨(R u107 Z542 107),(R Z5058 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u30 Z1525 30),(R Z6160 u55 55),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7322 u16 16) u92 92),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4426,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z906 u20 20),Z5262,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1850,(R Z6618 u55 55),Z1850,Z1850⟩,⟨(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R Z7649 u55 55) u92 92),(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z2837 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z270,(R Z4687 u62 62),Z270,Z270⟩,⟨Z1131,(R Z5645 u62 62),Z1131,Z1131⟩,⟨Z2043,(R Z6871 u55 55),Z2043,Z2043⟩,Z3320⟩,⟨⟨Z394,(R Z4913 u78 78),Z394,Z394⟩,⟨Z1341,Z5962,Z1341,Z1341⟩,⟨(R u107 Z2237 107),Z7152,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3603⟩,⟨⟨(R Z591 u16 16),(R Z5094 u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1578,(R Z6240 u16 16),Z1578,Z1578⟩,⟨(R u49 Z2505 49),(R Z7347 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3980 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4480,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z982,Z5435,Z982,Z982⟩,⟨(R u109 Z1925 109),Z6718,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u124 (R u122 Z2975 122) 124),(R Z7727 u55 55),(R u124 (R u122 Z2975 122) 124),(R u124 (R u122 Z2975 122) 124)⟩⟩,⟨⟨Z300,(R Z4758 u78 78),Z300,Z300⟩,⟨(R u23 Z1159 23),(R Z5696 u62 62),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2060,(R (R Z6927 u16 16) u116 116),Z2060,Z2060⟩,Z3393⟩,⟨⟨(R u65 Z440 65),Z4980,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1408 u92 92) u123 123),Z6032,(R (R Z1408 u92 92) u123 123),(R (R Z1408 u92 92) u123 123)⟩,⟨(R u45 Z2311 45),Z7196,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3684⟩,⟨⟨(R u109 Z664 109),(R Z5129 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1601,Z6298,Z1601,Z1601⟩,⟨(R u49 Z2523 49),(R (R Z7383 u16 16) u116 116),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4156 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z775,(R Z5158 u78 78),Z775,Z775⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6406,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2688 49),(R (R Z7450 u55 55) u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4546 u62 62),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1090 u87 87),(R Z5492 u62 62),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1983,(R (R Z6776 u16 16) u55 55),Z1983,Z1983⟩,Z3105⟩,⟨⟨Z353,Z4844,Z353,Z353⟩,⟨Z1241,Z5755,Z1241,Z1241⟩,⟨(R Z2099 u120 120),Z6978,(R Z2099 u120 120),(R Z2099 u120 120)⟩,Z3488⟩,⟨⟨Z501,Z5015,Z501,Z501⟩,⟨Z1507,(R Z6092 u55 55),Z1507,Z1507⟩,⟨(R u45 Z2331 45),(R Z7299 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4220,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z829 u78 78),Z5212,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1781,Z6506,Z1781,Z1781⟩,⟨Z2770,(R Z7585 u55 55),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z233 65),(R Z4584 u62 62),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u30 Z1109 30),Z5611,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R (R Z2020 u47 47) u55 55),(R Z6841 u92 92),(R (R Z2020 u47 47) u55 55),(R (R Z2020 u47 47) u55 55)⟩,(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩,⟨⟨Z382,Z4883,Z382,Z382⟩,⟨Z1305,(R Z5794 u62 62),Z1305,Z1305⟩,⟨(R Z2203 u108 108),(R Z7056 u16 16),(R Z2203 u108 108),(R Z2203 u108 108)⟩,Z3543⟩,⟨⟨(R u107 Z551 107),(R Z5063 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u30 Z1533 30),Z6178,(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R (R Z2456 u47 47) u64 64),(R (R Z7327 u16 16) u116 116),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4444,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z921 84),Z5270,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1864,(R Z6654 u116 116),Z1864,Z1864⟩,⟨(R u56 Z2853 56),Z7667,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z277,(R Z4703 u62 62),Z277,Z277⟩,⟨Z1140,Z5663,Z1140,Z1140⟩,⟨Z2048,Z6895,Z2048,Z2048⟩,Z3328⟩,⟨⟨Z398,(R (R Z4919 u62 62) u78 78),Z398,Z398⟩,⟨(R (R Z1354 u92 92) u94 94),Z5978,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u43 Z2244 43),(R Z7175 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3618⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R (R Z5100 u62 62) u78 78),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R u63 Z1582 63),(R Z6248 u16 16),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u113 Z2509 113),(R (R Z7355 u16 16) u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z4010⟩⟩,⟨⟨⟨Z150,Z4496,Z150,Z150⟩,⟨(R u84 Z1021 84),Z5444,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1943,Z6725,Z1943,Z1943⟩,⟨(R u122 Z2982 122),(R Z7755 u92 92),(R u122 Z2982 122),(R u122 Z2982 122)⟩⟩,⟨⟨(R u23 Z314 23),(R Z4762 u78 78),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R (R u23 Z1170 23) u55 55),Z5710,(R (R u23 Z1170 23) u55 55),(R (R u23 Z1170 23) u55 55)⟩,⟨(R u56 Z2065 56),Z6934,(R u56 Z2065 56),(R u56 Z2065 56)⟩,Z3412⟩,⟨⟨Z459,(R Z4989 u62 62),Z459,Z459⟩,⟨(R Z1412 u123 123),Z6042,(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨(R u109 Z2315 109),Z7230,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3708⟩,⟨⟨Z724,(R Z5133 u78 78),Z724,Z724⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z6310 u92 92),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u49 Z2529 49),(R (R (R Z7389 u16 16) u55 55) u116 116),(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R Z4116 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4168 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z810,(R Z5165 u78 78),Z810,Z810⟩,⟨Z1742,Z6426,Z1742,Z1742⟩,⟨(R u113 Z2714 113),(R Z7483 u55 55),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u84 Z187 84),Z4556,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1095,Z5587,Z1095,Z1095⟩,⟨Z1987,Z6800,Z1987,Z1987⟩,(R u109 Z3137 109)⟩,⟨⟨Z359,(R Z4857 u62 62),Z359,Z359⟩,⟨Z1255,Z5762,Z1255,Z1255⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6997 u92 92),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z3495⟩,⟨⟨(R Z508 u78 78),Z5024,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1514 u94 94),Z6114,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2338 45),(R Z7303 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4236,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5239,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1815 107),(R Z6522 u55 55),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2782 u120 120),(R Z7609 u55 55),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z247,Z4632,Z247,Z247⟩,⟨(R u30 Z1113 30),(R Z5623 u62 62),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2026,(R (R Z6845 u55 55) u92 92),Z2026,Z2026⟩,(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨Z386,(R Z4896 u62 62),Z386,Z386⟩,⟨Z1309,Z5818,Z1309,Z1309⟩,⟨(R u43 Z2216 43),(R (R Z7065 u16 16) u55 55),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3572⟩,⟨⟨(R u107 Z558 107),(R Z5067 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R u30 Z1544 30) u62 62),Z6206,(R (R u30 Z1544 30) u62 62),(R (R u30 Z1544 30) u62 62)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z7335 u16 16),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4462 u62 62),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z926,Z5277,Z926,Z926⟩,⟨(R Z1885 u108 108),(R Z6664 u55 55),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R (R u56 (R Z2862 u55 55) 56) u64 64),Z7674,(R (R u56 (R Z2862 u55 55) 56) u64 64),(R (R u56 (R Z2862 u55 55) 56) u64 64)⟩⟩,⟨⟨Z289,Z4741,Z289,Z289⟩,⟨(R Z1146 u94 94),Z5667,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u56 Z2052 56),(R Z6917 u16 16),(R u56 Z2052 56),(R u56 Z2052 56)⟩,Z3352⟩,⟨⟨Z402,(R Z4935 u62 62),Z402,Z402⟩,⟨Z1365,(R Z5992 u92 92),Z1365,Z1365⟩,⟨(R u43 Z2251 43),(R Z7180 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3633⟩,⟨⟨Z618,(R Z5118 u78 78),Z618,Z618⟩,⟨(R u23 Z1586 23),(R Z6264 u16 16),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u113 Z2513 113),(R (R (R Z7359 u16 16) u55 55) u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z4042 u62 62)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4508 u62 62),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R u84 Z1038 84) u116 116),Z5459,(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨Z1959,(R Z6738 u92 92),Z1959,Z1959⟩,⟨(R u124 (R u122 Z2986 122) 124),(R Z7798 u116 116),(R u124 (R u122 Z2986 122) 124),(R u124 (R u122 Z2986 122) 124)⟩⟩,⟨⟨Z330,Z4778,Z330,Z330⟩,⟨(R (R u23 Z1174 23) u55 55),Z5717,(R (R u23 Z1174 23) u55 55),(R (R u23 Z1174 23) u55 55)⟩,⟨(R u56 Z2069 56),Z6953,(R u56 Z2069 56),(R u56 Z2069 56)⟩,Z3434⟩,⟨⟨Z472,Z4995,Z472,Z472⟩,⟨Z1425,Z6050,Z1425,Z1425⟩,⟨(R u109 Z2319 109),(R Z7238 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3719⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z5140 u78 78),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R (R Z1624 u87 87) u127 127),Z6334,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u113 Z2555 113),Z7417,(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R Z4132 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4184 u62 62) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z820,(R Z5172 u78 78),Z820,Z820⟩,⟨Z1768,(R Z6440 u55 55),Z1768,Z1768⟩,⟨(R u113 Z2725 113),(R Z7519 u55 55),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4564,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u30 Z1100 30),(R Z5596 u62 62),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1991,Z6812,Z1991,Z1991⟩,(R u109 Z3151 109)⟩,⟨⟨Z366,Z4862,Z366,Z366⟩,⟨Z1281,Z5769,Z1281,Z1281⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7018,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3505⟩,⟨⟨Z512,(R Z5040 u62 62),Z512,Z512⟩,⟨(R u30 Z1520 30),Z6126,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u109 Z2360 109),(R Z7316 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4332,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5247,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1828 107),(R (R Z6558 u55 55) u92 92),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2786 u120 120),(R Z7640 u55 55),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z263,(R Z4668 u62 62),Z263,Z263⟩,⟨Z1124,Z5632,Z1124,Z1124⟩,⟨Z2034,Z6863,Z2034,Z2034⟩,(R u128 (R (R Z3314 u120 120) u127 127) 128)⟩,⟨⟨Z390,(R Z4909 u78 78),Z390,Z390⟩,⟨(R u30 Z1318 30),(R Z5845 u62 62),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z7115 u55 55),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,Z3585⟩,⟨⟨(R Z587 u16 16),(R Z5090 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u23 Z1574 23),(R Z6222 u55 55),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R Z2483 u108 108),(R Z7339 u16 16),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4473,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z960 u20 20),(R Z5296 u62 62),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1890,(R Z6690 u55 55),Z1890,Z1890⟩,⟨(R u122 (R u113 Z2924 113) 122),(R Z7682 u55 55),(R u122 (R u113 Z2924 113) 122),(R u122 (R u113 Z2924 113) 122)⟩⟩,⟨⟨Z296,(R Z4753 u78 78),Z296,Z296⟩,⟨(R u23 Z1151 23),(R Z5685 u62 62),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2056,(R (R Z6922 u16 16) u92 92),Z2056,Z2056⟩,Z3375⟩,⟨⟨(R u1 Z414 1),Z4960,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1397,(R Z6010 u116 116),Z1397,Z1397⟩,⟨(R u45 Z2307 45),(R (R Z7185 u16 16) u55 55),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3654⟩,⟨⟨(R u109 Z657 109),(R Z5122 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u63 (R u23 Z1590 23) 63),(R Z6278 u16 16),(R u63 (R u23 Z1590 23) 63),(R u63 (R u23 Z1590 23) 63)⟩,⟨(R u113 Z2517 113),(R Z7373 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z4056⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4524,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1042,Z5466,Z1042,Z1042⟩,⟨Z1967,Z6757,Z1967,Z1967⟩,⟨(R u122 Z2990 122),(R Z7823 u116 116),(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨Z341,Z4826,Z341,Z341⟩,⟨(R u23 Z1209 23),(R Z5730 u62 62),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2080,Z6965,Z2080,Z2080⟩,Z3454⟩,⟨⟨Z483,Z5003,Z483,Z483⟩,⟨Z1466,Z6058,Z1466,Z1466⟩,⟨(R u109 Z2323 109),Z7279,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3759⟩,⟨⟨Z753,(R (R Z5146 u62 62) u78 78),Z753,Z753⟩,⟨(R u30 Z1636 30),Z6350,(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨Z2575,Z7428,Z2575,Z2575⟩,(R Z4142 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4150 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z772,(R Z5152 u78 78),Z772,Z772⟩,⟨(R u128 Z1671 128),(R Z6390 u55 55),(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R (R Z2626 u116 116) u123 123),(R Z7441 u55 55),(R (R Z2626 u116 116) u123 123),(R (R Z2626 u116 116) u123 123)⟩⟩,⟨⟨(R u84 Z179 84),Z4532,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1078,Z5482,Z1078,Z1078⟩,⟨Z1979,(R Z6771 u16 16),Z1979,Z1979⟩,(R u63 (R u43 Z3016 43) 63)⟩,⟨⟨(R Z350 u87 87),(R Z4836 u62 62),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u56 Z1221 56),(R Z5745 u62 62),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2090,Z6975,Z2090,Z2090⟩,Z3464⟩,⟨⟨Z495,Z5012,Z495,Z495⟩,⟨Z1504,Z6080,Z1504,Z1504⟩,⟨(R u109 Z2328 109),(R Z7295 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3764⟩⟩,⟨⟨⟨Z35,Z4212,Z35,Z35⟩,⟨(R Z825 u78 78),(R (R Z5185 u62 62) u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1778,Z6480,Z1778,Z1778⟩,⟨(R u56 Z2746 56),(R Z7573 u116 116),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4581 u62 62),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1105,Z5608,Z1105,Z1105⟩,⟨Z1996,Z6825,Z1996,Z1996⟩,(R u128 (R u122 Z3196 122) 128)⟩,⟨⟨(R Z379 u16 16),(R Z4874 u62 62),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1299,Z5789,Z1299,Z1299⟩,⟨(R Z2180 u58 58),(R Z7031 u55 55),(R Z2180 u58 58),(R Z2180 u58 58)⟩,Z3538⟩,⟨⟨(R u107 Z545 107),(R Z5060 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u30 Z1527 30),(R Z6170 u16 16),(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7324 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4428,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z907 u20 20),(R Z5266 u62 62),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1853,(R Z6620 u55 55),Z1853,Z1853⟩,⟨(R (R (R Z2838 u87 87) u120 120) u127 127),Z7661,(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z2838 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z272,(R Z4688 u62 62),Z272,Z272⟩,⟨Z1133,Z5653,Z1133,Z1133⟩,⟨Z2044,(R Z6874 u116 116),Z2044,Z2044⟩,Z3322⟩,⟨⟨Z395,(R Z4914 u78 78),Z395,Z395⟩,⟨(R u122 Z1342 122),(R Z5966 u16 16),(R u122 Z1342 122),(R u122 Z1342 122)⟩,⟨(R u107 Z2239 107),(R Z7158 u116 116),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3613⟩,⟨⟨Z596,(R Z5095 u78 78),Z596,Z596⟩,⟨(R u63 Z1579 63),(R Z6242 u16 16),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u113 Z2506 113),(R Z7349 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3984⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4484,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z988 u87 87),Z5438,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u109 Z1930 109),Z6719,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u124 (R u122 Z2976 122) 124),(R (R Z7745 u55 55) u92 92),(R u124 (R u122 Z2976 122) 124),(R u124 (R u122 Z2976 122) 124)⟩⟩,⟨⟨(R u23 Z308 23),(R Z4759 u78 78),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1160 23),(R Z5700 u62 62),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u56 Z2061 56),(R Z6928 u16 16),(R u56 Z2061 56),(R u56 Z2061 56)⟩,Z3395⟩,⟨⟨(R u65 Z446 65),Z4981,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1409 u92 92) u123 123),Z6034,(R (R Z1409 u92 92) u123 123),(R (R Z1409 u92 92) u123 123)⟩,⟨(R (R u45 Z2312 45) u47 47),Z7198,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,Z3686⟩,⟨⟨(R Z665 u78 78),(R Z5130 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1604,Z6300,Z1604,Z1604⟩,⟨(R u49 Z2525 49),(R Z7384 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4160 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z776,(R Z5159 u78 78),Z776,Z776⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6410 u92 92),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2708 113),Z7475,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u84 Z184 84),(R Z4547 u62 62),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1091 u87 87),Z5494,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1984,(R Z6783 u92 92),Z1984,Z1984⟩,(R u63 (R u45 Z3117 45) 63)⟩,⟨⟨Z354,(R Z4847 u62 62),Z354,Z354⟩,⟨(R u84 Z1244 84),Z5756,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R Z2100 u120 120),(R Z6979 u55 55),(R Z2100 u120 120),(R Z2100 u120 120)⟩,Z3489⟩,⟨⟨Z505,Z5016,Z505,Z505⟩,⟨Z1509,Z6102,Z1509,Z1509⟩,⟨(R u45 Z2333 45),(R Z7300 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4224,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5220 u62 62),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1782,Z6510,Z1782,Z1782⟩,⟨Z2779,(R Z7593 u92 92),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z237 65),Z4600,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u30 Z1110 30),Z5612,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R (R Z2021 u47 47) u55 55),(R Z6842 u92 92),(R (R Z2021 u47 47) u55 55),(R (R Z2021 u47 47) u55 55)⟩,(R (R u63 (R (R Z3235 u47 47) u55 55) 63) u64 64)⟩,⟨⟨Z383,(R Z4887 u62 62),Z383,Z383⟩,⟨Z1306,Z5797,Z1306,Z1306⟩,⟨(R u43 Z2212 43),(R Z7060 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3553⟩,⟨⟨(R u107 Z554 107),(R Z5064 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u30 Z1536 30),Z6182,(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z7328 u16 16),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3868⟩⟩,⟨⟨⟨Z87,Z4450,Z87,Z87⟩,⟨(R u84 Z922 84),Z5271,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1870,Z6658,Z1870,Z1870⟩,⟨(R u56 Z2856 56),(R Z7668 u116 116),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z283,(R Z4704 u62 62),Z283,Z283⟩,⟨(R Z1142 u94 94),Z5664,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2049,(R Z6901 u16 16),Z2049,Z2049⟩,Z3337⟩,⟨⟨Z399,Z4924,Z399,Z399⟩,⟨Z1360,Z5980,Z1360,Z1360⟩,⟨(R u43 Z2246 43),(R Z7176 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3619⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R Z5115 u78 78),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u23 Z1583 23),(R (R Z6254 u16 16) u92 92),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u113 Z2510 113),(R (R Z7356 u16 16) u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z4012⟩⟩,⟨⟨⟨Z152,(R Z4505 u62 62),Z152,Z152⟩,⟨(R u84 Z1027 84),(R Z5452 u62 62),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1950,Z6727,Z1950,Z1950⟩,⟨(R u124 (R u122 Z2983 122) 124),(R (R (R Z7760 u55 55) u92 92) u116 116),(R u124 (R u122 Z2983 122) 124),(R u124 (R u122 Z2983 122) 124)⟩⟩,⟨⟨(R u23 Z317 23),(R Z4763 u78 78),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R (R u23 Z1171 23) u55 55),Z5711,(R (R u23 Z1171 23) u55 55),(R (R u23 Z1171 23) u55 55)⟩,⟨(R u56 Z2066 56),Z6940,(R u56 Z2066 56),(R u56 Z2066 56)⟩,Z3417⟩,⟨⟨Z460,Z4992,Z460,Z460⟩,⟨Z1414,Z6044,Z1414,Z1414⟩,⟨(R u109 Z2316 109),Z7232,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3710⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R (R Z5136 u62 62) u78 78),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R Z1621 u127 127),Z6318,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u49 Z2532 49),(R (R Z7392 u16 16) u55 55),(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R Z4122 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4170 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z811,(R Z5166 u78 78),Z811,Z811⟩,⟨Z1743,(R Z6430 u116 116),Z1743,Z1743⟩,⟨(R u113 Z2718 113),(R Z7498 u55 55),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z189,Z4558,Z189,Z189⟩,⟨(R u30 Z1097 30),Z5588,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1988,Z6806,Z1988,Z1988⟩,(R u109 Z3139 109)⟩,⟨⟨Z360,Z4859,Z360,Z360⟩,⟨Z1275,Z5763,Z1275,Z1275⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7012,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3496⟩,⟨⟨Z509,(R Z5027 u62 62),Z509,Z509⟩,⟨(R Z1515 u94 94),Z6116,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2356 109),(R Z7307 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4246 u62 62),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5241,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1818 107),(R Z6542 u92 92),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2783 u120 120),Z7619,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z256,(R Z4644 u62 62),Z256,Z256⟩,⟨Z1114,Z5626,Z1114,Z1114⟩,⟨Z2028,Z6856,Z2028,Z2028⟩,(R u128 (R u124 Z3303 124) 128)⟩,⟨⟨Z387,(R Z4904 u78 78),Z387,Z387⟩,⟨Z1310,(R Z5826 u62 62),Z1310,Z1310⟩,⟨(R u43 Z2222 43),(R Z7092 u55 55),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3579⟩,⟨⟨Z565,(R Z5068 u78 78),Z565,Z565⟩,⟨(R (R u30 Z1545 30) u62 62),Z6210,(R (R u30 Z1545 30) u62 62),(R (R u30 Z1545 30) u62 62)⟩,⟨(R u128 Z2475 128),(R Z7336 u16 16),(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4463 u62 62),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z927,(R Z5283 u62 62),Z927,Z927⟩,⟨(R (R Z1887 u108 108) u116 116),(R Z6674 u116 116),(R (R Z1887 u108 108) u116 116),(R (R Z1887 u108 108) u116 116)⟩,⟨(R (R u56 (R Z2864 u55 55) 56) u64 64),(R Z7675 u55 55),(R (R u56 (R Z2864 u55 55) 56) u64 64),(R (R u56 (R Z2864 u55 55) 56) u64 64)⟩⟩,⟨⟨Z292,Z4745,Z292,Z292⟩,⟨(R Z1147 u94 94),(R Z5670 u62 62),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2053,(R Z6918 u16 16),Z2053,Z2053⟩,Z3357⟩,⟨⟨Z403,Z4953,Z403,Z403⟩,⟨Z1371,Z6002,Z1371,Z1371⟩,⟨(R u45 Z2299 45),(R Z7181 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3635⟩,⟨⟨(R u45 Z622 45),(R Z5119 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u63 (R u23 Z1587 23) 63),(R Z6266 u16 16),(R u63 (R u23 Z1587 23) 63),(R u63 (R u23 Z1587 23) 63)⟩,⟨(R u113 Z2514 113),(R Z7370 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z4044 u62 62)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4514,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R (R u84 Z1039 84) u92 92) u116 116),(R Z5462 u62 62),(R (R (R u84 Z1039 84) u92 92) u116 116),(R (R (R u84 Z1039 84) u92 92) u116 116)⟩,⟨Z1962,Z6741,Z1962,Z1962⟩,⟨(R u124 (R u122 Z2987 122) 124),(R Z7803 u116 116),(R u124 (R u122 Z2987 122) 124),(R u124 (R u122 Z2987 122) 124)⟩⟩,⟨⟨Z331,(R Z4782 u62 62),Z331,Z331⟩,⟨Z1201,Z5719,Z1201,Z1201⟩,⟨Z2076,Z6955,Z2076,Z2076⟩,Z3439⟩,⟨⟨Z475,Z4996,Z475,Z475⟩,⟨(R Z1434 u20 20),Z6052,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2320 109),(R Z7249 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3735⟩,⟨⟨(R Z750 u47 47),(R Z5141 u78 78),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1625,Z6336,Z1625,Z1625⟩,⟨(R u122 (R u113 Z2556 113) 122),(R Z7418 u116 116),(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩,(R Z4138 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4196,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z821,(R Z5173 u78 78),Z821,Z821⟩,⟨Z1769,(R Z6454 u92 92),Z1769,Z1769⟩,⟨(R u113 Z2726 113),(R Z7543 u55 55),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4566,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1101,Z5598,Z1101,Z1101⟩,⟨Z1992,(R Z6819 u92 92),Z1992,Z1992⟩,(R Z3153 u127 127)⟩,⟨⟨Z369,Z4863,Z369,Z369⟩,⟨Z1286,(R Z5772 u62 62),Z1286,Z1286⟩,⟨Z2155,(R Z7022 u116 116),Z2155,Z2155⟩,Z3517⟩,⟨⟨(R u43 Z519 43),Z5042,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u30 Z1521 30),(R Z6130 u92 92),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u109 Z2361 109),(R (R Z7317 u16 16) u55 55),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4362 u62 62),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z883,Z5248,Z883,Z883⟩,⟨Z1833,Z6606,Z1833,Z1833⟩,⟨(R (R Z2834 u120 120) u127 127),(R Z7644 u92 92),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨Z265,Z4676,Z265,Z265⟩,⟨Z1125,(R Z5636 u62 62),Z1125,Z1125⟩,⟨Z2035,Z6865,Z2035,Z2035⟩,Z3317⟩,⟨⟨Z391,(R Z4910 u78 78),Z391,Z391⟩,⟨(R u30 Z1319 30),(R Z5855 u62 62),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u107 Z2232 107),(R Z7125 u55 55),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3598⟩,⟨⟨(R Z588 u16 16),(R Z5091 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1575,(R Z6234 u16 16),Z1575,Z1575⟩,⟨(R u49 Z2491 49),(R (R Z7340 u16 16) u55 55),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4474,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z970 84),(R Z5301 u62 62),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u45 Z1892 45),(R Z6692 u55 55),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u122 (R u113 Z2928 113) 122),(R (R Z7694 u55 55) u92 92),(R u122 (R u113 Z2928 113) 122),(R u122 (R u113 Z2928 113) 122)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4755 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1153 23),Z5687,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u56 Z2057 56),(R Z6924 u16 16),(R u56 Z2057 56),(R u56 Z2057 56)⟩,Z3376⟩,⟨⟨Z429,Z4961,Z429,Z429⟩,⟨Z1398,Z6014,Z1398,Z1398⟩,⟨(R u45 Z2308 45),Z7189,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3671⟩,⟨⟨(R u109 Z659 109),(R (R Z5125 u62 62) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u63 Z1591 63),(R Z6280 u16 16),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u113 Z2518 113),(R (R Z7374 u16 16) u55 55),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z4064⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4528,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u23 Z1044 23),Z5467,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1970,Z6758,Z1970,Z1970⟩,⟨(R u122 Z2991 122),(R (R Z7834 u55 55) u116 116),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z344,Z4827,Z344,Z344⟩,⟨(R u56 (R u23 Z1210 23) 56),Z5732,(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨Z2082,(R Z6966 u116 116),Z2082,Z2082⟩,Z3458⟩,⟨⟨Z484,Z5004,Z484,Z484⟩,⟨(R u30 Z1467 30),(R Z6062 u92 92),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u109 Z2324 109),(R Z7280 u55 55),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3760⟩,⟨⟨Z755,(R Z5148 u78 78),Z755,Z755⟩,⟨(R (R Z1650 u16 16) u64 64),Z6352,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2579 49),(R Z7429 u116 116),(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R Z4143 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30152 ok30152)
