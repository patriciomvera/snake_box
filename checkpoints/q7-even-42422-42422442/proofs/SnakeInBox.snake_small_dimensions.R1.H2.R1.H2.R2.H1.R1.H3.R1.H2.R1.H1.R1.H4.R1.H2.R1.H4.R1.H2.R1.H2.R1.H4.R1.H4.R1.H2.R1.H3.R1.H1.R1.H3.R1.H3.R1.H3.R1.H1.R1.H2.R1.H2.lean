import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s35191 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522833) (lf 57349) (lf 57349)) (node (lf 10478164980977407000588) (lf 1335416) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57729796874309) (lf 123158724870216) (lf 57729796874309) (lf 57729796874309)) (node (lf 106994141370981130044981282) (lf 1098966279404814348) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 40133852274697) (lf 3408201) (lf 40133852274697) (lf 40133852274697)) (node (lf 15637717129) (lf 837753097467166744) (lf 15637717129) (lf 15637717129)) (node (lf 131405666967695) (lf 882782498349154316) (lf 131405666967695) (lf 131405666967695)) (node (lf 13282196226605860028488) (lf 738678309751390228) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 17043571204103) (lf 3252619) (lf 17043571204103) (lf 17043571204103)) (node (lf 12550824083) (lf 927847081589604380) (lf 12550824083) (lf 12550824083)) (node (lf 1728659) (lf 1062972118612672548) (lf 1728659) (lf 1728659)) (node (lf 140203773485263) (lf 1071946878650023972) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 46731190509587) (lf 954852741804097566) (lf 46731190509587) (lf 46731190509587)) (node (lf 69823350956091) (lf 8265042159511796252716) (lf 69823350956091) (lf 69823350956091)) (node (lf 679963) (lf 1062977070374420584) (lf 679963) (lf 679963)) (node (lf 13872496543863466164312) (lf 8781713142954398154832) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1597579) (lf 3440925) (lf 1597579) (lf 1597579)) (node (lf 123705863954585) (lf 864770297587531792) (lf 123705863954585) (lf 123705863954585)) (node (lf 8560226109437932765320) (lf 123159127523406) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8929278100447367282850) (lf 6789167508031340363788) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13490004101) (lf 3391829) (lf 13490004101) (lf 13490004101)) (node (lf 12550758539) (lf 94568200896536) (lf 12550758539) (lf 12550758539)) (node (lf 62128917192783) (lf 1004417075643023374) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906726091) (lf 90170691403812) (lf 15906726091) (lf 15906726091))) (node (node (lf 113810124955787) (lf 3506559) (lf 113810124955787) (lf 113810124955787)) (node (lf 134152768077972) (lf 14227767324) (lf 134152768077972) (lf 134152768077972)) (node (lf 680007) (lf 116009885745194) (lf 680007) (lf 680007)) (node (lf 62129722499121) (lf 936842186350526506) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 954846693886673028) (lf 1144008871808360492) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 17181450424) (lf 105565599039546) (lf 17181450424) (lf 17181450424)) (node (lf 2056395) (lf 8781289765007005958152) (lf 2056395) (lf 2056395)) (lf 14093884496544902529118))) (node (node (node (lf 10000343173) (lf 3227943) (lf 10000343173) (lf 10000343173)) (node (lf 352291) (lf 8264916043329066860560) (lf 352291) (lf 352291)) (node (lf 59928820162629) (lf 139654083887216) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443613413) (lf 140746883989516) (lf 16443613413) (lf 16443613413))) (node (node (lf 10403045515) (lf 3473761) (lf 10403045515) (lf 10403045515)) (node (lf 3020201997) (lf 113259898847256) (lf 3020201997) (lf 3020201997)) (node (lf 123709085573325) (lf 116009483894820) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507057873101) (lf 134151156957232) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 44533509398537) (lf 1144021517400522768) (lf 44533509398537) (lf 44533509398537)) (node (lf 4362543129) (lf 7084387480700872769566) (lf 4362543129) (lf 4362543129)) (node (lf 2023647) (lf 14965784624) (lf 2023647) (lf 2023647)) (node (lf 1153054011731837160) (lf 140749836845104) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10330428896601853558792) (lf 12885426211) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 97926681115941660810297348) (lf 139650460008506) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 794719) (lf 936823494652854280) (lf 794719) (lf 794719)) (lf 141304291786976))) (node (node (node (lf 4765048839) (lf 3326265) (lf 4765048839) (lf 4765048839)) (node (lf 11611185285) (lf 109960827043856) (lf 11611185285) (lf 11611185285)) (node (lf 130305886822541) (lf 1062972116733624328) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040927463) (lf 8781713105571002810380) (lf 16040927463) (lf 16040927463))) (node (node (lf 95117487743115) (lf 3195245) (lf 95117487743115) (lf 95117487743115)) (node (lf 16040386703) (lf 864777994168942620) (lf 16040386703) (lf 16040386703)) (node (lf 123709085524113) (lf 130856850292846) (lf 123709085524113) (lf 123709085524113)) (node (lf 69826572574799) (lf 140753058922600) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 936828446616682632) (lf 1144021517937393688) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 102816351084699) (lf 8855392005370522796062) (lf 102816351084699) (lf 102816351084699)) (node (lf 8120901657) (lf 1044936275599712312) (lf 8120901657) (lf 8120901657)) (node (lf 1675405039932162148) (lf 140753326932016) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 7969822190145161576584) (lf 13825064995) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 5302198343) (lf 9371900858127027437632) (lf 5302198343) (lf 5302198343)) (node (lf 123709890896033) (lf 7674485122781442850828) (lf 123709890896033) (lf 123709890896033)) (lf 3350935)))) (node (node (node (node (lf 155659) (lf 3178773) (lf 155659) (lf 155659)) (node (lf 10551960982613777399822) (lf 17046683683) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 99135754527527676485877828) (lf 8265069198701746569292) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1876163) (lf 6789140486433576091660) (lf 1876163) (lf 1876163))) (node (node (lf 9740205143287027277830) (lf 3391821) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 127554490237064) (lf 1008889885857382424) (lf 127554490237064) (lf 127554490237064)) (node (lf 8191291231262545068174) (lf 1071979316256817164) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175145189) (lf 1044923084413141012) (lf 16175145189) (lf 16175145189))) (node (node (lf 43432789794823) (lf 3449251) (lf 43432789794823) (lf 43432789794823)) (node (lf 12416606373) (lf 918844280247222300) (lf 12416606373) (lf 12416606373)) (node (lf 102762089264516544363790356) (lf 950352991003951142) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16040911055) (lf 1153022670682914852) (lf 16040911055) (lf 16040911055))) (node (node (lf 46731190509573) (lf 10603749406) (lf 46731190509573) (lf 46731190509573)) (node (lf 4228341791) (lf 8265069181109560524844) (lf 4228341791) (lf 4228341791)) (node (lf 104576584825608356753915930) (lf 1099008066416705644) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 13872496542763149099064))) (node (node (node (lf 1089541) (lf 3440927) (lf 1089541) (lf 1089541)) (node (lf 106113677861009) (lf 1080943082922541072) (lf 106113677861009) (lf 106113677861009)) (node (lf 1663051) (lf 1008922872817385556) (lf 1663051) (lf 1663051)) (node (lf 7047258181) (lf 8707628891700623392780) (lf 7047258181) (lf 7047258181))) (node (node (lf 13490135177) (lf 3359063) (lf 13490135177) (lf 13490135177)) (node (lf 26941055131685) (lf 837753101628162072) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843418185) (lf 140752454795278) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040943787) (lf 1062939682751217700) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892837519) (lf 107212047613968) (lf 13892837519) (lf 13892837519)) (node (lf 3825623079) (lf 16107044892) (lf 3825623079) (lf 3825623079)) (node (lf 581655) (lf 950373881993625642) (lf 581655) (lf 581655)) (node (lf 13577312605488242360368) (lf 1098971775351783466) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 204823) (lf 12482723875) (lf 204823) (lf 204823)) (node (lf 140750441873568) (lf 112162668904506) (lf 140750441873568) (lf 140750441873568)) (node (lf 1810525) (lf 936836692550746120) (lf 1810525) (lf 1810525)) (lf 115457101795695841518534718))) (node (node (node (lf 11074117765) (lf 3195179) (lf 11074117765) (lf 11074117765)) (node (lf 1400995) (lf 9371720687753653223440) (lf 1400995) (lf 1400995)) (node (lf 100344237589254090412032012) (lf 1004379691844468744) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16443547813) (lf 7674674273965792755724) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624500363) (lf 3162467) (lf 13624500363) (lf 13624500363)) (node (lf 95119232770189) (lf 954846691940007960) (lf 95119232770189) (lf 95119232770189)) (node (lf 132505178595529) (lf 14161281072) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507057823917) (lf 936849888300892216) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10035389090457605734408) (lf 837759151089598488) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1405189058732695576) (lf 7379562407478526738462) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 2023575) (lf 127558314950704) (lf 2023575) (lf 2023575)) (node (lf 1153054011597586640) (lf 936856480001851440) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10330573028832560988168) (lf 1144021520621748288) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 112713432342661) (lf 109964048269376) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843423) (lf 7674674271766769500168) (lf 1843423) (lf 1843423)) (lf 1157564758318907584))) (node (node (node (lf 13355786375) (lf 3375425) (lf 13355786375) (lf 13355786375)) (node (lf 1324114368157466630) (lf 112159850332176) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8707800064226900869260) (lf 1004384090159480844) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911047) (lf 1071944681774759950) (lf 16040911047) (lf 16040911047))) (node (node (lf 112709673787525) (lf 3162479) (lf 112709673787525) (lf 112709673787525)) (node (lf 15973302414) (lf 10603446300) (lf 15973302414) (lf 15973302414)) (node (lf 8265082710607389065360) (lf 17181179999) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13503521126143666995278) (lf 6789167521225479897124) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 3422724115) (lf 109955994902556) (lf 3422724115) (lf 3422724115)) (node (lf 137451504287898) (lf 123155906297886) (lf 137451504287898) (lf 137451504287898)) (node (lf 15101272265) (lf 122609505796158) (lf 15101272265) (lf 15101272265)) (node (lf 16443547861) (lf 936849882932035640) (lf 16443547861) (lf 16443547861))) (node (node (lf 3959660571) (lf 1080980471888609364) (lf 3959660571) (lf 3959660571)) (node (lf 98531217785703672605851654) (lf 12885884992) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 141302345375905) (lf 6272559594774731063308) (lf 141302345375905) (lf 141302345375905)) (lf 3227913)))) (node (node (node (node (lf 1204357) (lf 3375385) (lf 1204357) (lf 1204357)) (node (lf 88521357582479) (lf 684626310076760080) (lf 88521357582479) (lf 88521357582479)) (node (lf 110514274869385) (lf 123158993305676) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892547) (lf 9002749775282748817420) (lf 1892547) (lf 1892547))) (node (node (lf 110510650499207) (lf 3539277) (lf 110510650499207) (lf 110510650499207)) (node (lf 10994520700901422022666) (lf 6346391613663047041048) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1712209) (lf 122606285078542) (lf 1712209) (lf 1712209)) (node (lf 1925227) (lf 140747420860436) (lf 1925227) (lf 1925227))) (node (node (lf 113809185431691) (lf 3187075) (lf 113809185431691) (lf 113809185431691)) (node (lf 16443138213) (lf 954875276826345500) (lf 16443138213) (lf 16443138213)) (node (lf 9003002018649834406084) (lf 1044957720237375526) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856946281) (lf 1153051257985663012) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10182981046451145187332) (lf 900827139401121836) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1581121) (lf 116559775957036) (lf 1581121) (lf 1581121)) (node (lf 2056413) (lf 720652915320127496) (lf 2056413) (lf 2056413)) (lf 8523833403))) (node (node (node (lf 4630585349) (lf 3178789) (lf 4630585349) (lf 4630585349)) (node (lf 864779649745617040) (lf 6346391609265000529936) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 5302214667) (lf 9372026969911710318676) (lf 5302214667) (lf 5302214667)) (node (lf 7315693605) (lf 828739301008605196) (lf 7315693605) (lf 7315693605))) (node (node (lf 2885787659) (lf 3359067) (lf 2885787659) (lf 2885787659)) (node (lf 3020251149) (lf 7822284261949826400280) (lf 3020251149) (lf 3020251149)) (node (lf 62127843418129) (lf 950352989795991572) (lf 62127843418129) (lf 62127843418129)) (node (lf 1941613) (lf 93469226172458) (lf 1941613) (lf 1941613))) (node (node (lf 26939175854093) (lf 878307490117713936) (lf 26939175854093) (lf 26939175854093)) (node (lf 4228276263) (lf 6862963501421172195358) (lf 4228276263) (lf 4228276263)) (node (lf 1827033) (lf 1062965521945559082) (lf 1827033) (lf 1827033)) (node (lf 132507192107217) (lf 1153022671085568042) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10268893331) (lf 900825489529700416) (lf 10268893331) (lf 10268893331)) (node (lf 1614019) (lf 8265096210403906191418) (lf 1614019) (lf 1614019)) (node (lf 6241820749) (lf 7231862342004387381256) (lf 6241820749) (lf 6241820749)) (lf 1153061709118619870))) (node (node (node (lf 13221798021) (lf 3244337) (lf 13221798021) (lf 13221798021)) (node (lf 1315106069726666786) (lf 9371783738148436525072) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 130306155323595) (lf 950352988990685192) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449944167) (lf 1062926485121646604) (lf 7449944167) (lf 7449944167))) (node (node (lf 24740957921293) (lf 3309923) (lf 24740957921293) (lf 24740957921293)) (node (lf 95119165653132) (lf 123155503644696) (lf 95119165653132) (lf 95119165653132)) (node (lf 132505178595473) (lf 10738098238) (lf 132505178595473) (lf 132505178595473)) (node (lf 1080994218402152620) (lf 127554087092286) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 88520417992841) (lf 954870333587488792) (lf 88520417992841) (lf 88520417992841)) (node (lf 12953526425) (lf 8265006123018195828766) (lf 12953526425) (lf 12953526425)) (node (lf 5973385289) (lf 134154579509296) (lf 5973385289) (lf 5973385289)) (node (lf 16846332147) (lf 1062963868517138480) (lf 16846332147) (lf 16846332147))) (node (node (lf 88520954912905) (lf 1008916280780783688) (lf 88520954912905) (lf 88520954912905)) (node (lf 117111747289221) (lf 7822347334334842257472) (lf 117111747289221) (lf 117111747289221)) (node (lf 1843297) (lf 7674728314962298044424) (lf 1843297) (lf 1843297)) (lf 3195139))) (node (node (node (lf 13356032135) (lf 3522881) (lf 13356032135) (lf 13356032135)) (node (lf 12416508069) (lf 1008885489422041104) (lf 12416508069) (lf 12416508069)) (node (lf 1695823) (lf 950349690724188172) (lf 1695823) (lf 1695823)) (node (lf 9076870068535266164902) (lf 882783596853985294) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 918813498284261508) (lf 3457393) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 62125695672337) (lf 94566053412892) (lf 62125695672337) (lf 62125695672337)) (node (lf 8855446076609772716176) (lf 1004396186398179364) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507192090831) (lf 8781415881189735350308) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10403094675) (lf 123156241842204) (lf 10403094675) (lf 10403094675)) (node (lf 4362559533) (lf 139648580960286) (lf 4362559533) (lf 4362559533)) (node (lf 761939) (lf 17181696062) (lf 761939) (lf 761939)) (node (lf 991351) (lf 936856480001851454) (lf 991351) (lf 991351))) (node (node (lf 10671579283) (lf 123158389522528) (lf 10671579283) (lf 10671579283)) (node (lf 13893165191) (lf 8855355999663247949896) (lf 13893165191) (lf 13893165191)) (node (lf 9445746397716005126304) (lf 765699906978791436) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3195149)))) (node (node (node (node (lf 1204359) (lf 3490073) (lf 1204359) (lf 1204359)) (node (lf 999887088878010510) (lf 9371630615761105649680) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 128106595131529) (lf 954876378753957966) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925283) (lf 7674593209172499939340) (lf 1925283) (lf 1925283))) (node (node (lf 84122371432581) (lf 3457359) (lf 84122371432581) (lf 84122371432581)) (node (lf 11611234443) (lf 86871619387416) (lf 11611234443) (lf 11611234443)) (node (lf 44535523155985) (lf 122605076348942) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449960491) (lf 8781587009179482718228) (lf 7449960491) (lf 7449960491))) (node (node (lf 10671497359) (lf 3383707) (lf 10671497359) (lf 10671497359)) (node (lf 16443187349) (lf 13690830876) (lf 16443187349) (lf 16443187349)) (node (lf 9003002017000365523092) (lf 122606955397162) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129856913457) (lf 801734195516145706) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10268876933) (lf 11543273516) (lf 10268876933) (lf 10268876933)) (node (lf 4362543153) (lf 131952938975276) (lf 4362543153) (lf 4362543153)) (node (lf 1826971) (lf 1152998479547695112) (lf 1826971) (lf 1826971)) (lf 16846315707))) (node (node (node (lf 2483200005) (lf 3309861) (lf 2483200005) (lf 2483200005)) (node (lf 8265006124671624741008) (lf 6862963493724590800912) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 15772278987) (lf 131956428636256) (lf 15772278987) (lf 15772278987)) (node (lf 15906709733) (lf 1044912086343614476) (lf 15906709733) (lf 15906709733))) (node (node (lf 9597722763) (lf 3318163) (lf 9597722763) (lf 9597722763)) (node (lf 59926672416805) (lf 7822320290746845429784) (lf 59926672416805) (lf 59926672416805)) (node (lf 62128917192721) (lf 122605479116820) (lf 62128917192721) (lf 62128917192721)) (node (lf 13429734148749317144620) (lf 101165807632432) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 44533509398543) (lf 107212048367632) (lf 44533509398543) (lf 44533509398543)) (node (lf 11437512781245633052694) (lf 8855211861385427648542) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 1728711) (lf 1099000916034355242) (lf 1728711) (lf 1728711)) (node (lf 141303419347177) (lf 97860696031280) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10671546503) (lf 954868685058244672) (lf 10671546503) (lf 10671546503)) (node (lf 46734412161093) (lf 1080966173204283450) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101305037) (lf 7674593206973476683784) (lf 15101305037) (lf 15101305037)) (lf 141304358904033))) (node (node (node (lf 2617319431) (lf 3277107) (lf 2617319431) (lf 2617319431)) (node (lf 1417381) (lf 105562780467216) (lf 1417381) (lf 1417381)) (node (lf 114912724033677) (lf 122604673810440) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927751) (lf 8707800028486463782924) (lf 7449927751) (lf 7449927751))) (node (node (lf 80999653353768227677749252) (lf 3228009) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129753983254668) (lf 10201530392) (lf 129753983254668) (lf 129753983254668)) (node (lf 132506252353741) (lf 122609506451536) (lf 132506252353741) (lf 132506252353741)) (node (lf 1080994217999302828) (lf 140750643003460) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 114909770817677) (lf 10200834072) (lf 114909770817677) (lf 114909770817677)) (node (lf 3959840811) (lf 112160789856286) (lf 3959840811) (lf 3959840811)) (node (lf 8120967257) (lf 1004410480989077554) (lf 8120967257) (lf 8120967257)) (node (lf 9224480056519836713138) (lf 1071984262045827120) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6789122479188201341064) (lf 927853686511222860) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8412634141899923931268) (lf 8265096213702441074752) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1585320401457348688) (lf 9002947931467330224136) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3285391))) (node (node (node (lf 40133315338247) (lf 3293509) (lf 40133315338247) (lf 40133315338247)) (node (lf 15637880999) (lf 1143993478646005776) (lf 15637880999) (lf 15637880999)) (node (lf 100948774286038799349235726) (lf 1004396184787566604) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 66528037642313) (lf 7674674275065304383502) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 918828891648401540) (lf 3195253) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1369155862660481040) (lf 102262634922012) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 679955) (lf 122606552858660) (lf 679955) (lf 679955)) (node (lf 16175194343) (lf 882795691481890852) (lf 16175194343) (lf 16175194343))) (node (node (lf 7748434236364146507923) (lf 139651063988252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 173727132631084) (lf 102266124582956) (lf 173727132631084) (lf 173727132631084)) (node (lf 778323) (lf 1044949469739245648) (lf 778323) (lf 778323)) (node (lf 139654554599654) (lf 140753326932030) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 12550627467) (lf 16107044899) (lf 12550627467) (lf 12550627467)) (node (lf 57729259987013) (lf 8265096218100487585864) (lf 57729259987013) (lf 57729259987013)) (node (lf 942181) (lf 882793497290637324) (lf 942181) (lf 942181)) (lf 3162383))))) (node (node (node (node (node (lf 90117) (lf 3358995) (lf 90117) (lf 90117)) (node (lf 1302559) (lf 983107) (lf 1302559) (lf 1302559)) (node (lf 44535120437257) (lf 131954818023496) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892581) (lf 140748226920460) (lf 1892581) (lf 1892581))) (node (node (lf 9739988966106397196292) (lf 3424585) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637880969) (lf 864774695634042904) (lf 15637880969) (lf 15637880969)) (node (lf 113813078204559) (lf 1004410478438940684) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175145191) (lf 87970862841876) (lf 16175145191) (lf 16175145191))) (node (node (lf 43431850270727) (lf 3375481) (lf 43431850270727) (lf 43431850270727)) (node (lf 16308986035) (lf 954868679756480540) (lf 16308986035) (lf 16308986035)) (node (lf 1744981) (lf 1071979317867429924) (lf 1744981) (lf 1744981)) (node (lf 17114718443) (lf 1098968476816900132) (lf 17114718443) (lf 17114718443))) (node (node (lf 15944596496389) (lf 954870333990141982) (lf 15944596496389) (lf 15944596496389)) (node (lf 4362592287) (lf 109962706092076) (lf 4362592287) (lf 4362592287)) (node (lf 1007691) (lf 1071984269629177960) (lf 1007691) (lf 1007691)) (node (lf 13872496543863466164280) (lf 1153052360450097232) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1335443) (lf 3522845) (lf 1335443) (lf 1335443)) (node (lf 106113677910161) (lf 900799095143366672) (lf 106113677910161) (lf 106113677910161)) (node (lf 8560262138234951729288) (lf 131955220676686) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1876069) (lf 765688906628022284) (lf 1876069) (lf 1876069))) (node (node (lf 10268844169) (lf 3424597) (lf 10268844169) (lf 10268844169)) (node (lf 15772115115) (lf 9371720692151699734552) (lf 15772115115) (lf 15772115115)) (node (lf 53331750412305) (lf 1044957718626762766) (lf 53331750412305) (lf 53331750412305)) (node (lf 15906726059) (lf 882795697656070180) (lf 15906726059) (lf 15906726059))) (node (node (lf 13892706443) (lf 3539327) (lf 13892706443) (lf 13892706443)) (node (lf 134152365310100) (lf 1144030862041055260) (lf 134152365310100) (lf 134152365310100)) (node (lf 974931) (lf 122606955511850) (lf 974931) (lf 974931)) (node (lf 62129454063665) (lf 1044928579018031146) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1237015) (lf 864793393975787578) (lf 1237015) (lf 1237015)) (node (lf 140750441873568) (lf 9371810782835944980538) (lf 140750441873568) (lf 140750441873568)) (node (lf 1663131) (lf 7674512142180183867400) (lf 1663131) (lf 1663131)) (lf 14093884496544902398014))) (node (node (node (lf 11074084997) (lf 3309863) (lf 11074084997) (lf 11074084997)) (node (lf 417827) (lf 8855211853688846254096) (lf 417827) (lf 417827)) (node (lf 44535388872717) (lf 17046683768) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676933) (lf 8707664920497642422284) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476787339) (lf 3490145) (lf 11476787339) (lf 11476787339)) (node (lf 7315234853) (lf 9371873814539030609944) (lf 7315234853) (lf 7315234853)) (node (lf 132505178595533) (lf 122606553661476) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507057873069) (lf 17181179952) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10035389073414974177288) (lf 107212584484888) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8120705081) (lf 7822257243650597011486) (lf 8120705081) (lf 8120705081)) (node (lf 1826967) (lf 116011630624816) (lf 1826967) (lf 1826967)) (node (lf 1085498367919587536) (lf 114354578505776) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10330573011789929414664) (lf 12886237248) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 97926681115943859833552900) (lf 7600959383852160712768) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 778319) (lf 1062924286098276360) (lf 778319) (lf 778319)) (lf 141304291786944))) (node (node (node (lf 9597689991) (lf 3244349) (lf 9597689991) (lf 9597689991)) (node (lf 15369347237) (lf 8265060158517142978576) (lf 15369347237) (lf 15369347237)) (node (lf 130306960629901) (lf 1071979315988381704) (lf 130306960629901) (lf 130306960629901)) (node (lf 16577798375) (lf 9003074034455920082956) (lf 16577798375) (lf 16577798375))) (node (node (lf 112709673787531) (lf 3244397) (lf 112709673787531) (lf 112709673787531)) (node (lf 11409866894) (lf 954849988058529820) (lf 11409866894) (lf 11409866894)) (node (lf 132505178546321) (lf 134154579869812) (lf 132505178546321) (lf 132505178546321)) (node (lf 69826438324303) (lf 140753327358060) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 936836693155233932) (lf 107212987154460) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 138001260109995) (lf 954849990474891294) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101272277) (lf 140752455139384) (lf 15101272277) (lf 15101272277)) (node (lf 1675403390463279188) (lf 140753461166128) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 7969822190145161560200) (lf 13825065027) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 6912811079) (lf 123158187999296) (lf 6912811079) (lf 6912811079)) (node (lf 141302345474209) (lf 1152999579327774732) (lf 141302345474209) (lf 141302345474209)) (lf 3547567)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227925) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10551960982613777367054) (lf 17046986878) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 99135164195684672269221896) (lf 8855365009061525962828) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1876131) (lf 7674584201973245181964) (lf 1876131) (lf 1876131))) (node (node (lf 9740205143287027277828) (lf 3440973) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1044936279761125512) (lf 83570937004056) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 8781650092566125297806) (lf 1099000914021089292) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15638241481) (lf 1071944682177413140) (lf 15638241481) (lf 15638241481))) (node (node (lf 9961593097067841052682) (lf 3473785) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 12416606357) (lf 954873077803057180) (lf 12416606357) (lf 12416606357)) (node (lf 102762974726248130400632852) (lf 1004396186532397094) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114718415) (lf 1062939679261179940) (lf 17114718415) (lf 17114718415))) (node (node (lf 10182728842672787832836) (lf 13087522846) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 8523341883) (lf 113261241024556) (lf 8523341883) (lf 8523341883)) (node (lf 1827037) (lf 140753327874156) (lf 1827037) (lf 1827037)) (lf 2056315))) (node (node (node (lf 872488965) (lf 3473695) (lf 872488965) (lf 872488965)) (node (lf 123705863905425) (lf 79172890492944) (lf 123705863905425) (lf 123705863905425)) (node (lf 5302231115) (lf 123159530176596) (lf 5302231115) (lf 5302231115)) (node (lf 7047258149) (lf 9002776796880513089548) (lf 7047258149) (lf 7047258149))) (node (node (lf 7379382255801213173892) (lf 3424599) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3288703019) (lf 102264782405656) (lf 3288703019) (lf 3288703019)) (node (lf 44535388905489) (lf 116009215361044) (lf 44535388905489) (lf 44535388905489)) (node (lf 16846250155) (lf 1098968479770247204) (lf 16846250155) (lf 16846250155))) (node (node (lf 7600770206283894702214) (lf 878288798419763216) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4228325415) (lf 983068) (lf 4228325415) (lf 4228325415)) (node (lf 974871) (lf 1004417077522071594) (lf 974871) (lf 974871)) (node (lf 13577312604388730732592) (lf 140748897255466) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 188435) (lf 12483584058) (lf 188435) (lf 188435)) (node (lf 1597507) (lf 8265069188806141919290) (lf 1597507) (lf 1597507)) (node (lf 6510321749) (lf 140748226887688) (lf 6510321749) (lf 6510321749)) (lf 141304358985975))) (node (node (node (lf 13221601413) (lf 3244331) (lf 13221601413) (lf 13221601413)) (node (lf 1466531) (lf 8264979093723850162192) (lf 1466531) (lf 1466531)) (node (lf 100344827939109294114947084) (lf 1004380791356112904) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15369543845) (lf 8707691942095406694412) (lf 15369543845) (lf 15369543845))) (node (node (lf 7453250302387237781643) (lf 3195235) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130303739125925) (lf 116558433779736) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912858284177) (lf 14966587440) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507057627309) (lf 140749837697080) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 79724190736521) (lf 878307490654584856) (lf 79724190736521) (lf 79724190736521)) (node (lf 1581241) (lf 7527136360068471586846) (lf 1581241) (lf 1581241)) (node (lf 9076798002143725928598) (lf 129756532932656) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1990771) (lf 1062957271447273520) (lf 1990771) (lf 1990771))) (node (node (lf 10330573028832560971784) (lf 918844288233209928) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 125908377215173) (lf 918839885153534016) (lf 125908377215173) (lf 125908377215173)) (node (lf 1827023) (lf 882780298319216648) (lf 1827023) (lf 1827023)) (lf 141303352131776))) (node (node (node (lf 10134610055) (lf 3408193) (lf 10134610055) (lf 10134610055)) (node (lf 1368199) (lf 113259361976336) (lf 1368199) (lf 1368199)) (node (lf 8707854109071898132620) (lf 87970326142988) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040911015) (lf 140748226936846) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552868493) (lf 3244399) (lf 112711552868493) (lf 112711552868493)) (node (lf 15973269646) (lf 1144001175226662940) (lf 15973269646) (lf 15973269646)) (node (lf 8855378520966094717072) (lf 17181696160) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 13503584177088541573198) (lf 7674611236765148987428) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 3422773267) (lf 109964249595932) (lf 3422773267) (lf 3422773267)) (node (lf 137451504222362) (lf 131951999451166) (lf 137451504222362) (lf 137451504222362)) (node (lf 15101272217) (lf 127558314950718) (lf 15101272217) (lf 15101272217)) (node (lf 134706416615636) (lf 1062950674377457720) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 2080595987) (lf 14228676692) (lf 2080595987) (lf 2080595987)) (node (lf 13893181639) (lf 139650862661696) (lf 13893181639) (lf 13893181639)) (node (lf 9445746397716005191888) (lf 666609713886167052) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3260681)))) (node (node (node (node (lf 1335429) (lf 3408153) (lf 1335429) (lf 1335429)) (node (lf 8191075032088930599054) (lf 7526956208386795044880) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 128107132035269) (lf 13691191372) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892515) (lf 1153011673955860492) (lf 1892515) (lf 1892515))) (node (node (lf 10268778631) (lf 3359055) (lf 10268778631) (lf 10268778631)) (node (lf 10994736881380184383522) (lf 7084261376612771282968) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 44535523156041) (lf 1004392886386851854) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449976939) (lf 140747420975124) (lf 7449976939) (lf 7449976939))) (node (node (lf 87420906365063) (lf 3219847) (lf 87420906365063) (lf 87420906365063)) (node (lf 16443138197) (lf 1008918473160097820) (lf 16443138197) (lf 16443138197)) (node (lf 8117540287063797563540) (lf 1062972118746890278) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129856946257) (lf 1062940778772693030) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10268876947) (lf 1008913530458210348) (lf 10268876947) (lf 10268876947)) (node (lf 4362592313) (lf 123156845821996) (lf 4362592313) (lf 4362592313)) (node (lf 1810587) (lf 6272523563778688778248) (lf 1810587) (lf 1810587)) (lf 17114816755))) (node (node (node (lf 1409392645) (lf 3195173) (lf 1409392645) (lf 1409392645)) (node (lf 1008894837821472912) (lf 6862900443329807499280) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13893214411) (lf 14228062292) (lf 13893214411) (lf 13893214411)) (node (lf 7852564549) (lf 76969975087116) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885804043) (lf 3391835) (lf 2885804043) (lf 2885804043)) (node (lf 7315234859) (lf 8265006119719660945432) (lf 7315234859) (lf 7315234859)) (node (lf 62128917192777) (lf 1004396185324437524) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722712109) (lf 801734202898137130) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 44531361898509) (lf 900827137522073616) (lf 44531361898509) (lf 44531361898509)) (node (lf 11437260579666500304918) (lf 7600833264370896437278) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 1777863) (lf 1071972721200316458) (lf 1777863) (lf 1777863)) (node (lf 141303419363561) (lf 1062942977796063274) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10671562903) (lf 900827140743299136) (lf 10671562903) (lf 10671562903)) (node (lf 1630403) (lf 116560715481146) (lf 1630403) (lf 1630403)) (node (lf 6241820701) (lf 7674584199774221926408) (lf 6241820701) (lf 6241820701)) (lf 1153061709118554334))) (node (node (node (lf 7231862348606289805445) (lf 3162419) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10773348923200854310916) (lf 7379562399781945344016) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 130305886871749) (lf 1004396184519131144) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986815079) (lf 8707745985290935238668) (lf 7986815079) (lf 7986815079))) (node (node (lf 42333143965709) (lf 3342691) (lf 42333143965709) (lf 42333143965709)) (node (lf 129753983303844) (lf 9371954879332323426328) (lf 129753983303844) (lf 129753983303844)) (node (lf 123709085556937) (lf 14966587454) (lf 123709085556937) (lf 123709085556937)) (node (lf 8855504637150434525356) (lf 134151156957246) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 114909770817679) (lf 1008913529116033048) (lf 114909770817679) (lf 114909770817679)) (node (lf 1531963) (lf 105563719991326) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 134155384815664) (lf 8120901717) (lf 8120901717)) (node (lf 16443662515) (lf 1071971067906097200) (lf 16443662515) (lf 16443662515))) (node (node (lf 101715631349909) (lf 1080973874818842696) (lf 101715631349909) (lf 101715631349909)) (node (lf 125907840311429) (lf 8855365002464456196160) (lf 125907840311429) (lf 125907840311429)) (node (lf 12986944728738600517712) (lf 8560226073697495678984) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3227907))) (node (node (node (lf 7305658333200028598407) (lf 3547567) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11208532105) (lf 123154966773776) (lf 11208532105) (lf 11208532105)) (node (lf 61028331806735) (lf 1004392886252634124) (lf 61028331806735) (lf 61028331806735)) (node (lf 1908841) (lf 936826793187737614) (lf 1908841) (lf 1908841))) (node (node (lf 7527046280383705464964) (lf 3482023) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62126769446929) (lf 11543085084) (lf 62126769446929) (lf 62126769446929)) (node (lf 1728595) (lf 116009482977316) (lf 1728595) (lf 1728595)) (node (lf 16175194347) (lf 1153014974101405732) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013707411) (lf 123158389325852) (lf 12013707411) (lf 12013707411)) (node (lf 4362559517) (lf 7822257251347178405932) (lf 4362559517) (lf 4362559517)) (node (lf 761931) (lf 936856480203276356) (lf 761931) (lf 761931)) (node (lf 1040503) (lf 1044942872669356094) (lf 1040503) (lf 1040503))) (node (node (lf 10671579275) (lf 15033172003) (lf 10671579275) (lf 10671579275)) (node (lf 15503777927) (lf 8265069196502723313736) (lf 15503777927) (lf 15503777927)) (node (lf 9445746397715736690848) (lf 87970325856268) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3244301)))) (node (node (node (node (lf 1597575) (lf 3522841) (lf 1597575) (lf 1597575)) (node (lf 999886538786652302) (lf 711647907975233552) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 128107132035209) (lf 116562057658446) (lf 128107132035209) (lf 128107132035209)) (node (lf 1990851) (lf 8707610877302113878028) (lf 1990851) (lf 1990851))) (node (node (lf 9731907717) (lf 3539279) (lf 9731907717) (lf 9731907717)) (node (lf 15772000427) (lf 6862963498122637312024) (lf 15772000427) (lf 15772000427)) (node (lf 53331750412361) (lf 1004403881503293454) (lf 53331750412361) (lf 53331750412361)) (node (lf 8255266859) (lf 1153052356423565332) (lf 8255266859) (lf 8255266859))) (node (node (lf 113810124972175) (lf 3408255) (lf 113810124972175) (lf 113810124972175)) (node (lf 16443023509) (lf 1144026463994478620) (lf 16443023509) (lf 16443023509)) (node (lf 729159) (lf 950357389318963242) (lf 729159) (lf 729159)) (node (lf 62129856716849) (lf 828755793683021866) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117108257235077) (lf 13087637548) (lf 117108257235077) (lf 117108257235077)) (node (lf 1441187619047669808) (lf 11543707692) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1728715) (lf 6051171642093026263048) (lf 1728715) (lf 1728715)) (lf 16846250171))) (node (node (node (lf 4630683653) (lf 3326245) (lf 4630683653) (lf 4630683653)) (node (lf 1008911880453030032) (lf 7379472327789397770256) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 13893197963) (lf 15033368672) (lf 13893197963) (lf 13893197963)) (node (lf 16443580645) (lf 1062926485121531916) (lf 16443580645) (lf 16443580645))) (node (node (lf 10403029131) (lf 3375457) (lf 10403029131) (lf 10403029131)) (node (lf 3288702989) (lf 109961363914776) (lf 3288702989) (lf 3288702989)) (node (lf 101553901350691461298454544) (lf 1004410478975811604) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 110016382146554406048989228) (lf 10737926192) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 26939175837705) (lf 9663963152) (lf 26939175837705) (lf 26939175837705)) (node (lf 11437512784544570589206) (lf 774706005379743774) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 2023635) (lf 140751649718314) (lf 2023635) (lf 2023635)) (node (lf 132507057856721) (lf 1062947375842476080) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 711652314142883974) (lf 954868679756505152) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 55530505183301) (lf 131953878499386) (lf 55530505183301) (lf 55530505183301)) (node (lf 14832804045) (lf 765686706665242632) (lf 14832804045) (lf 14832804045)) (lf 141304358904001))) (node (node (node (lf 4764803079) (lf 3359031) (lf 4764803079) (lf 4764803079)) (node (lf 11611185285) (lf 7527172381168909221904) (lf 11611185285) (lf 11611185285)) (node (lf 130306960662733) (lf 950373879711924232) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449927719) (lf 8781587004781436207116) (lf 7449927719) (lf 7449927719))) (node (node (lf 81000834017446539126980612) (lf 3309929) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11476983951) (lf 1143997876692516888) (lf 11476983951) (lf 11476983951)) (node (lf 123709085556881) (lf 127554087092307) (lf 123709085556881) (lf 123709085556881)) (node (lf 1957999) (lf 1044949473497514064) (lf 1957999) (lf 1957999))) (node (node (lf 114909770817673) (lf 10939990040) (lf 114909770817673) (lf 114909770817673)) (node (lf 3959840795) (lf 113260301500446) (lf 3959840795) (lf 3959840795)) (node (lf 6510288921) (lf 122607895035960) (lf 6510288921) (lf 6510288921)) (node (lf 2007157) (lf 140753058463792) (lf 2007157) (lf 2007157))) (node (node (lf 7969714099905612644488) (lf 954875284275494988) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8412670170696942895236) (lf 8855392024062220468288) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1585320401457315920) (lf 1153035862943596552) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3293443))) (node (node (node (lf 13745036271621) (lf 3342661) (lf 13745036271621) (lf 13745036271621)) (node (lf 15637733513) (lf 139647641436176) (lf 15637733513) (lf 15637733513)) (node (lf 100949364644900102929465358) (lf 116007872364556) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13282196226605860044900) (lf 936826793187852302) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1171471) (lf 3277173) (lf 1171471) (lf 1171471)) (node (lf 11216124835161333661712) (lf 12482723868) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1745107) (lf 1004417077119418404) (lf 1745107) (lf 1745107)) (node (lf 140203907735759) (lf 936838887815643172) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1220629) (lf 878307491057238046) (lf 1220629) (lf 1220629)) (node (lf 173726729863196) (lf 9371783753541599313964) (lf 173726729863196) (lf 173726729863196)) (node (lf 778267) (lf 1062972121565462608) (lf 778267) (lf 778267)) (node (lf 66528440393785) (lf 8707908152260916215888) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 837756402512576650) (lf 16107462768) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 40136939708425) (lf 954873080219074632) (lf 40136939708425) (lf 40136939708425)) (node (lf 876647) (lf 936836692819181580) (lf 876647) (lf 876647)) (lf 3375377))))) (node (node (node (node (node (lf 155653) (lf 3424531) (lf 155653) (lf 155653)) (node (lf 10551960965571011592206) (lf 1597560) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57729259970569) (lf 13422755912) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925349) (lf 6272631652368769122316) (lf 1925349) (lf 1925349))) (node (node (lf 9740205138888510980100) (lf 3457353) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 101166211170440) (lf 918817891967795224) (lf 101166211170440) (lf 101166211170440)) (node (lf 131405532717199) (lf 936825693877698572) (lf 131405532717199) (lf 131405532717199)) (node (lf 15638257865) (lf 882793497827508244) (lf 15638257865) (lf 15638257865))) (node (node (lf 43432789811215) (lf 3408249) (lf 43432789811215) (lf 43432789811215)) (node (lf 16308920467) (lf 1080969471201902620) (lf 16308920467) (lf 16308920467)) (node (lf 64327135043605) (lf 140751649669156) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203773452495) (lf 140748494602276) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 46731190542357) (lf 10603487262) (lf 46731190542357) (lf 46731190542357)) (node (lf 8523358271) (lf 112161729380396) (lf 8523358271) (lf 8523358271)) (node (lf 614427) (lf 1099005867393450088) (lf 614427) (lf 614427)) (node (lf 13872496543863466033208) (lf 8781713156148537688168) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1597587) (lf 3359007) (lf 1597587) (lf 1597587)) (node (lf 123705863954577) (lf 918813493921284112) (lf 123705863954577) (lf 123705863954577)) (node (lf 8560262142083443769480) (lf 13825409102) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315726437) (lf 7231889365801174908940) (lf 7315726437) (lf 7315726437))) (node (node (lf 110511187435657) (lf 3473749) (lf 110511187435657) (lf 110511187435657)) (node (lf 8633913990596238000266) (lf 7822257240352062128152) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62127843434513) (lf 1062972117136277518) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846282987) (lf 936838893184614436) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671480967) (lf 107212584542232) (lf 10671480967) (lf 10671480967)) (node (lf 134152767963284) (lf 123153356161052) (lf 134152767963284) (lf 134152767963284)) (node (lf 679959) (lf 950367284923760682) (lf 679959) (lf 679959)) (node (lf 13577312605488510992464) (lf 1062942977795948586) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2080579607) (lf 954865386523361338) (lf 2080579607) (lf 2080579607)) (node (lf 17181450400) (lf 7822320309438543102010) (lf 17181450400) (lf 17181450400)) (node (lf 2056347) (lf 87970057535496) (lf 2056347) (lf 2056347)) (lf 14093884496544365527102))) (node (node (node (lf 13221568645) (lf 3326247) (lf 13221568645) (lf 13221568645)) (node (lf 1351843) (lf 774698308798349328) (lf 1351843) (lf 1351843)) (node (lf 59928551661581) (lf 122606553030692) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906676901) (lf 828739301411323916) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624270987) (lf 3514795) (lf 13624270987) (lf 13624270987)) (node (lf 59926403915789) (lf 8265096191712208519192) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912858316945) (lf 116009886548010) (lf 114912858316945) (lf 114912858316945)) (node (lf 130307900154029) (lf 97867272798258) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10035389090457605750796) (lf 878288798956634136) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 8120639513) (lf 102265185058846) (lf 8120639513) (lf 8120639513)) (node (lf 2023623) (lf 122608700391472) (lf 2023623) (lf 2023623)) (node (lf 1153054011731837136) (lf 129749620342832) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10330573028832560988180) (lf 12885450816) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 117111747322053) (lf 7822320312737077985344) (lf 117111747322053) (lf 117111747322053)) (node (lf 1040479) (lf 140746615554056) (lf 1040479) (lf 1040479)) (lf 141304291655872))) (node (node (node (lf 10134560903) (lf 3277117) (lf 10134560903) (lf 10134560903)) (node (lf 15369281669) (lf 8855355968876922372112) (lf 15369281669) (lf 15369281669)) (node (lf 8707854109071898132676) (lf 1099000913752653832) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638257863) (lf 1153051256375050252) (lf 15638257863) (lf 15638257863))) (node (node (lf 112711552835723) (lf 3260781) (lf 112711552835723) (lf 112711552835723)) (node (lf 15973302438) (lf 1008893184392282140) (lf 15973302438) (lf 15973302438)) (node (lf 132506252353681) (lf 134155385176180) (lf 132506252353681) (lf 132506252353681)) (node (lf 69826438291535) (lf 140753864228980) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 936836693155233928) (lf 102265520603164) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 102816283967642) (lf 116558836432926) (lf 102816283967642) (lf 102816283967642)) (node (lf 14564368585) (lf 122608700391486) (lf 14564368585) (lf 14564368585)) (node (lf 1675405039932047444) (lf 140753863868464) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 1269787) (lf 13826023502) (lf 1269787) (lf 1269787)) (node (lf 4899528711) (lf 9371954901322555981888) (lf 4899528711) (lf 4899528711)) (node (lf 123709622460577) (lf 720657313635139596) (lf 123709622460577) (lf 123709622460577)) (lf 3178761)))) (node (node (node (node (lf 1106053) (lf 3277077) (lf 1106053) (lf 1106053)) (node (lf 86441664369572064459407374) (lf 17046683715) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 99135754527527676485877768) (lf 116561923440716) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1925351) (lf 8560027917512914272268) (lf 1925351) (lf 1925351))) (node (node (lf 84122371432583) (lf 3457357) (lf 84122371432583) (lf 84122371432583)) (node (lf 127555698213000) (lf 10200776728) (lf 127555698213000) (lf 127555698213000)) (node (lf 8781650092566125265038) (lf 140752454778892) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175145161) (lf 765693303735009300) (lf 16175145161) (lf 16175145161))) (node (node (lf 87420906365067) (lf 3506553) (lf 87420906365067) (lf 87420906365067)) (node (lf 16443187379) (lf 13422362652) (lf 16443187379) (lf 16443187379)) (node (lf 134705007206549) (lf 122606686961702) (lf 134705007206549) (lf 134705007206549)) (node (lf 9372026984762366017742) (lf 140748494716964) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10182981044251920580612) (lf 1144001175226966046) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 69823216705567) (lf 9371873825534146887724) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810643) (lf 140753462091886) (lf 1810643) (lf 1810643)) (lf 8523833459))) (node (node (node (lf 1409359877) (lf 3490079) (lf 1409359877) (lf 1409359877)) (node (lf 123708011454617) (lf 9663905808) (lf 123708011454617) (lf 123708011454617)) (node (lf 7181279307) (lf 1080980466855444564) (lf 7181279307) (lf 7181279307)) (node (lf 7852630117) (lf 1153014972490792972) (lf 7852630117) (lf 7852630117))) (node (node (lf 1138699) (lf 3490135) (lf 1138699) (lf 1138699)) (node (lf 26941055131661) (lf 7527136356769936703512) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192781) (lf 122606285127700) (lf 62128917192781) (lf 62128917192781)) (node (lf 15772246187) (lf 140748495519780) (lf 15772246187) (lf 15772246187))) (node (node (lf 1187857) (lf 878296495001272336) (lf 1187857) (lf 1187857)) (node (lf 4228325399) (lf 139646433427484) (lf 4228325399) (lf 4228325399)) (node (lf 103367511432038938879508502) (lf 1044951123436044330) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507192107241) (lf 7674674290458467172394) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 253975) (lf 12482797626) (lf 253975) (lf 253975)) (node (lf 565315) (lf 113262180548666) (lf 565315) (lf 565315)) (node (lf 6510321741) (lf 6272631650169745866760) (lf 6510321741) (lf 6510321741)) (lf 141304358953199))) (node (node (node (lf 11074183301) (lf 3178801) (lf 11074183301) (lf 11074183301)) (node (lf 1351717) (lf 837748703581650960) (lf 1351717) (lf 1351717)) (node (lf 100344827939107644646129676) (lf 1004384089891045384) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9003074085041038983332) (lf 1153022669072302092) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1155085) (lf 3228003) (lf 1155085) (lf 1155085)) (node (lf 130303739125901) (lf 9371900836136794882072) (lf 130303739125901) (lf 130303739125901)) (node (lf 132506252353743) (lf 101165807853624) (lf 132506252353743) (lf 132506252353743)) (node (lf 130307497500845) (lf 107762877497406) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 88520417992845) (lf 900827138058944536) (lf 88520417992845) (lf 88520417992845)) (node (lf 12953526425) (lf 7600923336363444011038) (lf 12953526425) (lf 12953526425)) (node (lf 1777753) (lf 129757338239024) (lf 1777753) (lf 1777753)) (node (lf 7852679219) (lf 140750642249776) (lf 7852679219) (lf 7852679219))) (node (node (lf 84122774184073) (lf 927851487487967304) (lf 84122774184073) (lf 84122774184073)) (node (lf 117111478853765) (lf 112163071557696) (lf 117111478853765) (lf 117111478853765)) (node (lf 2089183) (lf 936823494652968968) (lf 2089183) (lf 2089183)) (lf 3162371))) (node (node (node (lf 11208351879) (lf 3440961) (lf 11208351879) (lf 11208351879)) (node (lf 1892519) (lf 116557896908816) (lf 1892519) (lf 1892519)) (node (lf 8707854107422429315212) (lf 116009215295500) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577781927) (lf 738668407435853838) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552835717) (lf 3285391) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737416605713) (lf 1008900880973791260) (lf 35737416605713) (lf 35737416605713)) (node (lf 8855446076609906966672) (lf 1004393987374891044) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 13503584177088541540430) (lf 8560054952304818077732) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 82814444134824463330082835) (lf 116559171977244) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1126002723126591642) (lf 9372026940224896368670) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14564270233) (lf 129757338239038) (lf 14564270233) (lf 14564270233)) (node (lf 2023543) (lf 140749836894264) (lf 2023543) (lf 2023543))) (node (node (lf 2080595979) (lf 1144030866671910996) (lf 2080595979) (lf 2080595979)) (node (lf 13490512007) (lf 7600977402648716738632) (lf 13490512007) (lf 13490512007)) (node (lf 8302034753247350751392) (lf 8707529812508821061644) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3293449)))) (node (node (node (node (lf 1597573) (lf 3424537) (lf 1597573) (lf 1597573)) (node (lf 999887088878043286) (lf 684626316250775568) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 114912455598217) (lf 139651667968076) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990891) (lf 747674507178983436) (lf 1990891) (lf 1990891))) (node (node (lf 110511187370119) (lf 3408207) (lf 110511187370119) (lf 110511187370119)) (node (lf 10994736873683535806474) (lf 7822131139562495524888) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 53331750412365) (lf 950352989393338382) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315742763) (lf 7674728321559367811092) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731956871) (lf 3416479) (lf 9731956871) (lf 9731956871)) (node (lf 12416491669) (lf 1080976068271767580) (lf 12416491669) (lf 12416491669)) (node (lf 9003002018649834406036) (lf 1071979318001647654) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856946225) (lf 140748628820006) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117108257235091) (lf 11543085091) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362592305) (lf 9371954890327439704108) (lf 4362592305) (lf 4362592305)) (node (lf 1827019) (lf 630578717843881992) (lf 1827019) (lf 1827019)) (lf 17114816747))) (node (node (node (lf 2483134469) (lf 3227941) (lf 2483134469) (lf 2483134469)) (node (lf 1008911880453079192) (lf 86871082516496) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 15772262603) (lf 1144030862041350228) (lf 15772262603) (lf 15772262603)) (node (lf 7852564517) (lf 882782497342357516) (lf 7852564517) (lf 7852564517))) (node (node (lf 2885902347) (lf 3440987) (lf 2885902347) (lf 2885902347)) (node (lf 3288703013) (lf 864774699392434200) (lf 3288703013) (lf 3288703013)) (node (lf 53331750363153) (lf 116008409235476) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129722662989) (lf 93469226287146) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 26939175854089) (lf 918841536031588368) (lf 26939175854089) (lf 26939175854089)) (node (lf 11437512784544570687526) (lf 7822194193255813709854) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 2023641) (lf 1071979318270083114) (lf 2023641) (lf 2023641)) (node (lf 132507192074449) (lf 8707908131370195288106) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10268893319) (lf 918841539252813888) (lf 10268893319) (lf 10268893319)) (node (lf 1663171) (lf 1008908579166224442) (lf 1663171) (lf 1663171)) (node (lf 6241755165) (lf 8707601867903835865096) (lf 6241755165) (lf 6241755165)) (lf 1153061708850118878))) (node (node (node (lf 1105927) (lf 3195187) (lf 1105927) (lf 1105927)) (node (lf 1315106069256880132) (lf 7527136352371890192400) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 130305886871693) (lf 122604673695752) (lf 130305886871693) (lf 130305886871693)) (node (lf 7047274567) (lf 1153029266142167052) (lf 7047274567) (lf 7047274567))) (node (node (lf 42334217707533) (lf 3178857) (lf 42334217707533) (lf 42334217707533)) (node (lf 1062944631225090188) (lf 1080947481506611224) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132505178579145) (lf 116011631378500) (lf 132505178579145) (lf 132505178579145)) (node (lf 1080994218401956012) (lf 17181179966) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 88520417976457) (lf 1080971123154092056) (lf 88520417976457) (lf 88520417976457)) (node (lf 4228341811) (lf 9371810767442782191646) (lf 4228341811) (lf 4228341811)) (node (lf 5973385241) (lf 17181597744) (lf 5973385241) (lf 5973385241)) (node (lf 16577880243) (lf 140751447654448) (lf 16577880243) (lf 16577880243))) (node (node (lf 101715631349897) (lf 13423370312) (lf 101715631349897) (lf 101715631349897)) (node (lf 8412670172896167502018) (lf 113262583201856) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 12986944728738600517712) (lf 8707800026287440527368) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3252619))) (node (node (node (lf 1122313) (lf 3195205) (lf 1122313) (lf 1122313)) (node (lf 15637733541) (lf 131951059927056) (lf 15637733541) (lf 15637733541)) (node (lf 61028197523471) (lf 1004393985764278284) (lf 61028197523471) (lf 61028197523471)) (node (lf 66527500755017) (lf 7674647253467540111374) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 918828891648401546) (lf 3506545) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1369129474381414416) (lf 1144008871808172060) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 696403) (lf 122606552743972) (lf 696403) (lf 696403)) (node (lf 140203907735783) (lf 828752495148138532) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12013723795) (lf 1335324) (lf 12013723795) (lf 12013723795)) (node (lf 3959791645) (lf 8855274919476792344620) (lf 3959791645) (lf 3959791645)) (node (lf 1007709) (lf 1062972120760156228) (lf 1007709) (lf 1007709)) (node (lf 17114783987) (lf 1044949469739221054) (lf 17114783987) (lf 17114783987))) (node (node (lf 12550660251) (lf 15033720928) (lf 12550660251) (lf 12550660251)) (node (lf 8486430125394151096454) (lf 8855365006862502707272) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 843877) (lf 828750301762093068) (lf 843877) (lf 843877)) (lf 3260685)))) (node (node (node (node (lf 1204363) (lf 3375389) (lf 1204363) (lf 1204363)) (node (lf 88521357598865) (lf 774698303697944592) (lf 88521357598865) (lf 88521357598865)) (node (lf 8560262142083443769540) (lf 9371900865823608832078) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1990819) (lf 765688905688498188) (lf 1990819) (lf 1990819))) (node (node (lf 110510650499205) (lf 3293521) (lf 110510650499205) (lf 110510650499205)) (node (lf 102815948431499) (lf 8264916047727113371672) (lf 102815948431499) (lf 102815948431499)) (node (lf 62127843434569) (lf 122605076463630) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040960235) (lf 765702107344224292) (lf 16040960235) (lf 16040960235))) (node (node (lf 13892722831) (lf 3441023) (lf 13892722831) (lf 13892722831)) (node (lf 101167016476820) (lf 13825064988) (lf 101167016476820) (lf 101167016476820)) (node (lf 974937) (lf 950360687853895722) (lf 974937) (lf 974937)) (node (lf 62129722695761) (lf 93462649503786) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14295441557) (lf 1144008871808172067) (lf 14295441557) (lf 14295441557)) (node (lf 141300197695649) (lf 1144008871808794668) (lf 141300197695649) (lf 141300197695649)) (node (lf 2056403) (lf 639585917098639368) (lf 2056403) (lf 2056403)) (lf 1144052310303654074))) (node (node (node (lf 4630814725) (lf 3162407) (lf 4630814725) (lf 4630814725)) (node (lf 303139) (lf 7527046280379342618640) (lf 303139) (lf 303139)) (node (lf 8634004080183119200394) (lf 139653010145376) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638241477) (lf 1071933684510490636) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476770955) (lf 3408225) (lf 11476770955) (lf 11476770955)) (node (lf 7315267629) (lf 112160387203096) (lf 7315267629) (lf 7315267629)) (node (lf 101553901350691461164236816) (lf 1044957719029415956) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13429720636300764741676) (lf 114359947362352) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 44531361882121) (lf 10939924496) (lf 44531361882121) (lf 44531361882121)) (node (lf 11437512784544167936022) (lf 94568603549726) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 1728663) (lf 122607492284464) (lf 1728663) (lf 1728663)) (node (lf 141303419347153) (lf 936849882931986480) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1253401) (lf 1008913531800387648) (lf 1253401) (lf 1253401)) (node (lf 42336097181701) (lf 12483231802) (lf 42336097181701) (lf 42336097181701)) (node (lf 123160135106764) (lf 7674611221371986198536) (lf 123160135106764) (lf 123160135106764)) (lf 141304358772929))) (node (node (node (lf 2617368583) (lf 3424567) (lf 2617368583) (lf 2617368583)) (node (lf 1351813) (lf 8265042144118633463824) (lf 1351813) (lf 1351813)) (node (lf 130306155323533) (lf 1004417075240370184) (lf 130306155323533) (lf 130306155323533)) (node (lf 7986798631) (lf 1153035863212032012) (lf 7986798631) (lf 7986798631))) (node (node (lf 81000834017453136196747268) (lf 3342697) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16040419495) (lf 139648178307096) (lf 16040419495) (lf 16040419495)) (node (lf 132505178579089) (lf 127558315409512) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856929871) (lf 1098992669026058320) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 720655664502898824) (lf 10201096216) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8254873651) (lf 9371873817837565493278) (lf 8254873651) (lf 8254873651)) (node (lf 8120901705) (lf 936849883133509688) (lf 8120901705) (lf 8120901705)) (node (lf 66528306159701) (lf 1071986461069115440) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 7969822190145161576596) (lf 1080976073842098252) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8412670172895966150788) (lf 954868682172563520) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123709890961569) (lf 720654015100207116) (lf 123709890961569) (lf 123709890961569)) (lf 3318163))) (node (node (node (lf 40133315338245) (lf 3342663) (lf 40133315338245) (lf 40133315338245)) (node (lf 12416491657) (lf 711652306021744664) (lf 12416491657) (lf 12416491657)) (node (lf 100949364644900102929432590) (lf 122604942131212) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13282160193960349040712) (lf 140747018321934) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 17043571204107) (lf 3309941) (lf 17043571204107) (lf 17043571204107)) (node (lf 1466419) (lf 900825483422728220) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 1044957720103157796) (lf 1728707) (lf 1728707)) (node (lf 17114734831) (lf 1044925280483147812) (lf 17114734831) (lf 17114734831))) (node (node (lf 15944596496403) (lf 900827138461597726) (lf 15944596496403) (lf 15944596496403)) (node (lf 4362592315) (lf 105564659515436) (lf 4362592315) (lf 4362592315)) (node (lf 680011) (lf 1071979320820219984) (lf 680011) (lf 680011)) (node (lf 66528440295481) (lf 8781695128555888640080) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1946329101) (lf 16107724912) (lf 1946329101) (lf 1946329101)) (node (lf 57729796874311) (lf 116561655005256) (lf 57729796874311) (lf 57729796874311)) (node (lf 942183) (lf 1062937482385784844) (lf 942183) (lf 942183)) (lf 3440913))))) (node (node (node (node (node (lf 90119) (lf 3522835) (lf 90119) (lf 90119)) (node (lf 10551960982613777399830) (lf 139651063988344) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57729796874249) (lf 139651399532616) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990885) (lf 738667307924226060) (lf 1990885) (lf 1990885))) (node (node (lf 9740205143286557491204) (lf 3375437) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 127555698213028) (lf 954846689523630104) (lf 127555698213028) (lf 127555698213028)) (node (lf 8781650092566125297862) (lf 1044957718492545036) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132506789388489) (lf 936836693356052500) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 43432789794827) (lf 3424633) (lf 43432789794827) (lf 43432789794827)) (node (lf 1089973376418857106) (lf 12885426204) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 102762974726248130400632900) (lf 140752454975524) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114718439) (lf 828752495550857252) (lf 17114718439) (lf 17114718439))) (node (node (lf 46730922074117) (lf 10940039198) (lf 46730922074117) (lf 46730922074117)) (node (lf 69823350956063) (lf 9371864818334892130348) (lf 69823350956063) (lf 69823350956063)) (node (lf 1007643) (lf 1071986468652433516) (lf 1007643) (lf 1007643)) (node (lf 13872496543862660726840) (lf 1153052362060709992) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 7158066364012550996100) (lf 3408159) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123708011454623) (lf 1008885487810871312) (lf 123708011454623) (lf 123708011454623)) (node (lf 8560262142083443753096) (lf 139651802185806) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7852597349) (lf 8560054939110678544396) (lf 7852597349) (lf 7852597349))) (node (node (lf 13490069641) (lf 3539285) (lf 13490069641) (lf 13490069641)) (node (lf 1417261) (lf 8264979098121896673304) (lf 1417261) (lf 1417261)) (node (lf 53331750395977) (lf 1071979316391034894) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040943819) (lf 1044925284241702948) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892706439) (lf 878285499884830736) (lf 13892706439) (lf 13892706439)) (node (lf 4228325427) (lf 15033171996) (lf 4228325427) (lf 4228325427)) (node (lf 974919) (lf 1004410480452206634) (lf 974919) (lf 974919)) (node (lf 13577312605488510795824) (lf 1071950177184907306) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1677910023) (lf 954870335869190202) (lf 1677910023) (lf 1677910023)) (node (lf 140750441873568) (lf 109963645616186) (lf 140750441873568) (lf 140750441873568)) (node (lf 9224371956932425629850) (lf 882793497022201864) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 14093884494345342271550))) (node (node (node (lf 10000375941) (lf 3162411) (lf 10000375941) (lf 10000375941)) (node (lf 1368227) (lf 94567664025616) (lf 1368227) (lf 1368227)) (node (lf 100344827939109294114947140) (lf 116009886015530) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16443547845) (lf 7231952416195958210572) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476885643) (lf 3539297) (lf 11476885643) (lf 11476885643)) (node (lf 7315234829) (lf 8855392002071987912728) (lf 7315234829) (lf 7315234829)) (node (lf 123709085573321) (lf 122606956314666) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507057823949) (lf 101165807681592) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10035389090457605750792) (lf 878296495538143256) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 66524816023577) (lf 9371783745845017919518) (lf 66524816023577) (lf 66524816023577)) (node (lf 1630359) (lf 122609505796144) (lf 1630359) (lf 1630359)) (node (lf 1153054011731804368) (lf 17180377136) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 84628054252196339615170568) (lf 13087801408) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 125907840344261) (lf 8855337980866691924032) (lf 125907840344261) (lf 125907840344261)) (node (lf 778271) (lf 7674647250169005228040) (lf 778271) (lf 778271)) (lf 1157564758318907584))) (node (node (node (lf 11208302727) (lf 3350935) (lf 11208302727) (lf 11208302727)) (node (lf 1368103) (lf 918813496874467344) (lf 1368103) (lf 1368103)) (node (lf 8117504253868195217548) (lf 1004380791624548364) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15638257831) (lf 1153002877996924942) (lf 15638257831) (lf 15638257831))) (node (node (lf 95117487743109) (lf 3342701) (lf 95117487743109) (lf 95117487743109)) (node (lf 130853293572238) (lf 86869471903772) (lf 130853293572238) (lf 130853293572238)) (node (lf 8855446076609906966728) (lf 17181179987) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 13503584177088541573222) (lf 765702099828031524) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 936836693155217544) (lf 107215269134364) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 137451504287914) (lf 9371900839435329765406) (lf 137451504287914) (lf 137451504287914)) (node (lf 14564368537) (lf 114354779979838) (lf 14564368537) (lf 14564368537)) (node (lf 16443662549) (lf 8707691962986127622194) (lf 16443662549) (lf 16443662549))) (node (node (lf 2080612379) (lf 1080980469741125716) (lf 2080612379) (lf 2080612379)) (node (lf 5302181895) (lf 131954281152576) (lf 5302181895) (lf 5302181895)) (node (lf 141302345441441) (lf 6051198665889813790732) (lf 141302345441441) (lf 141302345441441)) (lf 3211529)))) (node (node (node (node (lf 1138821) (lf 3293461) (lf 1138821) (lf 1138821)) (node (lf 88521357615247) (lf 17047249022) (lf 88521357615247) (lf 88521357615247)) (node (lf 99135754527527676485861384) (lf 8855446073854818779212) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1990887) (lf 8707601870102859120652) (lf 1990887) (lf 1990887))) (node (node (lf 9731907719) (lf 3490125) (lf 9731907719) (lf 9731907719)) (node (lf 127555698196616) (lf 1143997876691763224) (lf 127555698196616) (lf 127555698196616)) (node (lf 8781650092016033906830) (lf 1004384090293698574) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1080992019110461640) (lf 1062930883168043028) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9731956875) (lf 3539321) (lf 9731956875) (lf 9731956875)) (node (lf 12013838485) (lf 1144024264971190300) (lf 12013838485) (lf 12013838485)) (node (lf 134704470204565) (lf 1004417077253636134) (lf 134704470204565) (lf 134704470204565)) (node (lf 1974385) (lf 8707800041680603316260) (lf 1974385) (lf 1974385))) (node (node (lf 10182981046450943836164) (lf 1144021518340046878) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 8523341855) (lf 8265096202707324796972) (lf 8523341855) (lf 8523341855)) (node (lf 1810635) (lf 5239505895649074839560) (lf 1810635) (lf 1810635)) (lf 8523833451))) (node (node (node (lf 2483101701) (lf 3522847) (lf 2483101701) (lf 2483101701)) (node (lf 123708011454609) (lf 1143993478645252112) (lf 123708011454609) (lf 123708011454609)) (node (lf 5167996939) (lf 131955623329876) (lf 5167996939) (lf 5167996939)) (node (lf 7315693637) (lf 801717702841729036) (lf 7315693637) (lf 7315693637))) (node (node (lf 1006739467) (lf 3539287) (lf 1006739467) (lf 1006739467)) (node (lf 3020251173) (lf 7600923333064909127704) (lf 3020251173) (lf 3020251173)) (node (lf 53331750395921) (lf 1004392886789505044) (lf 53331750395921) (lf 53331750395921)) (node (lf 9224444023324234301610) (lf 91270203031590) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9346855575561) (lf 864780748316999696) (lf 9346855575561) (lf 9346855575561)) (node (lf 7986470969) (lf 17046683676) (lf 7986470969) (lf 7986470969)) (node (lf 1777875) (lf 1044957720505810986) (lf 1777875) (lf 1777875)) (node (lf 141303419363565) (lf 8707691958588081111082) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 188423) (lf 13087752250) (lf 188423) (lf 188423)) (node (lf 581699) (lf 9371873833230728282170) (lf 581699) (lf 581699)) (node (lf 6510321693) (lf 738665108900970504) (lf 6510321693) (lf 6510321693)) (lf 9445881521099734106334))) (node (node (node (lf 13221666949) (lf 3211569) (lf 13221666949) (lf 13221666949)) (node (lf 1315075282931302404) (lf 102264245534736) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 100344827939109294114897932) (lf 1004392885984198664) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1892455) (lf 936825693676224524) (lf 1892455) (lf 1892455))) (node (node (lf 15944059559941) (lf 3260771) (lf 15944059559941) (lf 15944059559941)) (node (lf 130303739076749) (lf 1008889887468552216) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085573265) (lf 116010826072120) (lf 123709085573265) (lf 123709085573265)) (node (lf 1080994218402152652) (lf 114359947362366) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 114908697059469) (lf 918841536568459288) (lf 114908697059469) (lf 114908697059469)) (node (lf 1515673) (lf 7822284265248361283614) (lf 1515673) (lf 1515673)) (node (lf 6510288981) (lf 130856849883184) (lf 6510288981) (lf 6510288981)) (node (lf 16577896691) (lf 1044949469739221040) (lf 16577896691) (lf 16577896691))) (node (node (lf 88520954929289) (lf 954873085252239432) (lf 88520954929289) (lf 88520954929289)) (node (lf 125908377247941) (lf 9371864829330008408128) (lf 125908377247941) (lf 125908377247941)) (node (lf 1826975) (lf 1044909887320473608) (lf 1826975) (lf 1826975)) (lf 3187075))) (node (node (node (lf 13355835527) (lf 3506497) (lf 13355835527) (lf 13355835527)) (node (lf 15503515783) (lf 8855446040869469945872) (lf 15503515783) (lf 15503515783)) (node (lf 8707854109071898083468) (lf 122606285062156) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15503777959) (lf 7674584203072756809742) (lf 15503777959) (lf 15503777959))) (node (node (lf 774698310208405636) (lf 3375473) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62126769446957) (lf 1080958476085461020) (lf 62126769446957) (lf 62126769446957)) (node (lf 8855446076609906933904) (lf 950352990869733412) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 140203907735787) (lf 8707628904894762926116) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10134659219) (lf 116561319460892) (lf 10134659219) (lf 10134659219)) (node (lf 1126002723126591642) (lf 10604183582) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1008925627771322520) (lf 130856849883198) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 8523817079) (lf 7674728341350577111096) (lf 8523817079) (lf 8523817079))) (node (node (lf 3959676955) (lf 1080987068958376032) (lf 3959676955) (lf 3959676955)) (node (lf 15503843527) (lf 8265060189303468556360) (lf 15503843527) (lf 15503843527)) (node (lf 9445746397716005191840) (lf 738678309214519308) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3326217)))) (node (node (node (node (lf 1138823) (lf 3473689) (lf 1138823) (lf 1138823)) (node (lf 999887088878043278) (lf 83572547584016) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 119310502109321) (lf 8855392031758801862734) (lf 119310502109321) (lf 119310502109321)) (node (lf 1925315) (lf 6567788564747913576460) (lf 1925315) (lf 1925315))) (node (node (lf 13490004103) (lf 3440975) (lf 13490004103) (lf 13490004103)) (node (lf 12550774955) (lf 711652312061558808) (lf 12550774955) (lf 12550774955)) (node (lf 62127843434573) (lf 1004396184921784334) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449960523) (lf 8560226080294565445652) (lf 7449960523) (lf 7449960523))) (node (node (lf 113809185431687) (lf 3359103) (lf 113809185431687) (lf 113809185431687)) (node (lf 16443187365) (lf 112158239719452) (lf 16443187365) (lf 16443187365)) (node (lf 9002984002601856041108) (lf 116009885630506) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856913489) (lf 8707691956389057855526) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14295408787) (lf 11544059948) (lf 14295408787) (lf 14295408787)) (node (lf 35738356228145) (lf 1080958476622889004) (lf 35738356228145) (lf 35738356228145)) (node (lf 2056415) (lf 7674476113383164837896) (lf 2056415) (lf 2056415)) (lf 17114816699))) (node (node (node (lf 4630618117) (lf 3260709) (lf 4630618117) (lf 4630618117)) (node (lf 1008911880453079184) (lf 9371657637358869921808) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13758980235) (lf 139652204838996) (lf 13758980235) (lf 13758980235)) (node (lf 6778560549) (lf 936825693676109836) (lf 6778560549) (lf 6778560549))) (node (node (lf 5033517067) (lf 3490139) (lf 5033517067) (lf 5033517067)) (node (lf 26941055082509) (lf 105563317338136) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843385361) (lf 122605479002132) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129722466349) (lf 1062942981286101034) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 44531361898505) (lf 1080971122617221136) (lf 44531361898505) (lf 44531361898505)) (node (lf 11437512784544570687510) (lf 8264916051025648255006) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 1777815) (lf 1098994318964588586) (lf 1777815) (lf 1777815)) (node (lf 141303419363537) (lf 9003074050948594499626) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10671546515) (lf 954868679756480547) (lf 10671546515) (lf 10671546515)) (node (lf 1613893) (lf 123157785346106) (lf 1613893) (lf 1613893)) (node (lf 15101305045) (lf 1153011673687425032) (lf 15101305045) (lf 15101305045)) (lf 1148555360443678942))) (node (node (node (lf 1006706695) (lf 3227955) (lf 1006706695) (lf 1006706695)) (node (lf 10773348923200854310916) (lf 8855301925681393827856) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 130306155323589) (lf 74772361232392) (lf 130306155323589) (lf 130306155323589)) (node (lf 7047274535) (lf 8560226075896518934540) (lf 7047274535) (lf 7047274535))) (node (node (lf 42334217805837) (lf 3211625) (lf 42334217805837) (lf 42334217805837)) (node (lf 129753983303820) (lf 131951596797976) (lf 129753983303820) (lf 129753983303820)) (node (lf 114912724066449) (lf 122608701145156) (lf 114912724066449) (lf 114912724066449)) (node (lf 1067481769849749676) (lf 936856485370658884) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 114908697043081) (lf 107212585238552) (lf 114908697043081) (lf 114908697043081)) (node (lf 4228341803) (lf 109961766567966) (lf 4228341803) (lf 4228341803)) (node (lf 6510288969) (lf 17181696048) (lf 6510288969) (lf 6510288969)) (node (lf 16846315699) (lf 1062977062656868400) (lf 16846315699) (lf 16846315699))) (node (node (lf 119307817394313) (lf 1144024269602144328) (lf 119307817394313) (lf 119307817394313)) (node (lf 7822338331541218279556) (lf 9371873836529263165504) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1585320401457348696) (lf 8781587002582412951560) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3260675))) (node (node (node (lf 13745036271623) (lf 3260741) (lf 13745036271623) (lf 13745036271623)) (node (lf 12416508041) (lf 9664659472) (lf 12416508041) (lf 12416508041)) (node (lf 100949364644900102929465414) (lf 950352989259120652) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 66527500738633) (lf 1153019370671587342) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 918828891447050372) (lf 3178869) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1369155863667154988) (lf 1008908577555300380) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 942163) (lf 1004403882979688484) (lf 942163) (lf 942163)) (node (lf 132507192058063) (lf 90164114620452) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12013756563) (lf 1597468) (lf 12013756563) (lf 12013756563)) (node (lf 4362444829) (lf 837764096744439852) (lf 4362444829) (lf 4362444829)) (node (lf 761883) (lf 1099000917779185732) (lf 761883) (lf 761883)) (node (lf 17114783975) (lf 140751447654462) (lf 17114783975) (lf 17114783975))) (node (node (lf 12550627475) (lf 15033983072) (lf 12550627475) (lf 12550627475)) (node (lf 1646665) (lf 113263120072776) (lf 1646665) (lf 1646665)) (node (lf 876645) (lf 87970325970956) (lf 876645) (lf 876645)) (lf 3293453)))) (node (node (node (node (lf 1335435) (lf 3391773) (lf 1335435) (lf 1335435)) (node (lf 106113677910169) (lf 837748699420655632) (lf 106113677910169) (lf 106113677910169)) (node (lf 7969930299079227113608) (lf 8855446074954330406990) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1597603) (lf 6567806579146423091212) (lf 1597603) (lf 1597603))) (node (node (lf 10268778629) (lf 3375445) (lf 10268778629) (lf 10268778629)) (node (lf 129205167038635) (lf 774702706844860440) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535523123217) (lf 936826793389326350) (lf 44535523123217) (lf 44535523123217)) (node (lf 16846266603) (lf 90170691289124) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671480971) (lf 3473791) (lf 10671480971) (lf 10671480971)) (node (lf 134152768077988) (lf 116556286296092) (lf 134152768077988) (lf 134152768077988)) (node (lf 729111) (lf 1004403883382341674) (lf 729111) (lf 729111)) (node (lf 62129722695729) (lf 882798990016774186) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14295408773) (lf 1144008874291871788) (lf 14295408773) (lf 14295408773)) (node (lf 12953518240) (lf 139649520484396) (lf 12953518240) (lf 12953518240)) (node (lf 1728667) (lf 7674485120582419595272) (lf 1728667) (lf 1728667)) (lf 2089087))) (node (node (node (lf 9463472261) (lf 3211559) (lf 9463472261) (lf 9463472261)) (node (lf 319523) (lf 7600833256674315042832) (lf 319523) (lf 319523)) (node (lf 1679437) (lf 16107110512) (lf 1679437) (lf 1679437)) (node (lf 15638241445) (lf 1098955282677366796) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624254603) (lf 3440993) (lf 13624254603) (lf 13624254603)) (node (lf 59926672416781) (lf 927825094175735832) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912858317001) (lf 1062972117538930708) (lf 114912858317001) (lf 114912858317001)) (node (lf 13429734148748914294828) (lf 129753110380592) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 44533509398541) (lf 13087408144) (lf 44533509398541) (lf 44533509398541)) (node (lf 1515577) (lf 9371720695450234617886) (lf 1515577) (lf 1515577)) (node (lf 1827015) (lf 122607894986800) (lf 1827015) (lf 1827015)) (node (lf 141303419314385) (lf 1062950674377408560) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 31337759285257) (lf 107215269593152) (lf 31337759285257) (lf 31337759285257)) (node (lf 97926681079912863791333380) (lf 1144016568390189114) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1826911) (lf 882780298319101960) (lf 1826911) (lf 1826911)) (lf 141303419248833))) (node (node (node (lf 4764852231) (lf 3506487) (lf 4764852231) (lf 4764852231)) (node (lf 1876133) (lf 8855337954478412857360) (lf 1876133) (lf 1876133)) (node (lf 130306960629957) (lf 1044957718224109576) (lf 130306960629957) (lf 130306960629957)) (node (lf 6912794663) (lf 8707908114877520871436) (lf 6912794663) (lf 6912794663))) (node (node (lf 81000834017453136398098436) (lf 3178861) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 16040419471) (lf 774706000279355420) (lf 16040419471) (lf 16040419471)) (node (lf 132506252353737) (lf 129757338665068) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856897103) (lf 140751448309840) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 7674566190327676371080) (lf 13087473688) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8254873643) (lf 8265096195010743402526) (lf 8254873643) (lf 8254873643)) (node (lf 5973286937) (lf 1004417078461595704) (lf 5973286937) (lf 5973286937)) (node (lf 66528306045013) (lf 1099008059235991600) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 7969822186296669536392) (lf 13691805772) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1630279) (lf 116561118134336) (lf 1630279) (lf 1630279)) (node (lf 141302345474257) (lf 639588116121894924) (lf 141302345474257) (lf 141302345474257)) (lf 3326211))) (node (node (node (lf 40133852209157) (lf 3375433) (lf 40133852209157) (lf 40133852209157)) (node (lf 15637880997) (lf 774702701744455704) (lf 15637880997) (lf 15637880997)) (node (lf 100949364644899552838074382) (lf 122604942245900) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13282196226605860044872) (lf 8560226076996030562318) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 43431850270731) (lf 3342709) (lf 43431850270731) (lf 43431850270731)) (node (lf 11289920815357025861650) (lf 918839882200645660) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1990867) (lf 1062965521542905892) (lf 1990867) (lf 1990867)) (node (lf 16175194319) (lf 1062939679261065252) (lf 16175194319) (lf 16175194319))) (node (node (lf 46730922074131) (lf 918841536971112478) (lf 46730922074131) (lf 46730922074131)) (node (lf 35738356244511) (lf 7600959372857044434988) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007699) (lf 140751447679056) (lf 1007699) (lf 1007699)) (node (lf 66528306077753) (lf 1153049061915164752) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6241361941) (lf 983075) (lf 6241361941) (lf 6241361941)) (node (lf 57729259986953) (lf 8855446071655795523656) (lf 57729259986953) (lf 57729259986953)) (node (lf 942187) (lf 1071944681640542220) (lf 942187) (lf 942187)) (lf 3457297))))))
set_option maxRecDepth 524288 in
private def p35191 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x238c6e080dd016236cc16e8dd71b9a0ad447f871904f2374a7c6c0b30f9d23ee6cf80b311f5238e6de80b11b660aa447188311222211c47d80b31b3e0b846eb8dcd1b471a647c648ff91c60e54419903505ed23ee0588db320621f3a06ecdc101ba244441888e3816236cc15a86bd061a37621eec641016236cc014803d007200d46e88da31b2e0ec428783dc8d7b08f431a825081bb36e46e0824b016236cc11e883d06160c346d18dd9056a23fc06e8dbd20623f6a06ec0b11b6608f46e082b50072093c41a890111c618d406e86a90d46413a06ec0b11b6608f46e082b50072093c41a89010fe620cc489884f0d7a365c0fe902d1b3e030c15282d905be37346eb83950cb60bdc1348719000e374c31c80dc8d7b02c46d9823d1b820ad401c824f106e23b447d88351202238c4198913109e18d405e82a5059a375482782df1b9a367c1ca805d05ea09a409685fb0bfa1af43b1843f0a0a03c40258dd0a09f37546eb8f95209b1a4c35c502d815e04c406c48ff816236cc11e8dc1056a368c01c88ff049d40ae31c828891ff20d4480886311fd403614b86d09fb7211c41e8293052217ec003826891ff0d4c6e6839506f1236641a89010fab218c1bc47cf847a0aa414840dd816236cc01c82a5059a37341538d9703fa0e5406e82f7087e1c3c3674691847a093a138c04f1fb502c66e0900d0faa36f412088d904e209d46e48dd30d220e646e683570162211c3e7884d05ee0bd438c871f1bae37541678d9702621a561708d9e8d231f546de902d0d2a375432286991bae1a4481586d08fc31f8447f504b8e3e0bda816cdcd0faa36f41ab825f1b8223641388dc9073209d46e987d51b7a09048068293108e1f3c42682f70e1e1c6438f8dd71baa407e34e86d09bb707e40fb802691b323641848db918b740b46e348d99b9236e41958dcc8fe3244c3f847cd8f9a002a3eacdc1203e37241cc8dcd203e372482482751ba61f5412f8259203e37248068dc1064e371c1888dd90efe0b6c46c8c5b1baa1c7c5cb48d99b2e09d46e98259201a37046cf81610262290c16e87191bad1f56825870f04be096480f8dc9201a370419582f71b72214413a82dd0faa374c3a188d9064e371c1888dd90c4e376a825d01f1b921a8c354874304ea41261958db8a08f04c417a504384be096435186d0a05307dc1b447d18fa2002a80fd01f0612371a80fc271205a36e2806cdc1205240346ec8317062237248218dc6a01b0a9c6e082bd1baa0aac6de86a3048a0aec6cb80bd054a0d4c8228dd10c66316c6e4827104fe0c2418a8db90842371c6d1823f203e1d340b482ff10a61f3c47b876298b7316c05e86a3048a0a940248c5d2086371c1b18361060237341958db904d6009c1da85a708c61b5a6edc6d11bb61c3c39787391bae374c3bf900ca08b012423080f6a0870c9c6e648f991f2244c46b504187620f7623083dca07f117c22985a6a07b2444429481b83921f8e3f1881a91fb168423547dd8ec6063c3ee88fc91bf1a4c32886b90c02237c48888c880df01bc2a5503b87620f72038c0710a9540e643b88ed11f540de35c82f711c240d6489884ea067180441f8913119540c61ab8dcc91cf1f84473502f922220f2816c3311b9940ae3978dda90831f5442048d38c021f8446950298c8a0af46ea50278d9e409634f86a10b4d02c615380b11b81216617b82ad907a244442640b181620a4c6cb8695059e3752058c0b1055a0a423ecc7d910b1408e1d880510c960f62810c6150da1407e28185051ba2203e1d880510c960f6a3eec7dd101d40764888846a0371a8c3694855907e11be489885488d311bc2c78468a03310dc23550178ada10923fbc8b90fed40560fe80dca027240441a50118c6200e412b500f8d5a032415248cd8faa2334300500d8ca219ea36cc5b70ac617b236ac6d50c0a1b62805c7fb2013246441250078cc21a3a802c63d0d1d400e2968829121222aa800c0590cae09a27ffc28d050a18fc3474ffd8192169a7fdc7530c761daa7fcc0c50b4d3fde3b787871feb0e6c7f9c907121221b22f2c5c90bce17943d785a1090d3fc64858fef91e622127f6c5c90ad213842f64feb8b9213ec2b1854a9fd31724260843309113f9e2e58fba9fcb35146a1854a9fc71a9c3864fe186da3f7e3cd87990c413f767d5821b084f07cc0134421884e14cc2104fdb8762143c32383dc8d4f1a9c35285a69fb315b40ef4fd78ada07827eac8bd0d032454450467f8d0217d433f4fd38b6614241008fd191463f3e48488209f9b16bc10085d51f97207c48a88bc9f9310ac2244fc78876123a145c245048e0a2a7e2c34f033a077a7e1c5cb07d610cc25f84889f830a5c1744fbf852e0daa7dec5c9098e3eee1f5848c9f730fac2e484c709113ede3cb87b29f6b172426985b90bd53ece21984649f630b7c1b54faf904a24644084fad8b8e07bc3c8820906cf1e8c0f1c82d118a24820ecc1e30a6e07621b2c3670b4a0d927d5c1b703e2086a7d4c63b0d1d3e9e17984b101a605127d2c5c703ce3e7a7d1c1f504293e862b083450f093e7e1c18f969f3b028c0ed4f9b869e077a7ccc5c10a9e16ac2eb4f97835a081a7cacdd71baa1c546e04f938b8212e42ad85da9f2316b42e084af1f1f156c2e940bf817602fc2d34f8d84820d5c1494f8b847a094a7c4c04701e1) (ReplayFast.packedGroup 6 0x16e42608464a247171c0d28206a243126c88047cf8f9e0e6a88fc17b20d5220e4848882904721cc4114fbb8dfe3eea88ec7871206245e48c85c5122e1e8a88dc5cd0dfa1eca82ac5cd20a9215e4808856a2331e442e2838b0ee61e8a88bc5af0f2207a41c68c5b98b6147c28e8366a22b034c6fd51138366173c2c98119042542962e48225214944463b88786a21f0334225510d8b9e164c10a4fbb8b9e3eea885c0e9004d3eee0948fba8a1313d428451098b9217bc2f5910789ca08c2882c5b3220706146dc48478b8e211a880c3e1081943fe44987faa1b316d486c4825904a24644818786a1fb091418f47db801622e43ed50fb8b5e079c847c5c7211d43e60d281c4a1ef029487ac4e302c93e5e2e3838f1f2d43ce27a817b0a1543c60bd80cd040141de1f59076a1df15b4052816702ca02e407b804b008e107c2a381daa1d31e1c37090e91215200643988009127246444941cb807e03ba0e0c1cb0a3e070236cc5c904421b62876c4a30b5e170421590eb0ff61ffc48c88f31126230423c851b0ba9144627d8510a1d7034c24c81448bff13ec2ff50e98e5223c647988f09f4707d42e78fa32126086a42dc85b1232439e434839aa15f155485750e580860c92871c4c91fcd145627d8514a1c31c2c7de50d3871a0d9e2e283669f9f158486948158b6a034c40a8fcf0401437e8628784a1bb067c0cb8026a1b719e420650d981a6080286bc4330b4d435637e87caa1a707144248784a1a31eec1d1436786ce081a867c56703b943362c8859306d1432e21984f0908f081c423839aa19302947eb50c78b921efc85250c58d022412046c099011a009a861c91910b5430638190b8a17f0e2476a50bd9f2a240a85dc3e111532464454852ca1731dd43bb86209baf161c6eb50b78eb61e1285ac5c909be15a42f5487190e621c2859c91f113323cc44c50b181020722857c185038942b60698e02a1570d341d450a98ab216bc2eb50a78b821dc43c8838b0f463f6c2eb50a589ca17c27d8cfb120dd428e2e781f50232085a28ac19d0a2942862ae909f8cf21e1a2e9c5570966174a84ec4ff0b4d426e268848ca13316e426c85eaa12f02040e150958aae12d42ea4dd38b5e374a849c1190475424636d82e8a0a313ec828508f9ba606944638207105f21cc417508d8b72136c2f6508b9052422619b885d92122172843c5af0ab6374c842c1c5210722fc840c909102941fe2968811123222a283ec2fd06d1230e434886f1232231441288c3040e15dc2eb47cf8f9e245a83dc5cf1f4541e62e786d8a0ef1bec24350758b9a08542d287b0a093412441250738f2a1e4c310507189fe1e4c3ac506f8b9a1e5c3db506d89f616ec28a506b89f61452288c3c50a2141a60d68dc6a0cf18e436850659d8e0e6475d506389f61442830c8c51185417e40f8812a0bb3ebc0e2505b834a371a82cc5cd0dfa1ed282bc7030e0e188282ac6fd0f5d414e37786f50c41316e2e28c5aa093246445d4c5b8bae22ec48c8825122e316a81ac1f3021a084a6dcc55509ea36e2806c8c3118a21ba7edc8bb1f2b246448b4dd98b8a1dcc1c287a29baf17143b9838f0f45375615186209ba7156c2eb4dc987d610926e3c5c706fe07bc1034d9181a602046c848a19142220648a8880914724244514dc189ea153c2858dbd9faa3e626dcc50b038a36ce45089151025316e103852b0f4520b6462882c903f245440f4853918623144864847904a1f3e48c88688db306cc7d1466f8b921b62336c1f30429094e01e82528bff16ec1e285128bfb0d1c2b081c8855310ec7dc424f8cde19b42a540dd816236cc6e082b501b903e602380f681bb03e46e08dcd01ba371c0588db3047a0aa46dc8c5b1ba6093c41888331222244c4238853109e17f417f80090f9e36f416e8dd70e320e5417b45fd9b8202c46d98c5b1ba6093c4198913109e20c448888e9108e0aa46dc80f91b9a08f42ff85fd052636f416e8dd70e321b9c1c282f69b3f18c435d4c5b855236e462d82791b91316e6e680dd064e371a424c90d1033231440c4397817a03ba154c0dd18b503e66e680dd06aa371a06ecdcd01f236e406e832b1b9103e66e680dd1b9237041cb80f9016236cc125823d055236f416d82dd1b3e21246cb88fb1baa3e5431882b905ee1a541284849816236cc4248dc091f71a8c05e82cd05490aa66e080b11b660aa412788311222211c6ec82e111f537666e080b11b660aa46d18dd690930adc098824f106b0bd434ad035106503e606e8dc91b9a412407c8dbd05ba02c46d98dc101f236f415a824f1066244c42780dd1b9237341cb82f70e1e375c7ca87190d46374c31c900c81f337041a980b11b6608f415480f9049e20c448888471fb60a446dc80b30d2903e66e080b11b660aa41a9823d1bae1a64149884b120220d412740c7818e169a07ac0f5001e03e21a4c1a1037a0d2241ec69920a5093e0588db3047a093a1eec05d047a0f7413485f50bf60944827905287bb08f441e883f1222244c418884904a217dc829424f84a21af412786311bb20f746ea45e58a6614d42f2486591da2192829c0b3052941462db8514a09f40744184879917221e2826c0f72063115423185a6a05b1c4482648df8e22237a47fc3ed004d238e1d685050781095e11e82a901660a444258901106a095a06ecdc101ba)) (q (ReplayFast.packedGroup 6 0x7628ffc0a303c147f623e81350e5147ee299854703bd47e61a78df4a3ef1a342718421051e013c325903aa3eb0c747fd8324a3e715240f051f1836607828f7c52908f147b624a902ca3d70e240f79146a3d3161410251e787d613b28f2c6db0f6d478e0338286a3c30edc3ad9062a3bf207c10051dd8a8a123a8edc1a9068a42ba8ecc3b70891475e44c891f0f4d475608288dca1bf437c28551d3871a448a8e8c04b07b1473e2e281a90ee6201449087a0a39b1bfc24351cb88ee42cc3d051c9834a04140e191c7a102244a8e2c5490429470e1f081051226220c20651c19106102a8dfc17b0a2546f602280aaa16f42dc8354823913e229c7ca88230f42161c10051bb80c602aa8dac76f236946e644c882aa1e71d6c87951b78a561e128dac6e10f4146ce022803f08d146c6232804b07b5439602090e4a35f079410051ad8d1640ea8d5c04701dd46a62c187a0a34f161c3d151a585420daa8d1d0091f2a375e6eb8f96922b158c48a51a188721bc4243447588ea050a8cfc76f0f4121268c28849222146760fa821aa33701040555199876e10728cbc03f08cd465631d8fa92327183c3b549139052225c4895191a30a21247d0518f807e03cc8c6c0170155462e3c891898ede1e8a88fc75b223d12163538485087944461a29110a30f10dc233518583520d140e4518387c211e2457c8af11ad460602283d6a2ff14dc10d517d8c821b428bdc0b901ed45e608e848aa2ef04740b25175834a079c10251738dfe122a7eacfd50a0d45c62d785d703ce45be45d9009040945b67ed85d6a2d70ee4284844722d32234452516784ce0a228b2c5090d0222f42ea512d8b620ee48968508915b22b449050db87c2436a8b1c1b7004d45862d1848ea2bf156c17f515d8196009a8adc80707f614228acc64707b1455e8628506a2ab10cc24351538b0a11e28a8d00902ca03ec102514f836e05e2450c8a10815453628c90230649452e1ae88669fa716d40c290af07723f4a89ec7db116144ce1ff88a8a15318f41ec50a78e2211da84dc0bd01ed41de83b878090131f34404504583924204822509590a60bfa843c683051141de2938408a08b22fc17f502d885611da808c5af22893f7602783d89fa736cc284445188a2169a7e6c6e108ed3f1631e83d482ff097c12e903a805b00b40bf80850fa31f443f34fad87d610726e0c041008a144a48cc75b02f6145a48ac5b70bd5244e2e1913c9223159c89949098b82421a461c5c11185241e16790449203173c7ee48f389ea3f4a476c5c11f9923a62d58dc091c3156485348dd871a3eb2468c4c920ed233e2e5909a9197170484a42538c6e094a464c5c121512316312902c90e708f480845db8ace3f12104c5c704110bfe2e085da852b090c17f4269847e09a2120c24105290a4612082908527090414943bf875a0efa1e0c3ad07810f0e1d683c284a308f412844798b8611e2285c4f50a15141e27a85068bb317042ec47a38b8a1e8a106c5c7041908162e382048417171c10547a58b8a1e923d0c5c50f411ea62e287a888ff170c23f447d8b8611f223bc5c308ed11ee2e1847a84ab08f412a416d90e605b2456c8c51159201646288048fa724043e9480b9202202a3f4c9010fd122be48988ae8fa3244c3e84875922621d2419c913106522e648988e0911b23cc44647ff91e61ffa403c909100d200e484880291572424483487d922a21f2444c9151111219e48c88aa8fbf24643ef43e990ce0fa245bc86711b921ee433887a913b22e444e47ed91721fb2406c8ed101922ce48888b28f9b24443e648b5922223a23fcc9110ff1180646786009167232430048b191a21802457c8cb0c01162645a8588915b22dc2c448ab9162162243ec8b30b1114b6457852c900f22ac2964805915a14b21f4c87d07d105b6403816c900720140b647df900605b2005c7df00151f5e3eb800a8fa71f4c00551498ede434e3c881ef21a5174e2e085d2a28f06b4103c5c7040d45162ad85d58b821752288c5650b7614428a1c1b304291e9e2e287a69f431dc47d04f9f8b8e3e7a846c5c921193eee2648fba8cdb173c33650c7845e431a41ec24110793ede2e68fb69f8f172c7e343d587620f521edc3b107b51d6627f875882f314040bc45f18b9217c22f7c5c90bdd17b62e485ec8bd717242f5451989f61462289c4fb0a25145e27d8516887b0ed421e43d787620f5a8a0c0bb1f110f661d883d88913172c24445f38b9217ca1fac3b307e90a9612482a48917172c24544878b96121a246c5cb0919123e2e5848e8f6f17343db47af8b9a1eba3d9c5cd0f650c1e12583068433173c10c42138b9e084a10ac5cf0429085e2e782168f6b17343da51318ad244c2838c77520e123ee12488faa01f09248074fb58ad23ed27d5c5cf1f5544fe0d881da8437173c10d513d840a161423c4f8f8ab617040e490831f1d206e0d4855b10363e6289dc43308d5206e40d88c6a27342f43c2513783520cea89ac5cb07d6152a3d8c5cd0f6144ce0ee81e1032a023281ac5cf206935462828d50a26317242dc84d30bd9223e462888ea133172484c488187c23f24205888111111c9636d8724a25f17343cb87b0a25b22842044dd38b82374a442c8f30a4e2214206410d821a044c01345d78b82175a895c547084944a60e488490f0d449e11081dca24b) (q (ReplayFast.packedGroup 6 0x3c29b2c55b096a020417f9083230922be457867ca6c7091c1228288a6c3013428c535f809a014428952c18796108a95ec1ad0ee215641c792c124fb49f42eb511f9156420488f50958ab212cc84a909e8bff159428885ff0eb605ec95e4243847e090c19c535d84d6009a9adc6830df21d1a9acc82b113220a42e3810507c2201c9abc57d08f14d563858fb6a3bf209c06985b523bd4d4e2b081c4a4d71584935511f8ac2447c7d053518b0611da88fd11f03894af63b892bca69f07d4119534d8b22164c1b550b78ee215848f581ef10524174455817b216d4d2e14b82d283c70e3c0f19244a693138c3468424a68f09b433853458dfa1ed43d985350eee1644289906b0c8e41ca9a1c0d30956050a62bc5c303521dc42b083e101024b9462b907ea68313bc99c84eca67f10ec013533d891a122c99dc5470b46086a99cc5650bfd4cde25880d31c6d4cd6023804b0a250436989810ca66709ac171410d821a109e9898219042e06e42135331a1721ed2997c10f022a009a996c09b011e009a860c7b121821eca995c55b0bad4ca633e88b710754c9e11192eea64b1684232532383ea0da2990c1f5042d4c7e29b8547084549be9379146a63b3e844298dd2822f0fc408b8488a637029c20f53198c8e108a971c0a725c5002e32a800aa62f0b7c10d5315a2322d9a989c1f1036e0852988c773066d3a4674883bea29f07c48a7530f852e0b5a986c2230749236e33e80850fda236a985c48109d94c260d48908a60f00fc0785305885611ea981c75b1f9d4c0614b8364a45b15a491652ff8b421eca8b5c6e10f4d458e0dc91629f9b12a421583e11f99429e254842b214e45aa97ec119042d4ba62dc92e8a5f706142aa92f983ce417297bc4cf0be12ae62a9855d15714bd63df83a4a5e71ef483a52ef8232086283ad2ef0bde14d429b9074900b20143c352f18ad2138421252ef8b2616448e287b0a177170c85d52bb8b724aea976c56909c217ca881c5b30352440a975c6b10e494ba626d85f0a5cf15a426f85f2a5cb15840409184a47316c41dc9238a3930f848e452e38d1a138c2104e059c0a0ad415782c11c3938167028e0705623b9a702c2ab057638120b7c16f03754b8671f82b11e514b5e2ac92d6a0bb069482e9122a5bf013c81d51c98102472296ec5750bad4b6e3d38fdb0ba94b660d681a9152d4b5e2a985611589199633286630a954b562d5850aa5a72b242ad8c28a5a30abc15a8f2aa54b4a942ea5085a10a3e42967c1a903894b365b2838f186d4b2e621838f16dd4b261dc8508a58f1e14962c8530ba94b0e26685f0a58315dc2ba8366a57f0a5c16852bd83523f3a95dc4d90be14ae67d092b7a17a4462844d089123944e63b8913922314ad61f584c908494ace25c85d8a56315644765289a5122e4293cd27908394abe45f88ab255b0d148888fa1255719cc954c75b24954a9e1c790faa5134a24550528d8ad2137c346841ca5132df4944822715e64a345cc8b7d254e2cf494a8b9aa54f1efc5cd8b3d254e476c408900923d62de2953d273173d4a9648b88baa54712bc06988eca5430614484529f82523f0a94ec6e511614a269448af2a51b4a345c85293801e02aa946cb7d15e64a4c946529b84be3f7a94cc7bd173d4a5e2a8916aa5272a84113822f1736291c59e9293252b476c7d7cfaf24894a4e2aa81e7034a2e7c1a291db0ee2204440c9009121a08143c380fb020a19e45c5870b1f7a2e0a948c04901dd4a3e0618026a51b2bcc9448b90a51704a4247528997263e6445f908115424a1e8ed8b9aa50b133437f8746a5071efc1d052818b1e17aa93fc3030c4149f68d188baa4f7130c2455279808a40ea93bc3b50b4d1926324876aa4eb1eec939c6fd1f6d49c62d585d4a4df41247cc41e383c61e9a936c549043549ae0408679109149a61c481ef117640248a3526790be21744168dd7923a375a62dc1ef071a1e4462d52658ede1e12931c0970142009a1f4c6850d161882005c3e9001549861358284a4bf190492ec69d0c41496e4298fa0a4b31c2c5c552578d160f1c20e52558f2e0da2929c6a90c4147a608291e908f54946151836aa49f04140a1524d820a0812925c8bf210222ec86181a9038a07240bd807506420a3417e82670671474e0f791d29d2321ec41d47059e9a141474847018e0a1c0431052498c860f62923c02703e6048410952278cf215743b785c508560f843708477112e2264913891f0afe1e82922c1e71f2d490e2ae83e10b86079c082847d112e226c913882f0a4a0812920c1e7040d48fe1fa854aa47b06b486951ad883e46b4212523b820a460a91cc50722d2113a862c507218a1e0291bc867110d489e4558883100e1e1c20681a3067e489a402c805121948d63b98807123947be8f78204a4670fc40938fe8a46343ac38a844aa45f02a426f868d0ad648b4210827123f548b634684df084948ae417890e9f973f2c2eb5229817203ba913c07503c148961f58486a447160c22552219156220c83b521f8856219a90ec5350a92076a90dc04b07ad48662d1846aa42f012c90ac64707b5484e1f0902ca2cb16ac2a784a707724592908c117004d483e1ed864308d5483610d920b823e04940135209898610cc8b9442d885e10b489e4fb389863eca903c6ff119d48161358072a40741242ea52018146) (ReplayFast.packedGroup 6 0x13a41af83c19a56317434c883d0482328405693b686bf172c2e484af093212ac5f9418f8b9617242e7870f0e36139c6958c5d0d3220f41208ca1015a02d60a593b6801309c41fb83c1077e13d42d885bf00121a6441e8293048202dc05a818f0e36112c443835f10cd063e2df853f0a620be420c8491031e107220cc44b110e224c43387910dd61b9c32c8478831f172c2e484af09321a3460f400998a634bc20d8d2b0e360bdc1cc82831a3d000e002804b08c2190c1ec83f70832188c00140058d22001412840038c86012c23083d9031e1a6482085c90b9e20c441b901d101a090405680030012263c0ce80f1025a0bd417c83910e3608d466e93970826317220cc3f70c46063c34c802f0832413c348418f9a5e17dc0c746238c561c64328932904a110661fb802f0d2220e441d87ed116e106431585f98e32194433e4419883234bc2fbc4131a561c6c0a082f888330fdc0258241015a001c042812d01e109c66938da31ac90026025846120820f642818009031f314c20c8d2e80130a4c12080ad0012063c078812d06e60bd2002c6350c5618dc2fc85f70c4600a40018005005e00e43a582411096215c1388cbb1aee0c4c6ac8359052909c623083d9131e09c46c2939718c9263e62684191979263611e82a710a22134809901d04a61a441288003005e00e431185f70c5618d431886bb059a09043a5cd27196634e4230850f25bd1aee65f8d808d7302cc15682a70d721c3c35d885120261506348854104a11aee2e685c905ee32341c887c48d7317342e487c11919150631a8c8b0c56321c31b8c83005e00e462493c118d102ce6a085990b2e3efc05982ad054e17342e7858b0a6231f41668d4d0c62094441b88650a8234341958d3f0d720cc469e834f06160c3465b906b259a2aac0c2837a8d7317342e7838b07120df41a58b548a830a9c1668d4d0c620944418829b1076239c124823d0b9617342e782dd05b6353c64c85410d720e241c58b5c8d7311cc6a383890d2622d415385cb0b9a17242e786b9131a263c1be8b5526f60d2c1cf81590d761c3c38886df09de3524459874b07d11aee2e685cf16da1b9c39f86511a911ae634986e10d71150631882511076239c41c87ed106e21942e685cf0a822d1c1c283788a83173466585410d7604141c78a508d77172c2e6838f175d150634986310b961724096815502b231546a3802f00ae021438984730d76129c5d540b3855a09641538c7d05a634641ab8541106240bc80e8da31a9e0a4c14885fb000e02cc1348c9905c234322a0c23d0a7e15042a1853104a61a4435e8fe50072354c2308271196d32fe6308cbf1b1235d49e0c50f273d22e602e8268855b096463982ad11724f0468182d3278719842e585cd0d3a1cb438653c199e20a9c9e0839119ea4f0c67c4841908209a29e1c6db0b96173c6d182e905ca407405c806d109a04ac09682f4a7830b4c2e685c91a0e1ce43e448c58cb609a245cc259055a31cc45c8d01118a165c2cc8fbf0b92173c1a58287051e091c136803f1986055411981d1064a0c743208753060e007401280f119db1b1431048c584b217342e487c51a0d22e635882d2855b096463982a7059a340467a829b055a22e41ca8cf891730b346808cfd19ea1c7c15382f710a2213c42088b919da23146814ced85be0b746498ced206f017432b8268855b0ab467682dd05b6340c67c8c930d261c541ca82f71a0e213445a90370dd211cc67d873f277f17342e487c0a06f17d481b42ad8b9617349df8c93055a340c330870d0e66341a156c7150cb60ab29dfc0bd0b96173c16f8cf91a060e5438a865b05ee2144420826900aa0164095814b189d0ab62e585c900ba0ab409681350272313c67d841b09de1cfc68353bd83ce16bc10053bb83be08d2938c54f24e14ee62e485cf046d4ede031812a96f700d43484b758ad617ba19ac1ad071e499c19e4333866a14ac1994b3b871e0e245ba87bb16f5073659d8b7682df07340b753b5863e143c18e53b38c8a0b2c36b53b18ca24ebe3159329006a3e2a156c2f9055a09a29d6c5f50bf61aea9d5c56b045642329d4c3e1093611e29d3c56b045a077297ec22325f94da6114839e981700fc0a5936897eb2fd45f8849b18152fb62568beca74b125c24e8bee97db12842598bec97eb12542538bf4a7471a7436746f78dee0fbc24353a18b7610cc26186c7079e11929cfc4190c7a01141ed524f8932493a91cc55124714e762ab849b0ba94e6e0b880c1004d237e2ab82fe8c4b189446f53998dc23f343b991d68133159c04c819b03b54e5e022863d08320f62369c6a30c8a0b2c36953958592012407b53938026007c0774e139c263c141608e40a7233c0c1608e3e9c270ad415d8e129dfb00440784eed9dfa0aac15a8eec9dfb3bf41578f229c1b4e4471c82b51c194e4616082bb1df94e3e192938d82e60c1a9c5c00f003a06829c4c00d00320682785c021002a03da4f8c9f10cf2274277bcef7056a0af47854ef79dee0b0c7a2538781e20b429c2c801118d4e0e10f8214a703034c0a4537f898217aa9becdf1055e37ba9bdc34b07412cee1c48b3aa6f302fc8d552c5a58a1e1a9bbc0bf266a03ba9bac5b70ac617ba9b9c41d0506107a9b8c09b02c94dbe2ac85d6a56b1a3495a536d8b5a17529b5c04b26d302e40785367817a)))) (q (q (ReplayFast.packedGroup 6 0x289a349c0b505d1074e0e9823484e3173c5708b4f1526061465640558b9a173c138800580aa00145aa45fb834a44a2239c30906d102ce06186928007000c06680b30217096416840b381660e4400182a70532042c12c8d410b96173c67c8b7b1066213c82382f5193a04b409d812b00c63162120c773247906462c58531061e0c44835410b853209242cb859901663efc1c88003019a0a9c2e485cf04b20b641a5937b073e1a4c2df824105ba33d46818c93208e2144426884f0fd2202c3fc88b50fe206440858232832317ec0c8828e8217324c0578cf5026203342e585c902160a3c62781610e7200ac02b808501b60fdc21f84e6821709ec0ad8cfd19f6194438c84730dda0e3c0854191837a074418e8325195e19043a9876b006607f428181908d27172c2e782db050a05449db4241854e000c5bd8833109e02cc1a5839f26f6096406682d9053209242cb85991f7e0e442e685c90b7e0b74349828f0d32411c6a787c11a921944153870f0d961b2439e93af04820fdc02283d88d7317242e7812d04651a6664c8ca3194e1c6417b469396f620cc42788390fda1fdc01a827b0e7217ec2fbc5f71932312c09d82f48bef17242e785f7046517ee13d863904d6150c29885db03be064c0cc853f004e0c7c30d876a8bef02bc06685cb0b9204b40b082f501b6315421f8057010a0fdc27345bf850e4f0c17540b38006033412c80b305a216fc14b82708b7f01b46b8453f849609ac9c6861b004d13b62e485cf08370d3c11a441984da0a1a1e0c8bb06b70d6c8a540b38006096405993b9025a0a9c03683c087bb155c5e243c19aae341c1afc83516f50ab61a791fe84e30e142e685cf06fa0e0c5a3424199ea351c6a48d4508024ec20c7cd630732355a059cceb00db17342e487c480ab0e3c1c58b4080130164462400587122e8a001c2ad04b20a9c0598003000a00bc3488831106640bc80e884f00aa002416c8c892786063c643400984b20ab40598003000a0a9c0178691106240bc80e8833109e015416685cd0b9201b417a82f907221c3c00487c91b1901b609a814100da0b7c6b7839505ee1c3c9df8d8c80db17342e48ca71942002417b839119521cdc3e4405580ea08f415382d305a20154036824127860a22120cd1500b209a42fd8241052501b62e585cf04e202e4036812b025a0b8417a83951add09c61af8271194d0d7e2e585cd0d3a19ac386870f0e620be409a81411941015669a93c31a5e400468582e11a46325c1ca813505e9001600180b3055a096402a82d305a20a9c0028d3518c60a9c05a8ca707ba345413d8d830c560944418901d04e33e34120c3571add02d62e585cf016900162e585cf278600146978c5f048202d46514241a7860f7468882711ad621341ab901d1f1900163158251106220cc80e884f0482314c0028c4b1f1a0d5c62c40058b920014387872301ba11740a7930a800b001417b42418c560944419884f0b96173c13883c1048202d605c80b4848318ac1288833109e09041af82f68783172c2e4845d0e62055c27642418c560944419884f04820be41afc7231a5632841ee8d0e84e31a742e585cd05c219ac386870f0e620bdc17c8241825a090202ac003055a0a9c02a82cd19124f0c643862b04a220c4817818f831e0b7463a418f8cae09a402e82df18cd015600180b3055a096415382d904e220cc42782a700aa04b417c8271106240bc0048c6302aa338202ac2a70b9617240c782f70e1e09c4418902f0012318c6c3871f0e42360c6be841b09dd002638785cb0b9a1aa416e870d05be193c33080090e3e329445c8d128013344445c8ca2800b0e5462c4003855a02cc35c898d054e000c16680050012015417b818f87220e541cc818e80ab1c5402a8c60801304b400482f90e2a31820c7c5c90b9e334c62c818f1ab509c611e82530d22094435e80390c5618c435d4241872217242e78399048204e4648818f193509062e485cf19b2357c0c7c1d504710026096815700120be202ac5cb0b921c3c38a8719001213bc20d8d80800b0b344c682a7000a002417b82f902820e546b440098e361c546bd4005854e00bc348883b11ce20e43f68879017a0b344c6800507ee002402a812d029e0be4042871500ae329202ac5cb0b9213b438782f7072217342e483950f8a35c2004c02f054e172c2e7843f01d6116400482f9010a1c5402a8057031d002601785cb0b92173c09a8009046e08cc1c881bd05ee021c38a8055031f04ac652400999be335c31883be800b0a9c2e585c90b9e001421f80eb09de1c3c17b8391046e337c3498d9e800b172c2e484e906be139a001c2ad01661ae44c68259054e0b4c0028831107240bc80e88b510f21fb400182710c6e00f4004818f0482100c20c845d078110666958da31ad109062e585cf077e10fc1e08241025a04d40a08ca1017204ac02a806d118a343a120c2f9010a1c6c0038d2b0d3209021e0c5cb0b92139c20c835f8e1e04b417c418f80ea172c29f85c90a620fdc20f842308ba1cec276812d02b2053c0428057192100261538271007a18dc358898d031e0fdc3118008831f0a9c1af83bf0b7e1c6c0c7845d01d60f022dfc2a706be172c2e482f9025a10641e0849f096a307c3658c088833172c2e4845d09d10f062e585cf07810d7e2e585c90b9e10fc0c782f9025a) (ReplayFast.packedGroup 6 0xa5c169831106c916562db85128a83143c1ed435f852e098c16842ad8cc21a94310423987120d1485b41cd86960e7a05acdd31fb64462059c0030b9617342e485cf016a0ab42ca8b3f166e2ccc56f85af0946176445d8f95223202d411c8055073e0d7c00185cf0b2a2b7c15681cd031e16642cb8b3106d602cc2df85f718e623642a045f7826204bc62a81fd03a232da2dfcc9918ce04ec0fe8c4b03a2323a2cac2ad025a000c05a85bf03ce17dc2ca86b90b5e176445d90090d76200e08281ad04091aee2df86b90b5e000c05a82ad025a17dc2ca85d9117640242e585cd248a2e3235cc003016a17245c945f78b9208e402a83a10b9a0e7c1af80a9051e1a343e045bf800602d42e685c915da2bd495e8af086bf1ae4156c5bf000602d42e685cf06be2cfc0e6818f055a2bd40f38aa30b922e542ad85af034a26842e58b8d133a08e42eb90fb117622fc804908105ea081442881070212404c41a8c4518e633dc0fe81c300561f4c19388028b7f000c05a85cd0b9e0d7c59f81cd031e0ab42df8af503ce2a8c2e48b950ab616bc0d282330472015463e8cf5006a07f45bd83a1107220cc3fb87ed109e175c45d88bf2012420410281c301f601d440585f686bf02d40e686bb071e0d7a41acb7b0a810d7e0c78d4119f20d7c63f46bb8006173c05a8b3c8b7f073405a818f18de330c1af8cca855b000c05a80550b9216fc5208229055916fe00180b5047201542e685430b9e14c42df81e10452292451892bd148916fe00180b50b9a173c05480a30b2a28ec5248a310aae28742d781e70baa22ec8048f968b2b172c2e485950b7e2e2424f8b808b7f128c25a8b7e8b2b172c2e48a41147e126c51d458b8aea161c84744ed8ac24adc88841cd800602d411c8055031e16542e685c90b160e7c1d084ed039a011c2df828f050a091c13586bb045205340ac92890f821ccc17480bd01ee43741d884648d77000c11c8055073e07342df8047051e0e842e685c901de48a405e82e90d2b1ccc3e041cd89da08e402a83a1073e000c05a818f0b2e16542e685c90b1614c418e832504960bf43a986bb02aa08a41478285251219cc31d86670a261f041d8870f0e66188435781cd1a8233e46b68cb905ee1a5443941cd84ce08e402a83a1000602d42e782a3039a20d42b08771035244441a2890321860ce241acb3b15211aee11c8325063a1d4c02a839f000616642cb85c90a86173c298823303be00fc077801d017a1a4e1b5830689db08e402a83a1073e17342e484ed0b7e0a3c39c87c08b7f074435d44ed847201541d080030b9a17242c58531064a190427685130f82118439c872f0dae0a3c351869289db08e420dc3250c8209c618e87530ed502d62cc85970b1614c441e806d066a23ec1b48303016a18241d882710626144c3b54271816a0ec400a806d107a0cd447d85970b3201541b48301047202f4001858b0a620c9483181a126d203ba05ac335107a02f4036823900aa0e7c05985bf05ba09ac47d85970b320da418183010d46092405a8270866b0cd415582b519e10cd667a82af1a3108e61a58054816b000c2cc8597007e02d417480bd004e0a94180836880db01b415a82c31a9901b667a82bd1a0101560c7800316fa01b402a883c8137012c321904080ab000c0c78b7d00da2d542768003031e2df40368055013608e441a85430a624ee40f042398b92173c11c8b5484e30a3c142866704d61884013863b008e0c9202ac05512f5026e0c7800316fa01b4276809b137e2d741258301066a09c4013433580da000c0c78b7d1392028c0c7800316fa01b44e480e316ba0bf427685430a620a1413381e102b2106c41b8335120d27262e485cf1391026e2e485430b9e14c4023809b03be272611a8b54937f13b4036898d811e4982276c06d0006063c5be84ed16a925ee67c82b51a81241e2e585c90b9e2d345a88495169520de2e585cd0b922f945eb8495179d106e5708cfa84e317342e485cf106d01b62e485cf04e2106c03648b58df21bcc3104837939226f44bd92bd137d01b6138806d106a20da036c003031e2df41878baf120e22d4152898d0d4601b25d7c003031e2df42cc859706da2d7402a8baf1a452d76001818f131a2df245ac0bd00aa22d463f406d80da2d72483c5970b320da2138c003031e2df45e28271061e2632138cccb0006063c5be82bd19be2f141558cc7017a241c6248cd70b1614c4289827106222632138c18f0a62150c0ee8271195a1734672850519a60e3c5f04c4999ae063c2c58531062a0c5c656851319ca1414624498d8b32165c1b48055131a3502624c5cd0b92173c5f08bd9169e4af45ee4bc599960aec6374baf856231fa5d5c38914a12e8e03a814896db0c3c1b442ad8a8614c41564b5d991a0b1c6c543358ee60cd25aacccb056a330a5a0c23f20012b8615a8d469527355c15a8d0682af055c077498f802603da4c6c2bd055635b447d8d22916b0aec6a0484d8e9a0a5241ec83d18fa0ad4639483d85820aec67a474b8ede48f2376d2bd12c1063e0c7874b072213b20c7c6ed031d20de2e485430b9e14c49dd4835a77217242e787f89017058439f828e8ff3028c11a47f1810a1fa63f688388e9733ac376c39100d91bae5958ae9164e4af459746e785c619ac38646bb8b92173c0aa82328d33286c5158a2f257a)) (q (ReplayFast.packedGroup 6 0x5144008890a11f46b4025841ea10b16c433c92c9171a1a0429389052141420e0bd8594a0cb158c99a8d74a0a7240c850504f898e0fac2b492791975411e321863908391e2645588830f1247842045013868e0694809504187722eca809c771070640067978ffd90da0e6a6c1c3470ac21dbc1c38d829a070fac6814fe58f7241627eac4cd1f9f1bfc3a14f9d8962035435b844a910b03ec87045fb8bf6221440b45e58f721bec26692c30bca17aa65cc5c70856041424c8cb9040a148443e8826822f133c08b4f978f7242d27c6c68d0e853df6267866e9ef74dd433784e50f853d063b883430f093cde31c868e9e6b10ac4b64f2f868e22ac840885d16ba3e8435d85fd066e0cec3a68169052a21545a0446f907e11bc14a4cada0123e546564ef98c22186c3bc8c9892f7186c30b83b512f53bce30586130d1d38fe30486110d1d375e332868e9b931a3c1434da38aa6437a39bc48f0e6e12226cfc34b0751113e178844e9b1b3e543d34d8b882a104c6484d8987ae0f5481180450c7a0a3a398c7310f5d361e0408daa9b0b499c1c783369b071e1448190091f2a469c8914d8184ba0c926bec259064935ee9c7831e9aef33dc04b828e9aeb158c82891590b2935c620a8dc107b135be35b82f101aa38ea6b6c6a3054935ae122824905a135a614783e91abd359613582e69ac73e8491591ea9abf0a3c14286671f5133ae3de8ceb0bdd0e8e3de83a29ab742f48504d5984b20b626abc4132151354e385906e9a9f1a8c3674d4d8f7e0ea26a4c78b06d5351e1a28fce9a8b1d443ce4d41820a11e25d5c38f175534fe30286150ed534f66958d149a7314c42d34d358c82190c28c4d2f8a6a1eda695c6070c2a1b3a1f6c3ed0849349e24a936c9a4706b4661834521064d4a68fc0bd01e504460889210853b0a741b54d158c821daa045c33706760a5432f808a9a2720a46eb4d11868a1dc4455885d1f420cdc3ad82fd0641343e79582b51de532f63b78cbc9a1b134437f91789a1712ac1f08cb89a0f030c1754d0398c21234680c127004d33de67b828e98a713246294ae195c2416267ec26105b133ee361862099f3202c12c8cf7a3c602aa64dcc9b1e6931be2648c6e99eb06a48424cf18846479c2104ceb8a6a44ba672c4a707723f542ea4ce18e161edc2d0848b091e0fac2784cdf87d20a3266ec5cd0f2e3ff41b54cd9a0d615948a64cd7848a0c7252fc4a714bd334e050825d0509332e339828c998f097c1924cc38b5a4caa65fcdc103b532f60d290d2968f0e141be8b46997715a42638dc8997310ac0828205237211e2653cca71d7132be8048f95195d2f5e12c81a90ee222ac42e8bd71f420cdc0bd875b05fa0c8a65bcebf0bd23d42659c5752445245e3b783870736211c4348587122d32be1c38cada312161c8914ca987021f3c59d4ca79e7a17a47a04ca5a0123e5410485872311328e35b8bba91eb15841a387868bf715842fd444f8962035435b844f0e56223e44788f499431a0c3449072993b3bfc1578f2499373cbc3bf8f3699330ecc27e854a992f1adc39340e181c2039c0134c938ace065489f4c9182fe0a3a633c55318cd322e1808c8a991f14d42a48f9c991b38fc2828dea991706c40bc4c899df20b0c7a54073836a01ca643c11519070fb49024c7f89a245da63ad12f21aa41ba639c5ef0bda137c3e1496d89ea16c443e46b592da25bc01346018ede43a2223c19d18c9022e3ec860081130224000808a877712a435a83bb088d1e0e3c1851d0f1131be37f922498d31b843d390b32609319e8ab878898cb0d3c9004c63864a0c743a9830698c3048c7e34c5f930e262c0134c5d836a02540ed4c59815231561a781d898a71bfc7f3487f8ad2131c2f6486787c210ac27a85b10772102443f889310ce11dc3c591e4989f086410b85370b2617b2626c5330bd9312e08e870b0919312683585950eb60edc3c48ff1081131162e28f95115215fc8c44bf5899e17b429985370912168c1094be58b624b225ebc1a90ee21584455908110ba2d740e3833b0ce601d41338bcf84b20a225e2c5af24f92ebe2b09190972b155c84f48498ac221225c6c5512259202e1a5880a97132fb45fa4b8189424e925bfc6a327652dee96b92d296bb15848884b518ac246120b6c4f902d91f7e27c87de8a83191c2a04b4d8b724dfa5a5c1b3270505be032816e957302f49ca48d18ac22ae2129c5cd11a108f611e825295db06cc57645958ac6165259fc22725e52cee3c8838123112cde181907096671b849a887a49663123424583f1267d2bd63dd83a095db087c83d4ae18eee1dd483990530f65121624d83e108ed03162d380c509092b7e05485da87eb01a420883f484e309c41924a9188564ea2520d06507260e5475c4a3f87620ecc2b2931a9477266c4ef86b713f928761a6839e93e30ec41da912493b3158c2db9062939b0ed41d984cf023a12224e4c3b1076a16e426d8464937f0ec41d9856909c24c6a4d0c3b1133b159c0ce851292f71e742d349579ef63d3c38a8f7c920f255c33c894c91b327c44f74873871a1e8c295820690a3214424a84a7139921464ec849b139520de1d883b3014a20d62b6841e9017096414746bb868e4d4a35cc259063d1a96088843b091117de1f085b50abe0ee40c28509225a227c44990a68b7f1b6c33987408b2f) (q (ReplayFast.packedGroup 6 0x44446e988bf210231fc5e68d2317ce476c1a2877117be42542ff8bc89a4702dc63f8bcd2222079c0d28dd31176402410280fb117e420426e903316a131fe05b89c3138e44446e988bf210222ac45d90090ba215840d285c7210a2e8463f8be70f96339c92291db068a1dc45ae8b5117d62f7c84a88a90ce601d43cb912f17920f7c8608535258131fe05b9085174244440f381a51ba622ec804820501f622fc84088bd111216bc2e8924523b64c746918b5117d62f7c3ad817b00ea31d40ae8c7f02ca14d40668bd509223b1c28b5111816e2c1a842d269198541a607082d0a06701d40b24f7b89c61092763c42b23b1329630686d09923151c8d64c7391561e0230cc6190da12f5e1e884669147135c1e2846690ab029c3468c9125c5095e254908483ff018c01340b7816e0e1c75d839910aa2f5c0ff8391016e1e7c763834f070e1dbc76587c304ae228c1bb81ad24ce0cec1338665148e2e1407a80d31be9228e0f3856b18ca028c272817b02ca059c2f680fb019a16a4652881d0401095e05b879f072207fc1a783871d961f0c42a8bd70ede06b468992670676228c1338257145a0bb4579866584b20a5c143873905a5095e7638b19069e3dec63280a3164205ec8fb85530b623a0c28441ff90aa02dc1c3876f0f3e0e441a181ad20d2079c1bb820706ce20a4415882f0afe1e3c3c6889912461e9c0ff866f26ea158c2db8f7b26561f0c6398665099a447c50b8abb22222b020ffc1ad03ce081c414885d1156171c0ff825712b22574565833b0aa6196c403878500c21d7c81988c4a0d32f5c1a980b7151a48446894bd797ae41061a78a4097af02dc1c38343203a0dcc1bb8aab1a262f5c5bc501d84822bea809c0d31da70ee44794ec78ad64ca2741cb21161a0ee458c4cd1974e41045d44c8b83ee322a35ec3430d79333e3dc92e6816f0d0c05b4847804e0384087815c816f211c05b837f275d211e05b837f068641a4414837306e24e5a3c1d20f08cd199655e8bd7170902de93980b68c6b027c0cc81d8816f215480980b70ee20e0c0d68fa506ee20a45cf88ab10ba0cdc19d82fd04ce18d41a782590cc918d69088adc816f02dc31a86bd869e3ae234dc4592435199635c82870eb619cc3c14635872a4eba05bc1e7016e0a461c181ad108d095e0f3912317ae20a20ffcaa125f62e4205bc66503ce171c86a839519a23b1c66782a726020a5c12c830b061a3ad47508e831da600e40ff86bd0c6a20c412b901d04120a441498827016e1a6c43e4ccf83ce4ecc1778aa1224648444144665831e080c3b88383035a3e941bb882916f2217419b833b05fa099c9df856b069e09647658ccf063e0c7414282870f7205bc05486651f514efe3b88f2f15554eee26d866e916722cc47b53b386ee2e62809c855165e4ecc80953a58b1e3ee2809cafb07061e5c86a8a8d16524844809882905de4e947df8af290ab21549dd8373164d4eee0d6838306861dc45db8b271f4a0ddc4148b9310ba4ee619b939585fa4c0242ac855272946968d2802690ab0d0c42a93b387064ebe1a78ec690ab15642e3834310aa0dfc8348829201220bc455885d10d222ec1cd8f9905fe175c2b88771035a4b0c9638787067614b43a686270e46197c1fe88f98ec623e433e485590aa232445d90091f494e5e5468bd715e521561c18343072221543cb8c750eda4e5c9d28a8d1052069479753a583ca448c54653978ab20da417e92c290ab15645558771035a3cbc41488bf256e448a0f5c1eb00ba195c14a885504d14e561c883830f8a3b52908c1a524214e3e40885fc879f1da41e78518a70713740b14d718b7213642f64c55833a19bc2db856b0b2a41ac3238d7118a929fe12c8a7ea6ff0e0c9b6cf2f10511ebe99a80f080a70f346e0933526be014a2f2c5e50df613342c78591090e15143d752138926484a99fc559070e1dbc0d28caf0b1622ec95b8366a65316e45ba93290bd94cae3379375265313643e1531ba7562a32048c3c50aca23fc048841ea63303ac0b34c4d8b7213046269154a5e713042f652df89c219ba969c56b0bd94b261e789d8a383470445f52c38ee206b496146af8c421b0421a82a30d5d4b0e19b885f20c220b496152c79e82240c486900920c24b0e7cf92b78aee175a93cc559258d46de28f91b6a4e70cfc52047898cf2157445587890a4e428291ec54918e948ee27287b90be541de2549076a44703840b3521d852e4d32908c77107063cba902c72f20dd479e1f09124a3cb171c0f787910f46246c4b6842b17a947861c391e0a0ef16c41dc867920ed35f61a78d7c9e930e647a451e381524ad28f0c76f122e147c7fa51a7835a245a892c1050856449268fc2c91a3d46462b680a9069e09648fd8271064a47d498c51858c860f5283bc55d20ed45e690e8c7489970fac26591aca18b154c86251778eb61e0a8abc6730eb61e02448c4b101aa22447ce514ba296169a8a6c569098e17aa887c2d305a21ac48875125841646e489250778a0e22943408fef120a41da7facff50f09452e3cb8cdd06d644fe356843ca25b12647e451299fbe169a292c52510f9449624c8478a22312ac215923aa1d31dbc46e50e18cf22d7286fc6b7148d43563dc9272a17b158c82850b78ad20fac263841ea153098c16948ff876623fa853cf2f1a25427e1ff88069123) (ReplayFast.packedGroup 6 0x1ce423453d1837648fa9e7c4d708d14f3645d85d8a09341242ec53cb84da0a329e4c3b5076211b29e3cde1027639ca9e2c58b18854f0e459876096671e9c2938b3281970a840654cc78696331a9e0c7bb2235162e2ad81a5071e1dcc93e858b0aee0d9a9dfc77306cd4ece9978160a2a7224c8048105041608242949152a75f0694105539d81524e72994c34f26514e862a2848c8e4b19cc3924d1f8092347a9cec56d263e077a412d1f5051d07ae41281eaa72f0d3c12c93b4a58f0d0c1c1839aa4ef13f493b52c38d9611aa6c6c2ed02891926324831c99af12e417f4ba3819a2e8a52bcd8d117523e647c8a5309722f1a398c73d0e6123e625a84b314ad230e1258cd6908302547ec44c5823a1314219848a904b0d0c2ac81ad0706230c1cd877105de21042eb82ff0aee1c8c4128f9e90831dc40d688bb117e402486188ab23d6082c19d878706f6017432b884110c507ae2ac92c706860e0c961874d035a1dc42e381eb0bae3e6417f85770ae23e7c41488ab100e1e1c1fe86270caa23e20f5c34307061dc40d688bb117e402486188ab23d63e7c105833b03d61e1a43bc80d10ed141e2d58506a697140427f8306a65709ac039532981523f6298cc4d50e8549ee219927aa25313ec2e5843309861bdc89450d78b96435a1e8c3d10a254c0e2198c6ea5c7172c21984c30dee3ecc36386c12139411625a80812089488e0bd93029a03048c68051e9a446128c8f452c185e2325a939c0751015488e294847ca4230bc4395520f8e16481e21984bf244947de2e586f7213944a69d09128a3e7130c21986f70b960fac8d0909d0d8e0f1c7d9509d8c423f7c84e51ef885604148f751ed81f645ca129c43304a547961f586dea383126c8e0939c9f9716bc7e593bc8c6b0d3c31a51d78dc2475c81651d98a6a47ca8d2cddb2349142e0c2850aa2b70d1488f8d12a2b302fc07b4167814e059a7e6c4a91f9a1b8421583e1112e472c2bf88069de741ac28c856520450a2e779828aa077190c81d509f8ee20d0c84f51518eb63d0288ec14b05a1444603a828ca1ef03840ae4541809e1502162c2c51d7d432625982fe9fe31b6c7f8509f9f4a48ac85050518a2645648354ff187c2237c45d889323d9324e3b7911c99230d1c0d2855d0b8e1dbc657838706ce240c40891230afe1e1c2fe909f1051322e0c98c8a991f15b40cd80528c470ad43114c658eb642f262ec189227924160fb82e7022a376c07086a584c20b42265ced5072a3b0a1dec24b04920d920b3c4d72631026605b8167138e270c55b809917be132c5f38905179219e41de93ab0ad62f3425480a3069e319431a81e102f6064c2a381b5171a009c1f08bd5099e1a921dec0b709962f9c4828bc90ee206b404c8bdf0aa613d40b38ab70b8e2f8c3e585ab0ba612cc45d88a907c22f541de8bcd098a3b7a482c0b70132059c55b80a50ada24149d584e11921241605b809917be2f8c26587cb0aa6059c55b8b071f322f1445d8beb20120d3c8f590c917421b762a4912e899702dc0d6809917be154c0b38ab70dba2f8c9d5856b09ca48ec5e68beb0b620e3c58381e709962f241dc80a302ca03ec10688270d02324c28444cb816e059c55b86dd17c615ac91d8beb071e13942f685930b2202645ef93ab179a1dc44e189c7014a24140cc8193099646b48f2854711fe2e84864830b05420db2482c0a503b606c462e46dd816e06b404c8bdf02ce2adc36e8bc9014631940bd9165160e2f340f38f9909ba454445d46df823a481a36ec0b701322f7c0b38ab7160e06b40f38f991176402487b8204877b324c8b243bb9fde230204cc167016e2adc4e089c50b8e02649d5866f179a124427084e5099e2f245f38bd5160e157433c83e1085616d40d6877118fe1d6c3c08903120a242c44988a911123fbc909847909ee13e41dd84090dbe1b740838109077931fe2b3819d20a124462048ff1214102660b380b7156e2f8c2ac8b0703ce16bc2eb88bb117a402440f80990f9606b45e291eb040a2fac5d080fb225e028c647815d02f603349de4099816e2f8c0b38ab7160e16bc2ac85d7117640240f389c3138e06b45e291eb040a2fac5d080fb18ea1bf417582e90a920a8404c891104ee09ac63f50f98d960b62648c34f0c6a324486450f781f643da205c3e10926102a649c17b18c931fe649802698bb138c0528c5d244643ba42ac6430c82418a0b3c0b718fe2f8c0b3913117924ba442a87b917ce19e48468563160e0d145ef81a5215e1f8c4878b5c90ab02dc5f5876f016e31fc5f18167211a158c5ef84f522622f242b081a50b8e2c1c0f385b3030a0e3c65691231022227c414915b0385059e1a2816684af011c0d04167816e31fc5f18bcd160e21545ef818502ce2f9c2da81e70ac2069485782571022204c5e49009103e13848884855868a2152769c89b105e0812624c37516f9215605b8c7f17c619bc2708bc9099e2f541f0816717ce19e424885b70ac62f3458385b503ce15840d2878918922084489817b040203ec87c80cd102e3fbc0ae80752201059e05b8c7f17c62f3458381e70ac20694272866f17be06148ec90af03860cfc03a885502ce2f240668ed2a3b316d40f388111026402440f9111840a080407d80cd02c5421632186d0877b0ef489e50338ac20d143b888049a4709649a54c7f816e))))) (q (q (q (ReplayFast.packedGroup 6 0x42c2a54d20b1201529e31a8026a48f06cc31a834f28ba07840ee84eb0126064c92354a58352447a23dc82f124620ac44c81050dc211eaa51c569098e4a0491243a3845a0d341d15489a9122f929b0c05126c1528611d9475046d527e1c1949d86824beaa4dc081093e050aa4cc0a302b908360d68773071e083223ec3e1093e11f22b9c559093615cc9d48893113222ec48f85d50aea46222b9c5590ede160c2b992a4a92f496c9b754959916516404f80932349524e2d780d105da51a2a48c1850a11523e11a8098a91b088c8514a5794ae374aa45c057034e070aa44c89f1126484aa43c119021a4cd46e0815ca86b41ec3cb8549286a085aa42c223073d51f607d82168a1716cc28553bf833e51f297fd2ff277d493e06991ef0ff6493a029c19f00a5520e00b80f0a90316cc0c28200a8ff4e248cd547d832e482aa3dc5b501a644b2a3cd009248151de0cc9328a8eb06cc8ce521b87ee0ee42558dfb24363b5aa39c22d0ad60d340ce942903b151c60bd80cd1f9551be04f81dea8db1f049bd546b852e43faa34d3850bb144360d98221221951968f7881c9ffb1c2c3d9480990120632451d0811ff90246a3285a30b26135c99c88a302e2038c04890dca8cf151420f54658b46164c26b83c901d2119aa19c1b3286543fe0fa879706d511e621590ff08f1518e3b787a6a8c318e4367545f82521edc2d085a5091e151c10d545d869e516e0548fd6818f403c35180c705495166147828d04ba09ac8d24601894a1802a2bc17b217951560f38290a8a702ec0784b97849609241b74a458b62368a106d359041928c65188a4496732e5c05b8b38994b180c6524d3f9a7e45f2a28c24704920b9a518c0b7146107ce0f98212a89f0044183429d804e376c14e544d8de24892a25c21d20f151261109038a88f089c10b54458fc642c2a21c8931f2a40b4412c5270f4119a604f882480e7024c135807305d619a47ff5441991602a441291a5036a320a412c19904ba2092979c5b925e550fe12c841b1a4550f625685d8a8771efc9735439868a4282a1bc7bf25754f967cf81e703d5226e2e388971136201c41793e4a21b44345ba5435818a1edaa19c2210ad64f847bf8214a86315648b68b3a838b06a41a281c4a4db49b43db542f8a7a14042cd821b08ca11ac025920aa85b1b1c31051c18aae0f848e0542b9b824142a14c5b71b8235d2a13c0e501da009a849c2152126086a624c373189134d669a851920d611842b291d09cd718cc73554258c7a0f6aa11c44108060efa81cc56b0be53ad61b090309cd7141447190390ec90d661aa83591d6904c67618e6b0262380aa10c37316f10f0e01d83c2a83f1d3c3aa83228fd300c43f48084a83b4dac605841ea837169410d54198e1604a499e52cf86824b3aa0bc22525d9505627085690bd5504e1158b74a163157c85854118ada23fc0138095083d4e661c79398a81f07c4109540d845a2dd28f7c8932012079c8f74bf5899e2fd2089c1b5043a044c1094d85814a15b42dd83c52672135c647841f032a23fc071918698d31dcc6c24877892e31a21e1c18d10ee0f0a0c5c1690315016e02d808681e7008400a80f2a81710e424751d7892e475aa04c17103f54fc645d86e127e12c462d585ad0b5e2c42a03c1e722de1762a02c35126d11fa63f4823ca58b156496254039632125458e53bd8b5e4ef440f88bd0bb150062ac9170a7ff08947f653fda7d64e169c28144a62f07d48978fb70a924c5a429c5590cf2174c42987809eff07840ee806300824e6a7adcf7f1eb61c5c7aa4f7f8e361c647bf4e578efe395a65fc567033632fa707c1b3264d21d60f781ad07120832015c057005604bc042483f877e21d441f4e079c1e381a8a5c1f50f2e17348a553fb818a49b29fcc51f0a521032683cd0705493ec60fa87971f614fde3dc822525cd14562b3851480a7159402953f58d560a929f9c55905fd4fc64498f9508f54fbe2b083470f0931960bd8c649d571ef49ba4ea38d461a7c1b540d9806607f406c4e0f856a0b0c1608e3a9c0f383c15e82c71c0d383e77f82bb1c1d3a067558e810a0a3a8a91fc24f247d4fb63b9833a9f5b12fc7d653eb8b5a12bc2ec50ffa1fe43aa9f4c391013146a626a83c908ca119c39c803f084111ee23e847b0a4e46a25fac11b17ea08942c785930912151c10944c58dfe13129f3c7bf25d14f8e9f187a3123a2484403882d27cb160410653e38b0e15fc801820ca46322ec7ca8b3b117e1dbc0d483851e5d42ce10582090a5214ac2c2858708fe42cc3d44ed38856126408285b501a6079c1028ed3104e20ac44487ff24614f860d9822104314f7e2d788e08c93192419053dd8b5e175a734c6e11cd14f6e0f7837f04114f5644c851b08f9320e04b8c82990f029c6434b4787062d1a5fac22517e94b562a792d48a0f153c2834be58aa22f92921c49f2485447e1a2911ea44f125c91351fd894a47f29bbc4fb26ed14fe0b9853e8bff0d142ff5359893e4d62910c55d24413f4e2aa8fd29103124c44045f7892e17da842d08508cd4efe8ee87b490e707bc7ca90090f2221ca8dcc1ad277d350608284a327aa0bfc2bb85730a3608248dc8d409da70414769847aa3d3041425185d911761edc80488930db647a29ecc4b9279b468c9e653d7896a237a9eac4a30bb2454c45d53d38e7e) (ReplayFast.packedGroup 6 0x37e45234111818a0fdc9d58b8515e6330c5be834d28e653545c883b91db2395406293ab170a2bcc6618b7d1bf62e645cd834d0ad6266c4cb87bd0bbe2e7c9138b8b23fe18d405181b10222059272acaf319862df46fd8b9927562e145cd856b018a50342f687bd1dc537ee72a8b7d1bf63e4e6618af29bf72bcc72a8b7d0ad635c45c28a4701a603d46fd8df29cab15ac6b88b85018a0fdc1a687bf28e617cc5c894d509ca2bcc07a83b9148e034c72a4ee3899e2e7c9138b8a9bff2a842b08b3d172617ec59c8af3046a374c45f88ab0ee20d1498e8b5d0eb619cc1a5924a9673073404c45fb8bf62e7c5508b3d1672162c5c94b398bf62e7c5238aa1167a37fc2b185b7149306948ad45fb8bf62df45238aa1167a3b8c3de8a491f6e2ce45c1926b0dfa2e62771c5fb16fa32be11981cc8bf7291c5508b3d07223b8c2fd8231018917ee1a381a50bf642c45cf8caf10213b8e5be81a5148e0d1c2b08b93267e41147718b9e9bff2a8459e8dff1f262df494480c5215a49ac5cc50ad818a1efca1b8edf09562e127c9c76f034a0d4c1c390a69bff2a8459e8b91215a3e4c6ff8b9ea15b139426784db09c22e645c58b85170617dc5794f93948e29245238aa1251217ec771c38304a5292655080c50bf629245be45fb8bf643545cc4dff97222a841c7834525f62bca661d42107222e6c6618b93045652bc8518b3c9a833ec48ce4cc39736232445d9009198608749f28b3c99870e4404c8b3d18d7428ca104b87835a499c9f64b33870a468c1a090e694873e5444986e1094a2cca129c1a504a640249208af284a7291c5c188bb14862e4c7c98cc31a822e641298b849487291c5c181bd040603145218b39834a06f45be92890f7a4a1c48a8af31f6a2e6426394e11709290e1c88230947b43ec5794a318a9206cc59e91eb16f21e5c83791e924b103160628b8314622bcc89890ef01ea50ec59c8a3d14862e1c524c7bd0749290e06992991c0528f636a8a3d1492290c3de8ee2967343bc523913121de03d4a1d8b39167a2bb46ff8b850b6a034c24c8c6b17322e6c5bc879128f937fe898943b1716131c8564b39a26243bc07a8b3898df12649274b39a87644c45c28b99215a06b476994d694632e0c0628b7d1462538ca628b3918dd37ee1cc91f898df15ac89880f5148e37fc637887f0bda2e2c24884df222a2e62637ca4722622e14069858f0bbe42b46fd849918de2e2a59ccb3929c55316a7194c516f942b65cc8a47215a2e12518cb83018a28c4a71caf329bf2df459e8aefa0f25082518d131170a080c5be8aef14622ce604c8b9a95df2df4a718203226204b407a94df098e2bbc2588b3895df37ec75e80d305e62bbaa6fcb9929be2e2aa71d2e70f7202dc5ce54df893211e4a62c0b715e111e608282f31da614a423c5115870e3fb2877d13109c243ba86fc1b3216704641094fed8dc211ec08290b2818b03145c14ec983ea41ec2a48c6d9f62085a3f4c129264103165508c6d226203143f48fed01ea2df45c28af3148e034c1798df28fd331b489880c516fa16a42db8af3170a2e4427a8555030a37fc2ef90df025a2e6c04c8347167a2fd45c585c3092e06a43b891db1d0e3b244088813062a22a434080a71d4a0f9c28487e91b51437e5c280f5148e42b625891149bff44c45c292ed01ea42b45234c6d95e62e640628b9b22622df497384df0f7219bc5508b9f0ac20d1c3b7899513322e440c283850352476c40887e31f2a311448787a30f4e196447a878f115e29145c248af8ebe1d7445740c597064a1c5cc8af321be5314a6f8b3f173e16d489885c901ea291c06984b1222a380c6368c6b098e177c5c58b9b0dc237fca3e878b0f222de40fa80c5288d51f6370842b0b8a467c48d891f10fa22640f2947d2609537ea6f93fea98b44c45c2528787221efca6250df95e62a849438b3d034a15a48988391173e2e143de85f3298a437c2638b9929c33b4c5c550dfa262531497686d5148628f4771d0df1dc54a1ea708b3d148e468c96f8811250e2e42a70d131025a03d459e8b8501a60e3c6fb54df8b264bf26fcc0d301ea37e2450c5b30abe2284a4854dd820a0832a6dd359100e160492654d98b02201aa6bc4c7171551960f3946521b1425e2af9096a97b52f457951c7820a127c1f081a5238e42c2a6ac3d723020762a69c1a51fa537760698ddca9a3157c8e1c081238548fe1238245050d01c6038923ea99f0d048814dd59baa0ba21d3c223074d533605c8f88a997417c85751ff845247fa64cc01b004a06ec64c54c989ae11aa440c3b91101531e0f7905c87af013c1eb54c5a5ce42d42db9288a25316ec89451c5a78241642d291c484a7094c5c552f7845e4bdaa61cb7906e62bcaa60c22b207152fe98b90fea97b2a8459e949f1721441e9ba9107122952ee31c872d0da1355e22c8d56a97322a43fd48e38076238a924d02f11ed21360b4884c9d6f3adc6f882b31bf93a760229248962f299406b8a28950b0ac41608e9c9427284c06a80d71421284e50980d11509299e53380d101aa2c5a75bc2c705623ada772cee51dc21dfc7654a6794ce035c51554b78c2a1b5aa5ac2a701e952ce282803b02d21d343ee45fb834a15841a38679096e02042fd90b0a9631dc479754af84560262a56c081068e12dc33c839b10da220c84094aba7f2)) (q (ReplayFast.packedGroup 6 0x2a842ad85c117360d14106834b199908360d4877116ba44cc5a8407b95e6044455081a9172213d403b8b9325420d145cd407795e6002c5fa80c517160f842e1852c80172e6c0888aa1041a2e4c2ad85c1148e06a44cc89950ee20d149b28b8307962e442ff8565170a16b47c884af19ea22ec45e92c51f1e49e40bd888900f601dc3ad8517076e2bcc069947b02fa11242be842f001622a21e5c111154208345c9834503524a84579420d948e0444550899b132e2e6c2b08345041a2df41e58af30bca21b41b98b7903ea0ff45cc926b05e62e0c1cd8569070a2e7c3cb90ff06d24c5c15183030bd2178ca0c8b8b0b86212429683df0ec62e448ed85b310261a041f4919929211d8e27d87629093044455084f509e62e443b1c5ff229514b60888aa117360d142b08771035214b445487e3120642bc9a98fa118ca2e421feca47041a2df40888aa117360d1457985e506e62de448e85610ee206a41fe8763116621242969445170522ce2e285c3173e16ac5c547638afe37643b148498bca222c48e811115422e6c2b08771035215a426f8849102222a427a857f172237642db8f97173d21260888aa1068a15840d490af03922e4403a92b50d1a17fc57784208bcb04445508b9b068a06a484090b1215e2e0c5c885690b6e447a1feca4702222a845cd83450ac206a41ef83fd123a420485881c910922e0a1fec3df148e08345be8af30bca2e0c1fe884980ea48b21feca47041a2df457985e51706137c2b483df02222a845cd8561035226644ca85fd10922ebc40986730c4e1954340841d06e60edc5bc83fd0ec72e7c3dc94be8bcb04445508b9b068a15840d48999132a42c404083e107c6204c4248baf17161a0433b83f907fa2e7c2d5c7b90bc90ff66ec85750f1a1e3ca4888b30ec50f2e0888aa117360d142b08771148e06a406290b124d6020440887e3173221247ca85ab07fa14b41f08b8b099a0f2a1fec57f19ce37641fe45ab8b8a33a41fec7b9173d0f2e33783f707be0ff41fc8da91dae460402291bb1fd108360888aa117360d1411380c524d62e643df834b1d950826272866e82230f2c59e811116fa087c0d9899b132e0864989863524150446106811117263e641048b9f11763e546ec858322322de444983cb167a06cc4cd8997233a03ec0948b8b2752322c5c19477241508261048a4707962cf40d9899b132e530c0fa821b0b560bcc5cc86fd20de14d4645834f24160664a3745ab99860f2c59e94c315e606cc0fa821b01f61e5c1068111172608245238f99117e22ac1c885ab0a9e266c4cb8fb106d60494094876d0eee1dd498b82a3191646945c58b9b0f96188425190ed1e824b141328b850eb619cc36383d30c990f2e57981e7041a04445c98209148e3e6445d90090a9e140c4cd8997035a49148f58fa522e249345cf8b7916fa03ec5c587970e164f047db906f143a15141ce848f091a5104865420d8412291c0888b9315be2cf46fd8b85095e4fac45d820d171647bc579420d82222e4c1048a4715be2cf46fd8b8527d622ec10691a3173d083656f8b3d041a079c579420d8412291c56f8b3d02222e4c6fd8b8527d622ec8048b910ace08345c183eb09f61c2c0d685ad146244d445e881f1336265c10280fb091e502c579858f217243641e591be9bf72e441068b831bf3067499c4adf972206cc1068adf170508361048a4702222e4c9eb834f04192bbe5c583b728f62e12106c20d167a2bbc5be81b302222e4c1048a47118e200445f88ab096a155c2b3819d03be01d46618df920da45445cd4df995e6291c5c280f501a64e041ca8e4499870d0c5cd4aef8366159c10f8351033a0772475c19d0a2d0836088820915e6080c1068237041a22ec80488eb03ce04445c98209148e155c4cd8997035a49148f5924d22e22e7c5bc8b8b01f61e5c3858fb7073a0baca4a827b0bb5083645d90091f4a0832475c1111726082452385af034628c4920838f173d083650e8b7c84132bcc1068b3d035a04445c988eb1706155c7c98b7d041245c407d8351240251c4a4c48eb841a2cf410481ad02222e4c475817b15e62e6c2ac94011f9603ec066949891d702947c98b7d04120d440ec420d9f26383c5be420984523e4c5be4111841208ac08842099736291c6618b7d15e608245cc82f3041a19d4a6f420d948e08245cc8cc316fa0bcc5798b9b044219d459e420995e6330c5be9421041243545cf42099736330c579820901ea2e1452380d31bf608845be834f167a079c3b78387035a499c1a191a3066e393440e82fd0bd24364724817b09560c849178b8284132bcc6618b7d148e2e6c5778b3d04122e0c7da820d173e1ee45cc86e985e619d61a19454841b2cf45be8b9b0f3e1f0c1c3834f01521a34146834304ce2e1a104caef167a079c5238cc316fa16e45cd856b133226542ae8e550bd637e438787b9173e1dbc1c390450cea19dc8568209105e248c8c487a70f1a1e3c46688eb041a1ba2856c0fb020a48245c55045973e1dbc2ae91a312063b8e1a187869bf32df46fc8b9a9cab2bbc59e8cc316fa2e6c26c8df9a13e2e62577ccc316fa08845774cc3948e2e6c2b5899b132e08b40628dfb069a2e6433c8cc3170a16e4a0685ed0f7a13045cf8b8b0ede1b84579924328662cf2661caf3045a03141fb843f28e62e441dc834d29aa) (q (ReplayFast.packedGroup 6 0x37962a4909292c7271c4af81f513ca06cca25821b01f6258c4cdc99b127e369e2519492939f0b7c87f496b939e25ac8ed894c93930d448ff497f8b72431c726492b939224ac4bf447b894a11ea6cfc0d51cb1361e0d483410ee6170c27a8555215e204445483e113a9342e4af8341116533d62ab9213112637ea5c5c8c71002050a548d4a12641253e4a78a9112992e1637087730f4128763cb85cd076a13f490e85a693970614967497f87620ed426d85b908cd25ee0fa944692c71e5c90e8ccc8d6b28144bb897f12c616bc4f2855912f612842ea88bf21021ad44af8945a3b627aa35ac9e512c6411435a897b12fe28744af85af0942182430b86cf03d20ec44a289cb0aca2e140bd85170eb64c725c2c55911da03346ac4a1d8b5e257c4a285ff1397156425085d5117e220c71f89d50cf249cc648497f92c616bc4f290450ab225ec25085d5117640244bf91eb131606cc10f8b8a92ff279482286b512c625ec25094050ba238fc277897f0cf227524bfd04513ca008400d8edb043e04ac4c58e7f127d25ee35a89fc92c727dc35a89fd12c627ac4bf90450b920d4c1d884fd004a00842ca89d90b6e0c644bd80c503f525fe4f2904512c60ec4010801b167e1ef44c589eb0b2a27647558313045e24fc09581051cfa0d5473b4963802a140c012896303421ad482289e512ee257c0c2897f137e38fc4ea8679093a17dc74b84db13bd25fe4f28021003624fc252897d167e1ef44c5812b020a399a4bec9e50c2e18443868a0f0dc23a6c74585e91d31258e4b185b312ed258e822822d09ea27942e1897703d2258c5078cf50dc246d448d891d123e21f4441889911e210ac4ef9131275627545c2893e92c708b459f87bd217e262a495c0eb0da11ad635a892b13ed25161ba899a925741144958a0f12871eec9bd492ba7be25da494c21f1439249e3dd91c48d6b411400a80210f7e1ad41169039286e139407889df208a50342c9822d13ca4114010801b169604ac4c589771a8e24fa35ad0450f7e279400a80251a161ad411792ed09ca4dd42f981a10a6e257c8298927264e260a493c9d50762124c1dc8e95030a25da35acd0b208a1efc4f285c31caa393435a8943128a253c4a6892703d216d459f8227085625849ba879112a213d41dc8ec48d6b395400a801b0156393401080f11a1641143df897f0d6a089c4b1892b12fa2e0c87789828d6b005400d80ab0762009401093750342272c4b586b512520ee40408da69397272c5368d91139d272e1d881851d0a37941dc80d3126525fe4bf89cb126a089c6c34d0ba08a1efc4f28d9f045e395472690ef12be277c0d281ef222a447c685896aa23f0e844ea833f29a544564b78a6d139e020463750ef876216544ec90ed86320e82685cd0b1251439e0c28e849b3f41143df8d9f20893c9e29a8fe49e431efc5ba4ef19e4e0ad47784eeb9e420ad477550cf8b221eda865c2f3073542c62db8f96a15b08740d992ee9cff041473f5033835240ca853c3412161414e4ef898b044a4ba2726c3b1002a0ed40108e4ca08b271c1b98976a00304641744ff38b7626827e6c22527753e4e27282250cdd3b5e2ca831b13b12e16252855d0cf20f845c24e4d8b7213642328e4d08cd3b1691b947a9cab0ec41d9928c9c9b1b2c0774ce58a9e3392722c95f01022752707c3591d8937fe24d89329bf722ec6934ddda40649026adc2290751351e0828ddc9973069465c4cf58f22283a1c0c38119e933ee0d49235223133d63c886e10f4933a611a80b6999b173c0fa9276998716dc4d048eb8ace23aa654c1e723be4902648c557224131ae9c285d498cb16e42f54b9f834a53425cdc15901e92e663648cfa972740948334b91814e05925c5c35128b52e168fe9100911b22342244b8383d2157c1dc80d316f306144794b3d833a433a579c5af0f224624577cfdb26dd234e0d487731a8d08fe11f865b11a52b7e124824702320b8a550c22521452a7e0d48385132e0e6a523c2f3109128f61a08343153d28c61c281a9216231144084999834646724cac771070606b44ca4997a96221b24cac241214d22ce17983851486439a424c34503521dc41c28ca920011d8e3b8834305e642847f992c68bf7109421083c911fd17961f0849d0dc24d448cf457982524822296c0810cf212dc850890b121a3fbc40c94aa8a471e2444b442f83ce32421fec50b292218cc9e142538bd23d0a088c76f068e356ca3140c5844e0e7a03dc5a308c901de3de83a080172e6c0888aa100ee2e4c005807b167901de129800b167a04445508077018a2e6c04c8771068a0d2c76587bd0f7e2e7c5cc91a320a5094e0058b3d02222a840d4807704a608bc5cd8b7d15e652f47d285630b6e447c414425380162cf40888aa117262e6c03dcdff16f20e2451e4077948e002c59e8111154206a45cd83450bf62de48a491eb07122e7c4148253210242c2005caf30222002c03b822316fa08945c9837316f201ec5cf83cb83ea48f4849407b82222a846e99231173501de00589971336043403b8b7d15e631ac005407780f62bcc0888aa100ee2e4c6e983cb117501de03d800b02222a840d48bf5018a01dc9dd937517362cfc3df8b8b0aba15e42918b85173e3f345cc43cb833e04445508dd3117e22ac84083cb170615941e685170eb64c745cd43cb8222) (ReplayFast.packedGroup 6 0x8cc304839103ce4a24368810712be27ac8ed905f2901041e1d880cd01ae4f3c4ef403180620e8c2b78203195d00c69bd88a10b9a0e8c30b8a050e1e25dc2b782030c22182401886730d1e159451f81cd0922054c26b81590d9e356464c876d0f5a0bac13a8e071326251c2d78345258900c61d883b300621594053842280632794502856f12ee0e8c468812d0b8600c44a989d111b215840d283e10ee2201466d839d1ac100c625088c9117e220c45d85af0ab2170c1d58771258a06b41a29401129a2494084810707c2102420688a90062020c27c87d0920f05f43e948d9868a254a468c70f11b2241c2ac85af0bae0d2c3b8931d068a4aa2450c3a30e1e51b21d1c3b10c3618241d188a1045e259a450c61b0c120e8c1d8876b0b2a0c4c0bd831919861d6c2b7820313ca008400d812b250601dc450893f020a27f42528e7b1cf20c9c73a48a18c2e1844386856f0036080c010812b140a279400a88a109a602ac4688933126e25042ae86790bca1dbc63948d1820a252c46886e11c8a3682468c95511a2274a4a5c9d712c223462ae894a914312444bb856f13ca24fca3289de87470ec44ec89770ade080c4f286170042184400d83a31caa26fc09589fd127e0414450897d141e1c341168e68914339544fe87bd1f6a277c0d68ed287470ec44ec89eb12ee2794502856f1142170c27a855313aa0f843b881ad100e20a492283a3141d22864ea83b113b22284468897f13bd23464688015004a06844fe8e3f0cf212744c889db12a2069449591c314d924ae30b8609125526464af818512963a24117893e91430ec44ec88a092df240ca1c48a1887e005401281a1076227ac1dc88a112be08bc87349678ed637ec2ca494b893e47224a2c76b063d24d66f582b51bcd24c62b58230925b03440a2456f8d6a24b42b748a192be24fc4bb89eb13be2754722849907c20ee4450492d92622794502898b125a24d44a285371296259c59f896f12fb005401281a113ca257c49f897713fa27ac252818512f925be1d88aef13b1259e4b789c692972794502898b125a24d44a290a2926325bc4f28a05131624b449a89450a6e24c427285f30f7e271a498c9e5140a262c49689350a6e25144b78d711caa4bd400a801b01560084078894b136a259c4988d91136525be502898b132227944968935128a428c4b7499b8b2a0c644ec499193ca28144c5892d126a25142a481f518d925162a48225128a25bc3cb912f0bc633324b7c95f002a006c49f8a0f1a160e144fe8e550156315c4ea49638b2a488c4ec4935931624d43cb907b233a33342f189cf1f6d24d64c5893520f6251611389c6926b262c2e78ef90ac615a449689e512be27ac5078d8712ed15be2b789f6925b262c35a856f0db227da2f2c897123a17922b7c98b0ade258a493c21f124d15be494856f0d69234e3b881a9115115be9bd81cd140a15644f288d30446266c17f88bf210222ec49685d10ade173c2e1839d126a26442778af512d6283c77c83e10ede068c45484f512a225144b7499b894637fa4c8c39d002a00940d0875b064217442b785590b9e170c17f88bb117e3e54840896b07c226443c587971df2283c1b182110ede42443d04991802a006c11180ab01ba0e7401281a103ea0ec401086110c1233347df836b01de09c44c8828d1ffe4f4c2de499187620b6c8ce81a304ea26443b888a8932335cc2028d78926b266c496c1cd044607d446985d1140a0ec400a8021132203bc4968935233a14dc50e8e071cee16448668b6d0622145a73bd0630636144a50ec3b1076a185c30486d10dae16ec23390630a261cf48764991876200540108297143a4d341b2894f05a60b4407886cb28d924d64698015039a088c502802101de24b449a83b1269a0d944a78e04925b251c4c893651259253e18783110a3124d616d834b039a03ec11188d30ba20e844a78ccd0f2e1f0400a802101de006c055828d140a15644f283b10ce64f4c42882ff117622fc44988ab1269253e00a801b015628142ac89e50b5216ec2eb88bb117e224c455828d0ce624d65ae894e91a71ad40fa92fd12be234c3ad8a050ab227941d88e770aca144483185a9126a175445f88ab2102246249ac4a3092a24d273bc97712be25166e988bf2102251450248d38d6a266c469895e9ccf4c0490e83130a252bbe1d88aef0a2637ee18c839e95df43344bcc30d073d234e502856503ea15641d88dfb11a62bbc28948d382f60c4c1b48797263a234c4bc4dfb8aca15641d8906315df16a492d85d6933728144af899b140a496c7cc499ba63a25ba4b1c98b12c61ad635a89ae92c7271c4b18a0f1336258c50285cf15de15946fd81b31df137ee4bb895f24622322577c99b12c6173c57781b30ace3be2577c9d513ca281424d88df11760f842ac85d10ede07d484981a3070a31124cdcaef133633343c589c7140a25dc46488bb1f2a3762577c963141d266e57789e5138e25dc29b81f50ba24874849944b1336086a577caef0ba216f2577c963140a27945778a0f0ede15642e785c312ee27ac4ea88c909ea0f8445d88a903463be2577caef12c627946fd84d5141e1b844fe4dfb95de258c4f283b10766107450786e10d1a27f2577ca0512c616a45078aef0ede1e9c1c289c6933703ec4cd496392ee258c2e881bd079524667d089190389)))) (q (q (ReplayFast.packedGroup 6 0x93427d85390a5e34c416a862f0e42349417d863d009628741c883db235a06f4075823b198902b6628802f0c4620cc42788390fda20c48178491029e0bdc69680db02a6325402b81350106157c22180ad1a11110e12882a7049a311c27988b90cbe197417c81a9115223bc97582d282a731440a782f71a5a036c39a83f7011212040a984ee81b731440a782f701b634b20a7cc51005e188c41c87ed006a34742228c95029e31dc09d808500b2342422182791a59053e628802f0c4620e43f68445192a02240a7847f1a5a0f5425d8735261512ee6968c5101b700bc3118831205e00d468e80db1a650f5612882a707a911fe017862310721fb42228c95107622dc418902f0c5617e469982e116823422221cd1704a20a9c63b82e11a661c649d842f784a2093417b863105a9054e0a98cc48113022462843d5887e116411e8d24834f17a469d40899a2e110c04440db8012069a044c02f0c4620ec45b8839113a1fb43fb8831205e174412882a7188e166c27984fb0b1a14bc69485eb02820224696847f07ee100c692863d284a0f54025843f08d631dc39c8f3701b6193c333800704d2342223fc0351a3a0504017862310721fb40428059034f09e46844089828200bc3158723080e111433e867f0976021404484bd0ca2195432985610856069c403889708fd110e2218d3a8c6313ec1fb84051a4a115c8c2462384a20a9c34844438bd2331217bc4fb0d350bd60ea8cc484a3345c15a800a815b00d413c8d1c806b27bc6848d1707320ad405680351066213c12882f484f713fc27e863924b909466628d1704f632541288d3a84f704d413d8c5084a3199c68b8399048e167427f84fd0a760bdc38782510c72188434e8d330f6e1c6c69485e90f81094668b839905ee34c438a8a3e806b345c15a869104a200d43188d30815b345c15a83991a5a18ac1288833109e02b48258d30815b00d40568cc4806b13ec01e80351a4a026c63b40ad93de34245778c5100ce345c15a8d2d0c56094441d88b711ce20e43fb824709fa13ec2808443008a19ec20a903b0136009c694843f18ee02b409f80da888727bc6848aef18a2019c68b82b51a5a18ac12888390fee0e64123833f049a13f427d85011a4a188c63b82d1251234ec04f81d1273a009c6588443015a4052311c9ef1a12091c0ff803f02aa27b4658862307ee1004694845d0e6e34ea311cd17056a18ac128883910f227bc684824709fe13f431188e31a6634dc335925e95df0cfc1268075051d1a6e1fb8405080e349434d8d28888b015c09a8084888710fc22184451a5234c40ad85e90e7a13c233dc04509f648548c083db1a6e10fc321877f1a621c7c9d6867a947f0b8469947378b3614e42f484e90e6e13c250ec4fb009650946ab83f71a52050404449f193da33124f7c32b1a4107fe01f84fd0a0202e40ff49ed89f614040e881a093cb14bc69c49dda8f222ea4edc9db13ba0af41558e2893bb0aec4edc9db058e0acc70e49db9c760ac479249d7896a12e45f849d393a612c42568a5c93a7296c25c8bee8b97163c24344838b9614e424185a6888339242208e4a93a32f241dc8bde8883110472349cf82e606824e6cc8d1c6926fe0fa9254925b0bc4496403b807639aa4dec223021926d62d79406847b00f411e41c58ac207124d9c6332965264e049932a93231554a48497f8ac650a2317c62f284525f62d68ce492d71a74a5d450b8aaa142a21cc4392899238e31988e292cf27340184961819244fa294c9f10061022e294808a90cf124c433495583523442448c2f11121254e0068d7692a31dbc622494d89624b024a5c1ad18d1251e6c58d88928307e466e49378b624a5a499c0eb21f124962ab90c891b3029c9a448d18b6e4192450c28703aa0a22428c5af1bb9201625793fc857f00fc9144157807e02f40ab423d8c6e3a4411e42b985720afc6f743d18b760f42382c7051ec9200e7b383311ed51f462e785a70a7a08523d5c249001e008406184268ddb09746698dc88beb3e2c2fa88b88d6b41ec2a4906e8c231c2ca2f456f8e1604a497f945f0f5649b2206c70b036604a4a2f821b081315148b043ab844a136c6274189845615ac91d40cf8b66033c0c48200820f09641a78284806328142b789770062041c46488bb20123e944e34107940a15bc4bb8031020e0eac4e3895f0ac20d1c0f383b10706527c82e908313d50eae1018ce91379041e4fb89e5140a15bc4bb80310406008400d94af0256271ca57893f295e041c72686e913f9041e0828015004203c408389df0932034c6f185e91bc1041e00a802101e224fc6a389de806300c4a028a0512ee041c2b789e5127e232445d90090747079c4014107874627da018ca050ade25dc1d18031020e27dc2b08bc5141d041e376895280631ad43cb89e5140a15bc4bb83a30062041c1d883ab0ac2069420487bb13de232498e8345117e1d6c48488ab210205ec48c85190a6a15942dd87b713a621447f889dc88131e5c1d58107076244bc29a8409263a1d6c28b9063219a0c2c1d04409a78227ba1d5d3c112a9041e4fe895f13ee232445f908123b64af493a89ec80630e8c4bb8a05002a186c012860900621dac0d0895f13ee232445f834b21020c9412c8771068a4254083896a821309648fa4107940a25dc1d1861700621c3c0e6856f0406) (ReplayFast.packedGroup 6 0x3b9a41dc2b50586327241cc8391c620af47254839858e0aec79f4831860240a215cc0bd05711fde05e82a48feb1fac3a247f384921faa3f6c6830c41109e1d9842700611fae37f80311169008e00980230342230a3f0c1e7034a532ca4047d9803e263a3cac5c31e691d96592837517691d6697082bb055638aa39bc2b11c811cd639a8c7d0562346239ac2ab057631e2383c01d002203da213c4d109110b169058426857300fc07b42b7858a0ae475482b71bf90b1674f82c51be51afe008817720991a6e00e801101dd1a461a5828e8cff050409a93c68cfb180c8c9467b8ee2214a32ec7070eee41ba32ac1dd0362318a329c4f31239193e0d689b48c93007477e412182423f1a1acce0f06b20d5c759463d836a210202bc771263a0d145ae817d16a2015c3eb87db0fb2210c4268b41067118c60c28815215d18be45f88ab117a1a042ab8507080a1e02316c8bb27d5188e5c592708bf322f49f5459d9f2206948b7459b834a1dbc8918cad06ce20bc4438cb312461c543d344f3a10225540bd81c489df273c18f44bd817e03e225dc53b27f512061a7946e88ff437499c444593b23f7485e432986560ca479c4443860a1d62211c76920d50f565bd92d70a9e155456743498f261e5482b933085f7091c12482e485f3061474942f7a6b2493217ac70b29450b8642a827b0e810b563de940c84f718f431d906284a315642a78c32849b16bc46541ff84422dd20fec2d1034f3814005418b8c8a40aa0b4d0850da9053e051828e81bf130421991b12275036e115920081b31f0c3e0839d226102b627f84fb0ed5022616c800a80771a748be403585ae002a019c993004d001e01a8cef00660c3c68d83151a3a001c13a80d8800f345c01a8cef00660c5468e8399063634dc1878d1b0e9a001c02484fb0a0234b4313877f0ec21f8443083488067345c0198d31057a00d40418cee806700cc6588007006a33bc2cf859d09f60b3c04d8d2500760c2418b827d04fe346c1b68d3718a234b404489b30a0a10146248ba4807700d46778d1d00760c4468d80ad04e603661948d08815b32c40198d171a3a0e6429e852f18a2077c0df8ab68077345c68e8399000e13ec04d8d25006632c429e852f1a6e00ec2828633156203640ef4033996200d467784fb0a7a14bc1c8834b1a3a00cc1888d37007602b469285050c6603640ef8aca81b3001c01a8cef048a07fc1408273192a34b4684877f206e49243b240ad806a33bc1888d37000e345c27f84fb0a0205fc04d843f08b234c469482bd0c5a1c8435f88e510ca0de41a98306807734dc68e80071a2e00d4677824509f606fc6288cc503fe055464a803b1a4a203c9cf84151a5a34a43bf813914ed00ee69b803519de345c01d8d31057a020e12c800a8077345c01a8cef048a001c0df8c5103fe3254662815509f6141453681391a5206f4167845d0502463c69683f70efe00ea019c34b09fe13ec32440078066001c68b8c77057600d46778259069609cc1408d1d1a5a02b465881fd01060c4469b877f15e1020e68480831a3902b66848d1d006a33bc18780838652346a019c0071a2e31dc15d803519de167c2ce853d0a5e314409d825906960974019830f1a360db405689c9010628e2056c4fb0a020682019cc511a2e347463b82bb006a33bc29e852f1962077c0fe81bf14fd001e01a8cef04ba13ec28080070342345c63b82bb006a33bc056803519de09f427d803519de32c463b81fd0612346c18b8d37136634940bf843f0e9a05a40198d170576314409d80df0fe6215c14a808386aa3482003cd1718ee0aec01a8cef037a036c658803303fa053c1848d1b031620343fa87eb05ea314409d80d9000e020a0a7cc771a2e0aec01a80ad19dd036e63b803519de345c15d8315015b34741cc825916f9022627d85390a5e108c212845902fd00e61ba800a806b00d406d8cb0806b00d468e8089029e325401c80ad1a5a188c418902f206e09dc684414f807202b4696862b0112094401a8d1d049a14e4297911d029e33140ea8d170c4620ec45b82d1007e07fc8dd824707ee4dcc68485f907aa054c699870f034e4c2a0a7c089029e34dc01c84fb008a48541fb80ad1a5a18ac68b862310760b5445b8d090bf228fa0a7c089029e09ec0a88cc484f7053c12882a7007202b4696862b1f1620e443c808904f6349447184011a52056c662427b811209442cf859b09fa140402282d51a12091c03380e122b9053e12882a7007202b4696862b1f16053c692827b1a120b560568d2d0cae0224022883b116e20c48178251049a13ec68b88b9192a0b541ed83f7082a054c3918d2885ab182c32181ff05a909ee044803504ee34720a9c62b0cae19f20a7c251054e00e40568d2d0c563e2c41c8879106240bc04480351a3a093447183f704ee342432b88b9192a053c8dd803f05a1053e01a8d1d011209dc056824d1142331206dc089008227c2056c089006a0a0c68e40899a2e31440178251054e188c419884f015a34a40a080891a661c6c17c408998a202b4694802f0c4620ec45b88390fda0224696862b0e46101c33e84450cae32541708d08811331440568d29028200bc31188390fda13ec330808904f6091c0098d0900b202141fb8403284a3492044cc51015a34a40a0802f0c4620cc42788390fda21e40448251054e)) (q (ReplayFast.packedGroup 6 0x1ef49aa49e986ba29b41fb89e886bb27bc5f842f795962fc41ae8b3f176630dc88c891d115642041ba82f686bb2b2c5fc8c1700ee30342da8bf1183a30b45368bb3186e2d946198c570b5606941c483450ee220a460d885d19720d7419b4c2d97e230743df8077181a08bc27292ed1dbe30dc2d58c1b09262ff260ecbf100ee303461b87bd183a29b46178b6513d2069476982f5183530765f8822f25da2ecc6178c3317fa315c3b8922b2871305e0f381e916852fe668d8bb296cf2d9c6174bf196422b2c5f88c2a96cf002c36a80f50d6e0bc471d4b61808e273a578c73d05b128e614b82e90df228e2484c17b121125be2d085a306d11cae12c898d20d10bde6198af100150366662872a80ef01dc17b8cd318660bdc5fc80d9286e44c403b8b6520f614dc8468a6d185e349456542f797f20364a1b913100ee16e4675896f275615ac2f6849109822c845368bfd1866079c10182f7185e4b347f68c1a85ef15743b88c1d035a0bda4b7cc3315962fe406c80770b7233ac3b8913117fa50dc61b8c2f234625ba06ccbf901b22b1e3df937a8f4b16842d18fbe81b330cc6178bf9044e2d945fc8a87045e29b4113822d186e2b2c69492cd1f6a03643d24a878f7a4dea4f4cd29185d01de03b8bb293cf1fac17447a589e6344a03bc0771a5a2fe42dc87a5275615ac1168a6d1ae217b44f389e9186213046168c170ede47545b081b327c22d2c1a68f7e8f4b2fe403b87a5286e30ba3d2cbf9044e2d9c5438bf900ee089c5b38ac70f7e13641c8837525121b2c3a286db16ca1e441c687a5124220b48e98aca958f2b1c5b081a5229230b25b3cbf9044e34b45668b67034a3472696c07717f230bc3de8f2721310eae08c83aa9a532b2c6198d25a4d62ff203bcb21007201dc5fc8d21869a2a56116839e80ef0d2c54a807717f310fc58fcb1118552a5654a8c36958b0e248f584f310512a561a5843f16222b141cf8227152a0d2c58f4a9584822a5258fc241262a2d8c1c58652958b2b1461483d5068a13b488c9139071619cc33c891d0eb62fe41a582591016255405084ee950f2c7c5434d1b96ca069468d4b1f95c632f458f425184a2147a68ecc371a3745246194b118cda2c82439c5591621147e9348cd68a3b21cc45d8cd70a3e14748694c458b5e4aca336cc4517a219b2622cc45125219b461988c91a3322ec8048c569a2f16bc4708c329a2341248f54c458cda31145e84cdb86962dd262bd1eb16c930d661b911716c92f862d78ab1159a50c45644bd186e62f7a336c66d1641290e2518773070a290c8b586e11176247c9ea8cd68d4b0d3c147466d8d4a2eca087c1b30cda529a065c0e3086e07e408780ca8d4b303462b8c3519b617446888b6520f2512ca508a6d01f604a468b8bd12926002c01881b303ea322c14b83bd0d4a48325edc34f04ba33ba5e8cd170b5e2f6c5e88be10bb2231c400892d28d62df268bc4b90946305a5f0cbdb17c24fc42ec4d118ba230345ef8c8b16ca41e4a2594a11a12343e1bb800a9a1304a40188d09077a482a685c6c1285934263658cfd81da33f2677c09f050933961a78cdd84b2041c45081d10211336e61a8bdf1f4a402445d88c9186530d662b8c351819334e5768b649933123c0184c3595da326461a8b648d8b197469193010d9a1b1493f4cc58ce6202a61ac1ad069a4da45368c35198a500407d810516f632cc60d4c35a4ea30d4a0080fb020a482460e4cc5985a30d425c89b501f6041460c8cb388661c2c8ee906e99332bb464c8b64996313547c64c998b5e326264ec7c107413266128927c8d4b03b435242d78d8a0a6c16b49078306241a639c2970015315e5658c5718e62eca64ac0eb261d31ce6398b20991b038c8854473851a11cc1444c739ba622ec63981f517be31f461b879706ee3efc0054c7d86823e5486181a90ee631e66ec8385066e31de3c5907c98e72c846e988bb201231b65b28fa517bd31a6075835f19da4c3a62bcc45164131463b892ae988f151c8ce4c4595962fc61a58c3316eb1dc45ba4befa6f61e7c2e887c096eb374c45f88ab0ab62dd25c5c45905b12dee2e8946c94af0a5c075810a88df088c0e640099bb2295c0e493ed02fa0cdc3c6846f00112dd698e834525562d725a0c3c9263d2c962ad8dd906821f3c0d4891d1242420483081c902820bfa578cb5d15e22d42588ccd7201a432a578c67324e51b7636e907a89771e5c25d4aef844a429427285930be614dc8594acf85e2034471d4a7f8dfe528a51fcfaf16a112ee0fa85cf225e12ec7db4a399732348a4eec37326d907ae1c181ad03d627744644a1d8686469a3e7cdd906821f3a4f8c2d905a221546a749ef845e07324f6d0231ced01c6038824f0ef126ce8e5857d239d263e2b582210366076a477c5b921ad239e4d5897506e6270a46fc6ff0237046c268933c884f129c46f4165884e4cb40b248e59622175a471c6ff2679236e3b892c4917322e415a939091733c0c15d8e10916f13ec99a9158909f3bac157884e913b08a41a89200912f016432b88da90f30abc6dd48659bd636540df8e30884f0ed421348619c6a0ac478f473790c21cdc795486185560aec71648578fd60b92427ceeb05563bea426c2af056a3ac2421cd0f25a20aac782484187660ed42438030907720ec42082ab057a3bba420ceff0566) (q (ReplayFast.packedGroup 6 0x322c1a787a882d72b340b58ad89a3b00c49974ced845606cc81a8bf5006233b268dc34f014647c268cc6ff07f9345e2e1921e99db02340138199131d33ae00580d114ed31f661d8acd1f3222ec7ca854f16e6343c5e28dd918fa2dba2c4c589063d05ae1b9816a959b2b346214cd38ada478a662c115265e038413092be992b1b2c64a48138fd60ed494580308c67035c5314243895630420b5c5c50aaa13d4a6781a913960d043b9838516be2044409908111520eb431990c31f2a1a049f6824302d60cda65cc3771535197e32f87a0958742246ec4a1994322b0c6d38aa291ef0a5c13082d286bf4c04125835e8cbf1f6c371929c83c71dcc0f1416b8cbe05aa3d4c0a318961caa06fc5b901bd1d869d2914c8e9b096435c8589a1e60c721fec4c122a90a5612c92be82d71d342aa85c50b6613d41fe87610f1e23dc3d4903d0d2e0a540b5858891470e144e583411145266607d8998993b0c0412b4c8798da002a63ec78b18db07d47df4c65825251d262bc3731781312e1238245050930d63b985c5248a06b48014c2b982a2b746158c0698632b74a4f8b70939715544e54c2f95422dc2615c1a906823f4a1afc29703ea0464a258fa31f560b8c1b582e903720d7c3358fde97f31ee484c4be18df6438a5bbc55120252b365b98d0f0f2e0a5c1b581f9077a2b345bb8503140a0d3c06d82590d8a19a49c34bdd8d9a33b25ecc6b718252f46282844c959b2b342d98c3b0a9e175c45d90091f4a2dba566cacd28d62dca566cacd16ee103401881b30f2e322c0fa919d172e48345dacfb10a6a12025c6c3e109262e32240c19909012dde56c8b77185a2dca5d8c5b9174b130489d4b77a93e2dba5b9c37317792d7e2d990af1b6626425a1c39107952cd63da931300620b123dac6110252152410c47b38f6a1ecc2a4941a963f0dcc5da4b11a25e15248ce436f83ea0dba566c37306ee2dda565c70b0062415a564c59304252ac61b98a4e954f2eb45d3948917510d7e070835e954b0dcc5db49bb86e62eea4dbc4db18c9269e1b98aa6934b0dcc5a2498386e62aaa4c0c4d92585046e37d811a929b170c2b092e5093e0f84408889326ae234a2cec15d0b3a253486a82f6929b30cc56585f9129a27745b2494d98662b2c2fc82f703ea30dc3b7835303520e147978377123a002c6ec82971a911d063a185e90e81211e13688568b3b30cc2fc88470b3a01dc61588c91176430c7ca894d159a2f843b78aa503ea424c0d1834318f125362fc859d108e30ac46488bb05ee07d463e8c36908f01dc2ce83cb05ed16762ce89810b3a211c5b280770e9116764238a6d00ee0f5455889b713762f745ec8b4f16223e4425781e7034a167406988bb117e23b407e90c3115642040c18bd100ad211e423894d13032b246148b63070643ea4a6c077046a02645b2484780ee30c45ee415d985e057461940db84b20d3c11580db0146263431a8193108d05765fc815d05ee17e44a686d916c9253603b94af186920161b98bb28d7b455c147415d8bf22fe458f894d02ba29b417980d3130230ac40280fb28ea29b41798077046e1af24c0ca6d01a612c417985b5087e1dc41a18373176226944d38b43100a4b1484a81b301f619cc5d280a90ada320c6788901009e4ca20aec15d2896260c4c08377166a2a4614b8c8b069e1caa0aecb5f119222fc455877106860dcc5ca8377134a269c5a18ba516e6028c0d98119043a321c0ae8a91042530d63748a6c929b25342fc4b8f852e1caa4a6c94d03d6079c3b88f9f07060d0c0d6882906ee21749dc8b8e929b07ac4a64b5f96be512c4a64a9183e203824eec1e70ee206a47cf838313b925361b98bb0911f25344478f9c8d6b43fc35a82df15210ce612c832305fa459c19c4c3180ee523c5a74c1b8b26424a5fccbf91865305e24b930497f32b2c61785f900ee2fe41b98c17183629b41798849186e0dcc5d98c2d86ee307663990fe98370dcc5508bb2982f1dc40d48b6526fe31b25fcc0770f9630ac5888dd306e610fc45d9231176616f48048c37097631b25b3c4cf0e16312c2a2906e8e93080c11880b68bf301dc5ef42f7976601dc5e842518ac2020486d4077964201dc17b8cd304a101de03b8c0d04a217e45b3874914da4fac45d900924ea2fe25b3c5f916ce174417b834d19392fe69228c3696cf094417b8aed16ca17e41288077181a1d2453684af01a64ef40bd82f7069a06b44da80fb16ce19741de829726020ba4181870b0e0600c4310826317e3106c16945f9869617e259fc25913d335649b382d28bf30bdc2fc839e939306d40f049278d6e002a2fcc22d185509461288bb285ab207c2fc425193920bdc12882d5124e345c61b49c985ee094416a821f1696164c7908c2a85ab2ecc12882f705aa08b43df90ab05ed0b5616a879f186a30aa16ac25105ee0b542b5822d0f7e17bc2c893c1186d0b563a48a6d185601dc6068d1927d5094617b892917662d9412082f700ee3034128856b185e2d9461b82d50f7a16443d88ffd0a92306c0d68ed3139229b2128c74914da30ac6178b6504a22eca3a4d40505ef0bdc590459b8d921a1c3a442f785ee2b1c5f8435d801a520a17bc2f717e2089c0e642f7959627a41ae8a6d00ee303406982f717e230bc5b28bfd0962079c0d28ed31836131c59f8c3718664b342cd8f42967f) (ReplayFast.packedGroup 6 0x26ec088898306e601c41a38a4d05e60e440968231022216dc2b18a57175212c468794a51116096465389f113364cd4a2983b70ade51ec5d64a5780e249ac2ff8ba6949b04444c18111149a04441b9807113ba2d12526c225156118067d28b4482230e44088812d046229342e485630b6e07d43008d391a46343a300c39100e21f0c2b18fb5169a180456b8c231882300c4dbc3470ac21dbc424c3e1146118062b1839100e21f0c5a68fb505e621245608add157619e42ae83430c01212617983470ee214b44248c068a4707d43cb866c822316dc2b185c900e20e4452687c3122a26dc11881f50a4634e450b8a7514f6295c2638a61070a212408887151ef1295e50b807114f6148c0fa85b70ac619b43c594a50bcb24746ec452380e20e443e185631f6a2d3450b8a7514d629ec53083470a4617924dbc3910f8624542db8563136e50540ac89ed14ae1b5456dce070015295e2db856313e129361c88a5704621fb45264a5780e208943b8834314ae2b0c54c8ad587062a449ca8d0e958701c42db8563294a20a44458fa516b22dac2da837700162d9c980829716b6125c215910f06220c3c7794a5794ae343a55fc0710b6e158ca5288291f4a261c1bb86c50015148e2db8563093a1e220b5c4970b6e158c291921280e305ac0388c32952306b48458fa48f671dd482a468f8dfa4d149df87b28cdb16dc27d85c90cd90aa68b18d4680e32dcc34782a900e216dc1c88d0f149a2a440d9822103fe067465f866f0f86137c6ba4a9198862b6454881a915531dcc1c28c6d26021e2c17e8ac2949b07d42db84fb0ade452a347c2a90d1e01c46878b730db21fb46368ad91292310c3c58d61187d281e3b492c88fdb07d42db8797199a2e5c3f649618102127c0a449498d960a5c980859705a60c3c85e47ed83ea16dc2b184fb0b921e5c2d383d1086e458c906819712550aa6347812d00e21fb44a48d0f16e62dbc609819d1f4a165441383b7111251ec61282950b2a16dc2b187af11a24dac154494980e21fb46878b73033a165447bc2970216118469147ed8d1e04b40388391046219bc9ba92d912c225246878b7316de1fb461f8c131952137c39e817b11ee35d24b0c07109b230fc4a4c2f316de2a44a2a490583ea50d2347c68f120a29da495c301229d24160388aa116e523be08c8247290d1a3e347807111de29dc104c22b041123be34780710722441c3dc8d0f16e62dbc5008a0514ee1fb45488c43052e078c0f391b912962e1c472c6db0f160bf4133890506d91a3e3478a7716e601c42db85630b92343c5008a05052e348c6d08d3910aa039c0fb93a31bb64cbc6b2468f96e629dc1c880710ac626dc3e1892b0cba343c1de9301060631a213dc27b0d1d0f460cf83d08cdb169c4b0836a8bb304a437f84cd2679045e26d85b709f610cc477811703ee32345eb8dda80e301c45b9435f89ba40620c7c42b1b1501c64a480710bb2063c0ce835f187616bc5b7927d279a29dc2ab84af0cda30121afc5d9129201c4645835f187616bc6878c9516de49f40f193cd140a280460985570db612446628495180a3f9c612466da672304a2eccc431292063c1af83910dfa31d42a48d0f243a0a5c7e083bd1342042c2ed86c51815063e038835f02d630a45b1866d0b5e3e9480488bb087e23942ec93eb0aae12545368bfb23ca3062038c949031e281c3cf8a4d0ace06cc1af8ef91a1e0ef40384a4d82d630ca503cc2d188501c60ce856709f607d40d98c8b26020a5c632920d243a0c0c647842300e2215a4a4cad9149a30ec4a48373140d25261a98a4d129230ea409c6090c36204a548c34115b1293661d8dd50fda2852521c6fd2001285656c90fb16dd1fb61c18b6e8d6b41cc3db4473972e11cc34487ec86bf30fc5b98a150d6a0d7c61d85af14862dbc62193d914ed290e6878a0514022a4250acb7306be1ad461d944b28ea319407d8c4314ee290c61246b58d6a2dca1a4c34921811ad61af839102d605743e5819d0ace31d47db87751a1e0ef490e842315950d7e1c8835f046a1f2c265435f96e60e4435a835f0476080c1a9932101f604a461d8949142a2b6c56a8a43157d25260048c428d6b0e441af86b517722aa41c8816b02ba0d7c35a823b0f6a0dcc4a48a4d268212e41798ebc95530e441af8b1f0d6b08ec35a435f86be2dca503caa900122efa1afcdd518762b641a983910012281c1af8377173937565a18b729b93046410b8593290d36ce9198ddb11dd369e1158f7c9b4309644f844d1806213444204d918fd637526c5c493230536264d28353153200245b84d8782f64be26bbcb371ae72b2c8374d6185e61f3e1c287ce9aaf1334094928122e5311e0948c470911351e0fa8d46929305ec0cf8d3112922cd26a4d0711595351e5cb920c833706540cd920a879b0f3428b40099ba622fc84088bb1f2a430c2ad8773070a0d040d480091a6134ee10e90de9a7313ec42a90269a6f1224018480390063c5a699c2dd21fd34c61a09308848f091c12482e29a5b12440b04ceda04a1b4263ec4e529812b3656485ec952f15ac6964113822633b250aca1521462a5a0b5cb730b6631f45668d0f052e079c0b58503234620741a78d2304b2042c878841a98fb31f45b94bb986e62ee263ecc7d02d61b645b749818b722602696c4e51a53444c2f64d25852e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ea42588fa7270218c407d807503ca4c7c10d4b31974e10fc94f84d3047a2eb42528efa963f1ee47f2911b0a6a16445fc81a91f2e33445af4705985a262c4c38797025a02543828a991a1e0a5c1b5834f0d8a348c12c82951473450420d4a0b8bd2107a382cc2d1316261c3cb8071068e343c14b836b0352079431886c516b117ee1f484d324c617ea2eccc5716e21b642ec452b9b7214ac6d145d980e22b741a38ac318ae343c04a8391220606a43ad8b5f076e17643e18c4105e60a549808c9d0e0917665618add030a01c42a992cf102e1ffc40890c303521dc41a38a0f1416315c68785d9260231b461382fd0eae0c0419b8a39072a03ec68490eb18292c0e2dc8d710f8607fa564c17b00ea263a561c09502ba2b0c86a88049587025461b4abf959207fa54bcec70b29295e64194a8932f06a44cb4a4d98da343a4cdc4e51561264624c946492930e3c5c3493d90822cc21afc0e306bd246610e8d1a9217087454b48e38252238a1d3c7bb074d24160a6922891ef12648f748138766204a469c22d1e410dbe3cb836e857f052c15f40ad8c8202b201dc72f007522d62d989908df708bc9f344c980ee2c0a21cc4c908711bd646480708ddf1bd437786fb00621882293cc4b28b1022e293808a913706a4797420d8ac2083243fcd1b248d219e2b089188b1b1634a1747fd989635a23c4c55110cd140e281921a8cd30d3c33446e9877a469233ac5c527c511e61a58cf8889b1584469441585e652b20b5c67500e1044624f8b9e812b05ac08880710722105404a80991349105604a81110cde133c018816b0ac60dcc4d58dc8812b05ac04a8ab0856f026454c416b80e20d0c08893750cde12442db856300e20e4415b84151986113410493bb25be369ca5787c316ae2d6c4c38b5916d6157433c816b0ee2428436d890b20de3fbc2a49101197e01d482891d9061628c492a444d812a04442db8071146a14540ce8fa50eb620a44558f410aba31645304415856e04449ba8071072210543e1844d277602645618a98889b025451a8949142d105604a811126ea19bc27287b9146a285c44d8a7a856f04449ba866f0b6e172427d8391056e24143e184e511690ade9ba866f09b210543e14095812a0adc038844d13761ba44d2444d88f20444226409580e20d0c1c8811126ea0adc3e1847920f20254336c07116d61dc456a447980e219b423c8347130511e6336839102224dd403882b70f8619bc24885b70ac624f447b83731376239c5d482f301a61e245d3887f00a62eb423c8b3513491e2604087890ffa052249ec66d022244c447b8071127a0dcc9358ba6927b0adc4dd48f7930619b633682b7129201c43748ad68cdb343c47b839100e204449ba82b70f8610543cb8b6b153204b42db926b16ae21fc029829528a619b247bc39102224dd415b87c3082a158c9798031157e01c41c8811126ea0adc3e19131082a2aec54c909f15ad0ade096811126ea19bc2db85631ae2137c39e89ed056e23962db856305b20b4c3f6c0bd0f5d0ade00580f5056d11360d9834f167910562db85c909f61fb4482411180e20d0c088844d033a165420a8d0f069e09649da82fd129504462268221134a11342db8515033a16540888d0f069e23dc4728294884b23fc21248e5a45e234220ac44d033a165420a822116e201c4687834300e21dc41c18a9105fa4e5a424c6cb0e811136038844d11ca21244c1834711362692424c44d044a2394038811113060dcc52783470b6e158c1c294a50352265c410891d11160e6c6ec85870aea160c4248a57175121262b083470ede15e42ff8bad10922e9a472c44d082a315a226c391127a08c4088910700e223941a38a4d113616dc2b194a5123a222c6ec8d0f0aea160c64a8b591a46096414a86b10e7203340aa844d051e0edc4cd4a5781a643640bd8595217a0edc3ad844902822eba526c8e5082a24f45b889498b6e158c03894a510523e92472c41500e20e4456e893d04622a641a1838703ce01c43b7895f12b6343c14b91b903c62e1c4728a90927b044411288b59a1e252449e46af9fbe22d43574a47a6020a5c1808cc505d128c60fb8ddb265e09ac175493d83ea17643368799006216dc2b19301052e092c1808a39023e482c3d7935f05a1226e038856103ce360c1c3875b28ae4172291c561146110be0fc84372139105608885b70ac62fe485889ed082a14540ce876720a2004486a8307069e0c7220ac1110f7216ac2b18bf90722441c29187b9220e16ac01888e70d1d103e44d818e82230444110840f16d601c43b8834307062a4468793951375103e0888221045616dc0388391081e1f0c20a82f30a2a1d6c33a82f30ee22dc41a1838511663fd45ad855d229a2d5a20ac07114f628d48d183430cea078c28a89030e3245da207c07102220884115841505e6025433a89a4812b0bcc0388675033a16541db85b70a2a1d9c3b480711986158c4c3840f012a2d5a207c3430ee2261c33c855d096e42844858fef081e01d41864415833a01c4661893d146a427c5308ab1012b4ce42db8c8f033a165428a87670ed2322c3cb8563061a2b2c20a80951a06376c336430d8cba35cc31085490546077c1868364822304444dd8111130601c41c88a4d0f8604442db8373178210bc5238a4e885f01c41129415168a10bc5d34a4d8222) (ReplayFast.packedGroup 6 0x1e7c1c887c5069e3db21bbc7c51e8d0d9e1bb8366806734ec0f88119043a06cc81a89190c6a14cc01943f983ea48321b3c16b06ce0fe431990ad156201c41b9840d00621bd445e86810b5e15640d98061072219444738d0f100a2eb4251862502f606640c98509241a0edc2c981e50b464ac495180cd175211b436586cd0f960d22328c0710dea22fc45585591e821d6c1b988bd111206cc28a85930436159c01889ab175a066c28b906d076e51ec5d4463387f2315a312c0710dea22fc45585591e8217663ad8d7c87f330741fc452b833236021fcc3f904964c044cf43f9801607d40d98c650062322c906826103321bd445f88ab00e215647a0875b069e0c921ebc1f5036631940188c8b241a159c240436782d60d9c0308aa487571bf4365931886cf319401881b328ea322c1b38797176a351a1b3c06118790cce068863285f303d42dd9376856f0964450421983a20a3a103d06d204505ae1038071072201840b58235056d05ae1bb821902d601840388391153a0be437a81f51f46068c19942f982d601840388a9d153616bca18421986ee05ac030837315362d0c5514207840e086417c807102d608642d79431197201841c881f504321bd4038816b1f46068c1bb833391763e54861876f147a31e2103c333040e2a62199c333130601841c8823b1f464c842a480fb02523ec40b58a18866701841c88ad30796269a11fc34310e505ae4c1823f02d601841c882350f3e1f1476a838715310be603882938ab22f1454c423f80e205ac3b7879f00c20e4414b8fa30f8a086437a88bb1f2a132c10882e90db60e143d3421980c22b420b5c16b040f01c40308391040633a20b5c98315ba51ac54c410f8b6616d460640db869e1d3204ad18107ae263a030c09501b6043c0b5838703ce01c41a18241129246e4133857f0f1e1e346878061040e2eca030c1e31292196c68988ab0ede154c3c28c350ebe0ebc030420782ba0d3c67286651d950186030823f108a09a20b5c38703ce01c43b7859d035a13d42a9949d06ce081c4ae878f0f1a20a41a181e3129230d4455865900c21e14134875f047e2112087c16b134a043c0b5821913163494687421980e20d0c0b5898b130e02545b2810f01b61dbc51a8d0f06e62d1414b821905e62dac1a782951a4619a412c86cb0d92106c0788b5902f602e4522875b0d720c0c5cc87eb04da0b9a10cc0db1a1e05ac038834306e62d1414b82a7070a02545b2855313122614087856b0ede1e7c1c88ff51fee0e6c17c875d0ebe19cc4348b591f2a3764a31878f0db61944466884b052607843e1834f1e6107864248d7082d701c41a180db021e1b641c8879f02d6085c11081b30ad608641b98ba901a60d3c0ee81e11bea450410942f981a60e142d980710aa61dbc7fa8ff707361d74434886b1f2a207c4448dd928c6161c2c1862517a2436210cc071012a036c08786d907221e7c0b588050aa6085c11081b30ad617141c28a4f14d207a43c88b3b1926246c4b68795085229ac0948fb9042629842c986790bda133453a4217844215ac581410f81b602542ce8217153226144c48071030a0d1c2d9852b06e6154c3b783851146476c0d4889b10221f8c4a88b5f123a243c6ec94630f0e1e3c38c810e842f01c410b8aa106862fd403880950b3a154c06d876f06e6260c5d6838523b606a440887e312a22d7c48783df07c20edc3c389bb174d085e0388343012a16742d980710aa6036c3b7821706e6260c55889ad1352061429583851146476c0d4889b05e620443f1895116be2474487918928c62d743c7810f8ca2043a10bc0950b3a036c6878a4d077a0a5c14a8d2326021e2c3cc82fd0602095c1c280710f3e0e448c4891d1246420442e88710736085c38782f30f860be450b4217a3b60ccc56b82670d92215a0f0c1e1181637d2087c3f9115d036e0388391021e036ca57866c81b7043c06d866d215a2692087c0db1586043ca4f8982821f036c4d2866d0bb2036c0878ac300e22fd411281190756085c10c8c4f03ca16942a4899b09c21edc36d8705030a0dcc553470595ae2b0455d8abd0b8619e43c4466d81b6043c55845d998ae036e382866d0db2043c2ec8b6b146a01c41a1898b130e08ac06d834f00160bbc75c466d8cda1c16038877106862b52336c66d158613d4038870515422d9c54c834316b61dc40d489cb0b862d7c40887e3076e113448783df07c223d45ab89bb8ce615a4270841c8e0b19b43cb810f149a28d2336c70507221f0c3364705821e1762336c10f158629ec5b88225282e4ba461545d9a1aa30bc53d416b921634ec3e185932825043e0878203158605ac38285d905da002c10185b300e2154c1c183730732180412c92fb0ee22a44413898305fa1a041a785888bb30bb400582f3025a025486a89fd13f6176419f866c8e0b05ac176800b021e2b0c10185b300e2154c3b8834318623e941c18a91069e209c17e86810e9917663cb82970d8a348c14a825914720daa0b5c16b021f17645618705134a26ec1798b1f081a443411093e100621ee4989812513f6043a58fc9bb05e60dcc04a807115562eec1a38b1e93770e444dd840d04424f840189313024a239c08749bb812a01c41b983771a1e260c1a38b1f137601c41a381a9139649ac5af88170fc62e9c1db87ff121e09645ae86731662)) (q (ReplayFast.packedGroup 6 0xe45b18cdb16f62ac401c8b63188a231c40084b9025a002c5028a0119d62ef4178892d029207d43cb89bf21fe3b2407d807501020c0c98b926d180a0e7435482dd19bd2d8e62288c111e2231c40084b9155607d43cb90ff1d924c5c1ce800b01a20bc4496814901f601d493686db05ba332c3944b2596ea29da558cab106962dd42378a76956311bc50b4a538ace2ac23fdc4990ff528f62dc8a52931f02ec4c749d3870a2c92452c0091149266e1a289d2895312a44cd48cd825a23321bbc56d06ed275e11089d6946301dc51e489588c22252409c61f102506460c880b280af015c0e2408b875e022a35fc2471b210bee17d8a308a470d0c291442f803e10ba2c6c01d0d7d13f627e858c8d1f204c3474503887e140a128c4b704a11d261c88748969f04a4018920a8f371e6c9284b4d86ea293a5a3ce051ada381a5a1c92726e20432393c7290e4e19cc358828f17460b621d2c7c10749295e0d99329032606649058a56966318d459a43fb89ea061445a88a907f6070a58fd20916312bce8b69118871b2aac1c68a8d15e62b6258acae9030a2a62587c6cb01d6137430d466b8cd61d1a1ddc49b19220eec8a24b0397d600245974ae386ea2a3256ace8f1e9614147af43dd8a9e0f724d1c5570a3d0dbe125824906de268a1e7c19d079d2b4e101948e879b15941e64ac396d643845ab43498dfa0bec170c7bb0dfa4f0482c83490b220b821e7c5bb079d2986385812925fd28a65e48a5914c22ada452c2ef05da28a2446c91500ed22064528585111915462a888808ff704148a987fb01aa363255fc79115f52ac60e8942a9553345c443947a954f061426447f58b361fd2552c5c7035a1dc480191ea95470f842ae85c7035a1dc4a6d8912953b2cac0048be895372c740048bd495232f9c0048b28951f2d4c535c00915d129962ce8b2094c72d1c0024a6197d22f540888b5294bf079c082924d201624b252dcb4d0a6634623bec1a5212d04461f0849f0b8615840d28105238e0444489877d29b529568de919680d301a47f4488f88561b84447406580ca02aa373c6e705d1294e5d2872f07f929363849346948b019c175406580ca01a47f543f59d2209520e7c3f5039d28f65a7800915c528e652980091445286617880d11be527ee2e28cfa93bb323423449d78ad647c223dc47b24890e36555838d15310b1698982c489d70f4427549d38ee244da4e5c4a522a526ee25886b71b3d26ce3398cf681cb10dc0728980910316c444049ad827204fc6c7413d827a377a264c59d099126a62558b0e934f123424585330b1e17b24d2c1a50ab645c2306c6030c19267e32282cf0dad0b8629a82e08c1b183436b499b97122ffc6078493183d263e34d81fa89532fb4254498386060da20dbc1b7281d249e1d983b51a6d242600b9292801b003400b80ee91fb055498348d7817a0b24948485990b240da46ac2a701dd233e2c888fc8c37164c90c42698c360ed45658268919b12dc4e948c58a6a519a457c5b91f65075e5478081161d073e0eb81cf0a9521ae8b1821a907f0d8c3ab83068d731ae4147462b87fa14cc5a6406f825618ac0374657844221aa315c06b025509a61d98c9882a709247ef93f4807b18dc01e8059080620fc46240018c56195c0a988d511ae40bc419826900023e2a44dc89b114712bc4eb489b913612b452f489b94ca12cc52d48958c86474243ec26d0d923f7a439c0d5162921ae0d98abe89532e045f984a91811212e2548a629093343408e86ff119e163c2999108908b2c6c1dc8b0e906f2ca400586b71631209661c89271821201606880d714d11ec688c8b448f53181c81046ab8d561e723cfc0090b6a2f323c4cbe901322d4a23bc42b0dc2125c23b474d8ad61d3223bc5c510fa225448d882508ed1d360d991268e0b25bc80746f5807e463407746b9807e33da319c2a70c6519b630394b68cb72b5c35b8abc8cb32f9c35b8bcc8ca3002406880d714a918ce7038e0510aa406a312c0eb270518061c791b889a31b8460b4399898e0fac3b0941d1cb90dce3df90b486cf12742af87730dc20f844d9416ba232529448e40b780961192038c53d0a763502004cd0f06e60022030c1b703e2424a004c009016e01c41a381bd035227741b386f5254222fc2ce84d1134a02dc0de8071068e06a4950859d263a1d6c698817b0dea22fc030839107321bf43e5816b0f6214d42a48c1b294905ae05b81bd00c20e442c885a502d6424a268c0b700e201841c88c750a6a4874a524367816e01c44ee806106ce2a921ccc399212614dc2a490cf20d50e662c985a51a5e41aa1b3c0b7037a01841c883cb16d105ae03880b7068e14dc0d1890920d5002605b816b0012315c03880b7035205ac37a88bf037a0d1c950859d13ba01841c8921d294a14dc7d18d8882d702dc03889dd00c22da45db80b7035201840388347155230f205bc373016d053e3b88ee2816f053c05b86f5117640241b38600829f343c0b58c8b06ce01841c8829707320d3c520810b04b20d3c11b81590f52053c41b8e3e87330a5c0b58c8b07320d3c12c8d230f52053c39684d087330d9c0b58061072208dc82040b782d602dc0308aa51a1e29cc4fb8d2486ef02947bd40b786ce01841c8812d046e01c405b806116d20d9e1b3816b070a1e7c03083910c4a0e641bb462580c2) (q (ReplayFast.packedGroup 6 0x93445e8681069e230c2c4819d13710f76098805b0e1e0d4c1e680390366173c00483dd09f6159c0ce8a9d0ab210c423e83bf119222fc46388ab10020dd45be8bcd1792271c06984af0ee20d3c2ed8259090235f459e807514a6318c4f4875b0ece1da49c093430b2200743618b990f02216407890b9049e1cc470c447d80720f7421883cd0ace067454e855900b600241e785bb20da144c3ad87670dde232445f88ab0ee20dd43c08b7d0ce61b2c12c8b8b0e8510c61e6843115390f7609883cd00120f7423e828b09aa2f7c1ba81e925460f34004847f179113561e680b488ff05ec00483cd16fa00e42ec897c88fb0f34004813100b607a41a9803903660f944e38bc914b212d41ba8b7d0d960d3c12c82d919fa0b4c06692b102f60424631828700320b6c4804431879a10b600493df17d50efe09883cd0517002452c41af8012270a098d0ad0071021e0bd932880b70a2c09883f707ca15640f483cd007206cc0de85af0ba2170400487cb069e02a499485db02f623240ae8375189222f445f8a5909ea23a412c881f0d024a8c3af80cf0a120efc11e887b1e1236dc3f7877b00b6021c0d78806851700e4098856d123104c6216817b07ca00e40ce815d0b5e156400483cd051623e42ea88bd0d024b543ad834f07ce207c0c9819903d20d4c2e887cb14b20dd45be820104b203342c4810b169e0eec16c829902623cdc29f82b6851700e41a780a305160f3400489c7006510b61f28009079a2f9c1e680390b5e00241ba8b7d1afa1d6c33d8bc887cf092c87e43e5953a0f36494803887971c447a943c38496182c122861d12890eee307867d1af50ce61ce828e858b1b8c89e81af07ce201a0c6c009179102d60048bcc80c309641914039807206346e988bf210222ac45d90c300c22a740d481c50ee20d1498e8b5d16a205ec3ad867300ea0ce2030c061007217441e580b480c306346e988bf210222ac2e880b500723e8c0dc853700c20b14409800916fa1f141dd859d153a529443385910dd201440258e128777476c54e42d78b5e45941dc84a712fa0f8c1f2818108921d743af842c858b174401c80b51f4606e429b8061031a374c45f9081115616bc0048be7138e2a74a4b91db038a43843ad815d02f62f2483583cd0589063601c810380122ada05ac03900122df403ec00906ea2e8201cc5af00720d2c57a937b00fa040c09080b50cc904869bd881306960ef416b40b5869602d2081c81312b62b7456c855915e60b5c555407d869600e457a807d0cca2b7203ec34b007201f45ba834b26f6002c23780b5077a07d46e988c7100222f44448b2501a222ec2ad88130b5e17440d48773020603d460984af02423eec346847d184904866028081028603ec09083c31849040e4ff8a03077a374c4638801117e420445d8f950ab616bc2bc8c250946063460280812936425c85d83bb238203fc081817d030615fc27b86290cbd02d65ba80b480fb0d2c01c800b26f611bc40985af0ba2256c23f8a1715b21dcc0fa80d10ab2232445d88bd118e2224400807d01ea2af425784311f761a34560847d8856112c3588e0713b60974150886b01f60b6c888814288632af44498abb086203ec094818f158110c655d895b233a068c0908ac1078713a464290ba824346742a381f510261bfc47181210e7a21ac12e8e0680fb00e456c88c9118e200445d855908de285c4ae895912b610fc2bc8ac10946063455d83e100fa25444cc8572831b07d4409868d09aa063403a80a1012e050c07d8fab233a21ac37485370a8e0a843cc925713cd06361a58691051a097c13686af1fbe260a03ec4a31192231c40088bf110622f440f88bb0ab216bc3668079028632448e080fb0cee46740d190bb09ea160427c83c3040101e646488bf115622f440f88bb112615642d7807d026a01e49d4847d0b0a15f434b84310dca080485d81ab065a1f6c3eb91b70f0e2034313818d0eba22c2366c4a30b5e0524635807d00f203ec07f919d034642ec27a858109f2202410040b5816a2ef2332c34b16ea310a073cadf1026088c073930c88ff2b8c55542d798da348c43e8664858b164437441478e5e42a43f540e7858a0464073826115e22d0a01cc34b0072036656b8b75187d00e65bd8039069651ac01c8ab116f609640a382d71f56091c631817b16ea051c2ad8c45118223c44638801117e420425c8a05177a06a406c81e9038604ec47642d796f62ac401c814716ea04a4018811f01f62dec5588039028e156c12c8c45118e200445f9081117a207c25c812d0012280461281a905ae356408586a305b60a14143807528c2070c23f8aa685af2ef40f4855b025a03344769481293605ec0ae8c0518c64ce477e414784b2311446088f1118e200445f88ab117a1a0425c8aab15b2257c4ad81e90ab2051c7d58c6302f64ac495180cd157a356408582d70d9a1ac485c86b5050e1c9417546b584da0b7435a414795b21dc42ac8aab03d2256c4af8259025a16bc00480fb023e051c06680d31ab2042c55e82db08fe0a14264841b0082273c2c441478ab209640a188ed00ea05ec40591570649036612c87270db6051c7d582e905d6318c14c826b21ba095c0138d5900821ac406c414784b203ec0a28147019a01d408582db050911fe09282db21ba11fc1428c63002246ea01ccb7b1562) (ReplayFast.packedGroup 6 0x2ef202dc02300e602bc7f9805b00f22ef42ac812280f3016c01180af00e63fcc88b80d900460d24621405b804602bc0ce85bb0ace144c1db93390a2a1d9c3ad83cf0072016c0398b6f168a2d5c46484b5117e0dd4910800b0ce6096436582d905a611643f9874280e7016c01185bb015e159c28a819d0a261d6c99c83b700e62eec5de80cf174d01ce2d7803900b6008c05785bb0a2a1d6c0ce93390ace144c1db807301b230fc4d18c0480e72dbc5b58b5700f201ca057c0af00b5033e4648079897219e491088be80b7033c1eb805b0ab20b1401180cf007201e451a40cf80b615640118039019e03fc5a289af02472f141a48bc081ff03fc6e988bb201247ac07f8dd3117e420445588bb1f2a033c02d80230072170451a84dd0f6217fc5a88b5d16e22d5c20387bb1afe083207fc0cf004600e41c6895f06922b72067c05b0046033c46488bf11562eec55585ff21c22e9a067c0cf00b603662ac82c4819f016c01180391532232445f88ab0bfe2b0a02dc02301b2016c0678ff3069103660678bbd004600e453b8a0116de30fc6c28c050aae12cc0d6838910a1033e5de83fb010f00e41c48a1480f308a4223405b98860fec88b8bbc804709a403c9275010e09a403c83bd0f2e0364645834d004601dc2a781ad22e203ec0c0832f001603447e5817b00b618f433486e880b701dc2a78087035a45c407d826900f2008c09685d100b61c2c659906f09e24e8202dc023010e01dc2a785af0bae22ec80481e7035a49346118bf713c6278402d8c24810f09a403c865d01b21e5c645834d004601dc2a780390b5e262c2eb88bd103e06ac33486e9036a09ac0498fff050a3f640bd91af16d9016e0d680770a9e16bc01185d7117613d42e08771115245c407e810103ce49bc45e881f019e22fc45588c704d20d4c06c80090cf2214c5ca83e30eb61d7c3ae8327010e002c6be817b02da016a043c4b90a9e16bc2eb88c111e203449088fcb0d66021a03cc02300ee153c27a85af0b822dec2eb88bb117a402440f888900f2079c067927d035a28345048c4322e249343b880fb184e22a490486ff182a438c06982d7180d01e65bd80d9069a09a41de8c8b004601dc01c8985131626245b88b6f0cd203fc5ab81ab00f22d6c37f802b18be0a8409182e88357033406881c281ff322c054868d051a0a3c293826d253501e62a785af0bae22ec44981bd00f203ec07f81ab0b0a121436d82e905d60a849ae41ab89ea1dcc2a785af0bae22ec85d81ab094622fc44188ab117a207c2e080cf040205ec1d68c91238219dc2829265065a4a9496d878d04990eb627a87730a9e22ec85d81ab1f2a22fc2e080750c5e47ec3af875d13260934374878b0f4101e625187730b5e15cca3480790c450cbe1de81810f2e322c1a69301073e50fc0cc81d1061e4984374426981b201dc2a7834d04d20cbc1d68bc515ea2f021d6c32f135e09a40f385af00ee153c01185d7117a1a0406c834d07ca22fc45d9009025a13d42e885c1178a2f040d69171249a2ef407d8bad0ee21c2c40383df0cd200ac630848f091a0ba40138433201e064c8c884f0865f09a403b854f058b16bc93485d684d316bc03b854f0bae03641a688bb1f2a00e413487b115ea2dc2134c0770a9e16bc2eb88bd103e00e45a28375001607a44c5868101b20d341f288bb1f2a2dac5b787b10ee22dc412c8589039a09a40bd938d03a208043038775050a033435a810a84d32dbc6be91910eb6214c5ab40d9804602be2e88039025a32ba04fc3df083901ce5b585d316ad008e01182c524ea01dc039809f079a29ea04fc0af00e7008c1629275280a027c03b8f99117e420403991db15b9027e621807380ee0f3403b940507f1008e01182c500ee153c27a85af0b82027c1a68c8b01b23e6445d88bd0d020f940398b7b0f2e06b43b89171115203ec1ef81810cd2264c37441818c1209a2039c07701b20b140118bef013e322c1a6854f14f224e43cb81ad22e203ec33486e9036a320c03940d9804602be01c8a34813f00e42e88cae806f097404f86bd0a5500ae0938180804750141a580d9058a008c03b8f99117e22ac2a785af00562dd43b88b7b0f2e20c44af80af0eb6023c12b803703870a5400540af92be20c43c088530ce610b455d4037854e20c40d08257009a01040fe8e070a4e0a8c833402b80ee10c47cc88bf210222f4340881f117640240f3854f0b8206b48a3917115b20614a4088b52542070ca458037015e0eb4193832f0fbe0f7401587e513fe1f32218d405069600e41fd8b75153110b6053852687f700e45b7408f8642331c192830306020974374932f011e09ac29382eb05c6198492943e5849609142c442c5858a0f5c03b82c5177a0f9455542c5858a0fec01c940514690fee1fd82c5858a01da1fdc07707f300e458a8a9916de0d1498443e59f3222fc84091da87bb06941fd43d7a80a293a1e6c54f17890efe054880a858b49a47cc405b8fa61f5201cc05b077a00e2126c6e5058906061f889928073060402d83d70071060602d803918ca00c40d98c8b0cd20fe202dc05b079a00245d04131a91216fc5c640878302317202dc3e50262016c0f483cd007206cc00483bf119222f440f837516fa10b412680b5010e4362126c68d075504c609883cd007216bc00483dd0496091449789b10aae)))) (q (q (ReplayFast.packedGroup 6 0x3fa126c943006d090601b8003069608bc6a6423d88de000a103d2bd14f907c61c5838915d500de001834b290a00da090c11d1a3900de001834b024200dca36416f95a20a4c56e40738ab22f1201bc037150e05bc0398a87075900de543816f03e201cc1038b69068a15841a58bb70712361c01b420783e22a1c001834b26d22b420f8ca8702de01cc02d416f9656042c0f88a8915ca0d2c0b78ac515ed05be4b8897302dd07c60858ae9151a0d2c0b681f107122bea0f8c97712ea05be001834b0f2e20c45c7416d8ab213cc41488bf256e451a039c79710620ef4001834b052e01cc3954121845e0e7a085d405000502be057889b14ba212c53741099456008c53840c58aea1802057c8a3119a2ffc2558c0e806f0e248f58955105100ae1a590d0802309345b7400380220d2c062937b006e00ac008825900061ef43df81cd0bce0f3c08480af09f60f0c10382610ed20a642ff816e82130cbc5de40af879e01dc085825906960d148ed91030fc61d6c487832516ba4e243398447101500de0158109002100ae6908011a6f600ac085834b006e016c5db8c3b15a200443dd8c3d0f220e2c1ee4011821600dc02d8c3b00562b441a28a7303522edc0f489f713ea09641a582a70f8230e49358caf002201dc0578b5f0c6208f4783401194e630e49358c01068a2edc0f485ff182212c4069801102f6036640a81c48023318c00e801103e203c42b793411c9102be1a281a903d209641a582a700ee0eec8828b5f0c621d6c11e8357064a0c7c1fc8d7b1dd2068430387550d6a1bb201bc02b006e0484015834b01fd00de1a583fb073d00ae9bd810b0056016c5db80370f7624a41208c3c806f00ac494810b00b630ec3b88bb704b2000c1a58b69071206b48f5882710521a0442e81cd006e13ec2b3819d1afa0c74631876905fa06c419e932904ce10c201bc77104b20d2c03b85b30aa6162417e833d04ce3372015c10b06962bb464580af0f760efc14a816d13ee30ec5b48c3d18021dc40f3860123461574a6e878b1206308401b802b01b105b6085816d00450a5653b8a73146a4af453d40af9916042c12c834b0f820e3405783bd0cd2008c4fb83cc82174dec0858a8d074a2cac1f18afb04b20d2c3de87bf165e13b495c86730eb6202c4a9844682170e941f18259069608b414a810b07510e965938b2b145a0d2c1d283d715190e961a583a1164e0f8c57d8a2d085a1eec49483a4885b2cac593855915f62ca428f892915d10f8e1f1810907c62a345958a2d06960f5c59343fb846651ac3e043d78ac24d946288b0d1f223e641eb8b1887c70d2c54a8aed191625dc4ba825906961bac1c680af0cd20f362168026874b2cbc595876f145a2ba41e68a2d074a2ba20b7c259069611e46eb816f1abd0f0e3df82610696096414a89d91af60fec307900508f10a6627d825906960c74631933902ea375c23c42958ac608b41f1410b86960f0c3df8259045a15ac31a865508b2064c14a92f30062009ca13829902150a5612c834b167e34ac69e8d7a840f16dc2b1847f001e081a084cac704b20d2c23e81090ac616dc130847904f6198c33380650509042612c834b0212202c4a986b92336106c6ac410984b204248ca83f904ae0a5223ec2590ad211f4130847f0a220f14733447f8b6e172447281ab13e111f612c834b08fa202c05082972602273c5f8447d869604249808b6105290fb64078465059e1e0a04bc09707d9116604989c8888f09641a58325063e43948cd83fb139d10c66eb82b6815f0d2c57a80ae885b024c93043bf8d1a0efa1fdc259069635ec2888d2b167d0fe61928173063d0f9645f88ab15f22a042ac877125590f8e0ce865487bb194c8c442d9943e28bc16c8a2a874b316c46e85ad01f604141d243d78bfe01da1e7caab15b22b743a58a98879b1474594424184822da21d6c05b18750e9658f8b1c871b1e5c13443518b5a49e2197cb6f0482310a196c22301ce0e92186c5ad16310b865258a51257a28ca16cca11197a286a130c261001e158c2db83d1040d007e00f8013048a09246b580f10d960b4a16bc51f15d10b4608e803119890b1685c912e853f2cbc574858b15190a762c58a8a84d3008400b800f003a0362126d3c515b1081e3d789f08357514c69c416d869a0674461856707420a5c980921d280a0c0c28a8513028e165c18882e90d964dac16840af869a0674461856709f64c041d0921d280a0c0c28a89a108461f042cb8311061a19744a08bdd260e02ba091c3030fd503fe1de83a1073e1e9414b9301046634341818031028e291a06cc3bd0539033e1de879700e620c437440af85a20b6414f86ce810f0c3c103851680f31d9c59b4073806204740c0405b80e600e402d8079130e262c0118b6f0b5e23841708b7080b701cc06c8073222e021c1a6807900b6304c62187bb23d6356c804862d14ed021e03980d9010e01ca03cc03900f22dbc5b580af06a21dc403980230b5e06741ba800b04b235f4631875b0362214c9948b56815f00e403c8b6f19b62a6203cc07901b201ca03cc07300b616bc6098c3f095a3442039cbbd00722d144d589af004601e40118073033a2ef42ac8039168a016c5d485d1119222ec5e281ad1782500407d9405149e23dc5d68ce10e1615242a2932909e2123203cd2bd05c22f02039caab19b6) (ReplayFast.packedGroup 6 0x59c00546bfa602002a35ed21d00151ad6691800a8d67464400540e181c2002a357c2a7245103e615380f88d2f0a9c80742cf859e002a12dc25b00150b26164800a859b0b3400540ed81da002a165c2cb00150a6e14d800a8d031b0c005467b8d96002a332c2a70da9198e15386d681ef0a9c07b42a5854e0a92319c6c90015098e131800a8c030a9c36840db81b6002a1e5c5c50ee606a483f909683b318cc4f8800a81d703ac00540f59652000c0058c390796198c06880f5069a08b45768c8b18822dac0f38601071e468c2ba878b103a08040bd93a703b206d428f803f1bed03d61e5866313de000c61f8c4115ae27e4332867b01e919963318c4113f2199433dc67b01162daa33dc22712f641ec89880fb0a6e300c979894d1845199633180030016034436a866516d6089c313466593f2022c620466393de29d21e5c0030796002a32fc59f0b32169405d937903960762172cd0705c9116642d83fb870a4c420f9c0030016145c1fd40ef801a03bc23c80bd06d507760d9834f0902077422c8193169e07cc01346558326009a329c00705560abc679462f8f7215ca316c76500b62caa314c00300160aec1638f3b064e3d12313cdf3057a37f2311c6231c5e0aac70f462385760ac478c41bf837e188631082bb0556364a0dfc1bf05760ac431141bf90ca0aac71081bf1bd1188e78d81bf1d1918863108d9485c3000c00581090d320dd41704621856236ea30fc2b31e390fee03b824d849a0aec15e8e531cc614146f6424184821d62126cad5058e2732120c241049a27321e1c3c305663ca478d877f1e450aa60bb836118c509563f8825482fb1aa4103416f82de11bc4f783fb164e50145688b6913e6022e65e81e7034a15843b785c5068a0e3c30091a31a26499c97c857f0f1e1e34481817d100e1e143c386270115005600a82a88c3b00546804619802a509a162c0150589023e00a808e8c2f005452b4349802a0d220a9c01502a5182e00a886a806700540194609802a1afa217c015085d17ee00a8a4685f7005417d45d9802a17ea239c01508e5045e00a81168bab005447745d3802a1aba2dfc0151b65066e00a819a8b2f0054a54458b802a32322c4c0151a15161600a86c48b0300549064573802a2b822a7c0151731152e00a932c8a7f005443f4091802a0242293c0150a4d14a600a91628a3f0054374451d802a26f228ac015282113ce00a92e289db00549d944e9802a47ca26ac0152139130e00a91f6895b0054894448f802a1ff223fc0151941038600a80e0855b0054156447d802a4e6a23cc0151bb5043600a810c87d300541f44447802a1c02046c015011910c600a90dc885b005485c4417802a3f7a208c0151201083600a8fe0840f00543104027802a009a0b7c46f13de5014106816f280a0fec103820d87c650141fd829f068a232445f9081115622ec01185590ede17143c287870eb614442c58b57158608345a884dd080e0d2c6ae43fb93de30f4597940519b62b721f1cc1513de0fec6088b1900720f8a1fdd40515790f8e6088b19254e2d621eec2ab19350f0e7ab83c31e7d0f5e3058618879f0aac6d643cd802a27721e5c37517750efe0018e13001501ae00a85430a7a01ac6ed8ff9004d0eee3e58fb6876b1c8c75343b39a86354465a43b199462ea21d3cb6b0d6e2d621cbcb1701a221ca169cf230576389a0d3d14f169d060612482451ad6069a079c2d31076002a018c0751a5900962c8932480430054124928e80372be488c8b2c802b0f3400a801b0006185c30486d71e1627dc07983b11dae2b6a00ac01b00060054010803101de27bc4fb401b940a0054012861f0042006c4bb803918be4af40d68a0f03025002018c0f300620ec41da86170c1216ec1d340f387960eec01883b10c2e18244e389eb0006002c1cb86d713be0ecc3df89fd1476259c49f80f301aa26ec72984c7077227521cbc3bb0c2e182429483970da10ece4e3800300160eec01880150c2e18241d984cf25ee08bc49388410b7245ec16f86d71d6d0ece1dd8031076a0ecc1df84cd23990efe4e380030776185c30486d10a5228ec07983be879b271c1e5c00912ed0eee4bb83bb0012271a1e1c77f1ebd0efe001800b1cca0aec7b043bb92ee008c4fb4397806213341cb418181f606021d6c4011b9d0ea61618f04874f4f2423384c30da100d64ed8034874b298c75d43978dfe21021c6c2cd21350d5e0a680b923564a44191433d886a4094232432f8e120ff2196d4190f6a17a453042a985420aa212cc25904c10a6620884170a950a5e252849f178d0a567ad8f631f0e1c8c7c1429385263d3c7ab87131eb10a4e149871d0e2e3d72149c3cb1ea109864ab871b0e423e1212cc7190e463e02126c2ab1bd21414712424185760ac474685051e3d08f61ce822984520ad41618ebe84533a7c15e8ea882db0ac478e410b9be60ad46f740ff8e5e048417440e79c0e0e5c41d40878622021a01bc63f200d00ae542937c800700ac001803704820d2c61d80e7049a03fc5b48c3d176e4da465e8ad081ff08f407f402b8482000c01b834b00560e9c196402b81fe016c5958ae915f60d2c1c4802b02da2a32015c003006e03fc02d8ae915f60e24595897712ea0d2c114802b165e462c490882d10ea03ec12c889d014626340c990f681ff0d2c01b82410216)) (q (ReplayFast.packedGroup 6 0x4cc6ce400584b60222000c4cd0b561bfc0008c53091a269c3ce83df0f7e001400481d517ea08845168a8d153a2cbc58687710a4507560008c530dfe49ec13085ab099a269c245858f0f3a1efc00284c32302002458c8b0d1d0618ac11581d5145a12ac7a48f6e898700245298a8f0a722a72002c4cd0dfe00043ce87bf160e1bfc26680010916168c246854704361bfc26680010f3a1efc54785ab0dfe000493d84cd091610a44d3879d0f7e2a743cf843b04c223f424683f107be314c12485c703ce2f245f5855d0a4a31cc0028ba1231645243c884c28a4b2f345f580d70a4a10c44bf4525979a27448c08c811869130e292891a84c3133437f80010f3a1efc4d3848b0b42163c246853324f6314c2d5826102c208ac11284c30c572a7453580090a732a340048995165d130e2618a9d151e2c1c55b80cd0b9215843f0859d0e562344639817b000a4be2261ca9d074b0d1455b4261899a1bfc000879d0f7e269c245843b0b4612341f8854704920e9413044ad851628b21d2c5470a660d3c240865523f50ade09e80dd02661e1c6ce4261843608c20a0c2b51b3504de0a082b51cdd04d609b8135004300847a8413d84c204f2083c107057a0b0c6d741079b860ad46da402185863bea000c4cd0dfe0004256812905b6047409380c30492041c35186e3004216e462684330c561b1c26187bf08f22f6c118429b856a36c2010c001023a12b409482db024e008414d8ac704610a6ea5a810b85360aec08540218186041c3718c8b17b6008214dc10b05823a7a083ce0701ce52d402588ae81bf0a2c5104001853612b409482db023a1bfc2668249000214e41f786830dee19c42c785350e8a17b2000cc73025212b416d811d024e1bfc30380df000616ac53184cd0e1e041c33782b7074a3b3c7578ea10fbe1fbc7ea8289209e3b4474e800108023b323f7c68d05063f146d28ecd0282100c51c47df850a0a1c8fa868d23350ade1a78bdb20720a1c39c878c820f000c1188107056e334c1a78bdb03a235d48fa40df8c0e000c33d8c4d240e037c11887d78ece31fa3a2c003114208c229cc54f040e1a243a144ad8106133437f80c3095a13a43a287bf0fb50c860bb832089d31b8c16544ad899a1bfc0db811d024e030c63982a3095a13a433182a3099a1bfc0db82490a72163c86686f70606081a29ccc730dfe13343a182810e8a1efc0618127023a12b427482a3036e092429c85a112de0c443eb883100411f5e026805126c2093485b8a6d181a03543e984ab17f91f4e72c82bd1c6d14e6094811d024e1bfc2668487098614cc2a3847904fe17b402681df046106de32281b689d309248aa85b9176210cc29c83ef0c8a119c0a980510b7d12b612480491a3e11e42dc84ad09d2203c279479d891a122c299928086db11e41b6478f8d064f2a33fc7870cfe02c23c3c67f135905f6330817c8e3f0cdc030c2fd00c101a60348a55015501a603180688c3f1c2c1dd4573885a48142b9445b8eae1e7209cc1d1047504ce09c81331b29098609b8260827b4f1c0a0813c88a3116c22843cd885a41ba1bdc00915190de681286430cc504c621589370d6204c21afc10315050a4e1bd800906f1098633f93c7025e38da12cc6450c01084e1098f4505563cca109c2bd0c3d059615281f50c15058e593800917c5032e322878e80f70a4c12c871f04c1005e12284dd023201ec33d87870fb2005c305407b80f6088c0b1407b82ca01ec3ea80ca802f13741228017003a038c1af83cd02c216ec3eb407b844a35c429b807a82c70464122816280f7046426e822525d23e4c89885b904261cbc407807a81971f4c26e81190fb209140fa80cb0c15059626e811902ca058413982ea82cb046412284dd0fb2058c11187db044a087407185291f45058e26e816301c605923edc07d0fa51f66024804302c106de31f874282cb06dc0b247d7814e203a3eac00900722f8a3e9c7b1160d1f362d0859100920144233437586ea2eda3d8c37115f51ea60b187f902c1141e6de85068f4b2ca454880f500722dac54880f518824af461f465f85da321a153c2a70cbd0b9615382e481df0a9c07747a1854e1fda3c7c2a7203d19b6153866c87af0a9c1eb4357854e0d5a1f6c2a7168d039e15380e680170fb4005401f803e002a30cc61900151e364f4800a820f041c00543ab8756002a134c2690015000e001800a80c30184005460d854e18320a3c14700151e1e587800a8deb0a9c37a47858fea002a3c0c2a71949072e15381ca81cb039400542b9854e0ae23b4c2a727250036153800c8ecb0a9c4c74705854e1c123aec2a710491d5615387a88e970a9c8d54153854e054a398c2a7106d1cae15388b685f30a9c17c46258c4a002a15bc2b700151c9e5e7800a8e4b35f4005471d91ca002a2fdc5fb001507860f0800a8e330a9c67642d185a2002a389c9810015166e2cd800a8e230a9c8ac4707854e45ea380c2a70e0d1bbe15387d88b0b161400544bd854e12f2376c2a726f11bae1539290857f0a9c15f469b854e1a6a2c6c2a70b19031e15380c68dd30a9c83346e5854e241201dc2a7007505a615381688dc70a9c6b64157854e055a36bc2a71725153e2a7800a8dab0a9c5cd46d1854e25aa367c2a71a7d1b3615393f48d970a9c68346c99266002a362c2a722f91b0e95f800a82cf) (q (ReplayFast.packedGroup 6 0x1455b93ab14b10016292800b0222085c0098ab709b2001433785250016044410b8013099244c45e48081025a2a745818b070ede061400c867b004a027c6d4947f1d0d00962d98185257635c429985b9189a28f47d986db019a0edc41188b48033002c08880051ae214dc83d87da802700146b88537001641ec0098009000a35c429b84d9001604443d888e70cf60854989861b024a1862009c00509b2313c005400581da002c2928111042e1364002857915360f2c24f80dd032a02041bd4005826e14940058111042e03b4002812d015600640128013003e19ec02285b909b231cc07285a308ca01943038a070c8e0c1c9c4832280cb0114292800b0222085c0768005025a02ac0338013003e009409b80e505d619ec26c85b90b4611940f28c730112033403483db0fd6158c032876d283e05ec0b28a9d16062bec0b58a8c82cb06340818a9d25ca06a42af94a5102220841008571028342ec54d40e581ca182a09bc00b025a0094009801f01ca19ec002804509b20b2430d860a804b004c096800b003e039400280450a524ccc2084013800a01140058111025a13643ed81f504363eac1238537037214a484c851f05361e64174872f0fd6039c3258024800b004c002413590f236ba002c67b0009004e022800b022216e426c87db233a14dc84c8013056e46cc02180411b821b1c39782eb04ee09c2009c4d90a4a002c0888217008a03b40148013025a10fc37a8049009604d40a081371ce639c473684030c6e0fd20a0c1411b3904d600585250222085c09680ed0dea01143ed919d0a6e42640fa879b0b72172409a8165020d04d6005811109b201143ed919d0a6e42640fa879b0b72172409a81658d8e1cbc22a82eb04da1352076c045001616e426c85691f6a1a3407683c923524cec20e40ed81da3ed4022800b02220594397945104220ba414dc2a10fb50846294919d0fb5059634680ed008a002c088812d09b21d0407386f90de60914108816507a108462dc85c9086e11941e3842f0fb5078600382ab0566352a076c0e50cf601142b4800b025a13643468097003e00147d58026808b011433d80ed19620b7c04180f281db011400585250222085c096867b000a46ec0f0400581da00120f0c00b0af2136408881e1013e03720f0c5250016044410b81e100122c340408a8c83c314940058111042e06561af8081031a2bf204fca9b093e0f2a022c12d0016011435781810422083c0f085250222085c2dc84d906e6027c7da878312de273c092892b0b2d027e1b98353001614940888217013e00241768a9d16062a341a38a9e813f179c0058211041e07840ca80fb0a4a044410b84d909922c1c27a8a9b17d22adc2e185610ee206a41a291db129a2d7c40883cb076e22a4346809e808b002c107811109b20114152800b041e011414d8013025a003c1e886c10d8e04442dc85c91c0a115426a87da87a300d437580f286e7002c08887da854b1f341b587da8537004c050c60f0c06211a022c2a50016083c00782db002608440f085b90b9202841e4880f008a0f4c70383ed0d82114c14d40a1854a002c10782db042207842dc84d908ce11a42d084350d2e25bc36383030ed6028487284728143002c108820f03c20a9426c85b908ce1a5c4b78303086a16840ca82db0a4a044410b830b061211cc0508373001203442ce8935078b061455b4373960e2a6c1e58a9d160626dc54642a58016083c096800f05b6004c2dc84d90b920afc375804b054a13f42328025067a1a5c4b7830308e50a9636386c108aa23ec14dd08709a907862b183d109f6002c09685b90b921abc0f0829b1c0a3b5c81f8034853713ec2e485a70d2e0494418851e83c304b435784d90ac6002c08885b90b42233c23386c1078a06040f080c3054a0d8c09285970862453a0f0ce05010e0d943ed41958af2002a088c227286d002e0ca8111260604b41b9800100161364000930308661bdc2dc81e12276119c702880f0fae06042c441e188661364981800103c249ec2b590990b721abc15f804b0092119442787391dda101c200829b1b7d07862b5909909b210cc37b85b90de21cbc7d9846b01e61da4325880f0fae081a0cac4c302224c0c2dc819511a62aea0cac11126060f2a005c67b003e03cc2dc84330e2603b426c800b0ad6346490486ff0c3a07840ca828104fe47ea261c111025a06f41b9ca5b0f7e1bfc1188c4c80d310cc2dc8068822314942dc8111184e2d6c6128b1d1536234c1b98ac1010228fa088c11106e62a3c0888373025a14941e58b03226208c40d68a9d0ee20f2c082838f2346082c434882f12461e9c36d84c31bf22f7c2a9867507be02a491644c3a58e0bb433d8cb08797063458643738a4a16e426c88d306e6130c6028c0716ae2c3494a8aba8223149426c83e102222dbc5b8855d0c562a6454784c315d213d40c283ca8c5716e44698a8e8223127c2dc81050222234c5518a9c82231364292811115b214e6082849f1545044608283e1093e0fdc2e1812d034a04442af80811226310c06e8909276e327c3b988068a4b3c9c5fc45238b72431c54e44c38f7e2232161c6670cd509861b186aa827f04fc67982bd19fd04fe15a82c31a9504f65e684ab179104ce7008edd027e3b02058c13d016219fc099425b8bd624c42f841d5834a1584a6c91228267) (ReplayFast.packedGroup 6 0x184c306846308c226740dd80e3053610c418c828784de0a1a14dc1ef04c203cc07f80f703fa000c306846308c21ce401d82778a2614cc29a93468377098407b81ef01e607f400187390ca60cd4001800d0d3606ec127c34b050e1ae42b2824e84c303cc0f787bb0f7e03fc32080030ca607f419a876b037a1d443a9903104020d943b24201887e50140b78c3b00462b9c14e8b2c81ef03cc0f787bb01fe07f43b3820101ee10fc2c4816f140103de07981fd01fe07bc3df8201280a1eec07b8c3d13e62c9c61d8ad101162da207bc0f301fe07bc3dd8003066a07f432980f7040219043319025280a0a7c9a6805a8403000ca5a876700061da42c440f7800603cc0f780ff0ca607f419a85930b4a03dc37682010c821b04072834b0639080610081fc81ef098407981ef000607f405d873901ee00fc348426183de1eec07980ff087e05bc50087670b1107be07980ff0c82000c32981fd066a0f5c3328781056609dc0f78fa901221b3a0f7c1fd01e603fc001866508ba213c19a86530c820acc05d84610d8a1a7c130803b1dda07bc3d286cf0f6e14d4289940906260d9213bc00303fa03cc07f866508c21b1434f82610076194c19a86ed0d9e16542898d2f0f8107be3918717055d03fe001865303fa0cd407980ff05360d2c16481cd06be07bc31c827706490d7e00181fd296a1174230803f008e47ec19c88351e6e199c67742c986960e7c07f812b04650ace130871882570d2c00180f303fa0a6c13080ff0ca60cd4332878105663bb479b86d70da202ec903800d02560ba2159c00303fa0984332845d054a1184427878101ea1ef432983350ce61c8c38b828f0d7215a47d681cb01763f8c157cef1055e3c02152c22d25a509c60fe800300ee095c138429b869603cc07f87390f7e0c941cf823304ef074419c4271909a3a0207fc0ff06960c9207fc1cd03fa011c079839d07ce0fe407f81fd280a011c1ce84ef02aa000c07986650f02144479b869084c3118c332424794ba008c51142158a0205c481f4211a0f61eac294420999aa32ac2828ce2824f0fc4093848881eb17443de80f4840352d400141efa96a235423180bb0e3107b6332800283ab2b1c00181d5000627bca5a41d58cca01120e3c80501aa28b20dec66d1a2906e635181958c8a198a0c6ce21055638c20c3c2ab1c7105f6085800282d70e141cd886910de3e5483092dd1bb105962d6943c802b092400a40a18c26028208ac1152665051e3828002826f5014a57412f8eae0982089c14d29990446124817c81db0d3c29540e584961d4c10340db9062149a055c5690bb1027e2da8aa880cb14042c6400b899a04a4005405f8032137c0168009000a2c6402f8b1d09323ddc1ca8f5480bf006453f402d803200b40098aef14d500b60098089005a006463e837a805b06f43a4876f070e32b448188f50ce60d1c0d2881126a6019403a83910032080c0de91070b8a002427287470db6518c48e8921105a07549d7912307be0ebc02f83ff03da4bc44b4802d161502261c88a9c80cf15fc6ec4065834a0e1c656938e808b381c044401980ce0014022801918fe0194917819d0fae16dc2b589ed1aea513c18e406987221f6a033c34f00890196022801900c219bc110819d0b2a31fc3ad82090fae0e440028a9d151e00245168975068625248f0826705da31cc0a382e726d6070a00cc0450ad600241c88a9d12ea0194645801909ca52bc11585ed151e164c0894019808a01941c880190db22a3a00cc00916420e4454e80450032019c8d1889e80cf002451685530b620d0c0d6894b122e0bf417680da80cb0e4454e80091642154c02280190b8a2bec55f8b3b1236247448f8889110622640328a2d00d2019c54781ef12da1e54874842923da2c72034c009164216c41c880050922133426f8b1d07963a0c2159183081604bc8964067808a06cc110800912ea15ac566834f13ae1d340208193169d019654e856b09ca52bc1158d29151d01862b185b7000a139439e84df13da03cc38e87ed1c0d01160128009151a0e140048391153a158c2db804502d62bea022c04507222a742b185b700122924a528a6b123a3e4c8c48a2d0f16197a022c391153a0d1c2b185b7070a0e6ca52886c804b29941c2800907222a745468771068606a40128afb16764ae448e87db0eb6420442e86bb066e05ec030402580122a341c88a9d06862654535877112ea1c3c1a98025145a265c1cd82ed18e6321c05086b50c66105a012c009004a2fd458e4025825a0e4454e85c5004a344c5508a6a804b06a42a984f51156420442e880727de23d435d85fd13360f843af8187112d006600480051631002e37f879c800b00140228a77008a009400c800b000a24ec5168a590222022c51a4045804a006400585b9218e148c02289c101162c1a022c5b9218e006400581bd008a13247c98a8e808b0094291800b0ac216e486385c5003213d45838b53030a4ffc5fa83cb15360f841a281a9089a40cc408889f038e101445a4025800a14942dc8a7b218e2c0a00cc52507222c0c1c88a9d001600644ca8a6a8033002c2b0801900120e440de85b927fe3f345fa83cb14ca2a6c1f084f5154227ec57d4019801200145164013801228b2005c013001600240028019275628b200cc01306f6002a009c0050b721bec4698a168017))))) (q (q (q (ReplayFast.packedGroup 6 0x1e445d04379a07e0de21c6c55b0ab22a2a062d3cd0aee03121bdc2df0f510d7e26d891486bb19e42ae891086ab2a0c01c8ab285ab1ce48214293885a1eda080cbe3152212e45838039151e040454d81050c9d04065f18b070b5e04045e488cb1176402401c8a8f248a47ac581861f174104065f18a9109722c1c01c8a8f0b5e04049e68b028203483c5e68101156e2f8c16a920f179a2c1c5f18039151e079c09690d902f62c1c5f18039046e3162080cbe3152212e45838039151e079c09689c1138a404445d88bd2012207c8ba80fb01fa04047e18bcd01a64364483886305261c2c3e592fe852700e411b8a8f16061f1c88b8e03296a0a4a00ac1f5106200541b541ed893207b21a4c5290b010c5e29a8e7685a3190447d82cd00760f32148c75b0e49041e06985b516ee2f941dc888081db45a445a40b78a163f44a40405985e20bbc52c404b88ba1992014c1c3077a19743cb912f20de1bf438180ed1ae635dc07284ff00f21d543ad90cd06d20d944a08c7505ba0b7c2f385e900520c5c0258b0700b2235c452861b107209541c98f4480b3070c897906f0dfa197438183bd01da35dc0728d730eaa26fc63a836505ba00a418b879700f21d6c86684ff12820b7c2f385e900962c1c1b481e504560a6440182bd05222a3a025c36903ca0d940ae804b00b2235c30d82550ca2390c1938e5080b316cc00483bd106208ac3ec854b1ffe036c0b088ff0ce6033420f83b700b215545bc4059956a1dc4862404b801220e488186eb04562ada014d12f077a03b46b98c750bd2179c837865d0e0635dc07283651aa61bf416e90cd09fe25044df896f0eb6070c3aa80790f2e20c477b8045016e08ac0aa8257020e0c7419f8029076e012c90b8425069219cc02c80090b66440c6338ab480b32c1c1c18a8e805302dc096804500421e5c2e684650e2200a412a805905a20e545828aff092e2c02168c0090b3a440c56b8aaf092e2ab202ccc890806016212ac65900121cc202cceff1e2618dc02c8254816f011407380b7296903b6168912f18ea17a41de860720de1c0c37e8d5303861e5c418825f01da039c0108045001e52d40558333152103b612f81c305a244bc63a85e9077a181c83787030dfa354c3cb88310cca1b4401d80ed03fa0a840558a91066609a445282f114b103b61de879701de00fc07682891a6608c2168cc75225e17a41de906f0dfa354c0e187971062097c168815506aa0454079858b0cc90d5612f82dd03160a243458a91066600821a4c4c9070628c2199ca9b093a0f2a168c1fd008a0b74150854b0315008601082bd056a3c3a134c35f1c6d070e1de8797106231cc35f830306662b2c13181c305a21b0c171826b01c1070e35f8303077a0ccc56582630d7a1e5c1348c87000608dc118856b069e1ad40e1858510aa0d2214bc29717a612dc5e143499f12106a199c003077a17ec3cb8c87046241bc2a485351062120428f81c30b0a0d72190c2210ad607720f6c5b501a6264447b817b110e2a5a0dfc1ed037d035632880d485a7187449e40d59442035457f42c984920a8c1e642c1800a52d214fc12f1d690a761d88389074d07be1c882bb058233ca0d7c1af12e9026e27d800703c2026c0f7422f800e07be15882ab18f506ee0dd88d7000e0aac66441bb99820ad4664419589f6000c06383490d55010615882d2803707bc0e681bb0082006c0018665032a08bc11194050e6e1eec14f8b2685332cac1a28a8c83df06ec020801b000619940ca80d700061cdc3dd83e283db0aec4304195832a000a0eac33316260354513416d86aa188a07bc0f702d906fe43082ab1c49006e00180410376073419081d5069606340f683a106e62bd40f7873d0e72183433686630ef21a8434f801b000605d619386228037000c0c3837b031a1cd4187831126960c1c12e875902ee05d42d385a90b7a006c1ec82991fb206fc02d877f1655061e0c38e268037000c1888759061e2bd41b9824511d6145c2a6856510ae09cc0df805b0bae22ec1f28f9503e2006c11182c9053906fe00181bf15a10dee0018365269a0c441878cd900ee05fc120437381ee38ca190c64503ab01040dd81fc808306ec00186a300820c8433140418d46000c02086410cc5010600181bb039a2dfc02082270cca1ce41bd81c7987600e45954195838e201458c40418082075456386d2808301043518195000501060e681bb00060dcc0dd800303da0104351838d1c250e4663d82b518e10e3600181cd04661ce43318641070f08641924373873a384a020c6a300820dca1bdc003117238343bf8e13073a0dec16082bb1de90dee71882b51c110dce331800286bf0b0477d4041839a06ec001866500820c8632283be808319043228607073a1cf4192804106be35ea020c6390c8a0104190816086bf1914320839d07f21cf439782a10c721914124802706422914276432182a20a3a164c05b055f0abc58484b514490abe25784a714450a7672b818c853711e4060847d064207ea0ddc1bb133e1a7400180490e0e2ae417441bb80061bbc1a5860d0cda06ec351838d040e011c32083248377000ca5a834b0376521407141ef80061efc3324135826a0ad40f742619a0a0ad46aa41ef879e36ba0ddc843000503fe13982e681ef0aec1558e2281c7000c07981fd01fe07bc39c826101ee) (ReplayFast.packedGroup 6 0x2f4331845d08aa118c05982d10242183c39c80050f8a34540c382870861048605e874b016600143d082490ba6054c07287c526461d9c10040b384921e8405e80470e960484023831b01660c6426a898d08f10486124860f0df20b0c3b5819702420baa104c7cb108507ee001805b06e906663168002832b3c4415a8f608323090c6004187873a07320bec6a9058905de0d9914304360b6c45041738c8205a6351860081b70a34136828f04be105c06d413f9e7a0aac796412f97d60e3c5a9412b97aa2f345f18cf51791045608a8dcd1ee210147ba4115822a372c2038f72822b100c1d6410987860af41ee40f780061efc30040418082061a063c7bb02dd030615a83b51d49028605082bb05623ac205dc0bb1d7e0aec6fe40bb858e189a056c0ad02ee00ec0078049049602ec01380030b4a0c44187834b001a147404781fa815b003c001803b00360c4418784631a6a118432280770182001c06382b30f761efc05640c78b9217340564007800e0aac1d940ad8076000c0078049069602b4357814d073d02b601d8311001e02b4060c34b061e092c47d8363011e235a056c7c10e5e0ba2050cdf1055637ca037cb4d05b1003e01d8309073e000c00780510036117c18783110496028412c80cb0eaa1e04821869f0e6a08bc1bc8177060e07e423c81f500de2a1c837853520da203c31e8115046501be001822f0e6a0e7c12587c10ef227bc2df85e700de0ba2050c03b0006003c028801b08ae117c3dd87390f7e1cbc36080ad0142116c9a580c70e6a0de406082e8818f4d2c00e801b0d82092c00186cb0186031c13985cf032213b415b82e0814300ec00787bb0e721efc39780ad0036092c181858905420282056c01b0d820c241cf8051049602b418183010b12009c1f9826f0ce20a342a480930a96018c8ce8232815b006c001845b09d24d2c39a903f02ee04ac0fd406d81ee0dca007c03b00360194187830900060c44322824b00ee090416a86a3054a410c00782070f761cf4397812f00da02b418084f3053e0422056c03b061e000c00d831100ca01dc120800f00da0c0412586450d46081c821873d0b1e1bdc3dd812f0e5e0a9416a8309015a0426084808f027e09741a4413fa76e036a084c26d05d502b6001807705420902036c307003a13a2032c5bb129d003e01d801b060613a400187550e7a0a7c2dd8077001e030c152872f0f7e1eec30a82a7060a0c2412582e504e6108427682b7048e04242ae82e11696285c6288f9914e500ee001806500da07f402286a3003600ec32086c501ca1ce433e81690b760c4c13b406d80ca25e40328003073a01b400d94b50e02055409f80f30ea6092c14786830d1202b4103413f800601b400d80f3296a0554380839d00ca1d4c24780ad85460c1a036c39d00ca1d4c00180ad01e601b409f817d06c60d840b981950c760444072866705d60afc1424195800603cc05e819503960ce20cac155067105ce21a817282fb02b407980bd000604fc036839d00ca1d4c34b87a106261b3415481738c0a169c2dd876a815b0194001864108c6118422e80ad11f60cd4329817320621c6419e87bb1a8905ce47d80e3000600ec095c20f05d102b600180ad054a07d407140ad88c2118c032864100063a8c36280e50e7219f4056899d01660c4c074851301c614dc111824e81d323ec1b1903080cb08f400d800300ca13ec2dd80e90256173c111817303fa118469a80470dda418c35785a522fd05ce074812b04460e7411e801b00ca14442dd819900060a940b4851920c614dc10d82db024a466c142412b80ca08f4071812b02d3000c15286a3003616ec27d846108a6115c41e85a706c61d5c0ca8168825708f4071801b00ca16ec28c8173107e019411e801b0b76418c298851902e6000c07182a5033204ac074823309f6092c2289031053e05f42a5816082fb05cc125819f024103a611e801b00ca000c0be80e9073d05f6230810a81d316ec185851880cb08f400d817d08c2115423180e900ee0664001827101c623ec1b182a516aa01942d38257041109c611e801b02fa118422a846301d20664001931304e20a9447d83630fa105f60be80e9833204ac11e801b00060e741a686a301d20c9427790e5009e0a9c14740e980360e4c11980e909de0c921c9c003017a088c3a58324869b0e740cc800301c607f4111869b04ae0c920ccc23d0036000c0cc846308be07f435182a702fa0e741c342a7a7a61ba20ccc003054e07f40cc83630d9a007441f4199847a0a9c0fe8003107a07bc063817d073a322c19281d10332498428f42a7847a0a9c00d8455069a23ec05e836313ca0e9c818854307250e9e29e8393a80a000c0e5874b03b60e740ef434d854e2d2c07142a7a80a000c2c982a501c607f410f834d054d0a962d285990b3e164c1c9412b847a006c00185c9150e16e409582a508ba07f40f7812f08a20e4e1b080c6853f02f48c3412b800608f43df87810eaa006c2dc8a870b920e4c19283f9053e089c2f485e702561a8c30086e910aa190c277938904ae43940f78467084210cc3bc93d087270e7414fc17d047a000c3df8755003616e44f78a870b92117434d85ed060e14bc29b907b053e04aa11ec003047a0e4a1cac7970d990e4e0798045017a000c125832502e6011c3a5898d004d00460088c3a8723)) (q (ReplayFast.packedGroup 6 0x38f415e8e6081ab0b1c15d8f5c818f12a405040bb800601dc188824c81430284059c2c70fa502867a882bb1cb101ee03d82c705763d1203dce33057a394202dc1fb26f601ec3dd80a10006016c1098afb07162cba03dc1fb00064dec0e680a100b6084c0c38afb071202ec5748b270446087c5168a8d071a2cac6288cd680b702cc0e680a10006016c02486e511ae1e840ac86a900f60baa02dd37b030e0284001883901aa07ec5948afb164e0664063805a81ab000c9bd8187014220e40e687bb03f6016c597821f203a2ba2063c559280a24a416b8a2c80f709d403d87430175016e02d81fb164d030656883451875016e02d829881674dec05080f3008a02f40018ef7007607340c381fb15f60c743a5822307122ba2058c195057a0ea2050c34b0742006c00181cd013602843dd86c10e5e1cf405981fb01820b9457d8003165e28b413980b107160b6c03640c1887e031c59540b3800623ec02486e505d1028600d80a10166118423187c10006096434f80cb0f6e0c5c36740b3800619140b480ad016502ee61c805b16510286322800302d202b405080b380da000c0fd816d15f50286001864502d2032c05681cd06ae0ba204dc0ad030e000c18f800f063902460f88afa811b07d41b5408587de293201ece1310861a8c01e808505ba198c32186390e8e23ec00d94b50daa055c27190a3153a02646d58ed909963b842028b48810b02143518662810b0ae40c5403d8cf61b043638e1310862a4c130845508ba118c12488fb011a4d6c26a81f7007a092405e82dd04d61d1c0138279008e0c7201ec67b1c26210c47d84551526118c002937b0d8e1b04124845d26b613540fa808508c210fc1428289069e1cb411a803d056a3ab2042c67b1c26210c54988fb049202f4231845d08aa1b1c3608084811b0a940744085a6b613540fb854b039500f67a68dc51e0a3d5478a803d1ec501763c987b2809f004c56380de809b1a2423f8292805f017401780850fca1f9c81788330be900ae2f581590bdd001e004804f16a606b452c8007005643545f382f1143200a42a2804d17aa015e2528a5e809b002486a8be726aa1c2c2f483fd266e2f32006c1b9000a410a003c5cd0f2e00840158007017a23542b582f90cd1001e2b582f9296a16e4002815d000e1da400680f30ca640c43348478800f1da400688d70dd601241b680bf061e0c4404d8006805700ac006869b009e08dc02687970a3e0124114404d805652d40278237037600843cb85cd08c61bb405f81cb22f100ae0278237009a02ec02b802b01960eea02bc0bb2086042a026c04f046e02840278c750eea1ddc11b804d012202ec2c481b8809f008436c87d4809b0914124802a804300841018231009a002402785b901aa01543dc85ab25ce28a2027c021009a0024027856309920a2c0688ab7153a0d143f0404f8042080c118804d0bde1ee41458021009a080c11880d1009e015612a94b50cca37f2027c20304620024979913114510086027804d00121e5c2e6823114b207d487f94bf0bc601c44a085a70d5a0cb421e89bf060652fc3dc85e70bd200241a9836f03ea1e5c2e6832d0cba00a400a879b040e14ec2a2826507a60154818803f0042107c14b405588d202cc8238296809f3b24547404d84763b245478009156e12b4068800906a627144e08be3153a156c0d28fcb27ba26940c188bb117e03f486188ab2102015a025c04b06ca1a8c1de8645208606e42b980050f8a0c5402683650372410c322804b00aa0ef402780bd11aa117404680db0e8e152c3f58799106102361b286a312de0ef4368868305f61352027c365009e012c02a896f1c2606e40268315011a1cec3468782811b0d940dc8005009a191404684dd002e0dec3a3408d801e023411b8ee5153902361b286a312de0ef40fa821109aa04e43c7404f86ca410c709804b001e0d94821831f0d461ba43c0866502d225bc22e804f06ca02f402388d5077a0e547db80cf10620b749c4808d0315013e3d282950e1a0b7c2448c470a66013c2f581d2809f0304761404ba6f60d940078187063e410c39786a30c8a03dc16a81cd00360ef40bd807700960f5406d807504e60bac15f8151024208cc1db804f05322a3440d8b26809f00e42d98509114e1f8c61d81c515a1012e1de81d101b5003e320831b009606040fe883d03de1a8c362866301c6051c0b8800f06320e841cf867d0ed61cf439c872f0242105c217874f0a82013c10a920711fe06840e79016801f0c6c02580e302e2384c00790cc82e3051c071831b009607f435186c507da4e2c18c8e130e7208640e641478636012c0fe86a30d8a190433180e30a1e143470981218e7a003c0a3846681c70c6c02581fd0d461b14709872f0c82198c00287db05921f12059c269056a0aec7054091846e042a025c121063602cc33283d70d8a012c19a865308c2118c34f833d0dda024442180e3041102460b8831b2756095c18c80910cde05546af412181660c6c421831b01660cd4329821b0242065a10dc6410c2a1a7c36084bd0a1a1daa0cbc739032e0c6491f41978c82198c231831b0166194c19a82070ea21bb40cb80e388de038a0cbc0b30636190433184550ca6118c19a82070ea2169c37680bf0e9e00143e28c7514865022090c73906360c6420c40b38636190412486a302e6) (q (ReplayFast.packedGroup 6 0x2ea011c023016602840448009008e2c9c5508a2d0006002436c8a8d00da205c7f7832d21aa2a6c1288a908047000c05980a10112011c2e8802315221f2c897876d01770d0c84a40238006028404485d10166011c2ae8009017628b49eb88bf11563b2411d89bf21fe07d40a786730f36008c0bb40bb8ba202cc0fa87972896016a059c0a100122bea050c003014229645d08aa100c5028605080ac8163000c55b40a1800643fc09680a1015f000c58340ad80062e82050c00718e5016e37e805a812f04a404b409b932e4b1a04bc6110ade1c2c204409389420e047ed915e81231ee483a408f8006158c33780610f861ed42758b348057000c2b185b726ea441c118835f13da00aa043c385068206a422c407b800608ea03cc003074901de1a0816a80df0614083402b8ac616dc01581d880db06a4853406b8b6e4dd403092d280cb000c3e1406380061f54583405b800637943db40518eae1d44191404b909e3bb42038134808f000c1e5403b87de0cba00dc7b9003500de248804f0f72001401a8e05036e198c21c80270037002400d80191351009e001813c8037002400287b900322c6a00ac1b10326077a008c0030f95003e7db817d21fd000e01380470076014402d83650022410c866896f000611b4325800f26f6532440782450f8201e456582c88023011c02d8015000610fc01d802700a20d944b790cd048a003c26e846b0c8a1a8c2b9816f0021000e00d8027008e00ec0358003069620e402d8051048a00dc06d827506560c9c3148e16806f011c02d803b004e01441b282a104be003c0e6801b048a000c139815b0a96054405382eb014220c43cc81530fd61c242544027869600ec013800f008e016c0e68155048a036a013c04b008e003c02d81cd029a00ec001827505d60b8c3548661004e1ccc55c80371f861c3431f811100f201dc12283031a921d6c866815912de05cc23283b70a0e018c33994050182319a031c5b3164d012e023805b007618fc00781cd029a09d417182eb02221aa433080270e662ae401b8fc30e1a01e403b8245060635243ad841706d20794066940515b202dc5954011808e003ca028010807700ec023c9ef001d00ee0e6805b002a003c001806301e6011405e8159008e49d4025818700760c74866896f01f211949da82008097018c0254047839a003c031804502b2000c07980b1017a016c00794050006061c01d90cd12de0c7402380f908ca4ed49c480cf0f81018e04d937a802b5234007d37b002a00ec0018187001d012e0588002801f0c7418f800f008a011c0734015802a4dea013c27f074100560018187039a0054024802700b61efc11385e30dca235c375876500b62a1c2e4800305c60ba413a80cb03c2084c96580bf0d4e3514084402784be005402481cd048a000c37288d701de105c13682e28047091412f830315960f3200ac1cd030e09140018027150e1eec00a805b06ca43344b789bf0f2e0974821823306d220c403581f908f2021c0da85db0096008c236880f0826036a011c1b50bb6000c0c38839002a13c44a3856d19e209d4011839706560c9c70b4023800601ec0118a2d1ade2c62025c24508d602840bf8515015d009e0e680030096009c3df80f5045a17a42f1806300ca1a5c006846b00d6000c048829d159e01ba032c0630096061c001803500da02b4032817503190196001809101a22eac51b838b1465018e0318035015a0d92031c027039a178c2f385e9045a061c001800d1072023c049846b00ca018a049c245000616843568705019220c4181831103e641ac40780ab02fd018e0018187001a20e40e685e30bd208b43df80f508d6018c1788e3b0cb60d145ec4063800600340e685e30bd211ac3df80f50546018c71d86b714d1018e00181cd0bd2003403187bf01ea1c6c390872301aa397c16f8661006e3ee4386408f8006073401385e9001a018c0c3883904ba097c2f185e7045a1efc07a824506360c3c4b7846b00ca024c1b4883108f20684222809704ea1a14047871b01aa0a8c093870c8127000c0c388390f32105c136808f0e361c8439180d5055a397a032ca13068a299a031c0b31cb20aec65b402784be016c1228063082e01441b2825d009607340c387c10466322c150878f010e009a025c1cd030e09140018227043e016c028825d06ca433404980c3034e0494218804b00ca20e2049c1cd044e016c028836504ba087c9a782450542182a047c3291c2901ee3ae81d51c360cc4721406b80f6000a031c00300b609141a5805106ca0da40fc839f264620c412e8479010e023c031896f219a09ac17d82eb01b608cc03582d50bb61f04011873f0d1a0284235819114e5023e34a80da810f152c049823280c70974122805b00a20da423c9323069625bc8668365000609ac17d82eb00c6036c16a87c10d321cfc34680a108d60abc0c84065853200e40604051a6f6005602d80ad006a0d8c028825d002901460328051010e0c2402d80ad006a0d8c0e68311061e091404740878612016c1228567010e1a3405480da811f023c119405180ca02b418780bb0c9601441ed805b02fe32c4122812280cb1f0406f87ad015a000c188830f048a016c6bb870b0c9607cc05d80650aca139c06340df8f82016c056803506c60c4418782450f6e14d415183cd0c9607ca06ac00301aa) (ReplayFast.packedGroup 6 0x92c12483bd06b2259204ec10d013a046487a402b8b6e505401540e78ee202fa005c0e70f190006000800a80371324006c0af006e006c058400b801a002c079402184424b4a001c003004101560018054800f000c00340fd8006040207cc003025d03de001839081eb000c095405980060162014c003005103c600181ae81df000c58140e98006096a072c0030775038e0018162816b000c05a40e18006040a03ec00300f9037e0018a9081ab000c54d40cf80062b4a065c003151d02e600189d08133000c3c4408580061e7a037c003042d014600188e6809f000c849404b800631d2024c003046d010e00189c08083000c11a403f800608c201ec00314b100d60018bd4803f000c5f1401d80061f22006c00d099a002c7e7400d80021bfc006827505cd0036002800b000200d437f84cd048a0124169801d023a03c2005c003007a133400687390e5a007c00585dd0b1e355c6868230807b00fc005803d001a1cb4266858f090e151c39c801f0bba3e6a01fc005099a003439c872d0f3a007c089800b0b261644000800306d607f43ed8082807b003439684cd0b1e121c1f88739003e528c3ce891502a200f40e8919a807b0a04141832505060a047fd831c8017000c266800d0e7217ac299800b0dbe096a006c00d2509007e2f985f10a66172a00dc4ab00dd003600680830036033a006c005099a003465d801b003e198c32286430002012a00fc0470d461a040fe80412046188420281be80371cbc0068cbb099a001444a801b0002012c024899f0d421c1c245401b8e5e133400d84870b1e0b3c01e80b9059a001400f803f0bda053408986490f5e345419185a30b421a4a01fc00d26c6007c2a785350109007e39784cd0036121c2d185ab001a4d8c01e82cd0c6632ec02388950c1e00fc1068003003d00fe0018303003f04a453181148037000c00682cf26c600f465d8895099a001429983ef0a9e006c2c985ed029a044c107801f0461006e65d811d0a8e14cc05c80cd008e16ac2668005009e3e242ca80510906178c0ed803f0012006400d8b23108a075c6e8403f8992140c01b403d899a003465d872f0b56123424583f107de163c2d085a308764d8c2a785450a8e0b3c3198681008e00f4070828f08860c640728178807b153c29982cf059a18cc002804f0f5e3e2400f803d041a0c8c3ad80bf000a00fc5468081175d00f60018005060600fc01e8b06807f000c004859d016a040c5c18ba0803f14cc2a38f9a801b1334002800d007e4a1439780430132302c324801f1279026626682c10087052c0aa89a6801b033c0068082807b0064581403780062f32006c037250a1cbc2f385e3001a0004702400d8302133400285c90c8a010c13e800d0cc608bc35084392342409424589ed07e2083c0de829a806f133400280370be614cc8d086630c8a00f201bc0370c8a033a01bc4cd0e5e026402780050cde06f409986630d4607f4020827d017e00dc3bf813e8133000c266800517ea032c39780cf0c8a035433186a10916054405f8099151d035606780cb0e5e0b2c08e80fe819f00040fe40cb80062fd463e88488097012c21080468193111c91240c78f2e045a061c07f044a04642708c4e8183094c75d40bf80062a7205ec003008e2f9c5f48a9b06660f841ae40a1800601fc5a9800300fe1ee405091070312013c00280af008e02f40f685391795028600185ab015e01fc02380bf01762a6c0278005021e028429c8c328143000c0278005014202d205fc7b9015e011c63e859d0006001405e8bcd00061ee463e83c5092604c205ec0030b562a6a05dc00316a5028606988f70772221c896408f8b6e158c023870f21c2243440c81c502f61654468902303b101fe0018023160e000c011807f011e2adc048c221000606bc598408f8006011c044802317ce02445e6807f17d206bc870890d10324b9452c822517ea2a6c2fb808f17bd0246001807f00462fa4023808917ce19e40488bf51f9a2a6c0ae85c307c213d481940918006008c5f4804701122f9c9358a588113000c044807f0b5600143dc8023008e2f3454d809109262f7c0508ab7030a04c2050c00300fe00140118bcd012227443dc8221012a3b62048c003035e0282044c003160e008e001804701121574004807f0ee202ec59084f5004608941108a2d151a49ac0d4806d152220442d581408047002405d80890686008c1be804700fe024459480bd145a10545468975166102f600180470cf22c8427a877117ea2a6c19985c307c20d74819931b1d050246048807e81770224004807f008e02ec4ba808f80fe4dd42db85630baa023a05dc003001225d41128221145a2a349358a9101431ee4347407f8006008c1a987db0106028405d86c911ce011c08d81c70066000c03f81630072155c5468b1915363144693407f8006058c01c85570b820cfc1a78063151a2c6454d87710352349c25385ad06a20f847c788bb117e236c226807f210219dc27a84f709f21f7496740bb8006058c01c8047038e02f41a780bb0006058c0099365151902f600180a100460d4c0e381630072011c2ab87db010602f40318a41145a0df41a184b527ae3da47b688bf0e7e22ac8a88386817b000c11d8a41017729649b283548167000c1a180b28143000c02380630112058c0508a9081670d141aa40a18ee2)))) (q (q (ReplayFast.packedGroup 6 0x7406a80df015e22cc1a180be802302bc02e80cb01be004400982f3005e3b2457d837d1d75017600e80d5015e037c008801305e61294057838322a621a496380be80473b2457d4011803a035406f805d164e128405785c3005e02fc00893e927e6339c76f80cb1176008c36e84d715f62c641a1837d215a16b4215835b01fd0176057802f017e4fa406180ca803b0074009805d005e02bc04b804880bb0074009802f015e01745fa804880bb03bc00e801301be00bc0578b2700ba032c3f48afb00d24464490906102ca249458c8167008d0176077804fa57a02fa024c0cb27d202fa00ec0af0092037c179801d164e03bc01780af01e2013c06587e9157e1f3c1908a8c809f02bc50e80be8093007459380df017e02bc017832d0e16032c6268b1909620e0c3b18ecf098e011a00ec0af0ba2012400e807f01961c2c02780af01be0bcc0178eba803b037c2e880af05e600bc00e404981be12e405782f3005e012425f8ebc8093037c0578b1900922a3403380ef00ba05944638871015e0bcc1cd8383012e032a033ca8d0ab6037c05782f300ed01761a380be8093037c58c81650ba202bc179802f0092007600e8ec28093231c43888bb20121744057840d0e16032c024839b009f0dfc0728afa80930cfc054840d019600bc05791d91fae354c0d18dc715f500be02780ef005e03c402e80670196468c45d806d164e01240628f99164201c402391e51b0a500a038c42709362c6426280d480db019c06581ad00ba013c07780af070a00b402f8001000a011c06a91e71631019e02780ef005e08741108013164e019c57d9119124241847cc93eb27ae2c8458c8df9008d019e0178221164e0874009804f01de02bc0788c6528ea0354251806711763e649f593d716422c64023819b2671019ea3a80fb11263e546ec85832306185c023405d81be02fc02780ef015e0e14017805d019608741108013047e2c9a02ec04f01de00bc05792bd143a2c9c179822b0025013e057804f164e02fc02e81eb0195017601780f1015e185c011404f805e02bc11582210026032c05f8383035a0d0c02780df21961d8c43480472012272c105888501a9013e0178221019602bc0788001000a435406a8b19013a2bea018c1a90682420442e81c9067601d41338726805f02bc0278069015e013c57d837d151a06a41a0805d164e010403d855b023200bc0778773157e1e8c579891d124216b484090611632072417f80eb006100be08c812d0ab606a41a08023012e005c1fb80d50e1e128417f88bb117e430c8408083039202fc008899b1cfa00bc786405d809e019c05f8771151a15840578afb06fa06a41a0805d0196416ca638d63105205ec3ad885d0e3d017607882250046025c00980d500ba037c17984a501823d1a02ec7b900b9019e57d8a8d035202bc0778773157e434c6ec87cf019624741129081002601b4179804700be2ca2027ca8d035202bc1a0809b0196013c6398c870d7e43fc3c582fd01de0fec42e85e4809f026c06581f5151a02bc0388b2700f6013c29b85470a92019c01480ee80cf156c2e081a9015e1dcc03b82ef1652237c46c80d5008e0f8424d82ff11763e5403388a880e307d4112801305da01c407787cf18ee021a038c1f50f3603c401189bf21fe025ca5f80710542178c8a58301060602aa04dc353151a02bc1018383008200fc096809f0166435405f80df05de026a059c0ef005a037c1778b32813f02bc54680bf132a070c077409d8f720dfc63e8013020a1fec9ed882b1132063c023805da16a137c2c8905500ba1ddc2a787848103002405f81eb164d01161f0840e807b0114320803c80c3179c5054051a26219bc84740359f6a00dc05780bb00a20bd401a4051825a26440f6817b00260d4c17b80d300fa002405f86b301c2009e03c87e08043004c1a980b501a601f40048047004e008405d805100c20bdc00680830e4a1d6c91c86b10cd2002a030c013016a011c0048021017601442b185b703da27b4468803500020762028c1e9001205ec86c8b77104217e4840819d0efa0382010c0130012009c02380b501a607a403f80ef013a0084070800d010217e4028817b21b220747ca911880a323444bf806500c2365a010c353013a0324009802100a20d3c3a640518ad6088403f80ef0f220d4c05a805103d200240ce82f7017213d404f80b28193004c02380b501a6177c2db85e30a060bda04ec07f01de1e440238353016a01440f48009002602742db82f7017213d4006809f044251242b580b3806a000429f409d802600240138047016a07a40ff80e1001a02042fc856313da02740bd819f21b220844419081212e07049fc833f1365027600980d311a225fc6cc4003810a000c004807b017e00fc03f8569002617a42f1809d03d2038402880b500f2034c25881a90c6217e4a528821111643640bd906b0a26108c3b383b71f92112401a84290191027600480ac8007000c0e1403d808a353c0fe4013802600f202dc0651f69005e03f80df27ee038c01c80af01be027410e85d1002e1e5c0fa805a802f174406f809d043a02fc0598039071a046c27180f306fa03fc58e81011632005c1b886c8820317042d684950856349c6b383c081ff0e3405f8b1d151a1dc40d4833710be41847cc8d2714ca17fc58c40f380722bea04ec039013a) (q (ReplayFast.packedGroup 6 0x12cc2d785570bae22ec449900900c6032c0d691eb136a02b407d8cb301ca035436d84850afa42ec3b6804a801700440048003003e011c2d785570bae22ec8048063019647ac05680e50db61c2c07a40038022002405f80030026002c023807f0196003c01b81370162069400a85f900f23f4a00ac0110012000c00980bf001601fc06581370162028406f808f001f003c1db800b00fe032c00880090006004c9d580b1034a16e405080bf01e201e43b88b5f02ba02f42b18239018e02b2007c00b00fe032c00880090006004c9d580b1034a028406f8047017e01e4870890d1032476c9a9908302b9002e0018013017e002c9d58011001202c403c80248017000c00980c30022002c38780bf0006004c0658009026e02c400a80990042008c0ae85e303ce13842b485cd014e08e4a5280ad10521e5c8ba914701f6003c3958160804706942b081e70b8e13d43f09481030a02dc40e88f30ef622a41db80a707be0182010c011001202fc0018013019604dc058802b004e17e200ac0110012032c05f80b1002a00842fc807925f500860088009006e035c00580cd0e1e15a42db808303b1005600880090196000c00980990022002401b80d7001f00440048389038602b2005c0030026138405f8011001203c406f800503121ee49fb90b1006e02c403c80cb0bf21f8406b859b0c5d000e00580032262333c01080de8007002c2b480030196004400481ad025a03c401f800f01be00847da84d3241e03541d184a500ae20ac0e187ff015a0e2400a80c1027602a406e4015894a04140a18075069e020c93080150c32393a007c00b0006004400487b921aa003a010c011001200dc0698085001615a400180cb035a079c0968ed30962035438584c707d63ef491280fb283a10a41028e5b104e20ac44487ff08961c540a2400b8022002400180cb03ce04b405f8047014214e406a80230052002c2f493550041002e0088009006e034c02380bf01be04b402a800b24d63154058400b8022002401b812d0bf200345bb817b0e4a020c31a8d3d001500a60088009004600dc0698047005219bc28185f8805300440048023006e021400180cb017e011c29c80d50e16028406f812d0052121c246842901f622440e180208053008c0088009025a15140148021804202b2011c0110012000c06580bf008e14e406a870b0142037c33c84b70aba16e401d84c122aa3134299854507be00a40568aa509ea35e413d815c801f00d40564003812201fc09680bf002200240588079001e1ee401280df006e034c0018055004607a476480ac801f004400480b1035202fc03c807f0ad204b40788fb5006e034c01685f909ea476c318910316be20442bd81e90eb60edc22680ad07be001c36e8b11225e003c25d85e1283a231413190470c9a0a0c220402d80fe3ed42db90b10976037c008800900fe02b403e81e90047004400480b1017e01e40118025835215a4008800909a617fc2fc84f523b62d7c40887e3076e243c5ae86731f5a107406a83df0b861132011c011001200dc2b4812d017e172438780b100f206a4318815d010616dc0ec871d00a606aa00ec01101de0064009800908f6032c252801d015a03dc0f49119123e2264011806f01de0044387800901620d9c02d804680471b840048085006e40b42908476803b004407780190026002423d80cb0e1e11c407886d903ea02c43cd801d0d7e31cc643830306021e2c5c28367123e011c44c86e701f6047c26880ab006d0076008800901de0064009847b01961b6405884a50dc2034402c801d011a1e2c5c28367123e011c3ff88f10ad224b40a48c970e5203ec03a80370ce64674269912a803b004400980d108f6032c370801d1f561a6c16f8e3c803b0a84008801301a2002423d80cb0db202c40d481f50ee6129437080f1069200745c28367123e011c3ff88f1125a052464b872901f601d401b86731682467200ec1f5054203c4008801301a21e6c00486d90162170c2ba857f0f16223c1b48037060602ac02383e112c2157ca5c401981de1b840088019044a007200cc0110012006405890ad002200249d580370ad603bc3b980cb01f24e6443b91d7008e03ec1ef84e1014a01440af401981de1b840088019214600760f180ca8033002405680f703d244641b3891b008e44c496f80370f2a17e200bc421083e19cc1ef9032802300bc05780110e1e0074065801901de022400b8ccf00262c9c0128a8d005a2c64346802327d622fc2ad837d06e2039c018402d802200bc00c80ef003a032c04480af1d921a3403483aa804b0044017801901de007406580890366517200cc01d0196004401780af005a2c9c002805f00324dd401280951d063b62016c0af005a2a341a0855b02d6007406580330026274c176878b190e2afa019c02d151a156c0578011003a032c01790a302322bec0348625061a2bca016c01d019600bc078907915f6446449090611f322c842b381dc803b0074077802d009e2c9a016c01d01de1dcc0578383035a00440008005005a017c06a8b19020a4494023851b00890076008802f003a2c9c0008ccf017e035402385391672004a00ec0af0ba20202008c05d002600bc05780490022037c07780af003a035402e8013005e03c408c90a315f62afc0198a8d01260d9c593804709c22e4202ec01101de) (ReplayFast.packedGroup 4 0x3e06980ed225900360088009000e007c001800b0f4a001401b800101aa12640698551001a2b24083400b80220024003801f000603bc05f876f0e1e01940058013003a035400781290ec2195c02380b100f214b2007c0110012001c00f8003003a0354005870f00ca003c2dc84c101d1003e00880090016001c00f80030e1e019400a9375007e00440048007003e000c3878065002a002c00e80d5002600dc25880d3001e06742ca88d1217a408c01e4015817e00440048007003e000c38780650016007406a8013006e12c4069800f008e19e404285f90172006c0839077089e05ec148400f8ad20e62005c0030e1e01940088009000e007c077801901aa2fd408e84cf01961e7436d81e2800f02fc008800301de00e403980ca8007000c008800900c6032c0d68007003e002c00980fd017e500407d810517c20352005c00300220024031800b00820262005c0110012000c00f800b201222ec46480be8017001c05280030022002403180cb035a079c07891eb040a02b407d865d009615143ba800b01ca1c0c56583e904be1a92005c3770d0e1822003c0110006002403180cb003e16bc07880470aae175c45d9009001606b48f59171015a03ec37e82e9017e0a8c6398007019e028c026834f01b5002e023800b00220024001801f01be))) (q (ReplayFast.packedGroup 3 0x7c001800b0f4a004c00a800d001e0884035400f801a004c0088009000e007c001800b0f4a001401b800101aa03bc05f876f001202c42db856300f206a4a52888b28f60edc4b1400d802600540088009000e007c001800b0f4a001401b800101aa021407780bf0bf213d400680470ad2137c00d80b1030a003c1db80d90b0e13d424c80d30b8a476c00b8811102e01d4a21844d0ffe11d200dc42b0b8a002436c80ad01ee006688c81e9115900560088009000e007c001800b0f4a001401b80d30002035405f80ef0196079c47b8c6f03da207444380750bf25204a3d84f50aa602c41db80b90ad6137c20f83df1869) (q (ReplayFast.packedGroup 1 0x3c7c98aa10bf202b407b84f50031003e0088009000603bc05f8007003e002c3d2800d001e02c4021808b0195003e115890b013100360088009000e) (ReplayFast.packedGroup 0 0x340088009000e007c001800b0f4a001401b800101aa10ac04280ef0b8a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35191 : (runProg 6 (evenMask 217) (s35191,get4 s35191 0) p35191).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [17] [40, 46] 0 1 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [33, 39] [40] 0 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h27 h30 h62 h64 h78 h84 h87 h88 h90 h95 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u91 := (R u27 Z1360 27)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35191 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3399,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z693 u16 16),(R (R (R Z4722 u62 62) u124 124) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1849,(R (R Z5809 u62 62) u126 126),Z1849,Z1849⟩,⟨(R u49 Z2505 49),(R Z6930 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z159,Z3653,Z159,Z159⟩,⟨(R u84 Z1031 84),(R Z4910 u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z2032,Z6073,Z2032,Z2032⟩,⟨(R Z2654 u20 20),(R Z7173 u16 16),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z305,Z3854,Z305,Z305⟩,⟨(R u90 Z1286 90),(R Z5150 u78 78),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6336,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2827,(R Z7431 u88 88),Z2827,Z2827⟩⟩,⟨⟨Z466,Z4230,Z466,Z466⟩,⟨Z1576,Z5476,Z1576,Z1576⟩,⟨(R u45 Z2308 45),Z6676,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3073 u64 64),Z7837,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3454,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z810,(R Z4758 u78 78),Z810,Z810⟩,⟨Z1886,(R (R Z5845 u62 62) u126 126),Z1886,Z1886⟩,⟨(R u113 Z2521 113),Z6961,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3708,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u87 Z1082 87),(R (R Z4964 u62 62) u126 126),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2057,Z6148,Z2057,Z2057⟩,⟨(R u113 Z2713 113),(R (R Z7299 u16 16) u95 95),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z341,Z3885,Z341,Z341⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R (R Z5181 u62 62) u78 78) u126 126),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u43 Z2216 43),(R Z6418 u95 95),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2856,(R Z7572 u88 88),Z2856,Z2856⟩⟩,⟨⟨(R Z507 u78 78),Z4367,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R (R Z1673 u88 88) u94 94) u95 95),(R (R Z5715 u62 62) u126 126),(R (R (R Z1673 u88 88) u94 94) u95 95),(R (R (R Z1673 u88 88) u94 94) u95 95)⟩,⟨(R u109 Z2325 109),Z6745,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3501,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4808,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1955,(R (R Z5871 u62 62) u126 126),Z1955,Z1955⟩,⟨(R u113 Z2553 113),(R (R Z6981 u64 64) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3761,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u30 Z1112 30),(R (R Z5040 u62 62) u126 126),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z2077,(R Z6234 u16 16),Z2077,Z2077⟩,⟨Z2763,(R (R Z7341 u16 16) u88 88),Z2763,Z2763⟩⟩,⟨⟨Z372,Z4048,Z372,Z372⟩,⟨(R u27 Z1419 27),Z5258,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u107 Z2236 107),(R (R Z6464 u88 88) u95 95),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z2888 u88 88),(R (R Z7651 u64 64) u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4581 u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1755,(R (R Z5752 u62 62) u126 126),Z1755,Z1755⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6823 u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3587,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u90 Z926 90),(R (R Z4874 u62 62) u126 126),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1988,Z6016,Z1988,Z1988⟩,⟨(R u113 Z2602 113),Z7031,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z276,Z3811,Z276,Z276⟩,⟨(R u87 Z1193 87),(R Z5063 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2093,(R Z6284 u16 16),Z2093,Z2093⟩,⟨Z2795,(R (R Z7391 u16 16) u64 64),Z2795,Z2795⟩⟩,⟨⟨(R Z402 u88 88),Z4120,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1509,Z5299,Z1509,Z1509⟩,⟨(R u43 Z2252 43),Z6549,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R (R Z2968 u26 26) u62 62),(R (R Z7684 u64 64) u88 88),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨Z616,(R (R Z4665 u62 62) u126 126),Z616,Z616⟩,⟨(R u43 Z1789 43),Z5778,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2476,Z6895,Z2476,Z2476⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3412,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z748 u16 16),(R (R Z4729 u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1858,Z5818,Z1858,Z1858⟩,⟨(R u113 Z2509 113),Z6936,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3672,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R u84 Z1038 84) u88 88),(R Z4916 u78 78),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z2044,Z6092,Z2044,Z2044⟩,⟨(R u84 Z2667 84),(R Z7183 u16 16),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z318,Z3861,Z318,Z318⟩,⟨(R u90 Z1335 90),(R Z5157 u78 78),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2177,Z6350,Z2177,Z2177⟩,⟨(R u87 Z2832 87),(R Z7452 u64 64),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z477,(R (R Z4247 u62 62) u126 126),Z477,Z477⟩,⟨(R u27 Z1584 27),Z5489,(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u45 Z2312 45),Z6696,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3078 u64 64)⟩⟩,⟨⟨⟨Z35,Z3463,Z35,Z35⟩,⟨Z820,(R Z4764 u78 78),Z820,Z820⟩,⟨Z1890,(R Z5854 u124 124),Z1890,Z1890⟩,⟨(R u49 Z2525 49),Z6967,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3716,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1096,(R Z5009 u124 124),Z1096,Z1096⟩,⟨Z2061,(R Z6168 u64 64),Z2061,Z2061⟩,⟨(R u113 Z2720 113),(R Z7303 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u87 Z346 87),(R Z3980 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u27 Z1362 27),(R (R (R Z5188 u62 62) u78 78) u126 126),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u43 Z2223 43),Z6426,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2865 u64 64),(R Z7576 u88 88),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R (R Z4545 u62 62) u126 126),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R (R Z1677 u88 88) u94 94),(R (R Z5730 u62 62) u126 126),(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,⟨Z2329,(R Z6773 u16 16),Z2329,Z2329⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3519,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4812,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1965,Z5956,Z1965,Z1965⟩,⟨(R u113 Z2557 113),Z6995,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3765,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1127,(R Z5044 u124 124),Z1127,Z1127⟩,⟨Z2081,(R (R Z6246 u16 16) u88 88),Z2081,Z2081⟩,⟨Z2773,(R Z7356 u16 16),Z2773,Z2773⟩⟩,⟨⟨(R Z379 u16 16),Z4078,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1439 u20 20) u26 26),Z5268,(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨(R u107 Z2240 107),(R Z6476 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z2892 u88 88),(R Z7667 u88 88),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R Z590 u16 16),Z4588,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1770,(R (R Z5759 u62 62) u126 126),Z1770,Z1770⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6842,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3315 u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3614,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z959 u20 20) u23 23),(R (R Z4881 u62 62) u126 126),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1992,Z6036,Z1992,Z1992⟩,⟨(R u113 Z2613 113),(R Z7065 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z286,Z3818,Z286,Z286⟩,⟨(R (R (R u87 Z1198 87) u88 88) u95 95),(R (R (R Z5071 u62 62) u78 78) u126 126),(R (R (R u87 Z1198 87) u88 88) u95 95),(R (R (R u87 Z1198 87) u88 88) u95 95)⟩,⟨Z2097,(R (R Z6291 u16 16) u64 64),Z2097,Z2097⟩,⟨(R Z2810 u23 23),Z7413,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4153 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1515 u94 94) u95 95),(R (R Z5305 u62 62) u126 126),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u107 Z2273 107),(R Z6608 u95 95),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u90 Z2992 90),(R Z7742 u95 95),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u45 Z628 45),Z4680,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1807,(R (R (R Z5786 u62 62) u124 124) u126 126),Z1807,Z1807⟩,⟨Z2481,Z6904,Z2481,Z2481⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3432,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z755,(R Z4733 u78 78),Z755,Z755⟩,⟨Z1867,(R (R Z5830 u62 62) u126 126),Z1867,Z1867⟩,⟨(R u113 Z2513 113),Z6944,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z174,Z3679,Z174,Z174⟩,⟨(R Z1063 u23 23),Z4922,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2049,(R Z6108 u16 16),Z2049,Z2049⟩,⟨Z2681,(R (R Z7237 u64 64) u88 88),Z2681,Z2681⟩⟩,⟨⟨Z330,Z3866,Z330,Z330⟩,⟨(R u90 Z1342 90),(R Z5166 u78 78),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2202,Z6384,Z2202,Z2202⟩,⟨Z2841,(R Z7485 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R Z485 u26 26),Z4336,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1625,(R (R Z5497 u62 62) u126 126),Z1625,Z1625⟩,⟨(R u109 Z2316 109),(R Z6715 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u45 Z3121 45)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3488,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z824 u78 78),Z4769,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u45 Z1905 45),Z5859,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2529 49),(R Z6972 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3733,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u30 Z1103 30),Z5015,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z2065,Z6182,Z2065,Z2065⟩,⟨Z2734,(R (R Z7320 u16 16) u88 88),Z2734,Z2734⟩⟩,⟨⟨Z356,Z4012,Z356,Z356⟩,⟨(R u27 Z1371 27),Z5211,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u107 Z2227 107),Z6434,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2869,(R Z7596 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R u107 Z542 107),Z4554,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5738,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 Z2334 45),Z6786,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3260 u95 95)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3547,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z905 u20 20) u26 26),Z4858,(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨Z1972,Z5978,Z1972,Z1972⟩,⟨(R u49 Z2576 49),(R Z7012 u95 95),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z261,Z3773,Z261,Z261⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R Z5049 u62 62) u126 126),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2085,(R (R Z6261 u16 16) u95 95),Z2085,Z2085⟩,⟨(R Z2782 u126 126),(R (R Z7372 u16 16) u95 95),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z384,Z4100,Z384,Z384⟩,⟨(R u84 Z1456 84),Z5272,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u43 Z2244 43),(R Z6486 u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u113 Z2924 113),(R Z7674 u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z602,Z4604,Z602,Z602⟩,⟨Z1775,Z5768,Z1775,Z1775⟩,⟨Z2435,Z6863,Z2435,Z2435⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3619,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1017 84),(R Z4895 u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1996,Z6042,Z1996,Z1996⟩,⟨Z2626,(R Z7111 u88 88),Z2626,Z2626⟩⟩,⟨⟨(R Z295 u78 78),Z3829,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1217,(R (R Z5099 u78 78) u124 124),Z1217,Z1217⟩,⟨Z2101,Z6300,Z2101,Z2101⟩,⟨Z2816,Z7420,Z2816,Z2816⟩⟩,⟨⟨(R u65 Z437 65),(R Z4170 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 Z1521 30),(R (R Z5312 u62 62) u126 126),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u45 Z2298 45),(R (R Z6628 u64 64) u95 95),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u43 (R u27 Z3009 27) 43),(R Z7797 u95 95),(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4700 u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u107 Z1828 107),Z5792,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2485,(R Z6919 u16 16),Z2485,Z2485⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3437,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z775 u95 95),Z4750,(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1879,(R Z5840 u124 124),Z1879,Z1879⟩,⟨(R u113 Z2517 113),Z6953,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z178,Z3684,Z178,Z178⟩,⟨(R u87 Z1071 87),(R (R Z4935 u62 62) u126 126),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2053,(R Z6124 u88 88),Z2053,Z2053⟩,⟨(R u49 Z2694 49),Z7280,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u87 Z334 87),Z3881,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u90 Z1349 90),(R (R (R Z5170 u62 62) u78 78) u126 126),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2206,(R Z6404 u88 88),Z2206,Z2206⟩,⟨Z2847,(R Z7567 u88 88),Z2847,Z2847⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4363 u62 62) u126 126),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u30 Z1636 30),(R (R Z5504 u62 62) u126 126),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u109 Z2321 109),(R Z6730 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3495,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z828,Z4802,Z828,Z828⟩,⟨(R u109 Z1930 109),(R (R Z5864 u62 62) u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2549 113),(R Z6977 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3756,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1108,Z5023,Z1108,Z1108⟩,⟨Z2069,(R Z6204 u95 95),Z2069,Z2069⟩,⟨(R Z2756 u62 62),(R (R Z7333 u16 16) u88 88),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z363,(R Z4040 u124 124),Z363,Z363⟩,⟨(R u27 Z1384 27),Z5218,(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u107 Z2232 107),Z6444,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2877,(R (R Z7635 u88 88) u95 95),Z2877,Z2877⟩⟩,⟨⟨(R u107 Z556 107),Z4566,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1742,(R Z5747 u124 124),Z1742,Z1742⟩,⟨(R u109 Z2357 109),Z6800,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3298⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3559,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 (R u84 Z920 84) 90),(R (R Z4866 u62 62) u126 126),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1982,(R Z6000 u95 95),Z1982,Z1982⟩,⟨(R u49 Z2587 49),Z7023,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z268,Z3795,Z268,Z268⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R (R Z5054 u62 62) u124 124) u126 126),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2089,(R Z6272 u16 16),Z2089,Z2089⟩,⟨(R Z2786 u126 126),(R (R Z7382 u16 16) u64 64),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z394,(R (R Z4113 u62 62) u126 126),Z394,Z394⟩,⟨(R u30 Z1471 30),(R (R Z5290 u62 62) u126 126),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u43 Z2248 43),Z6508,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2942,(R Z7679 u88 88),Z2942,Z2942⟩⟩,⟨⟨Z612,Z4624,Z612,Z612⟩,⟨Z1780,Z5774,Z1780,Z1780⟩,⟨(R (R Z2459 u16 16) u64 64),Z6872,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3324⟩⟩,⟨⟨⟨Z148,Z3639,Z148,Z148⟩,⟨(R u84 Z1024 84),(R Z4902 u124 124),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z2018,Z6052,Z2018,Z2018⟩,⟨Z2645,Z7131,Z2645,Z2645⟩⟩,⟨⟨(R Z299 u78 78),Z3843,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R Z1224 u20 20) u23 23),(R (R Z5145 u78 78) u124 124),(R (R Z1224 u20 20) u23 23),(R (R Z1224 u20 20) u23 23)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6320 u95 95),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u87 Z2820 87),(R Z7427 u88 88),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z455,(R Z4188 u78 78),Z455,Z455⟩,⟨(R (R u30 (R Z1541 u26 26) 30) u62 62),(R (R Z5462 u62 62) u126 126),(R (R u30 (R Z1541 u26 26) 30) u62 62),(R (R u30 (R Z1541 u26 26) 30) u62 62)⟩,⟨(R u45 Z2302 45),Z6653,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R Z3047 u91 91) u124 124),(R (R Z7814 u64 64) u95 95),(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4713 u62 62) u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1840,Z5802,Z1840,Z1840⟩,⟨(R u49 Z2492 49),(R Z6925 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3401,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z724,(R (R (R Z4723 u62 62) u124 124) u126 126),Z724,Z724⟩,⟨Z1850,(R (R Z5812 u62 62) u126 126),Z1850,Z1850⟩,⟨(R u113 Z2506 113),(R (R Z6931 u16 16) u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z162 u20 20),Z3654,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1035 84),(R Z4911 u78 78),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z2035,Z6076,Z2035,Z2035⟩,⟨(R u84 Z2661 84),(R (R Z7180 u16 16) u95 95),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z307,Z3858,Z307,Z307⟩,⟨(R u90 Z1287 90),(R Z5151 u78 78),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2155,Z6340,Z2155,Z2155⟩,⟨(R u87 Z2828 87),(R Z7432 u88 88),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z470,Z4232,Z470,Z470⟩,⟨(R u27 Z1578 27),(R (R Z5479 u62 62) u126 126),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u45 Z2309 45),Z6680,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3074 u64 64),(R Z7841 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3458,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z811,(R Z4759 u78 78),Z811,Z811⟩,⟨Z1887,(R (R Z5848 u62 62) u126 126),Z1887,Z1887⟩,⟨Z2522,(R Z6963 u95 95),Z2522,Z2522⟩⟩,⟨⟨(R u84 Z184 84),Z3710,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u87 Z1083 87),Z4965,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2058,Z6152,Z2058,Z2058⟩,⟨(R u113 Z2714 113),(R Z7300 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3886,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5182 u78 78),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2217 43),(R Z6420 u95 95),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2859,(R Z7573 u88 88),Z2859,Z2859⟩⟩,⟨⟨Z512,Z4514,Z512,Z512⟩,⟨(R (R Z1674 u94 94) u95 95),Z5716,(R (R Z1674 u94 94) u95 95),(R (R Z1674 u94 94) u95 95)⟩,⟨(R u109 Z2326 109),Z6758,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3505,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4809,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1956,(R (R (R Z5872 u62 62) u124 124) u126 126),Z1956,Z1956⟩,⟨(R u113 Z2554 113),Z6988,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3762,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u30 Z1113 30),Z5041,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2078,(R Z6236 u16 16),Z2078,Z2078⟩,⟨Z2764,(R (R (R Z7342 u16 16) u64 64) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R Z375 u16 16),(R Z4052 u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u27 Z1420 27),Z5262,(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u107 Z2237 107),(R Z6466 u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z2889 u88 88),(R (R Z7661 u88 88) u95 95),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4582 u62 62) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1756,Z5754,Z1756,Z1756⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6825 u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3601,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u90 Z927 90),Z4878,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1989,Z6020,Z1989,Z1989⟩,⟨(R u113 Z2603 113),Z7032,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z277,Z3813,Z277,Z277⟩,⟨(R (R (R u87 Z1195 87) u88 88) u95 95),(R Z5067 u78 78),(R (R (R u87 Z1195 87) u88 88) u95 95),(R (R (R u87 Z1195 87) u88 88) u95 95)⟩,⟨Z2094,(R Z6286 u16 16),Z2094,Z2094⟩,⟨Z2801,(R (R Z7394 u16 16) u64 64),Z2801,Z2801⟩⟩,⟨⟨(R Z403 u88 88),(R Z4124 u78 78),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1510,(R Z5300 u124 124),Z1510,Z1510⟩,⟨(R u107 Z2269 107),(R Z6568 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R Z2971 u26 26) u62 62),(R (R Z7686 u64 64) u88 88),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨Z617,(R (R Z4667 u62 62) u126 126),Z617,Z617⟩,⟨(R u43 Z1792 43),(R (R Z5781 u62 62) u126 126),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2477,(R Z6900 u64 64),Z2477,Z2477⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3415,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z749 u16 16),(R (R Z4730 u62 62) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1859,Z5819,Z1859,Z1859⟩,⟨(R u113 Z2510 113),Z6940,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3674,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u84 Z1039 84),(R (R Z4918 u78 78) u124 124),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z2046,Z6096,Z2046,Z2046⟩,⟨(R u84 Z2670 84),(R Z7185 u16 16),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R Z324 u23 23),Z3862,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R u90 Z1336 90),(R Z5159 u78 78),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2178,Z6352,Z2178,Z2178⟩,⟨(R u87 Z2833 87),(R Z7464 u95 95),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4248 u62 62) u126 126),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u27 Z1585 27),(R (R Z5492 u62 62) u126 126),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u109 Z2313 109),(R Z6700 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3105⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3464,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z821,(R (R Z4765 u78 78) u124 124),Z821,Z821⟩,⟨(R u45 Z1892 45),(R (R Z5855 u62 62) u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2526 49),Z6969,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z189,Z3719,Z189,Z189⟩,⟨(R u30 Z1097 30),(R (R Z5010 u62 62) u126 126),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z2062,(R Z6170 u16 16),Z2062,Z2062⟩,⟨(R u113 Z2725 113),(R Z7305 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z348,Z3984,Z348,Z348⟩,⟨(R u27 Z1365 27),(R (R (R (R Z5190 u62 62) u78 78) u124 124) u126 126),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u43 Z2224 43),Z6428,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2866 u64 64),(R (R Z7577 u64 64) u88 88),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),(R (R Z4546 u62 62) u126 126),(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨Z1678,Z5733,Z1678,Z1678⟩,⟨(R u45 Z2330 45),(R (R Z6778 u16 16) u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3238⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3521,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4854,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1967,Z5960,Z1967,Z1967⟩,⟨(R u113 Z2558 113),Z6997,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z244,Z3767,Z244,Z244⟩,⟨Z1128,(R (R Z5045 u62 62) u126 126),Z1128,Z1128⟩,⟨Z2082,(R (R Z6248 u16 16) u88 88),Z2082,Z2082⟩,⟨Z2776,(R (R Z7361 u16 16) u64 64),Z2776,Z2776⟩⟩,⟨⟨Z380,Z4084,Z380,Z380⟩,⟨(R u90 (R u84 Z1450 84) 90),Z5269,(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u107 Z2241 107),(R Z6478 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2893,(R Z7669 u88 88),Z2893,Z2893⟩⟩,⟨⟨(R Z591 u16 16),Z4592,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1771,(R Z5765 u124 124),Z1771,Z1771⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6856 u95 95),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3615,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 (R u84 Z968 84) 87),(R (R Z4887 u62 62) u126 126),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨Z1993,(R Z6037 u16 16),Z1993,Z1993⟩,⟨(R u113 Z2614 113),(R (R Z7067 u16 16) u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z289,Z3821,Z289,Z289⟩,⟨(R (R (R u87 Z1199 87) u88 88) u95 95),(R Z5072 u78 78),(R (R (R u87 Z1199 87) u88 88) u95 95),(R (R (R u87 Z1199 87) u88 88) u95 95)⟩,⟨Z2098,(R (R Z6292 u16 16) u64 64),Z2098,Z2098⟩,⟨(R Z2811 u23 23),Z7417,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4156 u78 78),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1516 u94 94) u95 95),(R (R Z5308 u62 62) u126 126),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u107 Z2275 107),(R Z6612 u95 95),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7744 u95 95),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4688 u62 62) u126 126),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u107 Z1815 107),(R (R Z5788 u62 62) u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2482,(R Z6905 u88 88),Z2482,Z2482⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3433,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z772,Z4743,Z772,Z772⟩,⟨Z1875,(R (R (R Z5835 u62 62) u124 124) u126 126),Z1875,Z1875⟩,⟨(R u113 Z2514 113),(R Z6945 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3680,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z1064 u23 23),Z4927,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2050,Z6112,Z2050,Z2050⟩,⟨(R u49 Z2682 49),(R (R Z7271 u64 64) u95 95),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z331,Z3868,Z331,Z331⟩,⟨(R u90 Z1343 90),(R Z5167 u78 78),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2203,Z6388,Z2203,Z2203⟩,⟨Z2843,(R Z7508 u88 88),Z2843,Z2843⟩⟩,⟨⟨(R u90 Z488 90),Z4352,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u30 Z1626 30),(R (R Z5501 u62 62) u126 126),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u109 Z2317 109),Z6718,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3489,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z825 u78 78),Z4773,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u109 Z1918 109),(R (R (R Z5860 u62 62) u124 124) u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2530 49),(R (R Z6974 u88 88) u95 95),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3735,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u30 Z1104 30),Z5016,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z2066,Z6184,Z2066,Z2066⟩,⟨Z2738,(R Z7321 u16 16),Z2738,Z2738⟩⟩,⟨⟨Z357,Z4016,Z357,Z357⟩,⟨(R u27 Z1381 27),Z5215,(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u107 Z2228 107),Z6438,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2871,(R Z7608 u95 95),Z2871,Z2871⟩⟩,⟨⟨(R u107 Z545 107),Z4556,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5741 u62 62) u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 Z2336 45),Z6787,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3261 u95 95)⟩⟩,⟨⟨⟨Z87,Z3553,Z87,Z87⟩,⟨(R Z906 u20 20),Z4859,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1975,Z5980,Z1975,Z1975⟩,⟨(R u49 Z2577 49),Z7018,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z262,Z3774,Z262,Z262⟩,⟨(R (R Z1143 u88 88) u94 94),Z5050,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2086,(R (R Z6264 u16 16) u95 95),Z2086,Z2086⟩,⟨Z2783,(R (R Z7375 u16 16) u95 95),Z2783,Z2783⟩⟩,⟨⟨Z388,Z4104,Z388,Z388⟩,⟨Z1466,(R (R Z5275 u62 62) u126 126),Z1466,Z1466⟩,⟨(R u43 Z2245 43),(R Z6488 u88 88),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u113 Z2928 113),(R Z7675 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z603,Z4608,Z603,Z603⟩,⟨Z1776,Z5770,Z1776,Z1776⟩,⟨(R Z2456 u64 64),Z6869,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3321⟩⟩,⟨⟨⟨Z139,Z3620,Z139,Z139⟩,⟨(R u84 Z1018 84),(R (R Z4896 u62 62) u126 126),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2006,Z6044,Z2006,Z2006⟩,⟨Z2628,(R Z7112 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z296,Z3830,Z296,Z296⟩,⟨Z1221,(R (R (R Z5100 u62 62) u78 78) u126 126),Z1221,Z1221⟩,⟨Z2102,(R Z6302 u88 88),Z2102,Z2102⟩,⟨(R u87 Z2817 87),(R Z7422 u64 64),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4172 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u30 Z1522 30),Z5458,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u45 Z2299 45),Z6629,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R Z7798 u95 95),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4701 u62 62) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u107 Z1830 107),Z5797,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2486,(R (R Z6920 u16 16) u88 88),Z2486,Z2486⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3439,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z776 u95 95),(R Z4751 u78 78),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1882,(R (R Z5841 u62 62) u126 126),Z1882,Z1882⟩,⟨(R u113 Z2518 113),Z6955,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3688,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u87 Z1072 87),Z4955,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2054,Z6132,Z2054,Z2054⟩,⟨(R u49 Z2699 49),(R Z7291 u64 64),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z335,Z3882,Z335,Z335⟩,⟨(R u90 Z1353 90),(R Z5171 u78 78),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2212 43),Z6406,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2850,(R Z7568 u88 88),Z2850,Z2850⟩⟩,⟨⟨Z500,(R (R Z4364 u62 62) u126 126),Z500,Z500⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R (R Z5506 u62 62) u124 124) u126 126),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2322 109),Z6733,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3496,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z829 u78 78),Z4804,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u109 Z1931 109),(R (R (R Z5866 u62 62) u124 124) u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2550 113),(R Z6978 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3758,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u30 Z1109 30),(R (R Z5027 u62 62) u126 126),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z2074,Z6208,Z2074,Z2074⟩,⟨Z2757,(R (R (R Z7335 u16 16) u88 88) u95 95),Z2757,Z2757⟩⟩,⟨⟨Z365,(R (R Z4041 u62 62) u126 126),Z365,Z365⟩,⟨(R u27 Z1385 27),(R Z5219 u124 124),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u107 Z2233 107),(R Z6446 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2878,(R Z7639 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R Z559 u91 91),Z4567,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1743,(R (R Z5748 u62 62) u126 126),Z1743,Z1743⟩,⟨(R u109 Z2360 109),(R Z6806 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3299⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3572,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z921 84),Z4868,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1983,Z6006,Z1983,Z1983⟩,⟨(R u49 Z2588 49),Z7024,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z270,Z3799,Z270,Z270⟩,⟨(R u87 Z1186 87),(R Z5055 u124 124),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2090,(R Z6273 u16 16),Z2090,Z2090⟩,⟨Z2787,(R Z7383 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z397,(R (R Z4114 u62 62) u126 126),Z397,Z397⟩,⟨(R u30 Z1472 30),(R (R Z5296 u62 62) u126 126),(R u30 Z1472 30),(R u30 Z1472 30)⟩,⟨(R u43 Z2249 43),(R Z6540 u95 95),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2946,(R (R Z7681 u64 64) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z613,Z4628,Z613,Z613⟩,⟨Z1781,Z5775,Z1781,Z1781⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6873 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3325⟩⟩,⟨⟨⟨Z152,Z3641,Z152,Z152⟩,⟨(R u84 Z1025 84),(R (R Z4903 u62 62) u126 126),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z2020,(R Z6054 u88 88),Z2020,Z2020⟩,⟨(R Z2650 u20 20),(R Z7146 u95 95),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z300,Z3847,Z300,Z300⟩,⟨(R Z1227 u20 20),(R (R (R Z5146 u62 62) u78 78) u126 126),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6328,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2821,(R Z7428 u88 88),Z2821,Z2821⟩⟩,⟨⟨Z459,Z4216,Z459,Z459⟩,⟨(R (R u30 (R Z1544 u26 26) 30) u62 62),Z5463,(R (R u30 (R Z1544 u26 26) 30) u62 62),(R (R u30 (R Z1544 u26 26) 30) u62 62)⟩,⟨(R u45 Z2305 45),Z6660,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3056,Z7833,Z3056,Z3056⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4714 u62 62) u126 126),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1841,(R Z5804 u124 124),Z1841,Z1841⟩,⟨(R u49 Z2495 49),(R Z6926 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3405,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z746 u16 16),(R (R (R Z4724 u62 62) u124 124) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1853,(R (R (R Z5814 u62 62) u124 124) u126 126),Z1853,Z1853⟩,⟨(R u113 Z2507 113),Z6933,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3656,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u84 Z1036 84) u88 88),(R Z4913 u78 78),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z2038,Z6077,Z2038,Z2038⟩,⟨(R u84 Z2664 84),(R Z7181 u16 16),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z309,Z3859,Z309,Z309⟩,⟨(R u90 Z1290 90),(R Z5153 u78 78),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2175,(R Z6346 u64 64),Z2175,Z2175⟩,⟨Z2830,(R (R Z7433 u64 64) u88 88),Z2830,Z2830⟩⟩,⟨⟨Z472,(R (R Z4245 u62 62) u126 126),Z472,Z472⟩,⟨(R u27 Z1579 27),(R (R Z5486 u62 62) u126 126),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u45 Z2310 45),Z6684,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3075 u64 64),Z7843,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3460,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z812,(R Z4760 u78 78),Z812,Z812⟩,⟨Z1888,(R (R (R Z5850 u62 62) u124 124) u126 126),Z1888,Z1888⟩,⟨(R u49 Z2523 49),Z6964,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z185,Z3712,Z185,Z185⟩,⟨Z1093,Z5006,Z1093,Z1093⟩,⟨Z2059,Z6156,Z2059,Z2059⟩,⟨(R u113 Z2718 113),(R Z7301 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3898,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R Z5184 u78 78) u124 124),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u43 Z2218 43),Z6422,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2861 u64 64),(R Z7574 u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u43 Z519 43),Z4530,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R (R Z1675 u88 88) u94 94) u95 95),Z5719,(R (R (R Z1675 u88 88) u94 94) u95 95),(R (R (R Z1675 u88 88) u94 94) u95 95)⟩,⟨(R u109 Z2327 109),(R (R Z6771 u16 16) u95 95),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3506,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4810 u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1962,Z5894,Z1962,Z1962⟩,⟨(R u113 Z2555 113),(R Z6993 u95 95),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3763,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1114,Z5042,Z1114,Z1114⟩,⟨Z2079,(R Z6242 u16 16),Z2079,Z2079⟩,⟨Z2770,(R (R Z7345 u16 16) u95 95),Z2770,Z2770⟩⟩,⟨⟨(R Z377 u16 16),Z4056,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u27 Z1423 27),(R (R Z5266 u62 62) u126 126),(R u27 Z1423 27),(R u27 Z1423 27)⟩,⟨(R u107 Z2238 107),(R Z6468 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2890 u88 88),(R (R Z7663 u88 88) u95 95),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4583 u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1768,Z5755,Z1768,Z1768⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6828 u64 64) u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3602,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u90 Z929 90),Z4879,(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1990,Z6024,Z1990,Z1990⟩,⟨(R u113 Z2604 113),(R Z7033 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z283,Z3814,Z283,Z283⟩,⟨(R (R (R u87 Z1196 87) u88 88) u95 95),(R Z5068 u78 78),(R (R (R u87 Z1196 87) u88 88) u95 95),(R (R (R u87 Z1196 87) u88 88) u95 95)⟩,⟨Z2095,(R Z6288 u16 16),Z2095,Z2095⟩,⟨Z2804,(R (R Z7397 u16 16) u64 64),Z2804,Z2804⟩⟩,⟨⟨(R Z404 u88 88),(R Z4146 u78 78),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R (R Z1513 u94 94) u95 95),(R (R Z5301 u62 62) u126 126),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R u107 Z2270 107),(R Z6604 u95 95),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R Z2972 u26 26) u62 62),(R (R Z7687 u64 64) u88 88),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨Z618,(R (R Z4668 u62 62) u126 126),Z618,Z618⟩,⟨(R u43 Z1793 43),Z5782,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2479,(R Z6901 u16 16),Z2479,Z2479⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3417,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z750,(R (R Z4731 u62 62) u126 126),Z750,Z750⟩,⟨Z1862,(R (R Z5826 u62 62) u126 126),Z1862,Z1862⟩,⟨(R u113 Z2511 113),Z6941,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z172,Z3675,Z172,Z172⟩,⟨(R (R u84 Z1040 84) u88 88),(R (R (R Z4919 u62 62) u78 78) u126 126),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z2047,(R Z6100 u64 64),Z2047,Z2047⟩,⟨(R u84 Z2673 84),(R Z7215 u88 88),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z328,Z3863,Z328,Z328⟩,⟨(R u90 Z1337 90),(R (R (R Z5163 u62 62) u78 78) u126 126),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2200,(R Z6356 u88 88),Z2200,Z2200⟩,⟨Z2834,(R (R Z7467 u64 64) u95 95),Z2834,Z2834⟩⟩,⟨⟨(R Z483 u26 26),Z4251,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1588,Z5493,Z1588,Z1588⟩,⟨(R u109 Z2314 109),(R Z6708 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u45 Z3117 45)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3465,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z822,(R (R (R Z4766 u62 62) u78 78) u126 126),Z822,Z822⟩,⟨(R u45 Z1898 45),(R Z5857 u124 124),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2527 49),(R Z6970 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z194,Z3722,Z194,Z194⟩,⟨Z1098,Z5013,Z1098,Z1098⟩,⟨Z2063,(R Z6172 u16 16),Z2063,Z2063⟩,⟨(R u113 Z2726 113),(R (R Z7306 u16 16) u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z353,Z3992,Z353,Z353⟩,⟨(R u27 Z1366 27),(R (R Z5191 u78 78) u124 124),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u43 Z2225 43),Z6430,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2867,Z7591,Z2867,Z2867⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R Z4547 u62 62) u126 126),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5736 u62 62) u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 Z2331 45),Z6780,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3242⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3545,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z883,(R Z4856 u124 124),Z883,Z883⟩,⟨Z1968,Z5964,Z1968,Z1968⟩,⟨Z2574,(R Z7000 u64 64),Z2574,Z2574⟩⟩,⟨⟨Z247,Z3769,Z247,Z247⟩,⟨Z1131,Z5046,Z1131,Z1131⟩,⟨Z2083,(R Z6253 u16 16),Z2083,Z2083⟩,⟨Z2779,(R (R Z7370 u16 16) u95 95),Z2779,Z2779⟩⟩,⟨⟨Z381,Z4088,Z381,Z381⟩,⟨(R u90 Z1451 90),Z5270,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨Z2242,(R Z6480 u88 88),Z2242,Z2242⟩,⟨(R u49 Z2902 49),(R (R Z7672 u64 64) u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z593,Z4596,Z593,Z593⟩,⟨Z1772,(R (R Z5766 u62 62) u126 126),Z1772,Z1772⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6857 u95 95),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 (R u84 Z969 84) 87),(R (R Z4892 u62 62) u126 126),(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z1994,(R Z6038 u16 16),Z1994,Z1994⟩,⟨(R u113 Z2616 113),(R Z7070 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z292,Z3823,Z292,Z292⟩,⟨Z1215,(R Z5097 u78 78),Z1215,Z1215⟩,⟨Z2099,Z6296,Z2099,Z2099⟩,⟨(R Z2812 u23 23),Z7418,(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z429,(R Z4166 u78 78),Z429,Z429⟩,⟨(R Z1517 u94 94),Z5309,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2277 107),(R Z6616 u95 95),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2999,(R (R Z7747 u64 64) u95 95),Z2999,Z2999⟩⟩,⟨⟨(R u45 Z633 45),Z4692,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u107 Z1819 107),Z5789,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2483,Z6913,Z2483,Z2483⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3434,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z773 u95 95),(R Z4748 u124 124),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1876,(R (R Z5837 u62 62) u126 126),Z1876,Z1876⟩,⟨(R u113 Z2515 113),(R Z6947 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z176,Z3682,Z176,Z176⟩,⟨(R Z1065 u23 23),Z4931,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2051,Z6118,Z2051,Z2051⟩,⟨(R u49 Z2688 49),Z7272,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u87 Z332 87),Z3875,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u90 Z1347 90),(R Z5168 u78 78),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2204,Z6392,Z2204,Z2204⟩,⟨Z2844,(R (R Z7511 u64 64) u88 88),Z2844,Z2844⟩⟩,⟨⟨Z489,(R (R Z4361 u62 62) u126 126),Z489,Z489⟩,⟨(R u30 Z1627 30),Z5502,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u109 Z2319 109),(R Z6719 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3491,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z826 u78 78),(R (R Z4782 u62 62) u126 126),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u109 Z1924 109),(R Z5861 u124 124),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2531 49),(R Z6975 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3737,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u30 Z1106 30),(R Z5018 u124 124),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z2067,(R Z6186 u88 88),Z2067,Z2067⟩,⟨Z2746,(R (R Z7324 u16 16) u95 95),Z2746,Z2746⟩⟩,⟨⟨Z359,Z4020,Z359,Z359⟩,⟨(R u27 Z1382 27),Z5216,(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u107 Z2229 107),Z6440,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2872,Z7623,Z2872,Z2872⟩⟩,⟨⟨(R u107 Z547 107),Z4560,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5744 u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 Z2338 45),Z6789,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R Z3262 u95 95)⟩⟩,⟨⟨⟨Z88,Z3555,Z88,Z88⟩,⟨(R (R Z907 u20 20) u26 26),Z4860,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1979,(R Z5984 u88 88),Z1979,Z1979⟩,⟨(R u49 Z2578 49),(R Z7021 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z263,Z3793,Z263,Z263⟩,⟨(R Z1144 u88 88),(R Z5051 u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2087,(R Z6266 u16 16),Z2087,Z2087⟩,⟨(R Z2784 u126 126),(R (R (R Z7376 u16 16) u64 64) u95 95),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z390,Z4108,Z390,Z390⟩,⟨(R u30 Z1467 30),Z5276,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u43 Z2246 43),(R (R Z6490 u64 64) u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u113 Z2934 113),(R (R Z7677 u64 64) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z608,(R (R Z4616 u62 62) u126 126),Z608,Z608⟩,⟨Z1778,(R (R Z5772 u62 62) u126 126),Z1778,Z1778⟩,⟨(R Z2457 u16 16),Z6870,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3322⟩⟩,⟨⟨⟨Z141,Z3633,Z141,Z141⟩,⟨(R u84 Z1019 84),(R (R Z4899 u62 62) u126 126),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2015,Z6048,Z2015,Z2015⟩,⟨Z2636,Z7122,Z2636,Z2636⟩⟩,⟨⟨(R Z297 u78 78),Z3831,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R Z1222 u20 20) u23 23),(R Z5101 u78 78),(R (R Z1222 u20 20) u23 23),(R (R Z1222 u20 20) u23 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6304 u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2818,(R Z7424 u88 88),Z2818,Z2818⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4182 u62 62) u78 78) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u30 Z1527 30),Z5460,(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u45 Z2300 45),Z6640,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3037 107),(R Z7803 u95 95),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4702 u62 62) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1833,Z5798,Z1833,Z1833⟩,⟨(R u49 Z2490 49),(R Z6922 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3451,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z808,(R Z4753 u78 78),Z808,Z808⟩,⟨Z1884,Z5842,Z1884,Z1884⟩,⟨(R u113 Z2519 113),(R Z6959 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z180,Z3694,Z180,Z180⟩,⟨Z1076,Z4961,Z1076,Z1076⟩,⟨Z2055,(R Z6140 u95 95),Z2055,Z2055⟩,⟨(R u113 Z2708 113),(R Z7294 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3883,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R u90 Z1354 90) u94 94),(R (R (R Z5176 u62 62) u78 78) u126 126),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u43 Z2213 43),Z6410,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2852,(R (R Z7570 u88 88) u95 95),Z2852,Z2852⟩⟩,⟨⟨(R u90 Z501 90),Z4365,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1670,(R Z5507 u124 124),Z1670,Z1670⟩,⟨(R u109 Z2323 109),(R Z6736 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3153 u126 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3498,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4805,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1939,(R (R Z5868 u62 62) u126 126),Z1939,Z1939⟩,⟨(R u113 Z2551 113),(R Z6979 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3759,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u30 Z1110 30),(R (R Z5034 u62 62) u126 126),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z2075,Z6216,Z2075,Z2075⟩,⟨(R Z2759 u62 62),(R (R Z7337 u16 16) u88 88),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z366,(R (R Z4042 u62 62) u126 126),Z366,Z366⟩,⟨(R u27 Z1386 27),(R (R Z5220 u62 62) u126 126),(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u107 Z2234 107),(R Z6452 u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2880,(R Z7646 u88 88),Z2880,Z2880⟩⟩,⟨⟨Z565,Z4572,Z565,Z565⟩,⟨Z1744,(R (R (R Z5750 u62 62) u124 124) u126 126),Z1744,Z1744⟩,⟨(R (R Z2381 u78 78) u126 126),Z6812,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,Z3300⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3575,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u90 (R u84 Z923 84) 90),Z4871,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1985,Z6008,Z1985,Z1985⟩,⟨(R u49 Z2590 49),(R Z7026 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z272,Z3800,Z272,Z272⟩,⟨(R u87 Z1187 87),(R (R Z5056 u62 62) u126 126),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2091,(R Z6276 u16 16),Z2091,Z2091⟩,⟨Z2790,(R Z7386 u16 16),Z2790,Z2790⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4115 u62 62) u126 126),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u30 Z1473 30),Z5297,(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u43 Z2250 43),Z6545,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2949,(R Z7682 u88 88),Z2949,Z2949⟩⟩,⟨⟨Z614,Z4636,Z614,Z614⟩,⟨Z1782,(R Z5776 u124 124),Z1782,Z1782⟩,⟨Z2474,(R Z6885 u16 16),Z2474,Z2474⟩,Z3326⟩⟩,⟨⟨⟨Z154,Z3651,Z154,Z154⟩,⟨(R u84 Z1029 84),(R Z4904 u78 78),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z2021,(R Z6056 u88 88),Z2021,Z2021⟩,⟨(R Z2651 u20 20),(R (R Z7151 u64 64) u95 95),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z302,Z3848,Z302,Z302⟩,⟨Z1254,(R Z5148 u78 78),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6332,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u87 Z2822 87),(R Z7429 u88 88),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z460,Z4220,Z460,Z460⟩,⟨(R u27 Z1573 27),(R (R Z5471 u62 62) u126 126),(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u45 Z2306 45),Z6664,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3061,Z7834,Z3061,Z3061⟩⟩,⟨⟨(R u30 Z688 30),(R (R Z4716 u62 62) u126 126),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1843,(R (R Z5805 u62 62) u126 126),Z1843,Z1843⟩,⟨(R u49 Z2496 49),(R Z6928 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3410,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z747 u16 16),(R Z4728 u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1856,(R (R Z5816 u62 62) u126 126),Z1856,Z1856⟩,⟨(R u113 Z2508 113),(R Z6934 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3671,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R u84 Z1037 84) u88 88),(R Z4915 u78 78),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z2043,Z6084,Z2043,Z2043⟩,⟨Z2666,(R Z7182 u16 16),Z2666,Z2666⟩⟩,⟨⟨Z315,Z3860,Z315,Z315⟩,⟨(R Z1306 u91 91),(R (R (R Z5155 u62 62) u78 78) u126 126),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2176,(R Z6348 u64 64),Z2176,Z2176⟩,⟨(R u87 Z2831 87),(R Z7445 u95 95),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z474,(R (R Z4246 u62 62) u126 126),Z474,Z474⟩,⟨Z1582,Z5487,Z1582,Z1582⟩,⟨(R u45 Z2311 45),Z6692,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3077 u64 64),(R Z7847 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3462,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z813,(R Z4763 u78 78),Z813,Z813⟩,⟨Z1889,(R (R Z5852 u62 62) u126 126),Z1889,Z1889⟩,⟨(R u49 Z2524 49),Z6966,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3715,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1095,Z5007,Z1095,Z1095⟩,⟨Z2060,Z6160,Z2060,Z2060⟩,⟨(R u113 Z2719 113),(R Z7302 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3976,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u27 Z1361 27),(R (R (R Z5185 u62 62) u78 78) u126 126),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u43 Z2222 43),Z6424,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2864 u64 64),(R Z7575 u88 88),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u43 Z521 43),Z4532,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R Z1676 u88 88) u95 95),(R (R Z5723 u62 62) u126 126),(R (R Z1676 u88 88) u95 95),(R (R Z1676 u88 88) u95 95)⟩,⟨(R u109 Z2328 109),(R Z6772 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3517,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4811 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1964,Z5903,Z1964,Z1964⟩,⟨(R u113 Z2556 113),Z6994,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3764,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u30 Z1115 30),Z5043,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z2080,(R Z6244 u16 16),Z2080,Z2080⟩,⟨Z2772,(R (R Z7354 u16 16) u95 95),Z2772,Z2772⟩⟩,⟨⟨(R Z378 u16 16),Z4064,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1432,Z5267,Z1432,Z1432⟩,⟨(R u107 Z2239 107),(R Z6472 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2891 u88 88),(R (R (R Z7666 u64 64) u88 88) u95 95),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z589,(R (R Z4584 u62 62) u126 126),Z589,Z589⟩,⟨Z1769,Z5757,Z1769,Z1769⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6833,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3314 u126 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z936,(R Z4880 u124 124),Z936,Z936⟩,⟨Z1991,Z6032,Z1991,Z1991⟩,⟨(R u113 Z2605 113),(R Z7052 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z285,Z3817,Z285,Z285⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R Z5070 u78 78) u124 124),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2096,(R (R Z6289 u16 16) u64 64),Z2096,Z2096⟩,⟨(R Z2809 u23 23),(R Z7411 u88 88),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4152 u78 78),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R (R Z1514 u94 94) u95 95),Z5302,(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨(R u107 Z2272 107),(R Z6605 u95 95),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u90 Z2982 90),Z7693,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u45 Z622 45),Z4678,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u43 Z1802 43),(R (R Z5784 u62 62) u126 126),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2480,Z6902,Z2480,Z2480⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3418,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z752,(R (R Z4732 u62 62) u126 126),Z752,Z752⟩,⟨Z1863,Z5828,Z1863,Z1863⟩,⟨(R u113 Z2512 113),Z6942,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3677,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R (R u84 Z1041 84) u88 88),(R Z4920 u78 78),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z2048,Z6104,Z2048,Z2048⟩,⟨(R Z2675 u124 124),(R Z7234 u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u87 Z329 87),Z3864,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u90 Z1341 90),(R Z5164 u78 78),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2201,Z6380,Z2201,Z2201⟩,⟨Z2840,Z7475,Z2840,Z2840⟩⟩,⟨⟨(R Z484 u26 26),Z4252,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u27 Z1591 27),Z5494,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u109 Z2315 109),Z6713,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u45 Z3119 45)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3467,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z823,(R Z4767 u78 78),Z823,Z823⟩,⟨(R u45 Z1899 45),(R (R Z5858 u62 62) u126 126),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2528 49),(R Z6971 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3724,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u30 Z1100 30),Z5014,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z2064,Z6176,Z2064,Z2064⟩,⟨Z2731,(R (R Z7312 u16 16) u95 95),Z2731,Z2731⟩⟩,⟨⟨Z354,Z4010,Z354,Z354⟩,⟨(R u27 Z1367 27),(R (R (R Z5192 u62 62) u78 78) u126 126),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u107 Z2226 107),Z6432,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2868,Z7593,Z2868,Z2868⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R (R Z4548 u62 62) u126 126),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5737,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 Z2333 45),(R Z6781 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3546,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z904 u20 20) u26 26),(R (R Z4857 u62 62) u126 126),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨Z1969,Z5972,Z1969,Z1969⟩,⟨Z2575,(R Z7010 u95 95),Z2575,Z2575⟩⟩,⟨⟨Z258,Z3771,Z258,Z258⟩,⟨Z1140,(R Z5048 u124 124),Z1140,Z1140⟩,⟨Z2084,(R Z6254 u16 16),Z2084,Z2084⟩,⟨(R Z2781 u126 126),(R (R Z7371 u16 16) u95 95),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z383,Z4092,Z383,Z383⟩,⟨(R u90 (R u84 Z1453 84) 90),Z5271,(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u43 Z2243 43),(R Z6484 u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u113 Z2921 113),(R Z7673 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z596,Z4600,Z596,Z596⟩,⟨Z1774,Z5767,Z1774,Z1774⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6858 u95 95),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3618,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z972 84),Z4894,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1995,(R Z6040 u16 16),Z1995,Z1995⟩,⟨(R u113 Z2617 113),Z7076,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3826,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1216,(R Z5098 u78 78),Z1216,Z1216⟩,⟨Z2100,Z6298,Z2100,Z2100⟩,⟨Z2815,Z7419,Z2815,Z2815⟩⟩,⟨⟨(R u65 Z434 65),(R Z4168 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1518 u95 95),(R (R (R Z5310 u62 62) u124 124) u126 126),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R Z2294 u124 124),(R Z6620 u95 95),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u43 Z3005 43),Z7748,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u45 Z634 45),Z4696,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u107 Z1827 107),Z5791,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2484,(R Z6917 u16 16),Z2484,Z2484⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3436,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z774 u95 95),(R (R Z4749 u62 62) u126 126),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1878,Z5839,Z1878,Z1878⟩,⟨(R u113 Z2516 113),Z6948,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3683,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u87 Z1070 87),(R Z4934 u124 124),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2052,Z6120,Z2052,Z2052⟩,⟨(R u49 Z2693 49),Z7278,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z333,Z3880,Z333,Z333⟩,⟨(R u90 Z1348 90),(R (R Z5169 u78 78) u124 124),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2205,(R Z6402 u88 88),Z2205,Z2205⟩,⟨Z2846,Z7527,Z2846,Z2846⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z4362 u62 62) u126 126),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1630,(R Z5503 u124 124),Z1630,Z1630⟩,⟨(R u109 Z2320 109),Z6725,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3493,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z827 u78 78),Z4783,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u109 Z1925 109),(R (R Z5862 u62 62) u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2532 49),(R Z6976 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3739,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1107,(R (R Z5019 u62 62) u126 126),Z1107,Z1107⟩,⟨Z2068,(R Z6188 u88 88),Z2068,Z2068⟩,⟨Z2750,(R Z7328 u16 16),Z2750,Z2750⟩⟩,⟨⟨Z360,Z4036,Z360,Z360⟩,⟨(R u27 Z1383 27),Z5217,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u107 Z2230 107),Z6442,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2874,Z7628,Z2874,Z2874⟩⟩,⟨⟨(R u107 Z551 107),Z4565,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1731,(R (R Z5745 u62 62) u126 126),Z1731,Z1731⟩,⟨(R u109 Z2356 109),(R Z6792 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3263 u95 95)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3557,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z908 u26 26),Z4864,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1981,(R Z5997 u95 95),Z1981,Z1981⟩,⟨(R u49 Z2579 49),Z7022,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z267,Z3794,Z267,Z267⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R Z5052 u62 62) u126 126),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2088,(R Z6268 u16 16),Z2088,Z2088⟩,⟨(R Z2785 u126 126),(R Z7377 u16 16),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z392,(R Z4112 u124 124),Z392,Z392⟩,⟨(R u30 Z1468 30),(R (R Z5283 u62 62) u126 126),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u43 Z2247 43),(R (R Z6492 u64 64) u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u113 Z2937 113),(R Z7678 u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z609,Z4620,Z609,Z609⟩,⟨Z1779,Z5773,Z1779,Z1779⟩,⟨(R (R Z2458 u16 16) u64 64),Z6871,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3323⟩⟩,⟨⟨⟨Z146,Z3637,Z146,Z146⟩,⟨(R u84 Z1023 84),(R (R (R Z4901 u62 62) u124 124) u126 126),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z2017,Z6050,Z2017,Z2017⟩,⟨Z2642,(R Z7127 u64 64),Z2642,Z2642⟩⟩,⟨⟨(R Z298 u78 78),Z3842,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1223 u20 20) u23 23),(R Z5143 u78 78),(R (R Z1223 u20 20) u23 23),(R (R Z1223 u20 20) u23 23)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6312,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2819,(R (R Z7426 u88 88) u95 95),Z2819,Z2819⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4184 u62 62) u78 78) u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u30 Z1533 30),(R Z5461 u124 124),(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u45 Z2301 45),Z6648,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3042 107),(R (R Z7807 u64 64) u95 95),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4704 u62 62) u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1837,(R (R Z5800 u62 62) u126 126),Z1837,Z1837⟩,⟨(R u49 Z2491 49),(R (R Z6924 u16 16) u95 95),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3452,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z809,(R Z4757 u78 78),Z809,Z809⟩,⟨Z1885,Z5843,Z1885,Z1885⟩,⟨(R u113 Z2520 113),Z6960,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3707,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1077,(R Z4963 u124 124),Z1077,Z1077⟩,⟨Z2056,Z6145,Z2056,Z2056⟩,⟨(R u113 Z2712 113),(R (R Z7295 u16 16) u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3884,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R u90 Z1355 90) u94 94),(R (R Z5180 u78 78) u124 124),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u43 Z2214 43),Z6412,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2853,(R Z7571 u88 88),Z2853,Z2853⟩⟩,⟨⟨(R u90 Z505 90),Z4366,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R (R (R Z1672 u88 88) u94 94) u95 95),(R (R Z5508 u62 62) u126 126),(R (R (R Z1672 u88 88) u94 94) u95 95),(R (R (R Z1672 u88 88) u94 94) u95 95)⟩,⟨(R u109 Z2324 109),Z6742,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3500,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4806,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1943,(R (R (R Z5869 u62 62) u124 124) u126 126),Z1943,Z1943⟩,⟨(R u113 Z2552 113),(R Z6980 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3760,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1111,(R Z5039 u124 124),Z1111,Z1111⟩,⟨Z2076,Z6220,Z2076,Z2076⟩,⟨(R Z2760 u62 62),(R (R Z7339 u16 16) u88 88),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z369,(R (R Z4044 u62 62) u126 126),Z369,Z369⟩,⟨Z1413,Z5221,Z1413,Z1413⟩,⟨(R u107 Z2235 107),(R Z6456 u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2883,(R Z7648 u88 88),Z2883,Z2883⟩⟩,⟨⟨Z579,(R Z4580 u124 124),Z579,Z579⟩,⟨Z1754,(R Z5751 u124 124),Z1754,Z1754⟩,⟨Z2382,(R Z6822 u88 88),Z2382,Z2382⟩,Z3310⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3578,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u90 (R u84 Z924 84) 90),Z4872,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1986,Z6012,Z1986,Z1986⟩,⟨(R u49 Z2591 49),Z7027,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z273,Z3810,Z273,Z273⟩,⟨(R u87 Z1190 87),(R Z5058 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2092,(R Z6280 u16 16),Z2092,Z2092⟩,⟨Z2793,(R (R Z7387 u16 16) u64 64),Z2793,Z2793⟩⟩,⟨⟨Z401,(R (R Z4116 u62 62) u126 126),Z401,Z401⟩,⟨(R u30 Z1475 30),Z5298,(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u43 Z2251 43),Z6548,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2960,(R Z7683 u88 88),Z2960,Z2960⟩⟩,⟨⟨Z615,(R (R Z4644 u62 62) u126 126),Z615,Z615⟩,⟨Z1784,(R (R Z5777 u62 62) u126 126),Z1784,Z1784⟩,⟨Z2475,(R Z6889 u88 88),Z2475,Z2475⟩,Z3327⟩⟩,⟨⟨⟨Z156,Z3652,Z156,Z156⟩,⟨(R u84 Z1030 84),(R Z4906 u78 78),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z2022,(R Z6072 u95 95),Z2022,Z2022⟩,⟨(R Z2653 u20 20),Z7158,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z304,Z3849,Z304,Z304⟩,⟨(R Z1279 u26 26),(R Z5149 u78 78),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6334,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u87 Z2823 87),(R Z7430 u88 88),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z463,Z4224,Z463,Z463⟩,⟨Z1575,Z5474,Z1575,Z1575⟩,⟨(R u45 Z2307 45),(R Z6669 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3067,(R Z7836 u64 64),Z3067,Z3067⟩⟩,⟨⟨(R u30 Z690 30),(R (R (R Z4721 u62 62) u124 124) u126 126),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨Z1847,Z5807,Z1847,Z1847⟩,⟨(R u49 Z2499 49),(R Z6929 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3395⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35191 ok35191)
