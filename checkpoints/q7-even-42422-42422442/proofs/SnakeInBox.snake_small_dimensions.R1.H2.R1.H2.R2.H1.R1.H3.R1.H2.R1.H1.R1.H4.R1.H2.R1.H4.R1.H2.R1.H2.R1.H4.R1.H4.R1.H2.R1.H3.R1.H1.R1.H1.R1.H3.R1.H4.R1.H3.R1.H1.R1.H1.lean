import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s36461 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14093884496544902398014) (lf 1099005863165591656) (lf 57349)) (node (lf 126455045701766) (lf 9664004112) (lf 126455045701766) (lf 126455045701766)) (node (lf 1614019) (lf 1080980470345105492) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 14161510460) (lf 1925315) (lf 1925315))) (node (node (lf 900799099506311300) (lf 3227955) (lf 107763280150566) (lf 900799099506311300)) (node (lf 7449436199) (lf 98966650126366) (lf 7449436199) (lf 7449436199)) (node (lf 14832771269) (lf 122606285029384) (lf 14832771269) (lf 14832771269)) (node (lf 1925227) (lf 6789149491433807593480) (lf 1925227) (lf 1925227))) (node (node (lf 44533509398541) (lf 3285391) (lf 114361155321906) (lf 44533509398541)) (node (lf 134702859460787) (lf 138552693194836) (lf 134702859460787) (lf 134702859460787)) (node (lf 942163) (lf 116009215361044) (lf 942163) (lf 942163)) (node (lf 62129722695761) (lf 882793497424855054) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2080612379) (lf 16107724912) (lf 2080612379) (lf 2080612379)) (node (lf 1126004373065121946) (lf 927828389891735582) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1810635) (lf 1004407181648838694) (lf 1810635) (lf 1810635)) (node (lf 9298276040562678857908) (lf 127553281785876) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 1597587) (lf 3326211) (lf 7674638258362913259556) (lf 1597587)) (node (lf 57727112224777) (lf 1116971880478375952) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670170696942895236) (lf 9150512901047276126260) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 1098994321514725456) (lf 15638241477) (lf 15638241477))) (node (node (lf 7453250302387237781643) (lf 3408193) (lf 7674701312056231444522) (lf 7453250302387237781643)) (node (lf 7583703057) (lf 15033172008) (lf 7583703057) (lf 7583703057)) (node (lf 61028331806735) (lf 1062965519663857672) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727060930661) (lf 8781478916191355863048) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 114910844559503) (lf 3449251) (lf 130854232637496) (lf 114910844559503)) (node (lf 9002839869819446395028) (lf 1116979577059786780) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9002984002601856041108) (lf 1098994317488193556) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507057660081) (lf 8781442890692871716878) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10551960982613777399822) (lf 123156241842204) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16980091053) (lf 9150449838557864919070) (lf 16980091053) (lf 16980091053)) (node (lf 6510321693) (lf 14966669354) (lf 6510321693) (lf 6510321693)) (node (lf 13872496543862660726840) (lf 846768000148668454) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 10000375941) (lf 3457297) (lf 7674701308757696561188) (lf 10000375941)) (node (lf 95119232770189) (lf 1116987275252531216) (lf 95119232770189) (lf 95119232770189)) (node (lf 99135754527527676485877828) (lf 9150512907644345892928) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257863) (lf 15973638254) (lf 15638257863) (lf 15638257863))) (node (node (lf 11610988677) (lf 3440975) (lf 8707691961886615994416) (lf 11610988677)) (node (lf 1466419) (lf 109963242962996) (lf 1466419) (lf 1466419)) (node (lf 53331750412361) (lf 950362884863918092) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175177901) (lf 134149546344456) (lf 16175177901) (lf 16175177901))) (node (node (lf 3422724115) (lf 3506559) (lf 114361960628286) (lf 3422724115)) (node (lf 8120639541) (lf 864790088797028380) (lf 8120639541) (lf 8120639541)) (node (lf 2023635) (lf 127557510103144) (lf 2023635) (lf 2023635)) (node (lf 2007157) (lf 747685509006147604) (lf 2007157) (lf 2007157))) (node (node (lf 123708011454623) (lf 109964250415176) (lf 123708011454623) (lf 123708011454623)) (node (lf 8523341855) (lf 900825483422728232) (lf 8523341855) (lf 8523341855)) (node (lf 2089183) (lf 14161412144) (lf 2089183) (lf 2089183)) (node (lf 8389615723) (lf 855780696961564720) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 11208351879) (lf 3195173) (lf 8707655927592038826022) (lf 11208351879)) (node (lf 8707655931444491223180) (lf 9372062961325334003728) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8560262142083443769540) (lf 9372081009808703979598) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66527500509225) (lf 801728703729385480) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 113810124955783) (lf 3514795) (lf 9002947953457562779696) (lf 113810124955783)) (node (lf 64324987412501) (lf 113263120072776) (lf 64324987412501) (lf 64324987412501)) (node (lf 114912858284177) (lf 1004393985898496014) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203907735759) (lf 8560081960708442816524) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117110136283283) (lf 13087522846) (lf 130857453863016) (lf 117110136283283)) (node (lf 12819341483) (lf 1144027563506122780) (lf 12819341483) (lf 12819341483)) (node (lf 14564368585) (lf 1004417077119418404) (lf 14564368585) (lf 14564368585)) (node (lf 134706483601589) (lf 93468420816916) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1351717) (lf 1080973874818842696) (lf 1351717) (lf 1351717)) (node (lf 106115691421873) (lf 1117024657037197352) (lf 106115691421873) (lf 106115691421873)) (node (lf 942181) (lf 1044951124375568440) (lf 942181) (lf 942181)) (node (lf 14020088513050675347516) (lf 1044936279357980728) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 1106053) (lf 140204578824383) (lf 15973220462) (lf 1106053)) (node (lf 57727112241189) (lf 109960827043856) (lf 57727112241189) (lf 57727112241189)) (node (lf 11953940559313576148996) (lf 1144037462198173792) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315726437) (lf 1071979319612260414) (lf 7315726437) (lf 7315726437))) (node (node (lf 109960827576452) (lf 3359031) (lf 8781695105466144456742) (lf 109960827576452)) (node (lf 4228177935) (lf 116558836432926) (lf 4228177935) (lf 4228177935)) (node (lf 14832771213) (lf 1004393985495842824) (lf 14832771213) (lf 14832771213)) (node (lf 16040960235) (lf 8781397851398063046664) (lf 16040960235) (lf 16040960235))) (node (node (lf 10035389090457605750796) (lf 3482023) (lf 7010609525898806263864) (lf 10035389090457605750796)) (node (lf 103916265447589) (lf 138553498501216) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728659) (lf 950350790772703252) (lf 1728659) (lf 1728659)) (node (lf 13577312605488510992464) (lf 10738581518) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1302683) (lf 16912769148) (lf 1302683) (lf 1302683)) (node (lf 35738221977629) (lf 1144001175226744862) (lf 35738221977629) (lf 35738221977629)) (node (lf 2056415) (lf 1071972720931880998) (lf 2056415) (lf 2056415)) (node (lf 1040503) (lf 792723705108496420) (lf 1040503) (lf 1040503)))) (node (node (node (lf 2483101701) (lf 3227913) (lf 6936777502612443775012) (lf 2483101701)) (node (lf 57728185999369) (lf 9150296708473952649232) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893181639) (lf 9298167918430513791028) (lf 13893181639) (lf 13893181639)) (node (lf 15906676901) (lf 1071984268823871592) (lf 15906676901) (lf 15906676901))) (node (node (lf 9887580933094851559428) (lf 3522881) (lf 8781587021274110623786) (lf 9887580933094851559428)) (node (lf 62126769446929) (lf 17046683688) (lf 62126769446929) (lf 62126769446929)) (node (lf 100949364644900102929432590) (lf 1098994316682887176) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1639378441399517284) (lf 7231970428395444469768) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 114909770817677) (lf 3187075) (lf 7674728343549600366652) (lf 114909770817677)) (node (lf 3825623079) (lf 105557411561500) (lf 3825623079) (lf 3825623079)) (node (lf 729111) (lf 116009618112550) (lf 729111) (lf 729111)) (node (lf 8892402629997261095088) (lf 103363622961166) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 105014166282395) (lf 138551552344092) (lf 105014166282395) (lf 105014166282395)) (node (lf 139100905971885) (lf 8855392005370522796062) (lf 139100905971885) (lf 139100905971885)) (node (lf 15101305045) (lf 950362887279837232) (lf 15101305045) (lf 15101305045)) (node (lf 136905641238745) (lf 1044926383753330726) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 13221666949) (lf 3293461) (lf 8781695104366632828964) (lf 13221666949)) (node (lf 103915728511141) (lf 9297969740255699828752) (lf 103915728511141) (lf 103915728511141)) (node (lf 99135754527527676485861384) (lf 9150539929242110165056) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911015) (lf 5239505895649074839560) (lf 16040911015) (lf 16040911015))) (node (node (lf 43431850270727) (lf 3244369) (lf 7674692308155511570480) (lf 43431850270727)) (node (lf 16308920467) (lf 131953475846196) (lf 16308920467) (lf 16308920467)) (node (lf 53331750412305) (lf 1062965519932293132) (lf 53331750412305) (lf 53331750412305)) (node (lf 9298240007368016167084) (lf 7674485122781442850828) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12013707411) (lf 13087408144) (lf 127556503011396) (lf 12013707411)) (node (lf 35737953542185) (lf 1008911876090232860) (lf 35737953542185) (lf 35737953542185)) (node (lf 2023623) (lf 1728672) (lf 2023623) (lf 2023623)) (node (lf 66528306045013) (lf 846764700808478740) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 123158188531870) (lf 139651064365182) (lf 123158188531870) (lf 123158188531870)) (node (lf 17114325151) (lf 1116998268757737512) (lf 17114325151) (lf 17114325151)) (node (lf 12986944728738600517712) (lf 950363986925699122) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 16980599027) (lf 1062946279820984368) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 7305658333200028598407) (lf 3326245) (lf 97867675353126) (lf 7305658333200028598407)) (node (lf 3288686631) (lf 12080021532) (lf 3288686631) (lf 3288686631)) (node (lf 8560262142083443769480) (lf 9372026969911710318676) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905372803303) (lf 1044923083607834632) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 927828394321764490) (lf 3309923) (lf 9003056039848619868208) (lf 927828394321764490)) (node (lf 31339638464533) (lf 136352864600136) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101206729) (lf 950360685974847502) (lf 15101206729) (lf 15101206729)) (node (lf 1144046262788374758) (lf 101164465455116) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 116560313360530) (lf 1409091) (lf 116560313360530) (lf 116560313360530)) (node (lf 12685041819) (lf 1117015860944044060) (lf 12685041819) (lf 12685041819)) (node (lf 16711885001) (lf 1071979317867429924) (lf 16711885001) (lf 16711885001)) (node (lf 136905641205973) (lf 9002812830075578630164) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10773348927598900822020) (lf 1008922877850550356) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 106115691323553) (lf 927840490828185652) (lf 106115691323553) (lf 106115691323553)) (node (lf 942147) (lf 1071972722139840568) (lf 942147) (lf 942147)) (node (lf 139105067180221) (lf 12349341752) (lf 139105067180221) (lf 139105067180221))))) (node (node (node (node (lf 1597573) (lf 1148553160883421374) (lf 6936723459416915230756) (lf 1597573)) (node (lf 31338833174537) (lf 131951059927056) (lf 31338833174537) (lf 31338833174537)) (node (lf 15369576645) (lf 7379562419573154644020) (lf 15369576645) (lf 15369576645)) (node (lf 7852630117) (lf 1044951125180874820) (lf 7852630117) (lf 7852630117))) (node (node (lf 80396297311661228071944203) (lf 3522871) (lf 130853024677926) (lf 80396297311661228071944203)) (node (lf 11142328850567661961230) (lf 138549069316126) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 15906414733) (lf 950357387037261832) (lf 15906414733) (lf 15906414733)) (node (lf 16846282987) (lf 6936768480020026228744) (lf 16846282987) (lf 16846282987))) (node (node (lf 88520417992845) (lf 3178869) (lf 103366441533496) (lf 88520417992845)) (node (lf 134702591025317) (lf 139654083887216) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726248130400632852) (lf 950360686377500692) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107241) (lf 91268994875406) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10478020865789331144716) (lf 17046986878) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1423172670715232284) (lf 1080958479173025822) (lf 1423172670715232284) (lf 1423172670715232284)) (node (lf 1728667) (lf 14966636582) (lf 1728667) (lf 1728667)) (node (lf 17114783987) (lf 1044925284241702948) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 4630618117) (lf 3178765) (lf 8560118002699601379364) (lf 4630618117)) (node (lf 11611234443) (lf 864770297587630096) (lf 11611234443) (lf 11611234443)) (node (lf 13893165191) (lf 9372062981116543303732) (lf 13893165191) (lf 13893165191)) (node (lf 9003074085041038983332) (lf 15571083368) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1206980094170578948) (lf 3227973) (lf 130853293113386) (lf 1206980094170578948)) (node (lf 132503030833297) (lf 13825835086) (lf 132503030833297) (lf 132503030833297)) (node (lf 131405666967695) (lf 116009215295500) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057873069) (lf 7674701293364533772296) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 114910844559497) (lf 3416479) (lf 8781587031169715273788) (lf 114910844559497)) (node (lf 11437512784544570687526) (lf 123151745089564) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 581655) (lf 122607358967856) (lf 581655) (lf 581655)) (node (lf 7852679219) (lf 107761669537806) (lf 7852679219) (lf 7852679219))) (node (node (lf 105014032031887) (lf 105564055535656) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592287) (lf 9371954882630858309662) (lf 4362592287) (lf 4362592287)) (node (lf 16980353237) (lf 950373882396278832) (lf 16980353237) (lf 16980353237)) (node (lf 1121531563521933496) (lf 11141382182) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1006706695) (lf 3490077) (lf 6494019617145101828134) (lf 1006706695)) (node (lf 130304812916909) (lf 8855301925681393827856) (lf 130304812916909) (lf 130304812916909)) (node (lf 128107132035269) (lf 9298167925027583557696) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 720654014831771656) (lf 1908841) (lf 1908841))) (node (node (lf 2080497675) (lf 3424599) (lf 103365904662576) (lf 2080497675)) (node (lf 31339638579237) (lf 109964048269376) (lf 31339638579237) (lf 31339638579237)) (node (lf 62127843385361) (lf 14161117196) (lf 62127843385361) (lf 62127843385361)) (node (lf 7584211023) (lf 747685508469276684) (lf 7584211023) (lf 7584211023))) (node (node (lf 29139004465171) (lf 878307490117713936) (lf 8781695128555888640080) (lf 29139004465171)) (node (lf 136902151184565) (lf 1144019866924613660) (lf 136902151184565) (lf 136902151184565)) (node (lf 1777753) (lf 1004399484933111844) (lf 1777753) (lf 1777753)) (node (lf 112434528969722038816768052) (lf 6567779561946705330196) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 303139) (lf 1144021519816441908) (lf 303139) (lf 303139)) (node (lf 35738356260913) (lf 1080977167783411752) (lf 35738356260913) (lf 35738356260913)) (node (lf 123709622460577) (lf 14161428530) (lf 123709622460577) (lf 123709622460577)) (node (lf 17114816747) (lf 828760198708920370) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 9740061023700435124228) (lf 3260715) (lf 8781478932684030279718) (lf 9740061023700435124228)) (node (lf 4228259879) (lf 14227767324) (lf 4228259879) (lf 4228259879)) (node (lf 1925323) (lf 9372081019704308629600) (lf 1925323) (lf 1925323)) (node (lf 132506789388489) (lf 6125057697579801018376) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9346855575561) (lf 3309929) (lf 129754184122416) (lf 9346855575561)) (node (lf 64325524299813) (lf 123159127523406) (lf 64325524299813) (lf 64325524299813)) (node (lf 15101206673) (lf 1004407180038225934) (lf 15101206673) (lf 15101206673)) (node (lf 1144045712696983758) (lf 8560226075896518934540) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1237015) (lf 12886237248) (lf 1237015) (lf 1237015)) (node (lf 16845889715) (lf 1135039055815114780) (lf 16845889715) (lf 16845889715)) (node (lf 1007709) (lf 1004396186532397094) (lf 1007709) (lf 1007709)) (node (lf 139104664461493) (lf 9002839851673342902292) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1026919682631049378) (lf 1117015865977405536) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 106115288670369) (lf 1116991675178090548) (lf 106115288670369) (lf 106115288670369)) (node (lf 1990885) (lf 14966784056) (lf 1990885) (lf 1990885)) (node (lf 1139548161054703836) (lf 12617777212) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 91270471270436) (lf 1597575)) (node (lf 26940786647049) (lf 711647907975233552) (lf 26940786647049) (lf 26940786647049)) (node (lf 125907571875973) (lf 9150449850652492824628) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852564517) (lf 1044951125986181200) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476787339) (lf 3277117) (lf 96768432144426) (lf 11476787339)) (node (lf 3288670225) (lf 12885426216) (lf 3288670225) (lf 3288670225)) (node (lf 1062970472298791052) (lf 950367282642059272) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 15772246187) (lf 9002803816279254106120) (lf 15772246187) (lf 15772246187))) (node (node (lf 97316511015049) (lf 3252619) (lf 8707800052675719594040) (lf 97316511015049)) (node (lf 134702322458773) (lf 86864103194652) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470204565) (lf 1044951121959649300) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192074417) (lf 6936768483318561112078) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10478164998020038557708) (lf 107215269134364) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12953559213) (lf 9150395795362336374814) (lf 12953559213) (lf 12953559213)) (node (lf 9224371956932425629850) (lf 1004410480452206634) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 66528306077753) (lf 765703206855852070) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 9463472261) (lf 3293453) (lf 7010609514903689986084) (lf 9463472261)) (node (lf 103915728511147) (lf 1143993478645350416) (lf 103915728511147) (lf 103915728511147)) (node (lf 57729796874309) (lf 9150485886046581620800) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 1099008066416705644) (lf 7047274535) (lf 7047274535))) (node (node (lf 11610988683) (lf 3342663) (lf 6936804530807277813808) (lf 11610988683)) (node (lf 131953275011216) (lf 16644407416) (lf 131953275011216) (lf 131953275011216)) (node (lf 8781650092566125297806) (lf 950356287794053132) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175177957) (lf 8781695088973470040072) (lf 16175177957) (lf 16175177957))) (node (node (lf 7674638247921714299016) (lf 3383707) (lf 130854501072956) (lf 7674638247921714299016)) (node (lf 11437512784544167936022) (lf 139646432772124) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 1777863) (lf 122608164274236) (lf 1777863) (lf 1777863)) (node (lf 16443662515) (lf 129751902421006) (lf 16443662515) (lf 16443662515))) (node (node (lf 8191210140627843072142) (lf 131954482479144) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 69823350956063) (lf 1008905279020367912) (lf 69823350956063) (lf 69823350956063)) (node (lf 1040479) (lf 1062965522348212272) (lf 1040479) (lf 1040479)) (node (lf 1121530463204868280) (lf 11409817642) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 10134560903) (lf 3473695) (lf 6936768496512700645414) (lf 10134560903)) (node (lf 130303739076749) (lf 9150593946049359642640) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595131529) (lf 9372026958916594040896) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129454227529) (lf 738678308946083848) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 87420906365063) (lf 3408225) (lf 107763951239216) (lf 87420906365063)) (node (lf 33538661834773) (lf 131954281152576) (lf 33538661834773) (lf 33538661834773)) (node (lf 15101206735) (lf 122606285078542) (lf 15101206735) (lf 15101206735)) (node (lf 140203907735787) (lf 10738565132) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 46731190509573) (lf 1144021517400522768) (lf 130855843250256) (lf 46731190509573)) (node (lf 16644513972) (lf 1008919572671741980) (lf 16644513972) (lf 16644513972)) (node (lf 6510288969) (lf 950363985986175012) (lf 6510288969) (lf 6510288969)) (node (lf 136905641320661) (lf 90169885884436) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1351843) (lf 1080971125838446656) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702584) (lf 1080987063388209192) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1013431976714698912) (lf 950363987328352312) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 2072701) (lf 11946688562) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9740205152083120300036) (lf 3244337) (lf 103365233573926) (lf 9740205152083120300036)) (node (lf 7449600049) (lf 16912449564) (lf 7449600049) (lf 7449600049)) (node (lf 15906513099) (lf 950337595827666952) (lf 15906513099) (lf 15906513099)) (node (lf 1080992019110461640) (lf 8560027915313891016712) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 44531361898505) (lf 3244397) (lf 9002839868166017318962) (lf 44531361898505)) (node (lf 101716973740197) (lf 139651802185806) (lf 101716973740197) (lf 101716973740197)) (node (lf 132505178546321) (lf 1071979316391034894) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856946225) (lf 7010429358823966933006) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10671546515) (lf 14228414548) (lf 10671546515) (lf 10671546515)) (node (lf 16845791403) (lf 1144052852273938460) (lf 16845791403) (lf 16845791403)) (node (lf 614427) (lf 1004403883113906214) (lf 614427) (lf 614427)) (node (lf 9298276040563618513076) (lf 103364025614356) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 335911) (lf 1144046259834699888) (lf 335911) (lf 335911)) (node (lf 869299194305052832) (lf 1144024268058640456) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1990887) (lf 1062965523153518652) (lf 1990887) (lf 1990887)) (node (lf 9335178535360133824700) (lf 1071971071261786192) (lf 9335178535360133824700) (lf 9335178535360133824700)))))) (node (node (node (node (node (lf 90117) (lf 14093884496544365527102) (lf 15570567272) (lf 90117)) (node (lf 26940786663461) (lf 11543904272) (lf 26940786663461) (lf 26940786663461)) (node (lf 1630403) (lf 1117009267364134996) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 14966816828) (lf 1990851) (lf 1990851))) (node (node (lf 900799099506311300) (lf 3277107) (lf 8560226090190170095654) (lf 900799099506311300)) (node (lf 4228210703) (lf 105563719991326) (lf 4228210703) (lf 4228210703)) (node (lf 15906513093) (lf 950349690455752712) (lf 15906513093) (lf 15906513093)) (node (lf 7449976939) (lf 6936723444023752441864) (lf 7449976939) (lf 7449976939))) (node (node (lf 44533509398537) (lf 3375473) (lf 127555295051826) (lf 44533509398537)) (node (lf 99517816152213) (lf 139652204838996) (lf 99517816152213) (lf 99517816152213)) (node (lf 1745107) (lf 122606285127700) (lf 1745107) (lf 1745107)) (node (lf 62129722695729) (lf 936836692953399310) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1946378259) (lf 16644333688) (lf 1946378259) (lf 1946378259)) (node (lf 1126003272882405530) (lf 1008893184392364062) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 2056413) (lf 1044951123167608870) (lf 2056413) (lf 2056413)) (node (lf 2023543) (lf 130851816718356) (lf 2023543) (lf 2023543)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 8560081973902582349860) (lf 7158066364012550996100)) (node (lf 31339370061833) (lf 1134986279256293392) (lf 31339370061833) (lf 31339370061833)) (node (lf 1630279) (lf 8265096207105371308084) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 14161674320) (lf 15638241445) (lf 15638241445))) (node (node (lf 1155085) (lf 3440961) (lf 104465013653546) (lf 1155085)) (node (lf 35737416572945) (lf 16107044904) (lf 35737416572945) (lf 35737416572945)) (node (lf 100949364644900102929465414) (lf 1062972116733624328) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13429788193594314408036) (lf 9002839845076273135624) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 88520417976457) (lf 3473785) (lf 134152767569976) (lf 88520417976457)) (node (lf 9002857884217955877012) (lf 1134993975837704220) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002017000365523092) (lf 14161182740) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132506789224625) (lf 96766553096206) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10551960982613777367054) (lf 123158389325852) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115557138605) (lf 9298023791147809767454) (lf 106115557138605) (lf 106115557138605)) (node (lf 8389369941) (lf 950357389721616432) (lf 8389369941) (lf 8389369941)) (node (lf 13872496542763149099064) (lf 855775199403425830) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 11074117765) (lf 3522833) (lf 104464611000356) (lf 11074117765)) (node (lf 130303739125925) (lf 7084360451406527102992) (lf 130303739125925) (lf 130303739125925)) (node (lf 99135164195684672269221896) (lf 9298086860234290741312) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257831) (lf 15973736558) (lf 15638257831) (lf 15638257831))) (node (node (lf 774698310208405636) (lf 3457359) (lf 9002839867066505691184) (lf 774698310208405636)) (node (lf 11289920812058490978322) (lf 113261777895476) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 62127843434569) (lf 950373879980359692) (lf 62127843434569) (lf 62127843434569)) (node (lf 16980484325) (lf 720654015100207116) (lf 16980484325) (lf 16980484325))) (node (node (lf 3422740499) (lf 3539327) (lf 127556100358206) (lf 3422740499)) (node (lf 4362543145) (lf 1144013269854748700) (lf 4362543145) (lf 4362543145)) (node (lf 1728663) (lf 129756533358700) (lf 1728663) (lf 1728663)) (node (lf 68727329415221) (lf 792721505279934484) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 123708011454609) (lf 123156846370912) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953575583) (lf 927847081589604392) (lf 12953575583) (lf 12953575583)) (node (lf 1826975) (lf 14966718512) (lf 1826975) (lf 1826975)) (node (lf 8523833459) (lf 882802294725836848) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 13355835527) (lf 3227941) (lf 8781442903887011250214) (lf 13355835527)) (node (lf 8707709976289488486540) (lf 10603446300) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7969930299079227113608) (lf 9298167936022699835476) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807751488355205487820840) (lf 828750301493657608) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 711647915559436422) (lf 3539297) (lf 114361021104176) (lf 711647915559436422)) (node (lf 33538930286629) (lf 116561655005256) (lf 33538930286629) (lf 33538930286629)) (node (lf 132506252353743) (lf 1004396184921784334) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203773485263) (lf 8781442889593360089100) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 117110136283269) (lf 1597480) (lf 134155988795496) (lf 117110136283269)) (node (lf 12819341467) (lf 1008922871206674460) (lf 12819341467) (lf 12819341467)) (node (lf 16711885013) (lf 1044951123033391140) (lf 16711885013) (lf 16711885013)) (node (lf 139104933028069) (lf 96766955749396) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10773132748219717271556) (lf 1135017070347386952) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 106115691421857) (lf 1135039055815114792) (lf 106115691421857) (lf 106115691421857)) (node (lf 876647) (lf 1044957721445335096) (lf 876647) (lf 876647)) (node (lf 14020088513050675216444) (lf 1062950677867495480) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 1138821) (lf 1148555360443678942) (lf 16375873652) (lf 1138821)) (node (lf 31339370061863) (lf 113259361976336) (lf 31339370061863) (lf 31339370061863)) (node (lf 97926681115941660810297348) (lf 1117024660526923888) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 14161526846) (lf 7852597349) (lf 7852597349))) (node (node (lf 1138699) (lf 3408183) (lf 127554489745446) (lf 1138699)) (node (lf 7449600039) (lf 123155906297886) (lf 7449600039) (lf 7449600039)) (node (lf 15906513037) (lf 1004396184519131144) (lf 15906513037) (lf 15906513037)) (node (lf 16846266603) (lf 91268592222216) (lf 16846266603) (lf 16846266603))) (node (node (lf 10035389090457605750792) (lf 3506545) (lf 8560136028093227171896) (lf 10035389090457605750792)) (node (lf 103916265447573) (lf 139653010145376) (lf 103916265447573) (lf 103916265447573)) (node (lf 1744981) (lf 950356288330924052) (lf 1744981) (lf 1744981)) (node (lf 13577312605488510795824) (lf 6494001589552452780046) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1269907) (lf 16912449603) (lf 1269907) (lf 1269907)) (node (lf 68723839311925) (lf 810742501530304542) (lf 68723839311925) (lf 68723839311925)) (node (lf 1826971) (lf 1071979318001647654) (lf 1826971) (lf 1826971)) (node (lf 16712130803) (lf 801730904363253796) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 4630585349) (lf 3293449) (lf 9002812838871671652388) (lf 4630585349)) (node (lf 89464347826477860678582280) (lf 9297870661063897497616) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 15503794375) (lf 9371954894725486215220) (lf 15503794375) (lf 15503794375)) (node (lf 16443547845) (lf 1071984269629177960) (lf 16443547845) (lf 16443547845))) (node (node (lf 9887580933094851559428) (lf 3547567) (lf 114360618450986) (lf 9887580933094851559428)) (node (lf 11216124835161333628944) (lf 12081004596) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 100949364644899552838074382) (lf 14161084424) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1639378441600868452) (lf 7674692286165279014920) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 114910844559501) (lf 3219847) (lf 8560172059089269456956) (lf 114910844559501)) (node (lf 4228325415) (lf 109955994943516) (lf 4228325415) (lf 4228325415)) (node (lf 974931) (lf 122606687879206) (lf 974931) (lf 974931)) (node (lf 1085498367919390896) (lf 7674701296663068655630) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 88521357582479) (lf 139651063988252) (lf 88521357582479) (lf 88521357582479)) (node (lf 1135012671898681516) (lf 8855446048566051340318) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1843421) (lf 1004406082808283184) (lf 1843421) (lf 1843421)) (node (lf 136905641238713) (lf 1062940782262845478) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 13221798021) (lf 3375389) (lf 127554355527716) (lf 13221798021)) (node (lf 97318390243469) (lf 9371756716550672252944) (lf 97318390243469) (lf 97318390243469)) (node (lf 128106595147973) (lf 9298113881832055013440) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781927) (lf 720652915320127496) (lf 16577781927) (lf 16577781927))) (node (node (lf 2080514063) (lf 3391829) (lf 8560136023695180660784) (lf 2080514063)) (node (lf 1089970077883973778) (lf 136351522422836) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 62127843434513) (lf 1071972719187050508) (lf 62127843434513) (lf 62127843434513)) (node (lf 1957999) (lf 8781289767206029213708) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 107212047613968) (lf 129755526299716) (lf 12013723795)) (node (lf 66524816023605) (lf 1080969471201902620) (lf 66524816023605) (lf 66524816023605)) (node (lf 1630359) (lf 1826976) (lf 1630359) (lf 1630359)) (node (lf 66528305913909) (lf 1044923084413141012) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1008911880453079184) (lf 954870335466537012) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 139650863194270) (lf 1135012667535654952) (lf 139650863194270) (lf 139650863194270)) (node (lf 1585320401457348696) (lf 1044951123972915250) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 16980599019) (lf 1071953479075741744) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1122313) (lf 3457321) (lf 6936804525309719674918) (lf 1122313)) (node (lf 4228259883) (lf 12885426204) (lf 4228259883) (lf 4228259883)) (node (lf 8560262142083443753096) (lf 9298240000213807661152) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789404873) (lf 1062937482117349384) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 927828394321764486) (lf 3342691) (lf 127555160834096) (lf 927828394321764486)) (node (lf 64325255864357) (lf 138551887888456) (lf 64325255864357) (lf 64325255864357)) (node (lf 16174948553) (lf 1004403881503293454) (lf 16174948553) (lf 16174948553)) (node (lf 1080995317913796814) (lf 103363488743436) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 954862087049461892) (lf 1597612) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16845873331) (lf 1135030259721961500) (lf 16845873331) (lf 16845873331)) (node (lf 1117015867454554312) (lf 1098994318561935396) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 136905641205941) (lf 97866467393556) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 99517413499013) (lf 1135023667417153620) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115557171377) (lf 954862088592457780) (lf 106115557171377) (lf 106115557171377)) (node (lf 106994141370981130044981282) (lf 1071979319209607224) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139104664527037) (lf 855787294031331388) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1138823) (lf 9408965512754617893054) (lf 7674593222366639472676) (lf 1138823)) (node (lf 57728185999399) (lf 136349106503696) (lf 57728185999399) (lf 57728185999399)) (node (lf 13490495621) (lf 7600923348458071916596) (lf 13490495621) (lf 13490495621)) (node (lf 7315693637) (lf 1062965523690389572) (lf 7315693637) (lf 7315693637))) (node (node (lf 9597722763) (lf 3178813) (lf 134151559610406) (lf 9597722763)) (node (lf 11142328850567661928462) (lf 139648580960286) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 1062970472298791108) (lf 950360685572194312) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16040943819) (lf 8560081958509419560968) (lf 16040943819) (lf 16040943819))) (node (node (lf 97316511015053) (lf 3195253) (lf 104465953177656) (lf 97316511015053)) (node (lf 134702591025301) (lf 138555109113976) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704738771141) (lf 950362885400789012) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192107217) (lf 6494019603950962294798) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10478164980977407000588) (lf 17046683715) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1423205656265465908) (lf 1116987276192055326) (lf 1423205656265465908) (lf 1423205656265465908)) (node (lf 2056395) (lf 1004399485335765034) (lf 2056395) (lf 2056395)) (node (lf 17114783975) (lf 1062939682751217700) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 2483200005) (lf 3195149) (lf 8781478931584518651940) (lf 2483200005)) (node (lf 15772000427) (lf 927820693310341136) (lf 15772000427) (lf 15772000427)) (node (lf 8486430125394151096454) (lf 7600959383852160712768) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 1071986467847127148) (lf 1892455) (lf 1892455))) (node (node (lf 1206980094371930116) (lf 3260741) (lf 134151828045866) (lf 1206980094371930116)) (node (lf 132504104607889) (lf 14228488276) (lf 132504104607889) (lf 132504104607889)) (node (lf 131405532684431) (lf 122606285062156) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980484331) (lf 104462731952136) (lf 16980484331) (lf 16980484331))) (node (node (lf 114910844690577) (lf 3441021) (lf 114361826410556) (lf 114910844690577)) (node (lf 11437512784544570687510) (lf 131948911853596) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 974871) (lf 116010826072120) (lf 974871) (lf 974871)) (node (lf 7986896947) (lf 8707908115977032499214) (lf 7986896947) (lf 7986896947))) (node (node (lf 8191075032088930599054) (lf 107215269134376) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523358271) (lf 9298275992726942973982) (lf 8523358271) (lf 8523358271)) (node (lf 2072797) (lf 1004417077924724784) (lf 2072797) (lf 2072797)) (node (lf 1121531563521802424) (lf 792727003643379754) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 2617319431) (lf 3359007) (lf 6936741474914936373286) (lf 2617319431)) (node (lf 130304007577741) (lf 9298023783451228373008) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912455598217) (lf 9371954901322555981888) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642343) (lf 6493893499862860808200) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2080497671) (lf 3539287) (lf 7674701315354766327856) (lf 2080497671)) (node (lf 31339638579221) (lf 113262583201856) (lf 31339638579221) (lf 31339638579221)) (node (lf 62128917192721) (lf 14966423564) (lf 62128917192721) (lf 62128917192721)) (node (lf 8523735147) (lf 792721504743063564) (lf 8523735147) (lf 8523735147))) (node (node (lf 46731190509587) (lf 900827137522073616) (lf 127557308317776) (lf 46731190509587)) (node (lf 12886417588) (lf 1117002666804314140) (lf 12886417588) (lf 12886417588)) (node (lf 6510288981) (lf 950360687451242532) (lf 6510288981) (lf 6510288981)) (node (lf 112434676543674628493180980) (lf 6789140490831622602772) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 319523) (lf 954870336271843392) (lf 319523) (lf 319523)) (node (lf 35738356228145) (lf 1144027563506122792) (lf 35738356228145) (lf 35738356228145)) (node (lf 1013431976714764496) (lf 14966734898) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 2089211) (lf 846774597218435122) (lf 2089211) (lf 2089211)))) (node (node (node (lf 79791760605864921497911300) (lf 3457327) (lf 101166210285606) (lf 79791760605864921497911300)) (node (lf 3288653839) (lf 15033171996) (lf 3288653839) (lf 3288653839)) (node (lf 1663115) (lf 9372081032898448162936) (lf 1663115) (lf 1663115)) (node (lf 136905372803273) (lf 6493992579054663139336) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 26939175854093) (lf 3342697) (lf 130853695766576) (lf 26939175854093)) (node (lf 64325524299797) (lf 131955220676686) (lf 64325524299797) (lf 64325524299797)) (node (lf 16174948497) (lf 1004417075643023374) (lf 16174948497) (lf 16174948497)) (node (lf 1974385) (lf 114358605185036) (lf 1974385) (lf 1974385))) (node (node (lf 188435) (lf 13087801408) (lf 188435) (lf 188435)) (node (lf 12819194011) (lf 1144046255204073500) (lf 12819194011) (lf 12819194011)) (node (lf 761883) (lf 1004399485067329574) (lf 761883) (lf 761883)) (node (lf 139104664330421) (lf 101165002326036) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1026915284114751620) (lf 1135030264486920288) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7121298999747529801888) (lf 1144013272942362676) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1876163) (lf 950363987596787772) (lf 1876163) (lf 1876163)) (node (lf 1139548161054703804) (lf 12751994942) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 93469494558756) (lf 1204363)) (node (lf 57727649128485) (lf 79167521783824) (lf 57727649128485) (lf 57727649128485)) (node (lf 15369674949) (lf 9298023803242437673012) (lf 15369674949) (lf 15369674949)) (node (lf 6778560549) (lf 1062965524495695952) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624270987) (lf 3309885) (lf 97867943788586) (lf 13624270987)) (node (lf 7583703081) (lf 13422362664) (lf 7583703081) (lf 7583703081)) (node (lf 1062970471896088716) (lf 950373879711924232) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 9224444023324234301610) (lf 96766150443016) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114908697059465) (lf 3375481) (lf 114361557975096) (lf 114908697059465)) (node (lf 6936804533563976614036) (lf 864777994168942620) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002018649834406084) (lf 1062965520469164052) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507191877809) (lf 7674638246268285353998) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1302559) (lf 109964249595932) (lf 1302559) (lf 1302559)) (node (lf 16980123837) (lf 9297969747952281223198) (lf 16980123837) (lf 16980123837)) (node (lf 1810525) (lf 1044957720505810986) (lf 1810525) (lf 1810525)) (node (lf 13872496543863466164312) (lf 792724804620124198) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 10000343173) (lf 3326221) (lf 8560136017098110894116) (lf 10000343173)) (node (lf 97318390292621) (lf 810742500590780432) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535120437257) (lf 9298059838636526469184) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 15839420524) (lf 7449927719) (lf 7449927719))) (node (node (lf 95117487743109) (lf 3424585) (lf 7010591507102250238000) (lf 95117487743109)) (node (lf 1080969475564863632) (lf 16912842876) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 8781650092566125265038) (lf 1004399483322499084) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057823917) (lf 127552476479496) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7674638256168252850316) (lf 3408255) (lf 134153036005436) (lf 7674638256168252850316)) (node (lf 1515577) (lf 116559775957020) (lf 1515577) (lf 1515577)) (node (lf 2023641) (lf 122608298491966) (lf 2023641) (lf 2023641)) (node (lf 16577880243) (lf 130851414065166) (lf 16577880243) (lf 16577880243))) (node (node (lf 8191210140077751713934) (lf 138546787147816) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 516127) (lf 1080962874132037672) (lf 516127) (lf 516127)) (node (lf 778271) (lf 1071972721602969648) (lf 778271) (lf 778271)) (node (lf 2056315) (lf 801737501433020464) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11208302727) (lf 3490079) (lf 7010555472807673069606) (lf 11208302727)) (node (lf 130304812884109) (lf 9150666003643397701648) (lf 130304812884109) (lf 130304812884109)) (node (lf 128107668971721) (lf 9298276011418640646208) (lf 128107668971721) (lf 128107668971721)) (node (lf 66528037642313) (lf 747685508200841224) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113809185431687) (lf 3440993) (lf 8560226095687728234544) (lf 113809185431687)) (node (lf 64325524299827) (lf 136352327729216) (lf 64325524299827) (lf 64325524299827)) (node (lf 16174948559) (lf 950349690858405902) (lf 16174948559) (lf 16174948559)) (node (lf 132507192090831) (lf 90169349013516) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 46732801187861) (lf 1335324) (lf 134154378182736) (lf 46732801187861)) (node (lf 16644571321) (lf 1080977167783411740) (lf 16644571321) (lf 16644571321)) (node (lf 8120967257) (lf 1004407181514620964) (lf 8120967257) (lf 8120967257)) (node (lf 136905641320629) (lf 6494001592850987663380) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1368227) (lf 1135014321366990912) (lf 1368227) (lf 1368227)) (node (lf 1441187619047702576) (lf 1117015860944044072) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1013431976446263456) (lf 1004407182856798264) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 68727329366077) (lf 846777895753318456) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 110510650499207) (lf 3260721) (lf 7674701309857208188966) (lf 110510650499207)) (node (lf 7449485327) (lf 17046683676) (lf 7449485327) (lf 7449485327)) (node (lf 14027415693) (lf 1004380791356112904) (lf 14027415693) (lf 14027415693)) (node (lf 1117020816129425608) (lf 8781388844198808289288) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 44533509398543) (lf 3260781) (lf 101167015591986) (lf 44533509398543)) (node (lf 101716973740181) (lf 123159530176596) (lf 101716973740181) (lf 101716973740181)) (node (lf 132506252353681) (lf 1098994317085540366) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856913489) (lf 81373390077966) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10671546503) (lf 14228676692) (lf 10671546503) (lf 10671546503)) (node (lf 855787295240175770) (lf 810734797835272222) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1007643) (lf 950362886608748582) (lf 1007643) (lf 1007643)) (node (lf 9298276040563618382004) (lf 9002866873271107174420) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 11208507526) (lf 1144052856904466556) (lf 11208507526) (lf 11208507526)) (node (lf 869299194036617376) (lf 1080977171810222158) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1892547) (lf 1062972120223285308) (lf 1892547) (lf 1892547)) (node (lf 1139544861982818492) (lf 13959954512) (lf 1139544861982818492) (lf 1139544861982818492)))))) (node (node (node (node (node (lf 155659) (lf 14093884494345342271550) (lf 1071986464424575084) (lf 155659)) (node (lf 31338833174565) (lf 98965710602256) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663171) (lf 1080987067414872160) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 1062965523287736382) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 109960357789828) (lf 3309875) (lf 8781587019075087368230) (lf 109960357789828)) (node (lf 7449600043) (lf 109961766567966) (lf 7449600043) (lf 7449600043)) (node (lf 14027366541) (lf 1004392885984198664) (lf 14027366541) (lf 14027366541)) (node (lf 7315742763) (lf 8560036922513145774088) (lf 7315742763) (lf 7315742763))) (node (node (lf 10035244958226898321416) (lf 3441009) (lf 130853829984306) (lf 10035244958226898321416)) (node (lf 134702322573477) (lf 131956428636256) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728707) (lf 950349691261059092) (lf 1728707) (lf 1728707)) (node (lf 62129722499121) (lf 1044923084010487822) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10671579283) (lf 16644595832) (lf 10671579283) (lf 10671579283)) (node (lf 1126004372394033306) (lf 1080950779504033822) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1810587) (lf 1044957720237375526) (lf 1810587) (lf 1810587)) (node (lf 8523817079) (lf 134150351650836) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 872488965) (lf 3514795) (lf 96768029491236) (lf 872488965)) (node (lf 57728186064937) (lf 711647908646338576) (lf 57728186064937) (lf 57728186064937)) (node (lf 5302198343) (lf 8855446060660679245876) (lf 5302198343) (lf 5302198343)) (node (lf 16443613413) (lf 1062977069569114216) (lf 16443613413) (lf 16443613413))) (node (node (lf 15944059559947) (lf 3473729) (lf 107763548586026) (lf 15944059559947)) (node (lf 62126769446953) (lf 16643981352) (lf 62126769446953) (lf 62126769446953)) (node (lf 100948774286038799349235726) (lf 1071972718918615048) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1639371844329750628) (lf 101164197019656) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 97316510998665) (lf 3506553) (lf 8560145037491505184828) (lf 97316510998665)) (node (lf 9002857885867424645268) (lf 1144001175226662940) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 729159) (lf 14966489108) (lf 729159) (lf 729159)) (node (lf 1085498367919587536) (lf 6936804512115580141582) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 86441664369572064459407374) (lf 131954482479132) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 139101174472885) (lf 9371810767442782191646) (lf 139101174472885) (lf 139101174472885)) (node (lf 6241820701) (lf 950360688256548912) (lf 6241820701) (lf 6241820701)) (node (lf 136905775554793) (lf 882796797167697958) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 13221601413) (lf 3227925) (lf 8560226089090658467876) (lf 13221601413)) (node (lf 130304812884139) (lf 8855247882485865283600) (lf 130304812884139) (lf 130304812884139)) (node (lf 99135754491495030974873608) (lf 9371873836529263165504) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16577847527) (lf 16376291444) (lf 16577847527) (lf 16577847527))) (node (node (lf 1171471) (lf 3490127) (lf 101166881374256) (lf 1171471)) (node (lf 12148170899) (lf 116560312827956) (lf 12148170899) (lf 12148170899)) (node (lf 44535523123217) (lf 1044951121422778380) (lf 44535523123217) (lf 44535523123217)) (node (lf 15906676909) (lf 6493893502061884063756) (lf 15906676909) (lf 15906676909))) (node (node (lf 10134659219) (lf 9663963152) (lf 130854635290686) (lf 10134659219)) (node (lf 8120705081) (lf 927847081589604380) (lf 8120705081) (lf 8120705081)) (node (lf 1827015) (lf 130856044986478) (lf 1827015) (lf 1827015)) (node (lf 68727597867093) (lf 801728704534691860) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 105563922088080) (lf 123158389948512) (lf 105563922088080) (lf 105563922088080)) (node (lf 17114341567) (lf 1008911876090232872) (lf 17114341567) (lf 17114341567)) (node (lf 1843297) (lf 950360688390766642) (lf 1843297) (lf 1843297)) (node (lf 8523833451) (lf 936845490254381104) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 11208417415) (lf 3260709) (lf 9002803832771928522790) (lf 11208417415)) (node (lf 8707709974640019669132) (lf 327708) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560226109437932765320) (lf 9371954912317672259668) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807456308923179341512744) (lf 846764700003172360) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7600770206283894702214) (lf 3162467) (lf 8707908134668730171440) (lf 7600770206283894702214)) (node (lf 33538930286613) (lf 123158724870216) (lf 33538930286613) (lf 33538930286613)) (node (lf 123709085573265) (lf 1004399483456716814) (lf 123709085573265) (lf 123709085573265)) (node (lf 140203773452495) (lf 96766418878476) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 98966046916740) (lf 1409059) (lf 130857722298476) (lf 98966046916740)) (node (lf 16845889725) (lf 1117009263874179100) (lf 16845889725) (lf 16845889725)) (node (lf 15101272265) (lf 1044957720103157796) (lf 15101272265) (lf 15101272265)) (node (lf 139104933028053) (lf 6789203541226405904404) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10773348927599102173218) (lf 1144024267454660680) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 106115691389105) (lf 1144046255204073512) (lf 106115691389105) (lf 106115691389105)) (node (lf 942187) (lf 1062965522885083192) (lf 942187) (lf 942187)) (node (lf 14020088513050138345532) (lf 1071957877122252856) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 1204357) (lf 1148555360443547838) (lf 6494001601647080685604) (lf 1204357)) (node (lf 26940786663433) (lf 116557896908816) (lf 26940786663433) (lf 26940786663433)) (node (lf 11953940565910645915652) (lf 1144046258291196016) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047258181) (lf 14966833214) (lf 7047258181) (lf 7047258181))) (node (node (lf 1006739467) (lf 3424567) (lf 8781713119864653971494) (lf 1006739467)) (node (lf 7449403407) (lf 131951999451166) (lf 7449403407) (lf 7449403407)) (node (lf 15906611397) (lf 950356287525617672) (lf 15906611397) (lf 15906611397)) (node (lf 15906726091) (lf 6494019600652427411464) (lf 15906726091) (lf 15906726091))) (node (node (lf 10035389090457605734408) (lf 3359091) (lf 8781496956978144444472) (lf 10035389090457605734408)) (node (lf 134702859493557) (lf 136355548954736) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327135043605) (lf 1004399483859370004) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488242360368) (lf 6936723447322287325198) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1269899) (lf 16913031292) (lf 1269899) (lf 1269899)) (node (lf 68723839311901) (lf 900814494077878302) (lf 68723839311901) (lf 68723839311901)) (node (lf 1728715) (lf 1098994318696153126) (lf 1728715) (lf 1728715)) (node (lf 17114800375) (lf 828752502127525924) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1409392645) (lf 3326217) (lf 97867541135396) (lf 1409392645)) (node (lf 1400875) (lf 9371657637358869921808) (lf 1400875) (lf 1400875)) (node (lf 13490512007) (lf 9150666023434607001652) (lf 13490512007) (lf 13490512007)) (node (lf 16443547813) (lf 1099005866588143720) (lf 16443547813) (lf 16443547813))) (node (node (lf 1206973497100812292) (lf 3178821) (lf 127554758180906) (lf 1206973497100812292)) (node (lf 106114751766673) (lf 12886310976) (lf 106114751766673) (lf 106114751766673)) (node (lf 131405666967755) (lf 14966390792) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104396091627) (lf 8560136001704948105224) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 97317584773257) (lf 3375485) (lf 107764756545596) (lf 97317584773257)) (node (lf 4228276263) (lf 113254932480028) (lf 4228276263) (lf 4228276263)) (node (lf 778263) (lf 122606956314666) (lf 778263) (lf 778263)) (node (lf 1085498367650955440) (lf 8781505941087655018510) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 105014166282391) (lf 89620801191966) (lf 105014166282391) (lf 105014166282391)) (node (lf 1564735) (lf 9150593953745941037086) (lf 1564735) (lf 1564735)) (node (lf 16980386013) (lf 1004407182319927344) (lf 16980386013) (lf 16980386013)) (node (lf 136904835801273) (lf 1071947981517602854) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 7231862348606289805445) (lf 3391773) (lf 130852890460196) (lf 7231862348606289805445)) (node (lf 130304007577765) (lf 7379562399781945344016) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595147913) (lf 8855446067257749012544) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 6493884492663606050824) (lf 15503777959) (lf 15503777959))) (node (node (lf 43432789811215) (lf 3424597) (lf 8781496952580097933360) (lf 43432789811215)) (node (lf 1482805) (lf 138550545711156) (lf 1482805) (lf 1482805)) (node (lf 62128917192777) (lf 1071979316256817164) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826572574799) (lf 81373255860236) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7748434236364146507923) (lf 711647908310794256) (lf 130855037943876) (lf 7748434236364146507923)) (node (lf 66524279119913) (lf 1116998268757737500) (lf 66524279119913) (lf 66524279119913)) (node (lf 2023575) (lf 950350791846445092) (lf 2023575) (lf 2023575)) (node (lf 68727329169461) (lf 1098966279941685268) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1008911880453079184) (lf 1116991674574110772) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1581121) (lf 954873077803057192) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348688) (lf 1062965522482430002) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2072827) (lf 1098975076840013872) (lf 2072827) (lf 2072827)))) (node (node (node (lf 40134925950981) (lf 3162411) (lf 7010591501604692099110) (lf 40134925950981)) (node (lf 3288686607) (lf 13422362652) (lf 3288686607) (lf 3288686607)) (node (lf 1663051) (lf 9298276029010826690656) (lf 1663051) (lf 1663051)) (node (lf 136904835915977) (lf 1098966279136378888) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 927828394254614662) (lf 3211625) (lf 8781713125362212110384) (lf 927828394254614662)) (node (lf 64325255864341) (lf 139651399532616) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027399313) (lf 950362884998135822) (lf 14027399313) (lf 14027399313)) (node (lf 1144046262788374734) (lf 7674701295563557027852) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 954862087049461892) (lf 12080930868) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819259563) (lf 1144037459110920220) (lf 12819259563) (lf 12819259563)) (node (lf 761939) (lf 14161313828) (lf 761939) (lf 761939)) (node (lf 136905641074869) (lf 6936804515414115024916) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 125906229502117) (lf 1144030866671910996) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557171361) (lf 1008905284121002036) (lf 106115557171361) (lf 106115557171361)) (node (lf 1892581) (lf 1098994319904112696) (lf 1892581) (lf 1892581)) (node (lf 139104664395965) (lf 1044938478381236284) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 1204359) (lf 3162371) (lf 8560036937906308562980) (lf 1204359)) (node (lf 57727112241161) (lf 138548129792016) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377215173) (lf 7822284277342989189172) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693605) (lf 1062972120760156228) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476770955) (lf 3195197) (lf 6936768498711723900970) (lf 11476770955)) (node (lf 1450033) (lf 1409064) (lf 1450033) (lf 1450033)) (node (lf 990906280788394124) (lf 1004403881100640264) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16040943787) (lf 8707655911099364409352) (lf 16040943787) (lf 16040943787))) (node (node (lf 114908697059469) (lf 3228021) (lf 107764488110136) (lf 114908697059469)) (node (lf 103915996881045) (lf 139654620758136) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704738771093) (lf 950363984912433172) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192107185) (lf 6936741461720796839950) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10478164998020038606868) (lf 17047249022) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1423205656064065564) (lf 1144008873956327454) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 1663131) (lf 1004403883382341674) (lf 1663131) (lf 1663131)) (node (lf 1144050661371822310) (lf 1098968479770247204) (lf 1144050661371822310) (lf 1144050661371822310)))) (node (node (node (lf 4630683653) (lf 3244301) (lf 9002839860469435924516) (lf 4630683653)) (node (lf 1053936882281627786) (lf 1080943082922639376) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1646665) (lf 8265042170506912530496) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 1071986468652433516) (lf 7449944167) (lf 7449944167))) (node (node (lf 95117487743115) (lf 3293509) (lf 6789203556619568693296) (lf 95117487743115)) (node (lf 105564995944592) (lf 15033794656) (lf 105564995944592) (lf 105564995944592)) (node (lf 8781650092566125297862) (lf 950350790235832332) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906726061) (lf 8560226073697495678984) (lf 15906726061) (lf 15906726061))) (node (node (lf 6493974569610265067656) (lf 3506557) (lf 127555966140476) (lf 6493974569610265067656)) (node (lf 11437512781245633052694) (lf 136347495235612) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 103367511432038938879508502) (lf 122607895838776) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 111830139851395719213236274) (lf 8781695092272004923406) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 8191210140627843104918) (lf 123158389325864) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592287) (lf 9372080983420424912926) (lf 4362592287) (lf 4362592287)) (node (lf 794719) (lf 1044951123838697520) (lf 794719) (lf 794719)) (node (lf 9187586568371679461560) (lf 855777398426681386) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 2617368583) (lf 3408159) (lf 93469628776486) (lf 2617368583)) (node (lf 103915460010125) (lf 9150539902853831098384) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107668906181) (lf 9150666030031676768320) (lf 128107668906181) (lf 128107668906181)) (node (lf 66527500754985) (lf 7010402333927667777544) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5301854223) (lf 3318163) (lf 8560145030894435418160) (lf 5301854223)) (node (lf 64325255864371) (lf 116561118134336) (lf 64325255864371) (lf 64325255864371)) (node (lf 12396716465226540187664) (lf 950340894765252622) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8523735143) (lf 936836692819181580) (lf 8523735143) (lf 8523735143))) (node (node (lf 46732801122323) (lf 1008913528579162128) (lf 8781713142954398154832) (lf 46732801122323)) (node (lf 136352328261812) (lf 1135017065582231580) (lf 136352328261812) (lf 136352328261812)) (node (lf 5973385289) (lf 1004403882979688484) (lf 5973385289) (lf 5973385289)) (node (lf 112434676557187076642734132) (lf 6936714443421567451156) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 352291) (lf 1008911880586788928) (lf 352291) (lf 352291)) (node (lf 35738222010417) (lf 1080980466318344232) (lf 35738222010417) (lf 35738222010417)) (node (lf 8302034753247350751392) (lf 950362887816708152) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 2056435) (lf 1044932980823097394) (lf 2056435) (lf 2056435)))) (node (node (node (lf 9740205152082650513412) (lf 3522863) (lf 7010609516003201613862) (lf 9740205152082650513412)) (node (lf 7449485351) (lf 16107044892) (lf 7449485351) (lf 7449485351)) (node (lf 15772278987) (lf 950336496316022792) (lf 15772278987) (lf 15772278987)) (node (lf 9150666052579048063176) (lf 6789140484234552836104) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 44531361898509) (lf 3178861) (lf 134152230699056) (lf 44531361898509)) (node (lf 64324987297813) (lf 136353267253326) (lf 64324987297813) (lf 64324987297813)) (node (lf 132506252353737) (lf 1044957718626762766) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946281) (lf 127552744914956) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 253975) (lf 13423370312) (lf 253975) (lf 253975)) (node (lf 16845889707) (lf 1135043453861691420) (lf 16845889707) (lf 16845889707)) (node (lf 680011) (lf 950357389050527782) (lf 680011) (lf 680011)) (node (lf 134705544077493) (lf 8781496937186935144468) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1026919682161262724) (lf 1144037461594194016) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 869299194305118384) (lf 1080973873275338824) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876131) (lf 950367286131720252) (lf 1876131) (lf 1876131)) (node (lf 1139548161054572732) (lf 1044942876427747396) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 1597579) (lf 3293443) (lf 6789194542823244169252) (lf 1597579)) (node (lf 31338833158153) (lf 864770297587531792) (lf 31338833158153) (lf 31338833158153)) (node (lf 14295801989) (lf 9371810779537410097204) (lf 14295801989) (lf 14295801989)) (node (lf 15906709733) (lf 1062972121565462608) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476885643) (lf 3350935) (lf 101166478721066) (lf 11476885643)) (node (lf 4362477585) (lf 13825065000) (lf 4362477585) (lf 4362477585)) (node (lf 1062970472298741900) (lf 1044951121154342920) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 1941613) (lf 6936804508817045258248) (lf 1941613) (lf 1941613))) (node (node (lf 97317584773263) (lf 3408249) (lf 8707908139066776682552) (lf 97317584773263)) (node (lf 9002857885867424759972) (lf 1008893184392282140) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8117540287063797563540) (lf 1062972117538930708) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507057856721) (lf 8560081961807954444302) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10551960965571011592206) (lf 116559171977244) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12685058221) (lf 9371756724247253647390) (lf 12685058221) (lf 12685058221)) (node (lf 6510321749) (lf 1071979318270083114) (lf 6510321749) (lf 6510321749)) (node (lf 13872496543863466033208) (lf 801732003874881574) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 11074084997) (lf 3375377) (lf 9002857874867945439268) (lf 11074084997)) (node (lf 130304007577771) (lf 927836090902626320) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729259970569) (lf 8265069192104676802624) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 15839518828) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731940485) (lf 3457353) (lf 7674674293757002055728) (lf 9731940485)) (node (lf 131954281685136) (lf 17047060606) (lf 131954281685136) (lf 131954281685136)) (node (lf 8781650092016033906830) (lf 950360685840629772) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980517101) (lf 129751499767816) (lf 16980517101) (lf 16980517101))) (node (node (lf 7674638256168252833928) (lf 3441023) (lf 8560226103384309628990) (lf 7674638256168252833928)) (node (lf 4362543157) (lf 131952938975260) (lf 4362543157) (lf 4362543157)) (node (lf 1777815) (lf 116012436684880) (lf 1777815) (lf 1777815)) (node (lf 16846315699) (lf 134149948997646) (lf 16846315699) (lf 16846315699))) (node (node (lf 106113677910161) (lf 139648916504616) (lf 106113677910161) (lf 106113677910161)) (node (lf 1040447) (lf 1135006070465789992) (lf 1040447) (lf 1040447)) (node (lf 1843423) (lf 1071979318672736304) (lf 1843423) (lf 1843423)) (node (lf 8523849851) (lf 828759099197292592) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 13355786375) (lf 3522847) (lf 7674638259462424887334) (lf 13355786375)) (node (lf 6936768500368374268044) (lf 9298239956233342550032) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107132035209) (lf 9150593976835685220424) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642281) (lf 765699906710355976) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 113810124972175) (lf 3473761) (lf 8707800048277673082928) (lf 113810124972175)) (node (lf 29140480991253) (lf 138551351017536) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027448465) (lf 1004392886386851854) (lf 14027448465) (lf 14027448465)) (node (lf 140203907735783) (lf 6494001588452941152268) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10182836931262867980292) (lf 1597468) (lf 8781713156148537688168) (lf 10182836931262867980292)) (node (lf 136352328261812) (lf 1117005965339246620) (lf 136352328261812) (lf 136352328261812)) (node (lf 8120901705) (lf 1004410480049553444) (lf 8120901705) (lf 8120901705)) (node (lf 139104664576213) (lf 9002758786880050085908) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1400995) (lf 1144021520621748288) (lf 1400995) (lf 1400995)) (node (lf 1441187619047669808) (lf 1135030259721961512) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 843877) (lf 950367285863284792) (lf 843877) (lf 843877)) (node (lf 68726792364093) (lf 855785095008075832) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 110510650499205) (lf 3326257) (lf 8781505954281794551846) (lf 110510650499205)) (node (lf 4228210727) (lf 10603528222) (lf 4228210727) (lf 4228210727)) (node (lf 15906463941) (lf 950340894362599432) (lf 15906463941) (lf 15906463941)) (node (lf 1117024664621465800) (lf 90169080578056) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 26939175837705) (lf 3309933) (lf 9002857882564526833714) (lf 26939175837705)) (node (lf 134702591025331) (lf 131955623329876) (lf 134702591025331) (lf 134702591025331)) (node (lf 8855446076609906933904) (lf 14161133582) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129856913457) (lf 747685508603494414) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 86871553228934) (lf 15033720928) (lf 86871553228934) (lf 86871553228934)) (node (lf 1126004373065187498) (lf 864777994169024542) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1827037) (lf 1004406082137194534) (lf 1827037) (lf 1827037)) (node (lf 9150688575524852891828) (lf 104463537258516) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 15436406946) (lf 9663905808) (lf 15436406946) (lf 15436406946)) (node (lf 869298094524989600) (lf 1117005968829251662) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1892515) (lf 1071972722408276028) (lf 1892515) (lf 1892515)) (node (lf 2089087) (lf 1062977066146562152) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 115457101795695841518534718) (lf 15839002732) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 105562780467216) (lf 22542605918217) (lf 22542605918217)) (node (lf 1613893) (lf 1117015864433901664) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 1071972722542493758) (lf 1876069) (lf 1876069))) (node (node (lf 109960827576454) (lf 3326259) (lf 114360350015526) (lf 109960827576454)) (node (lf 7449436175) (lf 113260301500446) (lf 7449436175) (lf 7449436175)) (node (lf 15906611409) (lf 950350789967396872) (lf 15906611409) (lf 15906611409)) (node (lf 7449960491) (lf 8707610875103090622472) (lf 7449960491) (lf 7449960491))) (node (node (lf 10035389073414974177288) (lf 3457393) (lf 134152364916786) (lf 10035389073414974177288)) (node (lf 134702322573461) (lf 136354475212896) (lf 134702322573461) (lf 134702322573461)) (node (lf 1990867) (lf 1004392886789505044) (lf 1990867) (lf 1990867)) (node (lf 62129454063665) (lf 1071944681774759950) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10671579275) (lf 16912449571) (lf 10671579275) (lf 10671579275)) (node (lf 1548349) (lf 1116979577059868702) (lf 1548349) (lf 1548349)) (node (lf 1827019) (lf 1062965521677123622) (lf 1827019) (lf 1827019)) (node (lf 991351) (lf 747687708834709540) (lf 991351) (lf 991351)))) (node (node (node (lf 1409359877) (lf 3211529) (lf 6789203550022498926628) (lf 1409359877)) (node (lf 57727649128457) (lf 6641539514444890226704) (lf 57727649128457) (lf 57727649128457)) (node (lf 98531217785703672605851654) (lf 9150593965840568942644) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676933) (lf 1062977070374420584) (lf 15906676933) (lf 15906676933))) (node (node (lf 15944059559941) (lf 3506497) (lf 8560226092389193351210) (lf 15944059559941)) (node (lf 62125695639569) (lf 16912449576) (lf 62125695639569) (lf 62125695639569)) (node (lf 100949364644900102929465358) (lf 1071979315988381704) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1639378441600868458) (lf 7010609499510527197192) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 114908697043081) (lf 3539321) (lf 104466221613116) (lf 114908697043081)) (node (lf 4228325427) (lf 98959536488476) (lf 4228325427) (lf 4228325427)) (node (lf 974937) (lf 122606553661476) (lf 974937) (lf 974937)) (node (lf 1085498367919587504) (lf 101164599672846) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 88521357615247) (lf 138546787147804) (lf 88521357615247) (lf 88521357615247)) (node (lf 139101174472877) (lf 8265096195010743402526) (lf 139101174472877) (lf 139101174472877)) (node (lf 8389369885) (lf 1004403883784994864) (lf 8389369885) (lf 8389369885)) (node (lf 136905775456441) (lf 936839992696242214) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 11074183301) (lf 3277077) (lf 114360215797796) (lf 11074183301)) (node (lf 130303739125901) (lf 9150395787665754980368) (lf 130303739125901) (lf 130303739125901)) (node (lf 99135754527527676485877768) (lf 8265096213702441074752) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911047) (lf 16376389748) (lf 16040911047) (lf 16040911047))) (node (node (lf 1140973579) (lf 3539279) (lf 7010609521500759752752) (lf 1140973579)) (node (lf 16308936883) (lf 123157382692916) (lf 16308936883) (lf 16308936883)) (node (lf 62128917192783) (lf 1044957718492545036) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980484269) (lf 7010402336126691033100) (lf 16980484269) (lf 16980484269))) (node (node (lf 10403094675) (lf 9664225296) (lf 114362363281476) (lf 10403094675)) (node (lf 8120639529) (lf 954868679756480540) (lf 8120639529) (lf 8120639529)) (node (lf 2023647) (lf 130856850292846) (lf 2023647) (lf 2023647)) (node (lf 68727597867061) (lf 828750302298963988) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 123156108132496) (lf 131954482970736) (lf 123156108132496) (lf 123156108132496)) (node (lf 140200686117023) (lf 1080969471201902632) (lf 140200686117023) (lf 140200686117023)) (node (lf 12986944728738600517712) (lf 950362887414054962) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17114833147) (lf 1044931881311469616) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 13356032135) (lf 3309861) (lf 96768163708966) (lf 13356032135)) (node (lf 8707709976289488437388) (lf 1409052) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8560262138234951729288) (lf 9298239993616737894484) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751456828358694338600) (lf 936836692550746120) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 927820697673220230) (lf 3228003) (lf 8781695110963702595632) (lf 927820697673220230)) (node (lf 64325524332597) (lf 131954818023496) (lf 64325524332597) (lf 64325524332597)) (node (lf 132505178595473) (lf 950357387439915022) (lf 132505178595473) (lf 132505178595473)) (node (lf 9372026984762366017742) (lf 97865930522636) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 116558232961156) (lf 1409187) (lf 134156391448686) (lf 116558232961156)) (node (lf 12685041835) (lf 1080987063388209180) (lf 12685041835) (lf 12685041835)) (node (lf 16711950553) (lf 1071972720797663268) (lf 16711950553) (lf 16711950553)) (node (lf 139104933028021) (lf 6936777493816350752788) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10773348921001831055364) (lf 1144024269602144328) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 106115691389089) (lf 1135043453861691432) (lf 106115691389089) (lf 106115691389089)) (node (lf 876611) (lf 1062972119954849848) (lf 876611) (lf 876611)) (node (lf 14020088509751603462204) (lf 1098979474886524984) (lf 14020088509751603462204) (lf 14020088509751603462204))))) (node (node (node (node (lf 1335429) (lf 1148555359906676926) (lf 6789149506826970382372) (lf 1335429)) (node (lf 57727649128487) (lf 123154966773776) (lf 57727649128487) (lf 57727649128487)) (node (lf 14295834821) (lf 1144050656337707128) (lf 14295834821) (lf 14295834821)) (node (lf 7047258149) (lf 950373883738456132) (lf 7047258149) (lf 7047258149))) (node (node (lf 2885787659) (lf 3506487) (lf 129753513033766) (lf 2885787659)) (node (lf 7449600015) (lf 136350046027806) (lf 7449600015) (lf 7449600015)) (node (lf 14832672909) (lf 1004399483054063624) (lf 14832672909) (lf 14832672909)) (node (lf 15906726059) (lf 6789194527430081380360) (lf 15906726059) (lf 15906726059))) (node (node (lf 79724190736521) (lf 3424627) (lf 9002857885863061717048) (lf 79724190736521)) (node (lf 101716973625493) (lf 138554572243056) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726248130400632900) (lf 950357387842568212) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312604388730732592) (lf 8707610878401625505806) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 33537050976269) (lf 17046683683) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570810909) (lf 1008900885134966814) (lf 68723570810909) (lf 68723570810909)) (node (lf 2056403) (lf 14161330214) (lf 2056403) (lf 2056403)) (node (lf 16712130791) (lf 846766900637040676) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 2483134469) (lf 3391755) (lf 6936804524210208047140) (lf 2483134469)) (node (lf 1342130965958639626) (lf 810727101253877776) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 15503843527) (lf 9298276004821570879540) (lf 15503843527) (lf 15503843527)) (node (lf 15369543845) (lf 15570985064) (lf 15369543845) (lf 15369543845))) (node (node (lf 1206980094371930122) (lf 3195205) (lf 129753781469226) (lf 1206980094371930122)) (node (lf 132504104607917) (lf 13423181896) (lf 132504104607917) (lf 132504104607917)) (node (lf 131405666967751) (lf 1004380791624548364) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175177963) (lf 103363220307976) (lf 16175177963) (lf 16175177963))) (node (node (lf 114909770817673) (lf 3391869) (lf 8560226102284798001212) (lf 114909770817673)) (node (lf 11437260579666500304918) (lf 116553870016540) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 974919) (lf 116010289201200) (lf 974919) (lf 974919)) (node (lf 1085497268139327664) (lf 104463134605326) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 105014166282383) (lf 927831144039825438) (lf 105014166282383) (lf 105014166282383)) (node (lf 532543) (lf 9298167906335885885470) (lf 532543) (lf 532543)) (node (lf 1810645) (lf 1004410480854859824) (lf 1810645) (lf 1810645)) (node (lf 1121531563521933528) (lf 1098969579281874982) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1105927) (lf 3440925) (lf 134151425392676) (lf 1105927)) (node (lf 103915728511117) (lf 8265006115321614434320) (lf 103915728511117) (lf 103915728511117)) (node (lf 119311039013061) (lf 9150593972437638709312) (lf 119311039013061) (lf 119311039013061)) (node (lf 9076870068535266164902) (lf 7010393326728413020168) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5301739535) (lf 3359063) (lf 9002857881465015205936) (lf 5301739535)) (node (lf 33538930286643) (lf 139650057355316) (lf 33538930286643) (lf 33538930286643)) (node (lf 53331750363153) (lf 1098994316951322636) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523751535) (lf 738678309214519308) (lf 8523751535) (lf 8523751535))) (node (node (lf 1220629) (lf 711647910458277904) (lf 8707908152260916215888) (lf 1220629)) (node (lf 66524816023593) (lf 1135012667535654940) (lf 66524816023593) (lf 66524816023593)) (node (lf 9076798002143725928598) (lf 1004393987374891044) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 112434676557187077582389300) (lf 10738630676) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 123158188531856) (lf 1135014320561684532) (lf 123158188531856) (lf 123158188531856)) (node (lf 35738356260921) (lf 1117002666804314152) (lf 35738356260921) (lf 35738356260921)) (node (lf 1585320401457315920) (lf 1098994319501459506) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17114816755) (lf 11812470832) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 40134926016521) (lf 3244331) (lf 8560118003799113007142) (lf 40134926016521)) (node (lf 7449485355) (lf 13825064988) (lf 7449485355) (lf 7449485355)) (node (lf 1695947) (lf 9372063005305799114848) (lf 1695947) (lf 1695947)) (node (lf 136905372803301) (lf 10738532360) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1187857) (lf 3228009) (lf 9003074054247129382960) (lf 1187857)) (node (lf 33538661720085) (lf 116562057658446) (lf 33538661720085) (lf 33538661720085)) (node (lf 16175079633) (lf 950363984509779982) (lf 16175079633) (lf 16175079633)) (node (lf 1144046262788341966) (lf 104463000387596) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 116560313360516) (lf 13087703092) (lf 116560313360516) (lf 116560313360516)) (node (lf 12819259547) (lf 1117024657037197340) (lf 12819259547) (lf 12819259547)) (node (lf 761931) (lf 14966620196) (lf 761931) (lf 761931)) (node (lf 139104664461525) (lf 7010591491709087449108) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 810742502000967812) (lf 1080987068958376032) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 106115557105825) (lf 1080962878159061044) (lf 106115557105825) (lf 106115557105825)) (node (lf 1925349) (lf 14161477688) (lf 1925349) (lf 1925349)) (node (lf 139104127525053) (lf 1098981673909780540) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 1335431) (lf 3227907) (lf 8781397866791225835556) (lf 1335431)) (node (lf 31339370061861) (lf 139647641436176) (lf 31339370061861) (lf 31339370061861)) (node (lf 117111478853765) (lf 8265006135112823734324) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564549) (lf 1098994320709419076) (lf 7852564549) (lf 7852564549))) (node (node (lf 10403045515) (lf 3244349) (lf 8560081977201117233194) (lf 10403045515)) (node (lf 4362477609) (lf 12080021544) (lf 4362477609) (lf 4362477609)) (node (lf 1062963874826322060) (lf 950362884595482632) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16846250155) (lf 8781442887394336833544) (lf 16846250155) (lf 16846250155))) (node (node (lf 88520417992841) (lf 3277173) (lf 8560226100085774745656) (lf 88520417992841)) (node (lf 134702859460773) (lf 139654889193596) (lf 134702859460773) (lf 134702859460773)) (node (lf 134705007206549) (lf 950367283447365652) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507192074449) (lf 93468018163726) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10478164998020038606860) (lf 4496621596) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953559221) (lf 8264952079822667284510) (lf 12953559221) (lf 12953559221)) (node (lf 2056347) (lf 1004407181917274154) (lf 2056347) (lf 2056347)) (node (lf 2039929) (lf 11007164452) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4630814725) (lf 3260685) (lf 101166076067876) (lf 4630814725)) (node (lf 97318390292645) (lf 1134986279256391696) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729796874311) (lf 8855337980866691924032) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274567) (lf 1099008065611399276) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731940491) (lf 3342661) (lf 97868346441776) (lf 9731940491)) (node (lf 131954281685164) (lf 16107536496) (lf 131954281685164) (lf 131954281685164)) (node (lf 8191291231262545068174) (lf 1004393985764278284) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104396091621) (lf 114358336749576) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7674566190327676371080) (lf 3359103) (lf 129754989428796) (lf 7674566190327676371080)) (node (lf 11437512784544570589206) (lf 138546786926620) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 1777875) (lf 116011094507580) (lf 1777875) (lf 1777875)) (node (lf 16577896691) (lf 8781713106670514438158) (lf 16577896691) (lf 16577896691))) (node (node (lf 8191210140627843104910) (lf 131952334995496) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523358271) (lf 900818886352863272) (lf 8523358271) (lf 8523358271)) (node (lf 778319) (lf 1044957720908464176) (lf 778319) (lf 778319)) (node (lf 1121531562716496056) (lf 1044928582776586282) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 9597689991) (lf 3440927) (lf 6789194543922755797030) (lf 9597689991)) (node (lf 130304812884133) (lf 8855446040869469945872) (lf 130304812884133) (lf 130304812884133)) (node (lf 119310502109321) (lf 9298239982621621616704) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642341) (lf 7674485120582419595272) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 87420906365067) (lf 3375457) (lf 104465416306736) (lf 87420906365067)) (node (lf 33538661834789) (lf 123158187999296) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027448521) (lf 116009215311886) (lf 14027448521) (lf 14027448521)) (node (lf 8523735119) (lf 1044923083876270092) (lf 8523735119) (lf 8523735119))) (node (node (lf 29139004465157) (lf 1080971122617221136) (lf 129756331606096) (lf 29139004465157)) (node (lf 136352328261812) (lf 1144024264971190300) (lf 136352328261812) (lf 136352328261812)) (node (lf 8120901717) (lf 1004406082002976804) (lf 8120901717) (lf 8120901717)) (node (lf 139104933028083) (lf 9002749779680795328532) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 417827) (lf 1008913531800387648) (lf 417827) (lf 417827)) (node (lf 11806208975238779568176) (lf 1117009263874179112) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1013431976714764448) (lf 1004406083345154104) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2056427) (lf 1098976176351641650) (lf 2056427) (lf 2056427)))) (node (node (node (lf 9740205152083120300038) (lf 3211569) (lf 8560136018197622521894) (lf 9740205152083120300038)) (node (lf 4228259855) (lf 16643981340) (lf 4228259855) (lf 4228259855)) (node (lf 14027415749) (lf 1004379691844468744) (lf 14027415749) (lf 14027415749)) (node (lf 1117024664621465828) (lf 6936714436824497684488) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 26939175854089) (lf 3195245) (lf 6936804531906789441586) (lf 26939175854089)) (node (lf 103916265447603) (lf 138552290541646) (lf 103916265447603) (lf 103916265447603)) (node (lf 123709085524113) (lf 1062972117136277518) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129856946257) (lf 130851279847436) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 188423) (lf 13826023502) (lf 188423) (lf 188423)) (node (lf 12013887643) (lf 1144050653250650140) (lf 12013887643) (lf 12013887643)) (node (lf 1007691) (lf 950360687585460262) (lf 1007691) (lf 1007691)) (node (lf 9298276040563618513108) (lf 9002857866071852417044) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 8412526040113556504708) (lf 1144037463741677664) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 869299194305118368) (lf 1117002670294368328) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1925351) (lf 1044951124644003900) (lf 1925351) (lf 1925351)) (node (lf 1139548160517701820) (lf 13154648132) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 1335443) (lf 3318163) (lf 6936768495413189017636) (lf 1335443)) (node (lf 57728185999397) (lf 1080943082922541072) (lf 57728185999397) (lf 57728185999397)) (node (lf 15369543813) (lf 8855364995867386429492) (lf 15369543813) (lf 15369543813)) (node (lf 16443580645) (lf 1071979320820219984) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624500363) (lf 3375425) (lf 103365502009386) (lf 13624500363)) (node (lf 7583834161) (lf 14227767336) (lf 7583834161) (lf 7583834161)) (node (lf 1695823) (lf 1044957718224109576) (lf 1695823) (lf 1695823)) (node (lf 68727060930667) (lf 8560117987306438590472) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 114909770817679) (lf 3424633) (lf 127555697705016) (lf 114909770817679)) (node (lf 9002857885867424759956) (lf 1080950779503951900) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834406036) (lf 1071972719723921428) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507057856689) (lf 8707655914397899292686) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10551960982613777399830) (lf 116561319460892) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16980091061) (lf 8265006123018195828766) (lf 16980091061) (lf 16980091061)) (node (lf 8389402717) (lf 14161362986) (lf 8389402717) (lf 8389402717)) (node (lf 113643491687329514818043960) (lf 828753601639153702) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 13221568645) (lf 3440913) (lf 103365099356196) (lf 13221568645)) (node (lf 103915460059301) (lf 1080958478233501712) (lf 103915460059301) (lf 103915460059301)) (node (lf 57729796874249) (lf 8855365002464456196160) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577798375) (lf 1099009165123027054) (lf 16577798375) (lf 16577798375))) (node (node (lf 11611021453) (lf 3359055) (lf 8560118009296671146032) (lf 11611021453)) (node (lf 1080969475564863632) (lf 105565196386356) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1712209) (lf 1004403881369075724) (lf 1712209) (lf 1712209)) (node (lf 139104396091565) (lf 130851011411976) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1204243) (lf 3473791) (lf 8781587032269226901566) (lf 1204243)) (node (lf 3825639465) (lf 136350985551900) (lf 3825639465) (lf 3825639465)) (node (lf 1728711) (lf 122609506451536) (lf 1728711) (lf 1728711)) (node (lf 9224480056519836713138) (lf 738678309751390228) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 123705863954577) (lf 109962706837576) (lf 123705863954577) (lf 123705863954577)) (node (lf 8523341855) (lf 1144013269854748712) (lf 8523341855) (lf 8523341855)) (node (lf 1827023) (lf 1098994319367241776) (lf 1827023) (lf 1827023)) (node (lf 8389615731) (lf 846773497706807344) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 10134610055) (lf 3178789) (lf 8560081975002093977638) (lf 10134610055)) (node (lf 8707709976289488486564) (lf 9298275985030361579536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107668906121) (lf 9150593980134220103758) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129453998121) (lf 792721504474628104) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113810124955787) (lf 3490145) (lf 8781587024572645507120) (lf 113810124955787)) (node (lf 64324987412517) (lf 139650862661696) (lf 64324987412517) (lf 64324987412517)) (node (lf 123709085573321) (lf 950350790370050062) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192058063) (lf 7674638245168773726220) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 83418980840616371454885892) (lf 10940039198) (lf 129757942218856) (lf 83418980840616371454885892)) (node (lf 12819341491) (lf 1135020364117164060) (lf 12819341491) (lf 12819341491)) (node (lf 15101272277) (lf 950373881590972452) (lf 15101272277) (lf 15101272277)) (node (lf 139104664576181) (lf 91269397528596) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1466531) (lf 954873085252239432) (lf 1466531) (lf 1466531)) (node (lf 1441187618913452080) (lf 1144037459110920232) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 876645) (lf 950373882933149752) (lf 876645) (lf 876645)) (node (lf 14020088513050675347548) (lf 936849888300892216) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 79174032212100) (lf 3162419) (lf 104464745218086) (lf 79174032212100)) (node (lf 2886000655) (lf 11544018974) (lf 2886000655) (lf 2886000655)) (node (lf 13624713357) (lf 116009215262728) (lf 13624713357) (lf 13624713357)) (node (lf 1117024664621449416) (lf 6494001586253917896712) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 44531361882121) (lf 3342701) (lf 103366038880306) (lf 44531361882121)) (node (lf 103915996995749) (lf 136353669906516) (lf 103915996995749) (lf 103915996995749)) (node (lf 696403) (lf 14966439950) (lf 696403) (lf 696403)) (node (lf 62129856716849) (lf 792721504877281294) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1269787) (lf 15033983072) (lf 1269787) (lf 1269787)) (node (lf 1126004373065187482) (lf 900806791724859422) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1810643) (lf 950363986120392742) (lf 1810643) (lf 1810643)) (node (lf 9298262528114529304756) (lf 114359142055956) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 126455045701766) (lf 86871082516496) (lf 126455045701766) (lf 126455045701766)) (node (lf 565315) (lf 1144027566593523790) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 1098994320172548156) (lf 1990891) (lf 1990891)) (node (lf 14093884496544902529118) (lf 1071984265401319528) (lf 14093884496544902529118) (lf 14093884496544902529118)))))))
set_option maxRecDepth 524288 in
private def p36461 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22ac42e52d99fb63fbc1758f8ea5af16ac27885d4a5ab0ef440052d385e240b2968c92111194b3e3c7878b0c094b361be927ca48349040cf52cb8f7a0e3491e52c98b5a4b1e3e687f4a58b227c453893911c2214c46f819f0ae6172a93bc389248548f61d992772501245691e89368e9f1d3c44b891912294b0e2e083c7036a165c4065299a532214a960c4b10dd54afe3e887cf0c094a4e28387cf0e7d216e42d929307b54af62e087d30792204a95dc0dd096d4ae628185af0a3d4ade281851e8a37103c28d52b5914e49340d052b38c3a1b227eecfdd07aa3f02958c2b71f794abe281851aa55b238446f52ab8b4a48da044c17b085a153a043c08700120222954c5ad0fe9494633792508f7318f430e87b8a54f16ec06581a2a54b14a42e552a389de174a3b5c75b0ed61812950c29f07b94a7e3c685c10eae1d8c3e3929ea4af13fc92b529f90164a7636c86dd0c094a6e2da917111ae24e4429916ca4c316e493052999272235a930c5cb11ae24e4429893724c149ee2de927a912322ac4485297a2e20f6494ac8df2527238445352918ad219cc3db528f8b7a159c935528d91ae4a2e49c8936a5131ef48b888d7127224dc93e52878f9a4a162d986bd0fed4a0e3de92818b721e241d98800a4ff06242e1917506fe05e4165527d8b721e241df8800a4f7158c2d485d6a4f3200493bc9371272227c1ec52758d9e200a939c78924c949c62de9258a4df0a7c1ed526d885211a28c5d18b0fc524ce498892e919b24cc4668510a4d716ac2eb48cd92422332934c5a524cf13fc2a98511232645c2932c5b90f7a48e44009263925e24c449d5261833e14cc400525f90a624e446b85caa4bb1f4c3c6925b8b820f1440652598ace492292bc511119a24844278194a4ab18f440552538fc6172c8c5d18b125d49463c685c10cd218143e886d91015493e3a087e2a49b238442d524ba31a0652426c931109949262d685d6a48f15343d9524591be23844925243876245dc920c3d9247f214c91ec939113d48ee2e0878d101948e63de87e2a46f06048bb8195246b214c49c884aa35f16f48d752338f1a48c63b6922f8ac61eca0f3c03703cd48b62d7840f0a3948ae04a91b28c9b1934325854ea4531a543745227a4161ce401086048403076c3268200a44b18ac28c8780a447187433b52218c3e19da90fc113018523fe47f8860a3cf192437448638722479c431449d8c921a5424e521d8e3e18743218676a43718ac3bc52198d12099290bc64323a94856071921380be153a8d1c5390a76468a44cc9011131484631e86e8a41f16a428f520d813208d2206c3ff0819482e0ef82fd0e720b2a45ac8d5116948260a4920780820592247c48f0b3148161f282bca3f31bd48fc51db8dea476a901c42d0045480604780b0a3ff0ffc286840aa3fb063c8fb51fb83a2186417881e4a3f31a0c35151f7811a03cc05451f58ac2153a8f9c61f0cf147c6024851902d91ee638886788403019c10047b18f6214ec3dc48ef923223ba8f7c18d0316008a419c92b106547b62ff86e8902b205400351eb83160dfa8f4c6290d91479e48c8896a3cb1bf433151e3923223e2489c913125623b28f0c3ff0c2e143420651df891a11f42cc487f925221fa8eec5930931476e34186350d4647662f588f5125223923f9c7f30b061fea8ebc63d0cf1245e31e8676916722cc480891684ab0764021825503dd475603081fe91ff24ac43b4823904623fa8e9c08f236208ba8e8c1d9009618bc0fa51cf8c220ffc018840d0e9a1aa2346c5eb104623aa345c68b0d1a16628e6c6890dd1472e39c8778a39307648e381f30bda17bc24e51c78012002c0ff85f70469244643f89291221220e34782349037206c44151c590da20c2424c401009618bc210481f903e2122436c92910d912760ff80130469125e24e8581092d470e35491c1816246fe47e883991aa20e28dec8352377246445851b983b2012c31781f2a36f23e48dac91910c5239e30a803303d1206640c88e70bd546ce34a8234a3631a94436892911e946be2d4855f0ba946b649c885297c3189c3f840eb8a6a215c49088d081d303a400980ea94bf1ce4182877c94ab291c52a874d14bd2f565f18be10e8a2f528d5c7390c3e1dda8d4c6490d121bc28d3c7850f4246961ee891f1242228a8d1c5bd0ba2202c2c984b4917b242445e51a18b7a159427b85d48cff2a14546865b151d19f633f85ed0cf9467e2de85030abe153a73cc20f040639e28cec5bd0ace175a8cdc5bd09b211bc25b5199812a08ec061444b88aa112c2a7511d8d2a1baa34bc6970469430686087070e0a4472860d0bf0e0243028cbc383232b1f5c3ea860488d7061c011446588d614e423246938d261a442cc519391b2464649888caa31f061c050518d909a462e49888d8918b0e241a583d6904b209446251878aca16f426f91870b02174a296c5330a5a20028c4c5bf085211bc26b84b6a30f10a42de84df096d46163e9880ea30716f427485ab0ba546063e687f8a2ff11bc24946ef9cfe3a3c1098e928ddb1bbc2fb86eca2fb20041bec85b11c225021bdc37d0b2e0dea8bdc179030a06ea8bcc61f0ce91ace35986c30c0945de2dd818122e545d60c481b4a2e70ec48b651718b6a154c2ce85caa2df2b6c19e8acaa2db05d40cf516b82920b2a8b4c1d103cd) (ReplayFast.packedGroup 6 0x4b9a981c91507b91f2e0a792b68f931f2c3e486049177248445d52bba7261ec293ac5ad118949862d6931aa4b3194439651a78f42246c49bc9390b7224dc4004bf78b7a49225fac34326ad220648c8880938349143d049bf8b7249d2465d2610a52149c8be48c58b7a06fc981410b80de042a444c5c30852138495d4853817a008a1a4c88903360d242de85ad10a649642b381c509e2174a429c853152a2ab499c8889069216b40cd88c5137e159433e88cb17ee302c32f835b056e42fa465c853069222240cd85ad155a23144df8565056e232a4dfc5bd0bae174c0e2813309ee2ae4465c67d152a4ce441f8bf50cc20d6c85f48c5852e2a52429ca95155a4ce444483490b5a16f40cd87cd26364e7429d85510abe469c14b8853073e1fd43fb875f0ee22ae455e880b06b61c4438a90bf0cc227044df929c90a70ed455c8aab118a228449888cb10a62aca8d3c3491112066c2d6939d0aa24c6c54a8aad26720a5c55c83b9234e1984557539d8b7a175c2e9937789f6071299cc34f15714a8e2de92a2a56316ec99c488d90ae24844469354907f1974875410ba6ee042c45d8921107d214e2d292b086930d2455a451f8ac6147a1a4c889155a214c54a8349273a154c5598aab0b624e229cfc343054a0f729cec88924be2ab292bc15b24ad497e2d0818124bd49de3c687b2a4bf16ec92f917286930d2493b539b82b606529b5c2e105b60652429cab511122ab454a936b10a6302c15283b52735207600388d510394e6e2d081810b764b7c9ccc34307b9214e4448aad030216ec3e68a95068645cc4298939113e4d5c1c39284a72f235c49c885322ed46ce0ee91b2a72b06342398598a6d722245568a95069e0ed49b553938e221fca8b6c5bb077e45b29c8c2a71f9d4e3e3c383470f4122ae2d081810b7622ac9c6c8d7270724e442993098b764c22958c4ff02b61d2c28848ab8ab6172a444c889256229fa421c8ab10854ac62d68a95155a4ac49c4938306922aaa9c5ceb91cf6082474448bf927222fa9c1c5bd256249642d6938906a606fc9c18aaca7131f341cf87670fe94ac65568a9506864ac29c3c03b00fd4e0e9c18a94a70b0a941518a3ea5632a54556835b256206fc9c1c297056a4312958c5ad0b7a2a5495885d909f60a5c15a8fbca5632a5414b92b0a6ff16e43c2937e910707744415381877a4d529bfc6cf0e1a20149b6d28b120522264448a7ea54b1ebc9499250911322241cf936d15564a9455a537d8af615c40ca52a5955a2a541a487cd26fa48ec9528abca6fb0d2495283c91579147e281851ea6f714a42938336a6f313fc2ab815b0e961694288451b8a06146a916c50324594dde330855d00de10942628446a6eb238c9b9c8a907bd4db64448aad073e0e1c54a8aab156a4db455c5371875e0f5a9b6c5b506924db29b7c5b5260e4a549a1536da60e237c47088a726ad4dae14b931e920f242448352478a7a491a9b4c5b30d7a1fc2831c78f0cd21eba828c54f0f5e19cc2194f0ba0a23c2c1439062a6cb16cc3f8488991124d9453f53678cba1e8298fc5b5263d4d9655687cd079248ec0c4837f03be0e041ad8a95068617041d781f920da12748c25363883e01329b0c5b30b31222655e888915594d7614b83b707b9147e3b2851e911322241d9935c9113222454a52a587664a92444c5a106860ecc444535f913e0f729aeca95052e1e241a185b90f9a4a1460286cf07ba245440252a58b4222262dc8789052e07e41ee889f114e24e4470888911be4a9419b535b877a4d6a377d05f04521bba9adc1f90532416a9acc5b30fed21d64558874a6af0a5c1ef5353869e4d4a475c5eb028623ac44e8886a6ab07e419b531fa63e4c1a9a9c29707b94d4649f8873921221ca920c5bb248124be3ce891d923a24ba95ac5bb053a032c95a83daa2fb16e48be532fa65e1e7293cc5b924f14d3e3a087f4a4a71ef4929534d82c605840115253871e1d1c929534b8b621fe29a4c46f0b314d1e2ca849aa68b1d74302534386964d061c483d8a60b16d42cf87bd26094cfe0ad85a50e96495a48ec9311239214642888e1126945f68be819ea61f1704987533d8b0616141bf533b89fe1d142885339833e4cde91f83dca66b12c40745333922a0f6a998c5bd26054cbe8c8891ca65b1d2c3ce532b8f0a4992929c5b50ab6167c929532992722222993d28b12354c9621288cf9272233c29a53238f221e4c302532191260e5298fd29507b94c762bd927ca63716f427a85650ba54c6616b8f8c915322ac4545317853a0f7298ac93f1187242446153138d7a13cc24c53118e824b1a987c7c710194c363b985b10fe94c2e1d783d8a59b16ec1df92cca6130eec8b653078ab616842e5526b8b7a49aa982c801251a172a981c4fb0bb14c061ad8fe882870cc419b814305854bfe2e183c922e94bf62ae92fb8cb61e8297cc5b9078249d22e3c559099a171a97bc0dd23114bd62838598a5e7190c33c52f18dda351a977c7bd24f94bb62d992c787364b1a96ac5b90f124b52975c53d25c14ba635687cb0fe14b9e31181f0a5c3170c97052cd8f7a4b348b652e58ab2133c2e452e38a8e1534970c3c322e9147e2d8851ea5bf227c453893911c2214c46f92a5033d4b761dc85b90d9e0a7c1ed889f1272214c49b819f0a66201296dc6cf0e19483e281920e90bb)) (q (ReplayFast.packedGroup 6 0x16b49c4548d81960682a45c5f90ef1522642e8926a90f51f48c6d18d0b9552164929483a55a172aa40c093018551fe45c879ca70310a425a5307a7024c1a9d0c34127414fa6426893327d14e0645c88bb270151f60c08194a8f74ab42e646ad8d6e1ab2a3cc78b0e7d51de2ca8498a8eb18ac21053f5a7ea1442a39c4210c4e1262a38c661271d51be2d986bd289124a62128928a8db512c3fc546b8f9a0e7c3fc517f89b645faa34c439087a3adaa33d2990b9151963e394638f1a202aa30c5c30a9214fc40981a90b31517e3c493ec8f0310943c051ab863646ac192545d82ea4fe2a2dc6cd0952129c29894598af20672a2bc4ef0bb1474e2af91d2a8ab159427a85daa8a7101c3a092aea8a318f4375532fa65e1442a27c4a3262a1ffaa26c54d0369110e45d8442a897164c24d54498f9a1fc2a1cc7bd0f0a50e2494c0cd1251511e1e49442a88b00540b254438fa62032a20c7c90b3150fe3e68598a87b1ef43ff543b8a661e72a1cc6cd0ffd50de01f8039092d50d62c984992867124c0228420a8630104061542f88e21812a15c8bf251650aaa16d3790e964cbaa15c4a3285315dc3ff54278af62002a12d1ad25164c7698e916ca84716ac98d54218d061824332941f8d4a507646988eca8371ef4a0cc7850ffd0de61bc8598a82f032c1e081a306fa2002a0ac5f90eed504e04c91b2a8231a74385540f8f0a2002a06c6d710091f2e3a087caa81710a425b54098f0a4c12a03c425094950162388598a80749340d154018ace174a9ffc5390ba54ff60c481baa7f716743a291712326143a3f4c7e90b314fe62d085cb03024fde46b91ad03394fd68c888d90b954fce254931510052096412890aa7e305e401153ef8f0a4fb63de8800a7d706240d953e9a6fa1f8a9f3c46f09691e0636884a88ef71e042f8877aa7cb159c2ed48ffa2d223fc15553e38af212920a6c17902994f8632481fea7bf1a4c37553dd8f8e203a9edc81d105d4f663678804a7af15942e95381a7021e6a9e5c5a90abe174a9c9c7850f7a4e4a916c56124594ede025862f03ed4e062978440a60f236c2e752e58f8e202a3aec75d10154b7e23784b6a58b1b3c1de8804a4cf16ac2e95227902e20d28fcc867107202ca8e9c5a90bad471e02b805d096d39e601d803f0a3924e602e854e9263106c957492b8ce6103c23249298b6e4f2a490c61323a5042e262810a8b6b16d4962491f8b6a4b7a48cc7892701243e2ce9266921b077c913490985e64eda480c5b525c9079e30d81e691ef16d498340898b860222479c60923f123a6309840c893b077424e48e7841a39e2472c1dd238d23560e888e6834316ec0d045cf8b6a173a161c1d7058508be0ea822e88130ffc204440b87fe102a0f2c1d103c907a60e881e8894b16dc252451189fe1442287c4ff0a1d17362da85cc900316e440041a58b7606920cec5bb0339068e2dd81a2900716e440147ff8b721ffa403c5b9100d12ae2db84aa895316dc25444a38b6e128a253c5b7094d078e0e881e2902f246440b484592322112414c919105122be49588ae912b24ac44a486192562182469c92b11ed2106484884090d72424435473592421cd2410c921104122e6490891e812324c4048489d927222e2213c89d084d234644e88f2916f227445b482b91aa20aa423c901108d17ae49485ea902b24a440a4735921e1cd245cc90d0e6917ae47285ea905f23a42f5453591a614d2410c8d10a69109e45c8426812320bc04840079042001a40bc817000d171e2da85c6a7ab05d40cfc5bb033d17262da85c8a7a70bf40a5c73902960b2a28dc5610b5e146a402c5b9100945ce2dd9172a4ab170492a52d78b7a4b5a998c1c3266149262e09248a3c300d48f0520d83ba48328eac1db23a948ae0ee922a94bf18b452f53d18c92447234bc1dd0d2d46162e0918483ef07640fb41f583b207d2210c40108411cfe283873e829b14240a641f183b207c20f9c1d903e507be0ec81ee8bb316f42ec45d78b7a175a2eac5bd0ba9174e2de85d283ff076c0ff41fd83b607f20fdc1db03f5148e28185228a3b140c28e45218a06148225bc5bf096d176e2de85da8867100c219423583ba08d225cc5bf097112d62df84b4897716fc25d44bd8b7e12f2409c5c11025202e2e0880a901f170440742cb83be0b2a8b5c1df22d506e62e181b88367170c0d951758b8645d20dac5c3036906de2e181b6901b170440648118b8220429d8c56527614f3e3e3923aa5271e44949521783b6485a8e4c2372391460e2b29182a2f7170c8bd53cd8ad219cc3da41bb8b8606ea9e5c19d0af212929e4c42909c211a29e3c01502d54f162378498a78719cc3d753c1a64e1e729dfc1f91d014ef60978086a777187c3bb93b98bf219da92ac79324a91d763b7875d25391ab635693228ff71adc3b887faa76f0bb417a902ea76b11342a753b388da028c24c48cd8e9a23329d8c5bd0b5613a42ea51e38d4a22c68f188b0a4af1d3492b48cd89fe169c1c788cca75f1d043d853ad8c4619e2466c7e302b623329d5c1f920f14ea632e938ea74f035c06c8022a54716ac95152578b4e0e3c92b45cb8b6a172a9d2c18126114e8e1a393a18f0e1e729c9c3c122f924be0c092cc91c31e143de85a7071e1d1c49787e291bf237c4708925271d4d5e1de9304a67313c40e252e783b2) (q (ReplayFast.packedGroup 6 0x157c2d495550e7245acaab5561925e2a02aafc7392abb18943bc5553a55e554c95b555b87da175aaacc189038d555e3bc862b0a39555695b92af0292554e0248164aaa3160c2c28380a97b0efca5e916caa9f19340ff4fad84e63eb2aa6c041008a1472aa5c65b22c14e9e0c293a68ebb1f1c356875ca74f4e9c235c185037206dc0bd846aaa931b5c8a254f5808653d2aa3c09301cd551687180fd1de5496e3e9925aaa872344434554183024e348b854bf82ea06041df94bf033d54d60de9534aa7f164c249553d831206daa9dd1ad274954e629e854b08cd54de21880db096d54d61e183f8aa671e249824185830a05e40da55318e9a243a9fac59d27e954bea4c8408829b06140a6552d878606daa95c17925c154a69c685caaa2f16cca8b55278cca01cc41588f0aa4b1f4c971880caa4706142cc5521879a13d2a8fc15b1e9d50b62ab942caa3b1afc3fb547fa8fe215aa8dc6cd100954663e695178d8e1fda9f8c17b27e154362d5950caa2b2a24935d2e10a7a49aaa89c5570aba2b8a961d44d0bae14ec29e92c2a89b16142c183c7289a4c961e3880c8b6f16dc99254578b56515aa88c3c50fa6203429d926aaa1f1afc3f9550d89e21762a85d24d111d54268da8834aa0f14f42eb55058d7e099a9e3c009278d07de023862d03ed540e3679144a6ff196c9bf54fb8ab653eaa80c5710b9553fe402928d0b9153f60ba8a8ea9f7155c57d54f98c8218fc2a754f78b3a1442a71c5530aaa2b92969d4e329ee4b4c87f54f785b60b7c81f54e3a09e538c89d4937926e1722a7ac62904b207daa79ce3d0fb6391a524c74b149153c63a393c18f7a4f0440054ef8f3a53b692285c88d2f0dfc34b837aa9d7002c11a54e989c61762a73c247110553962b9857122f9538e16b9106a9c308cc30254df9122250aa6ec5650bad536e3a587471601535e21e8ff6a9373b0c72880fd1dfd50d626985cca5770ec40ba85b507b113d627a8ab2a513203440787910d5a4a74287c7710fe513d63298a67155a169494481c303822adc53f94d7157613d42878abca4c349842d684ef0d7a50d4942450fa4c22abc2aa85ad0b76169427f817522da1e2442a8857232220842128ab109c6500455c937915560e94a4d87410a1e101c35e917e89eb16b40e08a7f0386280c4b589670f8e4aec55c84f50e821d2c3fa83a51555535e50181810b4a534c55c874509ea4b3455e44f58f0e155c0ba85bb09fe52d442a8857232222e4410850f0846101ca6b8aaf0aca13d423086510f3e0d1c54a54d78846109455884e30dc24f9aa5ac175296952a61dd80cb1e5d4a263298aad2512534455b4937926e235aa52d19326f105be2d986bd092505a60b7800d02d1526e35e87f2a513526c9448ab526ae2aea9c9c7450f394bb62b4867308c14a26a4d8aad156a2aec55e925d29ad494692887b092530acc0e3476383024e4a329cab3155a194c53381c114fe1d8c55e88cfa2da49344a083bf0f124f623b1c1c1119e29fc0e1896b12ce1d8c55c87870aae16944948aab02b61d2c1a0932e92531e1c3e38181140616b41d287f50fee1d0434e9183155e134432d879b1236248c8d6890727aa1c241d686cb101d1d8e2d685670ec5233e0e081c314fe06045018abb259a2af48c18aaf119e497455c48cf89a216ec0ba84ff0aae1d143c3865b0f36246c8d688bf119e06744948423018a466c558489d92661f8a329c6531565195e02180c28ca7195c329949b14ce2ab494481bd156a2ae450191710f0e134c46b88d911b6237494591911172241c9bc8aab113a0f0c97692c515794bb61d2896b12ce1f1c98792ed101e1e4c3c887710c0a1a249ac52db85424b6a9b3c09900454bb63e383c7101e1b2c3f983f50d3a0a543855289956a45c446b91ad274a29fa44ec33b26cd1f063b387b08caf2ab43298a6729362ad42d2917111b2464432b851102b62aac3b392ec8caf1d049764653a936299c94494db15662ab455a8abb22e2236c45c88d91266464446b928b0b4a13fc4b2896914fe2ae43a293fb294a4de43c38511157a2aac3cd8159078e1f4c1cb865b0cae194c0c4837f058222743df87c1295122763ef889d0d3e52a2a6dd49b155a2ad455d925d26ae2af2a6cc7bd119917ae2f588aca513526c9448ab3156a2aeca6bcab90e8a45c446d88b929ab4e8c54a51e98d1e47a2944cab3155a2ad49448abaa9a7159c95154d18f9a0e6c94252bb8f8e4a7c3c693cf10160f9c1f192baa99f025411a54cda84a235aa65c4db097153262028598a98f0e5c1fa54c5a55a45c2953c3c1254d530e2ce85c8a9831b8425a54bfa53245c2a5ec37d10091d8e3e3878d279e202c1f383e324ee1edc3fb87630eae18f4a5553578f124d5a944d28924ba2af2a5dc63d257d4b563de92d4a973203440892770f6e1f443e794b78c7a187c30254b587764a9a9b3d36715291a6634c809f046952ce44792d1249a4c7649e931ca963010c0fb54af8f0a1e72213c427000d52b631294ab8d121812a54c82f116a1022a53c7d306fd52963de87850fbe1e6c37a87fea94746f42045459819a516425354a1819a0672a4fc1f3001207faa4ec2192189526e55985531569526645b8868a92f1b943718604a923202c40686cb075a5244254516d830245b2a4ac181033d524e0ad8f78a923231c42e81a0a91f) (ReplayFast.packedGroup 6 0x57a61e686fd055603bcaf455f181e257be0288070abdb17042e18e391c1957ae1be8806970316fc2e18b80abc70a141418cf8abbf0e7470155d787ce352aae4c18f1a8d385607781c69c1357246a54cd39c12334c13c8e1499a7334c6d64e0999f2382413b8dbcab9316f42e181c89c6b38d46a54bd38d9e2f4a8fdd509015138d62de85c30395387e2d08559299936660ff80190c0934763de88ca99ef0f2c1bf4cd384f609d46788de31b01333602d93e0995f16fc2e1811901d107961ce81e499031bb472141e599a607942df85c3190203bc07b95da9903334c0f282cd2bae00a40f1886110ee16fc2e085c319021bb437982ab079a32bc1e58e0c996f10fc3324cb38f0a445a657c5c10b860edc1da8b889903366472141e59b32334c14a8cb30b7e170c0f2825f04ba320404984fd01da322c0308269191132062df85c1190246a46578ce304d23382657c26d2b9132066ce826d19f113f62df85c32bc5091e07780e883cb366466981e5048e333463b85bf0b82170c8d48cb704e632bc04c8d1c83cb366466982952bae32cc16685bf0b7a099c04a81e510d2218446888771902329c71a8dfb19f209dc7048cf723f61bcc38187051c56387c22e812709f947ee2df85c305562e0606580cf170133de2e085c3079a0f2a640c0950b7e170cae58cf7191209cc63d80e90222320267bc6950b7e170437886330dda1bccae595cf1bf63644139827119ee33c467a86150cca10d42e085c307960f3415580ef010d37ee2df85c31a3b015c07641e583ca347430a8dfa9c3b117427e4da18b7e17043764d9999a6575c6d08d992bbd07362de85c3039a34ea68ec1d103ce078c0f291fb0066183c30a8d1c9b33091c1668d990b7e170c13a827b04f257ac67f80e901de045470e82aaabd717042e183cd2bd60f2c67855eb8b7e170c07481111bc634aa70ec6ff0df23872af4c5bf0b86576aaefccd32bbe3682af3c6350cc9577e2df85c304de09d413d8d7119c6018404980ec9b33074443c91b503ce078c0f280290066183c30c86151a3a091c13784911b31347668e8e269b43334c14a8cb304ba09d413d8cb71bc632ba669cdc31b4208ec6694da19b86577c70685bf0b82170caf282ad055e0fa407492f11b420a1c67f55e58b82170c1e555e3821e03a2af0c05b0045577e2e085c31c730ef41dd8b889c2b0a2c6b98de3051e339268ecca31a3a38e470a85192b2d577615895db81d233faaecc5bf0b821c4437655d7996635baaeac6b50c09572e2df85c12b95574e6a782731aa1572e34a95caab9f16fc2e086950c7a1bc2659ccd32b9e32caae8c3050705573e2de85c3017e071aae6c7b70f6619a43b554c38aa6530a982c7890aa64c12ae5c6490de157261398d70ab8720a443c4cbb846e090465d4d478fb62cda659ccb30482092c6968d3104de351cae18d30ab8f16fc2e095c58de61bb2ae1c26d04d23364abf8d2aab8300bc0f14de38b7e170c04c806101d90cc61988de31b4e086c6aa55bf8cba0a6c1a390beab7b0b94174903c86630cc46db821f1aa10cc610b82251ac90cbe1988533065d56ee01884092b7346f405555b7805245a2adac06700c212daad9c68f047a4832ad8c6152b5a56be8db86a4a5831a243248713258156b60179168813f192420081dd23661f2404e809f26c117762ee85e30d4956ae45b882c9ecb56ac7b282ef204d56ae16c82d71ea556a636b8802ab4f1b4426384a6ab4b1ce416555a39e9e3e5c1748fe8ab370164acd55a18ac616c43b292ae8dbf1b7c21784b4ab3f16bc23784db0d72106c24954418b665102acbc4590c4200fc210558b8c3a18943d755838ab213042e4542b8ab255a2942c5590b9d476e30491daa233139c1588728a22f156421284c10dae173ca1588d6a17b146c568506d80c255b2802c7870cc21e7a7ffc559099a24da73fd119217a1c0c88b49f1a00a3f2c3818ffe83e3090c0f849c795960cfc55249b583f20ef483646538736194c3e393588d8727bc4f889b50cba0d1c0fc906e8ca716cc73f86c30c02007436382350d8e1f1c1cd92850ca5243648388dc8ca739fc361930f0f8e0e6c3fa8601004217cc3c98791079a271cac5890d05960fdc98686529cff07741cd81df06f539ce313862b0fe539c6739821b041e089c7384e739ce608841048e7e8d871f1c1cd86c32b2d39ceac18e728d8716cc36187f6ab3b39a47d482071f21566e01d8084ab3314345eb559787364c3c3e3880f26461a2434a95510fed5656004801502cd407e104820f203d564e3889222812f069c04b80e2ab23005c00c9322ab1f18a40f9558d9086238a4e0c3471381562e1cd837aab1316844e04be189b2174a3b7c5b10ede2f84957558785a23e5aa76d4ed0f4156160fc9072ab07085480649c18ab619744e085caab0307e47cf53838b420604a3e938310954cfe2ab933e83e318a40f8557f8c9247520ccd50922d106460c88573033155f62ad85caaaf716c435b876f0fe155e6253856f0b9155de1e393a68aeb15d441040df81c2037c01155758e82146aab9c04700961472ab8c5fb0c021baaab7c5ef0dd555b60ff956b8f26192440954e582ea1e1c2ad83bf29ca5336a6685ca8ebb1fdc3ae87f4aad3167c2e4556783be07741bd556590b2230c42b85bb019a109441085750949558e2bb84a2aaaf)))) (q (q (ReplayFast.packedGroup 6 0x47ec0f442839aa2323c1108db6839b0e7414181cd05f217042e184fd0b1616241bf41e586060e0a0e6c1e51aba073227ed5d707950a0e0e6829503ca218414184fd0406225227ec1e5039a3644141c1fd03f6190c02d82831aca0cc61138c848507086c10c8cf2839b073427e828303ca0b342c585890b82170c1e583310afa21dc1c0823d0476322c63d83931a56225c8da8c891aaa379c65f8615005e07a2644cc8919ba32bc6f18c850422353a644c205043e08746798ce1195e3222645cdd71aae081410f821d19e635f263dc3cf1be121de6ed8d5b040a087c10e8d068afb0cc42c58589046e0e02198c1cd09fa0a0c0f2858b0b1215f46d583311b4e36b46d9824319760f3c1bf830506061fe4686818f169d073627e8dc303ca16fc2e085c310ee1bb438c82b10796170c2df80e90b16162463b81cd1a560dfc67a8ce105f2082466e487790ee0ac471a48779c86579415e8e0d051e33fa27ec5bf0b8213f443b8dc3055e0fc49784c778c9207f243bc4fd1b8616fc2e182ad07ca0fc40748cd9051e34ea27ecdc310ee13f414181e5059a16fc2e082af0dda31dc63d8c8b1bd635a464a8e2b045236bc6534c958c8607fc00c85bf0b821bb40ed85890b0e07b412686770d361dac6698d98991713f443b82cd03ca0a0c63b85bf0b820abc3768c8b19c6578c6724c8b859a0794141887718ee0a3c1438d9707d234b263dc2cd03ca0a0c63b85bf0b820abc37681e118f632546458ca3043e0a1c6cd4c8b83ca16fc2e082af0dda325432181ff00b6322c10e8ca3850e3652645c2871915325664a8dea98ef16fc2e082af0dda08dc11e823b18ee37ac6b48c95843e08747158bd3194d31de6b78c771bce325465f4c77843e087463b805b03fe190c6638c951c4d31de63b8ca3192b00bc341861503d221a441186a898f733ac66e821f043a33d45e98c7a90ef13f40f285bf0b8221dc15786ed1929339666c83e919e1325664a8ce519f2362c13f8d9c99cb3394146828119c5339667082871ae1325611b8c951b220a34675820519b932566c58deb040a35a243bc4fd03ca33946d38d73042636dc146827f1b7a573c6c944fd83ca16fc2e180c501d20ab46d38e3d1ae60844a794283992a0a0c0f28e3d1b0213f4670820b040633ac43b8cdc99a716242a382c70e7d13f62e185bf01d2334c64a858b0b12358427e8dfb022e026412e8d8507f935866bc81e5192a35826bcc1e50506325471e8d811af221de2c5858905f221dc1c14e3d9c7a387467254f3991e045c6984e3d9c3a38f467a91a98c8607f271ec2271b5e31ea70ec06103f5334eaf28db31b02334c0f28de3013237ec43b8d789b67162c2c483809b0332546e14d799af2080c1068c849af3322410c8d4e99a7325414195e519ca33c46bc827119a6572c6704d7999e209ac6714c95850632542e185bf2bb932561418c95057a33fe67f811d1a9532562df85c3055a576a141cc9505063832640c6830d490a0e14185bf0b820a3c69582af190134ae1de85c10b8634ac1d78ba49a5716fc2e083b501aa3112141cc951a560a0c13b826d1b2d0a0e6d682831b2534ae64a80c519a6572c6958d8104ee35ca695c28904e636b2683ccf31b0132562e085c31a0e0f2a198c3311a5632546d38205043a3872695c3311af23542683c1e51a0e36cc6958295066232546bccd550416088c6a78bd3190932561018217043235e45e98c949a5736cc6838d2b03c938761988d7317a6323a69ac05b03fd34ae70e83e91a6a349c10f8205043a34aa70ec3311aa2369c3288205043a33cc6b94db39a0e07941f283e71a62349c101821b043234ae6798d2a9b5f016c0fd4d078b16162443b8d071b0b0be41c14d0783ca341c1268d619b8635766f88223044a082c6568e3117a63642683c8770b161624ae88a3290ef0794121823710ee364451983111b8637c4111822519e732b402d81ff0c8638c25e9c05b1703190c0ff4a33a9e6380a43bce031b86082ca7983111be1218643b825f2b9e572c43048778b7e1704aec91a910c3218443b8d4f0436361243bc20f04063592430cd511b6e08246b941e59c1221dc51983cd0b7e1704aef81e5113221ec5e98dc283cb38241e682cd0722382443b8861079a0b340f283030632391c1c9887710c20e742c585890fb62e0471e41e583ca063c6924b8184860e0a519c5bf0b8603bc5c095da90ef57b470485bf0b860ab415783e901d221dc5c08cd890ef16fc2e086ed0b8603a451c8a25146628d436780d519f12186af68e09079a0e740f280a30b7e17042e1825d10c203a404c80ed1bf603bc1b68cf310ee2f4e15586f30dda390c2df85c117a522566a782751ad121de02780ef079a0b3443c8877236a20a444a95c11aae32141c8802500e6063c6938d0707ce047caca831d1ac2146421d8d5c99e7013c07783cd059a35446d58c8f005e57044328867113220ac1c88073031e34c468683e7023e565418e8db30a3210ec6d74861873a0794051825d04ce38241e682cd0b7e17046798e1d1c861bb4ae586f32ba6570443088771b8603cc1554e1d8146099c679827b1b8533ce1e68cdd19ca570443088772be6040470e8cf319ea57d4af48cf8abeb16fc2e087130dd957ce2df85c105561bcc3768cf917a71b445e94e1d8b7e16f407780fd020231ec679871d1c39) (ReplayFast.packedGroup 6 0x1d14b074e79a8ae39e2a89c6d1104939e6b1091d32762544c53a8a710e8a1e1c1a283b1053e4692026c4171cf25534ab9804ca3470a5c599485b90b6067a271d1a30dc2138c2c08583096a15244055645853a0a7c50856438ab658c2adec5a32b7959068e88496ac7f14fc2cc563d881e1584b1dd20300f6118ab1cc91f24dd40162d584d9200a4f9ab11c55b2c4658c2653c29f194d291614f829d1489106e20d8d788887110c46d563785b658ce3c381750666223c956924d2c6558d6b07891b124a46b49569633a2e615cc2e556318b3e172ab17c59f29df156ca7748258e1a2094254562d876a0a7c958562b876a4b129b9d373124d58a6b1484cb09a22b82b14ca090986282aa1dcae715e6131450852c587161d1c1a583d9114622e4a1d92c50ae64902a1dc529287512be257854ea437147490d92b6ac0b235c99491ad2c09589e4288196ac4b3f3c73782191f2d1e8e32d855d11721e8c29792fc9c7b060471e562391ae238c8d69329115258161a29604ac430e346d9547fa2ee1e1c1a2947eac0b1e1c1d881752c09587e2ad834525752f3632d8bccac3b1d043cd561b8aca137c2e951a5a34a1e72b0cd1950b3147f614e834523f9585e1dc93eeac2b0d5c79352c3853a4b0a907c55f241d480e2019202a8a720cc41347a3917222ec3d194530881468e37084e329d2468c2e95613a53a202ab08c4e52a6d583e3c383450f39583630e867497b30a5c14f8bd8ac171d143f1560987960e02b03c3c127dd58160d1833704e60f72b01c7c72a395806021949ea91717b4a4555ffa21e0bbc81a4f659eca40bc87b82dd1ed957f62f986030ef157ee2f985fb0ced1e562fd86030f2a267aafcc5f30bf619d26b0c5fb080618042028d60abef17d42fe8676a65f155c99755f5812657ce02b80e2abdb2a7c0378a0cabd30c3caf2c04703e9578ea5983bf0665577e22e867cabbb07ec0fe80650c99576e48d928b1c6936661f28ff2885b10b46cc55d783b2077412e55d38cb6454a981c3c52606175a5e6c65d179957460a482fb0595573e0a4837eab7b155c99d55938c5207d2ac7c2af07f954963ed915eaa0f0d1c54f54f380ae01fa6c0c7bd1b0153c62f785ff0eed3256316824b1929539e563834d154153061508a0e9b0336049f752fb8e724beaa48c341292152e61188380a93f18b40fa54918f0a53c2a43c4e7097151f68d694b4a63b215c98e540b87ce3fc2a00c7c70fed042e14c810aa7f70f148c2538b855e0fd29c2c6b10c094d861e283f6a66f0f141fa532d819a5242981c53b28854bee3168778a5e3076418d52ed8af60682962c38b07b24904450857b12660e2c3a387e2a5870edc98193eea3fb05d48fe52b5853e1e1436783b7195d4aae004800b01c549b62b284df24d947f606583b5266e068a8fad385152945461dc92410af649e2625cc4b0e8e1d1460a4c4b98361d2c62550c19b72389437e8e32933f100c282854e816b02d405d8022933b015c01c808280f3155c9964077933a267c011400180ee000403c41b9836e06e42c29506a1131384a0550498f220b2a802c5390ba93f7627285d50a7214f425b859503653ae632e865b153539fe1a3900493831e1c4e04e71a18239fa721c55925f538f61da92b49c6b1e249624e2b85da56f2713c3c92a493826a7d8afe9bf7154c9fd47358b4251f2280c5010e6937ae1d289ce99ff18ac67f4de78c7a564a5f0c5ab17c1378e01e81ee9bb7159c93b41e783a2079a474c03111d11cee39d85ff0bf21bac39e88129a0f157c6834dd783824b0a0fbc31903ed370e2d694009b7b1f341cf930c9b6f0b1c9494db3868a490a6d6c6cd2ac6200a6c9c15b1b2536ae3de83b91195369e2e384cd1b3b2374483870e9b371e4c3c892bf253a203a6ccc50323e9128e26084250945365e92b857b119936560c485c30f9a4d826c9c59d0aa6521a6c8cfdd079e0f447de49cf8ece1fca4e5cd9113961d144e74d918e961d1c4f54d8b89e612526c2c7891ffd360649d89330fbd35f649992389af3157c2d492ae9ae7100420285ab09e2124a6b8c401080617ec2f9856509ee19dc2304d69855a0e8c1fe4d2d9a5a4e2c10a8221202d35968a790db0df245426b0c6e9097935762cb87f69ab71b4436b89f89a5b3ae484482072091239e7388d2d11ce405410c8e849aaf20046aac533033d3546279816e86e70dcc2cc4d4f89b605be200840502dd34ee273840508065302696ce711d26408c103905e9a57100420192ec9a3b158c28e4d0d8712056c9554d078b52147267fc519084133e631e86910c091f9e2b3878d29711f863f085710fcd33d606a80cb147933ce2d094cc99e3060468e4ceb8b9a4a640d04ce590ba250ca064283a3520a0a671c1cd06622ab2670c009001603b266ecbfd0dae303a66cc6430c46527a669ccd919a6383266cc1cd077617042e183bd1729334e2e085c31a960fa41e54cc783be07741c14cbf812a539a65dc73f0c090cc61e68e0885070cc41414caf87ba24544024ca78b6a0f72651c0432b1d327e3118c95808607ca647c7310585322e10d8a949913004c11a486190c207a2642c623112d31ee41980ac912f00f40f948959056219a43bc61903d20504398886190be21fc16143318662327c10c8d648663086c198458b805a47f22c4c45d010515f6017808d09fb)) (q (ReplayFast.packedGroup 6 0x5bd61e68d96a5430ebc9504fdd8952129c2979428995f03747ee81bf0b02161425b854b0365201e36b83b7053a32ba0d0c1a3034214c429985790af612ac98a8806a0fb0ef40fc907cade71f4c40556f1887a1022a3dd47b1c693d4e7b68f7105e23d4ab77c5b10eca4b1ab76c3b326664a0ab75c3b102ea060442d56e989f64f929bac2a926ea50d2932c52724c95b9e347920cad8f16842e549378b3e156c3c293ef126e360449e87012ce15b0645f91ad2d8d55e642c95791186149425455cb8b3e1732498c7690ac624c27eec1bf1fb939fe2ae8e7e933b043c4ce5051a0c64142361d5fb0d8536ae2cf8daa813f572c04f5565898a559293fd56724fd24860ea8920ac7f11c434d56238eca146a74cc7db1d31586618294598e721dfa953c3c1254d4f8e2e096c089b711bc3e68cc709b545fe324922889b71af426d962322fe1fe43159618a5db05d4b1f52a7a35a4a9c06592ec9027033426493e30b9a0eb446b8813235a22fc3659458a50b133c94253e3899217349f188d6adcb1b042758498adc719b42158460aa031ae439752bb867a4aea44ed24107b215ec44e88a09aab46b49458803100a15ec6aa45b58c5a1dfa296c3b9113e229c2da928b255a540429656e18f7a0e2c19e923c9b4f197c6d352a7a51646b41e0852d254d5b7e07a85cca53352d494c85ccadbb03a479456db8cda1eda78dc6250efd3b2676480fd1e35500e1e09402adb31d0491c56d78a12141c16556b18b821f4ca648499092a189c97a4dad900a14bc6d6527786a649daad4c0d51841500e3de95a92806250429492ad2c61500ead4894101aa500ab2fc42f096d30de34986e8986730ccb588c3698671334619563f8f1245f2b1bc563257151eea3d8940a5e3154c97856358c56124ab11c7d70db6588a9f1c8bf235a03340d181a10a624f8ab19c35107e9588e2df846f09b658fc9f356058ab6597a653c6712c0910deb1b8ca7086d58163358604814311cc05054c98a0a5322a7bc6c109314bc63a094f6949b4bc452684d3186d4bc626784cd14a1244e2cf92389043077c978463789ba173e23784b88adb1b1c3fc44378ab658d41a283b12c661cc40ba85b507ba588c3c385bb2c0a172c8b885cf0ae615b48b9885711724b4441087a1066e10dc3058637041e244ab6ac6d121bd532e23794caab3f140c2df846f09b61b7cacf56d395f24d262df9348ada3107428e517f8b7e11bc26d86df22fe1ae435792f4ad9f0abc99b545b819a516ab66c46f14155b2e043867d11cd5b1689987db22ad5166b629458ad9322bc476545989925162b63c0cd28b25b1629884a8ad8711bc26b9380ad8311bc37292f4ac3316fc36f92f4a8fb51f446b559fab3e586297ac605232a4bd2abcc859235a230c46b9578a62716cc98944438982110cac156bf899a4e360c085a1271a1722b58c4cd2d613ad675a9045040e420a619c4c718655ad6217854ea94b52948b856afa9f219daa94c787068e5a0a6cbd3012d5e5434b5a93011b2e2b542d28557030254a456b56bd801e007c0b256bb8ab633cab5cc3a915595ade3e3957b1b355abe3cb96aead6b4c045354d9b9b362032b59c41d0a455ac62608c3ead5f0d747f496ad95320d3455f56ab9f2e080c7d854898f0e0d14a4456a98e82583ab53d2792d360f62b51c149008e05b2b06d6a31fd145e692a960d22f21fc267fc04919fd5a9648f83daad473f3c1ea8ff0acbf246cb2f8924a64321fc99048fb913223eaa44d17729124bf2a42c6612005520ea4188a6a34f1e148d387a10ae252128d3c785234d209621284c310494c061a2879726015a861a5834f152d5a7e7378f97040e3ec2b4ec55b113e229cb2fd28b255a597ab4dc8a1109a4df2486c90d0e195a661a292b4ad2f492429d930ead2b0a7c95843cf879e0f4c7df56378696156c1d892bb2c6e58d27f5cd911fd55a4e1cf9286acab0d747f4534b8ee64d2a6cbcdbd1b2d22f645e88dc9b2f59546cb8adcacef160c406563b8dda402299dc18f1db1365ea86965514d658ec2ab85a315ae58c46cb88d9157e4644b3b933b1db2063c7f89691873a2ab2b47c6c10562099ab46d53723dd58eeb2a8ad5235e5954535818115ae58ec568855d2cf95a2e1e081a0ac7716bcb2a897112e613b4916840f234215840a78ad714d6156cb1888d9109a59dc39a9669071e11cc55f816102c658ec9a65689868e19743c3938f12364ca4b415687868e2ca2b42c80b1b6e4a72b41c17507764d52b40c6270c4a4aba446c17507762234984567f8ab659f69c69630acf7130c21280d52a2559e60208166a5bf137496f5677817e2ab2b3ac65b0cc22f1ab39c55b2a7758c4a9d88d6acdb59b4492567191721e6ab37c78729dd59b69569642acd7107424a566989da103c24a521380c6484ab33c2ad07e5599602b8022a727155c9c954718aba51c2b31c4f30279598632d8a6cacbf5404a07565d873a2a52a39d4730929596614e829f14b959561a296592caa0604b2e92b1876205d4958565d9cf2515c14f8b0eacb700ec0b351af89e246bab2cd6591cf22c22489c75312261992b2cd6552caf4e5c47b56559cf229e2b29d5dd2ca307e47d8564fa37e1a9273cd6211cf2588c539564d8c1e07a2653c55b068a0ec40ba8ca6ac970f2c7f95649873a3fc22f0c2c30bc207a2b23c5572a9b) (q (ReplayFast.packedGroup 6 0xe9ca8e57c7a7e2153aab2c1750f120efcab253f3884a131425452a58dae4fca463c78d254921d643a88c6af8b4b449bd53af8ce64ebab4ec29d068a5a741ee57c38aae4f063a2878527815f0637c87031c5150a6ac186d711ae22fc945942909455efe1a283af053a4c7abdec5b10a061d94ad091df0fe15eee0e48d96ad2f0f24b4b506b84e241aa9fac74527e95ee63c69442af6f070c8ce57b58386474abd9c1bd07f95ec615681bd07e55ebe0c48598af5b0ab4a9a4379829e5ea21bbc37706f15eae2078460af531db4b1b57a783822fdabd2c4c5280d5e8e2d885989b5706046d557a18a4e172abcfc5b32f3b1b1cba55627ac4e48e2bcdc0cb2d1558f6ac685cca91b0ed4a4640898112008a9a6c5ed0c7a1dfc3d74147af3616542c284ed245a59a40a396fb016e58f49a6579b8b2a16142768413017a1252a36c5b30d8e51b2bccc4b10dd95abe31196aeaadb18b4ab656778f1a59dc8ce56f18c1a5bc2854c1890fa60f241c0444d8a8a14e42a5853f29f2113433c5085a15209fc8424eb5af32404c10a8eb4af3307841108eb4af2f1e14402579589824562ab5d56b03f95e4e2d7840f09255e4689c909f050241e2bc7c5a30e8a4caa2bac8591186215c2dd842501aa15d4255578d84ba2ab2bc5c74125915e268dc92ae874b0e943b993cb1af25e1e24187f2a5930e7c96452b183024ac2bc2c34524794dc619e9370af07077c0ee8384aa27033ca895565aaca069252dc29d14b5026e04d80e6af031f6c387577f9da603c472f577da37a02c2832c43d2b752956109906489fb185427e4a4994aa29245064c4b9896316c624874d183129263a28a4880f31e1403c4bfb8d9e1b5c5fd52798f7a0e3493c577b873e1ab2225c63f29f2112c21085630cf958d62b185b12c695de6888903f040a41e2a92d52522c557feaee90789ea7021cb4f49099ea62424aff502785e2409a87bc2db206940be81782d505d640a2817d02f05be43dabbbd5b30fe552e61e286528d6f008c8f794b88a1f1adc287577587120cf4921539b8b4a4e6abb9c4cb2d815dc62d986c728d55dbe1c485a1246d51e63028677232a1d6c16394789bc709246f1561380760464a79557b8c2a56b2a96c1c12a591fee366957b28711ab63e385ad25521fdc3fd875f0d5a584abb6c23100455dae2d99388aed30cfcb415767838e0fdaa83d5072e395d9670595dd20fd26fe3de89beaec70f948935341867a4d02bb0c3c9279d5d7e35f89cea813156ca045483a9060f6abaec3b510b55d6e06a81cb1e11216e0c0838d10b55d661c6930b868a4c2ababd2a32eab14eca235753a80a1812ba8c34525414dfe14f937eae9f1e241d996a680cf019c0ff523f8f1a511a1ebc3af07ae48fc0d154278f1a5bca296c89f0a5a247c9458527284d35563678d54ac6b1fd43d887b30c7e1f22930c4ef0d7a16b43fb87f324c2164cb1a574d8b5a1afcba5c7cd07421fdaba4d2ad11ed1ae635c86048887156421284429fd718743d84d918172030401143cf9fd636441e78fdaae8f1e3440848618bbe17944305745ae8a3d247f782ed1fb55d16ba28f4705ce3d32ba2c2e505e63f9a3aac6170ea957b6af68ae2916718842104881887610223bec67d0c3e4f4c17e87390cee53e42b0877c8eab14348ff88b30ea91d4628691ff11661d4226ac6f7094213522f0c86f236a22042f05743811e5d06342822ea36f1b0424b50fd840207fc032854ea07b1c7c911502ba36e07a27d6c18111193da622c97349dfb3bf47e58fad1e0d3bf677e827b051a3e6a77eceff04ea3bf2767c24319090b7616e8f431e7e080c7a042dd85ba3e3c0c78ece85bb0b740c78ed304063b4216ecfbf04063e8216bd02b05ba43f417882d71ed140aeba0902b207a0b84814502b85b20bcc81557419ea23d5416d8f56a1fb0b747b382df1eed0b7617a82ef05ba43f2b9fc0f51da55cf6009800b00fd5cee37c8c80ae731bdc640573788be021a22dc7ad08b619f20d1c0d502ea068ab9ac6210cf513de27b93d6ae670f1c329573180ae551a657c4e5195d578e3c495e29ed73dac17482dd21f53dae7b982d11ed55cbe0a0815cae5b3d3c16e8fd8ae575cacb968f5905b240b2b96c2ef05ae3daab95d03f1ef20b7487f57299d5e10f48965727860e45aab92c61f0f4a1de2b91c0150036039a9fbc18127ee1732b90c18125355c7e0c0971d8f0e2232a76c55b29d90a0e14195dca7f3156c9fc4ceb830233aab8dc39907f946860df91a0ab1b5634084524fa49e483ab8cc3c90312510c8c2854d282606eab8bc29b20b55c560fc907e9d67435c83f820f041a080c8a18eb320865c4e01e97118c4607d23f7c7991c891fa63f787e8ae1f5c3c87586fb21c55c3e37f86fd22a555ee98a84a8a68b16c4abd93450fe155b618c95e4a21f014401280f100e543e63048639087e1c04332479f8e8a1e7a836d56d20da05ec0dd404d8ac201320afc18f02bd40d681a902b21fa0b8c87c5035a06a40f4168910ea06b0b3c16b90349a7f34f469f8598ae1b07e4149570b802607fab84c77f1a3a1de2b83c02d031e02a2b82c311293d5c0e10d95aca03b4074818820f201d4aa63e392a8ae030f341a2916e866f1e2419b49cf8752273ab7fc5b10f8e1fc2b7ecf8522460ba482756fb828e0592b7cc5030a0e1dfab7bc3b727b1) (ReplayFast.packedGroup 6 0x608cb288994b08b43cc0999158b087100420284f10b561252783c6eb1e0d61060c4952cb07f1b5c1de8f2cb07b070ca86583b817e1b226c5c401080a16bc6c549ed93da1d144fd49e38e8a278ab37c4c72cdd3c1e3688f06b0730aa41ee5837868a0f72972d2e517ed55c60df950ca36f13cc05f91b6a5cb14ecab892e4b06b06fc8d741f79a0e07dc6bc583388020044202801d0b564a8c8c184ef0abe51cc24986c1018560c63638deaafcb1db428d49f98982131c4f397e513f160be1e383fab05b55c4a3257bd8ab25256260938ca04f40d4a4a9027205d525681a82e7205d519ea33949493d35ef44d185a70b4a27a2bdec59f2f7960ae111821120cd609ea6989f8b047560c2e689751a5712fc2638d2b13015ef62d0859d2f794e762d6856727395f9627c8d2aa9af535c80149f3880227b4ad089fa93d310044f995a113d15ef620080110042007400c80772b4226a2bc5c401002200846838d792f0f1db40b257778f1a5872bb9c7cd2991594646b928b25055876a23899e82df13bc0b75619876654caa64c5c3031253229fac55b27e91fc60de87f099e30f0467840bd817a57ce03e813cab1b56342e44d5d8b0a3572622c6d118894e1635d9384a3ff182c21e91feabb7159c3d755638c5a5862a74c3f507fa045ca62c1af2be5522611b8896a6ff03cc725535fae0a1eba9a1d6310a4e4fb2997c6cd20114c5e1d69532a5d71b043954ff9a1fe0ca4888473b8e760b2a607ca950786259c0de97f32ca12ff610b9066971b1e1c1a394ec955f576c9d447f183121f3497083c3073606dc1fb837f07025ddca9a4771853e200a24fd4c512810e9655d83a50ede06fc96b81bf25d62ab4b4b9271301232bc93a819b0a7a4fac062849f181e302c5fe8ff8893f609c24f476f874a2aec533876f25d62ab45c6876f1572280c1a28b8d2d2e45e42d68abd26be201ca748ab08edf2e3455c87cd1406070455685ad0b7a1dc4281855f0ede4f2c6de937f15562af41d9934309b22ac23b8ca03171a070455692c715661fc43b88357155605a455747719566155c3c387cd0b5a16f496487410ee21e749bf8927157a22a41d993168fe316943c381890f9a2ab496385ad0a1237bc1ab87f125920e7c3a0920b1c024cbc1c1818f197e33429bfc18929920f24a23880f2f061a4c991535fb012280c55c8abd26fe2ada963c345157145e63c48787181d2e3693881c10692299a557c15b1ee513ee3e697bc874b2aec5c68a7f09f6070c50183a5156e0f34bf484f4874b070c2d6961d155e070c1d285ad2c3a0f3427a95a10eca5f941f69786955f2ae496394b9157913ee5c684fb01de071227dcb8d038a29fc5568abb14ce45dc42b88b92eea16b45558aaf156e13ec9ce8ab90aa25e2cb074aafaeea2aac2d684f7155e52249c48ab8981b0aa41d98dad26bd2e36a868abb17ee14ec2d685d9301210d49389457171a2af453f8a6722da21744a18e35156d2e365ff92e520064cd45c68f090196280a5ffc7c722f1127e6068bff053e196c24f8824a40711a42328413240550660b48f729723109426186cd2ac650621d2c1c5074a2e429a1d3433046227c0ad8dad15665fa455b561d8bb24f2c5c852c78f0a16b48c184d9155e2ac42ae865b0d9a5dcc48d961d258d60a610290beb0471e141a59822b04f609c53f81bf3011609e55b8a7f21a632bc2618ab0a6ff13448694bfd89a2130c5208caf17f9434e1db937e9ff31b3c37987fd304e2ab41db829f1ff206fc0d782bb228a5e648694ff99f9e0aec65781210dda3fe2c13c5ad03821764c12d7992011608e1c496a6b0431654249581f8382474ac0ec1752941606e19e9374b0330ebc9a05817868a4ac2c0ac3892211604e4e08a94866f05d4a598336b023159c5f0580f8eda483a6d6d28b117e1b342658dacb01b1ef4bc2580b876205d442d4803a666200ac04d3b1155d54860b48f4ea5d74bac5fb4bfb8ace4b5a24fc49f17f61b4460644fb94062aec27d8dc2972354840e24b8d97222e4c32d8b8ca46b060439a9235033d548e2849522ae4f1ce4b9358078f1e19a43db58058f1e1e2c39794ad0e5939d67478e81040639d2bf2c5b10a0656843b2851f0f6248bc200862100925af42a3878f0f165bec30287c92fc9600e73198019b5e3e7a98ccfd126323f6a1fdc2b3037a0fea19cd2d106715ffe36c869aaa0319c4a80499f803200840be899eae8f41bc10d905683470eec0d154bb89da126284ac78d2e8e52ec4064f19a0b23c6413f9094affb170463b95dd0b1e518abfdc2191f0d5fe615983f8afef00ec0b5559f8b5e567abbbd3d32eed542eb41950b29695fd60fe8c770c962042bf9c1fd1c3a07ec2fd800908d55fc63c48facafdf060492b57ed8c3e1ddcbf5c5f90cf55fa627793ca8fe31fdc18687f0a6ef474c9bb93ca8ebb16c43e3875cafcf1d6494e57e58d161fc2bf1c61d0e221b2203ac02700e947fe01a91feade300acb7857e180b201fa647c141191d487e049921eafbf14347fb57dd8f5e1e2c16557dba016400c3cc8fe8afb310d404057d785464e62beac18129195f4eb369392ad4b06041c685a12d495f468dc8520af9f0a748d24fdd90ba250c42c88c3019a1b347ee52f9af360df497c57cd8d962012205c61b08165266a4c81e6af973e6c7c482071cbd5f2603080e6aa3b))))) (q (q (q (ReplayFast.packedGroup 6 0x5fc8b98857117223046d989e1070e1574b5492a8938b0d144f9817f2d29268e4f789a312c306040ba83452c5906860d0898092935e7c1d248c1a30627ba0d0c977036e008421b856b0c0217ec37381a10d9a26520d0c1a113ee460c3cb95f92a96279a0d0c7850772546c4a0924d01aa06822b5c56b12e510de01081b70ad610dc4ec9657134910de2b58021036e156c4bb84c7086e4e344cc456b804206dc4bb88c1129225842b589a492c3156c0c096c711ae46b44f44949a9722652460c6010bf652e43738981132a00840cd8977003a006436689c50386039479d80cd1291174606a93f88ad7131c4e4451d898e168406a83b519d5008628e802112fd14764b08189003a006428e88c10ba225ca28ec1b712c214742b589cb8a7a4b5a460c0e72a5917460db8961118206244f985d09353341c1898d789183258428e87958a9a511a2b5c54d031227cc0d6856b288617464c689950f0e25741a283b324f114764b0801d003214741e492ff27fa06fc073451d92c214742b592e112e515ae0e089728a3b06dc3cb89610b861e542af85650a3a06fc2e88011003202044b0818913e606dc4ca86030f2e17cc3bb8977080218042fd86f10dae3afc8b39159229a10ec4ef451d836e1e5c4b085c30f2a157c2a8818913e645d44c683ad132a0d149e0897a87f71ef41c6978480ef230449e8b908043258403b89db036e17142e1879712ee007400c83c3004206f41fd856b01ce4ff428e89750a9a32cc77c81b72c3a27b228ec9a907f7276c0db89770b5e53243e989750f0e445c4ca40218786007400c953d01ce4b8c0db8797004214743f889e306b2272c1e189770c0217eca2383fb0de2356c8b349e3878654f43f88401080a180400e85f3072e0fe408982ad056608d436495510935147630185f30fe21dda010c18925c214f41e184010c02008400e89d313c60e5c28e49eb8802100c230811b08cd276e4ed81b7080a1414aba897b0e8a36544c649db836e25dc4ed895d0b4227ac4a484c90f0e53bc1a3896293d71e5c4e9856113c60f0c0c4801d037a27aca1f922c8a3b27aca1f851d2aa24cf411a920b2ccd50fe1cb83070626599c34b49eb872e1004300801d0a424abcaa8933d046a0becb3349e38802004401081652bfa14824edc1b70f2e101430185050bf617cc00c8d950eee07fc4b181f9212526a60db897b0ab645c446d88b92746258a03bc96112e627ac4ca80771352274e2d89772935306dc3c2897713a6276c4d449d3836e0edca04407793d606dc3cb8977002218043018021003a17ec2f980191df21ddc4ca89d3287e26a44f18076a87f1e144edc8f711ae4a2c4fc49d392ee06dc4f58ef9132a180c3cb85f30eee18042fd89d313b6278e3a286f10dae459a4efc9e313bd4cc60e7953c93d750fc3e994c90b3606dc2ad85cb13d6236c45c8ef90022008400e8019133226a4b23807693d74cc43e994c90b3606dc2ad85cb11c622a477c89eb287f1f4c2d794c893d727acbac89d2a66325cc3e994c90b3606dc2ad85cb11b622e477c954d13193be620285051b2935ce1db978e93f718042fd86eb27f526ae2d59331306506de0db89ab12c127766b9983b308526ae4c2968b0ace16f44d589fb1df25ddc4ee4f2d83865ba277cc98524ba26544fdd68b0b562614b4585670ba613c44fd8977135625440668019036e0074072968b130a534c3fe89770c0217ec4ec86e70d9a3cea4fdc9852d165e2c4bd895d2d1626144fd97b7129127ee4bb80cd03025a2c8c189750aaa55924f9c5bd080a14142d6943e93a31bacb7949ab92ee03541e689852d1618042fd89d113561e34b7994d30dd526ae00c85fb003a06dc07689770c021bc41e5983f135527464bb80d5003a06dc00c80ed07620f34b4589850c0217ec8bb885d1286274494189f30de20f2c79686d1304d27ce4c2968b0ace16f4bbb49d1930a5a2c2b385bd036e2744bbb801d003203b44bb86010bf61bc41e5983f13f5274600c85fb003a06dc076968b130a25dc20080110c020084ad085ad271205b4bc386f1079660fc77c89f302b62742bc3d68b130a534cc1655eb8f7a36b61df87892bd645b24e2d79f13892fee2658fdc836f06dc4bf898517f6534c4c04bfb930a5e2cbc38bfb12ee18042fd86f3247e1b9c4ca89490d9a0044010816709960aa47c1895d076636b444f883d07b6033c0c78108af0f2fecb458973003a00640739840ad1706dc4bf5633837e4b5a5fdc1b7130a2fec0df897e97f72fec4bf55798b5606fc8ce444380d6110a083c8e31086041aa06c3972c6544fe1cc82af2c65272606a86d7078255e40d041b7930a06dc4e4894893f30ecca0641b7930a27242e284050a0a59444bd855313f236544c681b7039e4974695d357132906de20285051b2a26342a989c9003a00640738189036e48fc1d69533132927e64bb84c92ca225eca6188d7235a25744b08181303927a606a968a9393257469585c513d244fc4bb89f92f0e27ecbcf89c8af0f509446b982293f334ac2e289e9227e25dca0189f902ea03549fb4d2b9a562582b28c401002200842b185af255e5e1c68ec5af1a3944fe2fd86010fa6518c3758401236e25aa695c9770c0217ec91f86f12ca226543c485c513d20ef436b942912e625d41e18d2b09da44fab28c5c513d210142828d95131a) (ReplayFast.packedGroup 6 0x1812443c3291a1255fc1368cd48d0321b443f822f04da179413482c302823354abf8d088bc709bc04782cd1a3e37f40a085e31ace1aa442f886d10fe08bc2f282c28bc7023c283850503b20c5c71f82e1110e206c46888712e8208bc6a28e330d02177c2f1826904d618a412b86051b12381c32183e31c522ab41128799053e198a354c02f042e078a343cd7b1b1a0c5c6a64315862a1aa46cf862325f21a1c0f98a95008e26ac2868c7d19b234424d5c50315651a1e0ec906f0c2e00c41ff808f0c460754283850504ae09346dd868713560c0c6d18731045e21bc8dd88190c664e1433c8435081126ae6d485031a1614344d54cd98422336468452f9814615fc203858d09350c5620380a30b1a15fc18a849aa5c709a46bb48f5a38a02b218ac6a91b3e076483788f5062a0c0c93cc26f1a3d0c5635488f5062a16442c78382862b0c5412b8d1118fa088c54a48f58a06143447a8257156523d628188f51357063c53848f58a06375464b8223153d1aa66cf808f03b2321493c86a9049a41bc47a89ab0062023c8f088b7107609bc058818f1bf926ae0188da9031e5df48f048f583b21aa48378c85049a367c47a8d1f04de342a47ad2790b22163c0f246a9a4f2367c4d592e31c021a1430b808f0fb61aa447a92e590da5d02971c5910b1e079468d49ab9c7614344d588e8a4f3321420380a30b1a15fc12b849a91e322d447e88f10bba199290cd6c90cc9482e3cc8b3ea3d3045ca7944678a7e14dc233848508d1469e21a8848a2e700f40b5c5030a120c3c0b55117886a021a87bc61d0e3a19e2837c63d20dd42363108462a1071d343a38c0297d72fc43a28beaa0df141c282861d2955418638a905f8d121baa7bbc05101ee01ca3f5c7eb1eed41762c685030afe51ca828c7db157540d601c85050a12024cb3244d581f21352817c1810f7a4be27bbc6252df13d5e2f685ef0dd138ae00c801d01c524264848f571c563d541758f76a04340848179034a04f14740e55021a1ee409a80ec6e9245248627abc9091c560b8c1738f56a02b06bc08e83e90389404e99a85d2a01f177c117437386ea0dca464c02501fe01ca26ac881087646ec46484d4a01b0ff4b06978c9fbb10e44d14f0f8312529a783c3d121893be6946941a947f13ac2768a3e9dbb024c08a84b12f9123ce304863511e65074332452d877214b23aac0350ea913f601784fc9d3f06f4abb415f805a057a747c5a127ed24de3de89368f3f155c3cf44db8b66136a742c55b234d268e01b89a29d030094af84e758132531205ec4ed017936563e897fe881700dc20548818c2622026b8c12d00fd279e2d989e693b3186c4ec4d61848647a2647c78d2bb50b861708c8e9ab71a24bf14d51821e57d26a7c2ef11a91cde39b97249a7735840104d07807a5c12675c24b193d328e12c8ca2926316bc4984cb39a7600824fdcd4f004127de8ea85f7241927ce010905093e31b8c9f149ef8fa65a1226dcd4f09b527b6265945a93cf0e6ca8c49e3ac5250ea4f0c1752bc52486342892093bf02fcb4749ddad425ab24edc5af2cd1276601b840c8fff1ffc98a93f293af3f3c7f4820b1f6127262d09466938b05d491a49bf807252024d5c685011e22b4436822e934b1834474870311621aaa4d1c61b2a5e079a4cdc047061e07ba4ccc61522d125fe4bb95092af525de01780f50159255ebe5897712ae3e1a4bbc20d041639d24bac5af2da125664ac89752042083c82249758412080c86d4959a106417410d901292af085c7cf47518c2e1d42377c95712b21bbc11282231d0925664ab8e8120ae089c837495792ae2564106820f1d3d25664ab8e8f042a42fa4abc20b04260844749495592ae255480e820b0426408a4abc9572e8e085c10f905e92af403c80682252029255610182093051254e2e185990a8606d2235c1dd0016007404c846a92a31854adb494b93e2252c37c86fd1ff9252e7e486f51f8d2336466908d04f63c3a466c27504e63cda460cedd1dc60a3476247fba0c243b41468f1e8c0740247fd86f7200d17ce2f893b88ba316846754531a5fe153495e41b78786068606e953c83270edc4df416f8aa62332072c5a5014e05640c9402181ca26340b78973036e0084b10895c82df25dc0db802112ba05bc4bf81750ba105be07281b70f2e180c2f9816f0eee5ed430180e50be606dc3cb816f0eee16a42af8741135627ec2e9895d0042060407281b712ee12fc27481a112a6255c4ac855d0cb601dc3c29670834326544c0898d019a1fec7ee8531294105be8c180e5036e25d42008d7902de06844bd456b8c0217cc4ee41a18e8a26320b7c9ab0f2e57e44c0865b22c503960b780e52f3e2ab2072d4d101c905be072816f034114762d68437838a17620d0c01d0042066c00c80e501da25dc6a883cd03365d6a072c1b7034215aca5c80e526022762072c56b297210dc0d08021036e25dc6cb80e513ae26644a8855b019a5172072c56b297210dc010819b034206dc3008d970032007407289770bf614740668f068a3b00844bb89550a3a252a2b5c1a10c0217ec2b54437834218042fd84370ad71b9c4c08977265e265221bd2e5034306dc01084370ad6268c4f9817f0f2e1e1c1d89173068a215c8d688b9113e06844d2983925fa252c6b8899a834306dc010856b034210dc4d189c513e6)) (q (ReplayFast.packedGroup 6 0x1f6c99045e1831e00b46c68d7519be0b848fb83d39072221218fc31b06120be42c8858f06fd0c6e0548d9f03c20c6c6ea823f2826127467482731aed0c6e0f0831b1bb202a46cf82950a060e1c1e8831f155a13d41f9431f83ba1a54283850503da181432482711aed0c6e0548d9f03ba1a5418a81e11bc2344414a85070a0a14241b08dd5031e0c6c12181ed03d6379430287030c9235dc1078b3304e633a404c802300ae324c07e8a1b1a66047c397431b86c21a540ee85070a0a504c674836d04e60c7c6bb862d13550c5628385050c7a188c3024301893a35ea0f0c1e10152367c180823f06ce12740548d9f06c20e5c55683d31afe0ca46e4430198ee07840548d9f0d2a07742838505060218140f6862306362a52180c1e10152367c0ee82cd0a0a142431e831b060235ec6848d830bc20f540c7802d1136226441c887b23ee337c04c9413048607ac6c380230e06015c15580fd190d0c0631e81e10152367c180941304e209cc1948cef06da339a180c31b0152367c0ee82cd0a0a142412181eb0462008c027830100ae299418a8d131a32346c63e83d50e06162e07e8025055621e44148070862b028c2c6857f031e325c69b80fd1402047c24c43018bce1a0418a889b107209c4180836d0b151a061398cec8bcf09cc66a458b865209cc673431b841608946c143019be634542c58cee83c30cec0548d9f03ba0a5405181e106020c9413385e90c920cec18d80a91b3e0b341b685e70d5235341958d588bcf219444c85e104e237cc18a8d148bc335ec684831587aa063c1c84301873a078619d80a91b3e1a540ee830106ce0c8424e81e106760a5444343018152367c34a81dd052a0c9424e888703c3141c28294b681530a540518503045a02a419d85e703c20974700900d07aa13d20f0c86110e219242f3831501520c042f081df045a0a5405185070a0a0c1440d833b03be150429b86810e2641bc0f087b51a4234643cc8c0a8d0308b414a80a30b1e15fc3fc8681157607846af8e010fb639120f0c5370676150459f87b503c2302c6ff87991bed2cfe38b8ab6910f255454a45e78bc20bfc18a80a906022184136826b0bce0d7c4438d591c0a085c34295b08bcf09ac136826910c235fc66f85e71a51221e960835f19dd0c562f0831504d60d7c7054315862a348a340cd211a26163c2bf8d1b0ff2098c82843158152218416683151ada1aa443388390d0209a41368c9a8d03023c1509706862b028c05483010bc2077c430822d052a141c2828503060a0c540f682630d1241bc30286490d02063c3f78e2d1b06082c597850d090638423f7c537067615043da82250fde2cd2340c537067615043da85031bfe1a046fb8df50f320894acc43158bc20c14054833b060208b428185410a6e07846ff86811bea143418a87b51bee1e6460146818a06212424184511bf21c0c6fb41e18afe0cec2c785030a8214dc0c78b3b0fea39143d98abb0e8a2cfa054c5e1015237bc17c8d6c81531784430808f059a00bc44381e11a8a322c68882fd1ad6348430c81e910ce20e434080a8991700bc0ef808f059a37bc17e8c8b20de35ac0568835236a23540f486191c6d35ae1538a949917322c7174d67ac9a07a430c8e2c9a8b35142f041e183c217841168295014609746a2c2f71bdd221e2f08d4504d6221a6a2cd4503c20c04430822d052a028c12e8d5f167a1a06430826904da326c0c786809abf1c4c71d4d45805e023c166861503d24b9442f4c9b9af655fc676488785ee35aa180c5e1059a221c17f82f7060235b46f786a910be21b4ba18e3a8ccf00bc0168d048603178444382f706020bfc0ef8861011e028c166858d0a0e1414281857f0d1241bc691802d1ace38646af8ddf1c42351410d964d0f32219c4348839116a23446c480fd193647847078627007e1814a398633086a199a6c4c02d0159359e0ef906f011e04046b38d631bc2354c3544d6b86be37626b3cd4504d6359cb81835f1ab1359e080808f1aa7219c41c80ac9a8b183c3058d6a910f221c6914cd98c121a92443c57f0146163424c8e230bc22184443818f1c01221e047802d020202a441a91b503be41bc05182cd0a8214dc4438cd92c9a35b417c83051bde1edc9058e4499b3077c8378e2e910f077c344822d052a141c282825d03da1814324887184d2363a2f0c5e11ba121861378e408bc308b42c8858f058217841c38382903707b4a5582628d033424137826d1a3e55fc66a45e98a0e1414a5645e7835e0f8c2bf85370bce047c2e981c88bcf06bc2bf85372026072a2f2c1af0391178e1078d628bc3178c2f285e10bce4b8c18482691af5179e1348d4c8bc3178c04782cd03c200bc2f081410bce34422f2c5e3011e0b342f285e91a22354c01681410bc117a62f2808f059a179c01681410bc209b466d957f04de359a2f0c8610bc208ba2f3c08f059a344c682830d005e348430c81e910be1a0493c45e58bc6179468883091a25179604781d5005a05042f28885103621c411785e7110e20722f2c141005a023c0ea82cd058617a42f2822f10de205c443c04f03f51a1e6498309192d178e04781d5059a178c340885f0d52221c016814119b20b8416185e90bca0ca4117886f102e013c9f0868699b30754442881b10e208bc2f38269103a013c9f08d8e910f221c2f149ab8c92) (q (ReplayFast.packedGroup 6 0xc340c78d1f1a3618d4304973b283a4792186c29506190c5e14a870321810c566fc8dfd1bee5f0434186350c12507c33141d786120c040f0815f0152367c14a8a950486075c6fc8d1b2182063c186c7271665075e0548d9f03c22a54121857f06120c040af82950b1e5f04186833b05f20c443fc8315062e38fc7168dff1b9e18d4304818f1666265c59b8729097e075c399962f09de2cc20ebc1d70d06206447c973a862f1e5c281872717a90c5668f8d191a26343c69081d70e621f6c4dd91da861b078454a81ed0152367c121879706120c042838503062a1ddc1868d191a421e64688430d8f2e140c2838777061a063c5978b370e8a1a043f78dec862b15fc2c783090152367c0f08a9504861fda186cdf71baa1e646ff43098602057c0548d9f062e0c24186831b063e0c54712431f847e14fc2a0831e86370c3429b8301062e150418487b50152367c11f81e102be140c29f91b917ae0c6c18fc629063e07cc472864e8637346c71b850d1c250c5671b87991bc90c3629b8301062e150418487b50152367c11f81e102be028c2c685030afe1a7418684071092126421a84eb09d2114cbe08a3f1802302c60280fd194a32746fd88f2861b1a74051858d0afe126a180c0a30b1a15fc2f180a91b3e028c2c6857f04860c0438e91b909290c0618080a91b3e35841cf8e00860302a46cf831f0c86090c34781e10602342490685e68603063c53241e182be02a46cf853f0a820784186820d06020c5418f82430c9e32146554315861a080c6b64301861a083410180a30b1a140c2bf831506020c6c6414315861a082c0af831504ea37a218ac49d070e0c3410781d302be0be418885051a3238a46e58e2d031e18ec39883148a0b028c2bf858d0bc51276186820f041a082c0e9815f0152367c0518687093a344c6ea8df91bfa37dc17c83110d0618ec2f08dc71bfe37d439886110a1a0ffc41788b511d1127611f8309190a3782186cd8f03c307840fe86431b5e0c3410d821919390c3664182271ac507861868d35093a02a46cf830d063e078464b823f23724be464c41e1893a14140548d9f061a0c7c0f08223044e1aa411f830923724be46ee46a9805a028c6fc8dff1baa37dc17c92170bc2371c6768df503ae0504046805107fe143440a88ad11d1141618b8311192e088c6ea449d8152367c18681e102be12740ee970b0a0a32948ea827b18f114162828509007a5782340ce250fb638b224ec31f0446089c24e818f005a028c18283111b8a37840eb8141242e178467486811bb912760c7802d014612746f68e2d05f2485c2f08dcf19f6385c0eb81410d03023402891f707fe489a24ec57f0b1e0e1c3fc80fd031e028c2c6849d0bc7126c2f0c58d0a0615fc42484510931127614a8e291c4a1be43ed8b71144613cc394431f83ba141c282868f0c521812186c1e102be02a46cf85030c66190c1868223044e378471482f906220c246e58e2d1bee075c398818f062a090c8dc8b3b0a1a384218acdf71c5a163c2bf87f91c4a1be434187db0c221a8c4d391d8861b190c0f0815f0152367c2c7857f061a329464e82250d0e324c1c3818f05f20c446488ca903ae1cc418a824319421fe43ed89a723b50c5628191b91676143464c430d8152367c2f6803d03e6141428481dd00b65db20f0c15f0152367c0ee82cd0a0a142468f81e1062a190c68c822718fa00f402d802301320c3218ac15f1a3e34d463e82271a32485c186c27b19a9078628186671a0a086c10c8d1918fa485cacb8cd51a2e0234079861b1aa607a20afcd230152367c0f0815f28260e74700415f83c2063c0af43018406178a0afc15f0cce55fc6c782cd1ada080c0f1886303c6219c41c829d016507860af81e1070e063c3548301061a336c66f82190c9234d463c430d82be199c0548d9f052a028c166808d01e647dc41a91b5061a099c24e8d4d09fa361a186c1dd20de0c342f486491a9a086c6c1430d859a359c63b8d4c86031aa41c3815f0cce02a46cf869503ba0a5405182cd0a0e141418091f7106a20dc8da88992b823534324849d0c0a099c312839106460f441b68d5886030e1c34a81dd052a0b34283850519b6337c0f18649093a21943028267113218941c8832307a20db467741e18d5207841ce8c771af507860af866703c202a46cf831506020b3418f82f7061a12746c68d7510ee353218fc49d1aed0c560af866703c202a46cf8def03ba028c2c685030afe0c54101820d041e358c641906f0637565c24d4315859a1a0417b830d04e6336c6738cfb03c6217c43f82e082bf07840548d9f0d2a077418a831b05f20c441848c7702be371c6ff8d131bee35ec1078681005a077434a83151bee141428185090132504c0f5802305c2013c02b88850d0e22d441580fd23fe01cc8d38df482bf0c7c2c8857f06360c2418882f90152367c0ee8695062a163c28385050bc2057c68c8d21041e179ca09824303da346c3fc87030fb62f8c94e8d0107ce06bc67b415f86120c4417c815f0d5309cc67e415f83ba1a5418a82cd0b1e15fca0982430ff239140c7815f1b9637341078d4682bf063c051858d0a0615fc0a082e1110a21fc40f889302be0e441ca850d079a1f6c6a18e13035e2124a5d81c48bc30c6c63b80a91b3e0c4417c82cd1b1a34246ba818f0bc2504c1218d8705c2) (ReplayFast.packedGroup 6 0x35fe06e94ca9af7010cb884d7783b2077412f896697d7420c5f54d75959a0e345344d679ace2a5a3f7c7ef14d535ae757903f044244d26b3c33d1531358e10b8954836f06f40db49dd93ba45ba64ccc9921f640b417591069ac317c4bf54d5fa0160bd47a74c99993240dc16f91229ab3014c31c95269aa73e5c801821b1f9d35362c283829a8f46a45fe909920ce09f486b4bfd97fa41fc135905497fb09a413890a2842f351c10b8bd317fa4314101907297fb08145fe4d47a06e4094111820b1cfa2f4c80c4d45952a348610b9037204a088c73e42179a423a9410b8e9a9a430874a4e4d1f8806101425a80209a370b148f54d198d2a1bc23e0c3510f81345ea7581f29a2b1cac31e872e9043003c00f8167104134467dc8fcf04da3c22687c27320a5342628197a299f75aac7e74cef81ba521a5e7c46f0dbd2efe344871124212ef61359042903f3dac40f8f58977700ec0b24bb9adfa2ee417582ed1eb12ee67b982f5206d2e26aa28eb6970b01144594b7f852a040c07b8ec896f717b4a0a4a39878a0fe22e8d25d078a19dc48b879310210f861e28ff285ab39641048e5a837306e416a83a307ee0f141f082ad055e174451c8b271a122e240658f0901d25e648024b278b5617622e8c1b91fd20b541d183f7055a0abc2e88a3516f60f0c5c245d183720f8416a83a307ee0abc36790091eae33f42e88b272f320f0c78480cb14f92c9e8e985d90bb64f947fd85ad0aca245c3bb84d12fb62f3a2e8c6cf055a1e246848b2687c30f8416a83a303720fdc1d682af16fe2f945ef84d31a122e2406585d116712ede1e183f696ff06e47f482d507460fdc1d682af0f122dec5db83c3170a2e0c5bf93d9251a4a125dbc2d5074606e41fb8fe916f60abc1e18b8517061b3c26990091ff6135c3764b7b8f120eb406594b51e12217470e89431f62201419482811fb20db47dc4b27943628e4a5e8a24946f146c183922c945f51f4b2143eb80ae5cf407343e1855a280216aca3707d634241f081b9055a0abc16a8bbb145e2dec5938bb9176e032c0ba8e8e85ab0b545de8cfb2e8a0034ad24bbd85aa45acb9385f12bca33ba51bc2af055a06e41f583e11a120f14bcf8a371a1e2eec5bd8bbf164e40bc5de4d0fa3a616ac8ce81690ef65d1251bca35144a28e451b8a1b0d9e57aa682c7890f7a05d4a0b4bb789a2134c5db93b117710b5668782d51fa6341417182e71f1655b47eb42d585a20b5416782d31fde3e3cab68f489a1f3f6c7e8931905b20b6c7a3956d1fcd34261e183ea9a0b3f447e982e51e8933eeba2949f19f533f62fc91ec99f733ec7ed8f8f05d23d2267dccfb1f1a0bbc7a34cfb85c60b9479f4cefa5b233bc17882e71f1933be7f382e31f2926f63e6856d8b6615b21f5c1b907320fda0dcc2ad055e0fac1f289bd1b3233bc67d9677233a38e42c281b502f606e40c285830ace4f94aa8933d24fe2f5cad297dd0be217e426f867899f726f41ac4cef9b3226f46778e3919ef49741ac4cef9b320f941f582ad055e559c713953d2fe60ef45f28bdf1472134c7d88ffb051660924dec3e519de26f471c8ff2937b0f9467783eb1fe63fc41de89bd2fe63ec413e832d1f723f6411e823b05f60bf48038ed91e9e402c3f995c899df0f947f983bb1c4e29f2676c7d324a933a62d78563255d339e673821d0446408a673d0bf043240c266fc3bd281114460ad851099b71f4c6cd4cd589c21baa65dc1bf24e1041e08394c299530f6c44f88a7194b4a2c956934299430a741db933327dd327632d84d10e19326e1a293730f41326616882d5209d08d611a8699031a166264bc181267d324e1a18b3e992315a43c693c29917150434992ce990f0f0c1cb83f69907169c9f44c8187923c3a63ec0570962046c5eb4c79860a527a601c6f519013006309803108112f8e37a942097af02640734bd59f8a399c07e8ed4967f2a641a28aa4965f09348dc4a3f8c1e08848b4475794ea1b44537473f8eae1cfa511c5b3093126ee08995469357158c21049a783ba0db465d49978b5e4d22480c5630a9d23ce2d793c491cb188c33b48d58ad2118a44dce0929f6154c583489984de3ee2354c6a91fe521ee2af955290ef423433e48719e52218e139907890c30024a2248378d8220be05f8498903f40dc169902c903719f489a4317aada0c5a186c30d1d0520562a992568fdf056c56a47cb8ac61f2a25ec403004232cc71586e109791f2e34387690f5d1e662ad87472cda4e82399c29b1f620fc483346a9a2260fb489346878c42187c95746818ab25afa333d1ad11ae5b1a327c621092518ee2d089008bcf0a3483c45e38f1a159c6ed861f0f6d0c3618690768a0b157c90d44f78c8e10ca24ec0612a9d0f46abf9078863f169c3dd8583109a24cc0ca87cb0fc50c6e27b81c4862f47443169708862b011cb88430d84424042184d075218e080c107820d20724494b898ea68603136423794332789078e0b4949283c3185481586a483af1854ad788d482bf03f405940a98602057c16681e10152199c0eb858f0a82202c0f188671072219444c8e011a46063c8fb8cfd07220f341e88d491c1606bc1e5430183c259720ebcd6d0153075c184830103c2057c0548d9f152a090c18a83171a3238940c797c106190c5e0af81e106020c240eb80a91b3e2a541218315062e)))) (q (q (ReplayFast.packedGroup 6 0x1dac4e4882106760f5c1c6898893930e744b3400f9922538c0cd878d0a16509ca2190a31b6e1b8425e83ad001e0cec1eb838d02ea2c245758af7098227221ebd29715422bc414b83d6801f003c928495792ae25ea25ec405097942fe37080208643462cb18416786862a82007c1df001e007c0ec81670641255e3c694472146255c841c38d1521255e3c6944728860eb44ab833b2105428ea1386e100421f4c3c6839f0ece4e242878585198e27ba846c5531515420e94b8a8a92af509c37080210f1a0f34a2381c90dba1b644ab87b112be1daa4abc78d2522509c37080210dba1b64a23866f0e3231dc4ab876b13dd255e00b800f03b226b40428956a0a717bc82950238bf2408a829cbe10dd5414695f9462a05b42e4863832b20b1273e0ad953092f70f344bd89cf247e071494749cf92f648fcb2285a5205a154c2e588d711c623748d688a9120e40c4bea8a8d09a640e47b5946507121b2c53f8a810e161a744e75039a0262a42816ca8b205a5dac7e85031a2ee27fa816ca0f15162c1458482a9301540ae06795a6a04717fc3755013871a3daa31bc0dd0c6d25ee91f897aa01b037496f4fef8cbe1c327f3c6eb0d12125a678c43f1ab125ee6788b9b279e0eb47f3897b15193f9e9e783ad03025dac94d8fd099e32e6c2d28cf115222a34545838d1faf154c2e58fd391c622a47b5c29f075e0f6a678c18119e23daa7e8d775158d3dae58283b1253533c66788d758aa6497a678c97916112e6e2b38aff89e2499a251c6d109452b161c4838d17352ace1c4838d185125ee2d28a8b0aa6172c47188a9273e29f24bcc29f30151ab61c48d7487f72bfc1fd8f6b094e2acc5818a891c8225ec4bc8db32c425dd41c38b010d5a2b12559ca89175224bc5808ab303922becb7a8cf111ed365699182331b290fee57f8f6b094e0fec7204f958ca244621fdc3fb2eae2c0a1fdc3fb16022aceba68ab29f1f13bca7b4f8d873e4a226ecc0cf27e52bbe0fc937b27512b8ebcf82ba92c30f2499844a7894e2bf218dc31b29b9129e2538e411ed62bfc1a289611512272c95a8b02941b0604b4a49cb831216b42de83c9261e461429d85410f262f849ef44a7894e2bfa452c1bf13964bfa253cf6b17522bf47208b01071a129cc068b02894f2c04b108a8907921f4c0c483450f0e16ac950829f075e227c45188a5117e22e4420890725fa2b8c27491a1141a04245778d8906b63762084c6d10996033c38584a702121a749d94f8b85da311a7b5cba915a921de43b86769e934a2c0c9469b853e5d7223ac4750d353d161cc938a9e7f089c9c74f0f8ab24e32753c29b21d5176e17c825e89bf137c2ed4e2b838635a270bc8d725164b52634c3992f59319e2c9859506fd2f362c085930fe92ea65e68ba92a2a39025e6ce41179a25263ec8948979b29c47208ba90b564c0c6334ba985da38ac5388e41175213bc933853b24b6534463345fd9a2a1cac2fe846f1c2d2ea65d483cd2f3e13d25d4ca7105da38ac5d48b0115fe49745e64ba9975229c2633cb01179b06049668b02975339040e08bcd1d4e2ea4633892f18d13a9e1768e2b1c822f345808e41038628348178b02979b070c1e287d3101a460c29d92670f2e4ef4af6867d1d762f3457e4e8faf360df4b034e838c7a1eda720c2ed15f52e161de8e3e8fcf21dc23445fd8e5e124c5c284988bc7159c3f3878d0bc617f433c87b69c7f43441f491269c6f1b343ff4e338cb638b621282a12a2538ae57d81c1151138a626992989c4f04042e64e238b4250d2710c5830b26125270bc4710de1384e27986c1236e565c3974e11a6524dea707d4af07b21d041c391808d7303543c046af8d5e1ae2705c389053e0edc1ed889f114e4a2c95697a127b138263a08e049c0f4914b074e05874226f26ffc9151c6937de1db8df69bf30ebc0fc83431bf25f5a6fec1f91bf3227c4539329255a4dec2e54df7871a32a26fac3432b0136661da8d989be746dc8e889de9bdb07e41a390729bd31c3c3ed879a9bc321244ef4dddb00a1ec26eac4eb2a0137361da829f2d4933c646b92a714192a7e2d08cf085db373454f82ec9ba30e74a094853816e214a6e5c48504cd2a7e5388b011b962b546e883af071a2a7c65483db1606229c91f92ad11ee2bfa54fc297153d37465388ad5071a2a249218343153d372e5808a711ba22bf46e58dd514e21684a3d8b0324ba2bfc4e08a9e9bab134c2638a0d036e2bba6e5ca711602171454481811b962c0c92e889b2cf937462e28dd11512375444d8aff2c62236c45c83c303120e5c4bd897926ae2c0c3e990a920da5c6466d8a9f055e07b40fc938f20ce086c80c4dd5878650341578ab29ba306044978b0324ba2bfca838a9e85db05a46e68a7116022b141768ad52eea2a243cc96e115fe35f691f8b0285db2b1458082ed160649743cc8afe85db1ef43c4838f0b4224bc54483c3077a20047be86a912760bb46be4dcf87860ef48934dcd8b665e745594dcb8f1233cca5e85590d961b3457196c315dd37261d791129b8f134ca3d4dc5ae3242a26aac3c11aa936ee36794bc87c30eec1f04d9b92364e823cac79525fd326e3c38c9a9b33247c1c4926e9b1f1bb477e4d8d884a1ef41e080d52549318636786d118c136262d593489b0f52644ec4d8395561afc566473d8b860b2cb6b873d2f5d) (q (ReplayFast.packedGroup 6 0x35fc0ad979f155535fe8b888d9109a235c94592690e823dbc9288389155532eebcf8ab48b4b5e7c55e431b9976003c2d2831b1afe28545848df99bf22a9a6bfc38d25065bb44a092ad22e20a74507431b8b4a2c5c585831b142d32ee00783db19761e241d98efb161245c446b928b13f2201457b86cb1afd3bee94192cb12820d0c9569171154132ee58b838d16160ebc24f929695c70e3455d449f86862aa21edc00f07b6127c5718cbb1b860f3493881c509ca1bb4099811f0a16523c0b492651df549e61468f0a9df73d8c77d827b1f0532ee1ed849f19761f6492fd79f0edd2b8e1ed849f001e2b8c92f526f870e545c3af525f9b8649c41e681c509ca04cc376948f24be0a7c36790f2a4bf142c0b49227053e3d8a571c3db093e370c0078cbb24be0a7c57184bf24dd348e6918f830b3212b4376526f8d9e0a7c2d687d91c6a24fc3b7890728225d2a571d2270a1605a465d83cd15c63d8a92fc49f291e0f6a24fd25f093e45c447188a910b62a8a92fc49f16093f5e0c7810c937b1e24a5e449f937a003c7eb90130f120ecc563849f27b13f5e2d28acf16160e247eb49bd87b60e7c3b3800f24de38d44a089bd24bd49be1cf8767137a2af248ace35122a3daa932c15b159135d66ba8a92a4bf4ab48b88ab4a4af056c5025251a6fa4a028f6c985092e1264208942e860316ac1804fd382b63f4a8c5c4d927cd193614e96ec80cf153c32680669fa70e248c54dbb84521c321edc3db161e0f6c0078b17076647b471a43db9b76003c1c683db1fa62c421edc38d0ee20f6a91ec38d1fa75914b7643db9fa636ec00783af071a285c15483db114231742b385bd079a2af45678a45873a2aa415e8a4498bb056c62e522782b62b3a7e9cdbb001e3f4a8fac3b31522060494d8b08a11b24bc84691a69fa73f4c5878fd3162e16945848dc714293f4e1e681cf071a3fc47e9839d23ea0afc7e74fd38a1605a4a8f8fd2a4230cf4567920b873a2af28ffc343247947ce3d991f30f6d476e1c685a50e9a4994a6c437d877214a4293819f06fa5bda8c5c29f076e462cb4d83da8b73187497940eb8f1216e48b6817501d5404e0ad8f8d8712476a6ddc00f20262c5c5878789001e3e348ff8dbb152147fe3c483b3195e318440291ed928622a48f2d39f154d404e7c6901323c947ae3de838d2315404e3de838d250648f44a183431152404c55151e5801e47941c6800f2dd60a7c58851e58ace58cc5494f8d801e3e341c68b17161245c446b928b07661e2440286cf161d476e19e974ea3b32c446e68b16a34f2a2c5499619152142fe1408fb88ee31b3c1db87bd0ee13f4e5678acd158e0ecc9824f8d9fa60ebc5878f8d16093f4e8d38fd3217d469e8d38fd39fa645c28d3cb0b23171b3c1db8770a17f2c243de8b0a9f1b154ca998b109edf0e84a874d95a092320262fc8e31152606218dc553071a0c6a62ec74d1905296e1d4951683c300dc0f04a459b5207e4aee905893930d0c92149858d8a57523afc38d0749143e3af83a90f8e12f4b0186bf0a1e16044e4929d1b2a5bca42dc3af052e4e623afc75f1b6d1ace8bb8b9289c7291485f93dc89570a7c52d43cf98be131462e431b875e0a74a41400f801e0c6c565815b079a0d5cb80850b28310c6e1e7800f130a260c18d84ab2ef62c4a255c00f079e0c6c7b78a8f071a45dc42c88c310aa21340c084e315ea03542d281970146138c57a85ab28464a8c574853b084a5bcc36584ab08da3e3c55c431b801e2c344c18985079e0f343e98f8d151e53f41d8917710b2230c14f885b162616b41cf92c906361fdc3af8ae90d661e4cb7986e515ea1ae626186b89f1b0f244e58b13075e0e3455c839d224d3dbebab83ce9ba3511c8ec90a297eb16ac43bc4d927890f3e28583cf02d2003c1e6970106ae2b2c0ad8d0d151e0ebc1e48f6e879f003c1e78876948b1f4c7c643cf8792003c285889b0b4a2c1c2e588e311520f3c3e98a4517ea2a92522c983130a0e1c1c6928916250f3e1e7800f10ef0ebc5839721151d0f3e1e6912503120f243e98877001e0f341e7970106ae41b4522918b0a623744694518b801e0f3cb8083cd06ae29148ed800f0792462c1e7c18907921f4c43b800f079a41b41ad83cf0a6234a40e78dd1822e1bbc55243cf879a21dc8d383c923ca073c4b08dd1079d479643b91a723b73574a2380dd23b31e4c88e51a7879206243e9906d0702430466b82f705fe221a8c5c1890fa641b41e683572e022ff48624a458a1605a41e681cf1f7a3d1c0ad8a44a24b1e540e7811d1ab921de1e688772233073c3ca48779b06003c88c9107257a14c429d85490f26045c08f8876a2334464694cd292579446600791078c7a55bc48b50fb80d202d2860c39d2151428e1e491849b0703746aed4471a530f242a693fc99af0f240c4838495833e6c7e382151cbd27266ae8cc692f734a4697827319ad255e12f8d7b04c5003e4bd94d3001d20860e78fe887af01bc737400f92f6003c41083d70fa6518c3708021070e0e241c686ad1b0625b494f87f287af0f340cd81c90a1605a4a8f895706765ee41d683d692af1f4ca3186e10f1a4a44a718d0d158e2b0ca4a8ac09043003c28581690f1a0f34a2381c91e9e056c54043d7a52e2b1a007c97b12ae003c3b3819b0f1a142ca1394430dc21b6436e84bd075a) (ReplayFast.packedGroup 6 0x520c616816683072b142d0829f075e520c28d81678ab22a120abcb0902ae2a2a0a8c1510b42001c1e681c902ce060c0c88b17161e0ecc29691e483230e346d5920b1fe1060e54883cd03920e347f8839d14fd059e0038151014e059c0c085a103062c3c1d8891f23c9060e1c68dcd24860d0c5514167879a0724548876d0662158c281838d02ce577453e81f92f520c2c7d041678ac61e343da91a91bea29f20a8c1511612055e4bc8b0482a3001c545414585da2e9cbba8c22814f003c720409b871a320a003c00f0136001c27d923f29a61f34581926f122a2bf2003c00f02ce026c00380a729a62c3c1db8a151c6a250c45497d7154d029ea6980a681935c8c8bd40a7a47a001a052c2811f95001e6be864d247e258458b86ad000e534c58840078b4e48fc5678991131e264c2d4978b0a0606242b385c30552460c57684d126e2227c45080a7117e2134499831f029e05440ab920f0e821d643f087e30f921a8434f857b0f761efc31981971b121a340528af9000e0324a0340a7af1626442d3918315da134428185a912621734567898f1326159c44f88a1117e21344998c83063e06449be81950fca1d043088743014e02940c1869f241e21ec00a81450a9e1dbc211843315f2129431980c927b52586a69864d247e2c5c91f838d16220aa42b385c3079a291455e464da47e285a04dc00f013613ec720409b82ce026c3268961142a16846fc496182ce026c1c687bd2dda0a7465d464d98ca283c3268b0892a74a0c580492b8e3644ca2d2c6e128c5026e00785a509f6026a42dc76528dd026e04d838d247e2c5a3e4c503126216bc0a1d1952ea5026e00781670286026a2bcc4eb1255050e2d28579079a073c91f81892ca21f244c881432b3e5c8c61884eb245a2eec49547c9aca248fc2b1818927d6152c4c881432b3e30c433984eb2f5517363c792cf232a50122bcd23f1615026e00781670b4a026c2e6431f8a0615e4236831f0b311dbe9a487d7232a4b3cb5a45cd879a073c7f88a1716162c442d0921126e9026e1e68961039e026a20bc4170a41026e1e4917502f606243e997830f1a4af4b2889310b5e254c4f8809a8b4b48fc3b74167aaf21f240078e4109f616941c681670b420edc55383431bfa216a2d2c5cd02ce16841d985a5159a2a9c19e8c37268116961e692cb0b4a359a2e6c167076e1db42b185cd06862a9c9ab85591927146c54d45cd8f1216841ec92cb2d4e227c453814f25164ab495b89f9100a17342c08af70d9612fc06e84b898cb0e3458441679612059c9654c5f873e317a631d2b9061e277a62fc76d0312140c2e187cd0b6256848ef9180986f07e414b889f1c22520a605c27f213d27ee13f907893eb12dc01049e590b62a9a20ac4150a411f26abc87c889f7170c0c484fa8f93003c6058c3713f61af491f876f0eca147cb11856312624da483187f3029e164c3e48387262627d44f280a30b4215648c68190986f48fc3b781890b86050cb288c37245a2c2c4c8959f186130deb2889310ac65af4acf8b0b1862146c2078c210eb246546164c318b422bb457c8acf18be560a0a1c76d0a362c2c0a1838d162d050e2d08aed155215641d78142985f16842e5855915d930b62d789312ca2158c281922d081e3084b5e8605028e5012610c4ed2dc5302e0078189247e1dbc28185af18161bb45858b1115f20a7c26386d1308a4022605c5c301ba137480685cf0c8e30da401c2ed18c51dbe1768c64865f46dc9d88de08637053c0c840c78b563e3a007c80318421f6419780ef0636003c063891518161dba610c32f0636031c3268b128d6714f49fe432f8636031c359832f2026291a197c0c70d660c6c007832f07722b2c8ed8fd315722c4c605d74d16190cbe0638c0b0a1605a400783cd065e031c547432fa2de0cba605c15b15951ace3598803801e1d7c1c6800f018e200cba68b1290070c6c06383cd19262c345528dff26b91ace359831b018e060496e8b0d001e142c40183b903021ef4976480396260e7c93046b38636003c06386b3151e284c1db8caf24ea2bd458986d70f7a200c5ccc29715491ace0638a130636003c0638b0d151e0edc14f8caf1afe2bd2197c1bf06ae3d1a007c32f0636003c3598b98801f0cbc3598d0d22e2235c94580c7001e0e24618838d185e0e1c0c48c0b1c6a136c6164c0ba3fe30825ccc553018e404c6798b988d670c6c6868d750d6642343e68a5a8d670edc846917111ae4a2c8d68387018e003c35991791c6a06244028c0b09b63372846c38d018e2c4a6bac0c71a1a0e3463687cd14b6301a686c32f0636031c1d9929707b70f34649432f818e2c1a18dc00f018e2c520bbc3b7252d05ce36084f30562277c8db87290ce621220a1c2972905031e1ed831b001e031c1978143079a4e740b9817682870f34809814315010cbe5498d0d2d262b3a0bbd4bf1a1a2b1a0b9c3cd02875d7c1a440c7801e0f6c18d80c681cb0d0c53e40c7818e35d4a698b0a818f0f6c18d94d3001e42348fa409183f20d0c1d98789059a216c44f88a126524a2c4268919065e4a040b98177058215ec2bb87bb0f8603940a18abb110a0e7440e8383018e02941168090a3ff1e244fc4efb853a0ecc6bfc789266627e22aac55529b132ee8ff8a008b4b0e343de91fe86370f6ca6983db0636003c2d28cbb2d26))) (q (ReplayFast.packedGroup 6 0x16a42af84c30f45003e0ab800f000e0fea0abc32d0af6055c3ec80ef24bd0cb6003837d000e2c4c00381570af603bc326832d031219bc252983308ea260cacf44758af6001c57a8efb16290cb60c485a90abe140c1e692a30fa60f24255934920da032420d916f06ae555c6408cd7075608e485d9057065a42d220dc5bd0b52140c0c487d30b3211c423983c92f0653242af847527e2008c9fe8063233e56443ba841a8cdf15ec00382a92dda2c52326c57b02ae03bc1e681c523a515ee0038a130af660d40ab4633858a05322bdc0071426001c0ab83cd26ee2c341e6800702ae15ec547977526ee18cc1c3864d22ee21744a18e35162919362af87c724924f2c98684e5023e56a48b796148c6745dc8d6889f1ed612922bdc157079a4ddc2bd4337866e4ac413a89bc8af718cc00384a50af653f434d4633800e2a3a2bdc007162512960038b0c893f1a1c33a447582c625d2219c55f15fd108e27885a90a0611bc6c496110316214cb3591ee8637169c42689330636493a1d4c6d71bb10de636d823308e90d260c487d307925e0c4e996b686631564b18430b84da427a0abc0070616055c5838a8f162a36ac58983312eea2b2a198c00f000e36f41fd41578692001c0ab830b162a0cc4565838915720e841db83cd0f1245bc1ab934122123f6c44f81af039e4a2c79282b1100a09ec85c4331801e001c1fd85b106610d26003830b162a0edc5838b13071a2e6465443318ee61af4a35430b82ae0d2425e830b001e001c1fd838707120e345898dbd06610bde0e787d307920624998853125fe0bdc83686e102f63e8c5eb82691f690d261d78007079a1f4c1e49125031241b41a4837920b50df61c68b1286f307e45524349852e001c5524331939a1d72185c007151e272455242f7879244947e0419798de2eb44978c6c82af065c00381570b420bdc5478b0d159606046cc42f782ae065c0078007094e2a3c5868dcd16261dccbb88ab8832f001c1e68197039e0bdc8b7965485ef0c2c0ab8007001e129c6de82f686170f3488c819782ae065c18585a1000e2c545868e0b15950c2e1e68007032e0d5c8b783c91b910bfe08e907304e243120cbc00f000e129c6de819685ef001c58a8b13161a0a7c6fb4197800e065c58a8b1323d62c320cbc7d30f2a511c6ae90a30f26037408e8117223a42a48608cd705ee0bfc6a24157800e2c1a0a2c765028903963c6849f0eb24a74a1340a7a3de1f2200bd1d326724f2a003c0170ace001c1e685ab15fe07142eb4017802e039442d80a6828b158c83185b125d21af43e6934481cb001c00b800f01ca05140cb830b0f9a055c28f814f0eca5dbc1988e0517dd0cc6679818106f9055e0ab85a10a3e053c3b285b12ede48dc1c387f90d8e2fca185c30b0a3e053c7c687651c0a2e2a185c1570eca38145ca419782ae147c0a7819702ae12941d8851f029e1d9418583891c0a2fb2185c181246e15c49764197972e3e345d84157ab42100428f87650b62158c3c693cf28ca1f1cb7f87cb0f5e1fd4344925506be1cfcb5e8604828b0514072c1570616065c0728331077206042d088cb0f761d9c1e68349075215b2198c1810b420ec448f8aa9273e2c42072c51f029e1d9c54983310f120394b5383870f9a0f342b6834886630edc549430b8f1a1f1c0cb851f24620c2c986419785da055e0ab8b0b03232a2c0c1c8cf1609055e3e38afb0a3e4c34185923282a31e34a1381971921005e0078007002e05440c18e4102ae0cc42d08181079a0644bdc8379075a247c9a0896c86630cc450743798ac617043c6942724ee267c0cb4331956638f20abce4103060f340e583cd13fe055c2b185c10f1a509c93b899f093e1b843ac80e9253a3c2406789ae832f127cbf341838d5a060c19883790b4206048bb8855109a065c8d688d71c4e5baa1bcd77514090cc67e88183951627fc2d08a8d30362a020a8c007002e003c0a88183071a0cc48418181077205d40cf91ad10ba235c4a189530eda31942d085cb0ab2146c575433183060e341bc8b170eda158c1c683310f1a267c24f898913dd0de61c688028307060c3fe83791c821db40be851b086505f63fe817c86f3060c544876d15121ff4545851b0845060e0c18e410af616841bc92368af72c2c3b6856306621e344cf849f12fa27ba0c1c3cd03962a24549876d0ac6140c198878d1922267c24f9063010e43f40c189ee894b5dd4615449f8ac61da433787ae876713cc41b41919fa206446d5977515990646bba8ace82af2a4c54896e11501005e053800702ae005c0c883b30b42127c1c68b170a5a279224fc49f13922a9a24fcdab093e490a219c433162e387c57544339b564e5c61743b39522005c07283b288472a142ac91a687674b2c5494191800e029c0ab8017151605f6584801f83024b345854017879a0644a1386dd0dc232cc3c685c10ac6140c93b87590ed24a7400b801f02fa153c219835325210646659878d0b82158c281876d0f5e19bc4f78017003e05f44f986e1284d060e0ec969f1359059e4978c2a82af0544003815702ce16840c1818107661ab40c88b0e876736ac8ec418395222b1454687711525059e7e88a8a82af001c0a880a702ae059c0c18b0f030216843568191876a58e20c1cdcd2eea2b220b3c157151a2b142d087d30b82060c3ac829f075e) (q (ReplayFast.packedGroup 6 0x50243b28337001e026c3a188d725165e5c365940911b622e42ad878513f20e24007809b0e86235c945940f0f76296a1c4cb0f15ee0ac41a284e724b21e8219bc3b72f2e1b2c3c28ac9068a2b3435f89f91c1e0e34561419f85ee067c41b8a10833f003c04d83b728120e243b283370e86235c945940f0f76238c454819f070e001c35f934b07f60d14007874311ae4a2c1db97970daa503c3e187c50eca236c45c93290ab61e143fa879d053a09d43a48947128a23aa1c4c64d14290cde3268a0485ef02445828091066e0ac4007809b000e0d149658b090f9a0e8435f82f72696226c1c4935d15410e362c08cee87130edc3c2889f11464a2c45c979713f21e843658f9515e10bde048800f068a0edc00383cd158e0bdc1ab8389268242e4211889f035e4a2c792827b2f2d0cde04d80910312003c3c28a0f068a201c9618af116120e8426d409b81360cdc3a188e311525d440074337801e02441a29751075e227c451932911722bbc55042f7800e0f341ab800f068a024456383af3029026e04d8091079a066c0e4800f05ee1d0c46b8d97235a06040cd948d20610bde04d82f7074202441e6819b0392003c5858b050a1e2b1c1c4842285ef003c04883cd0336072473c818116121d0c46b8d97235a523450a409b85ee026c3a188db1172003c2ad8e092c1d0cb6048800f000e0f341a28357065a0f2489291131e0e4442196d819159d0bde04d809116162c145458091075e001c1e687c707421e546ae8f6f224a06241a483c906fe0bdc0888a5f2a090c7e15880bf2cc50bfe0b185af2d65067e1a283d881370244007809b071a2c2447b88e31152279204dc09b065a0bfc0cf8a8d1aba511c85190c101ba1e4c11986ea833f0244007831f033e2a2a18fc2b10fa60e7400383cd03120f2483683db06b642e4835910885ff02440078b0b033f23dc18f88e281370cb4048800f000e0f341a28357013606240cf8337075a0f743e9906d05fe35721eecacf162e1e64585433781220f6488988a707924ab43a18b0a865b02441e681cf2c9202441e681cf001e001c0cfc3cd068a595204dca8b15221e645404091833e0cdc0cf832d001e026c003819f01220fec2ab83a109560f7496444ab801e026c003819f01220fec2ab88a109562b3a3afcf57060112ae95483dd8e8251fc007432d8ebe1fe20cfc00f068a0f74196819e87bb067c1ee8a8d0122067c46583dd87ba06fc65784ab001e5a643fe86ed001e001c1e68af3068a1b5c1ad8fe4904b196c44043dd812212ac04d800707f6003c2ab87d9074a3814b2283b707b912ae048837d8fb25d341d2419f801e24540cf8a8d0122001c04d84a70aae228454092c9075e1d0414f837c833f067c0df80912d2e003c048819f122a06fc65785ad23424b5c29e93eb018a12ac5768af9053e196c3688824922b067c048927511975a4c4508a8089572a344e58b10833f02440cf87d90749067e0cf80912e9a59121eec74106fb1e1c1a291a4833f0ebc04888cb033e1f641d2800f068a0f7445188b901220e7c00785570f9a583c3a0856c833f22840078007079a0d141ac8acf1fd2444c1e481c48123067c19b837d012255c4548409186fa2a4450a88a1159a062404d800707f6067c4c5898701222a9a1bec19f071a003c04d80071ae60fea0cfc4ab06fa0ed40c08175033e215c968800f2a522a9a255c37d09562c5c50a88a515210df61c6837c89570a7425588cb123e24545489757124e2c3a4a9c4cb1c65249e0078557068a4a8445188b927522a9a48ac91511950df6465800f0e8a155c1be491f91962c5c48ac00f0aae1d143c38345075e5f3a465c00701360fea450c8a10fb2003c04d800707f6056c1c4834b059a05a41ac8f6d07420e92450c00f0136001c1fd815b0e960d2c1668169079a1dec1ab8f7091031b343868903117e4a2c5c84751a9c20e0204dc949013500d601a875090f7182460144d58056135242dc11129012156046897e906f5efc0074803842a43e23fccdb3001d1fd698f800e8fc300a451f47cb821e26fa3dfc30525f51df608b8e748ee700ac44047698c1e5c0a3b2d36f001d1d765d48b468e8723dc00740078f2e001a39fc6dd0db21b8401086048d5b048499a444b8bda112a34dce0d2ec91a363b296348ceb1f1c944466f813253a2326c3b72d3915ee3d5877c8ad702344bb44abb02e003a252c06b1d6911d631a8be28137026c8e94433a9365dfc07b937e88471e5c1e68357068a3f6a19bc00f068a0ee419b441b8aba2baa0c6c18d08e64bd204dd7e901350f7e794827321a10df6b078927063f22a498541f78f22274204dc1f701360c7a196d2b5001d0c7e18f8b0f063e003c8c193cb097e2c5c8698aea863f003c1c6831f19422c4218fc38d001e157c5f09183279612fc1a282a90b52157c1ef88a30f462b846068aec83ef0f3404d8433038a2854508800f2306157c5f0838d03124f2c25f85a90b7a282c50b8a090d9a1e143de9439084a513c18f893a82af4edc0fb409b879a026c0e28157079206243e985a90a06106c9a480c882af0f3404d800f0f2e07141e487d3031216f42d485030b324d2423880c910f6522c37590a2813706fc007834501362c3c5068a90813715ac00783450fa65884546895f08462a1c81c88a11146055c542922d0a36053c3a0809a82af) (ReplayFast.packedGroup 6 0x10224f8c45d18fa44d443d913893df09a483c826d0c8627b68ea8f2893d300c460091bd0165279607f95ba93c3046c04149d3a07e079c3b48203226a2f4c83c49d1825e3fc24e6c63d27590666775802521a203f481f82190c36066405949c98d0a427a4dec439137926fe05991bf2e7126f630695ba935f1824832495f811e02344af909e935b25fc899499f825a3fc24c5c27b2271261e2508b5a93070a1c89c497f82663fc23e2c7c5213d1df63be8279224d25f61e8909e92f3114c8964977849a35aa4b4ceaf207e35ac103861d25e641e24b3c2bd240a0fa4bbc81b892cb44e463e8f2892c309fc794495fab663ca24a3c78922a12516258911c924f2f645e2829b1899247e80a8ff091032204538491584ea41e2475d7292269232e2d6940090ef08f443b44df8aca137a3fec6cf0ff9228e137909e9143281c568806f1531220653b8a7b2f8629e243bc287213d143e1078203041a44d4287903e90a3598453b4837a02a3ca2403c2871e511ff65b986d116c11fe6666907887a309a4136826f07a11fd63678a7a8fcb444481f9779043a333475747c584de44e23d1cad50e8a2b6a3a8c1810a651a2e2d396268c9b0594b7d95ce8957145c34543a7874e2e5a20dce3f1fe10dfe26e846f2d1a4d2218dc3c119ca27a20f1c74d29b62c4a0c1ca8129b22a420bec1e30836060c585837f02f9060e18d841b03c6060c6048c0717da0efc1a084ab15760e6c273c4e72221060e18d81831752106c0f18751184e193463747518f0e325c61583bf22da0e9c42e94d112864f6461244e7a816449a1d3c1671851060e18d841b03c62c2c1d385b10f9a54740c143a7960e2b1c3a88b088637106c0f18007155a0c6c27387a3000e314c00383a7189a311c60b81812736355442544e789ce1e8a3e1c7891c6a537cbb444e78a3e053c0038c5303021d94a12884b26f90c6e20d8007182e078c0c08c4f0636078c20d8007189e314c60b8341000e06043b2942513c215c4425937d26d6053c273855d245a30d23d1c00718a224bc629441b9292106a3b2c3bf25d919360c0864d2735139ea128d9a8837078c20d84e68c9b5094425441b8c9a106a3a4c92f1575193649789bd3022534c6308b0e88371d2420d8acd159619345d487450782108a326cacb159a0604bda8e8f1409106e3a481810c9a106c5d4464d8eca193220dc789030224bc5898175077e0d0498e942513c245f445c884b0ae206549b5814f274248b420d44e7959e078c3d187490ace2af43e184e7142d1f0ec088af9019a03bc0cd83992db91e8e3d181e287531e1c1d447a38e922c540c0878702ea0d041d48ba90abe5fa458887a317c22be23d1d7b5142e157c2d484cb2942215c9e587a309d22bb23a4c0070e92306c4978c1c8e931d243e187c506ad1d263e187490f8b534c3e247498f86001c3a4892f18b60efc1a091128f8b001c49788cf18ad1f0e0038ade8ecb1d349cd88510ae914ce5fd86cd294227b429988c3127e50f23a8c3bf09551d260cd83ca8e8709b479446d58d9e1b5c61f46d388de5e4a35fd1950ea119fe43093868ceb44442aac3f11fe1139e0e192d6888f1b3c36b8c1e87bb0a6cb8643a787424a1a1bfc00715ae2b1c55a83a709cd0c6e99f8c4683c70c6c1ee8a8b156a2c2c0038ad7074e2b1c0f183c30f9a0e9c0c4837f0b625474582844725c254ac29e95a52aa9111e0de94c117090f763ec83a507ba159c22383a72f4e2a04273d6ef03c5111e0038a83000e2b7c55f8dc30b5a16f4ba687cd031213ec56c81690fde1b3c69143dd8fb20f741d240778cb6157426887851c6e01dc2128825117603dc22343dd800e0f7454183a7152616b4ba6974b151a1b3c89c86ed177e586c33f913487bb0f741d384e687bb001c56f8abf0b5a16f4ba687cd03120e8456c86cf0aaa05a43f78d131eea0f742cc4555874206243e6974d000e16f46848adf15b21b3c55f8adb06ae0d0488683dd88de1bb218dc31b156a0c6c55d83dd000e2ab455e8a7f1556070493d98090aaa2ea21eecabb15722af41ee8aaa8c9b4cfc58945758b4e48e218dc57506360e645858dcf151515d618d800715ad143eb898eae83c7078c5d444238b4e4caa1d4c34128590c6e18d839907522a4c1de8ff1038638fc4ff829914f90ea61cc84e68637108c0038a83000e2b7456d8abf15be1e241de93ed127624fc62e88c315aa0c6cabc8a0686371ef418d80a30b52169c49987e50d3a48e43a08007217a21dc1d48ad28847108c1cc84e715222a4c1ee8a8089cf07047f844ab8b4e1d1c9394423800e2b7455f8adf07bb169c3a383bd24e50f4689c838d87a23ca21c4d1c52e810cde3c383450f410cb6aaf881e85ef072c7f4419f8f0a4f6499393a8813715742ba40918a1a129a007c3a10d7e4602003c007033e003c1e680910392365c04d8a7e800f0bdc1db800f0f0a026c0488007156a25a44b292c71d0a156c3a187652c0a583c3fa860b11ae4ca49459797281e1b4c36a82750f8623aa17bc09b01222ad43a188e31152003c17b9751156d0bde04d8abd01222ad41e4874311c622a44b58967001e4c2c1c38ae30cea0cb20cfc09b140620dc04d80911569026e04d819f2d32003a0cfc19f01220f340e4809b0ffa0edcb25419f833e0bdc3a188e31152236c45c88d72516003c2ad809b076e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x57c038803d09163bac241912d21a2186489c8769226a18343b3909f011e27cc21a8ccd11e11d9e038815f01021286314803d09411866040815f0c5201c401e90d104de427c250c24303e5057e040848b1dd6120c896807121a21df40af91390102122c7758483225a00c403890d123ee02c4794808f18fa427a0afc08109163bac241912d006201c486889d310ce20e48fb80b11e52023c3b3408180e2434489b8619226a1c0c25091330e5e0204775810102be44e4666907904e63ca450f897d822e3fc20afc60910f626fc47e8003107202ba040d0d1010201c44be815e930f1f2c794415fa26e128430c872f21a244d438180710102057c0878979807a53ca250d0d100e225e489c8ccd094241e24bcd13700e2020430c88711dd625e4868913510f623f441c8915007a016c47280831e5203bc04680ae92f301c486889e912f121c643890d112fb333483c8269213e2596120922a90e3434489c8915024e00f402d807e8c3302040ec80710c463214b89861904c621c431e87690d2a125c20095971ed218143ac97a90ac64b3caf487b290e3186404080712e26188c01e8e011c0621c439584972b2e116433c867d0896566cbd44871a1a201c40408623007a117443888f1a0f22b84472c05713c121c622e805b0c86020c27986788ed311745624619a1a202040388c850482427c5e98a868bbb040401791f90ed1020681f90d10bba44d410d80810e5e44dc89987051665185e0d78d508bbb44dc868808122661c1481f861500e217747758267092e04040179597016626fc2d7883b2272126441184730d4a1a148d9909e8bbb43440408071286e162483c8275227209cc7948199282602fca79807082bf44e48998f290b9e261a040d13721a240fc0408eeb04ce00bc0af90790b1244d4381821b0ed256c443386830d0a20e489c909f0162022c8d9415f805e434430a80710406266443388691072208c134815e8b132f4c038415fa3ee5cec4b2909e810344dc868903f0c2a01c401c8485024e44b401b815f226a1c0c10d8999134621a421a882310f61a9489c8685213e31f4794827320f2016c040415fa07e00dc89b90d10c2a057c83c8203133221a4411973b227212860cc81f198fa2b820afc05b0b11027e012808d221e514c055407180e2027c75790d102be44cc0818ca31dd600940598835105207c489a8227087e00020f8d0d103e227c21c6d1890dd507c6038809f21a23abc0af8ca303e21c4412194130c3107c68689139114644e48688eaf2266040c12196e71e5204e42e784a11479057e241848b225a3bac01580fd016620d48dd96f1226a057c83c8275227221c44f8415f8e3a120c89681d90c8643dc911843509ae1024010861713de44ec84f868f0ed607c2038c09f1d5e434489b815f1dd6009407e80b3106a20ec47791bb1052208c472909f071a44cc38285dd00e244d43048227196d01c6775802501fa02cc41a8829235241e4029820d00e1239634289ef226a1c0c66c438d871a44e47008e0310e244d411396f1225a11dc24088e520f209c457748e5aafe3a0479448718e2e18f44a286199e52218c31e862327a2462433c438dae7609d443d86130c2241e489a912d2276190c02584512e6a527c3b69474854b5ca4b7896c914b5057e89b90d102be44cc38282a5167a1cbc64f809e854b4344757815f2266040c89b8705013e02fc1208a1f213e1cac3a18a8921a1057e89b809f1d5e4344242912d0c26057c64f91350e06089cb9488f12de10666134909e82bf12148968613013e3abc8688241213e1a140af91350e06478cb78415f813e090484f80bf21a23abc0af91390c461c5c0cc8a1f1436088c1528d7b122e44441a88a1c8333434475780f70719057e242912d0c265cec47c91bb04ea5bc483c91350c86327c120909f04da27b204fceaf21a240fc014821902be2394775819901fa44b4059848d08fa189c41a91b50ed256dcae091350c3244ec5808afb2272356c4be8e012826027c4384afb84de2bec84f4b01859a11f4246840121a2239481f95d704ba1b1c57d91390c7a261439c90ff2e560b4491287ab22212bee7008e0304f22bbe1b9912691cb434481f821909161244899912d0876268a0afceaf21a240fc10c8029226e2664433883911ca057c77548e5a1a244dc81f86151d5e00a410c899910d2208cb9d913911ca44cc38281030d4a1a1484f922b017e286a472d0d1226e40fc30a8eaf005208644cc886910465cec89c88e515de3ca4136922b213d2bbe86894131dba2a1c84f48e5a1a244dc81f8615005208644cc886910465cec89c8867116a121489696f1226a18f4472882b04be251479480f72bdd239637987170d4a1a0c89c477d906a46d44e94767a13e1df47f847558fb24eb497388e503e646e421a82cd0f2e1d9c023912d22761d547bc4aeb805247ec3f04ae3823a3fc2570c2731e512b1638b89cc9567047c7f84a89aafe2a1e13490788b1300e4093858894bf1c04899445ba07e3abc7008e031ad6081c10e872320f2444422d95dc94b71bd4af349c993921a92522c26d071b09a41c64a3f811e1a147bc86a5005a47024fccecf13e327bc84f49e9886a184c60089e9116a27e44f980f311fa44cc0478f2913e2427a44bc629049a225a506c237282527e60188101294602ca4f9c0312efa) (ReplayFast.packedGroup 6 0x4fc83c809d213e09fc2f38f28813b015404080711c02380c0ee823d2b6632fc44186991e523bac00e809d013e187431e94411ab504fe035808100aa01c4324906108de04fcada81fe827f01c402a80810c92418438a848b2582135c7758f290b72027a02ac08100e244dc02a91350c12013c775813f036207bc7578ccd20f2084c88881d52266125c380862f291257a451f909e89631a948df920083ab020403881ef1d5e333483c81d5027d07be0d8808100aa44d410a8c7720f106c609f8071010244dc02a9135009e18240d88eaf199a00f483c863903de44cc24b87010c5e522484f868504fe1a9479488f90232015c4778083086a19920f7cccd20f20756098871b03aa3ca460582370571075609884b107d506c60388081226e015489a804f1dd6182401281d520f206c4899870101fe33c20d8c055226a075483c8071010244dc0278eeb1c02380c0d88f29011a03c44d7912d08ee120413f828915de427a0d8c07101021c6c89b8055226a013c7758025027e380470186ad2f32283484f9201106a46ecb78827d225a449c23b8481036220242cc41d598ee020209fc055226a020481f813f1ad608243fc413f80e2020489b8055226a013c775802f2af6219c41c8807016202cc84f808d1e52025c89980ff1d5e3fc402b94371ae102661959110812f1c6c35689452f321914a23404f8c12074484f81d50d0a026481f80430496013c64a81ef237244ec89683ff027e3abc66690790c72025a09fd1b9225a08a4b789111115a266c17c887f1ef20b8487f404f813240fc12581d1213e013c7578ccd20f209fc4c3404f813240fc1258043005641e40e8909f04fe487c794402b80d61924abf81ff23723ca4027912d2e525bc401588b7105a01cc07780f912560ae204cc1d1213e1a1404c8eaf199a41e41048ccd20f2074484f86850c1209fc7948057137612c489987010d4a23e48da89990066584c7bc40998c121f844338869116a208cb7886a5225a1c04242913280ab44dc04080710e3218f48d490790bd63bac02a93ad114601c404086230efa427c04780250712480202ac72100e202048d490790bd61c6481f82071d5e015484f826504fe3ca408c82b880ab46a483c8721207e081c7578071010217ac775802f0fca18f438c911d01323ca48c48055011a19e40588621106a04fc8964099a23a11bc914811900ae251404c82bd01c612641f8944c8e4301c404091a920f217ac775863d0e3244dc390903f0c464eb43be909f102e228e757876908b2125a40bc053004a1d9c41a92008efb08dc34a8d168ecf10d48dd882918022324896845122651c860388081235241e42f58eeb0c7a1c6489b802f2af6219c41c8807016602c484f808d223a3ca425888f32266125c07f95971d5d04fe01b813e8bd7074484f896103a2427c2f3cff1202a122613e912683a31a542ee415f851a3ca4ad9979082ab18d4757848b092244cc89697290df6183490c96f08103057c89a80710bd6020444b8eaf049a328c8dc8eeb225a5ca44af860d2b76279407791330e420ae204fd1351d5e35ac078809f087e5ca42419132810340fc2f58081226a183c0aa909f03a241e410484891dd6162640395092b59122624584910ece44ca0e8d139050e063670e8f2882ab40fc24485eb227201c4ad98f290bce220c00981fa8103055484f9791010244e20aac0710bd644e4ad98f29031a2f4c2f3413fa37646d40e883ff0c36276440b81e90a1604fc0aa82cd2fee3de20c6c5eb207e1224038871f0d1e4acc2d981dd0c3a380c7578a95040e25a483c96c30c8600840c68882891317ac89c807104a608f43608eeb213e201c41a91b5050e5e441428f29224e485c89a860f0fc256b4757821f023248148884097842644444cd82f90b123de203ace031c0212240898095012e01d2244c045243d01d68999137225a1dcc21d88b7286220b403a8f78812f483430085ff0bee17bc34c811303ba0254391848905760dcc0a183f70186002404b42a59d5e0a9489645eba27244dc038815f226a21ec47c91bb0bd61df47578daf20f25e44431d489046e18b43178a95227644b410991e12222266c7bc477d8bd644e443d88fd107223e48dd88ef1c02380cb78912d0efa41e440191332f220a2c23b848115dd1df603891c92372427c1258eeb011e009405845eba27221ec47e883911f246d4038903f0fc23abc2f5909f050e3ca4403877d1dd5201e01792008efb015c4dd96c3133917ae43d88f9236a40fc3f08eaf00e217ac83c82092af60a347758f2904761f2a2f5d03f0fc236bc75745dd8476533a2c4d0ff23c21cc42f544a1ae7200dc458840882bf44e40af91a920f1057e038828d05163ca448f91268103485c4034071a1a2057c2c4808100e21284522909e82bf40fc868877d226a086c0af91330bba02023bed03f21a201c42c488a320f206642c4815f2266020403890d1197e3bac0178101016620d48da877d1e52218c451c63d1a691df60ee8e011c06015c90b8bbf20f21f4c10181e7225a100401f91ef23bd162686891391146057c89c85890efa1cb4040913321a21bfc1218b3c8efb020403889f921a116260af91330102434481f8589226a086c2eec5dd1dd612443b3cfdd2259162686887671e5216244314767a1a244e490b89148c330a34794415f8102)) (q (ReplayFast.packedGroup 6 0x24602990d1226e40fc12f802912a2219c415827500e63ddc89c81031e5218f44a29132806b080c106820b0a1e40fc7579111059a188c68395e905f244ec7bc90ff0e6202443cb871b086a116401a912c81233de489d867d08b2117c89685210121066686891370de607c43cb8767226a1cbc39386390c12083c13986631e52234443e83d118fa06621e8d0d1041e18e401580071d5e19941e8909f12ca3bac07e82aa8ecf434489b802b000e19cc38d8a950ece3abc3fb8267007a09cc794805701091fde86887a9933a2b823b3c6730e361bcc13a91390e2e44cc08182ab10f246d48dd89510ee640fc896884923a21db4b1b830f06063fe238dce031c02080c106820b207e3abc888803d0f5a1e9c042858b80b224e20f8d0d10e3644d43978727041e162c3b38871152a07c41314767a1a2083c54a81f104bd162e38d872f09e61bcc38d91350e5e18e4868820f0cca3abc029802b000e1d9c2c58eea8ecf010c86882731e521e94a4046659d5e44dc304903f0fc22a54434826711a2199424297288e37434489b802b000e1c6c3b38eaf0f5209cc794897d0c7a3da48968979152a40fc13389a3086a26723d4d0d1152a1cac22e82731e5223944ce803d04cd1d9e54a86f300a609d489c87172266040c1558879236a254481f80b30ece3bac3d2c24103311c6e868802b04060834105850f207e3abc888830f007a188c6838f7922761c6c68a8f690cf644b422f850d0a420fea38dce031c02117433d89d12e6e5f84a7c4125824a3c6230cc03d293d02663d287a9276a021a03ac5853041013e027913720f23bac9d5807501321c6c81f8619055a46e44bf84968c3344dc38d903f01de00ac0038bc7178a2ab411b909f011e09fc79481191d5e009430c8c7b104d1c6e0158007005e55ec54a8867055a20ac5e38bc50c323abc08c81311e522154899461981de014c03984cd1359026603a93ab20f2205c03a93ab110501d6015800700ea0ac41598aac80eb1bcc03a87972756013c7759079226e026481f871b0fee44d431c86090cc623b446988af0c12218c4e440998de61e5c01580070dba2a5489a82af0e4619cc5e28a312266133c5e04075a75600ac003804f1dd641e489b80751012225c04c8bc710363abc30c813114be44d204cd079052a3fc41f880991c7d206e01280ef0056001c5e4881b013a209c41988af180244b48dc8237213e023c0564897a0f2205e14a8a95046e427c15e88170371202603a93ab0056001c0278eeb20f244dc81f957b152a219c415889701de0ab45e4881b10120276029809c903700ac00384352cea206a44bd3ab00ea220e54a9079057a259c0dc912707e2026203ad3ab00e91c6e7758eaf105a00ac0038a3101fe2a5489982370e365e42416c2af152901d654a82b1055e01d240bc27d1c7d20264cf8eae8c33188c0f386188fef1c643118619a9125e4226ac1130fed12262b18569109107462c191dc8227160ca2540c3800e29d204ac58528ed013e02780c303a241e489c809504760ae2061c0c320f2427c0898960856b2f1c0038b32851731340038b668187013c83c909f0572092c4b3848880eb073c7f8404f809e074483c913900ea0256089861880eb074489c9137012a08ec32b80c3207e011401c8615225a3abc1038053054a44d4391913309aa3ca414580752ec60ad2027d7910e3244dc0279134891f11fc24747f983aa48523f2c46f2b691f2e3e5912b087e3aa23e5c43908763ab23aac72120520b4c7aa472185a20ba47b341f383fa07ec2f6800903e51b7631c860f0cc6550cad6430d861a1b7410482151ced1b7681d8ead040e41da36cc50312011ab629d95dc8bd71a54a2845e7a9e22dec37845b9a3462d2a226c759245d0e3608a872e852f0e3414b829914a10e3651a829d178d0aee2fc934c83df4d7c3db41e78c46245a0eac5c32f8d06c69f881ba827f1b8401086dd0db24c8c4d38cda824b049478a82691e1904961368d0e816718f4311867a815f462c29c8be0800702bc00180b281c715042c7880a81574f1c03f409d804a01ca045c0a9198102060408ead0446442a040c227044a3a72038c299143d015608188fe806f03bc071402b80e2020402a87150d1200dc44b824d0c523abc364808b226a00ac10a81f320f200249f0402b80e2020402a8715006e093431486890d92022c89a88971d5e328c775895f004a00ac83c8053013a120c89980ff087e02aca298072813b01c40408055006e093444b8eaf0e2a18a434486c9011644d4015907919463bac4af8e031c0216cc04f909f052a44b4b94860d2b7609f4077841b0575022e31e8754806f020403880550e2a3804701903f013a1f9409f8eaf199a41e410491350c3a11343dc8de7086a117c22e84590f4e44cc896854f011600dc30d8409213e22dc41d8125100e3baa092c039024a5f8209fd03f0d121c5403582071ad625a483c863d242e0e3204ed03f00aa0204038809d1d5e04fc899808b213e06c4775802f100e20d48da916903ce183c896913508b21ee20d8cccd20f2258412987ca8117015404080711c02380c11e95b3197e220c04f8f291dd6022c2d9848d01ea356c89689bd226904fe02a808100e2380470184830916121c8968eeb013e427c403950903cd027e3448715047a08d43e687d31eae1b2204ec07100d6) (q (ReplayFast.packedGroup 6 0x27e1fd875c80e7168cb054051897612e429c85810ba900ae509806f15d100a634286a4800301cc000801915c60af2000c07300320adc757802b226603dc89a843f00e63ca404f80510002093481f8d6b0fc2225401440f780e6006415b80011e5208f484f91a913f500ae75780731e52027c00c802b000e000407b8155057e25dc51840f79d5e01cc0008f29013e006407b913902aa21dc15f415592fe01ca07bc073003200ac00380010c720afc518824d08b5027e04f800080e73abc00090d102aa434400c8eaf0056001c03980f720f255fc89c8199226a089c37e8bc6833301cc07b921720f103de03990d100323abc0158007041a2f1c51880f7226a1c1c559913281ef006401580071d5e434410689b1178a2f1c4d980730002187407b913304ea131c89c8bc30d1218f46f3846f0c0a17bc9678269177e123430b909e81ef00ac0038ab3146101ce79490d1131643447578f2901ee0064015800700020f7c83c8073226606649e88cbf0272293c8c48a4c80e700048688e01033245fc9e884ad04ee449c24385de8033006411a82af152a006400082350e3e0abc03981f31ad508d600c829500e6380c7008001046a427c13c957f242e19bc89c8d6b04f60a1415c427b855a2a5213cc0011c02380c0398019046a09e484f42358d1e08f41e886c90b6608d213ccf29130631dc039409f81f203c404f415f8fca07fa00cceaf0002434400c815f044e088c89a8711227209e4273418d886a19ea0afc073031a00648688eaf02be262a0f8c2432371057e07b80510de600ac00380010e261c44899871b2269055607e8103013f3bac245913280330004039809f2afe44e48688eaf003244d4113815f01fa0554775415fa1a20004abf91390dfa089c015800704de427c3328475207d027e8688f2913164344794807300021a2432482770cea1ba200cc0730c8600648ea913904f63ca200cc019000101ce000907900e6027c38a815e813f41e486881f120f23abc03990d1013e44d410686f300a600ac00380010e2644cc081843f055609a443c909f105232fc353409f80021c440f84073a0f20004039809f02bf057c89c409f852a000404f95b30616427a04fc29500023ca404f827f0512427c71f8cbf047a04dc15c4073a0f243440f8907907be3abc868820d00a600ac0038073226a1aac89981030e0e1c6e21f82ab2b8600a2355c2710cea5e62039c0010c3a17445df4029800223240398eeb0052328c81f46a791923baa33ac3c5224d027e7018e010002121c04f8c0a8cdf09340f9450f8f96143a332c2432dcd076e34491e680332e0400c86432446187433c856903b61a2483795d9259e43f2331c68f048618a468b465793b62ea220dc41b134118e6344863d19aa1ee230bc5070f9e177c406460f98aa001c5b7410f821e5cc22f7c6890c7a1ee437584b311a9177e2e083728a1f44bc755843d225111d6307802911fd117e2b187590f5d106e00389d48807100c20289f4846b1a3c11a42a588b200fc33c905d2b36112a11ac7cd0469022e0458da8825718947f540ab807602aa000c00118ee0004095845f227206348e4827b84f64342095c12b21a2000463b913904f60632095c00118ee000422f903f226e44e4341850f083611d42ef91350dea20b45f286d717a217bc11d82a513ee1a6409584b88bbf46a4000450fa272000422f903f226e177c287913722721a0c0158007155a08ec2f7d5b11dd5177e00091a91b5e35aa287c6f5235244d223ad03f08ea0002142c1b9050a38fa23ac675043a087c23a445fa13e000422f90d10a1e55fc3a1450f88be1f148684475a26a2f4c757445f800231dc84f91391fe20a141438837224d106e63b93fa8103020486590b904523a421e8c5ed0bde32240ff42a58c1248ac8cc9139008a00e4152430b84fa106a0ccc30b21a1009638b8024824b1a9c2ef86aa8123092ca5840558f8e545a027c9512a86200a01ac24b0cad009631e89448003013c0158007226e41e48688199000244d4381820f178e009401a803d152a0154131809104e63ca463e88e5227210d423a4091a1a2083c77591370e0644cc0808273146a25f47944055a1a244d41078a95033200ac00391370e062f1c01287a5006b43441078a9504ce09c413991271e520f0c6a84025a1a2083c89b8703137200ac0038bc7136e182431c8eaf006a2a5413a913900aa3bac13180fd004a1a541398d591e5210fcb9491330c5e5e64991925a80ab083c22f40359d5e44dc30490d10e0600ac003903f0cca00a402a91328003013c83c819921a244dc0158007006a2a541e880011d5e0244b89850f178e0d4409282630cde2b82092c007178e0d441fa83fd152a090430b81248a1f1c1437c91330ed244e2048c0011d5e43440158199006a2a5481f82670f5210d422c89a3225900060cc802b21a200d489b8091000244cc13a9139139a10d4228912d0a1e3bac07e809d2b563002287c03508bf1e9454a4001806a001c382810304ea0aac89c8879139a20a421a8000812344dc868802b006a2a5481f825f0122254421a8867116a09d489c863d23ae188489687732266251457043d1a1a200ac01a8a951c06380433e843507a23abcaef845908be44b44d1903f092e50dc05f97e12d5d0f4633e843521a200ac01a8a950122079c0f8c2752271) (ReplayFast.packedGroup 6 0x19ec3c583970b420f1c14481bd0d550a26298828921511e2e1e397b8856f1bcc15b46dd84121b720f1c50b03c511ce1588472873f001c1cf472185c61c823b9c39702f90de63eb83788ee315a4610432f80e60cba3b7c07326c11da6039958e88bf1e2c22f444d8f1611323b3c39726950c8e1cb8322864b0e5c192431d872e0c721d5c39707551d7e1cb87ea8ebb0e5c6f14255872e09523a4c5bf0edd042615081088b9b15042e64743872e318a393c3972c111c6e2a38c8a8e270e5c8d5432fa35e0cba36ac2b11c251b2658989c1154d1acec098ab88d57284c4e08a008cf719ec58883bd07862a8c347c17b2e2919ee2d087130cf61aac2ad87970d9119ee389868f0cf62c543598a170f8237ac2698e230ca21a746ce467b8b421b54c18867a8e271fc434746d58b42371c50946c98b42371c5098aaf14011a3e364868f156e31a4508829915451b2634786c905360a8450046c9852a0e5ca9a46b38542285a347c68f161e1a3c588866526ae50242a98559161a2ea4bf28ae68d4f0ab4607468f8d1e2aec31c81bd055a3f3a347c6750b421a3c3538b150d57270455446a78d9e1e24a1e8941255a590c7118a128d1f19d41cb835107861a3c50b84d31c462aa40bd88e311ba07e4421890720e641fc83c832720d21a9c3b695632e4e40647af821d1fad1a9e3d890930ca25e02347c5a10f7a0ef49ab947b0f123ffc2a984d314125f945d4467b9b8e280a1eed35107b905ee70e81fb02f64ff233acc69181d067e2ad819e8cdf2aa40fc90591b5e46a40404665877a2c4231cc5a10c2f28546e38b168bdf170c6d4902d1c3a1accaee45e386a2321a2d1c6ed16222a8c57986d720f91606553907d162d12a62a98a7085230a4443a84a8891b0ee424645338d8202fc27980948a5b2c940038ba48a3b001c53344bb856202ec25d40bdab0602f45764505925a329449a44bb89f257ca256cb9f000e2c7224fc585268d123644f852d235a4a2c2b985711aad030e0618ad8890f154c9ab447588ea2b421cec1c91fe50e5e1cb800707390c862cf832088eb388c2e48a07098e4bdc569422b868e51c4330806f124621ac1154397872e5a42239c4f325d5116e264958c887f066cbdd4417844a082c7d442ff8e821d1417f8ba8882b158420b43fb8ac210521f7c5490a761f9a1f6cfb104d23f3a1f1ca6500de29b21efcc75015232321cfc33d14d1026e0a7851f0fdd01e61048e8a80ef3d3cbef900a80e701dca868aff0386159c0398a77000e2b6a039c07715fe159ca8681bf038613c49e5838700f201cc00383fb1506325c55f407380f201dc57f853b2a1a06fc0e184f12796298c538894914d629a41a5838714f24b1403983ad288629ea03cc07715fe14ec29b950d037e070c27893cb0b56460c1cf839d000e2a0c568818100f21f4ca2196f3075a0d8c36581750f0e4f5404d934915a501e6003838700f10e761ce8a6687472dd40038c5a850b2d7c0038c4281ef315c0038b70819b2e8c0038b2280ef16ac8c180770ace534c2e98be10bae12fc01080f72ab607041cd83e30bc603345058a0913fe28546c68a16819b0e1c2b384bf0042178c06685c507bd03365318a7b14de29b453a8a790d9a1ef406696c10ffe14cc49687830ae65b643d941578e922fe207bc5ab00ee159c2eb81c5247e252407b80770b8a0e1c0be94d314d629e453d877114e903de03b948f00ee534c1c380f7000e5a4207bca6b14f229ec4fe8a7505525bb203bc5ab050a01dc26c8be10bb24f2c29d855103820e6c5d483a302ae03dc53b8acb151e5fbc58943a387c6510a07bc077050a13649e58ba9073602bc36585c5070e055c0be8a7914f61ef407b941a82af2f8429c919b0b5613642ec81c1279611bc8c183a32556216ca39407780ee0a142d5918308b64f2c8e9855f09de0fb41f7839b07c610fc1cb87d3101a203c3c98791093e1414430839902ae4f84443445b850a116c1e685ab073213d4981445b80ee0a1421fc5c5070e0f7e1cb817c80ef460c5368a77050a27f4537807714f60c6c4a98a7486374a8c29d925a80ef0e6c8c18a6d098a29dc53c87bd00ee29d495184ef0abe2ea43a2915b072e1dea142c5ab230616f4142831b07be02bc26c846f17c217649e590270a6e14e429d919b035e069c98787e90ebd0f7e14291830b8a0f7c003843f0a3a071425f8bf70a76281c5688ad31506116c21281810f8e4cb222dc007070e5ae40be443f887e0a141ef85c5070e0e7c0be43df87be29aa21fc2850636272a1efc31b23060f7c25f8a7513fa29b453788511c590f7e18d82850b56460c53b8a7513fa29b453789e310a20aa48a9882517fe29ea18dc37d050b16ac18d83df087e116c8c18a07050a2b621efc4d917c20f7c2ec445b800e29dc21f800713fa0e1c8c1800714ea29b442882a90aba326a21fc31b28ae4a8c1efd75503890c6e18d85c5070e29acb48817c87a3001c53d431b800e29ec0038a790f7a0e1cbc2830b800e29da15fc00714e10ae60609362850b0a1456d42b78daa3112155ce5f1f8e08847c44289a82654f2142cad112a62b4a13dd48b0dd503b66c480ec84f311cc05c80c684ef0efca48415586362b4a03ccadf07820552039c7bd00f22474039423581f6040472441f381fe3b120ccc347167d055656f8add2f1e2b5207bd26300e5)))) (q (q (ReplayFast.packedGroup 6 0x51450b87bd02de2ea40f18a1126ae0ef42ac85050d5228242ba833b275d078e0a28a170f121ef42d083bd1c6a3ffc49d8a09126655d42ba41b78312051404f8a05159e2b340db81e31592385c4b7896d2b961324acf8ac283c7027c0a281a1140906de2438ba8834316846e34145828a360c0a281a1000e16040db8adb07522b540f180c306921e6456e41e38342001c5698581036e2b6c1d48ad50f0e027c4ee85a109c6131c568957529dd06de91f81448343027c0a281a1078e5ee411541a1836e027c0a283c72f7206f40c297330fa6170c0d081890a624bfc836853d0a8609ec5d481690ef60d640ad81e31ee23dec1958f5c84f716bc349827b2aa5116e5d484db2326530a0dbc09f028a0f1cbdc81b7159208ae1ac982e836f027c0a283c72f722b2c2ad85a1036e2b0c26385c911b622e49d48a96828b15e40c487cd08b615e433a800715be027c55f822b15a6001c3c485a10dae0ef4a148805127624f48c888b9028a2b6c2ad83a9274213e456a41458d7a1f34003897312e2051404d936525e22b522bcc5810cea0624115800712e225cc56f8add0f7a05bc56a925315b615e4acf8ad28af319d4003858115ba2b7c3de816f15aa25cc4b8822b0b86168c56885790a36103c03d807d0eb21dc405345a3800e19d456f87890b4250a22c0c09f0cea001c55f455595ee494c57a4511877a3aca26dc5a10b8a2ea444d81e30a21116e2d9900d0a7e4d22115c00709b62b6456f809f157e16841158e351276250449992ad08b6171c2ad8ad115b61554b118adc8aab001c1c7923909f31d0485e44e3899a196ca7644db878631a40db86ed09b62c44332954915e5136e3768abd077a540a223c5a3088e0e3c63086ed088e0e3c2c044478dda2a5c567844720f911d61588cb3072e1b0405f91b709e61cbc68a95d72e6a10441e48cda88330ac427c867308be4e1439743358ac61db4281853308e624c42d787430e361a4cae6409f8112001c04f8adb0ab625c42d0833508320f242718ad908b6236c45c93a9153110660448007013e2b6c19a81891b7a2b7c20c822a866b0224003809f15b6156c56e964311b622e454c947127461d0485e87a2813f0224003809f15ba48fc56f833515aa1db49ab855921790cd60448007013e154c19a409f813e0224baf8c5f2ec208aa22dc5c708e910661de87850ab60e5c2d986bd09b651ac56987410dae201449e88b927462a6219ad35715b908ae2d0800715b22b5456f85531c6a0ef43c486cf128253fc95684cd08e9027e0038aad01130224a68841901120cd404f85a1078644fc1578397162e2a9c2aa8b13045607b435d855b1aba461450a8267018a1b8414c80a308b62bda2aacb17131226341e38cda897705ec553935b14290cd620c809f01120e5c6e2833488330224b49809f078605ec553841583f20ef483f4335ad262c5a17fc34713690b7614c90c4820f0f1c1fa40bd872e320499b925b05fa0bec29d92b8813f02241cb809f055e371455e85c3011206241e1809f072e0abc6e28cdf055e2af41cb82af2ace25ac9ab85510aa62ea455c8351300e11343e4409f872e0f0cab38089000e503405e822b0fa63204854933724b635748c282f905fa0becb8c833b0a761e0c06286e1027e1aec13380a31baa4ae404f97d3020d0a3e9229392820f2a945098af50056132408340bd851e156c1e18089072e16840bd87871a560b7455481f9017a285c14c9066817b0d1c0fc83c32ace06240de81b7274e4b8457c800b017a05c446b88db265222e419a947105822bb425d869685bb337c147c3c3281a2c543de80b5962a0f0c1cb817b154a1e240fc83bd1002416c49e829925a2284c0de80b525c20cec0b889188513590c46d88b911b224cc2ad85a10e8a1f7c43d879a84e30884812422b878e06f4bfc410d803236bc83c912704e20a3a04bc8d92c85022633d83c70ca6025c58780970cf60e5c0868c81058a0a2417e82fb067642a41e3956724ba26045868aa32c861e1c14c81f911b608ac45c8ae727262adc57e823304620222144c0970cf606243e9925d078e41b45868ded1545043604b867b03120e5c64087d3078e559c83682ff078e0e5c5088981037a5ec43538e9f05ba2a8a05ac1bd07ed025e33d83c70ca60a2404b85a10d91025e33d80b50512025c086833b09a6572c46d88b9072e168464089c105fa1e1c9c98e431926129a147c55521a104361e38aa503f205ec3994097816a134c17f867b078e43040bd82a1021a35748c28097210e446c1959140821b0a3c2ad85a1051202d433d84d305fe572c471884311ba241c1cb8c81058e430411883c72ace236c45c89c10f0e17bc6f486511d7204340c793f5146e129a086c963031258f408680c5019e01ac0dd81b11a522a74a9c8419292d0a3e17f867b051202d426983c702f6430455281f9051e35748c28097210d0a3e0fc82a1078e05ec1cb8c810b4217bc82d9057051e028c0c78f5b0606099c4aa861d0ba10a3e15084d32b96237448388e3108658f4086828f1b75022628183fb082a1584991808885bb0be417d80bb05b90bfe33d83971b890a263c5867a816b19ec144878b0b421aac33d839719020b148608231078e05ecab386530b4206f415697b1036e4bfca9e833b05f20bec010805f27e202d416e8aa5154e2a7417f966e8513) (q (ReplayFast.packedGroup 6 0x1e4c13d43358b422a7c5548b1513822c42190c56106a20e5c2e885ed0d0e058c17d933c84f74f2423486eb223a04a4344826282c7174491083fa80d306040348163078a2a7cb3f8b1482c701a41cb85a107ea0ab422d40a7954a2a6c551855b2d7d01a603481830eda029c18e92310f621e3c311851b0cf1029e1d6925d03060b04918878303022a7c9848aa910ae07e40ba833880d3060c3b68563072e531c1568335072e531c15681830ac6140c66995dd0eda09ec92e82c706420c940b1923107ee491c2a4878f069204b408e8069014d0d2669d811f0691121e3b08db6866b4cf4bc4831c86430c0cbe8419d830216843de89130d160c8449689350a5246b495696df033907362798397017e0734aeb86c1236e362c19a872f1a2a103cb9a428f881e146c3b884ed0eb247b20c1c22b29a2060c5d485530b42172c46b91ad296a2ea42d0800f0aa608aca5c85cb11ae4a2c2808a928457003c5d4822b02b60b340c180ef051d08ae264822a88b71acc55b422b801e2a040c185c5001e03bc0e3839709f2121c11582af1472116a243c50517521714007818301de071c1cb925d06a2136c1fb445b9752003c2a984868457003c53f4183975208ac0c1845b0976150c2aa94b90aa6529429e4555975208ac0c1845b097652e42a18a4729ca292a2a1c00f144e529451444bb975208ac0c1845b14921dec00785c502d2071c92b8f4c88b712ec0c1822b1752003c2d085c50a86056c22d4543a4ba154ca668a4a89772ea4115800f0306289c0ad800f051f171422d4183975255040c1822b1752003c147815b121e1d2c547418384562ea492e84bb29a2060a25dc22b051e08ac0b48ba902b6003c5468a7d14fe0ab414d8f62851f003c54041838aa6003c0c1800f244e2e74a988bb484570a3c25d8ba90aa6003c2d0822b2972496c3c185cb11ae236c8d688b9274a28a45158555144908ae5d49541175212ec2a1828f072e003c5148a2d04564a1c515422b801e253c4a6822a8a7b33cc530428f8a8612ec14742b3911a2a92147c4c929a20acc1cb8ba90aa616842ba933724b60cec3c184f90b960a3c29e422ba8121ef43c285530b42172c1158ef88aeb53445d48553001e121c27c4555868e4e4a2a1c4bb17525504282c00f151a14f400785a10a0914f60078a8e8a630e5c68d4505938229f2280ce35151913e60078a9089b70eb426d44e3a52219cc6ee44dbae42003c549800f1522154c2d085cb11ae4a2ca2f44bb9752550425d44c9aa822ea225dc4bb001e5dac54844bb9752154c92e800f090f4d5c549445b82d2071c7a743dd8cba3a9a15cc6c5286e0ae21a4c5fb0c021ba468f432b87ba38d2193c4c9019e0a64ac6427b83be076418e41e38b8e133432f890c8343561c7ec4145a9ea58043f940c98dea437a04fca3b071e2aea04dd33b1e9d003e04f800f01920d5c4ee81450b8a2082007d23f013606840f180070192027c56f8adb0ab6494c47b878515ba236446d919111724de456a85b113ba1e743a0800f1559026e0d081e30b8a051400380c9039e027c56f827b15ba026c27d952084f7032400381e303120514503897312e217140e7809f139e0e3c56a856304f616bcacf8ad30992572c46b88d92516320ca2f8741075a0614aa9427b8192001c0f18145139e2b54503814f04f6385cae5427b899e48b456841a1828a001c0648a0715be068456c41e38192001c04f8abe82f339bc7e780fd1db105be29d87912435043634291b1045d032604f83c3021a5ccc3e9814502de05e406481e3190242a413d9325101e357482486e1002a2f5a13dc799161d078e08680c902f25ccc1cc81b68193027c0a2810d07865ee40b787d3161a4c9440786e1157203241cc8d9482f3027c0a2810d078605bc3e98ac9264a203c37080c920922aac1cc8c8082df062404f810d0fa60f0cbdc9733028a1bcc0b784d302f2116c0f18c8104f60a26281899684f7032439d41e387322ae40dbc799157505e604f810d07865ee42d08acb13822a5a0b7c3c3013e0434bdc9733028a28545028799142504360c4809f0b8604340b7839b0f9a05e45678b150752156c47b8ba911b6342445c93a10e822f320bcc179021a05bc04f81a1036e156c47b88d911b6464445c81e326f22ea42d89311274106dea688b0c82f304343c483c3031205bc1cd87cd0702051404f85c30b422814509855b07522ea42d88d090d320ef4a8e8a110d9e53fc26396cc82df04340db816f162e1e6458a416f836e04340c4878902de2c4c0bc8b0f07522ea458988f711ae4a2c4c68989077a201436b959f0aa905be1c787bd02de2ea492983bd26ae14142ac85752aea2ba2115c8f711b622e446c89330ab616846fd874527261e6c3ef8289064e18d4306868311f2140440c410d813e001c08696ef175205a4115815b121e3d3c3a08e0509e908ae04f8acf03c70f0c1de868f152d04361e18145021a2c5c0bc8b0f15760abc25d4179828a18e2086c1b7071e078c4e78ba902f208ac2e2810d04f62af2086c3c3073204349c5427b871e0f0c1de86a9067e2a52115cb110cca4d5c28285590aea55d457341799c46236449988d7251622fc28183c30312051404f85a11c6a26442d781790e821f8c2bb87bb20565b4a0bcc5630a0606242d789312ca2554c0bc87490191078e0db838f0786) (ReplayFast.packedGroup 6 0x67e1e1800f06a205ec2888a64816b03ac0078a7901d6003c13b80b5055e0fc40dc8a7714ea0ef40cf40b581d6007413b83590f7a337c05a427781d600740078a7a827f2d0c3cc8b7681d7007409f83dd017a0cec17e835101d502261c78089172d04fe00e839907ba04fc1a883391c720cec13b433987ba08ac09f856306a200741cc822b0a060cec1f0833915210f8619d83e1153e0d2654081f906910f8619c8a92827f0f7400e813f07ba007419d83e107d62a44a728b1287d70ce45da43e186b20f7400e84051526337c54743dd803a0cec1e7ca6514c629e40b38a7a810302045984349871e380caff4339830222349d285270ccd0bf619d8a8b05fa24bc6368327a96654a217ec1812e3a31ba15ccb09071e2b1a141cc71071e30aa13bc4e7152e0e3c55341678f7a49f43c4893d25a25a0a075c17d067205f47d680890a4e14bc29580eb18e1058e5468dc713fd04fe53e8aa7153e2aa2085d71f151502060408b6881c30e3c0be40bd97be2e0c598892f17b9029e6d7828281130e3c0b34081963a2dac1f78b6d25a224f4b03402b8ab6172cb2185730ae21d945bc401da4ba00741fd8359017a0f14a21801d24ba0d641cc8c8105f206243e9906d1aba31a4085827707f61e44407956711360204370873f0d8237541f582670056239c05187171d6e029c04483cf14b1029e5ba8b6914422d742cf832681030f143e9925d003a0d64298839919020be417d818920da3574634810b04ee510c2a692e107f642a43c985490a76203c6e8894501c20ae425e88e6803b0f14a2187910f2614ec3e9810b0732559c92e956b003a020415683f906b212ec053809b027e239c552413f822e048c09782670806261204dc30f06220be499e92b681030f141cc8081055e071c1fc4081821633dc0e382fd078a0e641fc925d003a058c3e9956b28861e0c19d834920063ec41048f97061e092c04d401d878a1f4cab594430f06042c92e833b19ee12ec00e82ad027e02041158fad175902060408b20803b33dc25d83c50fa600721a4ca212a162c8200ed56b0216497400e427797b6003c59a408181022dba09fcbdb03062cd200ec13f04ed002e00e800a8037083c72d400b8026002c00d834885fb49741f08b8682c7497433e856102c509de5ed845b175904fe5d481830b3a28845b78e291641042e1cc83c52ace49743e9827707ba320485483fb06b20bf417c880f18d2357406284c9027e1b843608dd504ce138432884db1542283c578810b15c9136e00784da89c31cbc242863089b7136c53244c987ba06241e294430fa6203c13b8d5d0f2a1e4c3c185490a7631a41cc8c8124ba0d6417c82fb0a6241b41fd90a917520cec6e8894501c2132415c84bd11ce2a8225ec087097a47a215cd25d0fa60f141cc95fb0ba20ae41a444c9801e45c446d88b9272629e225ec41308c10866155821b043239a21eec277175249743e983c507320cec1ee8cf70a6212ec0e3956b097a510c1fc8783052a132432e83212776174431186212d3e596c03b44db9752155c46f917087df54a458e43dd84ee49743e983c507320cec1568cf7097612f4407944307f21e0c26483dd0cfa174431191071bce1384133812307dd13262648bab1f5a2d9a264c18314e912f6550818314c909de92e827706b202f41fdc3f10f290ce65cb838f175d0c8680183f121d5058e92e83c50be6058c2e895d1267a1a1a13bd25d06b212ec190833b06721e1c13b4339838e0f82190d25d06b20f1419d84bb28861e0c13b925d06b20f143e9956b06420eec83f81f915450c861e282ad28861e4c3e9880f014e0eec86b907f22861c1c5fe82732282251479742779516298c546958914f9029e92e83c5064219f204bc39907f102061dd81f92e2d0136539855b14f609dc53c404795221e64547401187320fd2006c39907f609ec1cc800d00210106165902080230f142e2800f2ecd00361cc827b078a559c92e87d3080a060c156804d0c9a011c00680110082020412e8267102208cc29d904926464cf4b40404d878a1f4cab5925d080a060c0b18339012e01344aa879915490136a4f86190f7e1bbc99e804d014d0ce60c080971212474419c8520812f2b2c54b95bf159102060a7864d1776011c02082671bce12f41c780810e6a2a944268096897b2b2c54b8ac90cba0a6c6738e9284f709ec1cc82ad097a0e3c54f8b1115520a6c33744bd880a06049668ace88b707e41dd907e82c719f42e885ed02c510160c0840506760d4422d83c528861e0cb3982b289770abc1cb83c50fa612f4ab5944327f6559c29883f90a9a15243c987910e7e071c9c281ed04ce044409190fa88b7060454f8aa92e3a2c52202c021072e003c2e2840500d24cdc4949360880b00841cb83fb855e4cdc19ac181153e26449848995235a235cb2195cb2c622c5425f855909c62bb2010c5c5001e00840e383e104f7168454f8a171c522c4204dc09b1fe101a64978abc804301a41a88021078a0cd2010c06906a2168413d845b06a20cec19a81810306008405394430f062232010c7d30a620e5c2b0807b00fa0c841a48405004227ac8444349aace1ada13dc06906a2168422d818100d20d441cb8183055a0cd43e9827b2ad619f405388e7061e0c4417c933d256e0ce62a8967c84f70ab41cb856107f2510c9fd83210a92))) (q (ReplayFast.packedGroup 6 0x42c038800f001649741e1817b020e2c2a0b3c78f0ad25b6a083c3c308290226044817c801701c4085800b001e2c1a005c00b021601c4007801d078605ec17f8b0a8017042c038800f1612042c0838071001e0f1c00e81a500165fd43618107078e42a43e9925b2ace14c48518d5d0466374411d823d0f264c8c4a280df083e125a005c01d00e2042c00781a5020e059c1e380210b860074aac90a91902002c3e995670a6241b411982c70d86071c28181ed0ba21afc99186ef12aa4af404381eb0c8e15843fc81b083db07b43ba851b2d95071e00e8ba90e8a071c2e887772186295487441c783da2554389861d2cf2099a0d2c00f29ce0ae4888410b838e008204cd5cb09a629d2038c071013200840e0810a813300840388a730132071c00e83c32715026653c8a7b13fa167c6e38a7480e3008400e81a504e2170403882cb0ace1e346ed87b72ffa5ee41f490c51b82085cc158e9b007a5f8404c42cb878a1f4cab58ded14ed041e00e82af020d069692e827114ee29cc0d28a7884e30074b6742598d9e4b6c9b6943c84330074585827b1525008600e802100e608641384243875a2a9c554945f128249348b683c314f9086600e80210ed20864121928f04b10ace50b82ab93fe24bc50a425984b209d65898b0f162e0d1c155425980ee0f0cc20817b018a09640b182ff1619096613a8b1480ef01dc12c8b11125e2a3212cc2b3068e0962159cb15205e2a3a12cc78704b20aae0fc8e35077a2abcbe2893c84b33eb4549407780ee0d1c509424384320074010876913fa29ec53a8163018a032cc208a62843300743b780208373003c00e8a7d001a2a9a010c02103720862015c08107e500860158021003a0e64ac78a73160a2c2c5078b09205e058c54580c5078654f20b1c3bd0d9e0caa015c021003a0e64ac7802b0b42003c00e8163001a185c587416382c62a4a015c10b078605eca9e8a7b005629d2085c9fd14f2298c6828a7a805727f43fa84d3077a07e483e979920f5008692e801d07322edc12c802b003a0084157810b032e2c4c19a8a8e82171e1c1a3810b1f7a156c47b88db11721e8479f820f3005008600e8fe9068e271c5898a8f00422c1a015c01d07324d84539802b055e0fcc1d68a7914f6502453b402ba6c229dc1fb83ad078600ac1214283803a0ff213ac3472b0102061c387728057020401588d726521e1c0ba834726a909c60dc83fc84b300741cc936084872c8c58e859f163e286458e865d09a62e32005c399078a1f4c005421384263e6a10cc01d2e350066868801920f2080c107903f2e2644d2028c55b00a24e820d2c59f138229d2038c29b00e105662ca8585092a096424941539dee063c7c140d58556086472c82271f21034e25b84b9085e48a2068ca7514da0a6c3fa81e2813736bcb1240659e82083c7a5401d93ce0072028d74912490076028801d038249aa028c01d0732019415681c31472014494797b517520cec1384051803a01940e1928f003a01941cc82ad038628e4bda8ba906760b2c00e806507320ab40e18a390486060404d8b17162605d41dd95290f12223c968924d127a069406280d515ee1394be68050813700740328399055a070c51c824303025ed45d4833b01a21e2404d82b281a306042dd84ff162a264c4c787870e8a155c1dd968302ea222c4479329112214d48c8924d123656f40d2879f1cfe05640a980d501a6034432a84268487090c1a88f2d0169090ebda833b0485026e1e097c2812f2a041c78a9080cb00742de839900ca0f9c1f8809b24ba0d442b38283012e38e45328a97155229f455387bd071e36b4863827520e9025e00e806501360fc41f3839929a60d4492e80b5067601dc14c85bd06a2159c1419811088e36a418483bb012d0a0e0fe91a92bba17b43c796f90f5d026e04d801d05065fa45d4428381360a0c00e806507e2142c17e42cb95260ef416542fda30613bc36085ab0bf9090e44083bb14c5026e141806506b20cec04d8ba9048609c671c8aa515525f0c553424380ca0a0c19d8077003a0d6404d829907e20f9c1cc91830b56021c33e82431d3609c4190409b87e20f9c00e83990abe4f2c4d4809b05f7120c6e5424385f22124633824306f50a0e00e806507ce510c29d92a300ca0f9ca2187930a760e643e9880f003a0d641f88be1223a1bac1bd86890bb5019600e928f00c902d65348a6514ea298c3e18a7a812f0d245484077942e02d450a4065803a025c1f291d317520d64032830f06220a0ca2a807685972a4c54897c3151d0a0e8e98ba9050601de424807685070f142de84df29ba159407486ed0afe577477e406586b2007404b83e5078a0a0c03294570b56176426c80e91b1d0a0ea2b91d3078a16f41cc85ab0bae176429b84d901d21bb4141832316f607f477e428386e20dbc1b6859908f6097204bc01d07320d6404b81b905960a0c17d8065267a53747a942cb85f208dc1bd4283803a474c5d4828303f600248e981fd16f617b48c1842100ed0a0e14180972d3e06e2141c01d04ef460c0434201a646510a032c1fd03f60804325959500ca467a121c2430482126a0b3c2990536295a075c1fd03f617e400ac015059502d60b389fe803b03ac05a801d078605ec20a8aa0803b02d400e8b0a833f0a0c0be40b5816a03ac13b83c302f6067c1f884150371) (q (ReplayFast.packedGroup 6 0x299c0038aad24ba0142034ca67000e014427a928e80a3299c0e1805102e2066c55d806901c22fc40de8bf280d3066c0b881c314ce001c55681b70372142cbda8069032e29020dcc007157613d43bd8beb201506de0288ab4833701443ec83a5156905c602881c314ce001c556819b02e206dc0dc8c06836f066c5338007155a070c0288171036e0ea40348ab4836f2fb46eb8b8a82e32aec0708bed02e22fc20cdc0510fb20e940cd8b8e80a3070c5338007155a003c0c18ab904322e2c0db85b10f9a0e6c9a780508433299c4558ab88387070c55a8a67001e08ac10c8a7e8457001c5568dbd030508660038aad080a2aea0e3cb8f125e30220e1ca6702e22ae20dec1750ec505c603483a50e8a155ca6a81bd0f0e001c034850b09ea60242ab84ff074a2ab448d928b25de506c53f86cb25c240140b885b7156106f600380690a1613d45569511157906e66eb8b92834b07e40d2419f83923fa20cdca67001e2ad2034c19100d2147455697b5140501a60348a7f0a3a607c556406994ce066c03483a4833747f40cbcaad078a4fec2af80ef0b52174c0cd9335295106465d48aad000e2cea026c295009a01da083c1dd29c1032675d8207211502666b78e31044232b204bd70f21e6458438391588113022486d90e50dee439a044c0890e021bec87640898192437203bcd650dfe1c148ae404d8dfa1c1c8aa4047894a3ada015c00f02f9007e5a883c116350076175900a80333ef41138e6280231564536400d813227f2005c011008e53440cb8b09032200341cb801d00160ab499b80190022065c00f4019832e29cc008c191001a002c02394d1055a006402394d114f2011c006800b055a53440088019839a08aa008c00d00160ab40088397003a4cdc53d800d072e011c005801d12ba256c0e385510ab212a4c03841914d900460068397003a002c1568047266e00ac0cb94d100320042015c00d072e007400582ad266e00ac03b8cdf008e534400e804c80ef01dc015c04729a2007413a8a7a804314ccacf401985662c4a008c04729a229e2006c00d032e2b1c0068047032e53445848011001a03840cb8a72801b011ca68800d159a011ca68802103720034023802b00160ab4a688021003a08ac2b1980703fa0e6400881970032003c58b8097067e5fc2006c04729a20084007801d001a2a04010800b008e534400e802b055a08ac2b1980703fa0e640cb838f003206e2010c04700422994044833f14d1022602394d100220f3a015c19f0056011ca688197161100ae008819f020e065c00582ad003a02240de83c30055067e005804729a2041c1cc801d055a4cdc0078197033e070c6398bb317ce271cbf841c3801e0aca0cfc04729a2041c00e800f001a2a3c005804729a200740068399055a4cdc007855b033e4d5c5ce419f8ab6003c1a088e11525041e0838197808e002c00e81c30ed106461cc8190820f29cc02394d10022041c53c404793ce011a0c8d7ad0015034605f85af051d02f66b18daf1a41011e1cc800b055a0074bd98046816b0a6c7f74047816a002c13881c31612011c92e800b04e202d405e81c3003f007c54540b5817a02d41388047045649743b6851b032e002c0e18191077a086205ec00b04e2070c5398a79001602f405f859f14c629ec53a8a6501a2500c6aa8a6f11ae11bc8b88656817b497402340b5816a011c92e800b04e2070c13d819f011202f45d78c290f8631aa13dc0b5008e497413d8197832e2c5a13dc0b5008e497400582710386007413d82af0431029e0538954855f06e41de8097151a0a6c71f40b5808e497405a4283881e1dc213bc76d19d106462d0801d04f608643de819084e3002c1568282832f2c3c4678a9083232a346c28a84808f064415780470016065c5d497b504ed065e0c882af0022011c285822b04e2065a0c8c19104e2011a0c8c00b055a007400883f5075a0abc0c882b396122c5cb5d8a9083230864a048190855f29dc005801d055e070c6b48046855f29cc008800b055a00741fa83ad14f2502453d4277960e2c4c2028a8e84e3002c00e8e2a808f002c156801d07fa070c023801114d209c41d34047808e004453b8b13003a0384026c00d151d011e00582ad003a0fd41d683fd038600440268277008e2c2213bc01d071e03843a3842304eb0034549404d94f2002c156801d07ea0eb41fe81c30e8e013458f8b25126e2c72008c00b055a0042023c01d008e00344558b1284e30074566800d1501090e7b2872105ca0b3c7a841ed8f1e3a0a0f5c4d70da5002ebcf800a838f007498b938a834b41cc745821d203104fe38090ca82170b947c24107827e01de66f8a7680e30c940a4831c804300741e18f4480170084005810714ca01cc0388077048500860058021020e07045008a7d154652d48c188591536230c26886b9153a604426c8aa50cfa3ae48a941078016041c085800f154100461e2801d0021041e0058a6480ef0e64138400b8732002a038c01d2715002e010800b038201c400e80770ace497408383e903f21a6c0bdc3bd07762a4a083c56705660a642de90c51b825774c1582771d3501de010800b038201c400e8107055e01dc010801d00e2002c08383e903825fd4ac2834708b62a3a083c1c1266e0acc0838b1715220c9c589410785ba0d1c547892f162901de03b82748017) (ReplayFast.packedGroup 6 0xc7402842fd85fa01421d3c3b300a107360e6805085f70bec02843a588ea01421d0c47300a109e613c805080ab0154028437986f20142176c2ed00a10c7e18f805085d70bac028432f865e01420b9c17300a1031e06380508733255c028438faa2e01421c2cdf300a10dfe36a805086e34074028436fa36e01421b5d46d00a10d96ba5805086c7277c02843598d6a0142126c24d00a10926124805086a30e84028424184820142125c24b00a1093e127805084a7094c02840c18182014211fc23f00a108de11b8050847b08f4028423b84760142119c23300a108e611c8050817302e4028434b8d620142158c2b100a1099e133805084c3098402843498d8a014219cc6bb00a1097612e8050817702ec02842318462014219ac56d00a10cb63638050817f02fc028432b875e60da193c2b90f690c865348acd159e003cab0417d8d2a07da083c17d020d00860be802081a305f4068431d82fa364206fc17d01bd08060be8200861305f41bf41d582fa07520d8c17d03610bfe0be905085db05f435f414382fa050a0a8c17d02a103960be80e485d705f44c242e582fa173216ec17d0f910b3e0be8852859705f435742b982fa4b3a159c17d2129051e0be8146855f05f49f842ad82fa231a147c17d28f10a2e0be8ca684f705f497a427782fa567a13ac17d19f109c60be91ee84b705f43b5425782fa4c8a128c17d232909160be919683ef05f4302402382fa008a0b2c2cd121240840a48164833f10d433c412b833e07dc095800b0756095c1cb832c833f067c281812b00160eac12b881f06d20dac68e91df1be235bc1748d24835705f42a781d50356463a0fbc12b00160eac12b8bb8833f04ac00583ab04ae0e5c5dc881f0c4a5162095c397025605a20c5c073070e001c15c8bc482cf17e48b5412b82fa062c2b1816700160eac12b824504a20e5c11587b108be04ac3db8547259e45ac3448271055d062e00583ab04ae0e5c0c5955d22d632620c5c00b07561ad412b825b0bf21f540c581f700160eac12d825700e61ad43ea818b0bf216bc0b3824504a21a74373819f04ee1d0439c851905ca0ab424a8595070a0eb413d828b2e1e09d4168910485170a2c07b860f0b3e0d2c6c08c5884ef067c2fc800b07561ad412b86c50b5e059c1288397045632641b4814904ee0a3c23e82b302ca447c88a82cf007651a2147c17d0faa17e497a828f1be1067e2fc800b07561ad412d825700e61f540c586e70b5e0914128839708f2120c1658c990566052439e819e85971f542818739055a1664138c2e506c60b2a0c5c5af072e01cc237828906d2062c0c48c9923e2125426e81cb05ba3fa20b3c17d02ce18f434482710456187467e860484e305f40b3863d072e08ac30e86890c0a46543c88271101a408c1b1835f05121dec949427182fa059c31e83970456187434486050f2209c40be81670c7a0e5c115861d0d1218143ac816882cf0e5c0b385f9244611340b442e5a04a431416890b685970b2c16fd11304d64272165c2cb05a24414137909a85bb072c0d042cfa06e268c88a42cba03609bc826416780160eac12b839722d6059c64c42b9800e0bb46c98b7c82cf05f400583ab072e08ac4c2863f04ae0914128875f2aba3c6c28b96f302ce085c6a3836506c60a2415a839700e60e1c1e585c3005616645988b2d165611e43fe979485674abc2b189dc855f0e5c3af84ab1e350ab66f88d6f05a2374a147c28f0b3239141758d6c851f35bc1758e4684f742741379120803b3fa400e8f9684ef07f44aa42759ada409482585990e0e11e48234271a45e05a2132c24b237106160c2835f029908ae1158263801625c212fd7090a45090e7cb8fd905be402a115c00712b50876bcf80508433090c3aa41c7abae01420e1c25f00a106f67028050837317b4ab741b78b0654fa0cdc17d03ba4d9a0cbcd97183106567449071043a405a0c8c6c100a105f60058973000e25720b8c26300a1002e005805082b7122c933415784ca0142074c3b1113903862ad8e072c85027e24683b907b101a6b968f9680a301a402880e101d2270c0ad815702e2062404f8bed080248c422685470f1e1f220b8c06901d2299c028815701c2270c0b8808102b605f40e38aba82fb1004739868c82af01a4074809f17da299c00384f514ce056c03480e902e230240038aad190e055a04fc0e902e2299c0288007155a0b3404f415b81d205c45338051000e2ab41a8809f813e5bbc0ad40e994ce001c556805103065bbc55d925d001e03a2070c05114ce001c556925d01c205f40adc06914ce001c556818303222fb40ad952114ce001c27a417d94ce001c07084f501c2299c0038aad030601a460481570bc601420abc06914ce001c5568b8f125e1e241df916d15762174a68894327b23012070c0512b42038413b809e81c30144ad08abb157a299c00780e081d32af4070c92f14fd027e55d806914ce03845f6406980a2299c0038aad0b8a0e94034927b2f6a0704c0894d301d235e40b8876d013d03a65338007155a01448c194d3302201a49e584bf24f60704bda83a50b8a101c2418171013e0d44c07876d029e1ec43288a7f0b4e1f640c0815701d20654425884f235a22ec5588425088214a4a508a0281d303a467a8f3d0fb63ce204fc7d902fa038404f8b8b17e62fbc3a88be882e3))))) (q (q (q (ReplayFast.packedGroup 6 0x1a4c1d383010bea0dec16280de874f1bc45bd83a582fa3adc14284c506dd0bf61b181c129a60df48c1838509de4f2c2d580730e3222ccbf680af092605f423682852f4a0dba145c1b509de4f2c17e4279a86e47a2063d18306c606bc063819109de125cbf48848818f031c238819109de125c2d593c529a60d8c0e0803504f203bc039815703ba5c8c073800918ce0b1c1ad828b27965654a3a8324851713bc2b2828b24050e1607788a1000e0f8a0e0c1c128ad0dbe5aa800718750d8e07794570637002c0e241b5836a4a8c29d85ab09de0c6ca238436836b01cc2d5931b09de4f2c1b7884906c500d601a94d309de0df4039800b06c60d7403993cb230605a43bd81b512120b3a01ac4ef00e647440c88279070a125c01a8d7b0e5d06d64ee877b010e312c4508ea282fb3abc76087db1d790396072817d1d86040477f417d81f65cfa0a9c1531d6e05f40da43a1869e29da1cfc539254506d60da8e5283470f341da83b70a59054e0a981a285bb396c72f82031cb10a0e0078b28846b09c41c1417d82fa2dfc75b417d96fe08d20a3c63d02f9027e141809f028e0b721cdc00714c50e56527800f14390a9603981ce83d71884152414f8042002c3cc814f169a003ca9d8394829f002c01087990ab230e42a98c4902562d340a781eb1881053e0058021001e0e540c08815070e0eec0ba8799246a31240a7922d2f7a30e21cac79917410e4e096812304c10dfe5418adf153e2b72086c08f021906860d08fe886d3170434994628667001c0068a6286430c8437f870522c90c868ab86f922b10c7e53c80212dc229ea0f9d04303e6450a042c43501090c2612b96f28583326401042ada1b210e487141f3a0fe1b7477741cd903e00820dac0fb01ea39320a9c0f902a5068e764810303e504ae0c8812a833b412c7c082f522c5065e9e9836906be06d2068c38701a2065c003938316f9065e58c800d165104ae005839706a600841a8812a8307001c7c5417f80160d5a0b9c5bf095d05be44c900881d3357c7cb40e59f8a3b540798f0281a301cc5c1800d1789027e3ac851a802301a4010400d870e008419e8011013e00341e84011801a008419e8175000e01cc1c3894716d90036003802100e600340088b692c560d445b5401186a20e1cb0f800d00420cf40ba83b1000e0f341d1859f25764a5c074855916ca1d0428d8b52801b001c006807300420ec419e817506a22dac1c392410ae603a43a68b6307b2227c8d6817f0fa60a240d18b58801b0ec4010833d02ea0d441c383d9114e4ab444f9329000e08ac95d85510a4e0ccc16080e501a229e4008800c81cb0ec4010833d070e4a5c15f402180420e5c0398ac6804305bc1bf839702e605bc1cb837f168205bc1cb837f06a2306c2cf80e51832060c60e802114860e1c0ce81810e820c7c60a851b2c6e30440a7924b0c7505ce1ca817283070e5c1bf816f0042290c0e68173030630641a88a2f1835060e1bf816f072e060c1a88c1a83071e341bf816f072e008452181cd02e61f4c2cf8813182616947148ac881cb060c00788ab02e500860b78183001e01cc0e4802081a3039415640218306003c0b9839706fe05bc0109541182900860c1800f02e605bc1bf8397032e0c840c1800f02e605bc1bf8397070e008406893828043168401040d1829e05bc0c1839706fe003c0b985630a061f4c11580d10b5e25d41848c1118663c3a190c183001e05cc0b7837f072e0e1c60e832107360e4c28f814f077e27121cdc183001e05cc0b7837f072e065a1c9c37f02de0e5c60a8c1d03060c7e2a9800f19e605ca010c22b00420dbc068831f1826101c2218c1083070e4c0b7c39714d207340b98183073e49741cd8397070e2b2c566964311b2213439a814f078a49741cb85af02de510a1cfc39b06430e5c1904395801e2d021c9c37f072e2d021bfc397059f001c53441cd801e0e5c5344173872e2a020b0c395000e0e4a0a9cb7f1d9203c476f40d3968a0a7c5ad40b7873e29aa008c55b039a0042044d0ef21c21c04874408182c2020404484dd01ba11bc8069537111210bc06986e9016e1a2434882cf0b5e212405f8496811302040b086ec8103002cab88161018605cc003800f18a60dfc0408089227202fc0a9956d22ce1f6c8b28927049a43ca1bfc6cb0d9a18dc61e417382c2030c0b986cb0c6e1ff20b9c08902c2030cab8800b02e62db45a8829f0b3e0dfc237888916ae078c59c437f81860a7c3768b6121e6131c8ac8133201105ce0058a6b011205840ec817301863d2446b859f0b8e29b4b18957d039b12a40688a7682e755c45394089aae2002c10e817314f101de0058a6a809b0224026870300ed0586158836f23a205840e68848830f0ae436c4161817e0ac41b7816109e604e4207837e816f02dc0c380a08633001c187c00f15ad05860c8816082e7001c0078c5082c3035c06c81d906de012c01181610b5e212431780bf056216cc06e91d1072e0c3c18c817102e60e9415884f30742345468c4173a79a05cc34a82b882c30eac1d3836f0b2647442988633035e05841bf831e8757035c06c81d90046012c1b743198632558c0a642cf8b86548c0ec8023059e012c24a430f861e0be40a640c38016030a028c82f00a1041e08380508043008402840d181a201421d4d6e500a105660ac8050863b) (ReplayFast.packedGroup 6 0x2f120aad04b2032085473e4025a4ba009207bc2191ec9009601a8b9b057a16ac0aa856700e6174c0b580250386099c2e097b908f60dca012d4270ace1e340b585d3233a49745cd8025035605ca012c0f70ace1e3401287b7062218b40b5919d02aa056c92e8b9b045600d403985c1035205c434a90230dd61dfc323818703575ee40d681c48353159c2e9919d1736170423d97b90fa606a42cc4025835603dc316822b0f56159c2e9815502b600d43c68073062e0e642fc82ff23e617ac0129186835703dc115862d0eb62e6c92e919d02d606ac67681f683570acc14281a9835207120b5d25d1736163c91d83c9038a46720adc07311950556c0881550ace056a0aac5670b56174c0aa807302d6097423c85df2f7105ae3e985ab02d6159c3c687b7006a518c92a905e82d703dc188866302aa159c92e8b9b233a174c0b595732306120c23c8d1d038a4674115878d0ace17040d587d310c213dca30416b8ace03dc188878d2b1608ac01a807300aa3c6c1ac85f90dd60bfa0aac56701ee08ac03985030a0e038c2f481ed02aa0c4402a85b482ab038c2b380f7045617a40f68b9b0f1a562c2bf919d0c9241bc92e85670afe174c19691832df20c4c9de83df11ce22840038a6481ef460c64780350ace1f4ca31925520a6475a045c00b0116281a054c0570045022e00389fc80a3055407b81e505f20e5c2c8858f0b1a15fc02883690751014607b81e5072e0be42c8858f06d2079407b831105f205ac028830101160d2c3ed80a91a1636e465c8da3005a07c40c78d9f011e02c605883d305c102a607b81e5062205ac1a5805101161f6c180800b03b2141c0548cc9090607c41758d9f04de332c31e8649198a32d41bd820f056907968e8830082d70c04025816b01ef0c042c8858f23a20e5c07b81f103ca0c0407b849102aa0c9c8e840f782aa0c0400585030b22163c2c6857f01ee121405f82652b2e460c0e78d3f18fe34bc699810304462802132c0f703b2142418e80bf02aa002c233903500b60df44bd40f7860216342bf94bb0bc2126422984e902aa002c07b41558602002c2c6857f165e09941b740f7839e0c0429f853708d213ac2418d2f1a82350c38180c280a301441a8830100a209542c6857f0256126422985e129760ea4124829680a3140c180862f03b21634283857f0a6e03dc0aa845100160cbc3bb866d24ce0bac0288324865f163c1c7415581ee0c0402585910b1e16341978155065a288c1208c790705055629b80f702aa0c04281862f0a0e150419a432f81ee055428183010c5e141c2a08537065e0cd63db8776865f0c04241858f26b10556180804b2e0903de180804b0b22163c0aa80f72e220be41a3838281ef0c040aa858f066a0cbc229836301ee064439740f7860205542c78335065e114c1b191d122e6002c07b83431b6a38640548705198a124471243438602012c229800b01ee0d0c8f4836303b2164428483790922198c050802300f60df68c181ce86f702a43838cc286f30de438187071c350de66d887011b710d8e2c6857f165e092c24c43439a7a350438387011a5e2cbc6a1432f860218bc005853f0a6e119c23484ed09d257a40e78d01196234dc0c78a78852f38bc71d8dc11956334438180fd14b9055619783010b1e5b5c181815500160cd414b8343165e092c2f042978602002c0ec850701520a5c24882eb197a19b406342978602114414b43439b4a2a9c1a18adc852f15fc2c68051001615041b193cd052d0d8e2bf858d00a2002c0638ddf1a6637940e78705069f00d406143478482198c2f041558a8214dc3da858f00160cd41d18def02aa0d1c5e5432f8b22163c1978362852f596414b834f14a50d8e6f783010b1e0cd400583630b1a15fc1bc94bb09320ea422984e9000232ac66883d501fa294a1bcc58f0b220da21b1c58f0b220d8c6e0436fa9760ea415e436984820e0a1b1c23707050d3e1538bca8697333c0548dbe865f198c1c1408b872e022a195c29b0b710c9e6e080a919a10c06005830109d213b4192c1cf1a910c062c6857f0926328c24a42bf97520afc56a407185fa01c40a4902105750b5e19182d70575068e2fb85ed03450bf619289090575068e2b181a285db45d423582ae859f0b3c5a042e58e461c7413342bb859e002c55f42ab844235b2145d643252a0caa142c7d106d1068e1158326803f068c00f414584aa051213cc4c30f01051e0ee814683bf0d2c1bc41c183be1ce40fb41b5aace0bb20d3c54705c9066632282ba83031ff40614155800e0f341d1834f166d04162c18d4c806b06d4a69837d02aa04140038035065e29e453b8a7b037e0e6c1dc9617128622a49a98a64806b05540828007006a27f20aac035036a0df4c1e81c1142e0aac4fe4105820a064401a81b50b56534c2778a83140e2b7c56d80bf0f0a29ac9e2818102a9041601a85ab118a281a01ad457034e13bc9e580350332460c1b194d306fa0704077807303221c9404383852fda05f4142836f098a041472b41a789de4f2c01a828b0332460c1b194d306fa06d40e080ef00e61c542f38087070a0e920ccc39f233504160678284818f06641ed8ada806b0d8c07784ef29a60df40da81c1032209e406380c10516466414a80a3006a06bc0d380c50b5601cc2de93cb0ba6460c29b8385020a20f445f82fd0e4a)) (q (ReplayFast.packedGroup 6 0x760058073039e020c12a8021072e0074ad1408380e6073c0088021072e05a4904850b049e0954b128f970486361c28c8ff6802300841cb80290016004404980a9010648240d040a98042024c014881f015200a4008824f218a029c84e835f04d6444a054c021012600a440f8011049e029c054901b204a0d7c5de40a98022093c01082e91ec6029c7b080930052207c1af826b1ef9024e12a8011801600a400883971dd2024c01e9713293e1ec44ee4093802200a47748021072e3b6c17482d11d9a3b9c0a48bba807300e404980a88147029c092408382460a92014c00b064d00461cb80f30016020c00882a506ba352c0554011802200a4041800b01e600841cb807303960076034835f02ee0d52008c0f3072e19fc041801d00e6002c07981cf032e00a40084083801603cc014802101060a940d04083801603cc03981cf003a002c04180f300520e5c03980a3016e00ec0a491f102da0bdc28590031fee3e5c10f8d86816f568c01040a3803a0e5cad29727030900760058083072e007405b835c803b002c079802900420a9400e408381e600a405180a7001604ac13080830e320af2041c0f30236015c0ad803f08b2020a0adc0a7014604ac014826102b61c8c10b415b814e028c095802904c2002c07982bc8237029c08d8bd302d6056c858828d20a905ae0538f171e760a04788415b814e028c095802904c2002c07982bd0e461bcc0ad828722b1056e3428287209a1854b27856a823704ac05390af22ca0a1c79c40f3823603cc01480a3014e04ac13081191e720a1c8b28ccd04fe423a092c12b04c1046e07980a7025642ba079c0290146029c34e8261023204c415880f30236406c78b90ab0c2a21542b5883b10465ce48588ccd20aa0824856862108b2475a08dc08f071200a4053869d072603bc056802f1f2d03ce01480a701461a741308119072603cc05380ef06263ee2079c0a7214a3cc4143827f229a33348404029872e1d7401e9713025607d4a4f91d10c0e03cc047802902b603bc08d8685024a05aa08dc0ef011e457c8a589bd22ae04bc08d416b804243d486c82650e9a0bfa0adc00b054a03cc3ae83972e2600f409591d103ea181c014811a824b1a140958003106a20ec8dd88230d4a049418e411b9f9e401c8018ff70d0a1c0c01884b0805303cc3ae803d072e07d401485ed1a6a0fb2014c16b01e600f41cb81f50c0e4744a4f875d2e2603bc0148007011e04ac005802100e6046c18e8031015a20d441d91bb10461024206850b024a457c32f815b0315049601086850e06473c8b1411b8256028c05383168053028c3ae83970256474424b812f1f9e3fdc07780f3007a0e5c0fa86070bda04ac018808f015a20ec41182691a6a00a484740f3807a0e5c0fa85ed23a2527c3ae812b00165c4c0538021215a42bc84c90b3214a1c0c10b80f3024a001c0f2811b1e2e09cc69a905483cb029c039839503963ee2079c0a7007a1d7484c80ef01e653cc78b41258006049441a874d03c9085e09580a3092d05ae00582a4814f0d44005836102ee0e5c010823f06ce029c1ab881e814f0e5c005836102ee0d5c1b0800b02ee08fc0b58397052e1dec28a85190a06142c11c89dd014e085a18ac7051f9d0bfe01895b911d10a5e1b08177047e0a5a040c1c90102073a14bc367004232641cb835684031a541004177af7200aa05bc397064102ae01d800b072e01fc04380ab00b210b43c6802b856600ac27d829680570acc1cb8073070e00ac18a80b7067629cc538817714f502de1cb816905fe0e1c159802b016e3dca193c39706a50c56159807304f90bfe01087ef072e0e1c159802b00e629cc5388a7b016e0e1c0bb42b380420e5c03981c905fe05a41598f4e85ff0bfc1998a6a85ff0c9c1cb82ff062a55b419042ff80e600841cb832f2e4e0d4c17f432f80e60724010839706a60072193c51f000e01cc1bf8ad6864b54240f4432186a61ec217ed12305e63dca0d6c1ad05f90c7e158838d04c10c768a5870322910c5e8788ee521b24264189c031011e23d4ba1430f858a008a180c8cd0ff504fe1808705027d0c06897870321910b0618196a2856b09a47db4187ab3a34b437a81871f250a5e1c3839700560c7c5354125852e0492159c3330fdd09f61878a6a839b0d440b5c07300160ad4010816b19320d7c1b381cd02560e5c1c3916b05820acc015933105064274889921704fa41ca160c2c124120982160c5f90be20ac433b42b3839600720b5c1cd072e187c912877b0ef20c04285816b1ac1085e81b8d87222905ae0058021072e01cc21a816b05820acc10b4301872e522c91042c1a06e102c88a42b5839a0e5c3e982b50016008403982c10e6e511c17fc1c903410b060e687d305820ad61cb814906be412440641cd804207345dc42b380160ac44ee8820839b187c0958397039a472c3f68364852f46fc0014285840e3a82141c33d06822d32132c0310c26470a070c073000e003459084ad01c2033210cc0731692053c5a741f180e6313c0a783a281a307e406841ed8f9a4d920f2d1bb11d1071619090f121e61bdc87141ad977200820d5d185101a1a2412b40b38e5e02cc39540719e1203d476c404186aa01c402082ba81ef0aecad280f68353095c4054187844208247434173842a3e1a0b5c33d067e0d045e4415b8506) (q (ReplayFast.packedGroup 6 0x60e8c1800e80ab55c4007c055001e0df204fd05f05ad01561b883bb06f201540c1972106f901561bd830b00aa09bc2d385c104560df471486810116027c17a437d800e0ba21bdc007274a46b446b88f705d10de61b78371800e0cd21b7c8cf06d7001c19c436986d2393c07a8e5486d303e407f8ec681e33cac77680f11d6104fe09f801c82a7054c09cc1390115049609280c286cf17043c9854e85b73eec0b582db1f990c5672f8bd501fe3b4a17dc58d00a2124a172c04b04e2477a15bc33f098e0cda137ca79000e0b9208ac2fb05ce045210bd4d71cdd08567e78ffb0e0e400a0f8cffb062a401a04ec003106a20a404e905504de424204ec20d013907960b5815b044e00420c0c4ed05e904960c08007056d02a619d800716b1028e13e8334812713ac17a404f809e046c05482150145013e158808b023602a4051812301fe049412582530126013c00e418582b6398472e8e691cda39ac34287030199039609d80e5011504d609a8433011505de0bb87050dee07920bbc1770df207c2053c0a7030a085a006c465001a0bd21b1d26d05e90d86126849686bf10a417a435d84aa030a1adc56505e907869eb82f4819b0b6c30887db019a1a8a068c68303c1002e00580d08103002c04041838016060a1abc00b2d0d09f6005827c8083002c02042cf80160b3a063c00b018d0d5600584ac81a7002c06943538016106a00fc00b003d0d46005839c8697002c21f42b780160ada1a3c00b0bc90d0e00587268683002c67142bd80160af20e4c00b03910cfe0058b44867b002c569433b801630f219cc00b15bd0cde0058b48866b002c541433380160d6a197c00b07950cae9ff84b6864f239c10c4173ab3a08840b943219f2e39bcb4f82211702400a127c24f22b50c7e28c877e863b15a44d540518a060144424431988ca0bd2186c0c51a510c2e185830c862f4ec417a431389d20bd2186c00b15b50bfe8c182f4853b11bc9c082f48223255410c40b39ca23c0421e8f04810f02cc04590a301660444043829d05ea0bfc2ae86cb061a196c64e890511720cda186c0b3069e0442043d447001615042a683c927fa170429d849d004a0864450835b018e021c9df41cf89a2574a088d44700160f242a681cf22e902ce91f8d5d001622941869125079209243ca82010222047c19c80b304b90c361e48249230a357410080dd03710bf600582fc85ff48fc18540b58da2130405a81e3120615bc45f84a285fb0cac10c42f585ea002c56840178016005a145c29d05150bd60038a6c8437002c0e7421994ca002c0038a98829f3a640a74185814e061410d821885e3002c5a284cb169507060e0821e839b340c1778d26822b04540e642e785e20bea08ac2f50229005600a81fe82f3002c07781cf02f1080e10180a90876048a085c2fd05ce042a178c2f105de3e1217dd04f01260bcc7ac42f780160d4a174c00b15ad0b960058adc85bf03cc8e685ce8403428c1e4820101c10b5e88e815685a71ec43db878f04b506ae3e981aa801b003428742d1801a135209fc00d027d0ace0068d76854b003418640f7801a03da020c00d00810a5e00682d6851b0034172417d801a05f2082c00d020908d60068234850700349ac427f801a23aa139c00d06d505960068164838f00340e3426d801a0bea02ac00d00a906d600681b484d700341cc4267801a0dc20b8c00d02e109960068c8084c30034b95425d801a099a12ac00d250d093e00696c484930034ab34245801a331a121c00d146508fe00692d28473003412e421f801a091210cc00d2021085e00690768407003489641f1801a44c20f2c00d2199055e0068156838700340e141cd801a3de20e5c00d1a7106c60068380834300348974197801a432a0c5c00d219d0616006905882ef0034864416d801a3e820b5c00d1f7d056e0068e64829f0034748412b801a0e0a092c00d1dd5048e00691328237003489a4115801a44ea07ec00d1fe103ce237965e8003003400040e1801a42a2068ca6b000e0e82066c8fb02c102deb1f81f681571164acb97a90cf902a60068eae814f003480f90cb040640ea051c00d20f1024e006903e80e70f240d84021801a08cc0108c80805710d467f402985f203aa010c61f03810076006913680233fb4006c0110492002c0538397005200340bb89dd05be4312006c02900220924006800b014e0e5c00e89dd218a42741368f27035e3fa200ec00d00160f240154011801a002c049801d00160e5c010807305060d5c0084073801a002c0398318803b003400580730632028c1cb800b00420a0c1ab801c814700340058093a47e00aa00ec01d014e4274095826d1e4e0a5400580a3039a045418f8e710b71004600e80ef0022029c752909d218a093c1248ee9039a40dc0478aeb223d0036005839700e60034159878d03921f4c40580931e9e21849f080d11f61024e0058073001a07240bb835f1fb2008416983271fd100361a8800b012629dc010800d163603343a380e0801b002c049800d06a20862049c0930152001c0058073003a10fc5cf40a9800e002c0a780a906a20332054c8ab0127001c005835103e1020e15793ea803b002c152801d0022029c76c8fb91cde022c0788f0901063e5c09590072e8621bc8da957b0fc25a7c90b90028107007476c80111cde022c07e82491f9d) (ReplayFast.packedGroup 6 0xc601480190036058407583711e8201940b6869d04d605c4166831105f212147d78f9d1f4a18443ed850d0e621d4c48882e0803701940ad80c302de006c0b880312722049a018c0a50062056c0618029007a3f3a052c031003600a47d58fc904163f8a01ec7051f4e082c7ef403180ca006c0e1816f02b6030c00c803103ce577c3014031803605bc00c87ad01aa0064032801b038605bc6a480b08037006c6518144803705bc00d831b00ca006411c803d0306039402b807e8037006c76980190c3a05bc01880651f6600a47cd815b0032067c31e80a4806301947d9808f003206547e18031015a20d441891bb10da403c204401b82b6006a0b7c0650052397472f82691cb5056e032802900321bcc0de816f1cba06140ad8e5f1cb607941058ca31af6398c735831105f239b40668e6082df00a467d801903e21c44032816f1f9d07c600c97130de6019407e8fb9200e03ac68382f9201603347ec41bd80ca006438e81711cde060c18d812680cb01940de8e6e83cb392c72f808b0202399a0dec0291f6208347e7418d862a022a0c2c2dd02c30584103820d1f11058601497fb1f3501960328145805233ea032c06501d700a44eb400b801e002a06ac183050a07c406140b1807a02c402c808481635c4c1a0803d0c4653e40c687a70137162c0424065807a0064b828ecf03da09bc07e805ba00e1f6c805402980322f4c00c864323aa04d404d82411a21006e14d80c28033354c00ac01b002a387402d40158036005463b894a802b00546d7801a802b006c00a802d003207940148e1d026900a602182412e0a06141138ffd20023f540668fb68037006401680150052006c68380d5016203ac10780651f55033634280cc81d73ff4032c7db03da09ba014c01b1a0e035401e80b1194618a4ac995e9059a01943318029041e0ad2014cf9d1da23e643988141011e063c161888510fe20e4449970705460e4200ac02d00320be4014801b1a0e00f406a9593002903567d7820f2001005600c82f9005a0054075874105f2474405880d51ffa1f6c139826e81ab02c41078ed11f4a3eac3ed89a50a1614341608064802b006417c802d008607d42f680d5002a006e0a28227003500562f885ed002905167d4820d1cd1035601692091a6a019405882f3057502c60b6820f002100b600c8fc701aa2b047cd82091f12341c7e6803d02d606f47d98145194618a4ac98ed32bd20be40478f431f7600b40c780b0828b08247c481bd1f66341c7e6860b02d63f2434287db028a3eec16d8731019a058432e874e828b06f40b88d071f9a05ac7e487db05f2051413741bd8cc6341c7e6816b1f921f6c0de826e810f512404340d584263eec0b580191b5e07ec63b8e1d01aa04d40048fcb19465c147e4894b1f9a1a0c0664213803200a46d780d48033084c00c8fc71f7a08a46d78e5e8427084c20b8fe1041e3e7a109cfc704263ef200cc223044a0064107980084473f84111820b1cd236bc7d4405b994604d402d803d00fe02140c0813a809b013439480c2871f02fc0e6837d0392022a1c6c28501850e261028364870f06440e841e1862607821bfc46f06fd0e0634e838086f302fc1bc43858322030a06bc0d700450e0e315836e870302fc24b436582a20d921bfc35f096d03be07797d880ff03bc03f40e781de039a18dc0ef222d0af607782bc843703bc10d413d81de0c6a045c13d011504de09b808a827704ec04541818302022a03ec07d011501ee03d808a817f02fc045437d89e6022a1bdc4f101150ac626e808a823f047c04541298252022a099c13301150486090808a823b0474045412d825a022a097c12f011504c6098808a824f049c04541bf837e022a06cc0d90115036e06d808a81bb037404540d781ae022a05dc0bb0115045e08b808a8233046404541cd8562022a0b9c06b02e502d614d80b480e7062403940218042038207bc0f70359072e0e681ca835709240d542ed83ba0bb217dc57f05f50de61968a2286e3188caf44283865a0a0a1b7c43508410dae21a867c85eb11a417a436588c20bd21aec46305e90d2e22882f48673114c17a4335881e0bd2198c41305e90afe22a82f480fb01f417a42858ce60bd213ec66b05e9096620882f4842319c417a42058cda0bd20cac45905e9060e22e82f482eb113c17a415588ae0bd203dc07b05e9054621582f4821315a417a4007867a001c53740cb87a20ce2064cda127bd01e60aa80c9044201e2051c1252c7501560ca80551cf608448194055840a0a1200bd18322b2130c17a400f801e030c00b8007006a09f200bc00f069e005c007800706ba09bc06180a305d2098c1dd892f274a5c8419c91ad057e235c0a8833105e9005e00780c3006a005c045837101960c2c003817527f20ba200bc30b000e005c1a580a2802f0d3c007c0070de6015400b800f0616129c2ab83352d120862007c055000e0cd4007802506dd005e0078055002d021e3ed826e80ab003c02a808b021209bc8c185ad05420bd426880871c6a1b3c49f89070e161a741b24087810e0daa084c0550116003c00381830616009412c82f50b5613a419c8e35127e230c420890702120cf48c480c502c6086212cc0550116003c0c1830b09a2009400383390f12096416bc65f0431060e02a808b000e1e1c0c182f5010e134432d82590671)))) (q (q (ReplayFast.packedGroup 6 0x40e26984cb01510226651824d00822e22036c7cd0186076412887d700da022410c830b054e197408d90eb049a031a07fc00b066a18bc0ec82510f9a1f5c025848302ea0d2c04983130672030c000806d0112031e10c826f06161974a9240898b2e160c0ec81a703dd01b60ec831105a62dea005c7cd009618bc1b7821904de03fc0368191020201bc0be83110eda002c752406d81fe18bc025836f03b20944036863f06d65ea43b695e9245d01b610c80c30cbe031c0ec825104320b3475d910300de01b405f8ef5000620d442280891f0257a4ab6911f0346002a063c2f9060a0c0cb1b80c706d6447a07fc5970c5e012c10c80510fa6076412881030186197c1a080ff29120dd407a808500b2015c0dd844b02f64352081c31b020302fc1be838681ff0c6c05f80ff0262120c0b840ff817e0864061865f06820744018824d01ea43aa07ec835106246d4436900f03d1025e04b80c2801f003c2be40fb801e0ada04ec00f013903e6007835681eb003c17e40d3801e034a078c00f100d026e00787568123003c27e4089801e5cba03bc00f02b9000e007800280eb003c539404d801e01da024c00f16d9010677280ff1d35007e1ad855f06dd0076007801f0186007424b80f523a20b3c10c804d0082012403a819d0cbe054408482f5057a04b40744075801e0104026878f0432087413782cf003e007424b91d103a2025406185f90bda5be43bf85130b5e107419a82890932161caee809b001e0a94023838b24ce0ada024c01d092e17e42f6821d063e007424b8049009a17b418e80410f1e1eba020c00f009a0b3c00e849723a20814020804900560bdc0b24041801e1904026878f059e007424b91d10bf217b410e80410932161c08a877f0f561b640a5881e808317e42f6821d0b5e0102026c21d00e90076007801f018617b410e80bf018207d4167826f04320a9c0488089003a18f4324813f12b20e2c26884d305e204245f08336803b003c044821d04de0b3c00f80c3009a00741028641071613449f396d5067d0226007821d04de0b3c00f80c329160c2c3a3808921c2062c320863d071603c2048c0bf003e0af203ac00f043209bc167948b06161d1c1a6817f2245007e10e8035179e34540e6801f04fa19a4a4580f904dd013e1259640803f345415d85f90bda087400f804f012201d402085f90bda08742d7825e80eb345400f804f00ea06dc2fb85dd02ce04aa027cd15009e05a468a804f043a09bc0e68035179e0cd428c80f980e2093a027c219039a2f3c01a821d009e0cd4038806f06363ada027d1d1057617e42f680418efe045200fc725092e474415d85f9043a013c00f948b0081013e2fc85ed04c20c7c11f401f8f2e192468a849723a2055c15d86f30bda0874118836d03e6007c18e8563286e0124a2c82e7009d007e00786470c8a17e42f6822b0e7e08740cc8503083a075400f40f581ea125a038c4c500e103d68e8825c81e3003c06184d305e2462c19b40eb8436016a072c21b042d00760bb801c81bf1bb402640d581be0dfa066c6f3057902ee2ea8ffb09a20d6a058c15b043102b615e80c3054202b405d80f901623a5c37b8e95197e0a1c74640bb81860a8405680bb1e421bdc78f8cbf1e260a048d48f0a817702b406180bb0dfe1bdc37d8f1d04a63cca05dc0ad01863cd438387011e42094c79b40b181f602c415e90f2816303ec05684bf01861bdc37d80b1197e0af405d8287212d02ee65f8bd324f102c615e804d17a60c02056c0c3015a03ec07a80b10df60af477091a9118102c607a80fb057a3b8a056c0ad1d96040415e8f20815b030c37f82bd1e4502ae1b480f080e3133c05440658c7a067a02dc21900ca016c0848d4b1a92594a02dc06527ca3fec03880c309a2133426180a908de0de413782190cbe400c02d80a5833e190431e93e680e301949f2825504de03f47fd8191200e1f6c8058027039a13142678353015211bc0ef800f0dbe096c19b838b057501960138065018602946a58d491ff61c7c38c8219200e40240388f97015602b47fb8195057e5774b4f40ad8c2a1282055c065018608640e6806f063639ba038c0c30e3e401c0e6824b046e3b640388fb901fe24847378ff7007e015c0778194814b019405280c320063fec0c887250e5e401c0e68609043202ac7378ccd1f6208247cb824b1db2125c12c877d021a3ee2055c22101fe3e5c1258ed8814b400c18586610431019610e86f3061609bc032805b014a245c30140a584de0c2c032805b004e1bcc90e8fb1122e402411e90be810f1bcc1b54065a006197410c405b81fa187430f805a80a7070c2488238807b003c2c4403183d602aa014c72f0185009e10c801b803200a4032801b00d605840758027006208340b68f991f4e040c04580bb194635ecb828fab05f23ebc38280cd1f3900c6013801900360584075806b00ca05ac0c68ca3007a35ea013c019003605840758065006205ac013826b007b3f2418882f91f9a041404340278062006c00c816101d60dc47a1802700523e6c02981d300ca3ecc0b5871d19463b4c047818f007a3eec16c8141059e0c447e682e1090622147e183ff103900f600c801b02c203ac1b88f431a5e34c40b582f90af60b3c1798fcc8063006400d816101d60dc4014820d02da3d040188fab0e3a328c768818f05f9) (q (ReplayFast.packedGroup 6 0x4948268ebf04424582046c0e30d5a5bca033c06d053a073405f8067001609640488157011708640e6808b024a08cc0464091853a08641ac808d024a022e8d4808a811b5bcc12b878d2bed019e14e8219092e3884041824d00ce18fc321808c80cf093414e8219207a04241ae854b0a921514033808d90160494045d04d2122081c75f40898c7a417a036c219039a02fc036807d0632002c04f864900f101f60dc90230c7a051c82f807d092d017605f805d066218f47f3406d80da0dfa041c57f0b1a125203fc7ad24cd008e298802280a3014424b407d8016055a03ac4c3099a0a7c19d406b855a43aa034c1910e55018e084838880bb01f4198831880b310c406d84b680a3002c12e404b853a02a2018c6210062065400e819e808b09f4061401b8e5a025a009d14521ae1bfc8a04009843200241a58339001601e4005800902ea0ce41a580992bba38bc1558caa802356740b982d48013002c0048011025204cc241825c80230024025821a8013002c004830b00221214146948504310046004804b00ea120c18580c30cb6157425f8407003607b4008826f00d655a445e8012803715742038741260d004618580c30cb607b4137800106d65492004c00b0012120c24281568013004412a826f00fe002c241848108ee002414b824300b9002612a862b00120aecb7c826103960dda004c21900a2002401f8320802301fc005801b0012011401f8483090211dc136841f083a030c10c82bd0cbe048400882bb022a0874a2c82608023018c02c8f050022023476b405997020162031c34100ba0c8a00dc00b00fe018c034801b057501a60348260803701fc00582192f52006c15e81310906030c1b782b10bda18840dc81fd030d01a616695a501d1018e041806906da5ee4031406980d20aec028832281070bb41b6814c8103020410c40119dae3e447fe8f4b00220bbc048407f890201fa040c1ff00f101fe0158483289209bc025800b04da01fc1be81310186086432f802b00025494310819f0c865a7a03fd44904de0864037831b02f9018e0bd8ff280bb35241bb40598f560692025c04b069d01463b68382809701341bd800b090612140ab822d09b212fc15486f30136001c2128953019e0c2c1488025005b0edc065400b80164742013c1c90035004e22285250891002e013802d0432002c01a8072801700b4009802700160d04025862f00a2076410c805900ba01cc2d58317003e4e5409e8189055e4d242cc847108fe054c073921300c60ae4b5782f480e7086c00d405d890a0c4c0bc405981860864153804b0c5e0dbc268806f0cbe3adc749848306d63a543b3876d029e09ba016c013004e0af401a821904360f5c049805a8027009c18d833900260af401a80ea8027009c18d8339009601fc02b837f032a004c03581d900b2030c10c82a7005a01cc09286ed015a437a016c02d027a0c5a016ce1504320a9c016405983b200d402c8e150161016610d8082804f016402e81cd0102045c0134081817e012c02c805d032207340b8823106fa00d400581d90116020401183470a61020602c805d006a03641c74059817e002c1a0804b0c5e014410c805909060df40c0848108ee0ac41bd808901860dbc2cc8767031209bc0e48135052a01d404d859f03c5016605f804b03b2025409d813900b2064401a8171046207240398080812b02fc00581cd049a08dc02c8095036204dc04e85ab03920f24040409d812a04dc04e8081037e0d0a04ec04b0c5e038404e405d84320174090811f0035017602c80bf009618bc02e858503120254126808b013b072402fc01f0ba5017602c800b0682012c02881d923be017402f809d036208d416280d7065d027605f82370462066c0458531010206bc076405f8682012c317805103b2036402f80db068608dc11980df08960a3a02ec059017e002c1a0804b0c5e01440ec805d01b2017c031809d046e08cc04582570392007c2a7409d868201448ef809c80bb0d04028800b23be016405f804b00ba02760b8806d823a016a02ec0bf046e08c40cd808b058a14c413280ed068d016610c80590232045c00d4059801601b405f8089013a012c31781d900b2021402e9489046204ec03982ff0391017611a80a1061d01661a08051009618bc0ec801300f6016402e807306de16bc243814306ce007c063c1c900b5027605f804b0c5e07640c48271012a01ec02c805d049a0d641b7813b04ae467c0e44089825e04c4013406d843201b40978131003501b6044804b03b201b41388057018d01b605f834100620764028804b001602242d7809d23be01b406f40c7817e0254126813b2796020204ec2b1269211bc8e382708113002c1a0804b0c5e01440ec836f2b2e060403d827105ca01b406f837f022e016a036c0bf03b204b408c823706860284041400b8b06002c0f0800b00da060405f81d1049a0404331862f03b209440a887d50fa6164c04482750c86065425a812521e63afc04e8ef681131f4c03681010016060405f81d1049a030c0c08081042901b631781d904a2002c07f806d032209f41c3824b0e5d01b6005858303c2030c07f800b066a1f543e6804b0c5e0414036821902aa122415380010eee022406341058f9a030c07f862f03b209440058151066a1f542c98275032a081425a93bb043209bc1538089049e) (ReplayFast.packedGroup 6 0x13440048033053a043c02c4033848208cc0ee8001000a1344004863d0026007c1bf80391aa200761328021029206b2002c06900ce007410e80510496014c15d823b04a609bc0049157208e42ac127869f060e3dfc0198d4f10be21944368847045e001403b40698012446c88083292352421a033c0090245014e00481230012446c00482e3208d0146004802f000100760048001003a00be15090e2803b0074004806d047a002477990472156048c88d80f1011e00bc17180fc803b0024028800d819a0002004c0090002014c18d800d019a00741a780e4801b0004029831b043200340394053843200040298313019a01ca032c0670185018e03480c280bb2f3c06140598de602b202ac2110185014e04980c2807b0b2c06140358de63d5a018c6f319f9009e13b80c28047532c061401f8de6447200ec7230185006638c80c2802f1c4406140158db6030a009c6f30dd1004639580c2801f1c7c061400d800200d418980c300de0a9c74d40078ace0c2a001c659007900060018001065a16cc05f800905a10006003800306fa0ac4051800100060df406181810432197c08d800306f60604158837d0186086432f80bf000e0034004801104de00041c58013024204c40598ff51f223b5c30d800e8027086400380010031004613780070002000c1be80c306f60ac40c080f50432197c00680110576004c00a87d30006002405f818106fa030c10c865f0002093411b849f02560c14a9240138012065c098827e80230e2c08d400d867a02d4174400780060df4061818105ae000c1be80f50006000409990ea8003000c158837d00021a74061865106f612fc0c0832d04de0224003800d2856237448387090da2034a006c29f05d1001e137870f1206242c45f928b255a50ac17480a92cf6064c13c8355061a0122000c003001202fc32882b106fa06041bd84bf0226001c14a813106d60864141800104de00340dc8064801b030ca31812522ca1c343ee890303c64a2c17481930091001e001837d056202fc0b885eb0012044c0c0836b01ea518c01340038046004c0e680c3001a000c26684c3002202a2001c013039a030c001832d04de001c30e86510d3a003414a8023017e1c3c481890b117e4ab4a15807d047a067c321801101521b4484282788023001c001861d00260734011819f0c86086405f800d00fa004412685ab004a01fc2ec8125025a0152008c1cd06d5001e026800d002607340618023000e000c00981cd004602fc196826f01860864036823d0cbe41148538ef1034200bc078808f071603f2001c21d0046004c0e6800d002202fc02680c30432197c036826f0006001e26180068007453c77881a1208a1a84001838b005e0c92008c0bf092e188400981cd0046067c036801d02ae0d040188013039a008c05f806d00ca022c006c00d0026073401180bf0022125c31080a48023003400981cd00461874052400d88de0de41378013039a030c14a8023017e005c00f8497070212542c2859b00a600340368349047a08640088da7023a0d4c17480f305d60e2c10f82c70575014e05f846f003e12542c28017002604b408c84b70a9606cc063401f88de0164011801f007e0212008c46f00b2014c10c93e10021014e05f81370b7e4f9c29c854b0a7e086424e8010803f02fc00f813701ba005c063401f80260474079846f00b2002c040401788de004c2d58b27023a0caa009c0bf00ba01ac00980170b561764028801f0dda076c5df82df0016045c193401f802602fc00b80510c4e01e493393cb015e006c00f959700a5005e009800b00f6031a009c05d017e01ac24b8359002e018c00986ed0dd203cc06e817b06a1004e035805d00c6005c061807502f6004a031c01700ba02fc03585ab00f212540bd846f0dda04948a24017817e020c02e806b0186018c11c808d0b7a16ac1b9846f0dda0494879801701a50236031805d065e01ee035805d017e01d4376826701ba03ca03ac06b00ba008c03a80dd0b9d01d6061812521e601d48ac4063817e125c1a4806b00ba008c0318bbf01ea067c879864127ce0492035c0bf00cd017602e83c9017e01aa03cc1bf164d01ae02883490355017603580bf00a20d2402e81aa80d700d406340678322014202ec05d018d018e00580f500d5017605f805106920d6406181c70046499c01285370616196c02e8239001605647108d8900c606a202ec02301860094185865b24ce14dc05f85ab00a201742ef847d08de018e03e806b22a6130c069405d817e071c028834906b20c22029cce10271008e02987d300a602fc033805100460d241ac81c70351014e05f806700a2064407a8023053a02fc03380510322009e09290f2804702fc03380510322008c2d5835b004e020c24a859508de032403e8364804f008c05f806700a206440058053004e1bb403e93d1004a0ccc0884027817e019c028847d0662008c1ad83170b5606446d0834906b2071c1bf835f01b6045c17a82710c7a09ea011c0bf00ce01440c8802306fe03740138218804702fc03e80c300ce03d410c80230016125c82f8063107e0c2a011c0bf00fa1bb402e80c300ce071c12e8239065a4f441378959064e029c07d807b0716009c15d87d304620f24011406780ce04b402d406d80160d82033c06d053a08640e680670632002c04c8079011a))) (q (ReplayFast.packedGroup 5 0x76006800900020074081802e803b004400082a1001a00140048001079243ac871870109a2134c8788049194612441bf902521b203140b189a2802f0d3c2d58009002e000200ac34f0b5600140048001003a5712006c015001a0d3a00ec0250616073c0f0400f8436003a002c009000203ac00e8005001216ac03f808703c10076004801980020d3c0754017827a02ea00ac00901d60002007c00900b500160078005069e004600480c6801f00140048001002e00440078019053a4f9c0118431242e005410c81a5286e03ba00ac00919d601b2008c005070a001400480110312005c01081d9000a002402e862304a20bec01385c3002a07dc00e8043091e259409581c105820b1c16482bb2e2603540858202803b00240324017800a005c00e801f069e08740048001001e00c4005826f00e2455c823915900a6093c341802b03ae3dfa018c34f000201c4004800f092e33ac8ab904722b2451c02980d0802f001400c801d002e188c010c0bd0431005e00c80170c7a0d3c15982010312170c10e800900023464378821f038617fc17d814304de01c42d79563049d00760028001071a007418582190042006414c90c5068a03e2010c1890b0609140028055008a00c401e80208063001410c8189048a011400481fd003e003c0188237047606940ca8496803b001400e800500aa0e34022834f043a0004019825104de0c2c131828b06a500ce0028055008a06240048245003e003c01081fd006208dc11d8497066a565c0284031800a003c02a80450312002410f82c70592013c07b920702ad008608380b6803f0024031401d80aa01140c485c30012006400b82b30402346437881c305f61a4a002c001000a1344004801d06fe0bfc081401d803e007400080212b8a038412340218002007c115801d000a134c01080010312161400284d1001207840634021818a571c31e86cb0012008401a8013177e00c40da80330d260bec0e190151a9100ce1d680010542087413785ab05d201240c9893f10e60a4c0fc8218804311bc004800101c21f4c37180210b56385402d40218c7a00242cc827b20de193a00fc0050002134426984cb0012007a00ec001000a134426584d30012007400fc2ff00950076019801d0012002c3318496803b000400284d10c7a007c2378233002600cc11881dd001200dc0c48021003a5ac40d683310b5600ec24b823d02f100de00082a109a200241bf803700ae03340208000806708c411981dd000200142688009018208ec65f8241006600e431e8013003e0dfc00e803700c201460d28218803b000400284d10012007406a403980120712019c001000a) (q (ReplayFast.packedGroup 3 0x240008003019a006a001c001001e00542d5800717ea000c004846f092a00fc1a4805e8007002400385ab08de12540058005001a192407985d9064e40540038bf5000a00242d5846f092a002c0068649002200042688327047a1b940238003005a0132008c00506c5000e00480070b5611bc24a800b000a0004055800309660d6c17a4003800e0014004800109a244f477690a100064102006c00717ea0d64009800d047a038400b400d8012001c2d5846f092a002c002815f064d001e006834f0b560014004800103c2499c0e78006801b0024002800d00220e140144011803a02e4060800100220924157821b22e9) (ReplayFast.packedGroup 0 0x48019000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36461 : (runProg 6 (evenMask 217) (s36461,get4 s36461 0) p36461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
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
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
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
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h22 h23 h27 h64 h76 h78 h84 h87 h93 h102 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36461 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3234 u64 64),(R Z7390 u16 16),(R u1 Z3 1)⟩,⟨(R (R Z986 u84 84) u91 91),(R (R (R Z4735 u12 12) u76 76) u84 84),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5495 u22 22),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2516 113),(R (R Z6598 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3557,(R (R Z7551 u64 64) u128 128),(R Z189 u76 76)⟩,⟨(R u23 Z1161 23),(R (R Z4924 u12 12) u76 76),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u102 Z1980 102),(R Z5968 u16 16),(R u102 Z1980 102),(R u102 Z1980 102)⟩,⟨Z2681,Z6796,Z2681,Z2681⟩⟩,⟨⟨Z369,Z3823,(R (R Z7722 u64 64) u128 128),Z369⟩,⟨Z1340,(R (R Z5045 u12 12) u76 76),Z1340,Z1340⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6170 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2852,(R Z7061 u16 16),Z2852,Z2852⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4108 u12 12) u76 76),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u93 Z1516 93),(R Z5201 u84 84),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 Z2315 109),Z6372,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2998,(R (R Z7286 u64 64) u128 128),Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3327,Z7428,(R u65 Z32 65)⟩,⟨Z1005,(R Z4765 u78 78),Z1005,Z1005⟩,⟨Z1781,Z5635,Z1781,Z1781⟩,⟨(R u113 Z2551 113),Z6666,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z244,Z3615,Z7606,Z244⟩,⟨(R u23 Z1211 23),(R (R (R Z4947 u12 12) u76 76) u84 84),(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨Z2006,Z6014,Z2006,Z2006⟩,⟨Z2745,Z6845,Z2745,Z2745⟩⟩,⟨⟨Z389,Z3861,(R (R Z7767 u64 64) u128 128),Z389⟩,⟨Z1357,(R Z5070 u78 78),Z1357,Z1357⟩,⟨Z2205,Z6226,Z2205,Z2205⟩,⟨Z2882,Z7115,Z2882,Z2882⟩⟩,⟨⟨(R Z748 u16 16),(R Z4170 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1554 93),Z5274,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u45 Z2333 45),(R (R Z6448 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3077 u64 64),(R Z7311 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3395,Z7462,(R u65 Z66 65)⟩,⟨Z1127,(R Z4810 u22 22),Z1127,Z1127⟩,⟨Z1858,Z5771,Z1858,Z1858⟩,⟨(R u113 Z2604 113),(R (R Z6706 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3683,Z7648,(R u102 Z292 102)⟩,⟨Z1254,(R (R Z4982 u12 12) u76 76),Z1254,Z1254⟩,⟨Z2054,Z6066,Z2054,Z2054⟩,⟨(R u102 Z2776 102),(R (R Z6883 u64 64) u128 128),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u1 Z414 1),Z3885,(R (R Z7807 u64 64) u128 128),(R u1 Z414 1)⟩,⟨(R u27 Z1417 27),(R Z5117 u78 78),(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R u107 Z2233 107),(R Z6274 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2946,(R Z7174 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z813,(R Z4336 u22 22),Z813,Z813⟩,⟨(R u23 Z1592 23),(R Z5373 u84 84),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6490 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u45 Z3113 45),(R Z7335 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3489,Z7508,(R u65 Z126 65)⟩,⟨Z1144,Z4902,Z1144,Z1144⟩,⟨Z1884,Z5852,Z1884,Z1884⟩,⟨Z2648,(R Z6768 u16 16),Z2648,Z2648⟩⟩,⟨⟨Z344,Z3763,Z7676,Z344⟩,⟨Z1317,(R (R Z5022 u12 12) u76 76),Z1317,Z1317⟩,⟨Z2082,Z6116,Z2082,Z2082⟩,⟨Z2821,Z6977,Z2821,Z2821⟩⟩,⟨⟨Z495,(R (R Z4056 u12 12) u76 76),(R (R Z7847 u64 64) u128 128),Z495⟩,⟨(R u93 Z1494 93),(R Z5177 u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u107 Z2270 107),Z6328,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2982,(R (R Z7226 u64 64) u128 128),Z2982,Z2982⟩⟩,⟨⟨Z883,Z4608,Z883,Z883⟩,⟨Z1653,(R Z5412 u84 84),Z1653,Z1653⟩,⟨(R u49 Z2492 49),Z6550,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3180 u64 64),(R Z7357 u16 16),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3252,(R (R (R Z7396 u16 16) u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z993,(R (R Z4742 u12 12) u76 76),Z993,Z993⟩,⟨(R Z1754 u38 38),(R Z5502 u22 22),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u49 Z2523 49),Z6620,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3572,Z7558,(R (R Z193 u76 76) u84 84)⟩,⟨(R u23 Z1165 23),(R (R Z4931 u12 12) u76 76),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u102 Z1984 102),Z5976,(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨(R u113 Z2708 113),Z6803,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3830,Z7733,(R Z377 u16 16)⟩,⟨Z1344,(R (R Z5049 u12 12) u76 76),Z1344,Z1344⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6178,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2861 u64 64),(R (R (R Z7067 u16 16) u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4114 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1531,(R Z5207 u84 84),Z1531,Z1531⟩,⟨(R u109 Z2320 109),Z6390,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R Z7295 u16 16),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3353,Z7435,(R u1 Z38 1)⟩,⟨Z1009,Z4781,Z1009,Z1009⟩,⟨(R u107 Z1815 107),Z5645,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2555 113),Z6678,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3619,Z7620,(R Z268 u22 22)⟩,⟨Z1221,(R (R (R Z4951 u12 12) u76 76) u84 84),Z1221,Z1221⟩,⟨Z2021,Z6022,Z2021,Z2021⟩,⟨(R (R Z2759 u22 22) u38 38),Z6849,(R (R Z2759 u22 22) u38 38),(R (R Z2759 u22 22) u38 38)⟩⟩,⟨⟨Z394,Z3866,Z7776,Z394⟩,⟨(R u27 Z1362 27),(R (R Z5078 u78 78) u84 84),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u43 Z2214 43),(R Z6238 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2889,(R (R Z7144 u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨Z753,(R Z4184 u78 78),Z753,Z753⟩,⟨Z1563,Z5299,Z1563,Z1563⟩,⟨(R u109 Z2356 109),Z6458,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3092,(R Z7315 u16 16),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3418,Z7480,(R u65 Z70 65)⟩,⟨Z1132,Z4836,Z1132,Z1132⟩,⟨Z1863,Z5776,Z1863,Z1863⟩,⟨(R u113 Z2614 113),Z6713,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z307,Z3691,Z7654,Z307⟩,⟨(R u93 Z1299 93),(R (R Z4987 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2058,Z6086,Z2058,Z2058⟩,⟨Z2782,Z6895,Z2782,Z2782⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z3976 u12 12) u76 76),(R (R Z7826 u64 64) u128 128),(R u65 Z440 65)⟩,⟨Z1424,(R Z5152 u78 78),Z1424,Z1424⟩,⟨(R u107 Z2238 107),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2960,(R Z7179 u16 16),Z2960,Z2960⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R Z4368 u22 22),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R u93 Z1614 93),(R Z5379 u84 84),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R Z2457 u16 16),Z6502,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u109 Z3137 109),(R Z7339 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨Z139,Z3496,(R (R Z7521 u64 64) u128 128),Z139⟩,⟨(R u23 Z1149 23),(R (R (R Z4908 u12 12) u76 76) u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1888,Z5859,Z1888,Z1888⟩,⟨Z2659,(R Z6774 u16 16),Z2659,Z2659⟩⟩,⟨⟨(R Z350 u87 87),Z3773,Z7680,(R Z350 u87 87)⟩,⟨Z1321,(R (R Z5026 u12 12) u76 76),Z1321,Z1321⟩,⟨(R u102 Z2086 102),Z6130,(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R Z2835 u87 87),(R (R Z7000 u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R (R Z4063 u12 12) u22 22) u76 76),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u93 Z1498 93),(R Z5184 u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u107 Z2276 107),Z6340,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2986,Z7246,Z2986,Z2986⟩⟩,⟨⟨(R Z908 u22 22),Z4676,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1659,(R Z5436 u22 22),Z1659,Z1659⟩,⟨(R u49 Z2502 49),Z6558,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3193,(R (R (R Z7361 u16 16) u64 64) u128 128),Z3193,Z3193⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3262 u128 128),Z7402,(R u65 Z23 65)⟩,⟨Z997,(R (R Z4747 u12 12) u76 76),Z997,Z997⟩,⟨(R u102 Z1769 102),Z5608,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u49 Z2527 49),Z6634,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z218,Z3579,(R (R Z7565 u64 64) u128 128),Z218⟩,⟨(R u23 Z1172 23),(R (R Z4935 u12 12) u76 76),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R u102 Z1988 102),Z5986,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R u113 Z2718 113),Z6820,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z381,Z3842,(R (R Z7740 u64 64) u128 128),Z381⟩,⟨Z1348,(R (R Z5053 u12 12) u76 76),Z1348,Z1348⟩,⟨Z2178,Z6194,Z2178,Z2178⟩,⟨Z2867,(R (R Z7094 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4118 u12 12) u76 76),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1540 u22 22) u29 29),(R Z5218 u22 22),(R (R Z1540 u22 22) u29 29),(R (R Z1540 u22 22) u29 29)⟩,⟨(R u109 Z2324 109),(R (R Z6400 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u107 Z3037 107),(R Z7302 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3372,Z7448,(R u1 Z42 1)⟩,⟨(R u93 Z1076 93),(R Z4789 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u107 Z1828 107),Z5651,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2574,(R (R Z6688 u64 64) u128 128),Z2574,Z2574⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3635,(R (R Z7631 u64 64) u128 128),(R (R Z272 u22 22) u38 38)⟩,⟨Z1243,(R (R (R Z4959 u12 12) u22 22) u76 76),Z1243,Z1243⟩,⟨Z2032,(R Z6038 u16 16),Z2032,Z2032⟩,⟨Z2764,Z6857,Z2764,Z2764⟩⟩,⟨⟨Z398,Z3875,Z7784,Z398⟩,⟨(R u27 Z1382 27),(R (R Z5083 u78 78) u84 84),(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u43 Z2223 43),(R Z6248 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u49 Z2902 49),(R (R Z7157 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z764,(R Z4274 u84 84),Z764,Z764⟩,⟨(R u27 Z1578 27),Z5306,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u109 Z2361 109),Z6470,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3100 u128 128),(R (R (R Z7319 u16 16) u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3456,Z7489,(R u1 Z89 1)⟩,⟨Z1136,Z4864,Z1136,Z1136⟩,⟨Z1875,Z5781,Z1875,Z1875⟩,⟨Z2628,(R Z6732 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R u23 Z314 23),Z3719,(R (R Z7659 u64 64) u128 128),(R u23 Z314 23)⟩,⟨Z1309,(R (R Z5012 u12 12) u76 76),Z1309,Z1309⟩,⟨Z2068,(R (R Z6098 u64 64) u128 128),Z2068,Z2068⟩,⟨(R u23 Z2797 23),(R Z6918 u16 16),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨Z465,Z4012,Z7834,Z465⟩,⟨Z1452,(R Z5156 u78 78),Z1452,Z1452⟩,⟨Z2242,Z6304,Z2242,Z2242⟩,⟨Z2970,Z7191,Z2970,Z2970⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4468,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1627,(R Z5399 u84 84),Z1627,Z1627⟩,⟨Z2479,(R (R Z6530 u64 64) u128 128),Z2479,Z2479⟩,⟨(R u109 Z3145 109),(R Z7343 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3522,Z7528,(R Z162 u12 12)⟩,⟨(R u23 Z1153 23),(R (R (R Z4915 u12 12) u76 76) u78 78),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u109 (R u102 Z1924 102) 109),Z5868,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2666,Z6779,Z2666,Z2666⟩⟩,⟨⟨Z354,Z3799,(R (R Z7684 u64 64) u128 128),Z354⟩,⟨Z1325,(R (R Z5037 u12 12) u76 76),Z1325,Z1325⟩,⟨(R u102 Z2090 102),Z6140,(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨(R Z2839 u87 87),Z7022,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z512,(R (R Z4082 u12 12) u76 76),Z512,Z512⟩,⟨(R u93 Z1505 93),(R Z5188 u78 78),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u45 Z2300 45),Z6352,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2990,Z7255,Z2990,Z2990⟩⟩,⟨⟨(R Z931 u84 84),Z4700,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1668,(R Z5440 u22 22),Z1668,Z1668⟩,⟨(R u113 Z2508 113),(R (R Z6568 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3205 u128 128),(R (R (R Z7369 u16 16) u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3322,(R (R Z7410 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z1001,(R Z4751 u78 78),Z1001,Z1001⟩,⟨Z1773,Z5614,Z1773,Z1773⟩,⟨(R u49 Z2531 49),Z6654,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3602,(R (R Z7577 u64 64) u128 128),(R u65 Z232 65)⟩,⟨(R u23 Z1207 23),(R (R (R Z4942 u12 12) u76 76) u84 84),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u102 Z1993 102),Z6002,(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨(R u113 Z2726 113),Z6827,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z385,Z3854,Z7755,Z385⟩,⟨Z1353,(R (R Z5057 u78 78) u84 84),Z1353,Z1353⟩,⟨Z2201,Z6214,Z2201,Z2201⟩,⟨Z2873,Z7109,Z2873,Z2873⟩⟩,⟨⟨(R Z697 u16 16),(R Z4152 u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u93 Z1547 93),Z5244,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u109 Z2328 109),Z6424,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3067,(R Z7307 u16 16),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3378,Z7453,(R u65 Z62 65)⟩,⟨Z1123,(R Z4798 u84 84),Z1123,Z1123⟩,⟨Z1849,Z5758,Z1849,Z1849⟩,⟨(R u49 Z2579 49),Z6696,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3651,Z7643,(R u102 Z283 102)⟩,⟨(R (R Z1250 u84 84) u87 87),(R (R (R Z4963 u12 12) u22 22) u76 76),(R (R Z1250 u84 84) u87 87),(R (R Z1250 u84 84) u87 87)⟩,⟨Z2046,Z6054,Z2046,Z2046⟩,⟨(R u102 Z2772 102),Z6875,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z402,Z3881,(R (R Z7795 u64 64) u128 128),Z402⟩,⟨(R u27 Z1386 27),(R (R Z5087 u78 78) u84 84),(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u107 Z2228 107),(R Z6260 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2928 113),(R (R Z7169 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z775,(R Z4300 u84 84),Z775,Z775⟩,⟨Z1582,(R Z5347 u84 84),Z1582,Z1582⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6478,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3104 u128 128),(R (R (R Z7331 u16 16) u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3464,Z7503,(R u65 Z116 65)⟩,⟨Z1140,Z4895,Z1140,Z1140⟩,⟨Z1879,Z5785,Z1879,Z1879⟩,⟨Z2640,(R Z6764 u16 16),Z2640,Z2640⟩⟩,⟨⟨Z331,Z3759,(R (R Z7672 u64 64) u128 128),Z331⟩,⟨Z1313,(R (R Z5017 u12 12) u76 76),Z1313,Z1313⟩,⟨(R u102 Z2077 102),(R Z6108 u16 16),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2815,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨Z477,Z4048,(R (R Z7841 u64 64) u128 128),Z477⟩,⟨(R (R (R Z1463 u76 76) u84 84) u91 91),(R Z5173 u78 78),(R (R (R Z1463 u76 76) u84 84) u91 91),(R (R (R Z1463 u76 76) u84 84) u91 91)⟩,⟨(R u43 Z2247 43),Z6318,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2975,(R (R Z7201 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4576,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5408 u84 84),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R Z2485 u128 128),Z6538,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3158,(R (R (R Z7352 u16 16) u64 64) u128 128),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3547,(R (R Z7538 u64 64) u128 128),(R Z167 u12 12)⟩,⟨(R u23 Z1157 23),(R (R (R Z4919 u12 12) u76 76) u78 78),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u102 Z1972 102),Z5958,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R Z2677 u84 84),Z6788,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z360,Z3813,Z7695,Z360⟩,⟨Z1335,(R (R Z5041 u12 12) u76 76),Z1335,Z1335⟩,⟨Z2094,Z6160,Z2094,Z2094⟩,⟨Z2844,Z7045,Z2844,Z2844⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4098 u12 12) u76 76),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1510 93),(R Z5192 u78 78),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2310 45),Z6364,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2994,(R (R Z7264 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨(R u27 (R u23 Z941 23) 27),Z4720,(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,⟨(R Z1675 u128 128),(R Z5480 u22 22),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2512 113),Z6586,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3209,(R Z7385 u16 16),Z3209,Z3209⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3235 u64 64),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z990,(R (R (R Z4736 u12 12) u22 22) u76 76),Z990,Z990⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5496 u22 22),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2518 113),(R (R Z6600 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3559,Z7552,(R Z190 u84 84)⟩,⟨(R u23 Z1162 23),(R (R Z4927 u12 12) u76 76),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u102 Z1981 102),Z5970,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R u49 Z2682 49),Z6797,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z372,Z3826,(R (R Z7726 u64 64) u128 128),Z372⟩,⟨Z1341,(R (R Z5046 u12 12) u76 76),Z1341,Z1341⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6172 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2853,(R Z7062 u16 16),Z2853,Z2853⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4110 u12 12) u76 76),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u93 Z1517 93),(R Z5203 u84 84),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 Z2316 109),Z6382,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2999,(R (R Z7291 u64 64) u128 128),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3328,Z7429,(R u65 Z34 65)⟩,⟨Z1006,(R Z4766 u78 78),Z1006,Z1006⟩,⟨Z1784,Z5638,Z1784,Z1784⟩,⟨(R u113 Z2552 113),(R (R Z6670 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z247,Z3616,(R (R Z7611 u64 64) u128 128),Z247⟩,⟨Z1218,(R (R (R Z4948 u12 12) u76 76) u84 84),Z1218,Z1218⟩,⟨Z2017,Z6016,Z2017,Z2017⟩,⟨(R Z2756 u22 22),Z6846,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨Z390,Z3862,(R (R Z7768 u64 64) u128 128),Z390⟩,⟨Z1358,(R Z5071 u78 78),Z1358,Z1358⟩,⟨Z2206,(R (R Z6230 u64 64) u128 128),Z2206,Z2206⟩,⟨Z2885,(R (R Z7117 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R Z749 u16 16),(R Z4172 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1556,Z5275,Z1556,Z1556⟩,⟨(R u45 Z2335 45),Z6450,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3078 u64 64),(R Z7312 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3399,(R (R Z7467 u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z1128,Z4828,Z1128,Z1128⟩,⟨Z1859,Z5772,Z1859,Z1859⟩,⟨(R u113 Z2605 113),(R (R Z6708 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3684,Z7650,(R Z294 u78 78)⟩,⟨(R Z1279 u29 29),(R (R Z4984 u12 12) u76 76),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2055,Z6078,Z2055,Z2055⟩,⟨(R u102 Z2777 102),(R Z6885 u16 16),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u1 Z420 1),Z3886,(R (R Z7811 u64 64) u128 128),(R u1 Z420 1)⟩,⟨(R u27 Z1418 27),(R Z5126 u78 78),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u107 Z2234 107),(R Z6278 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2953,(R Z7176 u16 16),Z2953,Z2953⟩⟩,⟨⟨Z823,(R Z4350 u22 22),Z823,Z823⟩,⟨(R u93 Z1601 93),(R Z5375 u84 84),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6492 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u45 Z3117 45),(R Z7336 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3491,Z7509,(R u65 Z127 65)⟩,⟨Z1145,(R (R (R Z4904 u12 12) u76 76) u78 78),Z1145,Z1145⟩,⟨Z1885,Z5855,Z1885,Z1885⟩,⟨Z2650,(R Z6769 u16 16),Z2650,Z2650⟩⟩,⟨⟨(R Z347 u87 87),Z3764,(R (R Z7677 u64 64) u128 128),(R Z347 u87 87)⟩,⟨Z1318,(R (R Z5023 u12 12) u76 76),Z1318,Z1318⟩,⟨Z2083,Z6120,Z2083,Z2083⟩,⟨Z2827,Z6979,Z2827,Z2827⟩⟩,⟨⟨Z505,(R (R (R Z4060 u12 12) u76 76) u84 84),(R (R Z7848 u64 64) u128 128),Z505⟩,⟨(R u93 Z1495 93),(R Z5178 u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u107 Z2271 107),Z6330,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2983,(R (R Z7237 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R Z904 u22 22),Z4616,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1654,(R Z5413 u84 84),Z1654,Z1654⟩,⟨(R u49 Z2495 49),Z6552,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3181 u64 64),(R Z7358 u16 16),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3258 u128 128),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z994,(R (R Z4744 u12 12) u76 76),Z994,Z994⟩,⟨Z1755,(R Z5503 u22 22),Z1755,Z1755⟩,⟨(R u49 Z2524 49),(R (R Z6626 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z194,Z3574,(R (R Z7560 u64 64) u128 128),Z194⟩,⟨(R u23 Z1166 23),(R (R Z4932 u12 12) u76 76),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u102 Z1985 102),Z5980,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R u113 Z2712 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3831,Z7736,(R Z378 u16 16)⟩,⟨Z1345,(R (R Z5050 u12 12) u76 76),Z1345,Z1345⟩,⟨Z2155,Z6186,Z2155,Z2155⟩,⟨(R Z2864 u64 64),Z7083,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4115 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1532,(R Z5209 u22 22),Z1532,Z1532⟩,⟨(R u109 Z2321 109),Z6392,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u107 Z3028 107),(R Z7296 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3357,Z7442,(R u1 Z39 1)⟩,⟨Z1014,Z4782,Z1014,Z1014⟩,⟨(R u107 Z1818 107),Z5646,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2556 113),Z6680,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3620,(R (R Z7622 u64 64) u128 128),(R Z269 u38 38)⟩,⟨(R Z1227 u22 22),(R (R (R Z4953 u12 12) u22 22) u76 76),(R Z1227 u22 22),(R Z1227 u22 22)⟩,⟨Z2022,(R (R Z6026 u64 64) u128 128),Z2022,Z2022⟩,⟨(R (R Z2760 u22 22) u38 38),Z6850,(R (R Z2760 u22 22) u38 38),(R (R Z2760 u22 22) u38 38)⟩⟩,⟨⟨Z395,Z3868,Z7777,Z395⟩,⟨(R u27 Z1365 27),(R (R Z5079 u78 78) u84 84),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u43 Z2217 43),(R Z6240 u16 16),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z2890 u128 128),Z7146,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z755,(R Z4188 u78 78),Z755,Z755⟩,⟨(R Z1571 u78 78),Z5303,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6460,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3093,(R Z7316 u16 16),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3451,(R (R Z7482 u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z1133,Z4837,Z1133,Z1133⟩,⟨Z1866,Z5777,Z1866,Z1866⟩,⟨(R u113 Z2616 113),(R Z6715 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u23 Z308 23),Z3708,Z7655,(R u23 Z308 23)⟩,⟨(R Z1304 u91 91),(R (R Z4988 u12 12) u76 76),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2059,Z6090,Z2059,Z2059⟩,⟨Z2787,Z6898,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z446 65),(R Z3980 u78 78),(R (R Z7829 u64 64) u128 128),(R u65 Z446 65)⟩,⟨Z1426,(R Z5153 u78 78),Z1426,Z1426⟩,⟨(R u107 Z2239 107),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2962,(R Z7183 u16 16),Z2962,Z2962⟩⟩,⟨⟨(R Z827 u78 78),Z4448,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R (R Z1623 u87 87) u91 91),(R Z5380 u84 84),(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6514,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u109 Z3139 109),(R Z7340 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨Z141,Z3512,Z7522,Z141⟩,⟨(R u23 Z1150 23),(R (R (R Z4911 u12 12) u76 76) u78 78),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1889,Z5864,Z1889,Z1889⟩,⟨Z2660,(R Z6775 u16 16),Z2660,Z2660⟩⟩,⟨⟨(R Z351 u87 87),Z3774,(R (R Z7681 u64 64) u128 128),(R Z351 u87 87)⟩,⟨Z1322,(R (R Z5027 u12 12) u76 76),Z1322,Z1322⟩,⟨(R u102 Z2087 102),Z6132,(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨(R Z2836 u87 87),(R (R Z7008 u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z509 u76 76),(R (R (R Z4064 u12 12) u22 22) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1499 93),(R Z5185 u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2294 u76 76),Z6342,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2987,(R (R Z7247 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨Z926,Z4688,Z926,Z926⟩,⟨Z1662,(R Z5437 u22 22),Z1662,Z1662⟩,⟨(R u49 Z2505 49),Z6560,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3202,(R Z7362 u16 16),Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3263,Z7405,(R u65 Z24 65)⟩,⟨Z998,(R (R Z4748 u12 12) u76 76),Z998,Z998⟩,⟨(R u102 Z1770 102),Z5610,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u49 Z2528 49),Z6638,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3598,(R (R Z7566 u64 64) u128 128),(R u65 Z221 65)⟩,⟨(R u23 Z1173 23),(R (R Z4936 u12 12) u76 76),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u102 Z1990 102),Z5990,(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨(R u113 Z2719 113),Z6824,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z382,Z3843,(R (R Z7747 u64 64) u128 128),Z382⟩,⟨Z1349,(R (R Z5054 u12 12) u76 76),Z1349,Z1349⟩,⟨Z2195,Z6198,Z2195,Z2195⟩,⟨Z2869,Z7095,Z2869,Z2869⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4119 u12 12) u76 76),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1541 u22 22) u29 29),(R Z5219 u22 22),(R (R Z1541 u22 22) u29 29),(R (R Z1541 u22 22) u29 29)⟩,⟨(R u109 Z2325 109),Z6404,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3042 107),(R Z7303 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3373,Z7450,(R u1 Z43 1)⟩,⟨(R u93 Z1077 93),(R Z4792 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1833,Z5754,Z1833,Z1833⟩,⟨Z2575,Z6690,Z2575,Z2575⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3637,(R (R Z7632 u64 64) u128 128),(R (R Z273 u22 22) u38 38)⟩,⟨Z1247,(R (R (R Z4960 u12 12) u22 22) u76 76),Z1247,Z1247⟩,⟨Z2041,(R Z6040 u16 16),Z2041,Z2041⟩,⟨(R u102 Z2768 102),(R (R Z6862 u64 64) u128 128),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z399,Z3876,(R (R Z7786 u64 64) u128 128),Z399⟩,⟨(R u27 Z1383 27),(R (R Z5084 u78 78) u84 84),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u43 Z2224 43),(R Z6254 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u49 Z2908 49),Z7163,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z772,(R Z4276 u84 84),Z772,Z772⟩,⟨(R u27 Z1579 27),Z5310,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z6472,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨(R Z3101 u128 128),(R Z7320 u16 16),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3460,Z7492,(R u1 Z91 1)⟩,⟨Z1137,Z4866,Z1137,Z1137⟩,⟨Z1876,Z5782,Z1876,Z1876⟩,⟨Z2633,Z6736,Z2633,Z2633⟩⟩,⟨⟨(R u23 Z317 23),Z3724,Z7661,(R u23 Z317 23)⟩,⟨Z1310,(R (R Z5014 u12 12) u76 76),Z1310,Z1310⟩,⟨Z2069,(R (R Z6100 u64 64) u128 128),Z2069,Z2069⟩,⟨(R u23 Z2802 23),(R Z6920 u16 16),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨Z466,Z4016,(R (R Z7836 u64 64) u128 128),Z466⟩,⟨(R (R (R Z1460 u76 76) u84 84) u91 91),(R Z5162 u78 78),(R (R (R Z1460 u76 76) u84 84) u91 91),(R (R (R Z1460 u76 76) u84 84) u91 91)⟩,⟨(R u43 Z2243 43),Z6310,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2971,Z7192,Z2971,Z2971⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4568,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1630,(R Z5402 u84 84),Z1630,Z1630⟩,⟨(R Z2482 u128 128),(R (R Z6532 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7344 u16 16),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨Z164,Z3540,(R (R Z7530 u64 64) u128 128),Z164⟩,⟨(R u23 Z1154 23),(R (R (R Z4916 u12 12) u76 76) u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u109 (R u102 Z1925 102) 109),Z5872,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2671,Z6781,Z2671,Z2671⟩⟩,⟨⟨Z356,Z3800,(R (R Z7686 u64 64) u128 128),Z356⟩,⟨Z1326,(R (R Z5038 u12 12) u76 76),Z1326,Z1326⟩,⟨(R u102 Z2091 102),Z6148,(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨Z2840,(R (R Z7026 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),(R (R Z4084 u12 12) u76 76),(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R u93 Z1506 93),(R Z5189 u78 78),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 Z2301 45),Z6356,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2991,(R (R Z7256 u64 64) u128 128),Z2991,Z2991⟩⟩,⟨⟨(R Z932 u84 84),Z4704,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1672,(R Z5442 u22 22),Z1672,Z1672⟩,⟨(R u113 Z2509 113),Z6570,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3206 u128 128),(R (R (R Z7376 u16 16) u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3324,(R (R Z7422 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1002,(R (R Z4752 u78 78) u84 84),Z1002,Z1002⟩,⟨(R u102 Z1774 102),Z5615,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u49 Z2532 49),Z6658,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3603,(R (R Z7587 u64 64) u128 128),(R u65 Z233 65)⟩,⟨(R u23 Z1208 23),(R (R (R Z4943 u12 12) u76 76) u84 84),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u102 Z1994 102),Z6006,(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨Z2731,(R (R Z6828 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨Z386,Z3858,(R (R Z7758 u64 64) u128 128),Z386⟩,⟨Z1354,(R Z5063 u78 78),Z1354,Z1354⟩,⟨Z2202,Z6218,Z2202,Z2202⟩,⟨Z2876,Z7112,Z2876,Z2876⟩⟩,⟨⟨Z724,(R Z4156 u78 78),Z724,Z724⟩,⟨(R u93 Z1549 93),Z5245,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨Z2329,Z6432,Z2329,Z2329⟩,⟨(R Z3073 u64 64),(R Z7308 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3380,Z7456,(R u65 Z63 65)⟩,⟨Z1124,(R Z4800 u22 22),Z1124,Z1124⟩,⟨Z1850,Z5759,Z1850,Z1850⟩,⟨(R u49 Z2588 49),(R (R Z6698 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z285,Z3654,Z7644,Z285⟩,⟨(R Z1251 u87 87),(R (R (R Z4964 u12 12) u22 22) u76 76),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2047,Z6056,Z2047,Z2047⟩,⟨Z2773,(R (R Z6877 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨Z403,Z3882,(R (R Z7796 u64 64) u128 128),Z403⟩,⟨Z1413,(R (R Z5096 u22 22) u78 78),Z1413,Z1413⟩,⟨(R u107 Z2229 107),(R Z6264 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2934 113),(R (R Z7171 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z776,(R Z4307 u84 84),Z776,Z776⟩,⟨(R u27 (R u23 Z1589 23) 27),(R Z5348 u84 84),(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6482,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3105,(R Z7332 u16 16),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3465,Z7504,(R u65 Z117 65)⟩,⟨Z1141,Z4898,Z1141,Z1141⟩,⟨Z1880,Z5786,Z1880,Z1880⟩,⟨Z2645,(R Z6765 u16 16),Z2645,Z2645⟩⟩,⟨⟨Z333,Z3760,Z7673,Z333⟩,⟨Z1314,(R (R Z5018 u12 12) u76 76),Z1314,Z1314⟩,⟨(R u102 Z2078 102),Z6110,(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2816,(R (R Z6945 u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨Z478,(R (R (R Z4050 u12 12) u76 76) u78 78),(R (R Z7842 u64 64) u128 128),Z478⟩,⟨(R (R (R Z1464 u76 76) u84 84) u91 91),(R Z5174 u78 78),(R (R (R Z1464 u76 76) u84 84) u91 91),(R (R (R Z1464 u76 76) u84 84) u91 91)⟩,⟨(R u43 Z2248 43),Z6320,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2976,Z7203,Z2976,Z2976⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4584,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5409 u84 84),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R Z2486 u128 128),Z6540,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3176,(R Z7353 u16 16),Z3176,Z3176⟩⟩⟩,⟨⟨⟨Z174,Z3548,Z7540,Z174⟩,⟨(R u23 Z1158 23),(R (R (R Z4920 u12 12) u76 76) u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u102 Z1973 102),Z5960,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R Z2678 u84 84),Z6790,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z363,Z3814,(R (R Z7696 u64 64) u128 128),Z363⟩,⟨Z1336,(R (R Z5042 u12 12) u76 76),Z1336,Z1336⟩,⟨Z2095,Z6162,Z2095,Z2095⟩,⟨Z2846,(R (R Z7052 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4100 u12 12) u76 76),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1513 93),(R Z5195 u84 84),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u45 Z2311 45),Z6366,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2995,Z7270,Z2995,Z2995⟩⟩,⟨⟨(R (R (R Z983 u84 84) u87 87) u91 91),Z4732,(R (R (R Z983 u84 84) u87 87) u91 91),(R (R (R Z983 u84 84) u87 87) u91 91)⟩,⟨(R Z1676 u128 128),(R Z5490 u22 22),(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u113 Z2513 113),Z6588,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3210 u128 128),(R (R (R Z7387 u16 16) u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3236 u64 64),(R Z7392 u16 16),(R u1 Z12 1)⟩,⟨Z991,(R (R Z4738 u12 12) u76 76),Z991,Z991⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5499 u22 22),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2521 113),Z6614,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3560,Z7554,(R (R Z191 u76 76) u84 84)⟩,⟨(R u23 Z1163 23),(R (R Z4928 u12 12) u76 76),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u102 Z1982 102),Z5972,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R u49 Z2688 49),Z6801,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z374 u16 16),Z3828,(R (R Z7731 u64 64) u128 128),(R Z374 u16 16)⟩,⟨Z1342,(R (R Z5047 u12 12) u76 76),Z1342,Z1342⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6174,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2856,(R Z7063 u16 16),Z2856,Z2856⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4112 u12 12) u76 76),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u93 Z1518 93),(R Z5204 u84 84),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2317 109),Z6384,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u43 Z3005 43),(R (R Z7292 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3337,(R (R Z7433 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1007,(R Z4768 u84 84),Z1007,Z1007⟩,⟨(R u43 Z1789 43),Z5643,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2553 113),Z6674,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z249,Z3617,(R (R Z7617 u64 64) u128 128),Z249⟩,⟨Z1219,(R (R (R Z4949 u12 12) u76 76) u84 84),Z1219,Z1219⟩,⟨Z2018,Z6018,Z2018,Z2018⟩,⟨(R (R Z2757 u22 22) u38 38),(R (R Z6847 u64 64) u128 128),(R (R Z2757 u22 22) u38 38),(R (R Z2757 u22 22) u38 38)⟩⟩,⟨⟨Z391,Z3863,Z7771,Z391⟩,⟨Z1359,(R Z5072 u78 78),Z1359,Z1359⟩,⟨(R u43 Z2212 43),(R (R Z6232 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2887 u128 128),Z7128,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z750,(R Z4176 u78 78),Z750,Z750⟩,⟨Z1558,Z5276,Z1558,Z1558⟩,⟨(R u45 Z2336 45),Z6454,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3080,(R Z7313 u16 16),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3415,Z7474,(R u65 Z68 65)⟩,⟨Z1130,Z4834,Z1130,Z1130⟩,⟨Z1860,Z5773,Z1860,Z1860⟩,⟨(R u113 Z2612 113),(R (R Z6710 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z300,Z3686,(R (R Z7651 u64 64) u128 128),Z300⟩,⟨(R u93 Z1286 93),(R (R Z4985 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2056,Z6082,Z2056,Z2056⟩,⟨(R u102 Z2779 102),Z6889,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z3973 u12 12) u76 76),(R (R Z7816 u64 64) u128 128),(R u65 Z434 65)⟩,⟨(R u27 Z1420 27),(R Z5150 u78 78),(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u107 Z2235 107),(R Z6282 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2958,(R Z7177 u16 16),Z2958,Z2958⟩⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R Z4352 u22 22),(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨(R u93 Z1602 93),(R Z5377 u84 84),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨Z2435,Z6494,Z2435,Z2435⟩,⟨(R u45 Z3119 45),(R Z7337 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3493,Z7510,(R u65 Z128 65)⟩,⟨Z1146,(R (R (R (R Z4905 u12 12) u76 76) u78 78) u84 84),Z1146,Z1146⟩,⟨Z1886,Z5856,Z1886,Z1886⟩,⟨Z2651,(R Z6770 u16 16),Z2651,Z2651⟩⟩,⟨⟨Z348,Z3765,Z7678,Z348⟩,⟨Z1319,(R (R Z5024 u12 12) u76 76),Z1319,Z1319⟩,⟨Z2084,Z6124,Z2084,Z2084⟩,⟨Z2830,(R (R Z6981 u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R (R Z4061 u12 12) u22 22) u76 76),(R (R Z7850 u64 64) u128 128),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1496 93),(R Z5180 u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u107 Z2273 107),Z6332,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2984,Z7238,Z2984,Z2984⟩⟩,⟨⟨(R Z905 u22 22),Z4618,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1656,(R Z5414 u84 84),Z1656,Z1656⟩,⟨(R u49 Z2499 49),Z6554,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3182 u64 64),(R Z7359 u16 16),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3260 u128 128),Z7399,(R u65 Z21 65)⟩,⟨Z995,(R (R Z4745 u12 12) u76 76),Z995,Z995⟩,⟨(R Z1756 u38 38),(R Z5505 u22 22),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u49 Z2525 49),(R (R Z6628 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3575,Z7561,(R u1 Z195 1)⟩,⟨(R u23 Z1167 23),(R (R Z4933 u12 12) u76 76),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u102 Z1986 102),Z5982,(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨(R u113 Z2713 113),Z6806,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3833,Z7738,(R Z379 u16 16)⟩,⟨Z1346,(R (R Z5051 u12 12) u76 76),Z1346,Z1346⟩,⟨Z2175,Z6188,Z2175,Z2175⟩,⟨(R Z2865 u64 64),Z7086,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4116 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1535,(R Z5213 u22 22),Z1535,Z1535⟩,⟨(R u109 Z2322 109),Z6394,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3031 107),(R Z7297 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3359,(R (R Z7443 u64 64) u128 128),(R u1 Z40 1)⟩,⟨Z1042,Z4783,Z1042,Z1042⟩,⟨(R u107 Z1819 107),Z5647,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2557 113),Z6682,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3632,(R (R Z7626 u64 64) u128 128),(R (R Z270 u22 22) u38 38)⟩,⟨Z1241,(R (R (R Z4956 u12 12) u22 22) u76 76),Z1241,Z1241⟩,⟨Z2025,(R (R Z6028 u64 64) u128 128),Z2025,Z2025⟩,⟨Z2762,Z6851,Z2762,Z2762⟩⟩,⟨⟨Z396,Z3873,(R (R Z7781 u64 64) u128 128),Z396⟩,⟨(R u27 Z1371 27),(R (R Z5081 u78 78) u84 84),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u43 Z2221 43),(R Z6244 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R Z2891 u128 128),Z7149,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z756,(R Z4190 u84 84),Z756,Z756⟩,⟨Z1572,Z5304,Z1572,Z1572⟩,⟨(R u109 Z2358 109),Z6464,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3098,(R Z7317 u16 16),Z3098,Z3098⟩⟩⟩,⟨⟨⟨Z87,Z3452,(R (R Z7487 u64 64) u128 128),Z87⟩,⟨Z1134,Z4859,Z1134,Z1134⟩,⟨Z1873,Z5779,Z1873,Z1873⟩,⟨(R u113 Z2617 113),Z6719,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z309,Z3710,Z7657,Z309⟩,⟨Z1307,(R (R Z4989 u12 12) u76 76),Z1307,Z1307⟩,⟨Z2066,Z6092,Z2066,Z2066⟩,⟨Z2795,(R (R Z6916 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨Z455,Z3981,(R (R Z7831 u64 64) u128 128),Z455⟩,⟨Z1428,(R Z5154 u78 78),Z1428,Z1428⟩,⟨(R u107 Z2240 107),Z6294,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2965,(R Z7186 u16 16),Z2965,Z2965⟩⟩,⟨⟨(R Z828 u76 76),Z4458,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1625,(R Z5384 u84 84),Z1625,Z1625⟩,⟨(R (R Z2459 u16 16) u64 64),Z6518,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7341 u16 16),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨Z157,Z3517,Z7523,Z157⟩,⟨(R u23 Z1151 23),(R (R (R Z4912 u12 12) u76 76) u78 78),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1890,Z5866,Z1890,Z1890⟩,⟨Z2662,(R Z6777 u16 16),Z2662,Z2662⟩⟩,⟨⟨(R Z352 u87 87),Z3794,Z7682,(R Z352 u87 87)⟩,⟨Z1323,(R (R Z5028 u12 12) u76 76),Z1323,Z1323⟩,⟨(R u102 Z2088 102),Z6134,(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨(R Z2837 u87 87),Z7010,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4070 u12 12) u76 76),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1503 93),(R Z5186 u78 78),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2298 45),(R (R Z6346 u64 64) u128 128),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2988,Z7248,Z2988,Z2988⟩⟩,⟨⟨Z927,Z4692,Z927,Z927⟩,⟨Z1663,(R Z5438 u22 22),Z1663,Z1663⟩,⟨(R u113 Z2506 113),Z6562,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3203,(R Z7365 u16 16),Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3317,Z7406,(R u65 Z25 65)⟩,⟨Z999,(R (R Z4749 u12 12) u76 76),Z999,Z999⟩,⟨Z1771,Z5611,Z1771,Z1771⟩,⟨(R u49 Z2529 49),Z6640,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3599,Z7569,(R u65 Z226 65)⟩,⟨Z1201,(R (R (R (R Z4937 u12 12) u22 22) u76 76) u84 84),Z1201,Z1201⟩,⟨(R u102 Z1991 102),Z5992,(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨(R u113 Z2720 113),Z6825,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z383,Z3845,(R (R Z7753 u64 64) u128 128),Z383⟩,⟨Z1350,(R (R Z5055 u12 12) u76 76),Z1350,Z1350⟩,⟨Z2197,Z6202,Z2197,Z2197⟩,⟨Z2870,Z7098,Z2870,Z2870⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4120 u12 12) u76 76),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1544 u22 22) u29 29),(R Z5221 u22 22),(R (R Z1544 u22 22) u29 29),(R (R Z1544 u22 22) u29 29)⟩,⟨(R u109 Z2326 109),Z6412,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3047 u91 91),(R Z7305 u16 16),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3375,Z7451,(R u1 Z44 1)⟩,⟨(R Z1091 u87 87),(R Z4795 u84 84),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1837,Z5756,Z1837,Z1837⟩,⟨(R u49 Z2576 49),Z6692,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z276,Z3639,Z7633,Z276⟩,⟨(R (R Z1248 u84 84) u87 87),(R (R (R Z4961 u12 12) u22 22) u76 76),(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨Z2043,Z6046,Z2043,Z2043⟩,⟨(R u102 Z2770 102),Z6869,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z400,Z3878,(R (R Z7790 u64 64) u128 128),Z400⟩,⟨(R u27 Z1384 27),(R (R Z5085 u78 78) u84 84),(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u43 Z2225 43),(R Z6256 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2916,Z7164,Z2916,Z2916⟩⟩,⟨⟨Z773,(R Z4296 u84 84),Z773,Z773⟩,⟨(R u23 Z1580 23),Z5312,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6474,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3102,(R Z7324 u16 16),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3462,(R (R Z7500 u64 64) u128 128),(R u1 Z100 1)⟩,⟨Z1138,Z4891,Z1138,Z1138⟩,⟨Z1877,Z5783,Z1877,Z1877⟩,⟨Z2637,Z6740,Z2637,Z2637⟩⟩,⟨⟨(R u23 Z320 23),Z3756,Z7662,(R u23 Z320 23)⟩,⟨Z1311,(R (R Z5015 u12 12) u76 76),Z1311,Z1311⟩,⟨(R Z2072 u38 38),Z6102,(R Z2072 u38 38),(R Z2072 u38 38)⟩,⟨(R u23 Z2805 23),(R Z6926 u16 16),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨Z469,Z4032,Z7837,Z469⟩,⟨(R (R Z1461 u84 84) u91 91),(R Z5163 u78 78),(R (R Z1461 u84 84) u91 91),(R (R Z1461 u84 84) u91 91)⟩,⟨(R u43 Z2244 43),Z6312,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2972,Z7193,Z2972,Z2972⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4570,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1636,(R Z5404 u84 84),Z1636,Z1636⟩,⟨Z2483,Z6534,Z2483,Z2483⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7348 u16 16),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3543,Z7531,(R Z165 u12 12)⟩,⟨(R u23 Z1155 23),(R (R (R Z4917 u12 12) u76 76) u78 78),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u109 Z1930 109),Z5954,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2675,Z6783,Z2675,Z2675⟩⟩,⟨⟨Z357,Z3810,(R (R Z7687 u64 64) u128 128),Z357⟩,⟨Z1327,(R (R Z5039 u12 12) u76 76),Z1327,Z1327⟩,⟨Z2092,Z6152,Z2092,Z2092⟩,⟨Z2841,(R (R Z7030 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R Z4088 u12 12) u76 76),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u93 Z1507 93),(R Z5190 u78 78),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2306 45),Z6358,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2992,Z7262,Z2992,Z2992⟩⟩,⟨⟨(R Z933 u84 84),Z4706,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1673 u128 128),(R Z5477 u22 22),(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u113 Z2510 113),Z6574,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3207 u128 128),(R Z7378 u16 16),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3325,Z7424,(R u65 Z30 65)⟩,⟨Z1003,(R Z4758 u78 78),Z1003,Z1003⟩,⟨(R u102 Z1775 102),Z5616,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u113 Z2549 113),Z6660,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3613,(R (R Z7596 u64 64) u128 128),(R u65 Z237 65)⟩,⟨(R u23 Z1209 23),(R (R (R Z4945 u12 12) u76 76) u84 84),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u102 Z1995 102),Z6010,(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨Z2734,Z6839,Z2734,Z2734⟩⟩,⟨⟨Z387,Z3859,Z7759,Z387⟩,⟨Z1355,(R Z5068 u78 78),Z1355,Z1355⟩,⟨Z2203,Z6220,Z2203,Z2203⟩,⟨Z2878,Z7113,Z2878,Z2878⟩⟩,⟨⟨(R Z746 u16 16),(R Z4166 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1550 93),Z5246,(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u45 Z2330 45),Z6440,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3075 u64 64),(R Z7309 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3392,Z7459,(R u65 Z64 65)⟩,⟨Z1125,(R Z4806 u22 22),Z1125,Z1125⟩,⟨Z1853,Z5769,Z1853,Z1853⟩,⟨(R u113 Z2602 113),(R (R Z6700 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3656,Z7646,(R u102 Z286 102)⟩,⟨(R (R Z1252 u84 84) u87 87),(R (R (R Z4965 u12 12) u22 22) u76 76),(R (R Z1252 u84 84) u87 87),(R (R Z1252 u84 84) u87 87)⟩,⟨Z2048,Z6062,Z2048,Z2048⟩,⟨(R u102 Z2774 102),(R (R Z6880 u64 64) u128 128),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨Z405,Z3883,Z7803,Z405⟩,⟨(R u27 Z1414 27),(R (R Z5098 u22 22) u78 78),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u107 Z2230 107),(R Z6270 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2937 113),(R (R Z7172 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z811,(R Z4310 u84 84),Z811,Z811⟩,⟨(R u27 (R u23 Z1590 23) 27),(R Z5350 u84 84),(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6484,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u45 Z3108 45),(R Z7333 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3467,Z7506,(R u65 Z118 65)⟩,⟨Z1142,Z4899,Z1142,Z1142⟩,⟨Z1882,Z5808,Z1882,Z1882⟩,⟨Z2646,(R Z6766 u16 16),Z2646,Z2646⟩⟩,⟨⟨Z335,Z3761,Z7674,Z335⟩,⟨Z1315,(R (R Z5019 u12 12) u76 76),Z1315,Z1315⟩,⟨(R u102 Z2079 102),Z6112,(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨Z2818,Z6947,Z2818,Z2818⟩⟩,⟨⟨(R Z480 u12 12),(R (R (R Z4052 u12 12) u76 76) u78 78),Z7843,(R Z480 u12 12)⟩,⟨(R (R Z1465 u76 76) u84 84),(R Z5175 u78 78),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u43 Z2250 43),Z6324,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2978,Z7213,Z2978,Z2978⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4588,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5410 u84 84),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2490 49),Z6542,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3178,(R Z7354 u16 16),Z3178,Z3178⟩⟩⟩,⟨⟨⟨Z180,Z3551,Z7543,Z180⟩,⟨(R u23 Z1159 23),(R (R (R Z4921 u12 12) u76 76) u84 84),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u102 Z1975 102),Z5962,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2679 u84 84),(R (R Z6792 u64 64) u128 128),(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨Z365,Z3816,Z7703,Z365⟩,⟨Z1337,(R (R Z5043 u12 12) u76 76),Z1337,Z1337⟩,⟨Z2100,(R (R Z6166 u64 64) u128 128),Z2100,Z2100⟩,⟨Z2847,(R Z7054 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R (R Z4102 u12 12) u76 76),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R u93 Z1514 93),(R Z5198 u84 84),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 Z2313 109),Z6368,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2996,(R (R Z7271 u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨(R (R (R Z984 u84 84) u87 87) u91 91),(R (R (R Z4733 u12 12) u76 76) u78 78),(R (R (R Z984 u84 84) u87 87) u91 91),(R (R (R Z984 u84 84) u87 87) u91 91)⟩,⟨(R Z1677 u128 128),(R Z5491 u22 22),(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u113 Z2514 113),Z6590,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3211,(R Z7388 u16 16),Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3237,(R (R (R Z7394 u16 16) u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z992,(R (R Z4741 u12 12) u76 76),Z992,Z992⟩,⟨Z1731,(R Z5500 u22 22),Z1731,Z1731⟩,⟨Z2522,Z6618,Z2522,Z2522⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3561,(R (R Z7556 u64 64) u128 128),(R (R Z192 u76 76) u84 84)⟩,⟨(R u23 Z1164 23),(R (R Z4930 u12 12) u76 76),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u102 Z1983 102),Z5974,(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨(R u49 Z2694 49),Z6802,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3829,(R (R Z7732 u64 64) u128 128),(R Z375 u16 16)⟩,⟨Z1343,(R (R Z5048 u12 12) u76 76),Z1343,Z1343⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6176,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2859,(R Z7065 u16 16),Z2859,Z2859⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4113 u12 12) u76 76),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1519,(R Z5205 u84 84),Z1519,Z1519⟩,⟨(R u109 Z2319 109),Z6386,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u43 (R u27 Z3009 27) 43),(R Z7293 u16 16),(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3352,Z7434,(R u1 Z37 1)⟩,⟨Z1008,Z4771,Z1008,Z1008⟩,⟨Z1807,Z5644,Z1807,Z1807⟩,⟨(R u113 Z2554 113),Z6676,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z258,Z3618,Z7618,Z258⟩,⟨Z1220,(R (R (R Z4950 u12 12) u76 76) u84 84),Z1220,Z1220⟩,⟨Z2020,Z6020,Z2020,Z2020⟩,⟨(R (R Z2758 u22 22) u38 38),Z6848,(R (R Z2758 u22 22) u38 38),(R (R Z2758 u22 22) u38 38)⟩⟩,⟨⟨Z392,Z3864,(R (R Z7775 u64 64) u128 128),Z392⟩,⟨(R u27 Z1361 27),(R (R Z5075 u78 78) u84 84),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u43 Z2213 43),(R Z6236 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2888 u128 128),(R (R Z7136 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z752,(R Z4183 u78 78),Z752,Z752⟩,⟨Z1560,Z5298,Z1560,Z1560⟩,⟨(R u45 Z2339 45),Z6456,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3087,(R Z7314 u16 16),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3417,(R (R Z7478 u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1131,Z4835,Z1131,Z1131⟩,⟨Z1862,Z5774,Z1862,Z1862⟩,⟨(R u113 Z2613 113),(R (R Z6712 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u23 Z303 23),Z3688,Z7652,(R u23 Z303 23)⟩,⟨(R u93 Z1287 93),(R (R Z4986 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2057,Z6084,Z2057,Z2057⟩,⟨(R u102 Z2780 102),Z6893,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z3975 u12 12) u76 76),(R (R Z7822 u64 64) u128 128),(R u65 Z437 65)⟩,⟨(R u27 Z1422 27),(R Z5151 u78 78),(R u27 Z1422 27),(R u27 Z1422 27)⟩,⟨(R u107 Z2236 107),(R Z6284 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2959,(R Z7178 u16 16),Z2959,Z2959⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R Z4356 u22 22),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1608,(R Z5378 u84 84),Z1608,Z1608⟩,⟨(R Z2456 u64 64),Z6498,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u109 Z3134 109),(R Z7338 u16 16),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3495,(R (R Z7511 u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1147,(R (R (R (R Z4906 u12 12) u22 22) u76 76) u78 78),Z1147,Z1147⟩,⟨Z1887,Z5858,Z1887,Z1887⟩,⟨Z2652,(R Z6773 u16 16),Z2652,Z2652⟩⟩,⟨⟨(R Z349 u87 87),Z3769,Z7679,(R Z349 u87 87)⟩,⟨Z1320,(R (R Z5025 u12 12) u76 76),Z1320,Z1320⟩,⟨Z2085,Z6126,Z2085,Z2085⟩,⟨Z2834,(R (R Z6991 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R (R Z4062 u12 12) u22 22) u76 76),(R (R Z7852 u64 64) u128 128),(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 Z1497 93),(R Z5183 u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u107 Z2274 107),Z6338,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2985,Z7239,Z2985,Z2985⟩⟩,⟨⟨(R Z906 u22 22),Z4620,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1657,(R Z5415 u84 84),Z1657,Z1657⟩,⟨(R u49 Z2500 49),Z6556,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R Z3184 u64 64),(R Z7360 u16 16),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3261 u128 128),Z7401,(R u65 Z22 65)⟩,⟨Z996,(R (R Z4746 u12 12) u76 76),Z996,Z996⟩,⟨(R u102 Z1768 102),(R Z5507 u22 22),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u49 Z2526 49),Z6630,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3578,(R (R Z7563 u64 64) u128 128),(R u1 Z200 1)⟩,⟨(R u23 Z1168 23),(R (R Z4934 u12 12) u76 76),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u102 Z1987 102),Z5984,(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨(R u113 Z2714 113),Z6819,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z380,Z3837,Z7739,Z380⟩,⟨Z1347,(R (R Z5052 u12 12) u76 76),Z1347,Z1347⟩,⟨Z2176,Z6190,Z2176,Z2176⟩,⟨(R Z2866 u64 64),Z7091,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z688,(R (R Z4117 u12 12) u76 76),Z688,Z688⟩,⟨Z1538,(R Z5217 u22 22),Z1538,Z1538⟩,⟨(R u109 Z2323 109),(R (R Z6398 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3033 107),(R Z7298 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3363,Z7444,(R u1 Z41 1)⟩,⟨(R (R Z1067 u22 22) u29 29),(R Z4786 u84 84),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨(R u107 Z1827 107),Z5650,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2558 113),(R (R Z6686 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3633,(R (R Z7629 u64 64) u128 128),(R (R Z271 u22 22) u38 38)⟩,⟨Z1242,(R (R (R Z4957 u12 12) u22 22) u76 76),Z1242,Z1242⟩,⟨Z2028,Z6032,Z2028,Z2028⟩,⟨(R u102 Z2763 102),(R (R Z6855 u64 64) u128 128),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z397,Z3874,Z7782,Z397⟩,⟨(R u27 Z1381 27),(R (R Z5082 u78 78) u84 84),(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u43 Z2222 43),(R Z6246 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2892 u128 128),(R (R Z7151 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z758,Z4226,Z758,Z758⟩,⟨(R u27 (R u23 Z1577 23) 27),Z5305,(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6468,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨(R Z3099 u128 128),(R Z7318 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3454,(R (R Z7488 u64 64) u128 128),Z88⟩,⟨Z1135,Z4863,Z1135,Z1135⟩,⟨Z1874,Z5780,Z1874,Z1874⟩,⟨Z2626,Z6723,Z2626,Z2626⟩⟩,⟨⟨(R u23 Z310 23),Z3716,Z7658,(R u23 Z310 23)⟩,⟨Z1308,(R (R Z4990 u12 12) u76 76),Z1308,Z1308⟩,⟨Z2067,Z6094,Z2067,Z2067⟩,⟨(R u23 Z2796 23),(R Z6917 u16 16),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨Z459,Z3983,Z7833,Z459⟩,⟨Z1431,(R Z5155 u78 78),Z1431,Z1431⟩,⟨(R u107 Z2241 107),Z6296,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2968,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2968,Z2968⟩⟩,⟨⟨(R (R Z829 u76 76) u78 78),Z4464,(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1626,(R Z5387 u84 84),Z1626,Z1626⟩,⟨(R (R Z2460 u16 16) u64 64),Z6526,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u109 Z3143 109),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨Z160,Z3521,Z7526,Z160⟩,⟨(R u23 Z1152 23),(R (R (R Z4914 u12 12) u76 76) u78 78),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u109 (R u102 Z1918 102) 109),Z5867,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2665,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨Z353,Z3795,Z7683,Z353⟩,⟨Z1324,(R (R Z5036 u12 12) u76 76),Z1324,Z1324⟩,⟨(R u102 Z2089 102),Z6138,(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨(R Z2838 u87 87),(R (R Z7015 u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z4072 u12 12) u76 76),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u93 Z1504 93),(R Z5187 u78 78),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u45 Z2299 45),(R (R Z6348 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2989,Z7249,Z2989,Z2989⟩⟩,⟨⟨(R Z930 u84 84),Z4696,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1665,(R Z5439 u22 22),Z1665,Z1665⟩,⟨(R u113 Z2507 113),(R (R Z6566 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3204,(R Z7368 u16 16),Z3204,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3321,Z7408,(R u65 Z26 65)⟩,⟨Z1000,(R (R Z4750 u12 12) u76 76),Z1000,Z1000⟩,⟨Z1772,Z5612,Z1772,Z1772⟩,⟨(R u49 Z2530 49),Z6646,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3601,Z7573,(R u65 Z231 65)⟩,⟨(R u23 Z1206 23),(R (R (R Z4939 u12 12) u76 76) u84 84),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u102 Z1992 102),Z5994,(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨(R u113 Z2725 113),Z6826,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z384,Z3847,Z7754,Z384⟩,⟨Z1351,(R (R Z5056 u12 12) u76 76),Z1351,Z1351⟩,⟨Z2200,Z6206,Z2200,Z2200⟩,⟨Z2872,(R (R Z7106 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4127 u78 78) u84 84),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1546 93),Z5242,(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u109 Z2327 109),Z6420,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3052,(R (R (R Z7306 u16 16) u64 64) u128 128),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3376,(R (R Z7452 u64 64) u128 128),(R u1 Z45 1)⟩,⟨Z1122,(R Z4797 u84 84),Z1122,Z1122⟩,⟨Z1843,Z5757,Z1843,Z1843⟩,⟨(R u49 Z2578 49),Z6694,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3641,(R (R Z7642 u64 64) u128 128),(R u102 Z277 102)⟩,⟨(R (R Z1249 u84 84) u87 87),(R (R (R Z4962 u12 12) u22 22) u76 76),(R (R Z1249 u84 84) u87 87),(R (R Z1249 u84 84) u87 87)⟩,⟨Z2044,Z6048,Z2044,Z2044⟩,⟨Z2771,(R (R Z6873 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨Z401,Z3880,(R (R Z7793 u64 64) u128 128),Z401⟩,⟨(R u27 Z1385 27),(R (R Z5086 u78 78) u84 84),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u107 Z2226 107),(R Z6258 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2921 113),Z7167,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z774,(R Z4298 u84 84),Z774,Z774⟩,⟨(R u23 Z1581 23),(R Z5343 u84 84),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6476,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3103 u128 128),(R Z7327 u16 16),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3463,Z7502,(R u65 Z115 65)⟩,⟨Z1139,Z4894,Z1139,Z1139⟩,⟨Z1878,Z5784,Z1878,Z1878⟩,⟨Z2639,Z6742,Z2639,Z2639⟩⟩,⟨⟨Z328,Z3758,(R (R Z7666 u64 64) u128 128),Z328⟩,⟨Z1312,(R (R Z5016 u12 12) u76 76),Z1312,Z1312⟩,⟨(R u102 Z2076 102),(R Z6106 u16 16),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R u23 Z2807 23),(R Z6927 u16 16),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z476,Z4036,(R (R Z7839 u64 64) u128 128),Z476⟩,⟨(R (R Z1462 u76 76) u91 91),(R Z5164 u78 78),(R (R Z1462 u76 76) u91 91),(R (R Z1462 u76 76) u91 91)⟩,⟨(R u43 Z2245 43),Z6316,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2973,Z7200,Z2973,Z2973⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4572,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1646 u16 16),(R Z5405 u84 84),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R Z2484 u128 128),Z6536,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7351 u16 16),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3546,Z7534,(R Z166 u12 12)⟩,⟨(R u23 Z1156 23),(R (R (R Z4918 u12 12) u76 76) u78 78),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u102 Z1970 102),Z5956,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z2676 u84 84),Z6784,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨Z359,Z3811,Z7688,Z359⟩,⟨Z1334,(R (R Z5040 u12 12) u76 76),Z1334,Z1334⟩,⟨Z2093,Z6156,Z2093,Z2093⟩,⟨Z2843,(R (R Z7035 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R (R Z4096 u12 12) u76 76),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u93 Z1509 93),(R Z5191 u78 78),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 Z2309 45),Z6362,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2993,Z7263,Z2993,Z2993⟩⟩,⟨⟨Z934,Z4708,Z934,Z934⟩,⟨(R Z1674 u128 128),(R Z5478 u22 22),(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2511 113),Z6582,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3208 u128 128),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3326,Z7425,(R u65 Z31 65)⟩,⟨Z1004,(R Z4764 u78 78),Z1004,Z1004⟩,⟨(R u102 Z1776 102),Z5634,(R u102 Z1776 102),(R u102 Z1776 102)⟩,⟨(R u113 Z2550 113),Z6664,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3614,(R (R Z7604 u64 64) u128 128),(R u65 Z239 65)⟩,⟨(R u23 Z1210 23),(R (R (R Z4946 u12 12) u76 76) u84 84),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z1996,Z6012,Z1996,Z1996⟩,⟨Z2736,Z6843,Z2736,Z2736⟩⟩,⟨⟨Z388,Z3860,(R (R Z7762 u64 64) u128 128),Z388⟩,⟨Z1356,(R Z5069 u78 78),Z1356,Z1356⟩,⟨Z2204,Z6222,Z2204,Z2204⟩,⟨Z2879,Z7114,Z2879,Z2879⟩⟩,⟨⟨(R Z747 u16 16),(R Z4168 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1552 93),Z5272,(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u45 Z2332 45),(R (R Z6446 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3076,(R Z7310 u16 16),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3394,(R (R Z7460 u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1126,(R Z4809 u22 22),Z1126,Z1126⟩,⟨Z1856,Z5770,Z1856,Z1856⟩,⟨(R u113 Z2603 113),Z6702,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u102 Z289 102),Z3680,Z7647,(R u102 Z289 102)⟩,⟨(R Z1253 u84 84),(R (R Z4981 u12 12) u76 76),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2049,Z6064,Z2049,Z2049⟩,⟨Z2775,(R (R Z6882 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨Z406,Z3884,Z7805,Z406⟩,⟨(R u27 Z1415 27),(R (R Z5099 u22 22) u78 78),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u107 Z2232 107),(R Z6272 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2942,(R Z7173 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z812,(R Z4334 u22 22),Z812,Z812⟩,⟨(R u27 Z1591 27),(R Z5351 u84 84),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6486,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u45 Z3111 45),(R Z7334 u16 16),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3488,Z7507,(R u65 Z125 65)⟩,⟨Z1143,Z4901,Z1143,Z1143⟩,⟨Z1883,Z5844,Z1883,Z1883⟩,⟨Z2647,(R Z6767 u16 16),Z2647,Z2647⟩⟩,⟨⟨Z341,Z3762,Z7675,Z341⟩,⟨Z1316,(R (R Z5020 u12 12) u76 76),Z1316,Z1316⟩,⟨Z2080,Z6114,Z2080,Z2080⟩,⟨Z2819,Z6976,Z2819,Z2819⟩⟩,⟨⟨Z484,(R (R Z4054 u12 12) u76 76),(R (R Z7845 u64 64) u128 128),Z484⟩,⟨(R u93 Z1493 93),(R Z5176 u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u107 Z2269 107),Z6326,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2979,(R (R Z7214 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4600,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5411 u84 84),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2491 49),Z6546,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3179 u64 64),(R Z7356 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3553,(R (R Z7545 u64 64) u128 128),(R (R Z188 u76 76) u84 84)⟩,⟨(R u23 Z1160 23),(R (R (R Z4922 u12 12) u22 22) u76 76),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u102 Z1976 102),(R Z5966 u16 16),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R Z2680 u84 84),Z6794,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨Z366,Z3817,(R (R Z7704 u64 64) u128 128),Z366⟩,⟨Z1338,(R (R Z5044 u12 12) u76 76),Z1338,Z1338⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6168 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2850,(R Z7056 u16 16),Z2850,Z2850⟩⟩,⟨⟨Z618,(R (R Z4104 u12 12) u76 76),Z618,Z618⟩,⟨(R u93 Z1515 93),(R Z5199 u84 84),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 Z2314 109),Z6370,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2997,(R (R Z7282 u64 64) u128 128),Z2997,Z2997⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (R Z4734 u12 12) u76 76),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5493 u22 22),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2515 113),Z6594,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3232 u64 64),(R Z7389 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36461 ok36461)
