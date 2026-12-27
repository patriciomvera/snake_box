import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s32572 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211559) (lf 57349) (lf 57349)) (node (lf 1302559) (lf 98965710602256) (lf 1302559) (lf 1302559)) (node (lf 13893165191) (lf 8855392020763685584954) (lf 13893165191) (lf 13893165191)) (node (lf 7315726437) (lf 936849888300892216) (lf 7315726437) (lf 7315726437))) (node (node (lf 9740205143287027277830) (lf 3408225) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15637880997) (lf 7527109335172172431384) (lf 15637880997) (lf 15637880997)) (node (lf 8191291231262545068174) (lf 122606285078542) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1639371844329701452) (lf 1044936275868319800) (lf 1639371844329701452) (lf 1639371844329701452))) (node (node (lf 113809185431687) (lf 94568939978776) (lf 113809185431687) (lf 113809185431687)) (node (lf 3557187605) (lf 8855355976573503766558) (lf 3557187605) (lf 3557187605)) (node (lf 9003002018649834406084) (lf 134155384815724) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 134706483601589)) (node (node (lf 99516071190675) (lf 13690830915) (lf 99516071190675) (lf 99516071190675)) (node (lf 69823350956063) (lf 927840487338524724) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056403) (lf 936836692953399310) (lf 2056403) (lf 2056403)) (lf 9408965512754617893054))) (node (node (node (lf 1597579) (lf 3178809) (lf 1597579) (lf 1597579)) (node (lf 123705863954585) (lf 7527109330774125920272) (lf 123705863954585) (lf 123705863954585)) (node (lf 114912455598217) (lf 7822338327135587500096) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449944167) (lf 140753058922600) (lf 7449944167) (lf 7449944167))) (node (node (lf 7379382255801213173892) (lf 3244397) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129205167038635) (lf 918817894920978456) (lf 129205167038635) (lf 129205167038635)) (node (lf 62127843418185) (lf 14966587440) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194319) (lf 1153052362060709992) (lf 16175194319) (lf 16175194319))) (node (node (lf 26939175854089) (lf 10603487262) (lf 26939175854089) (lf 26939175854089)) (node (lf 99517816152213) (lf 12483657786) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827033) (lf 7674593206973476683784) (lf 1827033) (lf 1827033)) (lf 66528440393785)) (node (node (lf 1677910023) (lf 17046683683) (lf 1677910023) (lf 1677910023)) (node (lf 4362592305) (lf 139650460008506) (lf 4362592305) (lf 4362592305)) (node (lf 14832804045) (lf 87970862727188) (lf 14832804045) (lf 14832804045)) (lf 3252619))) (node (node (node (lf 13221568645) (lf 3293509) (lf 13221568645) (lf 13221568645)) (node (lf 352291) (lf 8855148807692109463576) (lf 352291) (lf 352291)) (node (lf 15772262603) (lf 1080973869785677896) (lf 15772262603) (lf 15772262603)) (node (lf 16577781927) (lf 1153055656032239652) (lf 16577781927) (lf 16577781927))) (node (node (lf 7453250302387237781643) (lf 3424633) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040419471) (lf 7527082316872943042590) (lf 16040419471) (lf 16040419471)) (node (lf 132506252353743) (lf 122606552743972) (lf 132506252353743) (lf 132506252353743)) (lf 62129722499121)) (node (node (lf 114909770817679) (lf 1144021518340046878) (lf 114909770817679) (lf 114909770817679)) (node (lf 66524816023577) (lf 1144030865128407124) (lf 66524816023577) (lf 66524816023577)) (node (lf 5973385241) (lf 9002947931467330224136) (lf 5973385241) (lf 5973385241)) (lf 2089211)) (node (node (lf 10330573028832560971784) (lf 1080969474624847936) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 614467) (lf 116561923440716) (lf 614467) (lf 614467)) (node (lf 1585320401457315920) (lf 8560226080294565445652) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3408145))) (node (node (node (lf 13355786375) (lf 3440975) (lf 13355786375) (lf 13355786375)) (node (lf 99517413499013) (lf 7379508360984463310872) (lf 99517413499013) (lf 99517413499013)) (node (lf 990906280989769924) (lf 936823495659749384) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7449976939) (lf 140750239547440) (lf 7449976939) (lf 7449976939))) (node (node (lf 7527046280383705464964) (lf 3539327) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11289668610479358230546) (lf 7084387480700872769566) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 8855446076609906966672) (lf 14966161456) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 7852679219)) (node (node (lf 10403094675) (lf 1008913530995081268) (lf 10403094675) (lf 10403094675)) (node (lf 105015911276715) (lf 8855274923874838855732) (lf 105015911276715) (lf 105015911276715)) (node (lf 680011) (lf 7674584201973245181964) (lf 680011) (lf 680011)) (lf 17181868252)) (node (node (lf 7969822190145161576584) (lf 1144046259834699888) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 125908377247941) (lf 139653010145376) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892581) (lf 97867272699952) (lf 1892581) (lf 1892581)) (lf 3440925)))) (node (node (node (node (lf 155659) (lf 3195179) (lf 155659) (lf 155659)) (node (lf 10551960982613777399822) (lf 8855247882485865283600) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 40136939708425) (lf 9371954898024021098554) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852630117) (lf 1071961175657136190) (lf 7852630117) (lf 7852630117))) (node (node (lf 110510650499207) (lf 3514795) (lf 110510650499207) (lf 110510650499207)) (node (lf 127555698213028) (lf 8855274908481676066840) (lf 127555698213028) (lf 127555698213028)) (node (lf 1712209) (lf 1004417075643023374) (lf 1712209) (lf 1712209)) (node (lf 69826572574799) (lf 1153052358839484472) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10671480971) (lf 13087473688) (lf 10671480971) (lf 10671480971)) (node (lf 3825639445) (lf 9371873817837565493278) (lf 3825639445) (lf 3825639445)) (node (lf 9003002017000365523092) (lf 7674476113383164837896) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 134705544077493)) (node (node (lf 117108257235077) (lf 14228676692) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115691405471) (lf 1008905280631341108) (lf 106115691405471) (lf 106115691405471)) (node (lf 2056347) (lf 140748226936846) (lf 2056347) (lf 2056347)) (lf 141304358904001))) (node (node (node (lf 1089541) (lf 3195197) (lf 1089541) (lf 1089541)) (node (lf 106113677861009) (lf 7600923328666862616592) (lf 106113677861009) (lf 106113677861009)) (node (lf 8560262142083443769540) (lf 7822347334334842257472) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7986864231) (lf 140753461575790) (lf 7986864231) (lf 7986864231))) (node (node (lf 5033271307) (lf 3260783) (lf 5033271307) (lf 5033271307)) (node (lf 8633913990596238000266) (lf 1008889887468552216) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62127843418129) (lf 116011631378500) (lf 62127843418129) (lf 62127843418129)) (lf 16040911055)) (node (node (lf 44531361882121) (lf 837756396002107422) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702591025317) (lf 13825835086) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728663) (lf 7674647250169005228040) (lf 1728663) (lf 1728663)) (lf 13872496543863466164280)) (node (node (lf 10671562903) (lf 927843788759089210) (lf 10671562903) (lf 10671562903)) (node (lf 106115691389089) (lf 116561118134336) (lf 106115691389089) (lf 106115691389089)) (node (lf 778319) (lf 1098966279941685268) (lf 778319) (lf 778319)) (lf 3449251))) (node (node (node (lf 11074183301) (lf 3408201) (lf 11074183301) (lf 11074183301)) (node (lf 1400995) (lf 11543969816) (lf 1400995) (lf 1400995)) (node (lf 8634004080183119200394) (lf 1008922872817385556) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66528037642343) (lf 936842186350526506) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1140957189) (lf 3539321) (lf 1140957189) (lf 1140957189)) (node (lf 16040583311) (lf 810734802398773278) (lf 16040583311) (lf 16040583311)) (node (lf 132505178579145) (lf 122606553235492) (lf 132505178579145) (lf 132505178579145)) (lf 13577312605488242360368)) (node (node (lf 114909770817673) (lf 1409091) (lf 114909770817673) (lf 114909770817673)) (node (lf 106115288703129) (lf 109963242962996) (lf 106115288703129) (lf 106115288703129)) (node (lf 8120901705) (lf 7674485122781442850828) (lf 8120901705) (lf 8120901705)) (lf 17114816755)) (node (node (lf 101715631349911) (lf 918844288233209928) (lf 101715631349911) (lf 101715631349911)) (node (lf 1613893) (lf 139651667968076) (lf 1613893) (lf 1613893)) (node (lf 141302345375905) (lf 90170691289124) (lf 141302345375905) (lf 141302345375905)) (lf 3358995))) (node (node (node (lf 11208417415) (lf 3391829) (lf 11208417415) (lf 11208417415)) (node (lf 161635054706722) (lf 9371756720948718764056) (lf 161635054706722) (lf 161635054706722)) (node (lf 990906280989720716) (lf 1004384090159480844) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 7449960491) (lf 140751447654448) (lf 7449960491) (lf 7449960491))) (node (node (lf 1171471) (lf 9663963152) (lf 1171471) (lf 1171471)) (node (lf 133603213615283) (lf 8264979101420431556638) (lf 133603213615283) (lf 133603213615283)) (node (lf 679955) (lf 1004417078461595704) (lf 679955) (lf 679955)) (lf 16846348531)) (node (node (lf 12013756563) (lf 1144013269854871604) (lf 12013756563) (lf 12013756563)) (node (lf 1126004372998078618) (lf 7600923348458071916596) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 614427) (lf 140746883989516) (lf 614427) (lf 614427)) (lf 14093884496544902398014)) (node (node (lf 221203) (lf 6862873421732043227152) (lf 221203) (lf 221203)) (node (lf 8412634141899923931268) (lf 7379562422871689527354) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876131) (lf 114359947362352) (lf 1876131) (lf 1876131)) (lf 3408159)))) (node (node (node (node (lf 1204357) (lf 3178801) (lf 1204357) (lf 1204357)) (node (lf 105014166282395) (lf 109960827043856) (lf 105014166282395) (lf 105014166282395)) (node (lf 99135754527527676485877828) (lf 7527172407557188288576) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 6778560549) (lf 1044949473497514064) (lf 6778560549) (lf 6778560549))) (node (node (lf 84122371432581) (lf 3228003) (lf 84122371432581) (lf 84122371432581)) (node (lf 58827831861259) (lf 7600923333064909127704) (lf 58827831861259) (lf 58827831861259)) (node (lf 44535523155985) (lf 140752454795278) (lf 44535523155985) (lf 44535523155985)) (node (lf 13503521126143666995278) (lf 1153035866970128452) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 113810124955783) (lf 918841536568459288) (lf 113810124955783) (lf 113810124955783)) (node (lf 64325255864341) (lf 9371900839435329765406) (lf 64325255864341) (lf 64325255864341)) (node (lf 680007) (lf 7674512142180183867400) (lf 680007) (lf 680007)) (lf 8523817079)) (node (node (lf 954846693886673028) (lf 15033983072) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 140200686117023) (lf 105565599039546) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510321741) (lf 936826793187737614) (lf 6510321741) (lf 6510321741)) (lf 17248821441))) (node (node (node (lf 1409392645) (lf 3375425) (lf 1409392645) (lf 1409392645)) (node (lf 864779649745617040) (lf 86871619387416) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 8560262142083443769480) (lf 8265096213702441074752) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 6912794663) (lf 1153014974101405732) (lf 6912794663) (lf 6912794663))) (node (node (lf 10403029131) (lf 3457393) (lf 10403029131) (lf 10403029131)) (node (lf 11611226252) (lf 837764099294576670) (lf 11611226252) (lf 11611226252)) (node (lf 62128917192721) (lf 127558315409512) (lf 62128917192721) (lf 62128917192721)) (lf 62129856946281)) (node (node (lf 10035389090457605750796) (lf 918821190502735902) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1098979476296319140) (lf 1409144) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 2023623) (lf 8560145008904202862600) (lf 2023623) (lf 2023623)) (lf 13872496542763149099064)) (node (node (lf 1253401) (lf 900825483422728227) (lf 1253401) (lf 1253401)) (node (lf 106115624272032) (lf 139650862661696) (lf 106115624272032) (lf 106115624272032)) (node (lf 1827023) (lf 9002749779680795328532) (lf 1827023) (lf 1827023)) (lf 3211529))) (node (node (node (lf 1105927) (lf 3244363) (lf 1105927) (lf 1105927)) (node (lf 1315106069256880132) (lf 927836091439497240) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 59928820162629) (lf 17181696083) (lf 59928820162629) (lf 59928820162629)) (node (lf 13282196226605860044900) (lf 855781789896425520) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 112709673787531) (lf 3277179) (lf 112709673787531) (lf 112709673787531)) (node (lf 130854635782286) (lf 109961766567966) (lf 130854635782286) (lf 130854635782286)) (node (lf 132505178579089) (lf 122606686961702) (lf 132505178579089) (lf 132505178579089)) (lf 141303419314385)) (node (node (lf 936836693155233932) (lf 139649520484387) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1531963) (lf 123157382692916) (lf 1531963) (lf 1531963)) (node (lf 14564368585) (lf 765699906978791436) (lf 14564368585) (lf 14564368585)) (lf 16846250171)) (node (node (lf 101715094446217) (lf 1144026463994478627) (lf 101715094446217) (lf 101715094446217)) (node (lf 46734143692805) (lf 13825409102) (lf 46734143692805) (lf 46734143692805)) (node (lf 9445746397716005126304) (lf 936838893184614436) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3375385))) (node (node (node (lf 40133852209159) (lf 3359063) (lf 40133852209159) (lf 40133852209159)) (node (lf 1892519) (lf 113259898847256) (lf 1892519) (lf 1892519)) (node (lf 100949364644900102929465414) (lf 122604942131212) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846250155) (lf 130849266565168) (lf 16846250155) (lf 16846250155))) (node (node (lf 43432789794827) (lf 878307490117713936) (lf 43432789794827) (lf 43432789794827)) (node (lf 1089970077883973778) (lf 7527136360068471586846) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1728659) (lf 140752455188542) (lf 1728659) (lf 1728659)) (lf 2007157)) (node (node (lf 5704425491) (lf 12482797626) (lf 5704425491) (lf 5704425491)) (node (lf 4362559541) (lf 9371810779537410097204) (lf 4362559541) (lf 4362559541)) (node (lf 1810643) (lf 7674728317161321299980) (lf 1810643) (lf 1810643)) (lf 141304358985975)) (node (node (lf 10671579283) (lf 9371630615761105649680) (lf 10671579283) (lf 10671579283)) (node (lf 5302198343) (lf 8265006138411358617658) (lf 5302198343) (lf 5302198343)) (node (lf 1892515) (lf 134151156957232) (lf 1892515) (lf 1892515)) (lf 3522847)))) (node (node (node (node (lf 1204359) (lf 3162419) (lf 1204359) (lf 1204359)) (node (lf 8191210140627843072142) (lf 123154966773776) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 114912455614661) (lf 8855337980866691924032) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547845) (lf 140751448309840) (lf 16443547845) (lf 16443547845))) (node (node (lf 10268844169) (lf 3211625) (lf 10268844169) (lf 10268844169)) (node (lf 12550774955) (lf 7822320290746845429784) (lf 12550774955) (lf 12550774955)) (node (lf 62128917192783) (lf 122605479493652) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203907735783) (lf 9003056057440805912656) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1187857) (lf 1144003925751349272) (lf 1187857) (lf 1187857)) (node (lf 64324987297813) (lf 837768498280611892) (lf 64324987297813) (lf 64324987297813)) (node (lf 581655) (lf 936836692550746120) (lf 581655) (lf 581655)) (lf 17114783987)) (node (node (lf 954862087250813060) (lf 16107724912) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 17114325151) (lf 116560715481146) (lf 17114325151) (lf 17114325151)) (node (lf 761933) (lf 8560226076996030562318) (lf 761933) (lf 761933)) (lf 3187075))) (node (node (node (lf 4630814725) (lf 3522881) (lf 4630814725) (lf 4630814725)) (node (lf 8265006124671624741008) (lf 7526983234382605828120) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 5167996939) (lf 9371954901322555981888) (lf 5167996939) (lf 5167996939)) (node (lf 15638257831) (lf 9002812838871671652388) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476787339) (lf 3211639) (lf 11476787339) (lf 11476787339)) (node (lf 11476983951) (lf 98966650126366) (lf 11476983951) (lf 11476983951)) (node (lf 114912858316945) (lf 17181179987) (lf 114912858316945) (lf 114912858316945)) (lf 62129856913457)) (node (node (lf 88520417992845) (lf 1008913529518686238) (lf 88520417992845) (lf 88520417992845)) (node (lf 1515577) (lf 1144019870012129344) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 7674728314962298044424) (lf 1777753) (lf 1777753)) (lf 8523833403)) (node (node (lf 10330573011789929414664) (lf 954868685058244672) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 140750441873568) (lf 131954818023496) (lf 140750441873568) (lf 140750441873568)) (node (lf 12986944728738600517712) (lf 9002812830075578630164) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162383))) (node (node (node (lf 2617368583) (lf 3391821) (lf 2617368583) (lf 2617368583)) (node (lf 11611185285) (lf 94568201519128) (lf 11611185285) (lf 11611185285)) (node (lf 100344237589254090412032012) (lf 1004396184519131144) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175145189) (lf 1071957873766367280) (lf 16175145189) (lf 16175145189))) (node (node (lf 112711552868493) (lf 3408255) (lf 112711552868493) (lf 112711552868493)) (node (lf 167133284139057) (lf 123155906297886) (lf 167133284139057) (lf 167133284139057)) (node (lf 132506252353681) (lf 1071979318270083114) (lf 132506252353681) (lf 132506252353681)) (lf 1153054011731804368)) (node (node (lf 3422724115) (lf 12080144436) (lf 3422724115) (lf 3422724115)) (node (lf 3959840811) (lf 7379535397975390371892) (lf 3959840811) (lf 3959840811)) (node (lf 14564270233) (lf 882793497290637324) (lf 14564270233) (lf 14564270233)) (lf 17181917428)) (node (node (lf 6789122479188201341064) (lf 1080980471888609364) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 97926681115943859833552900) (lf 14228062292) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876647) (lf 936839992696242214) (lf 876647) (lf 876647)) (lf 3490073))) (node (node (node (lf 40133852274697) (lf 3391835) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416508041) (lf 10201530392) (lf 12416508041) (lf 12416508041)) (node (lf 100949364644899552838074382) (lf 1044957718492545036) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129722662989) (lf 1153022671622438962) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 9731956875) (lf 1080971122617221136) (lf 9731956875) (lf 9731956875)) (node (lf 3825639475) (lf 9371810767442782191646) (lf 3825639475) (lf 3825639475)) (node (lf 102762089264516544363790356) (lf 140751650029648) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 13724918087124272316468)) (node (node (lf 46732801155093) (lf 13087801408) (lf 46732801155093) (lf 46732801155093)) (node (lf 173727132631092) (lf 900818889574252596) (lf 173727132631092) (lf 173727132631092)) (node (lf 1827019) (lf 1153049057351761932) (lf 1827019) (lf 1827019)) (lf 9445881521099734106334)) (node (node (lf 12550627467) (lf 11543904272) (lf 12550627467) (lf 12550627467)) (node (lf 13893181639) (lf 9371864826031473524794) (lf 13893181639) (lf 13893181639)) (node (lf 1990851) (lf 1071954578587369522) (lf 1990851) (lf 1990851)) (lf 3260709))))) (node (node (node (node (node (lf 90119) (lf 3227943) (lf 90119) (lf 90119)) (node (lf 34636696838159) (lf 6862999522521609830416) (lf 34636696838159) (lf 34636696838159)) (node (lf 15503777927) (lf 954865383637680186) (lf 15503777927) (lf 15503777927)) (node (lf 7852597349) (lf 140749837697080) (lf 7852597349) (lf 7852597349))) (node (node (lf 9740205143287027277828) (lf 3440993) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 15637717129) (lf 7600896311467144855576) (lf 15637717129) (lf 15637717129)) (node (lf 8781650092566125297806) (lf 1004392886386851854) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1957999) (lf 8781695115361749106744) (lf 1957999) (lf 1957999))) (node (node (lf 10671497359) (lf 107213927677976) (lf 10671497359) (lf 10671497359)) (node (lf 7852171315) (lf 918821193455861790) (lf 7852171315) (lf 7852171315)) (node (lf 8117540287063797563540) (lf 17181696108) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16443547861)) (node (node (lf 117108257235091) (lf 13691805772) (lf 117108257235091) (lf 117108257235091)) (node (lf 69823216705567) (lf 8265096207105371308084) (lf 69823216705567) (lf 69823216705567)) (node (lf 1728667) (lf 1044923084010487822) (lf 1728667) (lf 1728667)) (lf 17249067249))) (node (node (node (lf 1335443) (lf 3211577) (lf 1335443) (lf 1335443)) (node (lf 106113677910161) (lf 7600896307069098344464) (lf 106113677910161) (lf 106113677910161)) (node (lf 128107668906181) (lf 8265060184905422045248) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986815079) (lf 130852622024812) (lf 7986815079) (lf 7986815079))) (node (node (lf 1138699) (lf 3342701) (lf 1138699) (lf 1138699)) (node (lf 129204227498123) (lf 8265096191712208519192) (lf 129204227498123) (lf 129204227498123)) (node (lf 44535388905489) (lf 97867272970290) (lf 44535388905489) (lf 44535388905489)) (node (lf 17114718443) (lf 1153055660595642472) (lf 17114718443) (lf 17114718443))) (node (node (lf 44531361898505) (lf 10940039198) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702322573477) (lf 12886310976) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777863) (lf 7674611221371986198536) (lf 1777863) (lf 1777863)) (lf 66528440295481)) (node (node (lf 2080563219) (lf 17046986878) (lf 2080563219) (lf 2080563219)) (node (lf 35738356228145) (lf 109964048269376) (lf 35738356228145) (lf 35738356228145)) (node (lf 1810645) (lf 882793497827508244) (lf 1810645) (lf 1810645)) (lf 3293443))) (node (node (node (lf 10000375941) (lf 3342661) (lf 10000375941) (lf 10000375941)) (node (lf 417827) (lf 711652312061558808) (lf 417827) (lf 417827)) (node (lf 13758980235) (lf 1080976068808933452) (lf 13758980235) (lf 13758980235)) (node (lf 15503777959) (lf 140748628820006) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 12819161231) (lf 7600869293167915466782) (lf 12819161231) (lf 12819161231)) (node (lf 123709085573265) (lf 1004407181514620964) (lf 123709085573265) (lf 123709085573265)) (lf 62129454063665)) (node (node (lf 88520417976457) (lf 98967590559796) (lf 88520417976457) (lf 88520417976457)) (node (lf 1405158271937314840) (lf 1144037462198173792) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 6510288969) (lf 1153035862943596552) (lf 6510288969) (lf 6510288969)) (lf 2056435)) (node (node (lf 88520954929301) (lf 1080971125838446656) (lf 88520954929301) (lf 88520954929301)) (node (lf 1614019) (lf 123158993305676) (lf 1614019) (lf 1614019)) (node (lf 123709890896033) (lf 1153035863748902932) (lf 123709890896033) (lf 123709890896033)) (lf 3440913))) (node (node (node (lf 10134610055) (lf 3457359) (lf 10134610055) (lf 10134610055)) (node (lf 125906229502117) (lf 7600869289869380583448) (lf 125906229502117) (lf 125906229502117)) (node (lf 8117504253868195217548) (lf 122604674187272) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315742795) (lf 1044949469739221040) (lf 7315742795) (lf 7315742795))) (node (node (lf 918828891648401546) (lf 878285499884830736) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11289920815357093109794) (lf 7379535385880762466334) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 8855446076609906933904) (lf 130856849883184) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 7986896947)) (node (node (lf 12013707411) (lf 1080962874132160564) (lf 12013707411) (lf 12013707411)) (node (lf 102816351084699) (lf 837768494790950964) (lf 102816351084699) (lf 102816351084699)) (node (lf 1007699) (lf 1153014972490792972) (lf 1007699) (lf 1007699)) (lf 2089087)) (node (node (lf 7969822190145161560200) (lf 774702708455309328) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 117111747289221) (lf 16107110512) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925349) (lf 101165807632432) (lf 1925349) (lf 1925349)) (lf 3473693)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244331) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10551960982613777367054) (lf 9371756716550672252944) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 57729259986953) (lf 1080966173204283450) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693605) (lf 936856485370658884) (lf 7315693605) (lf 7315693605))) (node (node (lf 10268778631) (lf 3539297) (lf 10268778631) (lf 10268778631)) (node (lf 127554490237064) (lf 9371783742546483036184) (lf 127554490237064) (lf 127554490237064)) (node (lf 44535523156041) (lf 1044957718626762766) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826438324303) (lf 7674728344649111994430) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 113810124955787) (lf 878304192119652376) (lf 113810124955787) (lf 113810124955787)) (node (lf 7852204085) (lf 8265096195010743402526) (lf 7852204085) (lf 7852204085)) (node (lf 729159) (lf 1152998479547695112) (lf 729159) (lf 729159)) (lf 1103514964915290292)) (node (node (lf 117110136316053) (lf 15033172003) (lf 117110136316053) (lf 117110136316053)) (node (lf 140200686117051) (lf 1080962874669400116) (lf 140200686117051) (lf 140200686117051)) (node (lf 9224371956932425629850) (lf 7674584203072756809742) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304358772929))) (node (node (node (lf 872488965) (lf 3244349) (lf 872488965) (lf 872488965)) (node (lf 123705863905425) (lf 8855301925681393827856) (lf 123705863905425) (lf 123705863905425)) (node (lf 7969930299079227113608) (lf 8265069192104676802624) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449927751) (lf 140753864228980) (lf 7449927751) (lf 7449927751))) (node (node (lf 1812062219) (lf 3285391) (lf 1812062219) (lf 1812062219)) (node (lf 95119232770189) (lf 1143997876692516888) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192777) (lf 122608701145156) (lf 62128917192777) (lf 62128917192777)) (lf 17114718415)) (node (node (lf 44533509398541) (lf 878304192522305566) (lf 44533509398541) (lf 44533509398541)) (node (lf 134702591025301) (lf 14228488276) (lf 134702591025301) (lf 134702591025301)) (node (lf 1827015) (lf 7674674271766769500168) (lf 1827015) (lf 1827015)) (lf 13872496543863466033208)) (node (node (lf 10268893319) (lf 1008913531397734458) (lf 10268893319) (lf 10268893319)) (node (lf 141300197744825) (lf 123158187999296) (lf 141300197744825) (lf 141300197744825)) (node (lf 1040479) (lf 140748226986004) (lf 1040479) (lf 1040479)) (lf 3547567))) (node (node (node (lf 13221666949) (lf 3424585) (lf 13221666949) (lf 13221666949)) (node (lf 1466531) (lf 837764098891923480) (lf 1466531) (lf 1466531)) (node (lf 1679437) (lf 9372026969911710318676) (lf 1679437) (lf 1679437)) (node (lf 66527500755017) (lf 140748897255466) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5167521805) (lf 3187075) (lf 5167521805) (lf 5167521805)) (node (lf 104465014505614) (lf 9371756724247253647390) (lf 104465014505614) (lf 104465014505614)) (node (lf 114912724066449) (lf 1071979317867429924) (lf 114912724066449) (lf 114912724066449)) (lf 13577312604388730732592)) (node (node (lf 720655664502898824) (lf 1597612) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12416622745) (lf 112162266251316) (lf 12416622745) (lf 12416622745)) (node (lf 5973286937) (lf 1152999579327774732) (lf 5973286937) (lf 5973286937)) (lf 17114816747)) (node (node (lf 88520954912905) (lf 954873085252239432) (lf 88520954912905) (lf 88520954912905)) (node (lf 46734412161093) (lf 116562057658446) (lf 46734412161093) (lf 46734412161093)) (node (lf 9445746397716005191888) (lf 801730904363253796) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3391763))) (node (node (node (lf 7305658333200028598407) (lf 3424597) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1324114368157466630) (lf 102264782405656) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1695823) (lf 122606285062156) (lf 1695823) (lf 1695823)) (node (lf 16846282987) (lf 127550597431344) (lf 16846282987) (lf 16846282987))) (node (node (lf 17043571204107) (lf 9664225296) (lf 17043571204107) (lf 17043571204107)) (node (lf 133603213598867) (lf 8855274911780210950174) (lf 133603213598867) (lf 133603213598867)) (node (lf 1745107) (lf 1071979319209607224) (lf 1745107) (lf 1745107)) (lf 16577880243)) (node (node (lf 7748434236364146507923) (lf 1144021519816441908) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126004372998013082) (lf 7822284277342989189172) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1007643) (lf 7674674273965792755724) (lf 1007643) (lf 1007643)) (lf 14093884496544365527102)) (node (node (lf 221195) (lf 7379382255796850196496) (lf 221195) (lf 221195)) (node (lf 8412670170696942895236) (lf 7527136375461634375738) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925351) (lf 127554087092272) (lf 1925351) (lf 1925351)) (lf 3440927)))) (node (node (node (node (lf 1335429) (lf 3211569) (lf 1335429) (lf 1335429)) (node (lf 8191075032088930599054) (lf 112159850332176) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 99135164195684672269221896) (lf 7600959383852160712768) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443580645) (lf 114359947591760) (lf 16443580645) (lf 16443580645))) (node (node (lf 9731907717) (lf 3260771) (lf 9731907717) (lf 9731907717)) (node (lf 1342104577679573002) (lf 7822284261949826400280) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 53331750412361) (lf 116009215361044) (lf 53331750412361) (lf 53331750412361)) (node (lf 13503584176538450182222) (lf 1153049061109858372) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 13892706439) (lf 954870333587488792) (lf 13892706439) (lf 13892706439)) (node (lf 3557072917) (lf 1008893186003435550) (lf 3557072917) (lf 3557072917)) (node (lf 679959) (lf 87970057420808) (lf 679959) (lf 679959)) (lf 8121147495)) (node (node (lf 954862087250813074) (lf 16107044899) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12819325087) (lf 109963645616186) (lf 12819325087) (lf 12819325087)) (node (lf 794717) (lf 140747018207246) (lf 794717) (lf 794717)) (lf 141303419248833))) (node (node (node (lf 2483134469) (lf 3408193) (lf 2483134469) (lf 2483134469)) (node (lf 1008894837821472912) (lf 6862900447727854010392) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8560262142083443753096) (lf 8855392024062220468288) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040927463) (lf 936838887815643172) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476770955) (lf 3482023) (lf 11476770955) (lf 11476770955)) (node (lf 95119165653132) (lf 1080958479173025822) (lf 95119165653132) (lf 95119165653132)) (node (lf 114912858317001) (lf 14966587500) (lf 114912858317001) (lf 114912858317001)) (lf 62129856946257)) (node (node (lf 10035389090457605750792) (lf 918841536971112478) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1098979476296319124) (lf 17047060606) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1630359) (lf 855758703239348232) (lf 1630359) (lf 1630359)) (lf 2056315)) (node (node (lf 31337759301641) (lf 900825489529700416) (lf 31337759301641) (lf 31337759301641)) (node (lf 140750441922744) (lf 113263120072776) (lf 140750441922744) (lf 140750441922744)) (node (lf 2089183) (lf 1153011674492731412) (lf 2089183) (lf 2089183)) (lf 3227913))) (node (node (node (lf 1006706695) (lf 3293515) (lf 1006706695) (lf 1006706695)) (node (lf 10773348927598900822020) (lf 954857689203769368) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535388872717) (lf 1004379691844468744) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282160193960349040712) (lf 936849882931986480) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 112711552835723) (lf 3416479) (lf 112711552835723) (lf 112711552835723)) (node (lf 130854635749518) (lf 112160789856286) (lf 130854635749518) (lf 130854635749518)) (node (lf 132506252353737) (lf 1044957720237375526) (lf 132506252353737) (lf 132506252353737)) (lf 140753663541480)) (node (node (lf 936836693155233928) (lf 139651064365182) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 4228341811) (lf 131953475846196) (lf 4228341811) (lf 4228341811)) (node (lf 14564368537) (lf 87970325856268) (lf 14564368537) (lf 14564368537)) (lf 17249034485)) (node (node (lf 119309428007061) (lf 1144026468625399884) (lf 119309428007061) (lf 119309428007061)) (node (lf 46734412128261) (lf 139651802185806) (lf 46734412128261) (lf 46734412128261)) (node (lf 843877) (lf 1098968479770247204) (lf 843877) (lf 843877)) (lf 3408153))) (node (node (node (lf 13745036271621) (lf 3424599) (lf 13745036271621) (lf 13745036271621)) (node (lf 12416508069) (lf 116558433779736) (lf 12416508069) (lf 12416508069)) (node (lf 100948774286038799349235726) (lf 950363984375562252) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15772246187) (lf 17180753968) (lf 15772246187) (lf 15772246187))) (node (node (lf 9961376916589078724614) (lf 900827137522073616) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 8929061900174174208146) (lf 7600923336363444011038) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1744981) (lf 122608700719172) (lf 1744981) (lf 1744981)) (lf 66528306159701)) (node (node (lf 1677893637) (lf 13087752250) (lf 1677893637) (lf 1677893637)) (node (lf 532539) (lf 7527172400960118521908) (lf 532539) (lf 532539)) (node (lf 1810635) (lf 1153029266142167052) (lf 1810635) (lf 1810635)) (lf 141304358953199)) (node (node (lf 10671579275) (lf 774706006990241808) (lf 10671579275) (lf 10671579275)) (node (lf 6912860231) (lf 8855301948771138011194) (lf 6912860231) (lf 6912860231)) (node (lf 1990891) (lf 17181179952) (lf 1990891) (lf 1990891)) (lf 3178789)))) (node (node (node (node (lf 1597575) (lf 3195187) (lf 1597575) (lf 1597575)) (node (lf 8191210140077751713934) (lf 131951059927056) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128106595147973) (lf 900825486644019264) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547813) (lf 127554087125096) (lf 16443547813) (lf 16443547813))) (node (node (lf 110511187435657) (lf 3342697) (lf 110511187435657) (lf 110511187435657)) (node (lf 11611234443) (lf 8265042148516679974936) (lf 11611234443) (lf 11611234443)) (node (lf 53331750412305) (lf 122606553661476) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192058063) (lf 1071971067906326608) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 9346855575561) (lf 1144021517937393688) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716973740197) (lf 954862088592457780) (lf 101716973740197) (lf 101716973740197)) (node (lf 974871) (lf 1098966279136378888) (lf 974871) (lf 974871)) (lf 17114783975)) (node (node (lf 1237015) (lf 983075) (lf 1237015) (lf 1237015)) (node (lf 1144019871287689374) (lf 123157785346106) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 15101305045) (lf 1153049057485979662) (lf 15101305045) (lf 15101305045)) (lf 3195139))) (node (node (node (lf 9463472261) (lf 3547567) (lf 9463472261) (lf 9463472261)) (node (lf 1008911880453030032) (lf 7600770210677578252312) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 5302214667) (lf 9372026958916594040896) (lf 5302214667) (lf 5302214667)) (node (lf 16577847527) (lf 1153019372147982372) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624270987) (lf 3252619) (lf 13624270987) (lf 13624270987)) (node (lf 16040419495) (lf 6862999530218191224862) (lf 16040419495) (lf 16040419495)) (node (lf 123709085573321) (lf 17181696160) (lf 123709085573321) (lf 123709085573321)) (lf 62129856716849)) (node (node (lf 114908697059469) (lf 1080953531370700830) (lf 114908697059469) (lf 114908697059469)) (node (lf 35737953542169) (lf 1080973873275338824) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510288981) (lf 8560226073697495678984) (lf 6510288981) (lf 6510288981)) (lf 8255332411)) (node (node (lf 10330573028832560988180) (lf 954870336271843392) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1597507) (lf 13422755912) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600517712) (lf 1153019371074240532) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3244303))) (node (node (node (lf 2617434119) (lf 3457357) (lf 2617434119) (lf 2617434119)) (node (lf 15369347237) (lf 98966247473176) (lf 15369347237) (lf 15369347237)) (node (lf 100344827939109294114947084) (lf 122604673695752) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638241481) (lf 140749836845104) (lf 15638241481) (lf 15638241481))) (node (node (lf 112711552835717) (lf 3441023) (lf 112711552835717) (lf 112711552835717)) (node (lf 167133284016144) (lf 131951999451166) (lf 167133284016144) (lf 167133284016144)) (node (lf 8855446076609906966728) (lf 122607894986800) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 140753663492304)) (node (node (lf 3422740499) (lf 13087703092) (lf 3422740499) (lf 3422740499)) (node (lf 3959840795) (lf 7527109350565335220276) (lf 3959840795) (lf 3959840795)) (node (lf 761931) (lf 936836692819181580) (lf 761931) (lf 761931)) (lf 140754267570396)) (node (node (lf 7969714099905612644488) (lf 1144030866671910996) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 117111747322053) (lf 139652204838996) (lf 117111747322053) (lf 117111747322053)) (node (lf 942183) (lf 140748629737510) (lf 942183) (lf 942183)) (lf 3522841))) (node (node (node (lf 9739988966106397196292) (lf 3539291) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637880999) (lf 139648178307096) (lf 15637880999) (lf 15637880999)) (node (lf 131405666967695) (lf 1071979316256817164) (lf 131405666967695) (lf 131405666967695)) (node (lf 1639371844329750628) (lf 1153055656971763762) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 113809185431691) (lf 1144021517400522768) (lf 113809185431691) (lf 113809185431691)) (node (lf 31339638579221) (lf 7600959365160463040542) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726248130400632852) (lf 127558314983528) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 13724904574675183108148)) (node (node (lf 5704425477) (lf 13422362659) (lf 5704425477) (lf 5704425477)) (node (lf 1564735) (lf 9371846808334429126708) (lf 1564735) (lf 1564735)) (node (lf 2056415) (lf 87970460073998) (lf 2056415) (lf 2056415)) (lf 9445881521099733975230)) (node (node (lf 837756402512576650) (lf 918828891647868944) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 15503794375) (lf 8265069188806141919290) (lf 15503794375) (lf 15503794375)) (node (lf 1990819) (lf 1098976176351641650) (lf 1990819) (lf 1990819)) (lf 3309861))))) (node (node (node (node (node (lf 155655) (lf 3326247) (lf 155655) (lf 155655)) (node (lf 10551960965571011592206) (lf 7379508356586416799760) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1646665) (lf 9371900854828492554298) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 936853186835775550) (lf 7047258181) (lf 7047258181))) (node (node (lf 84122371432583) (lf 3473761) (lf 84122371432583) (lf 84122371432583)) (node (lf 15637880969) (lf 7822257240352062128152) (lf 15637880969) (lf 15637880969)) (node (lf 8781650092566125265038) (lf 122605076348942) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826572574827) (lf 1153049060304551992) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 113810124972175) (lf 10200834072) (lf 113810124972175) (lf 113810124972175)) (node (lf 64324987412501) (lf 9371864810638310735902) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002018649834406036) (lf 140753462091886) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16443547829)) (node (node (lf 117110136283283) (lf 13826023502) (lf 117110136283283) (lf 117110136283283)) (node (lf 1432179870104240158) (lf 954862085102796852) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 2056395) (lf 1071944681774759950) (lf 2056395) (lf 2056395)) (lf 17249067233))) (node (node (node (lf 1597587) (lf 3277113) (lf 1597587) (lf 1597587)) (node (lf 123705863954577) (lf 8855274904083629555728) (lf 123705863954577) (lf 123705863954577)) (node (lf 128106595131529) (lf 8855355995265201438784) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274567) (lf 17181180012) (lf 7047274567) (lf 7047274567))) (node (node (lf 1006739467) (lf 3162479) (lf 1006739467) (lf 1006739467)) (node (lf 12550758539) (lf 8855392002071987912728) (lf 12550758539) (lf 12550758539)) (node (lf 62128917192781) (lf 122607895838776) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040943823) (lf 140753461166188) (lf 16040943823) (lf 16040943823))) (node (node (lf 44533509398543) (lf 10603749406) (lf 44533509398543) (lf 44533509398543)) (node (lf 134702322573461) (lf 13423181896) (lf 134702322573461) (lf 134702322573461)) (node (lf 2023641) (lf 936823494652854280) (lf 2023641) (lf 2023641)) (lf 66528306077753)) (node (node (lf 2080563207) (lf 17046683715) (lf 2080563207) (lf 2080563207)) (node (lf 4362543153) (lf 112163071557696) (lf 4362543153) (lf 4362543153)) (node (lf 1810637) (lf 936836693356052500) (lf 1810637) (lf 1810637)) (lf 3326211))) (node (node (node (lf 11074117765) (lf 3211591) (lf 11074117765) (lf 11074117765)) (node (lf 1351843) (lf 9371657641756916432920) (lf 1351843) (lf 1351843)) (node (lf 15772278987) (lf 1080977168320561230) (lf 15772278987) (lf 15772278987)) (node (lf 9076870068535266164902) (lf 1153022670817132582) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1140957195) (lf 3473785) (lf 1140957195) (lf 1140957195)) (node (lf 16040583335) (lf 7822230222052832739358) (lf 16040583335) (lf 16040583335)) (node (lf 132505178595473) (lf 1004417077119418404) (lf 132505178595473) (lf 132505178595473)) (lf 13577312605488510992464)) (node (node (lf 114908697043081) (lf 1409059) (lf 114908697043081) (lf 114908697043081)) (node (lf 1405189058732695604) (lf 102266661453876) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 8120967257) (lf 720654015100207116) (lf 8120967257) (lf 8120967257)) (lf 2056427)) (node (node (lf 101715094462613) (lf 1144019869408149568) (lf 101715094462613) (lf 101715094462613)) (node (lf 1630403) (lf 131955086458956) (lf 1630403) (lf 1630403)) (node (lf 141302345441489) (lf 1153049057888632852) (lf 141302345441489) (lf 141302345441489)) (lf 3457297))) (node (node (node (lf 11208351879) (lf 3539279) (lf 11208351879) (lf 11208351879)) (node (lf 8412526040113556504708) (lf 8855247886883911794712) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 990906280989769868) (lf 1071979315988381704) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7315742763) (lf 114356457701424) (lf 7315742763) (lf 7315742763))) (node (node (lf 918828891447050372) (lf 878288798419763216) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 92487031319405306755432466) (lf 7527109338470707314718) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8855446076609772716176) (lf 17181696048) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 16577896691)) (node (node (lf 10403111059) (lf 1144013269854748707) (lf 10403111059) (lf 10403111059)) (node (lf 855786745484361882) (lf 9371783757939645825076) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 679963) (lf 828739301008605196) (lf 679963) (lf 679963)) (lf 69827243729007)) (node (node (lf 1269787) (lf 6641512492847125954576) (lf 1269787) (lf 1269787)) (node (lf 8412670172896167502018) (lf 139654083887216) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990885) (lf 104464342564912) (lf 1990885) (lf 1990885)) (lf 3522845)))) (node (node (node (node (lf 1106053) (lf 3309867) (lf 1106053) (lf 1106053)) (node (lf 88521357615255) (lf 102264245534736) (lf 88521357615255) (lf 88521357615255)) (node (lf 44535120437257) (lf 9372026955618059157562) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564549) (lf 1071964474192019524) (lf 7852564549) (lf 7852564549))) (node (node (lf 110511187370119) (lf 3162467) (lf 110511187370119) (lf 110511187370119)) (node (lf 127555698213000) (lf 7379562404179991855128) (lf 127555698213000) (lf 127555698213000)) (node (lf 53331750412365) (lf 122605076840462) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826438291535) (lf 1153029269497610302) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 13892706443) (lf 878307490654584856) (lf 13892706443) (lf 13892706443)) (node (lf 31339638464533) (lf 8855392005370522796062) (lf 31339638464533) (lf 31339638464533)) (node (lf 974937) (lf 720654014831771656) (lf 974937) (lf 974937)) (lf 2023543)) (node (node (lf 117110136283269) (lf 15033720928) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953575583) (lf 9372026952319524274228) (lf 12953575583) (lf 12953575583)) (node (lf 1810525) (lf 1153011674090078222) (lf 1810525) (lf 1810525)) (lf 17248952545))) (node (node (node (lf 2483101701) (lf 3162431) (lf 2483101701) (lf 2483101701)) (node (lf 123708011454617) (lf 774706007527112728) (lf 123708011454617) (lf 123708011454617)) (node (lf 8560226109437932765320) (lf 8855365002464456196160) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449927719) (lf 1153012775078117412) (lf 7449927719) (lf 7449927719))) (node (node (lf 2885804043) (lf 3375473) (lf 2885804043) (lf 2885804043)) (node (lf 95119165653132) (lf 810742501530304542) (lf 95119165653132) (lf 95119165653132)) (node (lf 53331750363153) (lf 116012436684880) (lf 53331750363153) (lf 53331750363153)) (lf 9372026984762366017742)) (node (node (lf 44533509398537) (lf 864780749256523806) (lf 44533509398537) (lf 44533509398537)) (node (lf 134702322458773) (lf 15033794656) (lf 134702322458773) (lf 134702322458773)) (node (lf 2023647) (lf 1153022668803866632) (lf 2023647) (lf 2023647)) (lf 113643491687329514818043960)) (node (node (lf 10671546515) (lf 1080966176089964602) (lf 10671546515) (lf 10671546515)) (node (lf 141300197744801) (lf 131954281152576) (lf 141300197744801) (lf 141300197744801)) (node (lf 778271) (lf 6567779561946705330196) (lf 778271) (lf 778271)) (lf 3383707))) (node (node (node (lf 13221798021) (lf 3457353) (lf 13221798021) (lf 13221798021)) (node (lf 1315079680977813508) (lf 900814493675225112) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 59928551710789) (lf 1144030862041350228) (lf 59928551710789) (lf 59928551710789)) (node (lf 66528037642341) (lf 1153022671085568042) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9887797105876965343236) (lf 3195259) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 130854635782310) (lf 102265185058846) (lf 130854635782310) (lf 130854635782310)) (node (lf 132506252353741) (lf 140752454975524) (lf 132506252353741) (lf 132506252353741)) (lf 141303419363561)) (node (node (lf 7674566190327676371080) (lf 123158389948512) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12953526425) (lf 113261777895476) (lf 12953526425) (lf 12953526425)) (node (lf 8120901657) (lf 720657313635139596) (lf 8120901657) (lf 8120901657)) (lf 17114816699)) (node (node (lf 101715631349909) (lf 1144024269602144328) (lf 101715631349909) (lf 101715631349909)) (node (lf 55530505183301) (lf 123159127523406) (lf 55530505183301) (lf 55530505183301)) (node (lf 8302034753247350751392) (lf 828752502127525924) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3424531))) (node (node (node (lf 1122313) (lf 3473749) (lf 1122313) (lf 1122313)) (node (lf 1324114368157466630) (lf 105563317338136) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 61028331806735) (lf 1004392886252634124) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943819) (lf 1071984262045827120) (lf 16040943819) (lf 16040943819))) (node (node (lf 17043571204103) (lf 13087408144) (lf 17043571204103) (lf 17043571204103)) (node (lf 837768498751226002) (lf 837756400163045406) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1728707) (lf 140752455139384) (lf 1728707) (lf 1728707)) (lf 16846315699)) (node (node (lf 1220629) (lf 12482723875) (lf 1220629) (lf 1220629)) (node (lf 1126002723126591642) (lf 8265006135112823734324) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 104576584825608356753915930) (lf 1153022669072302092) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 14093884494345342271550)) (node (node (lf 483355) (lf 7600743184681767469072) (lf 483355) (lf 483355)) (node (lf 8412670172895966150788) (lf 7600923351756606799930) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990887) (lf 10738303024) (lf 1990887) (lf 1990887)) (lf 3473695)))) (node (node (node (node (lf 1597573) (lf 3244337) (lf 1597573) (lf 1597573)) (node (lf 8191210140627843104918) (lf 113259361976336) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 99135754527527676485877768) (lf 7822320312737077985344) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241477) (lf 1071971071261786192) (lf 15638241477) (lf 15638241477))) (node (node (lf 10268778629) (lf 3309923) (lf 10268778629) (lf 10268778629)) (node (lf 1342130966965346338) (lf 8855301930079440338968) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 62127843434569) (lf 122606285127700) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203907735787) (lf 1044949470007853136) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 13892837519) (lf 1080971123154092056) (lf 13892837519) (lf 13892837519)) (node (lf 7852171301) (lf 9372026940224896368670) (lf 7852171301) (lf 7852171301)) (node (lf 778263) (lf 828750301493657608) (lf 778263) (lf 778263)) (lf 8523800691)) (node (node (lf 7822230218758660702340) (lf 16107462768) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 17114325179) (lf 112162668904506) (lf 17114325179) (lf 17114325179)) (node (lf 6241820749) (lf 7674674275065304383502) (lf 6241820749) (lf 6241820749)) (lf 1157564758318907584))) (node (node (node (lf 4630618117) (lf 3440961) (lf 4630618117) (lf 4630618117)) (node (lf 1008911880453079192) (lf 7084261376612771282968) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1663051) (lf 9371900858127027437632) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 140748494602276) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624254603) (lf 3178869) (lf 13624254603) (lf 13624254603)) (node (lf 11611177100) (lf 94568604172318) (lf 11611177100) (lf 11611177100)) (node (lf 123709085573325) (lf 130852622024787) (lf 123709085573325) (lf 123709085573325)) (lf 62129856946225)) (node (node (lf 10035389090457605734408) (lf 927831144039825438) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1098977826827436180) (lf 954865387127341114) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2023575) (lf 8781505937789120135176) (lf 2023575) (lf 2023575)) (lf 8523833459)) (node (node (lf 31337759285257) (lf 918839888039215168) (lf 31337759285257) (lf 31337759285257)) (node (lf 140750441922720) (lf 116561655005256) (lf 140750441922720) (lf 140750441922720)) (node (lf 1826975) (lf 140747420860436) (lf 1826975) (lf 1826975)) (lf 3293449))) (node (node (node (lf 2617319431) (lf 3342667) (lf 2617319431) (lf 2617319431)) (node (lf 10773348927598900822020) (lf 1008900884732313624) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59928551661581) (lf 116009215262728) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175145191) (lf 1044936275599491120) (lf 16175145191) (lf 16175145191))) (node (node (lf 95117487743109) (lf 3359103) (lf 95117487743109) (lf 95117487743109)) (node (lf 62126769446929) (lf 113260301500446) (lf 62126769446929) (lf 62126769446929)) (node (lf 123709085524113) (lf 122606687453222) (lf 123709085524113) (lf 123709085524113)) (lf 132507124957392)) (node (node (lf 936836693155217544) (lf 12080021539) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 4228341803) (lf 12080578612) (lf 4228341803) (lf 4228341803)) (node (lf 15101272265) (lf 828750301762093068) (lf 15101272265) (lf 15101272265)) (lf 17248985309)) (node (node (lf 101715631349897) (lf 1008922875703066708) (lf 101715631349897) (lf 101715631349897)) (node (lf 97926681079912863791333380) (lf 123159530176596) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876645) (lf 140748495519780) (lf 876645) (lf 876645)) (lf 3424537))) (node (node (node (lf 40133315338245) (lf 3539287) (lf 40133315338245) (lf 40133315338245)) (node (lf 11208532105) (lf 123155503644696) (lf 11208532105) (lf 11208532105)) (node (lf 100949364644900102929465358) (lf 1004407179904008204) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1126030764498567338) (lf 140753461166128) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 9961593089371192508422) (lf 918841536031588368) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1089973376418857106) (lf 7822284265248361283614) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327135043605) (lf 122609506025552) (lf 64327135043605) (lf 64327135043605)) (lf 66528306045013)) (node (node (lf 3556974613) (lf 12885426211) (lf 3556974613) (lf 3556974613)) (node (lf 483381) (lf 7822320306140008218676) (lf 483381) (lf 483381)) (node (lf 2056413) (lf 9002947933666353479692) (lf 2056413) (lf 2056413)) (lf 141304358953151)) (node (node (lf 12550660251) (lf 6641539514444890226704) (lf 12550660251) (lf 12550660251)) (node (lf 5302181895) (lf 9371846811632964010042) (lf 5302181895) (lf 5302181895)) (node (lf 1925315) (lf 828760198708920370) (lf 1925315) (lf 1925315)) (lf 3195173)))) (node (node (node (node (lf 1204363) (lf 3309875) (lf 1204363) (lf 1204363)) (node (lf 88521357598865) (lf 9664659472) (lf 88521357598865) (lf 88521357598865)) (node (lf 110514274869385) (lf 9371846814931498893376) (lf 110514274869385) (lf 110514274869385)) (node (lf 15369543845) (lf 1071984265401319528) (lf 15369543845) (lf 15369543845))) (node (node (lf 13490069641) (lf 3178861) (lf 13490069641) (lf 13490069641)) (node (lf 15772000427) (lf 7600977376260437671960) (lf 15772000427) (lf 15772000427)) (node (lf 62127843434513) (lf 122606687879206) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194343) (lf 1071984262045859944) (lf 16175194343) (lf 16175194343))) (node (node (lf 26939175854093) (lf 107213927727134) (lf 26939175854093) (lf 26939175854093)) (node (lf 101716973740181) (lf 1008905284121002036) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038938879508502) (lf 140748226887688) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 139654554599654)) (node (node (lf 1677910035) (lf 983107) (lf 1677910035) (lf 1677910035)) (node (lf 1581121) (lf 131953878499386) (lf 1581121) (lf 1581121)) (node (lf 15101305037) (lf 1153052356020912142) (lf 15101305037) (lf 15101305037)) (lf 3219847))) (node (node (node (lf 10000343173) (lf 3178821) (lf 10000343173) (lf 10000343173)) (node (lf 303139) (lf 7822131139562495524888) (lf 303139) (lf 303139)) (node (lf 99740291179273090748661770) (lf 918844283200045128) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911047) (lf 9002839860469435924516) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476885643) (lf 3375481) (lf 11476885643) (lf 11476885643)) (node (lf 12819193999) (lf 7084360459103108497438) (lf 12819193999) (lf 12819193999)) (node (lf 132505178595529) (lf 1004393987374891044) (lf 132505178595529) (lf 132505178595529)) (lf 62129722695761)) (node (node (lf 88520417992841) (lf 1080971123556745246) (lf 88520417992841) (lf 88520417992841)) (node (lf 66524816023605) (lf 1080976072298594380) (lf 66524816023605) (lf 66524816023605)) (node (lf 5973385289) (lf 936823496532164616) (lf 5973385289) (lf 5973385289)) (lf 8255266875)) (node (node (lf 84628054252196339615170568) (lf 1008911880586788928) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 565315) (lf 139651399532616) (lf 565315) (lf 565315)) (node (lf 1585320401457348696) (lf 9002839851673342902292) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3293455))) (node (node (node (lf 10134560903) (lf 3539277) (lf 10134560903) (lf 10134560903)) (node (lf 12148056197) (lf 6862999526919656341528) (lf 12148056197) (lf 12148056197)) (node (lf 100344827939109294114897932) (lf 1004407179635572744) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175145161) (lf 936853181466918960) (lf 16175145161) (lf 16175145161))) (node (node (lf 774698310208405636) (lf 3473791) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1369155863667154960) (lf 10604183582) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 8265082710607389065360) (lf 122608297689136) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 1990771)) (node (node (lf 82814444134824463330082835) (lf 864790095440904244) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8254873651) (lf 7600896326860307644468) (lf 8254873651) (lf 8254873651)) (node (lf 1007709) (lf 1044923083876270092) (lf 1007709) (lf 1007709)) (lf 17181917404)) (node (node (lf 7969822190145161576596) (lf 1080987068958376032) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 125908377215173) (lf 131956428636256) (lf 125908377215173) (lf 125908377215173)) (node (lf 942187) (lf 882798996190953514) (lf 942187) (lf 942187)) (lf 3375389))) (node (node (node (lf 9740205138888510980100) (lf 3318163) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637733513) (lf 7084387477402337886232) (lf 15637733513) (lf 15637733513)) (node (lf 131405532684431) (lf 1099000914021089292) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429734148749317144652) (lf 8560226100085774745656) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 87420906365063) (lf 734173610880778264) (lf 87420906365063) (lf 87420906365063)) (node (lf 64325255864371) (lf 8855337962174994251806) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704738771093) (lf 1071984269629177960) (lf 134704738771093) (lf 134704738771093)) (lf 16443662549)) (node (node (lf 5704687637) (lf 13423370312) (lf 5704687637) (lf 5704687637)) (node (lf 35738356244511) (lf 8855355988668131672116) (lf 35738356244511) (lf 35738356244511)) (node (lf 1826971) (lf 801728704132038670) (lf 1826971) (lf 1826971)) (lf 9445881521099197104318)) (node (node (lf 172045) (lf 1008900884195442704) (lf 172045) (lf 172045)) (node (lf 13490512007) (lf 9371873833230728282170) (lf 13490512007) (lf 13490512007)) (node (lf 1597603) (lf 140749435043890) (lf 1597603) (lf 1597603)) (lf 3326245))))) (node (node (node (node (node (lf 548871) (lf 3162411) (lf 548871) (lf 548871)) (node (lf 10551960982613777399830) (lf 7600869285471334072336) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57729259987013) (lf 1008908579166224442) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258149) (lf 1044939577892864062) (lf 7047258149) (lf 7047258149))) (node (node (lf 9731907719) (lf 3490145) (lf 9731907719) (lf 9731907719)) (node (lf 101166211170440) (lf 8264979098121896673304) (lf 101166211170440) (lf 101166211170440)) (node (lf 8781650092016033906830) (lf 1004403881503293454) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826572574823) (lf 1071957873766793272) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 13892722831) (lf 10201096216) (lf 13892722831) (lf 13892722831)) (node (lf 3825639461) (lf 8855364983772758523934) (lf 3825639461) (lf 3825639461)) (node (lf 9002984002601856041108) (lf 720652915320127496) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16443416757)) (node (node (lf 99516071190661) (lf 14228414548) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953575611) (lf 9371900851529957670964) (lf 12953575611) (lf 12953575611)) (node (lf 1663131) (lf 1098966279539032078) (lf 1663131) (lf 1663131)) (lf 17249067201))) (node (node (node (lf 7158066364012550996100) (lf 3178813) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123708011454623) (lf 7379562399781945344016) (lf 123708011454623) (lf 123708011454623)) (node (lf 128107132035209) (lf 9371864829330008408128) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274535) (lf 1099009161700474990) (lf 7047274535) (lf 7047274535))) (node (node (lf 2885787659) (lf 3244399) (lf 2885787659) (lf 2885787659)) (node (lf 15772115115) (lf 954846691940007960) (lf 15772115115) (lf 15772115115)) (node (lf 53331750395921) (lf 122608298491966) (lf 53331750395921) (lf 53331750395921)) (lf 17114718439)) (node (node (lf 26939175837705) (lf 13087522846) (lf 26939175837705) (lf 26939175837705)) (node (lf 101716973625493) (lf 13691617356) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777815) (lf 140746615554056) (lf 1777815) (lf 1777815)) (lf 13872496543863466164312)) (node (node (lf 10268893331) (lf 17047249022) (lf 10268893331) (lf 10268893331)) (node (lf 1441187619047669808) (lf 113262583201856) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 794719) (lf 1071944682177413140) (lf 794719) (lf 794719)) (lf 3350935))) (node (node (node (lf 13221601413) (lf 3375433) (lf 13221601413) (lf 13221601413)) (node (lf 1368227) (lf 810742501127651352) (lf 1368227) (lf 1368227)) (node (lf 13893197963) (lf 8855446078252865290324) (lf 13893197963) (lf 13893197963)) (node (lf 1908841) (lf 140748629311526) (lf 1908841) (lf 1908841))) (node (node (lf 5167489035) (lf 3506553) (lf 5167489035) (lf 5167489035)) (node (lf 16040386703) (lf 8855247890182446678046) (lf 16040386703) (lf 16040386703)) (node (lf 123709085556937) (lf 1044957720103157796) (lf 123709085556937) (lf 123709085556937)) (lf 13577312605488510795824)) (node (node (lf 114909770817677) (lf 1409187) (lf 114909770817677) (lf 114909770817677)) (node (lf 12953526453) (lf 105565196386356) (lf 12953526453) (lf 12953526453)) (node (lf 6510288921) (lf 6789041407241773760524) (lf 6510288921) (lf 6510288921)) (lf 2056379)) (node (node (lf 88520954929289) (lf 1144021520621748288) (lf 88520954929289) (lf 88520954929289)) (node (lf 1663171) (lf 13691191372) (lf 1663171) (lf 1663171)) (node (lf 141302345441441) (lf 1153052356423565332) (lf 141302345441441) (lf 141302345441441)) (lf 3522833))) (node (node (node (lf 13355835527) (lf 3375445) (lf 13355835527) (lf 13355835527)) (node (lf 161630826807302) (lf 810731503863889944) (lf 161630826807302) (lf 161630826807302)) (node (lf 990904631520952460) (lf 1004380791624548364) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8255299691) (lf 1071971067906097200) (lf 8255299691) (lf 8255299691))) (node (node (lf 918828891648401540) (lf 94567664214032) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 102816485367955) (lf 7600896314765679738910) (lf 102816485367955) (lf 102816485367955)) (node (lf 696403) (lf 1004407182856798264) (lf 696403) (lf 696403)) (lf 16443662515)) (node (node (lf 12013723795) (lf 1144013272338382900) (lf 12013723795) (lf 12013723795)) (node (lf 1126004372998078634) (lf 7527136372163099492404) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1007691) (lf 936825693676109836) (lf 1007691) (lf 1007691)) (lf 14093884496544902529118)) (node (node (lf 253979) (lf 83572547584016) (lf 253979) (lf 253979)) (node (lf 7822338331541218279556) (lf 17046683768) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876163) (lf 107762877497392) (lf 1876163) (lf 1876163)) (lf 3359007)))) (node (node (node (node (lf 1138821) (lf 3326251) (lf 1138821) (lf 1138821)) (node (lf 88521357615247) (lf 105562780467216) (lf 88521357615247) (lf 88521357615247)) (node (lf 57729259970569) (lf 1144016568390189114) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564517) (lf 140750643003460) (lf 7852564517) (lf 7852564517))) (node (node (lf 13490004103) (lf 3195235) (lf 13490004103) (lf 13490004103)) (node (lf 127555698196616) (lf 7527136356769936703512) (lf 127555698196616) (lf 127555698196616)) (node (lf 62127843434573) (lf 1071979316391034894) (lf 62127843434573) (lf 62127843434573)) (node (lf 13503584177088541573222) (lf 1153035866567475262) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10671480967) (lf 900827138058944536) (lf 10671480967) (lf 10671480967)) (node (lf 64325255864357) (lf 954849990474891294) (lf 64325255864357) (lf 64325255864357)) (node (lf 729111) (lf 7674485120582419595272) (lf 729111) (lf 729111)) (lf 8121147507)) (node (node (lf 810731505810817156) (lf 15033172035) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 17114341567) (lf 1144013269855305780) (lf 17114341567) (lf 17114341567)) (node (lf 6510321749) (lf 828740400520232974) (lf 6510321749) (lf 6510321749)) (lf 17248952513))) (node (node (node (lf 4630585349) (lf 3350935) (lf 4630585349) (lf 4630585349)) (node (lf 123708011454609) (lf 6641539518842936737816) (lf 123708011454609) (lf 123708011454609)) (node (lf 8560262138234951729288) (lf 9371873836529263165504) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7986798631) (lf 7674611236765148987428) (lf 7986798631) (lf 7986798631))) (node (node (lf 9597722763) (lf 3441009) (lf 9597722763) (lf 9597722763)) (node (lf 11611226276) (lf 11544018974) (lf 11611226276) (lf 11611226276)) (node (lf 62127843385361) (lf 122609506451536) (lf 62127843385361) (lf 62127843385361)) (lf 1974385)) (node (node (lf 10035389073414974177288) (lf 900827138461597726) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 828761849185206420) (lf 16107536496) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1826967) (lf 7674701293364533772296) (lf 1826967) (lf 1826967)) (lf 13872496543862660726840)) (node (node (lf 10671546503) (lf 1080971125435793466) (lf 10671546503) (lf 10671546503)) (node (lf 141300197695649) (lf 12885884992) (lf 141300197695649) (lf 141300197695649)) (node (lf 1843423) (lf 6789140490831622602772) (lf 1843423) (lf 1843423)) (lf 3178761))) (node (node (node (lf 7231862348606289805445) (lf 3539273) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1315106070263537698) (lf 918828892184739864) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 42336231399437) (lf 1144046255204139120) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528037642313) (lf 1153029268155433002) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 95117487743115) (lf 3219847) (lf 95117487743115) (lf 95117487743115)) (node (lf 130853293572238) (lf 105563719991326) (lf 130853293572238) (lf 130853293572238)) (node (lf 123709085556881) (lf 1004396186532397094) (lf 123709085556881) (lf 123709085556881)) (lf 141303419363537)) (node (node (lf 936828446616682632) (lf 131952938975299) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 105565532881048) (lf 116560312827956) (lf 105565532881048) (lf 105565532881048)) (node (lf 15101272277) (lf 7674512144379207122956) (lf 15101272277) (lf 15101272277)) (lf 16846315707)) (node (node (lf 119307817394325) (lf 1008918479804039244) (lf 119307817394325) (lf 119307817394325)) (node (lf 55531042054213) (lf 131955220676686) (lf 55531042054213) (lf 55531042054213)) (node (lf 9445746397716005191840) (lf 855774099891798052) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3195157))) (node (node (node (lf 13745036271623) (lf 3539285) (lf 13745036271623) (lf 13745036271623)) (node (lf 1368199) (lf 109961363914776) (lf 1368199) (lf 1368199)) (node (lf 61028197523471) (lf 1004396184787566604) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040943787) (lf 140753058463792) (lf 16040943787) (lf 16040943787))) (node (node (lf 43432789811215) (lf 864780748316999696) (lf 43432789811215) (lf 43432789811215)) (node (lf 1089973376486105250) (lf 9371783745845017919518) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 1990867) (lf 1004417078864248894) (lf 1990867) (lf 1990867)) (lf 9224480056519836713138)) (node (node (lf 1677893651) (lf 12483584058) (lf 1677893651) (lf 1677893651)) (node (lf 9224227823600260169882) (lf 8855301945472603127860) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827037) (lf 7674701295563557027852) (lf 1827037) (lf 1827037)) (lf 115457101795695841518534718)) (node (node (lf 3959676955) (lf 8855121781696298680336) (lf 3959676955) (lf 3959676955)) (node (lf 1630279) (lf 7822284280641524072506) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 130852622024752) (lf 1892547) (lf 1892547)) (lf 3490079)))) (node (node (node (node (lf 1138823) (lf 3326257) (lf 1138823) (lf 1138823)) (node (lf 8191210140627843104910) (lf 116557896908816) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 99135754527527676485861384) (lf 8265042170506912530496) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241445) (lf 1098992669026058320) (lf 15638241445) (lf 15638241445))) (node (node (lf 13490004101) (lf 3342691) (lf 13490004101) (lf 13490004101)) (node (lf 1342130965958639626) (lf 9371810764144247308312) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 44535523123217) (lf 1004407180440879124) (lf 44535523123217) (lf 44535523123217)) (node (lf 16175194347) (lf 8781695128555888640080) (lf 16175194347) (lf 16175194347))) (node (node (lf 7600770206283894702214) (lf 107212585238552) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7852171285) (lf 12081004596) (lf 7852171285) (lf 7852171285)) (node (lf 974919) (lf 855771899257929736) (lf 974919) (lf 974919)) (lf 13798732086666477846630)) (node (node (lf 954862087049461892) (lf 16107044931) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 140200551866527) (lf 113262180548666) (lf 140200551866527) (lf 140200551866527)) (node (lf 761941) (lf 1153022669206519822) (lf 761941) (lf 761941)) (lf 3162371))) (node (node (node (lf 2483200005) (lf 3506497) (lf 2483200005) (lf 2483200005)) (node (lf 1008911880453079184) (lf 7379409281792660979736) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5302231115) (lf 8855446067257749012544) (lf 5302231115) (lf 5302231115)) (node (lf 15638257863) (lf 6789203550022498926628) (lf 15638257863) (lf 15638257863))) (node (node (lf 10403045515) (lf 3277173) (lf 10403045515) (lf 10403045515)) (node (lf 12819194023) (lf 1144008873956327454) (lf 12819194023) (lf 12819194023)) (node (lf 132505178595533) (lf 130856850292846) (lf 132505178595533) (lf 132505178595533)) (lf 62129856913489)) (node (node (lf 79724190736521) (lf 954870333990141982) (lf 79724190736521) (lf 79724190736521)) (node (lf 1098979476296204436) (lf 1080966176693944378) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9076798002143725928598) (lf 1153025967338799112) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 8523833451)) (node (node (lf 10330428896601853558792) (lf 927847087293972544) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1153027620231119008) (lf 123158724870216) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1843297) (lf 6789203541226405904404) (lf 1843297) (lf 1843297)) (lf 3244301))) (node (node (node (lf 1543626759) (lf 3375437) (lf 1543626759) (lf 1543626759)) (node (lf 12148121765) (lf 1080958478770372632) (lf 12148121765) (lf 12148121765)) (node (lf 100344827939109294114947140) (lf 1004392885984198664) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257865) (lf 101162317971504) (lf 15638257865) (lf 15638257865))) (node (node (lf 112709673787525) (lf 3383707) (lf 112709673787525) (lf 112709673787525)) (node (lf 167130062790672) (lf 116558836432926) (lf 167130062790672) (lf 167130062790672)) (node (lf 132505178546321) (lf 1071979318001647654) (lf 132505178546321) (lf 132505178546321)) (lf 140753663541456)) (node (node (lf 1204243) (lf 12080930868) (lf 1204243) (lf 1204243)) (node (lf 8254906427) (lf 139650057355316) (lf 8254906427) (lf 8254906427)) (node (lf 15101272217) (lf 855771899526365196) (lf 15101272217) (lf 15101272217)) (lf 140754267570396)) (node (node (lf 119309428072601) (lf 1008922877850550356) (lf 119309428072601) (lf 119309428072601)) (node (lf 97926681115941660810297348) (lf 131955623329876) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942181) (lf 855775199403425830) (lf 942181) (lf 942181)) (lf 3473689))) (node (node (node (lf 40133852209157) (lf 3359067) (lf 40133852209157) (lf 40133852209157)) (node (lf 15637733541) (lf 131951596797976) (lf 15637733541) (lf 15637733541)) (node (lf 100949364644900102929432590) (lf 1004410478438940684) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722712141) (lf 9002839868166017318962) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 87420906365067) (lf 1008913528579162128) (lf 87420906365067) (lf 87420906365067)) (node (lf 1482805) (lf 8265006123018195828766) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632900) (lf 1071979320820219984) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 66528305913909)) (node (node (lf 5704458261) (lf 12886237248) (lf 5704458261) (lf 5704458261)) (node (lf 532533) (lf 8855337974269622157364) (lf 532533) (lf 532533)) (node (lf 1810587) (lf 1153035863212032012) (lf 1810587) (lf 1810587)) (lf 141304358887615)) (node (node (lf 12550627475) (lf 86871082516496) (lf 12550627475) (lf 12550627475)) (node (lf 98531217785703672605851654) (lf 918836586618650682) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925283) (lf 936846589766008882) (lf 1925283) (lf 1925283)) (lf 3227941)))) (node (node (node (node (lf 1335435) (lf 3326259) (lf 1335435) (lf 1335435)) (node (lf 106113677910169) (lf 139647641436176) (lf 106113677910169) (lf 106113677910169)) (node (lf 128107132035269) (lf 7600977398250670227520) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892455) (lf 1099005863165591656) (lf 1892455) (lf 1892455))) (node (node (lf 13490135177) (lf 3195245) (lf 13490135177) (lf 13490135177)) (node (lf 102815948431499) (lf 8265060162915189489688) (lf 102815948431499) (lf 102815948431499)) (node (lf 53331750395977) (lf 122606956314666) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114734831) (lf 140753058496616) (lf 17114734831) (lf 17114734831))) (node (node (lf 44531361898509) (lf 810737553727979550) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702591025331) (lf 1080962878159061044) (lf 134702591025331) (lf 134702591025331)) (node (lf 1777875) (lf 7674584199774221926408) (lf 1777875) (lf 1777875)) (lf 66528440393833)) (node (node (lf 2080579607) (lf 1597560) (lf 2080579607) (lf 2080579607)) (node (lf 4362592313) (lf 12483231802) (lf 4362592313) (lf 4362592313)) (node (lf 1843421) (lf 738678309751390228) (lf 1843421) (lf 1843421)) (lf 3227907))) (node (node (node (lf 11074084997) (lf 3227973) (lf 11074084997) (lf 11074084997)) (node (lf 319523) (lf 8264852997332330070040) (lf 319523) (lf 319523)) (node (lf 13893214411) (lf 9371900862525073948744) (lf 13893214411) (lf 13893214411)) (node (lf 16040911015) (lf 7674701308757696561188) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624500363) (lf 3408249) (lf 13624500363) (lf 13624500363)) (node (lf 16040583339) (lf 7379508364282998194206) (lf 16040583339) (lf 16040583339)) (node (lf 114912858284177) (lf 1004396186398179364) (lf 114912858284177) (lf 114912858284177)) (lf 62129722695729)) (node (node (lf 114908697059465) (lf 1144003926154002462) (lf 114908697059465) (lf 114908697059465)) (node (lf 66524279119897) (lf 1008922876307046484) (lf 66524279119897) (lf 66524279119897)) (node (lf 8120901717) (lf 8781587002582412951560) (lf 8120901717) (lf 8120901717)) (lf 13946306040905086091322)) (node (node (lf 10330573028832560988168) (lf 1008913531800387648) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 581699) (lf 113263388508236) (lf 581699) (lf 581699)) (node (lf 1585320401457348688) (lf 1153022669609173012) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3375377))) (node (node (node (lf 11208302727) (lf 3359055) (lf 11208302727) (lf 11208302727)) (node (lf 15369412773) (lf 7084360455804573614104) (lf 15369412773) (lf 15369412773)) (node (lf 114912724033677) (lf 936823494854443016) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080992019110461640) (lf 1098982770468175920) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 918813498284261508) (lf 3506559) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 63225878454323) (lf 139648580960286) (lf 63225878454323) (lf 63225878454323)) (node (lf 8855378520966094717072) (lf 122609505796144) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 8255348851)) (node (node (lf 10134659219) (lf 864790088998453300) (lf 10134659219) (lf 10134659219)) (node (lf 8254873643) (lf 7822257255745224917044) (lf 8254873643) (lf 8254873643)) (node (lf 761883) (lf 140748226920460) (lf 761883) (lf 761883)) (lf 16779215068)) (node (node (lf 7969822186296669536392) (lf 1144037463741677664) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 117111478853765) (lf 15033368672) (lf 117111478853765) (lf 117111478853765)) (node (lf 106994141370981130044981282) (lf 936842191719497770) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391773))) (node (node (node (lf 9740205143286557491204) (lf 3375457) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416491657) (lf 7379535382582227583000) (lf 12416491657) (lf 12416491657)) (node (lf 8781650092566125297862) (lf 1004384090293698574) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1639370194860933196) (lf 936849884811231288) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 9731956871) (lf 878288798956634136) (lf 9731956871) (lf 9731956871)) (node (lf 3557187621) (lf 9371846796239801221150) (lf 3557187621) (lf 3557187621)) (node (lf 134704470204565) (lf 130856849883244) (lf 134704470204565) (lf 134704470204565)) (lf 16443662517)) (node (node (lf 83418980840614172431630340) (lf 13690830883) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 69823350956091) (lf 918833288083767348) (lf 69823350956091) (lf 69823350956091)) (node (lf 1728715) (lf 855771899660582926) (lf 1728715) (lf 1728715)) (lf 9445881518900173848766)) (node (node (lf 1279072873453092876) (lf 1080958478233501712) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 15503843527) (lf 8265096210403906191418) (lf 15503843527) (lf 15503843527)) (node (lf 8929278100447367282850) (lf 855785095008075832) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162407))))))
set_option maxRecDepth 524288 in
private def p32572 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3acc36a8a088063349413982811a4234ec11f8627014600c41558d09057e0b046978d0f0742016408e826b0ffe232c40882d68063028c33780310bae0d441408d3b048a0aa40078890814709cc690823f050234ec6928d3f0d72258c12b83290636350469486030dc234f436a894f100500c62eb831b1a520d4c69783271a22056412b8351050234ec1398d210c4e08fc692824505523cb415e80a301662004687814f1a121e7402c811d11ce00c43cdc79b0015258e1408d3b1a4a34fc35c8007163e0a0469d8d251a7e1ae42eb8007055634f436a8d0912c634a41a98d2f057a343c0a7811d1411258e00382811a76349435c89630c020d441398d21047e091440186dd05dd175e2eb8d2906363b141408d3b1a4a34fc35c80071e360a6436a8b609e370a0469d8d251d8a34fc35c85d71a520c6c0038b1f8daa2c7a762c2811a7609cc6908627047e001c69282c11a1e016413587ff0f32209c15f8d2f07420de240dc7990ffe3cb22ebc81b050234ec1398d210c4e08fc0038d25048a0b8c79a82e10bae17743708d11000a3504024832d04da186c13287ff05561e6469e8d09113a1afc7a2481b84e634841408d3b0c4e206c3ce88011e593ab611f826904ce18b402c8d3f0582343a451c5510a091f6e46588188f571eac3ed43ed8df6112c1f648038cc2188433d85df113a232c44647598eb215d43b043ed89e613d41f68d3886b3019c29b431187860fb2182c2c51a5d0bee33d82d9113e0b7e4678812800f200c003835105ee09141ac82df1a560bec69483051a820c447624305848a3c7a16fc3591006001c1a882f7048a0b7c30d8265002201247948d11060234a216fc803000e09146a088a3050234ec30182731a42189c1ac8803000e0bdc12282df060a344402482650c3a34f469c83bd1d5a348c33282690bbe2004467888e9d5b0bdc75680491006001c1a882450552224605988909d8b3444024816304ca179417943599006001c1228359114734a41a882f705de0bb437381631a820c5c68843599146348c4018359000d27ee1648d0e914709644018d25055634f468489fb1a520c0417c83031a2234ac6a0827305023b146908d3b0c4e09a430086bf100a1a043d3c7a7114527ee401800706a20bdc12289fb02c6344418b8d410dce0bba4fdc803000e0d447a3489791961ffa401c2f7048a08fc12082431a42348c69482731a56225c184830b1a2235040b18802912f08fc69082731a56090c69482f7048a3c84688804904ca186c78e480385323ca2003c0071a52200c17c8d2a9007001c69482f70602344469282811a7634f435f82731a42189c13487ff0f3220447a647a18f42200a448c24504ca187469c8d3d1a4a342423484551e3627ea17ec5df0f4e225a17dc2f7048a0bec17e8d11112235027a2c67d1d8b112c22a866d1a712246024861b04c9001e17b82451d8a3444024800704ca1794754474f8cca0a52003cec51a22058c02482f7048a3d146918f491e9634ac13982811a4234ec79e86271d52202440585f90dba1b9c3a7879d0f42350440088910c0609ac78a800700a2343c2ef80270cd207e469f82c906d53d3616c839d1a3207341a74f4b9d8a344417b82451d521b9c78e4f499d8a34440b18f4785ee09141764f459d8a34440b182f7048a0a641764f4385b23d063ff88cb10213b167628d231e420aac79fc1fd1a113c8617b8f391e413b1669283091a560a0469d8d3d0cca180435f8295100e1e6444e8ec49e7b0a5479dc6651a79029e05382929e73091430d86e704ca00441784f379002233c4044f3582b20b82799c3c3009a18741f44f318eee1e52797c3c3009a18741f54f2d847e09a2795c8cb100d11a62d28468907f22ec41f4f298dce0bca793c8a11e4b22ec3fb42558c1600dc12a4f238ce602fc1544f21862e350278fc61b0dce0bcc00882649e3b0c2c6a04f1b8c8e34f416086bf0daa2cf278cc7a11122177a4fdcd091a1e053c08e89fa9e2f166c2a785cc9e2b090402c826a9e271efc788c8d70fcd3c3e37383230e153c3668f83131a21185e14682870c2e197a785c0bf0b153c26388872f074e230446188349e0f2314782c8b310993c0e2d7855509aa1732780cabf1592193c5634edb8b5e12d421f848098eb16c476d44238846106c29b4c7398e631d429b4eff9dfe1b0c3608e809dff395435e8e569dfb0db477dc7510e9e17fa77ccec3043610ce0f98026885b10cc291842c8cdb0f0c27f861907d919ae336866b0b153bde2ac81de9deb15640f04ef391023bc646988689ddf165c27c81ff1ddb21ac775c8c30fc13ba62c981ff0b763b9e3ef88d311013b9621b84589dc7111c24345158a3614543b44ee18b620fe421f84b309013b7e3a38edd85320daa76dc3f909093b661fc8ed78b5e12ec2404ed58e9a1df2769c5af098e16742e54ed18e8e1d7a767c43f08c13b36160836a9d9706fc764c7e711ae1f42763c5ad03de1ce410483678ed2078e3f7888911bd07660f1852703b10d961b3858906c93b16332867a9d8706b40f8821a9d83184c32f4ebf83ea085275ec09f085d3aee04c81da9d73169c29d858f0b793ade53c8baf06762d5275ac591094e1162759cd3f1a7a1ad46924eb18a8e16e2757c0b1016a162a756c5f70bc601241324eab84820d5414a4ea982c60bc2753c23d04a1) (ReplayFast.packedGroup 6 0x1fd446588cf1032208c1718f3505c20d0c1a286e30dc2056c2a6872703720e8e463830d91121f62182cd25049a34bc1d08304800b001c68f80e71a5209a411e85d50fe6232c3ff881904ce0014170430585be0c1440a88bb0fee1752182c2d71a490b7e073866d1a5109a61268d2f01ce0d4c694424d81ce34a40038d1f047a09a469082b7058a0b0c6918d3f1a1e200440588bb0fee0932134c0e71a52001c68f82ff04d2348c0038d1f0baa09ac3f98d0f11960b243184269857e34fc3168f2d0ffe232c3f980e71a52001c68f824d85fe1752073c0e71a420fb43f988cb100e1ffc0038d1f047a3ab413482671a46176431740e781ce34bc1f687f31196201c0038d1f047a0adc16282c31012348a073c24d1a5634941d180e7061a001c68f823d060a348c15d8d3d1d66182c16c82df049d0c161f687f31196201c2eb82c70609175e3cc8d3e85bf0b7c3fa40e7800e347c69283ed049a34ac0738d2f07460d44183889087db093469580071a3e0c1c2ea40e786a2093469580071a3e08f41b08d23060e17543f988cb100e175c1268d2b000e347c1838d230baa1fcc465823d058a0fb469040e381c6003c073430f9a56001c1838d1e861b093469580071a3e0c341878d11129e35023bac7750e39253e1258b38901334fc68788018cd22c7a2eac0071a3e08f469c426b80b208f42ea826b0ba61764127894f163d175611e87ff1002232c46787f31012093c2ea8b1e9a73093c3058d3c98c3018c29b4c5f8e821d6a59cc163064a3ca258fc0ad052d27ee2cd850492c7182c753494f9e561fca45bc24b063e1b9c178484190fa21022ebc5d7052922761fd84309007058c021818e8ff31ac43d446fb8d62200a2edc3fd004d093612685db1a4a093415d82b71a7e34bc37d86b904f634ea182cd0f015a0c122edcd230bb61fcc4658807060a02b468782c7058634fc69787998cd23aaa37dc5db07421fd416f82d8860b001c68f823d052e1eb43348355060a34fa126c24d11961fcc2edc0071a3e08f418c8d41063e34f4305824f04a23c34014803902c61e6469c4319847a183c18a824e849b34840038d1f047a1ffc403831905ee0c7418f8d111a8200dc12687f7117622842ed8d2307da0d5437d8d2e8c6334fc31686690c611bee0038d1f0c1e08f469e8665129e22722edcf3f000e347c11e8d25006e09343fc88ab116e1fdc45d88a10fea233c409860f016634f444e82bf058234bc68783a100b20b5c13581190bb2176c33f86fb089613d406f80471a71227669e8d3f1d661ea6330867a86333484692824b06320bb417886e71a82001c68f860f06a208f41f68d2306c234bc1d083151122093a1f6c8070ffe0a5414985d9000609aa18cc8071a4a092c0038d1f047a0074008802502c6344401b87a9113a0bbc2f286dd0dce3504307831904a61fdc3fc88bb1156228445b80071a3e0c643078d3d07da19fa0bfc4f502fd22761a880071a3e344401b823d052a348c1b08d2f1e1a0e8412687f5119e204c16b811903fa342414c80dc8f53001c68f87ff1a4208f42ec826b00b21ea468748918fee22ec413c82b06f11eb611e82928f5334f433286611a460b0469f479d8aa214da3ccc4ff032d1e5e11e824c8cdb001c17f8d1e8063012c33640079a4a001c1398d2b074a09dc69d80311a4634f433286bf0c020bea148c1f903ee009a02dc38706c9001e0188d231a42001c1408d3b0c4e016c3188799113a349469e86bf0c0219ea02dc0311e76348a003c0311a460904690805b1a560a4469782690ffe1e644138d250746001c1aa83788c6309043ff880704d618be00182968523016c69580311a42348c120829104d234943ff879910223acc1afc3a505b10a460188d23048218bc79e863105220d7a318c0311a4609043cb862f80b600c46908d2310121e744008f1513f50d7e0188d230482253a02dcd210c5a34fc0188d230482016c00180ad04ce343c400879d10123cf41aa82c91a5d016e690862d1a7e17640188d2304820a5c404879d1002099c02c8d0f059234bc69080311a4609042ec829710121e74400826700b601644038799104220441af862f0c6234ac0038d2518c2317c1d182d7068a0d0c2a6851d10e21eb43df812f01860ac21afcd210c5a34fc2ec80311a4609041af8295052e0d5405689fb1a5d0d7e6928d2b074a34843168d3f0c5e18c42ec80311a4609040038c6118be201c40487990f3a208440083450686099c2a6805b0a3a21cc3d488db1a3222441aa835f1a861dac6978777075a2ce24a7c297015a27ea473c5a50eb5224669283a50062348c1208007052a201c3cc882706f11e5e79d82968baf19a469f40a38f2e002a018cd25006234ac1d285d70f321ffc0518ead1a41028e44880a3165e09dc69d8d2505761ae469f48918146349444880b3017234240a78d0f023a27e2448c5d70f321ffc44886af0146001c692824505520d4416c88130f3a20a41bc48918cde34fc36a82771a4208fc31682688baf20442eb8d25016602e46848d0f023a0b5a2ebc8110bae09740518d2505b20b5c759811905820374687811d1a11175e0518007162d05660fb8368814734940188d2b074a028c16082b91d66348416c8f411d59028e69280311a560e941558d0904ae001c687814f023a0b5c40887990ffe3ab469082770576)) (q (ReplayFast.packedGroup 6 0x9247914ed38aaa3b4a761c5b51d8540860d381da843716d410d501f86f6402280ec2050ad211ca758c5470b4e06fc7908eb0a03710fc23250199efa1caa1eec4eb0e060f72336c71b0cd91a6638186fd0d313f8e0bc8fe28ec31c143b0501783ba07840c18f829a2316d468850158b5e167426385cc912716bc44947f787e23b9420987f710b1404e3ff84109033169c40c484d9166145c42684148e5b3e14396501181ee03f401345bd8b4e16f2807c533086140360df83a30e5d402e21f859d096a1182804c5ad033e081a803c4ab0d9140163a287430bfd212e461884aa0073c840db483b8e8221aa3f2c83b0fc93efe2cf8fbe9ecf167c7b350018352087404d81da9f871d047e14fff8e820e647db4ffd8b5e167c3c685ce9ff71cbc45e88d591ae16ac46a87689ec316bc7b04d238b66348a7fcc5931fef1ce40f683831a3f347c287850d06cd3fd60658d5a9fe708740d485b50206054c109808501223fc60f884329fdf08740d485b5020a131410985870d42120a7b3c5af044a3d9a7f6c5450e720e0c68f4f5f8aa63d7a7f5c1c1108d3fa606b802689f3139c27c4fe78b6a167c2ab82210b9d3f960ba85971fc71bdc3ec4fe189b208c22ebc5ad0bad1f9e2d683a7106220d446b88c30fce23041038fdf8a361cba7eec3f108293f6e0e087be9f4316647d04fd984563c0a7ebc24506613f561e58410903b20743d1c00b10fa1e8a7e5c7471f953f4e2c981e71e7f16b479f4f5f8e0e3d7a7e8c19f0375141627585a30a093f3e0fc8fcd8886162a7e5c3951f6d3f264fc80cb164d3f1e39386f10ebd3f16273816d09f53f0e1bd8fb69f8314cc0ed48b19e0a1f5a42fc72f0d1222c446247c790761f1a0e0c8d710bd06de0e0850f036d3efe3c68f7685cb16bc11082e49f6f16cc7db4fbd899211a27ddc4e70a7e05f437b859709f534fe2758d3e9f73032c248813082b713ac0ad4fb78f061a7c3be48b18d9220de45988b08a03169c41b43dd87ba14027dac7050ebd228e27585a30e0e228a7b5c5411ed53d7e27585a31ebd3ece25e8c74906f20dc7b44fb18b4a1d7a7d7c7391f5b0e0c1b3c5ab06cd3e562a68f949dd706e42cc80cb0fab1f5477581fe9f573e143954fa98de21d6a7d3c18d030a009a7d2c0790c9e10527d1c5a30ebd3e8606581fe9f3f1e3c1d94f9d8de21d627cdc43f0b153e662a2862f9d721bdc3174f97830e009a7cac1bb07461caa7c9c59702ee067c3ec4f919ea21c9a1b3c367040d3e3e2a981dc9ee716cc3c38f729f1b10fc27245d7840e175c1d34f8b81d234ea7c4c09b1de93e1e2d787931ecd3e1677888be9f07024404280269f031e3c1dc4f7f89ce0f2c27b46a38d463dea7becb39117921c646b88710a393dee38c871b0bfd20de41b83a68a0b154c2824f798de21caa7bbc5af09a615542e54839907620e27bac8dd10c722cc4314f738e821dea7b8c079037d3dbe3838f6d8b461d6a7b5c17703753da62a285930b793d9e26c85d09d9b3b347564f658f223d8275fc5b5072e3afa7b1c7851ec3167c2e74f5f831614127aec5491eb7193c39745b98a8612ac2dc4f599d5e009a7abc07908293d563a1875a9ea713142424f518a2e1052449c59d099a172a412c8250bbe22ac4494f4f86f60eca7a6c3cb1c153d262da8f489e97150c25685ba9e930e2475f48198b2620627a3c10304753d162bb85890ebd27ee27589fa9e7f20640cf888b040e1fc641d87f09e7b167426785cc9e770c5471d4f358b26151c40c81bb1e43220c78fc8c30fa91e6646b87989e3b167c78dc7470eb517562ea88d49e2f16d41c98ebe9e1b16d4172c39305c93b262d98391042a16243bd4d219a421f9a762c74b0e9217fa759c043031e007407246ef89de1d243774ead8b661d341cb87809d5713ac2d085049a8713ac2824d3f87b6140269ecdff074a379269dc0c3029522262758500910f222444342ed82c60bb269cc6310fa534be76481ba9a5716cc1cc877a9a531a8c35385fe9a4b01e42094d238d3e1de234cc6950d3217fa68fc5ab1a3d348646b887e8f3316ac3cc4d1f8b7a21fc46b87998fce23543cc4d1183e603dc10947d98a82139c3ec4837910e222441b4d0f90fe2ce646b88d49123046c0ff486b8b4a1d72434c2a70bfd20662a385bc9013032c03c8d06900f105c3ffc8690fef234c42447ef918621aa3efc59709ce14ec27d8ef31d711f6627d81bb0f5b21a446987d28f33081c28d87688dc721a446987e88cdb18cc3bc464391121fba318c8d30fbd18be39585dd910e222446345d78fce175646b8830860b1f9c46b87dc85cb06a475f42df8b5e3c5a134c3f1082509460f98214849b00e4128415b8b420f6c28140e7868215340df4009888e3b62003c6430c8214da002c2691a4a093469780e71a52001c68f823d05be0014690815b1a7617543f987f51196233c403881910260c1417280090f5a348c15d8d3f0d720e8416c430585be34940038d1f02b634ec2ea87f7117622843f988cb1032201c0028d2104d2039c694823d0bba0a5469182bb1a7e1ae479a8d1105be00146908305023209a469280071a3e08f414a8d230572343c08e8d09008602cc06f844b1a7a0fb6305867c82b70b7c0028d2102b609ec6954345853a17fa0adc24d1a5e34941d0864705be09a40738d29000e347c11e85d50fe6) (ReplayFast.packedGroup 6 0x413c27d50fb843643e6084810f004d43de25b843f20ad42ae855875ea1eb12dc76750f384de01aa878cd210b7543be04c81d8a1db11dc09086c8a1d7148c29981de8f971f2c00550e983360812873c61d0621437686e84f8a1cb218c44250e383520782870c51908e5437e2468ef8a1bb0f2421750db8c8e1c9a86cc68908ee11d428c90d78ad2081286ac3c909f1017e02f8288a1a70f243788888a1a318c40ff50cf9e423bba866c531090d432e0659090a0e301e483848cd87b62332864c37b040d431e2c2875ea18b0f2422c50c390c623743b648078796165440384f8a18303bc4474fab9f5613ea85fc6830ecd42f61c19008a177011c1f450b988e23dd43b350b7833e03bc0dc90b59e3e22e2859c51b1d6142c629a8214a15f0fc407790af117140a681484faa15f212c20a50ad8de213da83ac54b0de214241e4841720ea104a855c58508cd42a60cf854d086e03bc10287eb0fda216478f8863037611cc0b685171ef2350a853c85b0fc542962b581fe9a571d0469550978e22425a851c0a1214300640c7509f90c61fb284ed0050b153f163788fc4a1370cfc0dd90998a361caa84bc6890ecd42561e48460a12716142328461008e0faa848c5990c62214c0ff856908b1423e22085fea11b3eec37b8faaa1171104230508988e2421e2b38766a10b15ac3b45083854a0daa840c09707be10aa45dc54f1175226643d8898a0ff1c443b3507d83ea086a83dc03d014141e600e818e8fff1ffc27b48b98fd6218445c507787de3b6a83ac5190e4a06fa839c519082541c62a3864f082e105428c8517037213d4393506f8e7241b63888768a0d70fe4240506987e211ca42ac8551131419e02083e6a0cb230c05050638c9e3e42830c6b90829417e0838482a0bb0f6c234505b820e054a82cc19f03ce081282bc6a10905415677984f6a0a7164c2de81e710fe3c441024305860a0812828cd0f0b79413e77888810b79115e1e584f908ae413642d886ca06f163c37b9036a09713e47789049910216ea809c5950796404c27c5047835a009a822c587090d410e422840909f1410603681b8a07f18641f4503d818603a40a6503b887e11fa81cc56908e540de2dd8ef309f540d62848f33066d40ce1ae882e8f471e8c439451d8e421472818c61507d140be3588470a05b15446a1502b9e3e21642a68fdf1ed540a63d681b89fdb3fb43934f698c9e105a7a5c8591e963da41e486f10a11408e026861d04c940763a0877aa02f17742e04fed8a2e10427b4c64f0e613d4e788887f0b813d2e42588590c9e104428b872e9e6b1d043bc4ef9886e11c2777c59320453ba64448d43031a0fa2763c04b07d12c7e344847091af18541f248d384be097418848d180fa233e3cd87b0919b0fe421448cb9e422062461c03d0082140a460c0610a6d22ee2cd85ca917316a480e48b38aa6405a455c5a71e6922962da8ef8913f139c777489b8b4e3ba244ac1ef1fd9223e1c18ec6911b16c47a9487d8b4e3d2a126c61104991fe62d38f68848318043fc423f847e2c7a053c241014d1d3e120874e84ab08f412a42098b5a0822133c23f04cd17062d385c085c7090c17142e184860b8214bc241052d0a4e1208292852b090414a43d5877a0f521ebc3bd07ad0f661de83d8849f08f412744738b5211ca27dc4e709f513de27384f68b7f169c2df47698b561da2102c5ad0409082e2d6820a8ed716ac3b547678b561d9a3b7c5ab0edd11e62d4847888ef16a423b44718b5211c223ac5a908e9094e11e82528f3f22ec3cf47b391761eca39fc8cf0e7d215646788548f37233c3cd4829919e20a23e7c8cf0f9d1fd646787f490f7233c44f485b9166216a3e2c8b30f892116461884482bb230c0ae485991862302428c8d310a11e9646987a490a7234c42c482f91ae214a3e4c8d70f911f2e41787ca90f320bc44d4843905e210a21ec87d08791ef643e87bc8f6b21f43da4875915621d22efc8cb0bbd028e46580a290ef232c452482d919620b23dcc8cb0f711cfe466873e90eb234439f471791721c5a2efc88d0bbd21ce44a85de90ab223c2ef456d90f615b2429c8770ad9214643c856c8a3b21d428e484590e6147221ec85308791f36428843c8f97215421e43f7908a0fda0aec7cd02b91f263e4815c8f4b1f2c0ae400b8f4a002a3cfc79f0015409e3888fad8e7207bc7d650258c4e09b611f826c8b73169c2dc42078b5a081a811c5470b77169c2dd416782ce0bc269fc5510b4234fa3b6c5ab0ed90f762d183dc8cdb16cc3364f3d8b5e3cf27b3c78d1ecd40062ac90009f6f1d047db42518b6a09427c3c22f1f0d0bb612582ec9ec716cc7b14f658b5e3d92400c24110013c3e30d8f0e9e53092c7944f3986463ce276ac5b31da93b8e2d88ee284cb091413243e587860f921f5c3c307d505ae278816a8ba316bc2e845cf8b5e173a2e6c5af0b99172e2d785ca8a1313ac284450389d6140a283c4eb0a0d11261e3844887cf0f0c1f343e987860fa2240c5b109010aa612482a8890716c4241447f8b6211fa242c5b10909121e2d884868f0316cc3c047798b661de23bec5b30ef90bce12582f285eb092c17a42f184960bc2177c24b05dd3aa61258ea8843316d410c42138b6a084a10ac5b50429085e2da82168ef716cc3bd477f8b661dfa80ac55520291bbe38c86ee9e47))) (q (q (ReplayFast.packedGroup 6 0x390432f91958bda1c2a8c9c0492323186c132518197421c448c0518f97aa1bdc5a851898a8a46228c6ca8722ce2a128c0cb45173646045cc4d2f833e34bc804518b8aba16f28c4c53f0a9a2a8a8c3c59509f5461631b86350a6d460e35682ce9e77163c27d4e7b8942201a54dce7b189215142a68549153539ee29d85410a7a2a6a624caa70a8e3122720c6130eb137ee6fd83031e7537ee73d8e409b97372c6fd51818dee459a7cccf990b75372e1818dcaa2cf163c7d54dfba2ce37ea8bfc6f70b2a3eaa8bec3cb09f1406680c8768a2f71c445ed51798e223eaa8bbc72b22eb17742dd51738e2229ea8b8c71117c145b62a688591e3e1cbc28d81baa2d3067c56e4293815a0a4a8b3c2ff1ba5372e18a8dca9cf70bfc73d5143870e3b72899c299055942de26685d0a12715542e74ef38a4e0852527cd451a1a049c6bd4a4d87f212f42184a2d896216fa4ffc54511351d863b08b2a904f05d445547b38e0a1d623b0c8271646165c3d9822f044e27fc52b89e3145a1e4c0f38a591f3a1d84523817d1f7621bc1ba87e5149607fc3a380cb1de51d867df8a4d0a7a167c3c989e30ec2317c52780e307ca032c1e584a3209a35c42608a5098bf3efc2cf84cd212621aa59bc55509a6197421449ff96461ecc4138b3713fd2cf63888b3b833e3eb259bc227045e42dc2cf8793044e08bc55789f911221bc462f8b3293ff15040bb8227045e165c4ff8ab303ce067c44886f10b3e1e4478d8b3722d242f43f487eb0c623c7c0ff81b9019601e459e8ed316751ece3d98a489f33235443f4ef390d6293a52acef31f751ece8a18a550f6645b20ccc5a508c1064e0cc801103251ece5968b230f663e6459887111d7221fc59c83b306f60e243b487391641407e25380cb11353e6619c916f0a362cc47cc91668f672c8c1198119226645bc19c87b3203e2aba8b7c177115545b68a1882716462cbc596916d1ffe2cca8b6d16d155d407e0f381770b2e13ec4338f11203e0eca8b6c19f02ee3f4c455916b86f60ce41d95143904e2c8c3c78b2ea05313440a7482796562c8c8a188269123067c0f3854102ee165c81484fb10ce21bc78887e5112208128a1ca49044e08bc8b490b7955e15040bb87910b3e165c0cf89f9216e2c9403c902903721bc478f8f1b0fd6450a8b4c227155e08bc4fc91690e822cca8b4c19f0a8205dc3c8859f0b2e42dc59280791f5240a285bc19f03ce15542e590b7097607fc59480ef060942de7e4859d1da6172c5928489096a01e459483f1216d209e4138b2aa2cb05d419f88aa90d3032c062884387aa002e421800a8f970ef459c859709ce07b439c81ff105e1d9c01a80a9089e1f2a413ca55104e21a4524514784e2045416950718172009a434cb23165a05dc2cb8eb911023bc427d86f10eb245b41118eb911063c7c4fc84b102ee45a48b28b330b2e220477884fb09f218341de884b10b218c443f8b390b4e139c1d68945166240dc37990710e222c5c5928869164207b439c81ff105e1d9c06580c50d12437634386851e321f32434c94b128e05dc2cb874703ea0da41b582e905ce21a486e819b22d6086c14680b9228d437627381b910e20fbc86e48699296251c32b865b10d1437603690dd051a149c8b5516d84463ae44418f1f13f205dc8b491651666165c4408ef109f20ef4318887f0b4e06ec0db819b0a3606740d0806d00e62514598902b0c8e45b4590838922d60a328b6cb390b2e139c0f6873903fe20bc3b380cb018a1f2e34486850f9545ae3a381f506d60ae410d51699d72220c78f8339037644cc59884b1206e459e1a38b16a2cb3ae42cb817711023bc427d86f11e9f1e1c3ac482784662cb42cb8eb911023bc441384fb02ee2922413ca4902322c8c0bb913311560ce43d98b330f0e2abc7a78fd28f673ae44418f1f02ee06e44408ef10b2e13e401788ab10fe3c442d384e716622abc7dd872103ce08144388053081201f43d98ff7104d458e08a8486a2c306fc17e806f00153b9e7738818a2bf130435086d8a2bb15cc2e5515b867e3e628acc4b70905455e1e3858aa2ab21e40055153870e0eca8a8c58f0b75453e29a821aa0e312c4838514d871e3dca8a5c04504c94526388872aa28f023c04b8026a28b195c32d85fea28742f4590514184de0a1a89fc87310820f5289ec74d06d144ee33785fea1af03bc86b8474a1bb01b40da90dca2730a9c1b5513781de04ba89ac0ef040942f60f790bca267067c4fc8223155d295652a8a530a8e2cfa52ac5410a762952898c02703e6042c109512f8c9e152438885ab086e0fc4344847110c2218c88a88dd0ac61d9a896c1e7040d3c1e2088f070e4d44ae0779068a09b1654772904d09ed44a627b8f859f0a1c9a6acc3cb1ab1449e4178856a113218446d9088a22b216442588450e5e10540cd8339222944963f88208a247211446d50e1a1c20812890c40102263b6a6bccfb90d6a116a6b9c3cb0c9e35cc46b8d78a23f3c6441546998e82168c2a98d430d321de429a81db03ba0a14369511d9dce16f288dc8c7110e16f288cc0ef1b01445e3a68780a22b01b40f051138e821d7a888c3f908fd443e04581ab03b544362b3845aa21721644258feca21310dc417510789a21b6a882c04707cd440e29a81dca20303bc10450ff87e23be287ec58f0a76127c1e5904aa09f) (ReplayFast.packedGroup 6 0x8bc113834d068e0ce43fb50a98fda218c3f585ad23e51fde45d84890a9e166c52d8a010a9a46c48548b531eee224c2608b4916962d3403c80cb0b321fda854c8bb0912153c2cd91f716923b4c25d8b4b21522d328fbc54d0c9e01e40df88b1082d47d623d91ef075e22ec1178227069a0d1c19c8a5b157228048d881bb03ce1f443e98f110c6208147d080ef169612d45a651f381de0fc4422856108e543463f480cb0b3243420ddc54d037547c62b38470a3df11ec8f6c54f1ec947ae2a7859b23cb22248f28d42a3d307d411951e79a8622240b191e58096063a8f1c5750aee0daa8f0c299055d085e1118216a3bf135c32e84308efb1a7c3bf877d0a4a1c6c2ba85031a8618647624217842e40428eec34716a1476e06584a3025d476676191d7043622942c384010901475e29981af090247562238026a3a7121424185330b0e086a8e5c55102b546ce25480cb1acd085e1c681032366085c8e585270aee474602180470a05473e3278ea0a0232a9c80851cda00a1d72808d01108672a9c10c8217035e10ca8e5caa72366040c0d78217029607cc0498026a3933dec3bf51c781f203fc01351bb8126021c01350cfa19e3daa8d6c77b0d471a8c3be519f8a8e16f243cc09d02a51f2e32988790ff911ee23d834d068e1f2c52d519b844646ca8ccc233232f1e3c8dd50498796163c772885320912a6639c8f988f972a6423d83470f962d428c7c1f5042d46362bb8edea303149c299842e8f9711ec1a387cb16a93d3e4418eee8f970d1c23d8b4f0a8e169c23d83470672163c82786f112aa05dc8bc8ab91e9e2d5c388916f1032066c0ce81a110fe22043188ef109f21d641d7878f1e922d4c3e58b44a2f3067c8b7410188020404240468b8e6e1a2c3b35167813a10aa827c1770b1e151c8275019a2e629ec53587392031370e2f9870a967f02748cc4b138f1e21aa553c1f1035a0852434c4d702a911ee553886908f62a641a68347067229d45ea918f033e05d48cf4aa7954e164c1a68a9910d246242de88811de23eec5394aa788f60ce4529c19f104d28f614c82b090d311ec1a68339154e21a453c819f115521a654c8bde88f728f41a6847b154e2a6419c8869162645a44554869953211ec1a68aa7147a0ce45ef8bd906ea2e7c3a388691e92066c4554869875e088c50e886910d62f1a51fc375181d28f623d834d14f121a629d8597094e16ec4408ef11f3a13ea317c0c910d111ee54c834d0672462423d83af075618bc51f8a3d0f0e0ce41a68a99147e459c3a381f52286294a51fd1890dee165c0be8fab0f0e45ca317c1750c5e1bdc2cb8fbb1f563bc444088190f0e45c2317c17506ea18bc455819b15ae3d245cc462f96162ffc0fa8edf167d11ee19c834d153211ec31783a9235918be8c48dc322e6459c1c48a3f0c5e28f28b3d19722e6462437b817d06ea46326e1c39107160dd45194db59102206223dd17908f60d34539447b869a2a648bc83b5234a0dd423d8b0b1b6a2ffa23dc34d23362a648b39179076a05d48d291c7023208cc8238f730e8246042bb85a50a6a1df410d8bd70962370c23d84e0a38f45e48e383b4a3030d1c8238f730b4a1c648c051c7942e088c56b51818e821df43ac870b0cb2186c36d9181056a0abc1458147016646f601d80dea34b0e743b0518185760aba8bcd167069a2a6419c91890dee165c0be8fab0e1a3dca8b3c339069a2a648c48347233645e437b817d230229d48b99166a3033eec77888bf10de1eac0be86f72312426a8bcd18906720e745398ad702ea36ac1ba91810ec236d60fa8ede95330d341a3833915320ebc11391a51b6a471c8de8a3115ae2b7c2a681750dee165c8bc51c7a37a46948e3854d033e05d40dd87d10fa63c447788fbb17b645ec2cf90bd17323c6c3788f94a38f45cc539908d8a7e42328e2c29906c936d61a3834d1b6a296a8e1c5850ef936d61a38a99044e46c46da8b4ea37f1a243b651bd8b3e411a8dac1f705e146c60cf8ab89b6b05dc2cb8339068e0d3454c83af234a153411381bb0fa21f4c788863115720d1c8cd8a99075e08bc0f3820503fe280408e8db4a34b2d541138aa70b3e29e48d2874723570dd45cf51a5a2d21d6c3788bd9233f165c3ec50478e821d72553c17502fa2a9a54cc791153140be0d79046963f128421b83f1163d115e2508437205e115a54cc347069a466c54c8a79233e46ac5c251a38206085a8cfc34d23362a648d28a78a29b16748cf4aa586ea2bb254cc34d0672468c8d88a99232e2a947b2852522992a960be85970dee2a928cbc37515092a9629f91c295331e448de91b1069a0d1c8da8aa5236e2a64327859f232e3c6a8dad1a302fa165c29f834d236246fc19c91b5238745cc7d551c1898617428dfc6f11e3946f63c991bb870e0ed2764c78b1d9146e67a485271ec946de2aa8f64a36b1d341c5877b0a4a3d928d9c38d2163040c10c4ec9a162173c29285271d9146c68d1919b0f2246aa8d7c55509aa10c2858c5770aea0e4485883910ef546b68cd91ab82ea36aa8d4c38d0431469e34f86d2a16f167485b51a38f22468c8cd834d068e469a396c53f0e5a13ea8d3ca5b234b05dc6d551a3868e2d3a7c3c59f1f0d465e8cb8e20a343079c804519f899e17428cec59f0ba1466e1a683470325361e0908d86a333197426b842ca32f)) (q (ReplayFast.packedGroup 6 0x198430585b10b5e04640a1814718b6337c016805300fa1acc236867d093e2fea43dc257055d21de6318c991a0233cc212c4ff084920a602c826c8d1f18b413642fb84ae0abc12b8c6d0b6616d46648cc10d1e0a6414e82fb10520e741d0839b198520a66648cc719821afc16c881510261e8443d88290482332a414c2c10576320c65e805920490bee17b85b5245e32f415d82b70572332c6618c830cc21ad41d082d9199a2044409887710520bec348846d198a1b441bc838315b50bee2e982faa45f16c42d99231190648bc66586330d5a1b34666522f8d6a18b49175231816616c42da82bd0582330c66583a10d6a18b416c88150f4209b40288055022e04dc62b522f8b6216bc02c8f41023204840928c57198a109c27186d119991a3e12b85b30b6a2b7c6608cc918da16c42d9868f19960afc16082bb1986320c65e83a100b2099c44b881105ae03bc5e9468f816616c42da86610d6a48bc65e862d0d1e229c43b87a1102209b416d805100b2046408b8c82a45f16c42d982b919062f4c64d80ef08da287c0a38cc4a45b079c2c981fea457077c11a522990fe454629d9150a44f16bc2da8236a44b00cc3cb45cf8aae173a911cec3075a084a910c0331d4d487e79983e900820a3a90ec4211e65486e02c86271e830b6c7a0826c9b6f486c6db83131c6d486e18082ff1b5d468e1c691a29e7b155c1158f3c9ea703bc24d8f53041148661f8849308e5468e11191a2a42f08a41d84c418a8a150c62052158dce0bc20adc03b026e056a34dc69b07fe11fa84ec5a521391096212861500820faa89bc491226d484e27d8eed1f4148462a184930b75483e2a185c08df7180437d510b8a1614642dd8d21040d43962a4864f2215237624c868911ba1d9c28685170b76439423848dd91ba237c431888708e2142c2dd520d8aa602440c481daa417150c2558f989cff010430a842507d139f673f8e530d7e39f2904ce231bde1afc70e52078b46169418852058492091415752038f0e0ecc8fd847aa40318643ac5049893e41228ffc61b06521c2a8fec01101bd47ee2d18a4ca3ef0cdc8fac16305e947be00680190321477600583b2a2eb181c1275161868e0eca859c7c7111541ce10f82149f5f12d42e5422d845a3d92779c47b076529363c39046919b43c4102470f8b461c3a3fbd1750e5d1c3e38187568c6b010c0cb46238b36153c2e7447d8c6a1c7222ec76322e629e221cc5450b79002e1a3834d0016296a1d5c65d1499085e2c885ba82e71d4c2c5400b868e085c0058a0082df011c0adc0af01bd002e3fb91dd1032220c78f88591102214c2c9847d0a8e056c23d84f3068e0ce45aa895512b22ae44668faf1696032c005816d02de05cc83983c91d6a117433184390c461bc438783ab0b461d7c6a185891de541ce279859310322204441895512b23ebc5a5800b02da21642d190b28017032c318800b21953ebe40c88831e3e212c42c85930a8e41ca466c4890962129c256849b16a62d2c5a488cd169911f60ad87f723ba11ec1a3833907520ebc5aa8ab9044628047d784890962129c256849b16a62d2c5a48b4d0cba1b642a883db085211f47704faf9032220c78f884b10b2164c2a38faf169641ce2d09073216605b40dd81b70a3601e43958b490de234fa839c54707920f6c5a4807920e63ac2859c5470a0614242a886f116921cac03c90b29f5f206444587c71106216444086310b2625644aa854709e6032c38783c9001605b47d786f10e561c34388901d16ad002e78f81bb03fe45b40db819d034207ac302807300f2002a7d7c5090a0e15dc293855104362d24074807923b51c3e065881911063c7c42c888110a6164c4ac89550a8e432c75a845d02de05cc33184391f3a188e398872b0c02146c311870f22c13de63a3858a87af02cc06f400b80160f5a42ac8550ca53dce123824505151df632391808d4701240268502842f1a8c0ad847b068e256c4ab8ab90722085a351c7f723ba151c0ad847b068e0ce45aa8ab916ae2064388888310b21cac378919b0a4e066c455816d0aeb168c6a1415ba3ea47bc10087f723ba11ec1a683470672296c8d8857516921a8c0ad8b4a8d472d242c885510672168c1ee877d16ae0e3c3a0895712b61a8c7b9477d8a8a1c447fb85bd168a220c78d88591ef115d623d83470aea2d2c3fb91dd069a296c10091b123de151419c81e7115620640b6887f11063c4478f8205037e03a4036807914021df40a780d9162d1df62d08545091213447a58b528aeb1fdc8ee834d068e296c10091b123ea47bc2a2847b06720e742c8849f0b7a3ac444180791e3e28040dd816d0aea47dc0f383b503fa1df4734ce69028e35a23becb5312ae256c16e88130efa20a45ab87111f5e0de22bac201236215142c885bd11063c7c0dd816d093e405c7a5870d0e2215d45ab877b23ef0dec7e951f58fee47748f78347067247d48fb8b49202e1c443c38b56a3ef0d1c100834d14b646c41d587f723ba47bc23d833902b647dc5a5415b8aa2056c8fcc16d115547de2a88201236215142c885bd1106216478f81bb02da168c6a186f10e561c343888f7316ad405e2a284ab202e3d6a8fac3470f1e2d4a8f9c787171d47be1a38b54919b19742a888cc8fef0d1c5aa91ef044e0d1c55c81e708f6166c2a791f502da140c1e491ef075e) (ReplayFast.packedGroup 6 0x109c12a8cc10c1e029c1ce8cab0286051c11c803705f63234162828c806f0c9c34184890daa122419382550292029c01b85b10afa15ec2bc856f0cb219543af86ff07da0db4648824b0bfe008400a83c308c2038409c831a87db09542bd856f064e1d7c37f86550cb233040a485b104920a9c15e85ff06370c6c2368984864f09544f9860e852b240c48e8fd3129909562bd856f0ebe095408c85af0b660e741a585b5046a32ec3ca86af029215f42bd831f052a0da41b68c9d057e0af46508cb719020c8e31680591e8109561ce85af0b660d2c2da823519761e5435780a7006e0bdc2bd856f01c6112c3af8cb306520cac64d8c950c1609547938680852b15f42bd8369056e0db20a4c39d0b6a16cc1cd81488473337c1d28ce8829305241ce867d194d05261ce85af0b6a21dc66040a7814e109c14a80a702920e7418d8c8f064632c42be857b064e0c8411c4327991e0b0c143431b990e0e94642429598b6029e053857d0af60a541b4831d10f631ac0fe8c94852b0a54053839d05ee14ac29685b30b5e14bc290867d194e31cc66192270066046466e8cf10f521e5a14ac0a7073a15f42bd831b064e0da41f640a78292029c193829518ce07f463f4295814e0c6c1ce857d0af608e62d985b507360af41b640a7873a052417b85b30b6a029c6338c6d0736109415e82c906a21fcc6378c7b1e5619a414a40a78f4216bc2da80a710ee3202053c03305ee16cc2da87970fe60e6c44b8f2b057a0b241618351014e327c6678cd9047201fc62c47a18b6616d464d8c8307360af416482c306a232fc6658cbd014e202c3d0823900fe315a11cc5af0b6a075409e823887db14ac296852f0a4219f463981fd192d05260a483ed10f70e7443d41498292183a655c39d244d27f60f790088da31524824414987da33040748148864716bc29785b50a4248aa0a4c39d195608f491381490da20a0c0a74149847a489c2d985af0a5e16d429089fd06460cb41cd8235198e0522655c39d047a489c66292270b5e16d46554cc78af615f415f836c998b053c368828e9983316c658ccdd074a339a655c099046927f62bd856f0ebd0fb665d80e907da054421382f70af615bc4f986cf0da232cc3af8cb719620ca41208c9b1e4e45d24f9c39d04790fb663580370b5e16d421383ed19420dec08e89f313fa3f4c1a589e29933034c0134c918af615e434b8674991f04f49134c8d8d9a08f2645c29d055d19f633e85b30b6a32265678c7d976231e61c18b9098ef212c7ee4c71833e4032634c7fd18cb1e9c33d41498daa05240ef46d982921b62631c257055931760618bfa98b70e841cf8cda982b092c13791f50bf2009a43dc5af0b6a21de1a58234908309c4144435b86b640ca414c54318291ea63fa881305b61abc3ca467d8b6a19f4347c38106fe2b3233ec5b30b6a2e841be8ade8c1f33b41d28ce4806f095c01b84db81860ad2213cca1074a32921f6cca10742329a17dcce3074a33aa03fc0550d1d01460568296806f095c15a825705f619f403f803705ee00b43cb87f3112e1fd440982af0166014218cc05504d908f62d985af0f2901462d985af00a20b5c16d839d0d5e0c643ca8d0480a316c42da8119024204b411e811705820ae4028826719ad08f62d985af191e322418c82d9073a32443678794806f095c157807f0cfa0bec12b82f7056a00dc3fa881305ee08f408c82db006e1fcc44b831918ca050c65b423d85ee16c42d7823d05b21abc01b87f3112e0c646328cff0d7e1b0467e8cf7084e138a18cc6af0b6216cc33782bb0d5a0b0430f863306321afc646882919a90c6666988291915093640d87f280ff0bdc17d867d17f6183c43d807f049a0c6416c823d85320e741d083a504790c6635a84db18c5093608c83ed05b61ad4631423d8b6616d41cd85af0b6a329c62e87a919cd00de11e824d0f2e093c18c80370c0e21da3d4c1d504710fb608c814507da0b6a26dc5b10b5e1abc35a86b907da138c2138cfa80ff0bdc307807f07da0b6416d8121025a32241d082bd19dd0fb635d86b519e901fe17b802d0f2e1ff43d387fb0f6a2104059860f07da10143e5807f09b6046409d82db00fa1ad40298c8c89b70bdc01687970ffa1e9c2d885af09c21abc26d860b0f51136e67d86d11a0501fe01685b10b6a112c06c845f00fe0b6c03e86b500a2014c62d407f805a16c42d785b50242136c11b8233073a06c416c807f0d6a014462dc1171919136e6598cab0c160f521f6c5b10b5e16d426d844b01b2138c35782d9073a08dc659866107d9136e2d885af09ba136c357811905b51f2e30386b90c421f2c1274c538232037a307c23d102a3c941268797049e00b401b86070c1e21de305887719f52fee12b82b4884b1e5c127860f18fa181c63c861118ee00b401b8c53084a31a233ec257055e19f466e82fb05ee3384305824f0fe6225c15e82b7057e32146688ce300b21a3a33ec57d0af60dec76e887b05f60bdc6388ce10c16093c3f988970cfa334479682670c5a016467182c1190919f617b8ce10c16093c3fe87a70b6216d415d82b919c6321433e8bfb15aa16c42d9838317a52fee2d9846d19be2fec1c180ef1942051c50f4bfb8b6616d456f86610d1219ea33ec2f70c16093c3fe87a70ff61ed42da8acd194219f45fd80ef14192fee2d88b968cfb)))) (q (q (q (ReplayFast.packedGroup 6 0x498e1858726a4c3191c37887269fab12847ea5255a4aa2a4a92fc16d066d49762aa84bb0b95496e79982ae9fdb13dc4368ef11e0a22fc7f64ec98e9a3b241b586738ce6112292cc4911dc9495e4258410a4ab0f2c46b5253892211ca895c4a3086e44aa928c711111d27ee2a789faa49f15541fc84bb0855176e1e285daa49b1e343ae524b88162112924c33f168d45f62ca864f22fa31247788517117e3d72692c4a31a49491e2a791d12205434e1a78e028e632164425873121a61042842c3410a9a1c441c09084a48b1a8436a4f139e2604c246bce0b11ae3842426cc71109a1f5a695c5ad1a55144628888509a5710dc07784911a560814288924390a21fa2685cd091a16172468352418986040291fcc2d0c9e304a91ec38117c148ee38286ff1a5148e63818d429a073c4459c8d02a46f1c0c3af5235897e31d2919c7410f061d72035c40100d548c68138c38981348c45f88381181148c61be8383187148be1898e3c99df17bc2fc871d19dd17de12385f6a457179c2f7865e8be317a42f88247048a197c1444fab8a7e3eaa911c56708b147de12b82af056e0a22434c09b10d147d623d83b8a3ab2ce43b650e7809a439a1f2c3e707ca3ccc0208615051d2a161e58a84a32701e468e518fa4020f92842c72b117a3c4459c90852011460e12e8336a2ff1a1c78c5167897e416a8adc257066d44368fb833085e7058c17951038a9e27ec81f846c8843108446183e8a203091412482aca0d70a3c8a2906aa1e72ce4836508197360e0c5f04e79860239e2839c7071d7941ae14782870c723b0282fcf7d1eb940c620f9030a0ab058c18e82f0a09711ec1d8436186c20ab27c8c5490c9e12847c85049833e3e52743c26f05153a0607784729caf395c74086b91d0d40de30c8047062140d60cf91349d13396c74486b91d090ede3c483b6875715441d5503380da054a812c48d042d40862008486a03b1314350905ea027044c013500d8b0e12027f1c5450b221bdc7714fc1972601e45064faf84c20ad202fc60f04ae017c0504f61870641ba66bc3391f3d12f625e8cd69eb71c445f24f4196a63cfe2a285bd1106216478f909a9e5b26544cc80269e4f081407484869dff0f2c7484ee3893e0f2c82a85ba9dbb120c24383f909c93b262d9874d1e160daa46ac33f11a93af66a185512069370e2f18dc29d2b0914197425f84be0cda73eca77067e2d4a73dc8c303b534f619e834114c1330e327911499770df45d0468f8d1e32ec57748d59986146c46a45d78702175c2878f089a5710dc0778205213e11ca680cd011bc520c60cf8711106234167888b391a090cd637883349a43157488648d58b2a3f8a418c3410a9a22f43e8872b062e15e22ebc71107020e9c2eb88310ad62352682c3811a0741b42b590089a03394c2e48e5a99ff3c4459c82090ad641b267ec54d06821cba638c54d18e133ee67d864f175933ee2a4859507961bdc8944cf78f0a407267ac43707e2331a679c6550cb23b12678c711176117de2f882490bee460a677c3c509da14da676c5b309d6168c3a08eae99d7033c06a802699d3154c0c1902091a7234c1474ce785ce069c0b54ce58a4a440a671c1ab00d5338607f8cdf87fa43ca66ec5231f81336e1fe806a99770df465d4cd98c2a0c4242fc559013e076a3ffc4e70b2a2142041c71110bd02063ff84108003020400080828e531ca42868730900f1284327880699af1a84888477d87921df266ac34b21dd334e19b832f0dce0bd2668c10d1dc5248e4918927004d333e0d5808d03b533361c9918e99973d842928d2a9993041c25f906a998f1c4439c8689217133163a0870f2359330e2a6817922fd330626b8878997f130c2e685230a4e12042c38212997b16548be4cbb86fe2b7a659ceff1cf9317e3c68c5e996314f473d4cab8a863d6a653c545206d201e29e8806989314f4809460f868e183a1f6c34d07d91f360d692228f93462462444e98aa242020aec4e902b91e9627487a4887b13a43e443c1878210f21fbc3c10f990efe1df83f6994316747d74c9f835241ca64ec53b0b1e412a643c1a9190d11b62a7846c845b155c1164c9b844e3b2264bc32d23250f762a883dc992b1ce41bf906c99231d1c7b746ef85d21bba647c485090610048ea4c8d8b7212ac44288370d95321e10f8f488f3b13ac3ce4c8589260fc42384c8383ea16d43a385a50b1532060fa821298ff10dc90c4c7b9a7a31ce1cf83a11bc531be1c7920298db0f0c1e2855122cd31ae1c383b098cf153c2cd888898b70f0c1e2855509aa459a1dbc38f076d316674a8e630d6a3a5a62bc711153127ce074806d029524762c4875c922f245c327890e82e70f0c1e384ed0b4605cc4444903870e07ea43dc4d70cd121de1c187690f53146c10340dd802a008406e80e5033313440cc47a18e8e1d7234ec55907860f1432e8ebc8d030e0c880467d896e06661e183c7033119a61e183c501361564215460f84ae0a3a2bec9d3139a0f2c4ed4579868206ea2b7c257066114b6388915a888f03ec223848088af0fc42cc854b079605dc27c901310ce070422b446d8b36140a212c5571ec50fb62978521013a08a40f04327868e0ec218dc5af0b6a08ca17dc5bf1a42082212ac55d0ad63cfa11cc38316410526043914081c31a7434b85fe814f022c0ef403784aa) (ReplayFast.packedGroup 6 0x341454288bd0fa215942b580e70e5d448e25585490b463d2a753c4ab0b810e8e1d18f5c9c13169476845d381324a940a5848901d2483c67f887e881722f470488c68633380c710828104f637546ed802d00aa01ec3d787b1112e1fd475385d30631039e073906d0816448a803c64f200d492e281903f1a85446e24f92649ff71a0c9404fdf90fe220c78888591fbe081a2aec7111bea1cbc2ae911a9beb1c447fd4bb386ee2d82544c37315112a161a0819f0a9216b43888d0507020d9c45e87d12012158c39780e724961faa1efca8515010006000859f1e0637d41ef80010aae10945ba859f1e061734261809903ce0d2c0f0819b177a1c441c082070fe223843b68bb90d122eca670c37306c30ddc5a2400187be0d84670800124ea1fea950c027198303e4757814a90d3026c32e8f730ab2026c660886923be02bc2ed52758ab2026c1a58f890a66477c3ca8ebba58e380a673c18119cd000667083df0002434c3fd4ce186c20f7c6708ebb06f60e04950918b86ee2d5a75dc7f910fe3c440f385450ab2026c104820701d2066c0a9814b03b61224061816d113533861ef83610002434c1ca8c7b0ff221fc78888810c62026c1ca8ebb02da07141bb922d19c2255c4ad80c3162e3b7c899825905213aee0f3855901363aec667819b034e0814074814b06ee255c4ad8ceb162d461e14c82caa1a70d2c1ca8c7a809f15640c4804e86c30d845db4e099672221c8c5436180020f7c7048df50a8a33540b685930ff222043188ef1245a2ed459280c309f61bc41a582570ade0d8463d4e0987be3d7c6fac3771691373e0a5815501d2122423940018f964af41b9837707be026c0008b95250e2c82000c3df168a15142c885bd10fe3c4466a800106723e240cd81e7073e081a000cb451ebe15142c885bd17322204778816d09f20f4c8c386f50de6026c0d881190696345400087af0f621f6c3fa82e304a637d41908dcc99770e0465d4b758b3e1e3426c85d087bf0f7c5ba859f1e0629ba5bac3df0b3e3c0c0cf854d0682373c70490d3210a341441886f10fa23f447b5816d13f62dd2869c37716f538263c290d29b9f0d042a683df0b3e3c0c6e781e71a5e05b40bb8bb51c0f1c1c4fd4dd7872a36826e7c59f1e060dec1c08bbd1b433d8c2928cf694c31bc44fd47b583ce05d469743df87be1ed43fdc37716a11ed61ef8a7514c20f7c0cf854d06821ed491e8be11a0a079c3e88d2f1ed605b44518bd48f6b0d0453083df0ff60bdc08c83951b4202746f28b2d04ae1ed26d0c3a11bc62cb4949831d114636846bfc17717a91fee1ef87cb86e62e6a3dacdff1b9e345c01687970ff61ed403e805500a6375c6bf827b058e381c3e58e0887bf49d41ef92cf86ee296a966c37714c949d693a83df25214b2e78892c983ce0822963c3a51be54a469558a48a4eb0f7c4c3503381d23b824c3c37314d50f7e5309275130e4b1c3fc83412516067c1ef882722de2e1a1efc545068249d41ef879521a50f7e4418f1f1fa205b42d185510a060f7c8e5819f037e01b443f8f1109ae4a44819815302aa0dec0f280af1dbe0392963c7f9068215140cf888310b23c7c7e8816d258a209c8b78b4ea58b0e543a383dd0b4615446a185030de21bf41e1872b0e1a1e0469492c3849609241b2498794c249d44c392c30f2a3f4c1d08df2a5871fe426b8545068221fc4418f111e3e079c81949878ff20d042a2819f10fe220c7888f1f1fa206fc0b6806d1146261c0cf834122dd261e1ca819f130e26240f3820501d22cac949829902960b9c165826f19d549d69618341033e209c93a8fd2a5870dcc3fc83410a8a220c78f8fd102da228c961528789964a1a961c341033e45bc5cc502d8b4640b2960c7071f4529865db8a6114de067c1a0916f257a4aec5da52bf8b463b4269ec7070b46444a530cd3d257e0ddc53052bf833e209c5a452bd86e62e4a95dc5a325731c1c7685033833e40ca874d0e921f94ade0b680c324594ad6036816d03b14ace1f8848b082543a60b68cd4916303a487441bd837a22c47ee50439a0640243e888670fd6410c0dc52b180860642957c8650fe20812956c29b1f4d4aae12b91e0a55333ac15650c5886e4312953c8db10b21c9a952c09902a93b2e8e3814a98c30f8c2314b3f833e3b2c10248d3813a19744698b3e80cf019c63052a3833e2fac8138c26a2fb12848be52a1869631ea94fc0cb0796227a94ec1e7113d462e8c5906c99cf07dc673529b812a061c0ec5299899e0b7a841d083004d3c4e7898208a06708140df80e920654a5e0b6916ca52b12ec5e74fcd932a26647e68f2ca5270e548e2468183de1a02948c20b01d2054a308c61104a54a3e7578448a51b474406f404f87be230c8e886a3009d43fe24590fea14f429c22c528b8a8a0e04388819f1a0a095493ec87f24fa0d9a944c3411a5d4a1e06c81549f9b0a447e65285896a1732941c5570b990f861f08c66a5030e84364527f88820a9c33a527d8abe16f28bbc54522ed42662879098a4f70d047e847318c9e152442c87310a2e3d72938c4a124e149e619e834114b549de8978c28a4eb0df45a25273879649b2938c5950796193c7f6526f8696456a936c53f0b2a13da935cec90b153fb62a48feca4d31c1437f85fea4cf1bc476852658a9216541e584f70e4a1042894c53f2251)) (q (ReplayFast.packedGroup 6 0x368431185d1197214941bd84c30ef2402434187e90fd61fb43f88ef11e3e218c3bd8c111842307c2cb81771ed60fc428e84fa8ef715345d190ff185205dc65e43e5800229b20dfc00114da00043bd81bf07ca2eac2a68001103222047788ba902ee32f45d243e58ef606fc0008c2c837f15340cf81e7000206fc4df89bd184630e48138bf125762db419f81751fa234bc551837b010e024c1488edf164506fe0cf800122ca2d1c2d187071da21c1c0f3819f103221fc788820501d2220c78f88810c620f942d1854d00024a8c54e8ca902da14241e48bef13e601b40df833920e52fbe61d8ff917e527ce24f88191102214c2c980010296054c06184c51dca2e447fc8c2e87cb15340cf800107ca308c61c8c17204e02745f892bb18d10f960cf800122ca2d1c2d187071da2079c0cf881910fe3c4410280e911063c7c44086310a9a00041f28a9d0f9f05b4451477b8a9a067c0f380010f9e1dec5f78c23186205dc1e58cbd113e219c43780c31e221eac10289f303712fbe000854d03ce067c40c887f1e22081407488831e3e22043188c0917de4102660c00117551dee000877b175532a624f8f1f109621642d1816d224606d483a8f9098e701b469d477b83ce067c40c887f1e22081407488831e3e220431891650a9a000454e8b4718e61dea54ec19f037201b454e4c738672168c0b690728ef71c1c7e9837b1032220c2d18741033e22ac0b691231a8614943bd878317591f3e00087cf185b2eac0cf81e7000230b23e7c0010f9e2eaa634cb6d067e05d47e88aa38b32079c3e887d31e2218c41028f8b03fd1f3e3e7800117462a8c924819f1032220c42c854d115605b49624aa383ce067c40c887f1e220814440863115451f3e00087cf1756067c0f38c2d903221fc4408f110c6208140748ba3013a302654e8bef82ee2ea23e7c001175600043e7819f03ce206443f88811e2218c41028ba3168e2a8e04e80e911462a7e0b68a9d9a7648b2525d23117e1241e0cf81e71156302469747e7889e1ffa3e7c19f067e209c1ba8bf08f63027494347578b4a132c04e8d3f07b61bf4216908b22891bee2508b1f0d1210dc1f888612172158c422465f9a8614242a88f328c3f30ec8138bf28ba730d48138bee87cb30748138be88623163c0bc86f71e7d039e2498c2c80f73ed418840018002101403d83e501ce193c1bb85d316ae187c2cf8f3d0aae2d2c2e684a1225e130c5a6461f8d5e187a2e9c3770e8210942e98b51013235fc19c90ef02da1d5a2e9c377073e35fc5a843198aa6443c28183e3004d039e1f2807b00020ddc073831916ea2d4a18ccb510132079c2a485930ff221fc4408b3910a62d5c4aa8959162e1c441c085d31a3e1db43ab80c301b21cd40b68b4b21de127c69083390df61572073c377013206c42128b530e820ddc0738783067221ac5a88df30742347420281190eae0c640fe840f1abe383c90090ba87cb01ec0f380010a92197c1f286af19aa06040b6834b25363d7c01b8099080a080463d85f106f60e6c3a38ebb0f2a167c79e855703c2066c29481ab040e33043f480271de2262465e898287cb197c000807b069631cc66a818102da4a6c7af8037013210141008c7b0eae0e6c3a38fc30b3e3cf42ab8b75178a0f940f08bd7079632a40d58cc11e591d5e0f387f910fe2204788863104123e2c916465f800201ec32f8373084a02641a58cd502da079c2a48c7b21a62e6c59084ab04ae226c14380c30586052a32fc07b06960dcc07390d31739039e3c18eba80f701ec19e834114b601ec1a083730f9d01ee03d800106ee197c52d837701ce2d5a32fc0010a92079c03d865f0eae1ec432787e7120e29ec3888df51eba22f445f88c51e222ce496588531e0a081c3b680e90a321a2435d86b5082a01b40a9814b099e130c0618d211539241e0f3854901ce34bc0b681771c0e2f6a3d8c75716ea1ec496681e70a92039c697817517191ec63ab8b7514ee079c2a480e71a5e05b40bb8e0718951d5e3ab837707022d5a3abc381197619b69558b328cbf01ec00084050cda1abc327861f8f2a4b1c71086af1c0609ec14282811bb634746ea8055005a0ddc72087970cbe1fcc30f889704d919b603d8757067a0d045518a7b14b60e04948866c8eaf01ec00087570f6224161b992cf0f9f29249558a6a8f633f4c0738be08eaf0e0465d923d14f6067c8b7882717b64aec5ab424f8c16093a336c37306820cf452e83410b260cf40f38a8b1a3e1cdc1d28a4b04ae37b46e4860b18d2093a03dc001080a1d0454f86af0c9e01ec2cf87851c4205fe3368ec10ead01ee0008a9f0c9e079c2a48119202e0cf41a08aa3120a241c2c987f9095621fc44088831e2218c442c884b073e442c1038209082a104428d81a5034600bc393807b0f5e1ec405187cf014a05fc916501780022a7c3a08d7f1ff70dcc7efcb9b0ff63f0e9558b2c9aff405c386864f03ce15243fc84ab110a3f7c41b837b1ff61e0254fca9f16ea0dcc6eb8b9c953f483c5ee8aa30e8200043c18fc3153d2a8e1a08a74953f15242028e03069e21ac1b98b9b1922463c7078d7f153e0f2c5514d7f83ce35fc697520f8e82483c53b819f068245bc4138bd725822d4a907c783258e1e0c3fc887f1e22220c42c81e71f86081c7ce90989a0b03640a540e7833e15242d687110702) (ReplayFast.packedGroup 6 0x338a54fc09f1ded2a7621f9158952b16c47cd4a8d87c6140a52ac0ef21b1270e2a2864f1d4e12ac44192971e951dee086901287cb0f943bd49c18d562f2a3bdc49b21ad12ce07784b28eaf01e483144b3a1ae0f9628c8476863310fc2599110829b10dc07790e081f7051c36d4001837a02641f28001037a3cf45d580fb0eae00045a38699175103ee00083e50ef6152452a81bd19d20c640b6818901f6154c2d281e70b2626fc2dd80c310fe220c788814d0e620ce40f0819b040a03a40a5414d9386270476540fb891212ac07389c3138210fc4df81010186009c07d814c863333a42d290ef19ba0ce418c85930a9216ec441912317590c662a985030786122425580e71382111c18c40e78956039a52ac3e5037a0004525c4d1254a0364591475787ca00043ab49f38c9e32324dfc593223a48b23d8cf8509f51dee1f2877b00021ec459148d78932304a2e9c34b25350f960de80010b5a0f9446b85d30a9226fc6118c210b3e155c2128b750b9a139c6138c250912130c3888c1f07e21a246619088937f174c46b81bd000226fc2cf8557084a2dd42e68cf10912130c4f98cfb186a49dc61949f3837a26fc2ab85d3084a167c2e684890986000446b8a4b0c9e27cc5b88c35185e1df63be8cd4949726fc0008b7517591df61f8816d1891174e000877d0b3e174a4dec52903563d6246bc001174a235c00081bd137a26fc16f84c305be1224212855317622eb44f9d12f174d26fe1f28cc0937b0f940008b751755235e00085a30efa174e7818ba287cb00045d283e50ba616dc3be80011fc62ea234cca551d71174e0008ba50b6e1df42a28001093e16442dd888310b20f942e98cf10746191c00088d70e8e33c40de809919d2154c2d184eb0a8a3dcc7d186f10e5625e419c90ef03c2062429781ab2541174e2a285910b6e1df424f85bb07ca0004441885910fe0704788874103ce1a645d6864f0ba60e8a34cc001037a16dc3be85450b22127c2dd8099110218c443f81c10f0638642628ba712f225dc1f884370d324adc6e743e5800216dc1f28b468efb00043be8baa90d31a248618ef88efb1df4000877b174a21a42a283e5000216445a385bd11023bc47dd8ba890d300045d2800119e206f404d8ce90a8a0f942c888690f2a235c2de8747110621645a38f6d0de2485439582f91bf921a60de85a3009e026c674886890bf1ce43ff477d80022eac0de809900022e942a283e5000216444de8ba30b7a2204318877d02da48b406181550912217a3bec5910a8a1df42de485f968e329c5d4477d837a0004877885f0672220c42c88811de22d1c5d486f724da1df439449bd800216442a28ba3137a05b40f385bd10fe220478881c10c6248b40618155029612fc07482050a322e9c21b8dce937b06f42d185530b2215143a0800121de350c19c86f103ce16f443f88831e22070442c85d30e55241e5b4837517d90f960008bab07ca06f47af8001175243a45d248d797623fe45c843e587ca1dea458c29121050f9600083e517551bee0d3818103b50f960de85450b2616f443f88811e2218c40f3834b07ca22c47c445d38e1a146c28b8207174a0dec3c086830d56437c5d343e581322a7c66a43a3a4c61cba0dec3e5074606f426782df229a1e142d28f0316ea15340008ba30ba62ea42cb8cf1175a193c76886f11f0a187a2e9c001074606f42d28f03229a1e1426782df1746067c0f385d30b2e05dc5d88c790df50e8e00083a317551bee38884e70a9a067c2d6904287470e8c0de85a500021bec933881911023bc42c9854d1752187e0bb84fa87470e8c2a681bd0b4a000430f88d716da30e419f81750e224124933890691af067c8b28b468c3f0e8c0cf81bd0002187c52586fb8746000463e8fd28c3f1c1c70443a3833e00041d188d70c3e1bec5b6924922dd1bee0cf86fa87470e8c0cf800111ae49241a78e030f062eac40c91651156220c5b7816d2245235e00081bd0eaf2c8c28ec0d917f50e8e0de800107462e8c265851c8df70cfc7f2451d813a000437d851d10322eaa37dc0011751187e618916516d514760bb8597033e079c43f88811e2218c4102903d03fd0e8e0de80011746132c8e58d3f18da1c1c3ab81bf8026008c0c741bd800206fc2cf8b751e0606f45478a95151a128432783a3152e147454884c305be495228ec7110a92193c250843707e21a2458f90b910c21ccc42c8fc68747167c7818a8d16ea2a543a087850c462a4c7d49270837b00045d28001037e2dd42cf8f030a3a06f45d1854d033e16b45d684a10c9e0e8c38886fb174e130c46b83cb17510e8e2508c350796115c46b84c3185d06f60df851d033e167c5ba8001137a06f46138c250e22409c5f583a325722d9a1d1c54d067e05d41d18fd0837b26f40df851d0b3e187c95c800116ea067c2a682df0986167c78181bd16d248fc617833f02ea1c447e889f318e106f62d6800116ea067c2a682df0a9e167c24483f1153a193c0de89bf16e106f62a6819f03792a762a6819f0b5a30ec5b78711067e05d47e88f950fa21bc443891e70606328a30fc2df098614742a6819f16ea00042d6861f153a33c437d8bb0953b30bc8138bec837b0cfc0ba8fd1037a27ce0368aa2937f1c4437d49bd837e167c781877b80022e8a28ec54d033e167c78181e7000216b43a087851ec6))) (q (q (ReplayFast.packedGroup 6 0x2e745978395231a3b7c14c875d1da2161c3b9923f8cea49a291ecf4b165d48c60818ccca45f0c641648ee0a4530a64597521386e62e72907c1f5173a0dcc8cd8bac90bf18c41e481ed03fe030c8558391178a2f94227885ea2d7079c804916b1fa142ae2d290aa9e930f241118f49173a07b41c88be50e72214421a844f178a475e2d28466a3ab48b40ff8adb03da088c7a48b9c9e2b117c0b745d983ea1d341cb836a847f225c7958f150bb208fa59fc1e701de2cfa79dc4371e7611ca8d4c7110ed945661cc81150f0216142c484870a66086a8abc7851989453e1a5913f813e3bd2897d0f9057a2a9a801d0030b79448e37b833f1f55447638387910eb14456147828d04ba09bc458511186ee2c8a887c11b0371442e2708d3f09c5020e24e8082a1db05b44fd50e98162037a1b7c24b04920dba870cabf07962b1286cc03b03b5435e3bb82cea1a7354c08d8d12a19b0df45ce50c3a51e162a85fc1a7137942ee9338726878307fc7d080c5078107ce0f98212a1671c449538f609b5f36bc18b922e9c6f0c5471b50a9860638f20ebc1d7039214da84fc1a90442320277cc1c116723be428b8766a1371c442dc438b8716480a845c59d25090e8e2a285930b7a220c42c83a2a1130e341da508386f641b27a5c1f51e9541962cf90638f0a1e82828c6f11ee53d2e1c98ede97e712d45f94f479f2221fa71cc54520a2325262fd14f0f011866266878d0b3e1d743ac8c5f0b0a18626dcc8c3249536b62cd88c32205203e06980db004d085e24682171e9621fa406c2151e8e086a402c3bd227d20061b98b2280a3199402847bd870e4712180c30106260c5417f8db886031ef418083171c711ef66d683031b610a5e08f8d5284db02b440080f50f7a2032001c805101e09b40018296a07b13542aa85ca9f1308ac2e74f718a963dc27b4c6a10dad04fe09f8e3b83e2084a0a6c1c11e22079c0a6476f89861dba210c1d908420b7a6d9cf691b660c0471d4f6986260bfc6dd4ea5864a3aa2481c6b90d7e3a92434c48f10d10b0e1ba8b9a82e705cc114809b08f63bd40ec81a7058603540cb825707620a1c15b82ae858705cc114809b029611ec77a81a703b20ec423d82c3050e095c12c819687db1a247c84305937e143c1824173813605cc1228247069a0a1a0b9c229013633a42ac8f8907da0d347b4802107620ee448181729f1308a404d8ce9207a33ac0d5834d1f111fde2a287f6a087471c0a9430583ce0c1491650418b2648b431888810b7d40f61a6903c919b079c2a28593119940f604d8229029633a40ec8189238d40862a2905285f7079c17d5019844a3c0a80bd0b3026117763888b5687230e4490145b98a8a193c2dc85dd0e4d404e0d4821f235139ee2a981891cf53f9637382ee9fb706a48cd4fc780a600ac08d807c9f873e9c4fd4ecd872e07d43a685b324d539de2878519082919c60fa874d1d9906ce2a5851903661052154c671055138f671e8e39060e39da71ec2f905fe38f27dcccad195e162a7dacf9b1a1e32527cdc5450b813e460e08b3908e93e2e2a683410e5529860b68a609f0b02940664f738e82167c3c2875a9edb0e7493c8eb69ed306a410f8ef49eb3164425385be9e9716a42c891089e773f6c7dc416182c2063a6bcc39d000132fe005834e88eb11dc23a8517210d1dbe0828cbf044a15cc2bb848108f314cc109420b8416082428c851b0ad215ac23c8f750edd330621b849101de166406581e7040a33043f487ed10a61f146bc4dbd8352088410c4daf9b7a0c546d74f2782ee34ba790c19f22c93b062c985bc9d7705b40da907497fb0e045fe4ca3833614cc79348d78226235a5fecb391e22328a5f6cbed07060df46174bed97da0e045fe44b383823c442594ea78936142e61c887f0a15337e23d834e9997023c66f4cbb8f0a332a347ccbb0d1d32fe1128cbe9d2b14ec79d458f8a76163a65ec53d1979333e2ac8cce8f9b07c43e64e198a9244526f9c5452031373e24e90ec9b93165c9094d7f8a9a426a60ac163182934ee24b90a89a0706b48eb4457891e115a3bfd0cd0efd33ee220867499bb0fbc28b90bf090d21de0f78b391e221ce443b4cc387021a243d4455f893632a4914455b87022f6a285c0ef093632342e0855f0ab6142c104909f1d01330607792af08e90f96077849b191a16fc1bd887f0f023c440e0868307c91e661c087989953126c61c4ca38412082c2b58514991b126c2df8c3910fd31f6002840120c931e61ca91168f533c4459c876b0eda15ac3d44c718d063022636c271051931a679081b898931d1c1b54c3b878e0f0c2334b138e8e2c4a60cc4f109de0bc2060c2a50181235e21f902081cf235c0738c1891af12ac46b425f868e097a30cc61908c130e60e08f1101de082c1048519207130c604f8c30953f4924536440b8a8a102a12ac255033e15143888d0324f91a361a58a9e81e303c434687a280f718ec38e4047808e01ea619c3cb1ed130c62ac918103bd30b627691569843072c1464c13a3aa21fa513ca270936304a515ca2b144e12c460c46c58c9e1b12514c4ad092628a2515c4ad095628aa608c24b1d2902360468ef69813041c25c8bf3887e120a5f8c46908ca13fc8634bef833e15e25b7c34114d5163e2c784f685eb13c427782f496cf0b545974b1f8962126c5e74aa384de) (ReplayFast.packedGroup 6 0x15c1728bdc80af15b45ce857517ca00dc24483050b2616fc43f805701d22ff456d81030b6e0454087810901e2138a2b6c373060903c62ba8be5006e122418285930b7e21fc02b80e917fa2b6c0d48ce71e5a061c3464057860a15d45f2856d143603c45ce885f15b60e0402b40f18aea2f94182803709123ed45f140579ebe2f5c29d856d143615d45f283050b2600dc24485bf110621644408ef110fe3c442db839d132e264c42f8adb03ce2ff43cc82070f52015c39b87350a36068c618817b17c61e547ce87270b1e18843028f1901e2229c3484c318a76164c3ef89bf09f200d4052860d01e21e7c3dd80f4937b0c14466cd7917c5217e0d4821d190115b618292130ada2b6c3cdc1a90e570e4c83e456d823215d45f283050b2600dc24485bf11023bc4318887f1e2216dc1ce82010702079c6548207046e1ea45e7819b0a1e1a0c7af8bd7069615b40b681dd0a4615647c684868adb079c2c987df137e3e8427c86f101862f14259c3c9215500de182839d0aea2f944ca8999006e2f742c984b3143615b456d82370702079c7fc8c8d1a3e2e745e7873319ce3d7c5eb8eb910fe22047888bfd0f523bc410380e90d0649540cd862b090a323c6ad8523030e4362315cc49095a2ee22b6c1a90966286c182803717ba15d45f2859317c61fe47ad8e3910fe22045ce8b391de207d42b691a90ece0dec3998f5f04362f5c07481151e96495458f8b67202d15b601b8bdd0b2615d45f2830517c638e45ce81f519ce0e743ca81a90966286c4ca89990ada2f3c58f8cf90726086c87c81870c561a345dc462b8352164c2ba8be5060a38e45ce81f50726086c07487f910fe070463f9219178a10d4641456d8d0600dc5ee85930aea2f941828be31c722e7408a839323a512ce182803717ba164c2ba8be509662b6c10e8be31c7213de9188b9c896700dc5ee857517ca2cbc7fc92ab173900de2ab8037143608ac1df40a789ce15b201bc79b178a155c259859f060a15d45f2822115b60e0401b899513320dcc5ce8b2f1ebe1d1c6738e0917c62f5c3788f5b0a7e165c31588bd10ce1cac27b84fb06720f240b6846901b6034c4de80a71e591e6e259859f04422b6c0f383050aea2f941c08f5f17c62f5c1b98b9d165e1e6c315c7a90d0618aa3cdc53f0aea3d6c0658599117a1f7443381ff02da0d2c12b83370de213dc39392730792191c6188bb88c5726544cc8cff01d203bc5e78483090a11141ff92691da112ce2ab83bf8b3e17321d1c4050796128c6ad91051c150c165d6924900cb164c5d68065060a2f8c21c887f04520d3459c8575175a2f941d8837b20da1ce46358b9c860b2f8c1828b9d0b2615d45f2889507450c165978a1b0b260c145dc887d10fe321c56d8387095a26544cc829905a20b2c341863f09662f3c35283be8c4b02540ef43bf8532478c1b28edf1da207dc93492148747404c56d43059f06217c42986310b260c142ba8be50ab231242dd887f11063c4442c8be320262b6c7fc8b9d070e0d341d1809f03be066c0d581a7119a44d407680eb179e3b845e280cb1f4215d47ad840517ca26544cb899913261d1c4588029077e2f5c2d1804e877f2ce42d584e702e221c43cd83bf0c4a18ac393876709ea488a1d1c57517ca3fe45ce830502da0e8c4ff4f838a8a2f8a73dc3c902da432a42fc5931102217c50d887d177216fc624c4a7163e3b845e2485f845222042c985bd0b7e150c2448bb90136054a411cef109f613e4378885e860b079c0f68adb190e2e7203ac36500ea0daa032cbad0aea2f940328b9d060a3fe456d43059f06286c4ca89990352087c1c68115021e042464f8aa7163e009c2bb8e7b17c62f5c7cd88811de23eec5a9834d030e334c0b4c03f03b101d60fb921480cb2eb46438adb070e3e0c50d80e90b262f8c2a285bd2042222c0cd87c7069a01d43238065177212b44118f83143648a46438adb070e03a41828747132a26641b2836b02d23124097806d222a077c5a9855302fa2f5a624c0c305622cba411c16d060b0c141d1c0c3147a2cba032c0e92042066c4ca89990ab2027c0ef828f051a012415c80650522312203acbad17c6164c7c18a1b0a8a15d42de888310b2321c56d80e92042066c7ad81b1132e264c1d187270e5e2d4c1a188231ebe2f5c03a8bb924d61a3203ac5930b7a220c42581a5034614642568e77082201d427a879b018a0c12935c6f1204206940d1854502da062c93586f517ad49ae5dc85930b7a2204778863103ce265c4c98fa1060a2f143178d3f09f22f5a933c16d1f413e0e07485931f06040c56d82fb06f60d3490b4f839f062ee42498107179d3e0e0b98b2e8aeb15d49338391175904fe0d4821d1a2204fc7c152678aea0dcc5ce92290bb1405e80b85bea4ab030c0658bc50b4a11a43af83c90de2163a2bad255175a484c2ba906517b949960a687dca4ab15d4924c22d17b915d66378575175a49541bb8b532492484a92ac7410f020e549095249932a266491d86ef1a522cbc13191e08aeb16dc292870d17c615149248bd724aa31bc5d682370ff2499467288830672216439586f10ae949565f1870d0a6a149492a8c6f175949562a287f91106216404c92550e561bc42ba92658316498e1bb8b52a4ab0ce419e81df03162d4a924cbe30d322d4c6378bad0e821c6c4ca899906e6)) (q (ReplayFast.packedGroup 6 0x4a45eb81770a82227c03783c90fba493c0a68bce8253032c2cc81e7006e29dc0cf8c6713f60f240b690cb1f421fa43f18269040a216c5e780e908b210d476c40fd80e6011c56d81e7006e29dc0cf86f1143603f45eb8129178a1664065813f18ce27ec1e4816d21963e843f488490fa61f8c13482050372216c5e780e90a9611642b68bb9086a3b5a09fc129178a1664039804715b6079c01b8a77033e2f741198eef1d6221fc19c8f11201204c61bd839f07622eb2094ca1b008e2b6c03980fd17ae00dc53b819f0de234fc5dc854b025206e40b689fb060a2f744258f4e8253286c0238adb00e603f45eb86f11a7e079c01b8a77033e1f4478f8f11110644d41028eef179e03a45ee8edb096a27ec200907b000903f60f3803714ee067c2cb81770a8206e43e887d31e3e3c443188ef1110644d40378fa109f23bbc5e780c3178a0f245ee843f0b3a12d42314073808e2b6c0f3803714ee067c3788a1b00e603f45eb81770a8206e43e887d31e2218c4102811f00dd03f650d86f1008e122401b80fd17ba153c2cd85cd0b96042e3c8823080e7079c01b8a77033e01e40948123177208143f4863100de2f5c07e8d3f17ba2f1493389fa80df165c0bb81fe808f286c01b8a7707de2f5c098804700e601e40378129177204fc5ee859f021504fe01b8a770a8205dc4cb8993094e36d4088c5970c623bc40ff84f903d207ac306884282171bc42aa8690808f04c424480471436042c5d6811117ba167c11387910ba1044608a8b1e8217484c1ce8131006e29dc1f78bd702ee011c50d813f17ba08ec2538b1f178a042c088843f190613c46498c55007a3cb209fc6f10b3e3b42098c04707de2f5c09f8bdd087618bc5d680e90de200dc53b854102ee165c50d8373173a2f8c1a081b70fa61f5c77887c509f204c41e480c3019642ac5e2462f8de2089c2cf85c70f22149c3ad8589071a085221dc13f17ba286c01b8a7700f22ee42aa8823143600dc53b8079177201bc036813f17ba0fbc5eb854102ee165c02380e9132e264c21d8373173a217c3df87c10f8607047788f1f09f219441e4860d0a320674927862f179e40e40ff443b806e29dc03c8bb900de01cc036854102ee165c4cb89930fba1f840e08f1f0fde194427c8519033a10ea42fc04701d21bc442f443b879218349278bcf08e610dc21d884290bf286c09880cb1c122f12098ca1b02623d2c5b34651806e29dc0bb85748a0f04bc44d807300f201bc0f481eb108504fe1f78bd7027e202a1f7c04701d2217c08a83ee81fb12b425380fc87df00dc53b8bdd0a8e1bc450d899713262f3c58f910b1dde21fc441888b0382212c78f87c70a0e05b41f78bc51a7e16845dc807924320fc47ee812f03720a4c21d84770c06188432880c9033a06848aa43ef806e29dc777888b0f8e2204429887f0382032c21b840724a631fc09783c907de2ee403685510855141e01b8a77163e3bbc4418f1f10962204429887f03822f3c2a386f1060a2f142038c7f07922ee42a88506860b1bc401b8a771a7e1684182485f8de2153c2cd86918d22208e2e38bac8d230dcc02bced11739011e02b80470d22202e91e8b9c8d231a44395c37317591a462a785c7844e3d922b6c03714ee0fbc1fc8bb90a963492134c7e310b61f84425803714ee101c5e28d3f1772152c03c849704d1101e2cc80cb24b1011e5f180570ada2eb4378869117ae011c3c285c90b8e2f947ad85ab06e62e74395803714ee0d042a081770b2e139c0cd85330af21f443e987ab10e23bc446484f90e5e0f24203864708522ee2348cf1d242515b637882270b3e3d943c885270eb616241094057806e29dc50d8bdd0b4e164c2a3862b0b7621fc4408883167218c478f805717ae139c0bb8c9d079204fc5ce8691071215b483e85730a4e066c2998f6b037201b403c8bb908562f8c3908871071616945f28bc509c23e842b58cdc8d23286c5ee862b027e2e7401b8a7702ee164c2a385bb11063c7c5d6823b1902066c2bac57917c515b63158bd7027e2e7401b8a7702ee32741e485930a8e16ec4418f1f0de226544cc838920fa066c0dc806d00f22ee48c086570cb63bec3af413f806e29dc0bb85930a8e16ec44085a706e6208c5d6405797ba286c315803714ee164c2a385bb11063c7c42586f100ae2eb409f8b9d0b4605c45e28d3f060b2ee403c8be3052741d40b681b703721c940d941718b4600dc53b85930a8e16ec440863106ea2d4c0f6844b1f4205b40059072827f286c378803714ee2f742a3862b0b2616ec44088831e3e015c5d6838920fa168c0cd8527006e29dc4448d43079205b40dc90cb00f203f65e28d3f177103c67d38d4281db168c2c54057806e0e7411d804786e633345ce4037860a498c1829213060a00dc0238a1b25562d9a023c30501e22b6c02b8bdd0456233201bcce700ae2f742ab8037132a2664023822b01da2b6c0d4909f1a2204fc07e8f9703b503b611589bc808f015c5ee8037060a15d45f289971326286c0788adb0702079c7af8bd70ada03b407580ef179e12d425d8bc51772032c29e83cb113e05ec0b8879f10162f5c5e28bb907961d1c2cf8351165e0a4c14c80470b92463c72740479aa2011c6ee456d83ce122410487ed0fe2218c3e288e10262032c5e284c7096a2ee45e78be307e23a042b3906c81e3) (q (ReplayFast.packedGroup 6 0x7a68cd8ada82bb00dc53b84931dde2204318887f03820fc42c985470fde13e41e88e950c1a139c2d38c852432081405580f303d206740ae882f219e2114370835d0eca199c39086290e7e1c5a055c0a5015601ba079c4e70b26169c0238119006e29dc4cb89930f3e1eec12982690f461b7c07942698b26169c33380f3905e079c07942538a8e169c31480f3033e2112102c053034206e20a0c10320224744461814a811f088c1d840738282086a02fc037103229da023c03714ee01cc463888710322f7445f8ef1117a2ce402f8489008e2f8c2a6808f175a042c5eb88bb05be1e141188be5192a202a085c5970c3d023e2cf805f0912042a039c05f0912011c01b8a7717c615340478bdd040a2f5c2cb81770c3e21bc3d58073175a167c0854205811e2f745f1805f0912011c45d803714ee1e443c282051759023e01b8a7717c6153402f8489008e286c4ca89990b2618ac25684a7163e20645dc8bc5087e0fe44408ef10c3e2f5c2a885a107b6472c215846302da023c0578f3f1f4e2d4a102cf5b1f1501ce1a090990af1017e0398bad006e29dc5f1820500be011c1b98b9d165e1e145f290851e962b6a102c073175a017c1b98b9d03d7167c3d041318e0e319a07ec34117c501ce02f803714ee286c0398b9d03da03f41298131179e1e447698bb900f207ac1138adb033e44d469d90af167e1c8c5f141eb8f2204fe31191f48263167425a810b8f22011c50d803714ee22ec2e88bd7044e224456d40fd80e62e740f6805f008e00dc53b8a1b178a032c09f8bd701fa153c08587dd0fc63c443e2812f0b8e03a456d8171201242f45e7837b17ca1e2c3558129a3861dfa085c1ed1f420dd40b6810a81fb00dc53b8a1b008e01cc5ce81ed178a04fc5eb805f0262017c50d803714ee01e45dc85550b8e2b6c07e8128827f05dc2a08dc880e704fc02f807315b6094c0f58a1b006e29dc023889117ae166c2a784eb0b5e26544cc806d00f22ee476991cb098e34fc1ed878b02da10b42158be31eb64124309865707fa39f477d818d030a3f320f5ca1b006e29dc023889117ae017c0f587eb0fda212c78f87c50409094e01b8a770a9a2f8a102c03714ee067c0dc816d03fa11b48e5812f07922ee407480ef082641dc5e741eb80be286c01b8a77008e22445eb859b0a9e079c0cf9135040a2f3c07484b51dc231f476d413f943600dc53b804700e62b6c4488bd703ce067c02f8bc5019604fc5dc854b00f23bac2cd854f02da36b49238d0a827f01cc56d8a1b178a00dc53b804711222f5c02f859b0a9e04fc0b88bcf09761e442e54171819605343df9136827f01cc56d80fd027e04a601b8a77143601b45e2804711222f5c02f81290196079c7d087dd029a2f3c25d8009249e0fe427480df09fe353a09fc03714ee286c0398adb008e22445eb805f026305b40ba810b9c0e2d4a07eca1b178a032c2cc803714ee011c4488bd703ce067c02f80e9040a1fa43f6863110a61f147d0812f02da05d40da846d16a60f240b783471dca4a546b5407380be089c8dc405f808e00dc53b8a1b132e264c5ee85930a8e3bbc4408ef10c3e2f5c0398bc501fa042c02f8b5302ea0dd45ce81f5071204c45dc8d3f23961bf43a38ea906d104c6777888b0f8e220c78f884b0a8e01e40dc81b7033614640ce81a1036641f4209860501d204fc283405f8216011c01b8a7717ba164c2a38eef11023bc430f8bd700e62f142d088831096286c0b88d3f02622ee40b680790a120f241f18413082e14643238eb10672017a0b8c047006e29dc5ee85930a8e3bbc4408ef10c3e1c1c5eb4131808e00dc53b8bdd0b26151c77788811de2187c5eb8073178a16844418f1f1096286c69f8bb900f206e40db851903660ce42098647079214240c68130827f032406280a3107a0f62098c0370216017e02f8b2e821701cc5e28047006e29dc5ee85930a8e3bbc4408ef10c3e2f5c5d6837716a62eb42d0837325722e7207ec073178a00dc53b8bdd1dde220c78f887f1e22286c56d8233033e079c8049135040a2f3c0748ee117723dc419c813080e7011c01b8a7717ba164c2a38eef11023bc430f8bd70c62286c065807301fa48b40ba870716a503f6023803714ee2f742c985471dde2204778861f17ae01cc07e87071e822f8a07ec0fd008e00dc53b8bdd0b26151c77788811de2187c5eb816d02ea228c5a940fd95b6112c01b8a7714362ee4272807901fa042c01d800482172b6c07e8029006e29dc5ee8eef14362ee403c844b09ca032c02385930a8e2204778861f17ae356c684823b007a010401f839d02e2353c6b88d61173a05d41e6825307121fcc6b7882d070903f650d80cb0896139401b8a7717ba3bbc44587c7177201e48ed80fd01d2011c2c9854711023bc430f8bd7132a266406f902f1ab608ec0b88b9d071241f207eca1b006e29dc5dc8079002e003c050800480e7286c065844b17ba011c01b8a7700e62ee427280791aea350401d80a1002e037a039c047006e29dc2c985471dde2204778861f17ae286c2a885a31a8639ec4444047806e29dc50d86f1008e2b6c0cf81e700e603f403c8bb902162f742c98eef10fe22047888631040a046c03781ff17ae05b4816410b943600dc53b80fd00f22ee40368073008e2b6c378813f178a40540858ed2827f079c01b8a770196) (ReplayFast.packedGroup 6 0x2cc45ba87250b3e00043c8822d09e2188c8a6804714922ca45958457164d012e20b89f90b3e155c2e684891ffa08b459184250e4a1014557803716662d9c598864f0efe175c5948339067a12d458b80e3164e3f247af8b2b0096356220bc4170f22188c52484e9105b0d1c1dc44178e4a2c8c20b878d216e038c7e48d5e882f2abc4fc8a49008e105c598482399be3db4701480b87022cca0bfc74102fd1fbe1f884950d1247c483f43ef822a43da186c0790c9e12bc7ae88c5118e3c1418683ee8d2b08c488e86948fdb1e3444947178de2042a274c1b109d21c5a3e2c7110682417c8d447c38de2165c0bb8faa8f83161c23041338352087478b410d97e6235c81d80e9021a04cc013806d030e43aa3ddc49d0efd05c624881708f1703bc16a8cc10a323cea3bfc38104151d96344835d20fd14460d4810304250d76663851111b1082e344835d01de082a392cb250eca4054392859f1e06038c59389f91646032c16a8d528ecb3efc06b473f87021422395c6f50de62152392d1b716491c5e0c98daa8dc3067c66045659a7621142b291348dbf079c9328fa08d2b4694118469181de125c1f8819f216a3dc2025c04b20ce0762345c0cb1a89194635191908c5f152c03c90ae8c570d0428440818a7a0f2c24583f1010118a600981bf2205187e2d290f48c0b1b9c7524579807a428a2bac2291f0115b669c8f6a8a2b1a5433a4195807a0652025c04b07cd14260f385411e4d074e0e981c50a6d141e010802503f630b2274c17509d113de1138aae89e308bc8e044e982ee2c6a25cc1e71a5d11de3118fe1117511d62d19046887738ac71087251c05105e0cf854d0682193c2578079109a3dc2209c22b00010fd603c8341095e193c1d3883510963c7c1f7ce771ee10f6687c88a487a3174c01343cd8352174c1a5914f03c2077426f808b030244c21c7c18b13f50e161c087a886bb1fc447087ed10c603bc3448474860b1e3c3ae4269847608dc0d4907c84a740bc29b41e98132052a0dec3f1092e11da0aecf4722a104463c787588203421c64240fd8b4a1e8202bc17709f100be01b8a77005e05dc0ba8bd716a6168c383805700fa1caa06bc047005e05b401b8a7702ee2f5c0ba8b531c0e01f45d685a30e0e350c29392131d7e03f2023c02f02da00dc53b817717ae2f8c0ba8b531c0e01f40238adb015708d40de407d806e29dc017816d02ee2f5c0ba8b531c0e2f742c98be30e0e168c03e878717ca02ac56d889500ad02ae01b8a77005e05b40bb8bd702ea2d4c2d187071a86149c8cd804680fb00dc53b802f02ea2d4c0b6817717ae381c5ee85930b461c1c6a1852717c6011c6488f6f173a1d045f2889503d100be023802f17ba167c03e8bad0f2208bc81e8f650c4617448a68bb90a722f5c24484c3178a165c5e78cbd079610dc1f8886710da0704782885b08e64acc77280e918e501f60178bdd008e02ac5f280d715b6089403e8da081af00bc5ee80ab17ca035c83290cc81af079c01b8a77005e2f742cf804701562f943c2903d1772152c9448be2815700dc53b80ab15b6067c0f38381040e1fac78f8574815700bc5ee8047044a0dcc27b402f81562eb4017926280bf0e047e9402f805e2f5c02f80ab0b6e035c5ce80fd8f2a324202fc0d7173a02ac5d6803714ee16dc02f88831e3e2f8c2bc8bef03362b6c0fa83971019035e39580ab81ae02ac5ce838d071e2b6c7fc8be481af011c0558b9d005e2f5c2d189951332480c5f280d707062b6c111919b0a4e050206bc0ab173a480c5f28739006e29dc40c8be321e621fa055c04701562b6c1119230815700dc53b802f17ae168c0cf88ab17c64ae473e402f806e29dc465803714ee00bc4418818805f139c01b8a770a8e164c2d380470fde13e41e4802f179e02ac0dc806d01ae2ee41fc84bf0856149c5f1857910322eb4440863123aa030c7a4814f15b603ce074905281af164c01b8a770a8e13e41e48047132a266465e840d178a3bbc2d284b9087e220408084630c62030c06b80d103fe48b401381ed15b613c46418b9c8157164c01b8a770a8e13e41e4804701562ee465e8bc50b4a12e476740ab808e00dc53b819f15b6041428d819b097e31d490786830436084c1bd8223175a01cc5f2807d872e484a039cc13103100be01b8a77008e02ac5d6825300e62f940ae87ef1d2a164c01b8a770a8e13e430684e70b4e011c08c899713263dac0dc802f17c61bcc3908439108a21fc1f983f5167201f43d7868b0bbd02ae0398be502ba00dc53b8575006e29dc40c88810c6221fc59c85930a8e1fbc27c80ab005e00d4801806f0ad60e7c28a40ab806e29dc0d088810fde3a542c9854709f20f245dc82690c1a011c4cb899301562f1408884cb018611a2039c15d1772164c01b8a770a8e1fbc27c83c9008e03cc3c38bad17c62fbc1b98579068240ac56d8b9d033606dc32381f5072e3afc0368073085903ce0ae8bb90fde3a543788593006e29dc2a384f90792017c134860d060a2f1424683d30156433c63780fd175902ae24688810c6221fc0e0803714ee14640ce81a121be11cc05580f2860b1d044734269806e29dc0238569086a10dc5e285a50996118c0618ee700dd05762c9803714ee151c3f784f907923a543788cbd09262f1477788810c6205742b481ff018642aa129c19b033e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd442d482170ffe32e462889130446168c47f85071ff21d0448d44dd91da164c2a2837f114e261424d85bb10fe3c4426e85210e2e246c1c88b5311fd1c5e2c98545093616ec4408ef110fe3c44424878f0d3a276c38b87588d3b0054012802100360e4449145218b26151424d85bb10fe3c441a8869d06ea21242d1878f074614843c9839112d6202638387588f27231c4a0469d86a2246c2d985a30722231a26ec593130a126c38885450e723e641bd88a70f1e1c447ce859319ae45da1dbc5510747168c1e18015004a239c281437f81420dfc45383a3076e269c266c015004a008400d8ff912450ede4538fdb06fd0e8e41e822906920eda050c0a113210dfe45383a3014213341bf89cf11ee261449c80ef09ba49444ef44dd86a22152266c37f114e261447684cd09ba0dec90185930d0222544d34681802a0094010801b1245137624d854506a2164c2dd887f187224cc42a8c571281133645383a38f1e229c10f908886ff1a7422580a1114e2614010801b09ba0e8c10f8117099a2394497893901961b441bf8936899b0054010844b01be23b424880ef019635221d1c44b014213744c283c30042006c26683a30402045c34088f711e612347a643a3899a13cc22580a109ba229c4c2878f0f26202449780cb07452026453878f21111e4e1e188f711e6123477f44cd8896028426e84cd130a008400d8201022e23b4340c491223113364c280a1089613741bf80150042112c06f89d7142e12347fa437f814226141e185530b46140c0b684cd11ca12441bf44cd914e16d40d4839119dd0dfe0f68939019627fa050c8a7045a229c7c38681114e1e4c4c285a910be133405088ff1222243c47181ed0b32326c11384371236188c39c891309ce0f2c43140a190be005400d80a1099a008406f8681114e1e4c47a8809044e2394497837f123a24da404c01500360284012862303222dd450b880913952dd61e181771b4635341e580cb11e523d649989c911ea089c8c94681914e16bc1a8898504022dd4117885f099a2474340859f0a0d1a0639987410d022e743e18a17139601e40b84b9d967a274a5bac8a70f26188c8fa88a68d031a044884b53921221244764b3f8f2a057253bc0c314ed2cde16a83a6965f126c24c88f8937b08740d489bc95b7277c4328bc894ef0f0c1e391d71305239e4738888943703bc6cc49bd873242c24cbc6891d41265610e90b093273a8c74c85c91c3d24761e18015004a11b463388e78e0e063a466c1771b89232e70e8d830d12232607788fa918f1d0428344cd87860f1c26648a786e625e2451c225253121be26c822505bd21961e183c70b3a131c2304473893a152432783f108e513362ce84cd08c1218e893840690bf0f0c1e28b3690ab1d042d985a50a0d213629d8ee2909307bc81a484390fe409241ec37512b520d671e8e37061638f2411d0f122591a2e077868a90170e3464f47c3886e07bc2d485950ffe1f0c3f490bd11f51a0621b81ef0b52244c471891b0ffe1fa434047c593b6278422b89cc8f87067c695477f8e721a243b5472583ce434489646958b0215ec29b462f8aee24722e5c5a31111152e2ce85ca8a13067c31744f78b3e172a274cef50ab2403a239cdcf1fb910e608e8d06882f0fc41e5843725663fac23943f590b611621bfc1ed0a960f2c0658177113d0a9e0c58f8e854b1ce48368d0f087105763448e28827f1a2477c410d89321a240ae4097844a48c2023c64f1be900de01b804716622c8c086822513f204fc5928fbf16ce025c59987851da63f240718d68812f04342aa822114920d044a3894b0e220dcc59083930e8e07d41bb8b1706fe0dac1b485c9054e0a9417482e7228a0fd483e8533205e025c21843f5a1f20ae404b825d051504fe591810d044229241a0822513f2101403c813f0f1a3ffc599871106e62c841bf8b17069e05d469685791b7d0dfe6488f1d0f862caa09fcb2f16ce04fc1fa870d0e220dec67b8b32821b2cc43928405021a27e47b3876f165e2ca43278495082e2ccc344923116420dfc67a87c5164e3cf4524410d96621c942cf810d0f1a1e145978b330e2204fc5248f0d049b0dcc590413f86820c32086cb310e4a173c3118a4910460d0403c82f71c06347413f8279050a37546ed8e2122ea189c1264047806e08043c884f7027d00de0238aaf006e0e743c8822d045e1d8434a854f13f2292458b819f03ce05d4598854d067e3f443e887d31e2218c489a8fa1165232845934037955e011c27481190462155c591859f03ce043401b8fbf0f1a224c59285cb164e128c2608b2907e203bc8958f3b10ca0e84892410d8aae0464591859f16620ddc58b8f5f06962cac08685cb091214247e480e3164e1e2c59484bb1ae62c92284c59f16620b543578ca11da62ca459287bb0c9e2ccc0bf8e6e821b0ddc58b8f5f165614fc16a81e70b3e1e142e48b3310161eec1b9871116522c846738509021a0e148d488bd11be42ec321864f041240cc592410d928e252c3418bf3063203a45928cff095e1efc086450982323f240718b270952359a274c4e9008e27e41158a4889d32abc5918b31128e252c1a0854d06e62c842748b2b09e22ccc405908514c212e2278c39522ad13a61a08f930a121bc47b9880a80971e1482340478096011c55744178b3e1e140bf8e20808f) (ReplayFast.packedGroup 6 0x1ad435c8e1a85f737b43588dea84ab164c17d42039d7e14d475641eb8d564562094c3990d56045409491590ee2317a0ccc6ab03520e6408a9159043614c4822415d832e009c0d588b28193165c064817b03fd035e12b834b050d006e1c39216802b210c00a801b12f2252c3c7807d8e8e18bc8a1401b802a210c00d80658b3e1d1c92640258b3e174427b85570461006e34081e71086006c01280651296210c00a899f0d0226144d383810a8a3d4c03e928b11da24244c18a3d1ebe21ec06189890da225f203ec19911d901961bb895a804b0ddc4b092ab1299006e4218fcb002b019406b8843004a0e2c4bc8843004a0e2c00a8681040201944cf80010036008408b898511da03bc24e8d8109c2112c24e82d501de26442c98a77202d009600a80650d0208044cf89850bea00842f7801b0d5a00941ce87950002045c03e8d8902ba232203ec9dd13c223e4597850a804b009403280d6804b17d42f786ad002a01944c28025167e271a012c8430e8e00942bb807d2286254a03ec5a50b461a044c2899f00ca00542fa85ef0d5a079c1e1868902ba38343aa8e231c4e26442a284991312260c27a8455113500964c2899f0d02210c03280150bea17bc356874700fa0f1c27689a70d1232dc2c589910e221a2465a85a90a8a1264760887f11062ce43d48f91212e0dec07482030e6a1cdc42283f30776164c1d882d106720d8c8bb87f71bf2180c121830305fa207c171401580ca17d42f781eb0d5a09544cc86810402267c4c280210036005411689c70d12000408b88f101de361200ac015004a24740c8837f138e24344dd868902ee369a1bfc79102ba269a12ac0d70d020e742fa85ef0d5a16dc100899f130a0054010801b0002045c12a886501be0dfc47d868b15b50dfe3dd88ec84ab0e74000922b1196193c4e687bb11e507ae0328dd7108501964218681133e261403282550b8207ac1bf899113320edc476849d0f1603f44c143b7933200540128c5b082648ac4be891d1212064432788cd13110dfe3c2899083d726642fa85ef0d5a170412a806510861a044cf898503d61a244ef837f091217241db8ed318b6274c3c588fa876f1a04100899f130a0f0c010801b245627343278e93076e045c47d80ef1b350ede20984cf123a15f21bfc985133e1a04421806504aa17042fa85ef0d5a07ac34489df04020054012837f2456273424a864f076e104c48e891b0322276c0bb8dc0876f1a0410089850042006c08b8a1b11f507ae10081eb13be1f0c2e483b706fe27323e1c2010f863b4c62d837f13a623ec244878a8f8748ac8e789cc83d71c441c087bb237e237c32187c303d626423e2c59f0eb91f0e38882010f2a17243e283b703ca081c804851910d20dfc48788f31e7a27222e0c06512f10dfe62d837f04610ede20284950c9e48ac74b425580ca16dc12a88430f2a0edc955894a876f17e401282f12526252a12ac2551086269c4a583950c5e3b7a12ac0650d02267c2a28985133212642e0887f198625e2032c6810402267c4c2839d076e218c2db854510be095459782330b8221fc78881c100c9095611485451d82220c78f887f1e22242412a87c306f6477242fc99f0d02218c1db88430716217c114891b033e0e1c8b283b3068e25aa42fc99f10c61514340884307163b0443f81c11e2226142db839d0402217c1194863876e17d42f7884307161ab43a38681114e218c4ef859f045a08bc3ad891d123623ec378889113b5229e4ee859f045a08bc3ad891d122a23e4378889113b1218e3408201130a0054012802100361a244c8822d045e247408b81911b3a371c07788e302ee285a1dbc791132217d42f7884307161ab41ce8681133e26142a283b7121208a459785c110fe3c440e0885f934e0196597806514aa23b21dbc545075a0e2c1ce81b110be0edc760887f03822ce44d3897d0fde266242fc19f0362408407482d105321d8242ac46d0656319a41ec86111b61fba281c34d07610cb6444832d0a051a0641e8680909306a44ca483d907a210e03e8972907b07d41c98edf12951ffe1a491528f8b16bc1e384ed0b3e3de2105c49d04151f0e2a3817522d51e4e2a190ff0382210a285c3810a151d961348ccc82031a2408047179fa6067c1cf916e8d3b036451e45218a4e0e8a26ec0791a1501f603e899e899b0e0c1044217845e188a03ec985114e085c2a2859300fa12642dd887f1672028463789a686ff15641e183c5013e10aa050c739212d01f6050807d114d085e4c888a7045a028410b88a706a2245426e89e1167a24f411380d6842f26144538217014208b41bf85f50bde1334356852113b61e443888689167638a411389368a43229c116891c899b229c1a884dc86ff2474489421783da0054279802506fe064405088a706a226142fa85ef0f2213743568217099a155476985c712222e7449944cda45613340bb891b122e265a266cdc51b8e193c34489cc842f0d4426e84f30b2e10dc2478217099a1f1448d44dd8b3e16bc64d88c6899b167c2d783510aaa316c2e385070f261ccc3a087c312350dfe11688a6842f16a439c8764814302841bf88a7130a151426e878f0332148410b920306f61a744fe8f1110fe40944c14217934e06644c187390f1e07b42a282171972088c26645218a8a2444637891b0e724094440843703da)) (q (ReplayFast.packedGroup 6 0x36e209ec6e50e3903ee010834d0ae90146114834d21dd008607d805100421e3c3ac862f055e1d1c3d0890f06d903ee0288021055e09143c782b1027a244c3ac861b0272020480283050b46163407d8281028e1b5c3238223045e1bc406c839d0d5e046412b865d04ee3f940c9892f047e31bc54d86830d422d2c0c8879311f6177439391290bde22f4870887706fd08fe17c83091b7504f60288021055e1e3c3ac861b048a0ee423d82810eb61572072c015010216c4082850680a31e3c028813d01ca011411f834701f60ee211fd1910eb103963c7805104ca11ec3ad8347001604f48838eb31b660394178413d80a21e3c09e823f106a1d6c1329055068e002c43d800f1bf61c0c27e83a304f6401413586d302be18fc8dd828a84f71e3c41a85a30eb909ae80286d30c7a18ec34a426587720ecc144828f058a1b6211fc13d00a21e3c36986db098a005441a85a30f421d642d1875b0e061c1c3ae887b05de40146d98cbf109904f6028878f073a0914088861b0da604f4028878f02221b4c30d823f04ca00fc1da82c9029508fe088878f073a0d1c38382a8827b1d843ad80e081bb1d1c1b64081878e2432028c78f00a203741118e41073a00dc3b085a305020ecc1bd829501021d7206ec28107710146028802101ba24443c78e4108f60d1c13d82850eb605541d4887b01c20b32028c02101ba00dc3c7839d0d5e04641dc83b304461d841bd82950b46248c09e827d125e01447188e351b1a24547164051873a01447258d931c860c1c13540518d5e0b7440a88111e4a3cac49b893300a208fc72349339266358a49bcd4b12670c1c912492f9c9a396c6cb8e45122b0b7411f881081bb1e3c1ce8915077203740a187610b46248e7208655050e091c8e6447f878a0f1c23f8014922b24443c7875908f60d1c00585a30eb61e843ae82ef0b0a36cc27f84611d6524463c784c5002a24541dc82810f1e0ee423d87591c82168c38389110eb924563c78759098a0054720839d0ec2168c383875d0102244643d8910810309144884021922a02041ce80210ec124567c08347122a3e020acc2e702b124560108cde91ab420456c4835a34a47d22cac3cb1d150ca623d915285531d841dc4021810209243c785a30f421d643ae875b0e060aa4070802112221b4a040c2990101085e48a9268825b165441a40818f1e18bc8d180810f1e0924637812d06f60ed4194875919be1d6c38182170502157210bc78f0eb21c0c3ad821686531e3c3ac87b30dfe0ca410bc2b5028e085c36b412d810204b423d421784920382096c08106721e3c3ac86f10492085c3ad87070e0632fc09686470abb0384369412d825a2b6453a8bdf0a9a1ed2096c12d0a8e23542ae91aa91ab1ed456f412d9be629e2040c78f04920ecc1dc822f04460afc14e86d70da6051c26884d7098a390400a80810eb619542ff408184921e3c1d982bf0da60ad436b848906f600543c78e410c8e31bc3ac86f104ae195480283050b1a2354096808112460dd48d8492394ea0a9453d491786ea2b2246ac12d11aa02065cb8b93173202045ca48d58f92245c55c8a3115a6235456b4917a1660eec5f0484d8c66213248ac6d70c661b6a489c14701f618cc36b475b8b461d0c37e875a921b0f14486801490f7092c43d894291f72d6c5ae808116b106465af88fb17090386350801501c1008e0098023032230422b6c1e7033e15b403749118caa40123c9cb8116fe2e243c98b78921f168c787469b8b0a1a6c80240e5803a004407240ed89d603b2486c4c50901065e0098023032d10ce87c843282d309148098115002a05a487c46518aa6194247dcac5170e22545c148f983ca15ac8418c9e8ca3168c8118651111123de0e5803d031d23d6005828e91e71ab417d46a78d4e1c6c63c48f1803a47f20b4c04902d1239e114809103b102360d5808c91cb1d1c4584681a56a1a02471c6b30d7637b23e1c1930f860cc2133c267166123361b98b189197168c91c462586961892464cc671d8e27ea329c3970ca504b68d58b548247048c092812d1a19048e68981231af5231e6f48d19024e356a459c2df075e22ea453c5a508c916862d08a9488c71694231489b8e12350a3e4c7c9231214ec2a08aa88e971d243a58d29239122662558ebb1385003600690a0912305f40ba8a92801f003c83c461587f6075a309c6150c26222243ec59310f921ee0df8db290d340f4118486581320a3a431c30b06121f7a42fc47b19a5099e1a08a4880b30164133484d8c7e0a22422c7b1004d06560e881948ae316042b8875e90870ce40ef48358a7a3dfa2eac3a70baa1daa411cb7d16ee128c504481fa15220d23fbcdaf06120c1c1858db08e9f099c79b874e8f87058c0c8465383ea44f2120c6010c42090444c86528ce30e5c338468189421a022aec5450ab902062ca80808a2b1d2c28a47b181162a8a0f4c22903d1015e2a080568f17153c6d647718b222132339c13b1e29042e2a0810a817f02fc339467d8cfa00523abc5490ead1b462b98ec88d17168c5f846818a7e30ca2fac49d14a917be29f87b08b8314fc8be457d891e33d2298c5471fa1142e04e91de89eb167c92644ed8b36491a1e1c5a3246d06f63b38f750379075614481d505150eee2c98822876f06a4906901086ff05dc53443638b422a3217dd20905f6) (ReplayFast.packedGroup 6 0x2b3241ac4cf0a951ffe32c86da8f931b542e486d288f343a406e444d889a11e41ae4789872a1e1476a923b1e3911e61bb8479169d18d604c822b0aae06a4081826721c6084c0a5834b03e218d23b2cceb1d951a6e930828e8c3f21a484942a1855a0a8483545d99e9600da2d8c69d006d1136010832486bb00845d44203872e176410182c10ec90a5639c85ab05290c961928b9882d3111433a4021804205a46438ad706ba05a42268479178216c450b838b094e032c7ac9041110621645ed8b4f17b2151431e461b8f1e1ffa226c44d004116c60b4861b004116461a4801a8aeb15d476843d784ae2fec195c3d7055d09460d581e082d300840b482510655110e0c388e686572e64010822d02d203ec50b878f06ba2f042cc85911616129c2df887f16720dd4562834907662c3c1bd906f18de2c420b4c16906560e446258021045a311c2d88c0082d30cac1ae802102d208b41c8844318062ffc6028a170e3a222c3e3888310b221fc59c8bc10196129410f854511f2407c0b6863d166a2d7c1a481d900da04bc8fa825701d21f34669416980420cac30f822d0b6227544eb83751706087c0b4461f8722087c1ba8b8706922232221cfdb00410cae1958021045a110c6008b0d1ff2311a221cb99004208b4195835d178216642c88b0b094a08b45858763088608b458587390a8a1c4443d8f988b230cac0108ff9089b08b45ea440b8132416a1d4c09b22cd0d6e35f8e1080430d6c010879106510d6e1ad80210f22089c8fa435b973229cc41a832b98de2f6a010ca7300420ea4195433b9dba1382195c021070e0cac119904a86572f54010833b00b6262423d8b2b0f7a0a64173830584ae0524954402197320c142058bd500420cac18fc78f071a4582010c40b06ba2f045ea85910b4e1e240108391142e08cc0658f591abe32e443f875907720c7c81b8e251bfa383c226835a881729cc5ea87c906ba102c5ec802f17820cac0f6861f142e407c0b68b2b071a206443f8b3917b61ce484b8bcb04ae0454761885e8c3f0e34283440b8722480c1bd840a896f12dc30f92010d3521361c68f9e86bb21341ae879101f9202e1bd832686bb0d745cc477f98ee20f20dec689037905a61a481a910160e343bf81f1030e05a4669435d86ba08b4426487b87062b5a426c44b02222f521aec35d17b611ec426844b02222f5443d888d871a0ec243dc227109b29cc41acad7033e409c5ec4793853a33ea3bfcaa721f2086238ec593145904ce1ba8b6a822304cc0888324888731347fc8b0e822331bc5e081330222110c19581a9043e16c45a08c4d1896164c1a8917b08f644fc61f85b906ea1bc45c38257221a1d0c7d845b1843e06a439c859317b20a943fc802f06f621fc10c8b39022a425c5e5444382660444128832a822304cc1928bc102660444221458d824e378a221cc6f14e6110c195858d142e2f6c40c8883109621fc59c85470e7200bc5ec84b120fe425c3418bcb087e0c6408a8cdd1f4a2ed22c6c47b011d0f460368d04822304cc0888bc086572b5c7fc8bda822316dc07d878f073a0c14088862f0dfe29cc22183b51f3e08cc8ff831f06560f443b0444386f60e34205cfd315ad0f4633e82b5055e036c0698249205e05ac87d435d8b4a2932192c37317510c161ba8b4e826704cc5cc426989a23fca128c80b0aee162418240d1835209441e840c181a2110c0fc80f9018104ce1ae858d064a16dc2058ad71e1a04cc1c98269022a0054087839303ea11c6673874706de22c41b582b906960974238440b8b62102c1f245b18b622bd22adc0db1f5d11c604a828688173d2c38e43e59e962c8a192cbc106ba16345d48593081611c45958ce7072a08042db869d2526382450b8237064a22dc67283e4881716dc2ad8bd917b61fe48bd840b10fe0e1467f868301d21dfc3ca80fc8eff15142d290f71da22f2c3788ca90e4e285c32384d10da91c761bb8b1a8db3036c148458d8b1a2f0231ec309062e45221f2c74d07ca270488b461b870e11ec90b458d870e163459545b186ee2b122c6ce09238a0a642bacf0f055d158e0688fe88ac314cc83e451d88be0ad2283c223064d0d761ae8b9908f34aac595435d86ba2ea4238c377169d0d765cc8bc106ba0ea6238839d075111c61c4904a87533d2c3b0435d86ba16dc1ce8a73075208cc28e876087532b5c7e9837b20950d765cc85a50e8e2c4c1c58bdb06ba07d41c483691832320c54a843519be0ea41118a1714e6206443f81c1005e2d3c5ec8b1f17964594344851908e10ea61c483b086bb29cc19dcad7033e2d3c8b28bd885bb158c16e432d9e660cb216ec56121710b1611791ec85530e0c3bf4295814210dc1ae42678aae08840d481da84cb167454a405b8492092c02d406b851609941118fef020a0204035814311ee46ec1418285056a092c14a890116460cec6db406b84ca088c035824504920abc888894280d70414262814f05161964040826704ee01ac8a5426784ce041426286a1090609ee2b990c684cf0414262814f0516196432a826504463fbc04090570d4209ec2228c8f1e5217fc02180d50dfa337c59182671b6e233214ac14323760ad44a1428b898a491213dc39304f501ae082814f01aa33ac681806a84f71a848e9426b8a8e400a132c6a1020a1314241888d0b0e11e20c8c55303a2))) (q (q (ReplayFast.packedGroup 6 0x1c1c23b84f1044a178c16f44f184ca243c21481bf09ba0dcc388834109db2e4c1868a0c89bb05fc5518265132910a64c3826582fe166c95c41bf88ee00ba0bfc90f06ee06fc967834108520e742cd817f037e187c3c2918a837f0ddc2ec8373168905fe48792cf06820ddc0df84dd02fe0dcc5548aba82ff11dc967837704ca1374278859b133e1e140bf84ec89e3243c327880889db1e144878341197e3a1226ec1bf121e0ddc967834107ba10a65548ab887bb0ddc5ab8785153506fe487826506ee4b3c1a085d9037e1c441b98809061a3d7450188590ede20f45ae41bf86ee17642a781bf044a3d8c4cf41bf88ee06fc967837704ca176448783410b360e74276897d0f0a05fc1a78d6d1d0a193c5b980cb140909961bb92cf121e15341a081bf0c5211dc48e859b04ca2b1c5548b8d0f0a1d040bf870f09e22d841be84b902da11b465f921e84cb0ddc23b88f908ee0ddc0df92cf012e2ddc5be84ed0af2282441180cb09b906fe48e854f0b3613ac2d78265098e0f748e58d3f07b64174007800d037e1bf423091d1004e11040af842884cb243c93c839d0a9e158441a878b08ee2474487869d06ee21bc36885b106e62aa455d8f01158e247c3a38a6104ca20f456145b186e616c45b246d193ea2aa4505469d8f160ddc4f280370d3a21ea2b0c78b121e228c2b0833d068227922b0c8a30f1611dc2cd890f073a224c3c2817f069e15845048a050c9e3a122b0c39d11260d3c3c284770b36243c3c588a30ac224740ba8dbf037e1b42449c90f0b3611dc3c588a30ac213ac1bb8a09140a282c327837314c2280c41e81f50e8e2a545034561873a27bc4f5864f0ac227c43c2817f069e3a122b0c7111eba22f442c8b39107a32544f6856113d11e2e48e854f0b3613ac2d7839d02321e2c80a84c707ba472c69f83db0462417400781bf0dfa11848e88441205e10a62ff83fb230a10a2437cabf15522dea404c37316b11e2e08c854f121e0e7493c834f0f1608c441a908b1012338416f890f1c121bc41bb91b10bba3e540b681fd08da117c6aa480988ee0ddc5178a6514c61eec534478b8f1603f4670478b921e49e423b87850bb221ec4be871106e60ddc5ac830d16c111de3c6890f08ee202493c4477873a01942a7859b0f1a11dc43788931eee1e2c4e089008f17153c2cd878d11263ddc3c589c18e0e22249008ee88f170e74032854f0b361e3423b886f11263ddc27689c08af315e43c549c1873a0d3c6b680cb06e62702276c54f0b36474406f800f09d90ede10e83b68dbf124436f42418d62090223fc47f191d2c764658ff293bb08744ee4b1b8ea249fa58cc5e123290536248814c8a03140448748cb878a232a221c3490885015e2cb80568c0f181c91043638aa60d8a588c7f9121d2c3e4919114879b27741e642938a920a4a1e0c56907812c36491906a91634b0c4584757895e1d5a585c52f217d293e124912e82f305e48914509892e142221cca4f21a6048421c4adb8b36153c15a82af01664a3256bd1e1006d038e0718d548bb7176c2184ac59d5e4a32554c90f0a9a079c84283810de243b46974a6190b245b4530872895471c1c7b947198e32348a329c3990ca52a6e2cd87a08283040c50b81409527078c1544265899e166c275843f04ca49040fb856318c20a4241acf630f0a20d411844778f1a11da53bc43714ed27261ba8b8e9197179c2fc89c88e973b143c044758f0611d2368c3991989194e3a591ac8a43111c2d188cb0b16350c36886fd211d0e5e383915a84071d3496041298476080a060c39703ea1d341b789150a4224540d681af0a4e168c06091e5242a194a060c5a303ea04a4275870701823b32461d00509e90a868e888c30d460a82479c29909d627ec633818924b62326890829104c9178e63384c309aa133c46490310bc2178c4794a8d8ade3ec4125900494ef122c834436383120d8a1b2c365236a0daa539c375158d29763558c788ac312d421f8393022a15842404a5583ea0e4c1b790fa888f060c0c490f880d7111c03540c19d5603047d34511843a1442526c481002928b65d08a1b86ea2d5a50bc24704920b2a20bc53d0916105a36cc5870532448436c846693c3077487181810116326415a49df802a471a4eec34b0132438a4edc4b5212927662d4910893af38ec035490f93ae243a4e3c3cb138d275e1b98b9f25562cc24a6c94d06612756378877093a7061c130832e939f13047b449cd846e31ea4e5c38115b1272607083c722c600524e3c0cb1d6927061bb8b5a93773d2c58e499f86e62d924ccc0d92155265e0cd916e932b0dcc5d0497d86e625f24a9c95314f5262615b8286930b0b44169829b182925860c3896093070264491830492fb0ddc5b2496184c20cda4a9cbe10e2e2b7a4a6cfc5065d250e25a903a9273095c89944678b3a0acc2338465098e3cba49bc1150f350dfe0be837e92672fe465e8bf4925f0dcc6064923848e0914143491583ea0e4c40649138a7a4a7a377c6ff0ddd244691d923e8ce319c42928625830e1892487c37716a924362ce84b520351eb62cb8f6b0f5a015a0f5c39903d62a9c00a843283d70e640f581150a6a0862355c6ab002a34a2480c37306ee280a47dc373141923e61b98b6091430dcc5d9467f914219fa47bc49915a921ee1b9837714b921a638b885f86e6) (ReplayFast.packedGroup 6 0xa249378271067b322c93442d58f36043c49b8015072607d4238890f1622220c42c8545072607d43a3836f1e96243c3888b17067a42348a482d516550c9600487cb00123d2c59642d58de20f32132c51103e2040c10e81a91a2227742e98523108906664828265084a10b44de88fb1ffe00bc3a08399033226f458888811de2243c2c9854503522c7c16a837706e600241ce8b4516423d7c12b834b064a25341b08e53073e3972216c425132910a6378926e884b06a40fa89370f360e4c00a810f084a1d341b78f4b085211342168ce70ce22392216cb1111023bc44878fbb162d10a61c981f50e9a0dbc3538937002a1e6c2da84eb0aa61482212cf4b16650f7e0c39182879b24dc00a879b0aa6168c2238d4284cb241413280090f950d8627184e10d1a18147d8430d8f2649a2132c937002a06a43cd826519ce0c343a6867114a90c360048f4b1685099600483771375085e3468b928377095c0ea41b7839a308204bc4af0e61020e7e5802e8013243c00480830b5a079c04b844d09ce14fc2cb81b703760d040cf837308ee13740bf856d0e7e1eb43e887d707421bc4379803707923c4441b8f73133241645e48455089e114c41786c70d96199c43a86490e3e22a4438846f0d2506ee0dd890f01060e7404b8413130d06ee4878097010600dc1ce841306ee296c12b8ad6836f0024487839d0106025c209844d036e0e0426e81bb0a7e2a24388878d09b21b5c36d86830c8e0e1445e8f9d0e4d06de0dd8009121e020c04b844d036e05dc1a0819f06e611dc0bf87ad0fa61bc401b83c91de23dcc4cc89331f7e24ba0dbc1b70376243c1ce8083012e104c544859f0f1a136491984f50eb2246c48c8745042d06de0dd8ce0812f06dc04b88fa836f00dc9558265012f06dc186809706c2020c004844d006e0b541b9838109ba1eec3b18201073a29ac1cd8b970696379412b8e610b92397425784a917262e5418c8ee1013e0b1c143436199c2025e04b81b701060c3400480370f76167c1bb895b12ae2d3414c8361055e15d4158825908f10d8614c859f0db215d406e430d805e06ec1b98083036e0e044878201073a009427a873320da237c32192c901de2e5a172c5970b322f02012c78d098200920dbc5b1036e2652132c377140106de01b92ab06ee41945ab40d185d215ba04bd2ab006d020e212808310be00dc955842504ca020e04185e301a2025c47d40d1836e025c0048083089a167c11085570b9a12241bb890f06e60344172833921c6027c5c942e58106167c11085570b9a122416a82e506963402172c373012e0d82068c2d50a7e08840d485570542034419c81dd21c605b40368807172e422c5ca40d185aa0a8432782211e120dec6de8aa7022a043c00a8b5d135203420dbc083012e06dc7f3878d0b3e08842ab85cd03520dcc4d689af006e0d2c1e685d304ae27820dbcfe70f1a228204bc2e501070c342cf8373010640645c98097010710a4004844d07be17641b98a0d121e05fc378837306821c442cf84ed01062e5c08a90c71db1020e48782d502fe1bc41a081770a7e167c34480830c8e1d7c3998589212e175446c88db06f63bc478f80571ed606dc1e4819b00da085421685c90eb10c36186876f121e002422685d706820dcc2b083df0c9e40ac41e8b9687bf0f7c01745d7861a1dbc2b085d7121e187c1b98b6e8c3f243c38883731eba2a0c42c883c8baf0f7c5444561812e0c361ef8009089a243c388859f085205dc1a0837302fe1bc418685d9144a193c7ae85c1205622fc510883d1de23ec451180570b0a276a186c90f08520d041ef8711061a00ba150c64f054110a62ec898687bf0f7c1b9878d001211342b08fbf00ca29fa1efc3730f1a3d9c004844d08520f7c2b0cf9d02fd0f7e7df878d00121134487853f00ca27a454083df0196128c2b084c115063e7482645619d2244146bb442980121862212c59f06ee00244878561089a175c2ab8fd91e7a08ac7c485cd084a12242618bc90bc610a45658aff1612193c3be45e3801218d22ebc3730bae178c004844d06ee187c828817e8c3f23fc5198a2f11fa1e222f1cadf0baf0dcc2b0822519762e8404b85618ac216c63a087850f8915862b089948af31f0c8ad417f8b2e05fc48745618b3e418c2b082e515bd15861ce85611bae17641184561806e3d2c56f44f18e6e1e8a26ec62b121d11de487853f02ee49ea0bfc17706821f6428d8faa80130dcc1bb800902fe3d7c5a244298f1a1e1458a43dd8b9235aa150c6890d9222b40e08b390fdd0026487817f1ebe0e74214841306ee2804214890f03760f741c08377073a05fc2cd841303ce3d7c2a782d50f762d3423b8b4b019612a478980e9054212ec004928d23650a861ee8429121e06ec16a837702fe3d7c3dd8b4d08ee2d2c01b895b12ae1c440f386af0e8e153c2cd8b4911e6152432786f10dfa175c3938339117e0a843189267220511de7af895b12ae1d1c275836311910f760bf8f5f07b910a60bf8f5f0bb209961bb8ab8837f431423641bb80ca00ba0bfc90f08520d0426e83731552099456682650b36153c0bf8e0702da10a40df83730e0e22241e48185031a247423b8d3f203206ea1ecd005258106ee487834112de2e5450684a9219643e441987d3166e06ec1bd819b19960f6223bc4dd0ec606fc0bf8e07031a)) (q (ReplayFast.packedGroup 6 0x2ebc2098a0e81e720f43279256818f123c14a40c187ba3552040c15f23c901ce3278549095e1c440de883d07e20a8442581210829017e388868900be0fc416e405f8e2216ac327883d07e23862004c08100e600241bb832500be1c5c2268b330e824b0458b4009801201cc5574009818201cc126890f01020d040d88009073a24540cd832522de0b6c063844c818301cc13280f3025201cc1bb88cd121e02041a081b100120e740608915132e1132079cce104ca01cc079812986ee2ab2079cb11110621644878081068206c4004839d122a0ddc0cd85dd22de3e2c22686f1018f168c0cc40c1818204a2039c373010201cc0bf80f306ee2d140638869033b34f422640c780e605fc3a080f306ee2d1448782db1f622e544b8896d1622220477886310b2602042a68341036200241ce839905fa11348b7817700ae43f40cd819d034209ac1e9880d03ca01bc80f80c711a10bf6039817f01e60ddc69e8b4485b7020416ac6f10e0e413c22640f3921e02042a681b100120e7414c83951e963b7c8f192c3046a161c16d86ef05aa179c1e28015124e1aac243819f01e50b6e04081b1073a0d3c63d417f80123f7a08dc29906c901ce040890f0a9a0d040d88009073a046c2c98b1110fe22044418b391de221640bf8ba112da25c4388928b229233f456686f106ee2d147a282db089a45bc0bb8057033609ac207807310190b6e487808106822c4444188590a9a4524378887f167206c4004839d0b460664406837b20da1ccc9604199921e02041a08527033647e46a1417f9622220c42c88811de221fc59c85930102243c2a68341036200247a58199257611348b7871702ee05fc4a9902b00ae146c490892505fa09ac2078edf00e70dec280807320da1ae431087370e55066604083771572017c5ab411b921e02042a6834100122f845cd8f4b15b2272c0f388310e7e2a1425c8b51089a1f3c5db40e384ae15e2040c37301022c8408d89050696038c04c89230102095c06b827112e60cf41b740e386e60204590819900120e7411b811b064a2c4443f8f11120a038c0f3834b18f60dec103851b0799038e0cc8acd01030b6c1cf811b074e1bbc1928b11070a00bc4828f5f089a0b6c1bd92c30e8e00240cc80810696339c441884b10b2243c2a2839d12960d8459380e301322c3c323872f0e1a145c52e8fd50cb62c92071c2371f92038a1d3c46f02360b6c1c08009120a06641bd808116650e1616d846f0702046c482800903320dec0408fcb166502061a58ce7073a0a6449c8c7b046e11544c1813901010b56353874705320b5217ecf450de2114a16dc9050236339c1928b11111620e4441884b10b22204778887f1e22243c2a281990012111c16d8f5f0e8e11bc0f38207259200bc0cd85190a36068c0d280e9128e252c1d38425070a2ccc1ca836105fa1564665862511c90e161c28cc30d062ca4604923505f910961928b11128a252401781e7089a046c482834b110a20dc441884b11023bc4318890f0b260664004839d046e27e489f8b67019203ac17e8b2513e61e7c22590070b721824330867e874f252c017834b19ce0e741d384250e5e08dc32386b901322c3c1c28395166510967018dff072a1e5216dc447120a046c67383251622220c42588811de221fc788890f0d5e0d2c7af8fcb08de079c10392c90a3203a4238811901320204491842511a60b6c17ec42d16550b6e19281e7162221fc78882070a36222c41c888310b2243c2a283a721321cbc3018b3316560b6c4a48945164a1e6437988170c960bf2238c325162221fc78892c901d2079c10385190336241408d8f5f0696220c42588811de2243c0cc8009073a08dc89f847113f22ccc5958b2519520e1488d8b290d062a74593447183ce2c4443f8f11040e06940d1851b2592220c42c88810c62243c2a290990e5e180c4fc8b33165625244a28b25019203ac3cc86f30c9613c217ec73705f911be2238199155d11566318257069608dc0a3898310ca19a49154453a2922b7a223d2ab023510b6593911b16490f3608d890506960c94588888310b22204318890f0a8a0664004839d04ae2fec15780c3245a05b493786f10e4e191c144828f056e02644e642e1903a0b82136cf451dbd046e6708325162221fc788890f033200241ce8377085a079c58b844716ae0e041c28cff040e1a0c07481a5079a00bc3ca8cc301fa2d2c14c84a5055e0b3c13b827504e63a241d292c71c96349c11b8e69023609b21e6c325121e2c4443f842d06ee111c5ab838119fe03a41c28683162e22043188199120a00241ce829923c228f416780c304ea09cc916816d03b20f3411b444786ee1d1c58b8299072a4a4c1b28edf0dce3d12216c37703322ae2212c0990b4a40a4768856302921ec464b90ea81a31bfc06843cd8272051c16782770da90dbe04c80d7069615bc4b0926f182a060414d898286c31a9c2d28ed124762c6c934432580123fea16ac9111da1099600487fa833324144878199064a164c71c82d506c20dbc506897312de09921b0c90f0a8a164c71c8b1110fe220c42c82d506de0d2c7af88811de22ce438881a912e625bc5cc8b2104ae0d84378926f1e8a2584886816d030243ec2f285ed06f62a348368b950ad6407a1b7c37705aa243c2c98e3916890d8612b834b0a8a1c9c74a864702da) (q (ReplayFast.packedGroup 6 0xb4604782d1197e28b45aa8b450b260a941bd8f9e85a3023c5168b45011e02fc0848b17103221fc59c888314020e340f68b550e721c443b3802f12b625544ab89590d061a14343868907822d3401081150b463b0c16882d305260a6c1378b49004e154412c91d105690e8e3c787590f421bc42d184e0817f0e4405f431f89d6168205fca7b063e0e240fa874706d64b0c04785b5050e0e8c589878f109a138c66f80ed07861d6c05f85ff01c2451a1d1c31f07460e240fa8edf14ad0e8e18f838903ea3b7c1d1808f0e8e0da438e887f11023bc4279907d1d86149c90a8a5908c63eec01085a323cd118e76f8a4687470c7c1c481f502123b7c4f1431f863e29aa185c71121360c2c655431f86ea023c52d41ad86ea209c0cd89151721041621a846280d713140828533035a01aa082c1051a22275a084c109001206bc1ba83e5172106be047819d80122d1a087c00914be0dd41f28a7c8213088c047838d2336149c08483a30281042666f83b081e30dd45d0408f863e3d2c047800917220c7c07881ed0a12067440c88810c62317403740f1811e0024284852119e2158427181af0aca113438385a325823d143998bb1011e164c2db8009054a03c44bb837b021e04244068fa709bd159640c88811de218c40f68009209e05dc02b806f0de20f240618a0f2156158e7d08ba4835f1584271831f0012023c284852119e2040c2b1844d0e0e168c9608f450e662ec4078c81910fe2ce418f808f0b2616dc00482a50ece25dc1bd8683101a0b4429381af053603c22b1c81911023bc431881ed0b4e0024827805700de1bc41e48bb113321ce43f38ba48ac3023c28485b70f2a0b543ac452180122eba284c08f001229b2278cf330569136e0048b90863f0024591808f863e023a19dc25706620cdc0b1818d04c226120a0c223071a466c0a091a2811f0e4404742ad84e20aec3a542538de2497a047c02f04a620641e288810c62023c1568f4b06762e840f6834704ae456c886816d0bca17b42fc84f086770ab47a5808f0962094c40c888110a621fc59c83c50a8e0e3417b859300120cec1a3825722b615bc886816d0bca17b42fc86dd151a136c4b8896d172a407c06585690ad60de422d907f105619e4330917e89b705b440c88810c6221fc59c85930e7207b4050907f1f4207fc34186870d0a25fc4c08bbf01860f0408a8c63089a0b4c14d818d18290cee40c88810c620f141a3825722b644340b685e50bda17e45468b9f03da3e845e342ad9666023c12983c5071a00241a383b1055a1d1c7d18760855b2cc45908119103221fc59c88830b6e002439c80a120fe1d8459486830b4604548e982d105263c8c5928d3f0675023e12982ad078a023c7a5834704ae456c886816d0bca17b42fc8a8d143a284c50684a503da136a09fc48f027d10ce2a98432896f12dc435437d86fa4762283d279153d10567b68414881f0884207441f8042107a280cf5f0ca1138e2fe88ca82bb05740c744b78cfa12da134c8cb04d1023e1c691a32336023c2bb852703360ce4455916f02da350c01043c58de21c1c27041b39032220c78f884b10b22204778887f0a8e169c255864f1eba06cc20442ad871a141c4fc4261822a005487c404384c20cdc02182ac850f1d4489c4253805e0e3428084b10e3a222c3e38a491e96094c48c891b15562a2c0f6916109c61f340748c5d025f095c1a3812f13fe01b40b6860f050e456c31c833c84a73d2c38e88810c6221fc59c838d0b2629e41e28ec3142e0d1c12b8cd302da14240f285690ad607b410d88dd20fe242c29385290a6614d4541868319a2094c0218bfa8a13164c62e81fe878b1c7443f80e9022a0f145384501871a141c4f344f381d204541e28a5089e33e845468bc889db42ac5e443c19032220431885930b4e139c0bb904f0dea1bcc42883c110e5138e12b834706a207b4669816d09b7136c4ff44e1a09e00820f5c5d303d5137e2938d428813139c0bb805710e210240dc44938912124c4db8b1c88f321241bd8c1b13662fa460e8cf1163a1ce423c44dd80122eaa25cc00915f1126e24d8c1e893b41bc23b448780122bda23cc4891f3111de7fc8adc88e314ec41441418aee149c0a0446f8c8e17ba055c20101550a4e257807910b2212c78f8292836b22640da84559ea216e2149c2930ead114e0858020888f00bc5d1864f175d0fd6436856907e90dbe279800902ee0dba219c1cb1b7110b63478c8881df0fc424b85a90a9a067c07786910a1222e43918564884b193c24a877e884315040bb81b8883f002457a424d8aae166c0c5889b0499105654f8eb68827079c570440f8aae438a1f6c73900e5049e6f28d57024e345a1eecd150b1a3552023c549008d0f4e5538432879b2a4c85e43c5893a0fb21d3c19f0a8e414a1cfc14706f90e1624884a718550e060d68e3a86fb0f141e38a4c86ef050c8de405d80ba23021b9c5770f810dbe4488a5e86c3161445343598bc21c2a1a0cbed15e5094e2da8252822f250c2918ca080c7045c1ac8063022d01fe7a1807e864b101426f42fd880a0fa216ec41f1e650b6e16d8c2706fa2fe216dc38107062faa150c1ef24850a565508a391ec22a02132cb311ec22aba126c46d0a9e166c21041bd869a006a0d0c681197902ee05d80ec833313ac562417f81860f2444f412994da) (ReplayFast.packedGroup 6 0x2e3c4df85310fbe13e47e9819f20b20d4c39080350372102421e8205014a233c7e3417b83da139c04785930b4e05ec0cb81af0e7207540f583751d7221fc59c882f014210d46648ac283d71c440478375145e06cc55f41d5811e245a054c0a903aa07ac0fecff9143d07ae0108eb910fe3c44441884b11023bc47fc834903da08a45f3802f166605cc1d88bbd06f6193c25581a1041244b473b8bc901d20f420eac08f15be02a4010808f13ee14ec0478593019a1c4422182290e720d2490b837b093a2a6446f8489110e075449d893d03d62bf42ac809b0df6410a0f5d21108162c1a0eac4890e22482c24c81d50ab2026c1d486690df6054c49a91c683ab102c57d40cd811e2b72054c0a91ff2287c05480211ff229ec75c88831e3e2204778863110fe3c447fc81ed0a76139c2c985a702ee3f4c0cf905900de015c1e2835706a610f41028035014a0ef41e4882f089e3e143db879f13a226644a840a9811e2b7c04789f7011e164c0548add10160a92054c73903da0084273808f0b26169c75c887f110220bc3188ef1015229041e2805700de0f242278ab313322c02054c1ed0b261ce42d3802109ce3ae443f882f086a220c425885911023bc43188b39011e00240ea904f078a015c03783c90c1a00d422780a90ec203344cc87b7160620fc38881b307a9075639c8a430e22028483f8a3b0d0633246048107146e0a5466e911b1eb906be04781ad86ea27d20cbc08f06ea2b2a0bdc08f14e504ce2528a9882230c7c2008ff08213002417a8bae81cb05f487e408f821e00241f2801080d710043d840118022043c26d401187460044072808f03160daa008c3a30022023c072806b035207f416840118b2606b43fc88810c623bc42a280e5002207b404781a90896044408480c303fa07fa084c4c91f7a0d841e490ad1f610396087832b00d6043c047859300120394125824511de26cc2a1887d11023bc41a58c11129a062c4dc40e5811e3d7c072810f001201ac084821b04d62e945d4816d0012043c591808f08521dc2072c10f01ca1484047834b021e00240358a0f021212b400884e3164607b40478257056a0abc061829d13fe05b419b926904e219540ea40e581ca07ac04740e580220fbc072410980122e8a072c009021e06b42c9801109c6112c088847100d6023c07285bb110218c47788a0f16460d2c084816d1d2a1bc40d741098b76220c425835103b201b4084837b054a30746178fdd0c8e47da084c3d3154e0422072ca29144d01ae008810f011e0024072806b2002062c1e084d7163901ae04781ad0a8a0874008810f001204cc035817b032e091c12489b3136a26dc812887f038229dc87f80e90d060b3a0cbc01101ca11d404780e5043a0044099806b002a0edc1bd81ad0a8a0d440878593001233c423c849315320dd45b8417b811e0874008810f0012292a099c08f1ebe0396047801101ca135c80083cf011e05ec072c10f001203940998269049617a412285fb12ba065c38583008267023c4de80e5021e0024099808f043a004403581ad0a8a0d4408785930012212423c849319e22e941bd8fe315322dc2072c011021e023c00480e5049617a40098245137226cc1f58389075e26d40b683350ee10e2626883730a21039604789bd04d206b42a2808f043a00441a8810f0b2600242888cf10aee161c2c480e5071205b40c3901106f6407423c8493174a2a6487e8c34879f065c58e43c186ea25721d7c9b321fa26d2134c08f04d2004600883a3821e0caa17acfbb168d07f60b6868c83e31bc406184b2802307c404781ad0a8a07b408785931ebe1134008816d0ff21f7c44086f10c623bc40ff84f901860f24855826a8023023c1b5801083e3023c008817b8ab22772008c08f0022062c0b6817b035a11342c985450012043c51585bb11023bc474a86f10c6206bc507417b811e26f4047810f0b6e1e543178510802300bc0d6808f1ebe113427383a30e820d2c2c985450012043c1c48a2b0b76220c42c88811de2214c43f82f703da0d440d885b50b6e169c1d786f11d2a163c0bd83c11646095c1978cd305ea007400881f1079e20bc21a858b0eaa169427280df03fa35da1e7c3bd00121cec39e83cf0c92193c32689b10bbe20143f9844b019634844b184e501be35821e7c3bd0e521c9c389897517460d0c1e788248783002450743af811e043c937880087130e2404743a3811e043c0d683890b2615140048a2b0b76220c42c8cf1164649bc37884470e4d0e2610e8cd486d706a4346430d8e361d044358fb10ee60c32195c00906ea2d1a168c10f0012086c135c1ed0012158c507421b8c6222045078f59174908561258fd683eb0cac15a41af83da164c00481ff01863e845d2811121aa42aa0d6c521021f0e34047821f0a05042601f8cd2817f1ac4733408f8212043c04780bf082a06b2087c08f017e043a0d6c5b7001206b2084c1af017f0e4408480bf074604247a580bf1032220c78f82d102ea2164084838903ea1d1c1b58369011e164c598833f22ca0c446bf916d04d6066c01086f10c8e01b410a821b0b46479c15c82c11e36148c29285510c8a0ebc30b42d182123d2c0478b16821302fc08485931032220444188591e3e0b440ba8375174228345cf852d067e35fc010826b0de23f0469f8551172a172c1e484a72195))))) (q (q (q (ReplayFast.packedGroup 6 0x407c37880c30792031406190ab172903167fc8c6f09d9026e15a82b104c60d1201ec02f18de026c5d0809b02da164c01e8349173e2c848ad82570de2334c84d81a7042d026e01780210b2600540218ff9007a0d24637809b018a269c258816d0a7616f4441884b22b6095c37886ff19a60abc0d3829d0d1a2c340868bbc818b31bc5f3409b98de2cca021c09b0086008429d8593002a16f4441885910fe2ce401e83490232023c0628aed18de2bbc1d9871106f61da4399803510d60f5a062c09b004214ec2c985bd10fe2ce401e8349011e31bc1d9837b093a2b7a04dc0430b26008429d803d069200542de88811de20874429887f16720bdc04780090f0e026c3ef84f90de20ef41e4860d018a2bac576892915de12c437980cd15ca032c80f85690ad60de422d907f105619dc8bf40cd8f0e2bbc495834912c216f443f8b3901c63ec485581810e66034c013907f212e1a0c46b8ae6818b164c4408ef10a7613e430683c9077a1bc4318887f1672139c04785a703da07fc80f80c3018a42ac5818b01160a24c43798739014220bc86e907e81371e1c0218593004214ec01e8349002a16f44408ef1043a220c42c8119011e05b404d8aeb15da2bbc38880cd01c71e1c577892b069216942ad915b17f61bc43a98b0b21361a34571409b805e1e1c021803d011e026c56f40cd806a0f5a04dc593011e008400a816d03da033404d84b10a760d242de88811de2087444587c710fe2ce408c84e70b6e169c39c80a1105e41fc21a8683124e2b4c56a80cb1dba03a4097409b8f0e2b7c29d85bd10fe2ce439c80a120fe1a0c56a831915a210a484d404398de00840478ab10a76164c2de887f1672023c1328ab6807b005401e85b7011e0464119882c807b16dc0478015023208cc0b582d501360d1c8ad80e304ae00f402189890761026e00a80210a76164c2de816b01361e1c2db808f023208cc193837b156a2ac41528ab682d70d1c010853b002a1e1c2c985bd10fe2ce42db808f023208cc1d8837b02d603960728a7a82d728cc24e8a44827f0394545410d80da193c22a4101804214ec00a8eb901362922072cff914d5026e4418f1f110218c443f8f1103ce05dc0cf9059221e01ba00ac0210136005434c8a1c802b0054500809b81f6040404d8021021a05f434c87df10c61bc48bc874714f22cc47d88173178e03945dd410d813606f401081011d722204778801501360d4429d85930716043427c83bd16aa17740178955035e296a086c17714b504060108015011e02540be87df0dee2b7204ac08f157101ae1a48232802b026c00a806b0c3616dc047919880d703ec00ac015013601ac1c58a1e80d700bc00a809b004214ec2c982091d7221fc440888303822ce4778885900d60d24673821d143a23b43888387006a23940d58023142a04343f780e919962842035c351143a1c4447488eb035e279a01ac25d012a1a6c1ef4023822601aa00ac09b0b2200bc04d8015004600d401082f706a20e2c75c888314f626844d28196806b026c00a838b17cd008e047838b15bd005604d816b0b220d1c010835105ee14ec01780350e223ae4441885911023bc42c98101013a008c1e38cc90029008e1c3874702b20ec4011802104d22c3c930825e82031c44010835105ee00bc75c88811de2040402b81b3077a25ec0d041018e8e0e1c1d88023005e008429d8593121229bc134909b0de2097a01aceb911063c7c4408ef10c6221fc788853b03ce023c2d3899d14f245a44cd8177209e41640378057037203a410280a5018600d4306806d029e040438a86f903d622d2080c99b133a139c004810110e22eec26584bf178e2f440d6813e82d7026c2c883470136008429d85930b7a2204778816b078a00841c383b100461d1c29d808f0b26249c134825e82d70e1c1d880210a76164c01185bd110621644408ef10e8e0bdc0478a41148623fc22e82692556097c378858f21361c9c1e48a370c8e027447a9181161e3ce40fb816a84d3008c3a391ef04d225341b4825d052109a600482e7256224e43b0425f870e0ccc12f833705d20b9c12e88b1238e021c1378b0f05a60b2c319913a843b092c122894c8137087404d80fb14190876637809b043a03ec0fe421d813603ec104c08f13ed065e0cb81a0813731bc04d40a984520ee204dc0210152026c104421b98161a645b04209973e1a645a241af8d3206cc0d0409b8152026c5d041a19d72220c78f88811de218c443f8f1103ce14ec10441978c9e413c0d987212055026e04d802e8203067c204409b804202a40cb8b9f1d7221fc78881e7035e0d240808a0d013608a477a819b2192485a080c0211d7221fc441884b11023bc450683490e222ce40e08229172604040d0921706f62e5c5ca8c710f5106be01080a9032e2e7c17b81af080a14ec75c88831e3e2204778863110fe3c440f3897112da29ac104c177209e067c82c806f00ae1bcc0dc8205014a3f1c01a87af03d71f6c05182e30f4906be01080a9173e1c4453581b3172506b61f983790e6a1cdc88f4197815205ee0478acc81530084054817b1ff2286a0bdc08f15be00bc066817b011e065c0d6808f04520ea455c817d11ee329a0cbc0cd011e164c568909b0dee2ae20bdc1ed0a76164c2d3817b1d723fe443f888111060dd41bf8a6912ca25a47888ef11e3e) (ReplayFast.packedGroup 6 0x5ac5e48ed3025a2ef401780ef096e2f4a0b5d1a10fd218c40f3819f01961c94037817d145904b67698759177a1bc43ab40f1943e287459e8a0c81d7167c4f38a7922e629ac53d8fad218229c492e8a6f01d6273c01740eb8a1e193c7ce90b281cb2e6c5f08bdf167a29d203ec06b014600d601a807d0f2247a2064c20100d6028c2db823280d7028c116821f00d62b6403580a3043e08b42d681e718de28645ef898d13162f844c7871101ca01f446a8b9b218205ac8378fad10ee223c39c8bcd1ebe236428981a3034a1f7443388ad01d203ac01080c90f3e165c428843501e21d6425e84b70de22edc0968bc281e310d45e68991131a2864078802e81cb01ac637822d17c22f7c388898f131626444c68a1903ce16b4051821f0f1e0eb401780e511aa2e6c105816b20de3eb443b888f0e722f347af88d90a26068c0d287dd115a03a4075802101921e7c2cb8851086a03c60788bc31dba3e8435486a502da49a493740f1979a112c77083f7176e198c34284af0d89039601a8299238a03942bb857480d7028c10f800b01e231bc03e83b306f6164c0358add15be0a94566406b81e201f400a8f5f0eb60bbc2c9800b07660dec63781e7037a06d443f8f11225a143c5168d1f00d61ccc0d9886b02da3fe480f8b94836b0dec753875b0b263b042df8489036a48143ac86d70e0603820dac7f90e3a06d4620922f188906f6078807d18de08b40f841b58e3a1fe47ac8c4281e3028c10f83ad01e200547af80e5159a065e1ba8ab881e31e3c01781bd01460eb43c3821f002a03940788197173d03c600a80e50e3a220c42c887f03823c442a98f5f0b26079c005854501e23fdc2fa871100d625bc4b98b97004606d437887030dfa16e43938b930c8e027c1fc828d085e09c427f85ff1dee1a942228ca2836b25cc4b78f5f036a141412c816d030626fc01380c305360ac2078c0151ebe2d5c07880e59ebe03920dec0a3075a1e1c00a8f5f0b26287450f8895141a03963a380d3853201d495f40a38356034c051800b07721e4456c40d381a6028c0058f8118de31ac1d8838d005e0ec41bd8adf15ba12c42a287110b262a6456640d38146002c1d8838d13ed028e05187910379028e0058f81005e002c63581fd18de08040518b9f032e2f7a051c1e700160ec41bd8c6b073a034c8b88b9b131e262c5f09027167a21dc447816b0336068c0d28a750fba03ac17b82a70042032405187f310420d0c3cb82571b99034e0f384b10a8a00542c987f91fa609541dd80e51ebe154c43f888103360774318816d05da07fc08e8de31bc20be406941fd98de002c63583b90f2207c650681fd143107ae096825321f906f600583b8837316b415089fc836b207c17687f6836708fc73c8dbe8117022c12841af866e058c19841ad833e1fac78f84208357002c4464141801631aa080c5230a660782008c6ab0f01002e008847b058a0d340058101067206ac0478375135605020d5c1ab06ea2ba46038a870a9a1ed41bd9203210106ae1ba8a6b14a605ea09fca87027e28ca0cbc47717cd00460808339002211ec005834d0a9e22cc2e3837514d62e7c5068acd02ea15340f38fd10fa21f4c7888631206a3e845cb84b517290046080819700160b0c1ba8011173e3c8456641a18e823dba0cbc10100160d341ba8a6a82fb05b4703802082d73fe40acc37516a104be2a084fa82371bac82a410d8a8631042528c3c82030e1c23d85a3068e3b443a386fd0235038e2a3819f18d2467a02dc25704de3e9c19b403d8956193c4e18545036900d63a39142802b00d43c78329004214ec2c985bd007a31bc00a88811de221fc02d8fbb01a72d5c035c8771689016e010853b0b2631bc00a808f16aa010c51f403d806a1e3c1948015004214ec2c985bd11023bc4047803d1f762ae200ac0210a76164c00a85bd10fe3c4401a878f0232023c2db80d318de016c035837b01c6157c964912d01d2146c08089a317a612dc3508bc91f661d644ea8bbc820314ec2c985bd1102214c43f8b39011e1274836876d12de2e5c2b38683096e3ecc5ca89c71725038e0478adf0b2616f4441885910fe2ce4388876d0d061d6437890db0da501ae3c78f9f00d60ed2069c0210a76164c00a80350232023c2db8c6f00b6010c5f3405b8f1e454c0359196808716f443f8add10ee2e7a01ac043006a008429d85930b7a22047788fbb00b60e1c58b80cd853203348e2405b80b6008429d85930b7a220477880431f7631bc01a80c596ae02567fc8b4480b7010c01a80210a76164c2de88811de23eec04a4043804214ec2c980150b7a21fc63780350086079c02d8c4f171621dc0be821b0fbe407c3788e091885016e010853b002a010c0f38c6f006a016c062817d0fbe407c3788e09178d031601a8b5480b712c40f3853b00b605f41ba87df137e407c64e81f117ed016e5c78ff916c5010e01a8021011e2b2401e817d018900f60478aa5159100d6017803d0716010c336838701a6038c3888015004214ec2c985bd10fe3c440e085f511062164080894b16521d1c1c3815900b600d401188e481c70e1c59880d38f7a0a64066d18d0ae9031600a80210fbe1bc429d8747011e2ad470491431606079480f4035869200d2021c03d011e4aac557403d802a008429d85930b7a2204778804303ce00f43ef89bf09f2)) (q (ReplayFast.packedGroup 6 0x52131c51d002907a60f4801484c313c400a425f97f600520ddc1bb00290976136801484b7274c00a40d181a2005212cd26f0029095e49c801484ab2b6c00a41b5836a0052129cc63002909462338014847f15d400a4239a3c20052119ca3d0029035e06b8014845f471400a422da55600520b5c16b002908a676f8014844f096400a42238556005206dc0db0029087e14e8014843b0a6c00a421b8546005210bc2570029085615a80148417096c00a40cf819e005206ac0d500290826900870318cd06e639c81b881b3036400a409b81360052102cf4b002908060d4834b0c4a0774045818104c207ce0f9802683fb167c3af407d8cde043a027c04f00f9028e02780a28137013c04d41f9809e1dea088c04f022107c6027880e83d3013c18641e1809e0ab20eac04f0ca5070602788c2837b013c1ec41b5809e2a320d6c04f119106ae02791ba834b013c93441a3809e40ba0d0c04f149d067e0278b0a832f013c7e14185809e48ea0bec04f1d9505ee0278b0c82e7013c679416b809e33aa0aec04f2139056602782908293013c8a24141809e401209fc04f1f4d04d60278f7a8267013c762412d809e229208bc04f1df9043e02785fe804f013c013410d8a3e14a40f040fb85320052078c00915e1039e0738c171856125461b40d380120336005897681934a4c00a40c5a202005205fc2af002902a6027824920e102564a782f30dda1d7a027c04f0017002c00a404f801225e201bc1170fd100d6158801480470acc00a401b8d52250a00ac015006e2cb200ac08f155e2cc404a8b17002a0dd4590401580122c8c1c3838b16661d1c7908a49002a14042d1894b128e1514760888310b221fc0e08f11069a3e7c00d802f13f217d401a8b29164a008c04f804f052222c4147828706d20bac8a24095806e2cb404a808f00122c8c00a8a49155e3f4c1e280c50b462ccc7688238812b00dc0048b23165a3d7c00a404380860142035c0091845016e02d8e631cd61acc736405b80b61af435b8e7080b702fc732405198b21aec3608e9c80871ae43618e9a8043008408e81251ad500866ca812b1a8d002e01080fb00d6010c5ef800b00b601ac0218c6f00a22f8456c8a75167a2e6a028c1350041002e0108173012a110c114800b04ae014404c85f1029221940c0922b0ec9016e04a80cd0b461c1c704800b1d7a06140c68215192200840a083ad238a03c4190918722660e7c02d4095815201ac0218094815301ac0218bdf008601ac054838b019211340698b50819345c45a8859702f229d2054c04300d6032404ac159173501ae010800b045e1e441dc4043812a04fc0358015011e164c0548f5f021a010c5cf8ff70a8e290a086c01517ce03163c381a08153023c05491f316c63fe456440a9811e008400580a907660dec5338fd3159102560058021027e025400a8707042a095c1cb8149221a06bc2fc92ad0609025609f806b012a023c0628ab8812b0254035839124060dec55c8fd314b5025600a85a30a8a04fc0358021001608a4054817307621e1c1bd85dd011e164c096816b0312060c086809515762b1c0998ac0821b008400580a90f0e05cc114806b12d6259c08691c7021d04fe00a8747258200542d18747070e0a6403a8ed0819b0e1c066406b85ee023c0be813f00d60754576406b827e05f40cf806a827f05f409f837502f504fe035817d02ba1d8c04785b71ff23c8409f40d38e8e0bdc1c380d282bb01ac064815d032e067e7fc8b9e832f023c552415d802a168c010800b02e604b40b58183031205b42a2815d137e030c2f880f103d10576010800b02e6023c064822907620dec03585930a8a1c44566802f15a212ac54c40dd83f20a7c06e406b85ee00540ae817d23f601ac1ba808f15163c84577417d8016454c0a08747002a0bdc1d680d282bb00542d182f70042002c11480a907621e1c0b9812d02ba0ac415e81e882d7154c010800b11ce492a0aec55301aa492c0c1810c825b008411485a301b20d8c61d910100a20264096410d82da023c06180cf02ba26fc82085450219057649f894102b904d611181aa825b060c76541179de218c403787e700ad043e0f4802081e3041c4ef40e5835a4682064c0210016006a02dc25700b606bc14d8304814f18642a787ec8147168c8e6407d8b0215ec8c2900480d7272460740358b260c2a010c0a3001601ac03e80210b3e1e441138add146231bc01a8adf07662b3439c837b20da236477880e5032d008603e802115ba043c5ef402180d6028c00580c9072203c43888117006a04d44c689911736056412b80a70de20cf4383827100420a240bb859708dd029e1c88b9b02b2095c0f680f10e7226444c6800b109a00bc1c6812d0b5644348ad85e50bda05b45468bc30b323e8406387dd0fca2f3459c811520fe1a0c19d8edd004210d40534135821e0322096c08f1431045e0478a7481e3043c5f040e584ae0394075cf5522190396378870708a50326051806b046501f603580a30016032403e8c6f01ca167c3c883b306f603ac078812d17ce2e7c43b8739217a2cec42387bf0fe2143428b88e10ed61a0c08b802f1f7e1f2436b8bbb0c8e12247ab41178d06082c5e8925d022e2eec5e38079095e032c8308134825b067c3c8859f03ce04b438883670e661d72096d1a10fd6212c42c87911346) (ReplayFast.packedGroup 6 0x83c108812c85770adc01742af82da0a7a153c06d01cd0a2e76c82f484db12ec17a422b84560d2210fc1f1121906be1fe8ce3069d06ae68d8d871be1055e2ac82f4828b055c69b40ab843e02fa03ec6370c661212030c00905e500e610a80d9017e02cc1bb814500fa00bc01c80f100fa085406c815b017e02cc1bb80d300c202aa078ce131c2a1ad46f4403980fa00bc10a80d9028a02fc059837701aa046406982f7055e02ac7098dd11bd21afc7088e7f1c1600e43fa8813050a0b5c1d28e00815702fc10a80b301b20ddc03e8001063901f605f82150166034c0d580bf042a02ac14586cd028a0a1403e86ff035d02ae18e821501b20a2c73f86af054e056c0a280bf01660ddc08c80d3015621e40d5827d05ea0e04078837f04da127c70a8d8106463762145c21501b2051405f80b306ee035406986d505160abe0d182d2851708540a282a7063a02ac36a86af01b2056c05f80b306ee04641458d811c2237a490d82bb1bb10a2e1bf821501b203c4246828b07190a9e10a80d9017e02cc1574001805e000415342b78c9e0c720f0c2b703c10e8e0a486e908450b6e004830a82970b6c078411d82a204741a440e7829610e41a44089802e02bc0f940618702033c0a2803b02d6068c04480610426403407341f3870207ca1cfc2df058506fe0df8d3083fb44343a181fc873b085c1a7439b8e661d7a1cbc3f905e90c16182872687270e4c117434980120d221c8c55505e90e3e1608022871b002419d438b9792105c1c4c009068502961b08384804b0094052438786562f241b7817707964a721c2d1290bde0f2c0bb8330814b029405f41d18daa0b0401a400b80160742174c00b05d10a9e00582a68563002c15842ab80160aaa150c00b0541072e00581ca81e3002c078437f8016121a1bcc00b244d0426005810886df002c25c40ab801602aa1b5c00b06dd0da6005842c86cf002c2834363801610521a0c00b06810b6e00582da8253002c0944361801633c211ec00b047908de005823686b3002c4964235801608d2118c00b04610d3e005834e86af002c5d843558016309a1a9c00b183d0d460058af0869b002c5d243498016283a1a3c00b18510d160058b688687002c617433d80162a4219dc00b15e50cd60058ba68667002c61a433180162a3a196c00b14d90cae0058a96862f002c5a3430980161e5217cc00b13890bce0058ace85db002c57a42e180162be214ac00b1579090e0058a3483f3002c1cd419380162eaa052c0a5004a1a840c98277059d064e0538025006a1a842608245008a07e400e810701bd055e746840d1d1d02963c6915e80a7128c1794049801613ec39688670e223c4425c91a1152d00ae0158dd3062e367a015c315062636a2007ce03001e3754183819c801f003c184819c801f002c0698dab0326003400780490c46009c0ab81631bfa090c17c82ed00120a545b6895f157a151c2c989bf1fa60e9c071802b06a6014c05282e083df07bc26643298ae616143ae4327813e0bd2190d01505e90c7e8d080e50fd210347788056855b087c16241338d3e3cd491991a7055a1c6c2b98e41021e087c099431d8016148218cc00b092a122c612400180160002186c217051d09a600582688617002c5c843058de207f217ac00905e90c063c2883a85eb002c5d1423b801608ea179c17705390bc63c284f6807f00ec01f821480d7002c03584a70935006e1ff801a85df069c17842cb834e06040ef40e78016039a138c00b09b909061208e5e839f09c416541b7839e06dc0e1800683d31e142e840118e823ec437f870503d20042176c009011e2db2175c3550e9d0ab63a4871882e719640b982ac85d3002448342e78aa647440cf42e3880a40fa16ac19b10864262001c6010cca189c632800285a70b0415f821885a31b4c01782d11d423a7c35a8e6e80fb1b6c36b87ff00f90b464818e730d621afc73a41d1885a002413441cd839a074409342c58dfa1c0c08742c3a1ce405479742b580b6154c04542b38daa00ba158c1ed0825016e0c4805a855f02648de42ad826a1e02155c1a907350a9e24384a501e10536248814c8087010c01742a3827a1b941ac40bd817a3c2a150c2cf1e620b2a14fc6f104b10a760658599122632f41e583f48217042c776806e84830c0c72841bf9a6a090469940959da202520a6c59901961b7c0a6816d10ae06fa14dc21f00690a663c6875883f307e423f406b870a01aa099c1330a2a04d43bc420b842e082a14bc21d0069082e27784eb04161c2c2b842958012297a144c289035e058c40f819c85230c741794289866e1fdc0ce41138802044c240419d8016067201bc1e7006e468212ac0d3028100e601c861080fb092403e422786960f7a095c54f0b36029c26c84d3065a0952092c0db044d047e2a48f06804300846b28d8f023e394a08ec11d024a35140958d7a824b049414b4123824637a46c081211a31089e113821484db37a46f684511bcd009626086a1004a1e341364025820e045415e878d098222ec7798024850f1c041c7426d890a120c291915c84d705641b6407d8c6601f2134c08f1755099672a86b11cb1072e0e5823a823b37a46ad811d1b01039e00480e680b7060c013402d805a1e5a028c1a30425010e02d80430d7e014206ec1410ebd005606e801483e307c400a41f583ea))) (q (q (ReplayFast.packedGroup 6 0xde2d68036825b10141f54127880a0f9a090c43105e9045e21582f4820b0f6c17a409d813a0bd2076c65705e9038632d82f481bf154417a40bd87fa0bd205dc0d3021d02e6004834c816f002419640af80120cd2054c0090655028e0048356813f002417c409b870606e204cc0d30135017e24a805e812b091c0f0408381f60db200bc0950b6e018c0418009005e0c7495d80170339025604a82030131025604a80998d5e16dc18485a30f4102563a6839501f608a403a8f44811b3bc402b83c90c6216ac2cb84e703da1ce4037885101860412044c2f509aa0d22035c71107e2193c2a4883d21722164399830480d3134c17a4063801209a4030404d81320d22018d0ff068500ae37885a52225007626382f4802f005c3a383610a8a1fe434c888306ba21642d18ed10de21c9c00e837b01f601d200ec64706ae1fe4441885910fe079c2a287a90d061b54244863d13fe030c11940178ff221fc1ab88770615000600080170739000600b90e71e661544026861d240e082c122801d0c8e0b7420d802b0dfa1c1c32e865704ee043c12a80a3047a00c411180010a6e018c2c386750ee611f2031c245009a3ccc00e802b0cba09dc32b90e70dfa18740878707014600c41119207002e191c16e8001041608f433582cd21ce3ccc2a8841b041608f43ba85368003082c11e861d04aa3abc1118245021e1bc4026819b03460d8c000807506f6059c08b831d03ca161c3948675117a1a0c3bb8f111672081c8d4836e8003082c11e8eaf009a09141b181a30a6a439c799855100d219ac0b482cf00c604e418e839f00023802034c04d048a068c0b281fa8063439c0158f33003a187412286570dfa0a6c087402b803a013430e92071e66091432b80dc803b18748738245003a028c0078c6c803b091430e90e7002e007437e870700560d8c65982b301c200ba015c00f003a0a348738707048a187402692071e66005c1058419005601a41b1803080d318fc36782c5047a19bc335879d006a02c40b28069004d00c63a9806b0aa200bc27a84d704763294018402b8e0e00ac23a877306c600bc035ce5704ca1ad435f8e8280630d2411d819907b900ae146864102790076122861d009a481c007801d0ebe0504320828c803b01348738f330c3a481c00b801c8043053c1a4401d848a15443af857b02820fec3ce82170041005e007804d0416439c799861d240e005c32f86fd1ebe1544122801d03be023429781a705de009c015803505ce1d4c0d9819c805702f410d875304aa0524146863f05a10076015804d21ce3ccc30e92070aa20074295857b0eba08f42858378803b003c122804d0c3a082c8738f33240e005c32f802b050209cc00e8031006a1bf4044866f00f601aa044c00f048a013430e820b21ce3ccc90380170cbe00ac1408273003a00c40e480430832075c09e85eb05a200d42a88753017a172418483ab0a1611240768237025a083c66d40438daa010a018c035208e00c42d9866f0ee601ae30a82c4806300c4156401d803a02bc09c80de80630fec38d8644803b088c0e482730cbe0a041228cdb0062007403582c5014623c40a38fd905421a5c36a406b8aa222740a380de80631544013816b21d202d41bc80ed0ea609541fd86950c760b42015c00f009a439c799861d240e005c2a8865f048a333c67481db03b222dc01380150056088c067816f05ce33b415581cf04a900ae01a80a901cd005e026861d240e3ccc10582450062005c3af81c30af61d141d181b70281005e873818300623d7c026861d240e3ccc2a88245001e00ac00b808b050209cc0d785db0ce61d7c0c1855101163d7c0d787410e8e00d40d082bd02fa0da40e683488057439c7af804d0c3a481c7998031080a082c122800f00b600ac1408273038a01ac11180cf02de022467680950eb21d7c7688349035608341b4857b0e8605041fd81d300f606fc0ce8241060604846be406b81ce02e401a402b848a439c02d80311e6615440078ef50a5e00ac03580e7016e02ea035c31d1dea438c08082450e8a1d043a3874302920aac1b484e900d646bc26b8309087501ae09383488057439c799800f1dea091402d804d0c3a481c0188223019e05bc1738ced1da2050415581ce801f003c015809f1e6500ae00780410056027c81f402b801e027c04080d3001e419c2d181910a0a10cc15a400f8082003c015806b07cd020610e80be8057003c02081f50b4600e4069800f0082027404383e9207e09840b585e51da2050c0ce82891b960a440154039801e010404083e9207e419c2f481f5017e097c04380b3032e00e2040c00f008201ae04e81f48043020432f400f9e6602740108f3300821874903921d21ce057c007806b0ea622ec11d406b863615440cc400f9e66057c873870704fe0d24010841d0aa2010430e9207243a0e7c8de815b21d202d4240800f0ea606647dc842700d5057e0108f33083a010430e9207243a439c1228e7f0eb21d7c32f857b0e8205040e5839f02be18ec36a830882bf15443ce815f042e47920e5c1cb11e2085c8f540219e660274799841d00821874903921d21ce39fc169827f00421c1c1b14021869232cc01081d1005d0b4e2a882450ebe197c0a08217031e09fc0af869506c618ec65982b285771bfc3ac420da1ae07e2096c20d025908463c682ba825b) (ReplayFast.packedGroup 6 0x46740b3821105be0044226831d005e03fc941803f05ca00ac00480c3070e1c441c286f1008e01b409b84251da21d7c13d873309020cec1a9833d068200da023c00b0022054c0178217017e0b04078403f80160b7c0be80d905860852015c02b007e0144005804701aa052408180d3070201640a94047801600ac0a4803f008d0146005814901ee033c0a8403f805600fc0678296807f002c015814902ba034c01f810300a202e42c485770056040c2cc92c100be113201fc0d5007e024202fc00b0292053c0178089063a193c0ae800900be149c2ab85c502d2084c1b085891f520e1202fc00b0292333416d814f005e022418e815b02ba00247b185f700be02e4037834308ae0caa037c1ed0012031c19a405f8016053c017815b011205740a48009010a099c207816d067217041a9805f06a901660438026808f040c0a8402b808e02e402c800b005605b4703844c805700ac05084a9001601bc1e4813100b21132037c0cb0b32002c004820505b607b47d087e310b6101c22c80a50669016602380b900b2032c2cb84e700160284004820505b607b4037810b0fba1bc42cf80b3066a0454136839704f61202059c39b13b1016602c80b6814b10d408a828a8143028402380590012113405c80530659028605086f1008e002c2a7859b1a86319c0c6803b80760bf2050c04700560284059804705ca016401580090e0a0c7422680d30c9e03240ea80a48193002c0048785014902ce02c804705ca00ac00580091ee60adc18e80a508990286257800b0a9e166c3838e0718ce063417e82090c2608444c940958e8e1c1c70383c318ce063417e408f820a319a03fc10508d9011e102800b063a0164023805d089a0074015800905b60cb40f685970012002c180854d02ee018c21f827b0de204bc4338b3906ae0284057406380161674230817f08c901760828130808f002c1808205014600240058301063a0d8401580d305b61ce4039804706f602bc25a8115024a0df2023c2db0e720c748368f7d05b61ce4005831d0c9e1524023872706721bc410b81fc80b3002c110855701a60802015c02b005d00ee30e80bf03220852015c00b014e004c00fc02b0f66070432a801e80571e34005401f85761ecc2ae4013803e004c62980c4802f173400184af072100463c6814f2339002e004819300ba1d0400580c9072a1a9c07d824b0452161c02c8f45030a19d40d2400b85b60dd4004831700c6002c02e831d002e3ae443f8f1101a6220c42c803b005e165c03f80b9002203e4015837b02da44b428d85b902ae0c9c16a407f80ba002c03f80171d72220477880d30012023c158853b0b2e085c055894d03d6055c19380d7051e0b2c0708cd3026a02540b68187182a094c80f80ce80ff0d2c005403b81a600ea02ec05d045a09c416d80a3002e165c7fb806280bb09c402cc0171d7222047788108802f005c005c00b016d005e00b827080ab081416d404381b208ca00bc00900860b6c00b835c808711340048f5f007b0dd418b400b801609c440c88810c6206c404782350b26002402182db0562016401e805503fd00f62d18375005e20644418f1f1096164c004816d063a00f406f8d430e0e0c5a02cc2711032220431881b1011e08d4226817700de015606180630b260e9c07180e9054d010e1388017046608b4061831d0a8e023c004844d02ee0c444df8294801709c440c887f1e22002c1bd91a100c500ee3c181328017002c18e403386ea0b6a005c271103221fc7888593011e00247db803305b6002c8d082a505c100ce3a3825d01f608b403a4029820e0542001c003005202fa001cde90052377c709803304ea0a0c6ec8e110336000a019c0291bbe00cc0918d1905920b1c7028dd900aa0baa019cde9042e38540788043033a0a0414182771c020c3c6ec83a500fd00a60148033023a068c160803a806700a46e88d5b023a068c1c782b9006638546ec87f30c5a206a019c0330c0e1e5c7088307050a380201dc283008500a66f48e130446374402c802912c61fd4409803b058203c40cc4059844600ec12480ab01f60b0415e81a101e2010c702802f02e60da201dc0b3049232b4657812300b200ec17b82231ba20c5417f8313060e385c6fb8da51c02058c08d8027032a13f402e40599b0237a409182231ba2384c12787f30fea225c40981a700b237620d3c27904fa38040cd835e8347231c0aa419981f6066416c419b8d820d6a0ccc2db017e374470983a106e2182c702824f0ffa1e9c33d8661057e3852078c0f111c637bc3608e22832302cc62941818302069c0ee41238246054a060c0c11ad9060e1c8801d0b9905f606c846882cf0e440b3416f9d5e314a0b5c217015503fe2cf81e881f300ac3ef40f387e212542a480f281cf03e407f813e8123052408180e6810b021404881a9020607ca0b4c399020608620b3c0890b9905960908cd9022d046608c832482bf0464118415582aa0d220a8c1510691054e0a98348813b02741a440d981b20d220aec4cf0691056e2618348827704ec1a44147828e0d220a7c4d90691024e0498348820f041c1a4410382060d220a4c2250691021e0438348826f04dc1a440ff81fe0d2207bc0f70691033e067834881ab03541a4414382860d22042c08506910246048834881f303e41a4413d81a6057209cc4a30539)) (q (ReplayFast.packedGroup 6 0x4a007c00b000e000c002802b0b3a060c0af834b001d004e18e83c9020a44a4226400f864e0c32001c003002e0014009800b000e0e442d78327042e035c14782cb0c72038400780210156043c2778287004a059405e8027043a008c05a80b10b3e05042c54025844e1b9c12d4021800e005c10b8003064e0a3c07080d70c720014009800b0b8617240b5810f000e005c10b8003064e0a3c06b8639000a004c2f981a501a203aa007c0e1064e035c31c83910596085c2d7824d0ba6022c0808215021a009c0b280b102d609b408787430b3e430a001c017000e003c002802b001600240af8243066200a419e86df02e2124410b816d00da000c0558337065e01a4373817a802f003c00b401f8596045c05e81f0800f002c00381310016001c002802b003e062c0af82df031a085c131803a803f001c703800a800f0014015800b0012001c176853d003e0094053833b06a2125c06583cb209a1bc414c401f863a00ac0078009000e090c01782ed000a007c1a89271055e04e200fc02b000e002400585b105c2003c121802f05da001411682db05621ce401b80730675001e18e81e7001e002c2d780170042155c016801f014e034c2268217000e1724317886b0eb20ca42c087450e861c1409e884102f6071c02740078b2e002c053802f0c9e001425780d30aae167c2a485af0a9600e437887531fda0f24234846101b6067c2bf8441034a461400381ba8073096413d816d00c500de2cb800b014e00bc3278005095e152425a843f2016018c1e4816d053e3fb200fc009069a008418e800503ce002c009801f005e113493882af122500b6010800f002e002c2ab81810ba6022c06982170102009a010c00f016d005e1a580b68023448410f400f800a003c00b8053089a00440f38005005606c40af800b0b36003c00b80530946000c03c8021005a00bc18e82930fc23e840b68e06805b002c004802502560d1a010c44b000a00ac005800908d605c408c812b05d9005e005800f002e01a40108005005e1b8400840178016001401581b102be0e4400b4029804a09b401784a9000500860058391000a00ac0d8815f002e09b40574017877e002a007c005005606c40af800f00160c8405c400f863a00140058009001e03bc00b802f004a00b200bc005036200ac0af84af00060c7400780ef001602bc25a80b8801f001403c831d0a9a00ac0d8815f001600241a880a70b3a00bc00b84b506761094180836e800b003c05c800b0052022401f88bb000a0102008c02b00c10016005803f001e001401b80110e0e381c18e8c6702da0f24000802101860852010c48f086e1664848845911b2217484b87e521490046002848f086e166401f800b005202240078011045600ac1b7809f03ce1c1c7038c6702da039c1e480390042030c85381fe80831e34017403f801600441158009065a00ac00482f3089a001401f8437006e139c00782e5042e08e416d809b014500fe00780b8806f002c0148089006d00a610b80110052050c10a4029842e003c002800b002200ac116821501a6051c06780d50052049c00585b1089a0da40fc8145001600243c680b906321652014c02905fa11b442a9141027d00a62cd854f0e12184c7438196801f002c18080d9001e095c16d400f801603640ae800f0d16381a007c0d90016011c01f802902ba003c09680410041011e2f085e5013100a6005815d02f9003e0158011001608ac00280a7005e05740748029001d00fe06c800b014e00bc0ae8005002208ac015809d007e010c16d802101d2003c0628047005300a41e4817c808f039c03f400f8012090c054800f03c607ba014c00b014e00bc004802905c2107c344808d0e72236483f831c80530f3482c86e3005100fe005815d001600de1c882f08053002419580570665003e0048243055202a2002c00b002208ac0048005005604a41214005801600ac0048029000a02bc0ad803706b200fc00780cf0e0e065c13d8112801f041c0ad80210e0e003c633403f82b6166c06c901a806f002418e835700161c1c633815b0a9e00441158009167a0b6c3a38e09078600e404a839702420334083807d037900b60538352800b02bc005802502b600a4008800500da024c0a1809d005a167480d402d805e00ac0938257005a00fc1b48036807f002c004841f06a205dc1e58cb104223a4201bc0e5089900b600484a106a22f040a5831e800b002c012802f020e056c004802101b2035401f802d006e001201fc391072e0592016c00b02b6041c01080d9004a00bc014800900e201dc016803789420d32016c217020e002c0ad802b05ee002401b82d71c66364401687f30f7203d40568e4901f60da40fc8e5c806f20544088f250f721e5c6c580f5015a38bc07d836903f238fa014c5b100150046005801102b602bc005859f009600dc0058011011200a421b814f005e0c74244802b001200fc094836e807f1a2403540378016004404483f10052053c017831d0c9e15240ae8489005606c422b844d0a9e1c1c70380951ec6319c0b6818d05b60f2401c8001206215f4208828f06de213c19c87ab1fa100a6005801102ba02e2008c03f00160b7c004859f01fe00448ce928302ce1734017831d089a084429c8037005205440aa80e900da0e2c2128353067a05dc65840378016167c2e685390a46) (q (ReplayFast.packedGroup 5 0x2407d8393045e020c1bd85830b0e07dc1518251002207c4356826f059e019c1c885570c9e0dac1b38048800f000400280fb1c123c3c05f40058016153c0008301063a00142a580fd001d0016002800b00020c0418e8753000e003c006846d08be08ca006c4eb001600042ce85af000a1d4c180800301a60c74003800f1f9e029c017801d0c9e172425a815d0e061bf4378854f001208cc00680fb01b605840ac82e7056a0ce400980970e5202ec1b0836510c2236c45788c519f60dec782868308e61db41c4401380160004053802f000a1d4c00385c90dfa0c042a784eb0b5e100c29b918500f60bea007c001001612d400e815d0006029c01782db145a0fb41744007800a002c00080030012001c2368373001a00f416d400d8c0a020a003c0070016000c069831d0002029c01781050c9e0f8c00283c90dfa1bc418084eb0012010c10280fb035a12bc87287eb06c20d9408f837b0a320fc4896833a800f002c00180d3063a00040828549014e00bc32783e307920014378830100120b6c5168375216603cc14a8345087e04540888480800b000c0058001014e0c04069831d005e16740048e0918ce023c1f080dd05b628b41e480f300360dd41a240018172000c0ce8007000a0dd416d87470016003c2cd854f0006034c07d80230d460004236800d031e058c1354005800a001c2cc800b001e166c2a7800301a647441ba82db0e8e0f0c00a816700260bf400c846d01f6200c13540158016030c0048149065a0c740ba833f0a9a01840f387d51fa1001600280150e8e00ca002c007002e007c002802f0952032c003800b001e000c18e82df04da0dd416d8021067e0d3c0604021801e002c004833d040a0534121401f800a00bc25480cb000e0c743278017016e0c74005833f00f2030468382851ab9005e0af837500a90016002800a800f002c0038005005d001e007800b000e005c0ad822b05bd001e003801786ea0b6c3a380fb006a0056005800f0b36153c27585af23a205ba003c00b001e000c069831d0b36153c004800704561e1416f816709120dd416d874701f60f0c00a8233009a033c173813b03b6016c15a826f06720d8403a82cf0e620dec341886111b61db4018401593f6319c0c482fc8027002c007859b0a9e000c8f2818f05c611b2007c00f0012000c18b400f86ea0b6c2268233001e002c2cf80fb047e02fc00a804518a5003e005831d0b620b94004820506c20bcc0bc8128800f08ac2e7400586ea019416d4003800a00ac0058009000e0e44001859d030600740af805d0602034c226831d0b2e003c3238361064e085c1a580e101da08540da801f0de2) (ReplayFast.packedGroup 1 0x20b6c001837503390006002800b0002029c2268597063a14fc0018e091632370c378802f06021d1c00380d30b5e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32572 : (runProg 6 (evenMask 217) (s32572,get4 s32572 0) p32572).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [15, 24] [40] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h27 h30 h64 h78 h84 h87 h88 h91 h118 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s32572 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3500,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z724,(R (R Z4826 u27 27) u91 91),Z724,Z724⟩,⟨(R u107 Z1828 107),Z5739,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2523 49),(R Z7356 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z166 u20 20),Z3759,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1030 84),Z5004,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z2044,(R Z6108 u16 16),Z2044,Z2044⟩,⟨(R (R Z2760 u22 22) u62 62),(R Z7759 u118 118),(R (R Z2760 u22 22) u62 62),(R (R Z2760 u22 22) u62 62)⟩⟩,⟨⟨Z333,(R Z4062 u22 22),Z333,Z333⟩,⟨(R u30 Z1313 30),Z5288,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2202,(R Z6696 u118 118),Z2202,Z2202⟩,Z2982⟩,⟨⟨Z488,(R (R Z4483 u27 27) u91 91),Z488,Z488⟩,⟨Z1582,(R Z5635 u124 124),Z1582,Z1582⟩,⟨(R u109 Z2323 109),(R Z7062 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3581,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z810,Z4851,Z810,Z810⟩,⟨Z1876,Z5762,Z1876,Z1876⟩,⟨(R u49 Z2576 49),(R (R Z7391 u16 16) u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z189,Z3813,Z189,Z189⟩,⟨Z1077,(R Z5033 u124 124),Z1077,Z1077⟩,⟨Z2061,(R (R Z6248 u16 16) u88 88),Z2061,Z2061⟩,⟨(R u87 Z2823 87),(R Z7847 u64 64),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z359,(R (R Z4205 u27 27) u91 91),Z359,Z359⟩,⟨Z1341,(R (R (R Z5443 u22 22) u27 27) u91 91),Z1341,Z1341⟩,⟨(R u107 Z2227 107),Z6800,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3056⟩,⟨⟨(R u43 Z521 43),(R (R Z4509 u27 27) u91 91),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u30 Z1627 30),(R (R Z5662 u27 27) u91 91),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u109 Z2360 109),(R (R Z7176 u16 16) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4933,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u109 Z1924 109),(R Z5811 u124 124),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2616 113),(R Z7488 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z244,Z3860,Z244,Z244⟩,⟨(R u87 Z1190 87),Z5239,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2083,(R Z6304 u88 88),Z2083,Z2083⟩,Z2856⟩,⟨⟨Z388,Z4252,Z388,Z388⟩,⟨Z1432,(R Z5498 u22 22),Z1432,Z1432⟩,⟨(R u43 Z2246 43),Z6872,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨(R Z591 u16 16),Z4574,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5681 u27 27) u91 91),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7278,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3683,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z926,Z4982,Z926,Z926⟩,⟨(R Z1990 u118 118),Z6007,(R Z1990 u118 118),(R Z1990 u118 118)⟩,⟨(R u49 Z2682 49),(R (R Z7666 u64 64) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z296,Z3886,Z296,Z296⟩,⟨(R Z1275 u27 27),Z5258,(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2099,(R (R Z6480 u88 88) u118 118),Z2099,Z2099⟩,(R u49 Z2902 49)⟩,⟨⟨(R u65 Z437 65),Z4452,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1503,Z5604,Z1503,Z1503⟩,⟨(R u45 Z2306 45),Z6940,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u126 (R (R Z3210 u94 94) u118 118) 126)⟩,⟨⟨Z616,Z4720,Z616,Z616⟩,⟨Z1774,(R (R Z5701 u27 27) u91 91),Z1774,Z1774⟩,⟨(R u113 Z2506 113),(R (R Z7332 u16 16) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3519,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z748 u16 16),Z4834,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1841,Z5746,Z1841,Z1841⟩,⟨(R u49 Z2527 49),(R Z7374 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z174,Z3763,Z174,Z174⟩,⟨(R (R u84 Z1037 84) u88 88),Z5008,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z2049,Z6148,Z2049,Z2049⟩,⟨Z2795,(R Z7767 u64 64),Z2795,Z2795⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4076 u27 27) u91 91),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u30 Z1319 30),Z5297,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2206,Z6725,Z2206,Z2206⟩,Z2992⟩,⟨⟨Z500,(R (R Z4492 u27 27) u91 91),Z500,Z500⟩,⟨Z1601,(R Z5644 u124 124),Z1601,Z1601⟩,⟨(R u109 Z2327 109),(R (R Z7067 u16 16) u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3299⟩⟩,⟨⟨⟨Z35,Z3599,Z35,Z35⟩,⟨Z820,Z4861,Z820,Z820⟩,⟨Z1884,Z5768,Z1884,Z1884⟩,⟨(R u49 Z2586 49),(R (R Z7396 u16 16) u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3822,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1093,(R Z5048 u124 124),Z1093,Z1093⟩,⟨Z2065,(R Z6266 u16 16),Z2065,Z2065⟩,(R u87 Z2832 87)⟩,⟨⟨Z366,Z4209,Z366,Z366⟩,⟨Z1348,(R (R (R Z5447 u22 22) u27 27) u91 91),Z1348,Z1348⟩,⟨(R u107 Z2234 107),Z6833,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u107 Z545 107),Z4526,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1657,(R (R Z5666 u27 27) u91 91),Z1657,Z1657⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7186 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3653,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4954 u22 22) u27 27) u91 91),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1939,(R Z5854 u124 124),Z1939,Z1939⟩,⟨Z2633,(R Z7572 u88 88),Z2633,Z2633⟩⟩,⟨⟨(R u14 Z258 14),Z3864,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u87 Z1194 87),(R Z5244 u124 124),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2087,(R Z6336 u118 118),Z2087,Z2087⟩,(R Z2865 u64 64)⟩,⟨⟨Z397,(R (R (R Z4323 u22 22) u27 27) u91 91),Z397,Z397⟩,⟨Z1451,(R (R Z5589 u27 27) u91 91),Z1451,Z1451⟩,⟨(R u43 Z2250 43),Z6895,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u109 Z3143 109)⟩,⟨⟨Z597,Z4592,Z597,Z597⟩,⟨Z1731,(R (R Z5686 u27 27) u91 91),Z1731,Z1731⟩,⟨Z2481,(R (R Z7295 u16 16) u88 88),Z2481,Z2481⟩,Z3401⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3708,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R Z958 u20 20) u23 23) u27 27),Z4990,(R (R (R Z958 u20 20) u23 23) u27 27),(R (R (R Z958 u20 20) u23 23) u27 27)⟩,⟨(R Z1995 u118 118),Z6036,(R Z1995 u118 118),(R Z1995 u118 118)⟩,⟨(R u49 Z2694 49),(R (R Z7677 u64 64) u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z300,(R (R Z4001 u27 27) u91 91),Z300,Z300⟩,⟨Z1287,Z5263,Z1287,Z1287⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6548,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u113 Z2930 113)⟩,⟨⟨(R u65 Z449 65),Z4467,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1515 u94 94),Z5610,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2310 45),(R (R Z6981 u64 64) u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z4740,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨Z1780,Z5708,Z1780,Z1780⟩,⟨(R u113 Z2510 113),(R (R Z7337 u16 16) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3545,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z753,(R (R Z4840 u27 27) u91 91),Z753,Z753⟩,⟨Z1858,Z5753,Z1858,Z1858⟩,⟨(R u49 Z2532 49),(R Z7383 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z178,Z3769,Z178,Z178⟩,⟨Z1062,Z5014,Z1062,Z1062⟩,⟨Z2053,(R Z6168 u64 64),Z2053,Z2053⟩,⟨(R Z2810 u23 23),(R Z7822 u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z344,Z4092,Z344,Z344⟩,⟨Z1323,Z5302,Z1323,Z1323⟩,⟨(R u43 Z2216 43),Z6758,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u43 Z3005 43)⟩,⟨⟨(R Z507 u78 78),(R (R Z4496 u27 27) u91 91),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1608,(R (R Z5653 u27 27) u91 91),Z1608,Z1608⟩,⟨(R u45 Z2331 45),(R Z7112 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u126 Z3306 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3614,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z824 u78 78),(R (R Z4925 u27 27) u91 91),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1888,Z5774,Z1888,Z1888⟩,⟨(R u49 Z2591 49),(R Z7422 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3829,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R (R Z1145 u88 88) u94 94) u118 118),(R Z5211 u22 22),(R (R (R Z1145 u88 88) u94 94) u118 118),(R (R (R Z1145 u88 88) u94 94) u118 118)⟩,⟨Z2069,(R Z6276 u16 16),Z2069,Z2069⟩,Z2841⟩,⟨⟨(R Z377 u16 16),Z4221,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1355 u94 94),(R (R (R (R Z5451 u22 22) u27 27) u91 91) u124 124),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u107 Z2238 107),Z6858,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3078 u64 64)⟩,⟨⟨Z565,Z4553,Z565,Z565⟩,⟨(R (R Z1672 u88 88) u94 94),(R (R Z5671 u27 27) u91 91),(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7200,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3352⟩⟩,⟨⟨⟨Z88,Z3665,Z88,Z88⟩,⟨(R (R Z906 u20 20) u22 22),(R Z4959 u22 22),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1955,(R Z5950 u64 64),Z1955,Z1955⟩,⟨(R Z2650 u20 20),(R Z7635 u88 88),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z277,Z3870,Z277,Z277⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R Z5249 u27 27) u91 91),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2091,(R Z6356 u88 88),Z2091,Z2091⟩,Z2883⟩,⟨⟨(R Z403 u88 88),(R Z4365 u22 22),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1466,(R (R Z5593 u27 27) u91 91),Z1466,Z1466⟩,⟨(R u107 Z2270 107),(R Z6919 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u109 Z3151 109)⟩,⟨⟨Z605,Z4645,Z605,Z605⟩,⟨Z1746,(R (R (R Z5690 u27 27) u91 91) u124 124),Z1746,Z1746⟩,⟨Z2485,(R Z7301 u16 16),Z2485,Z2485⟩,Z3432⟩⟩,⟨⟨⟨Z150,Z3716,Z150,Z150⟩,⟨(R u87 (R u84 Z969 84) 87),(R (R Z4995 u27 27) u91 91),(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z2017,(R Z6056 u88 88),Z2017,Z2017⟩,⟨(R u113 Z2725 113),(R (R Z7682 u88 88) u118 118),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z315,Z4012,Z315,Z315⟩,⟨(R Z1304 u91 91),Z5269,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6628 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2946⟩,⟨⟨(R u14 Z466 14),(R (R Z4471 u27 27) u91 91),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u30 Z1520 30),Z5616,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u109 Z2314 109),Z7016,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3238⟩,⟨⟨(R u109 Z657 109),Z4750,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u43 Z1789 43),Z5712,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2514 113),(R (R Z7341 u16 16) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3553,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z775,(R (R Z4844 u27 27) u91 91),Z775,Z775⟩,⟨Z1864,Z5757,Z1864,Z1864⟩,⟨(R u113 Z2556 113),(R (R Z7387 u16 16) u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3794,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u87 Z1070 87),Z5023,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2057,(R Z6220 u118 118),Z2057,Z2057⟩,⟨Z2818,Z7835,Z2818,Z2818⟩⟩,⟨⟨Z353,Z4118,Z353,Z353⟩,⟨Z1327,(R Z5432 u22 22),Z1327,Z1327⟩,⟨(R u43 Z2223 43),(R Z6773 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z511 u78 78),(R (R Z4500 u27 27) u91 91),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u87 Z1618 87),(R (R Z5657 u27 27) u91 91),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z7158,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3619,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z828,Z4929,Z828,Z828⟩,⟨(R u45 Z1899 45),Z5782,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2605 113),Z7442,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3852,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1186 87),(R (R Z5235 u27 27) u91 91),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2079,(R (R Z6289 u16 16) u64 64),Z2079,Z2079⟩,Z2847⟩,⟨⟨Z381,Z4236,Z381,Z381⟩,⟨Z1413,(R Z5472 u22 22),Z1413,Z1413⟩,⟨Z2242,Z6863,Z2242,Z2242⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z587 u16 16),Z4566,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1677 u88 88) u94 94),(R (R Z5676 u27 27) u91 91),(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,⟨(R Z2456 u64 64),Z7246,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3672,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z921 84),(R (R Z4963 u22 22) u124 124),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1965,Z5980,Z1965,Z1965⟩,⟨(R u84 Z2667 84),(R Z7649 u88 88),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z289,Z3882,Z289,Z289⟩,⟨(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R Z5253 u27 27) u91 91),(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R (R Z1223 u20 20) u22 22) u23 23)⟩,⟨Z2095,Z6440,Z2095,Z2095⟩,(R Z2891 u88 88)⟩,⟨⟨(R u1 Z414 1),(R (R Z4423 u27 27) u91 91),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 Z1471 30),Z5599,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2277 107),(R Z6925 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u126 (R (R Z3206 u94 94) u118 118) 126)⟩,⟨⟨Z612,Z4680,Z612,Z612⟩,⟨Z1756,(R (R (R Z5695 u27 27) u91 91) u124 124),Z1756,Z1756⟩,⟨(R u49 Z2495 49),(R Z7314 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3437⟩⟩,⟨⟨⟨Z159,Z3735,Z159,Z159⟩,⟨(R u84 Z1023 84),(R (R (R Z4999 u27 27) u91 91) u124 124),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z2022,Z6084,Z2022,Z2022⟩,⟨Z2746,(R Z7696 u64 64),Z2746,Z2746⟩⟩,⟨⟨(R u87 Z329 87),Z4036,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u30 Z1308 30),Z5276,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2177,(R Z6670 u64 64),Z2177,Z2177⟩,(R Z2968 u62 62)⟩,⟨⟨Z475,(R (R Z4476 u27 27) u91 91),Z475,Z475⟩,⟨(R (R u30 (R Z1541 u22 22) 30) u62 62),(R Z5622 u124 124),(R (R u30 (R Z1541 u22 22) 30) u62 62),(R (R u30 (R Z1541 u22 22) 30) u62 62)⟩,⟨(R u109 Z2319 109),(R Z7030 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3258⟩,⟨⟨(R u109 Z664 109),(R (R (R Z4801 u22 22) u27 27) u91 91),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u107 Z1815 107),Z5731,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2518 113),(R Z7350 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3501,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z741,Z4827,Z741,Z741⟩,⟨(R u107 Z1830 107),(R Z5740 u124 124),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2524 49),(R (R Z7361 u16 16) u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z167 u20 20),Z3760,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u84 Z1031 84),Z5005,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z2046,Z6112,Z2046,Z2046⟩,⟨Z2787,Z7760,Z2787,Z2787⟩⟩,⟨⟨(R u87 Z334 87),(R Z4064 u22 22),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u30 Z1314 30),(R Z5289 u124 124),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2203,(R (R Z6700 u64 64) u118 118),Z2203,Z2203⟩,(R u126 Z2989 126)⟩,⟨⟨Z489,(R (R Z4484 u27 27) u91 91),Z489,Z489⟩,⟨Z1588,Z5638,Z1588,Z1588⟩,⟨(R u109 Z2324 109),(R Z7063 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u126 Z3292 126)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3582,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z811,Z4852,Z811,Z811⟩,⟨Z1877,Z5763,Z1877,Z1877⟩,⟨(R u49 Z2577 49),(R (R Z7392 u16 16) u118 118),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z194,Z3817,Z194,Z194⟩,⟨Z1078,Z5042,Z1078,Z1078⟩,⟨Z2062,(R Z6249 u16 16),Z2062,Z2062⟩,⟨(R u87 Z2828 87),(R Z7848 u64 64),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z360,(R (R Z4206 u27 27) u91 91),Z360,Z360⟩,⟨Z1342,(R (R (R Z5444 u22 22) u27 27) u91 91),Z1342,Z1342⟩,⟨(R u107 Z2228 107),Z6812,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3061⟩,⟨⟨(R u43 Z525 43),(R (R Z4510 u27 27) u91 91),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1630,(R (R Z5663 u27 27) u91 91),Z1630,Z1630⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z7181 u16 16),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4934 u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z1925 109),(R Z5832 u124 124),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2617 113),(R (R Z7511 u64 64) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z247,Z3861,Z247,Z247⟩,⟨(R u87 Z1191 87),Z5240,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2084,Z6320,Z2084,Z2084⟩,Z2859⟩,⟨⟨Z390,(R Z4318 u22 22),Z390,Z390⟩,⟨(R (R Z1434 u20 20) u27 27),(R Z5502 u22 22),(R (R Z1434 u20 20) u27 27),(R (R Z1434 u20 20) u27 27)⟩,⟨(R u43 Z2247 43),(R Z6873 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨Z592,Z4576,Z592,Z592⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5682 u27 27) u91 91),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2476,(R Z7282 u64 64),Z2476,Z2476⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3684,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z927,Z4984,Z927,Z927⟩,⟨Z1991,(R Z6016 u118 118),Z1991,Z1991⟩,⟨(R u49 Z2687 49),(R Z7673 u88 88),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3976,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1276 u27 27),Z5259,(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨Z2100,(R Z6484 u88 88),Z2100,Z2100⟩,(R u49 Z2908 49)⟩,⟨⟨(R u65 Z440 65),Z4455,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1509,(R Z5605 u124 124),Z1509,Z1509⟩,⟨(R u45 Z2307 45),(R Z6970 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3211⟩,⟨⟨Z617,(R Z4736 u22 22),Z617,Z617⟩,⟨Z1775,(R (R (R Z5702 u27 27) u91 91) u124 124),Z1775,Z1775⟩,⟨(R u113 Z2507 113),(R (R Z7333 u16 16) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3521,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z749 u16 16),Z4837,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1847,(R Z5747 u124 124),Z1847,Z1847⟩,⟨(R u49 Z2529 49),(R Z7377 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3764,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R (R u84 Z1038 84) u88 88),Z5011,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z2050,Z6152,Z2050,Z2050⟩,⟨Z2801,Z7797,Z2801,Z2801⟩⟩,⟨⟨Z341,Z4080,Z341,Z341⟩,⟨(R u30 Z1320 30),Z5298,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u43 Z2212 43),(R Z6730 u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z2996 u124 124)⟩,⟨⟨Z501,(R (R Z4493 u27 27) u91 91),Z501,Z501⟩,⟨Z1602,(R Z5647 u124 124),Z1602,Z1602⟩,⟨(R u109 Z2328 109),Z7076,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3300⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3601,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z821,Z4864,Z821,Z821⟩,⟨Z1885,Z5769,Z1885,Z1885⟩,⟨(R u49 Z2587 49),(R (R Z7397 u16 16) u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z205 1),Z3823,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1127,(R Z5055 u124 124),Z1127,Z1127⟩,⟨Z2066,(R Z6268 u16 16),Z2066,Z2066⟩,(R u87 Z2833 87)⟩,⟨⟨Z369,Z4212,Z369,Z369⟩,⟨Z1349,(R (R (R Z5448 u22 22) u27 27) u91 91),Z1349,Z1349⟩,⟨(R u107 Z2235 107),Z6842,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u107 Z547 107),Z4536,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1658,(R (R Z5667 u27 27) u91 91),Z1658,Z1658⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7187 u16 16) u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3654,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4955 u22 22),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1943,Z5859,Z1943,Z1943⟩,⟨Z2636,(R (R Z7577 u64 64) u88 88),Z2636,Z2636⟩⟩,⟨⟨(R u14 Z262 14),Z3866,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R (R u87 Z1195 87) u88 88),Z5246,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2088,Z6340,Z2088,Z2088⟩,(R Z2866 u64 64)⟩,⟨⟨(R Z400 u88 88),(R (R (R Z4324 u22 22) u27 27) u91 91),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u84 Z1453 84),(R (R Z5590 u27 27) u91 91),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u43 Z2251 43),(R Z6900 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u109 Z3145 109)⟩,⟨⟨Z602,Z4600,Z602,Z602⟩,⟨Z1742,(R (R Z5687 u27 27) u91 91),Z1742,Z1742⟩,⟨Z2482,(R Z7296 u16 16),Z2482,Z2482⟩,Z3403⟩⟩,⟨⟨⟨Z139,Z3710,Z139,Z139⟩,⟨(R (R Z959 u20 20) u23 23),(R (R Z4991 u27 27) u91 91),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1996,(R Z6040 u16 16),Z1996,Z1996⟩,⟨(R u113 Z2718 113),(R (R Z7678 u88 88) u118 118),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z302,(R (R Z4003 u27 27) u91 91),Z302,Z302⟩,⟨Z1299,Z5264,Z1299,Z1299⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6560,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u113 Z2934 113)⟩,⟨⟨Z455,Z4468,Z455,Z455⟩,⟨(R Z1516 u94 94),Z5611,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2311 45),Z6995,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z4742,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨Z1781,Z5709,Z1781,Z1781⟩,⟨(R u113 Z2511 113),(R (R Z7338 u16 16) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3546,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z772,(R (R Z4841 u27 27) u91 91),Z772,Z772⟩,⟨Z1859,Z5754,Z1859,Z1859⟩,⟨(R u113 Z2550 113),(R (R Z7384 u16 16) u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3771,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R Z1063 u22 22) u23 23),Z5015,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z2054,(R Z6170 u16 16),Z2054,Z2054⟩,⟨(R Z2813 u23 23),(R Z7826 u64 64),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u87 Z345 87),Z4100,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u30 Z1324 30),(R Z5304 u124 124),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u43 Z2218 43),(R (R Z6767 u16 16) u88 88),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u43 Z3007 43)⟩,⟨⟨(R Z508 u78 78),(R (R Z4497 u27 27) u91 91),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u87 Z1612 87),(R (R Z5654 u27 27) u91 91),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z7117 u64 64) u88 88),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3310⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3615,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z825 u78 78),Z4926,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1889,Z5775,Z1889,Z1889⟩,⟨(R u113 Z2602 113),(R Z7428 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3830,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1146 u94 94) u118 118),(R Z5218 u22 22),(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,⟨Z2076,(R (R Z6280 u16 16) u118 118),Z2076,Z2076⟩,Z2843⟩,⟨⟨(R Z378 u16 16),Z4224,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1356 u94 94),(R (R (R Z5453 u22 22) u27 27) u91 91),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u107 Z2239 107),(R Z6859 u118 118),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3105⟩,⟨⟨Z573,Z4554,Z573,Z573⟩,⟨(R (R Z1673 u88 88) u94 94),(R (R Z5673 u27 27) u91 91),(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7201 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3668,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z907 u20 20),(R Z4960 u22 22),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1956,Z5956,Z1956,Z1956⟩,⟨(R Z2651 u20 20),(R Z7646 u88 88),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z283,Z3875,Z283,Z283⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R Z5250 u27 27) u91 91),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2092,Z6384,Z2092,Z2092⟩,(R (R Z2888 u88 88) u118 118)⟩,⟨⟨(R Z404 u88 88),(R Z4368 u22 22),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u30 Z1467 30),(R (R Z5594 u27 27) u91 91),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2272 107),(R (R Z6920 u16 16) u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u126 Z3185 126)⟩,⟨⟨Z607,Z4648,Z607,Z607⟩,⟨Z1749,(R (R Z5692 u27 27) u91 91),Z1749,Z1749⟩,⟨(R u49 Z2490 49),(R Z7305 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3433⟩⟩,⟨⟨⟨Z152,Z3719,Z152,Z152⟩,⟨(R u84 Z1017 84),(R (R Z4996 u27 27) u91 91),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2018,Z6070,Z2018,Z2018⟩,⟨(R u113 Z2726 113),(R (R (R Z7684 u64 64) u88 88) u118 118),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z321 u23 23),Z4016,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1305,Z5270,Z1305,Z1305⟩,⟨Z2155,(R Z6640 u118 118),Z2155,Z2155⟩,Z2949⟩,⟨⟨(R u14 Z470 14),(R (R Z4472 u27 27) u91 91),(R u14 Z470 14),(R u14 Z470 14)⟩,⟨(R u30 (R u14 Z1522 14) 30),Z5617,(R u30 (R u14 Z1522 14) 30),(R u30 (R u14 Z1522 14) 30)⟩,⟨(R u109 Z2315 109),(R Z7021 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3242⟩,⟨⟨(R u109 Z659 109),(R Z4769 u22 22),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u43 Z1801 43),Z5713,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2515 113),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3555,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z776,(R (R Z4845 u27 27) u91 91),Z776,Z776⟩,⟨Z1866,(R Z5758 u124 124),Z1866,Z1866⟩,⟨(R u113 Z2557 113),(R (R Z7388 u16 16) u118 118),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z185,Z3800,Z185,Z185⟩,⟨(R u87 Z1071 87),Z5024,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2058,(R Z6236 u16 16),Z2058,Z2058⟩,⟨Z2819,(R Z7837 u118 118),Z2819,Z2819⟩⟩,⟨⟨Z354,Z4120,Z354,Z354⟩,⟨Z1335,(R Z5437 u22 22),Z1335,Z1335⟩,⟨(R u43 Z2224 43),(R Z6777 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u107 Z3042 107)⟩,⟨⟨Z512,(R (R (R Z4501 u27 27) u91 91) u124 124),Z512,Z512⟩,⟨(R Z1621 u91 91),(R (R Z5658 u27 27) u91 91),(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u109 Z2356 109),(R Z7166 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z829 u78 78),Z4930,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u45 Z1905 45),Z5785,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2612 113),(R Z7443 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3854,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1187 87),Z5236,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2080,(R (R Z6292 u16 16) u64 64),Z2080,Z2080⟩,Z2850⟩,⟨⟨Z383,Z4238,Z383,Z383⟩,⟨Z1425,(R Z5477 u22 22),Z1425,Z1425⟩,⟨(R u43 Z2243 43),Z6869,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u45 Z3124 45)⟩,⟨⟨(R Z588 u16 16),Z4568,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1678,(R (R (R Z5677 u27 27) u91 91) u124 124),Z1678,Z1678⟩,⟨(R Z2457 u16 16),(R Z7247 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3675,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z922 84),(R (R Z4979 u27 27) u91 91),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1967,(R Z5984 u88 88),Z1967,Z1967⟩,⟨(R u84 Z2670 84),(R (R Z7651 u64 64) u88 88),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z292,Z3883,Z292,Z292⟩,⟨(R (R (R Z1224 u20 20) u22 22) u23 23),(R (R Z5254 u27 27) u91 91),(R (R (R Z1224 u20 20) u22 22) u23 23),(R (R (R Z1224 u20 20) u22 22) u23 23)⟩,⟨Z2096,(R Z6456 u88 88),Z2096,Z2096⟩,(R (R Z2892 u88 88) u118 118)⟩,⟨⟨(R u1 Z420 1),(R (R Z4424 u27 27) u91 91),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u30 Z1472 30),Z5600,(R u30 Z1472 30),(R u30 Z1472 30)⟩,⟨(R u45 Z2299 45),(R Z6926 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u126 (R Z3207 u94 94) 126)⟩,⟨⟨Z613,Z4692,Z613,Z613⟩,⟨Z1768,(R (R Z5697 u27 27) u91 91),Z1768,Z1768⟩,⟨(R u49 Z2496 49),(R (R Z7319 u16 16) u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3439⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3741,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1024 84),(R (R Z5001 u27 27) u91 91),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z2032,Z6092,Z2032,Z2032⟩,⟨(R (R Z2756 u22 22) u62 62),(R Z7732 u64 64),(R (R Z2756 u22 22) u62 62),(R (R Z2756 u22 22) u62 62)⟩⟩,⟨⟨Z330,Z4048,Z330,Z330⟩,⟨Z1310,Z5278,Z1310,Z1310⟩,⟨Z2178,(R Z6676 u118 118),Z2178,Z2178⟩,(R Z2971 u62 62)⟩,⟨⟨(R u14 Z477 14),(R (R Z4477 u27 27) u91 91),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1572,Z5624,Z1572,Z1572⟩,⟨(R u109 Z2320 109),(R (R Z7056 u16 16) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3260⟩,⟨⟨(R Z665 u78 78),(R Z4805 u22 22),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u107 Z1818 107),Z5733,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2519 113),(R Z7351 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3506,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z746 u16 16),Z4829,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1837,Z5742,Z1837,Z1837⟩,⟨(R u49 Z2525 49),(R Z7371 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z172,Z3761,Z172,Z172⟩,⟨(R u84 Z1035 84),Z5006,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z2047,(R Z6124 u88 88),Z2047,Z2047⟩,⟨Z2789,(R Z7762 u64 64),Z2789,Z2789⟩⟩,⟨⟨Z335,(R (R Z4073 u27 27) u91 91),Z335,Z335⟩,⟨Z1317,Z5291,Z1317,Z1317⟩,⟨Z2204,(R Z6708 u64 64),Z2204,Z2204⟩,(R u126 Z2990 126)⟩,⟨⟨Z495,(R (R Z4488 u27 27) u91 91),Z495,Z495⟩,⟨(R (R Z1593 u23 23) u27 27),(R Z5640 u124 124),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u109 Z2325 109),(R Z7065 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u126 Z3293 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3585,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z812,Z4855,Z812,Z812⟩,⟨Z1879,Z5764,Z1879,Z1879⟩,⟨(R u49 Z2578 49),(R (R (R Z7394 u16 16) u64 64) u118 118),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3818,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1082 87),Z5043,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2063,(R Z6256 u16 16),Z2063,Z2063⟩,⟨(R u87 Z2829 87),(R (R Z7850 u64 64) u118 118),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z363,(R (R Z4207 u27 27) u91 91),Z363,Z363⟩,⟨Z1343,(R (R (R Z5445 u22 22) u27 27) u91 91),Z1343,Z1343⟩,⟨(R u107 Z2229 107),(R Z6823 u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3067⟩,⟨⟨(R u43 Z530 43),(R (R Z4511 u27 27) u91 91),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u30 Z1636 30),(R (R Z5664 u27 27) u91 91),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z7182 u16 16),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3644,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4936,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1930 109),(R Z5847 u124 124),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2626,(R Z7530 u64 64),Z2626,Z2626⟩⟩,⟨⟨(R u14 Z249 14),Z3862,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u87 Z1192 87),Z5241,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2085,Z6328,Z2085,Z2085⟩,(R Z2861 u64 64)⟩,⟨⟨Z392,(R (R (R Z4321 u22 22) u27 27) u91 91),Z392,Z392⟩,⟨(R (R Z1435 u20 20) u27 27),(R (R Z5587 u27 27) u91 91),(R (R Z1435 u20 20) u27 27),(R (R Z1435 u20 20) u27 27)⟩,⟨(R u43 Z2248 43),(R Z6885 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨Z594,Z4586,Z594,Z594⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5683 u27 27) u91 91),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2478,(R Z7286 u64 64),Z2478,Z2478⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3688,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z934,Z4987,Z934,Z934⟩,⟨(R Z1993 u118 118),Z6020,(R Z1993 u118 118),(R Z1993 u118 118)⟩,⟨(R u49 Z2688 49),(R (R Z7674 u88 88) u118 118),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3984,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1279,Z5260,Z1279,Z1279⟩,⟨Z2101,(R (R Z6492 u64 64) u88 88),Z2101,Z2101⟩,(R u113 Z2921 113)⟩,⟨⟨(R u65 Z443 65),Z4465,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1513 u94 94),Z5607,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2308 45),(R Z6972 u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3222⟩,⟨⟨Z618,Z4738,Z618,Z618⟩,⟨Z1778,(R (R Z5704 u27 27) u91 91),Z1778,Z1778⟩,⟨(R u113 Z2508 113),(R (R Z7335 u16 16) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3524,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z751,(R (R Z4838 u27 27) u91 91),Z751,Z751⟩,⟨Z1850,Z5749,Z1850,Z1850⟩,⟨(R u49 Z2530 49),(R Z7380 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z176,Z3765,Z176,Z176⟩,⟨(R (R u84 Z1040 84) u88 88),Z5012,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z2051,(R Z6156 u118 118),Z2051,Z2051⟩,⟨Z2804,(R Z7802 u64 64),Z2804,Z2804⟩⟩,⟨⟨(R u87 Z342 87),Z4084,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1321,Z5299,Z1321,Z1321⟩,⟨(R u43 Z2213 43),(R Z6732 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2999⟩,⟨⟨Z505,(R (R Z4494 u27 27) u91 91),Z505,Z505⟩,⟨(R u87 Z1606 87),Z5649,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨Z2329,(R Z7081 u64 64),Z2329,Z2329⟩,(R u126 Z3304 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3606,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z822,(R Z4922 u22 22),Z822,Z822⟩,⟨Z1886,Z5770,Z1886,Z1886⟩,⟨(R u49 Z2588 49),(R Z7410 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3826,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z5209 u22 22),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2067,(R Z6270 u16 16),Z2067,Z2067⟩,Z2834⟩,⟨⟨Z372,Z4214,Z372,Z372⟩,⟨Z1353,(R (R (R Z5449 u22 22) u27 27) u91 91),Z1353,Z1353⟩,⟨(R u107 Z2236 107),(R Z6847 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3076⟩,⟨⟨(R u107 Z551 107),Z4538,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1661,(R (R Z5668 u27 27) u91 91),Z1661,Z1661⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7191,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3656,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z904 u20 20) u22 22),(R Z4957 u22 22),(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨Z1949,(R Z5861 u124 124),Z1949,Z1949⟩,⟨Z2639,(R Z7596 u64 64),Z2639,Z2639⟩⟩,⟨⟨(R Z270 u22 22),Z3867,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R Z5247 u27 27) u91 91),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2089,(R Z6348 u64 64),Z2089,Z2089⟩,Z2871⟩,⟨⟨Z401,(R Z4352 u22 22),Z401,Z401⟩,⟨(R u84 Z1456 84),(R (R Z5591 u27 27) u91 91),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u43 Z2252 43),(R Z6901 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u109 Z3147 109)⟩,⟨⟨Z603,Z4620,Z603,Z603⟩,⟨Z1743,(R (R Z5688 u27 27) u91 91),Z1743,Z1743⟩,⟨Z2483,(R Z7297 u16 16),Z2483,Z2483⟩,Z3405⟩⟩,⟨⟨⟨Z141,Z3712,Z141,Z141⟩,⟨(R (R Z960 u20 20) u27 27),(R (R Z4992 u27 27) u91 91),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z2006,Z6044,Z2006,Z2006⟩,⟨(R u113 Z2719 113),(R Z7679 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z305,(R (R Z4004 u27 27) u91 91),Z305,Z305⟩,⟨(R Z1301 u91 91),(R Z5265 u124 124),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6568 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u113 Z2937 113)⟩,⟨⟨Z459,(R (R Z4469 u27 27) u91 91),Z459,Z459⟩,⟨(R Z1517 u94 94),Z5612,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2312 45),(R Z7000 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z4744,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1782,Z5710,Z1782,Z1782⟩,⟨(R u113 Z2512 113),(R (R (R Z7339 u16 16) u88 88) u118 118),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3547,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z773,(R (R Z4842 u27 27) u91 91),Z773,Z773⟩,⟨Z1862,Z5755,Z1862,Z1862⟩,⟨(R u113 Z2551 113),(R Z7385 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3773,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R Z1064 u22 22) u23 23),Z5017,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z2055,(R Z6172 u16 16),Z2055,Z2055⟩,⟨Z2815,(R Z7833 u118 118),Z2815,Z2815⟩⟩,⟨⟨(R u87 Z346 87),Z4108,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u30 Z1325 30),Z5309,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u43 Z2221 43),(R Z6769 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u43 Z3011 43)⟩,⟨⟨Z509,(R (R Z4498 u27 27) u91 91),Z509,Z509⟩,⟨(R u87 Z1613 87),(R (R Z5655 u27 27) u91 91),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2334 45),Z7131,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3315 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3616,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z826 u78 78),Z4927,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1890,Z5778,Z1890,Z1890⟩,⟨(R u113 Z2603 113),(R (R Z7433 u64 64) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3842,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R Z1147 u88 88) u94 94) u118 118),(R (R Z5219 u22 22) u124 124),(R (R (R Z1147 u88 88) u94 94) u118 118),(R (R (R Z1147 u88 88) u94 94) u118 118)⟩,⟨Z2077,(R Z6281 u16 16),Z2077,Z2077⟩,Z2844⟩,⟨⟨(R Z379 u16 16),Z4226,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1358 u94 94),(R Z5458 u22 22),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2240 107),Z6860,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u45 Z3117 45)⟩,⟨⟨Z579,Z4558,Z579,Z579⟩,⟨(R (R Z1675 u88 88) u94 94),(R (R Z5674 u27 27) u91 91),(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7237 u64 64) u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3670,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z908 u22 22),(R Z4961 u22 22),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1962,(R Z5966 u16 16),Z1962,Z1962⟩,⟨(R u84 Z2661 84),(R Z7647 u88 88),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z285,Z3880,Z285,Z285⟩,⟨Z1221,(R (R Z5251 u27 27) u91 91),Z1221,Z1221⟩,⟨Z2093,(R Z6388 u118 118),Z2093,Z2093⟩,(R (R Z2889 u88 88) u118 118)⟩,⟨⟨(R Z405 u88 88),(R (R Z4421 u27 27) u91 91),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u30 Z1468 30),(R (R (R Z5595 u27 27) u91 91) u124 124),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2273 107),(R Z6922 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u126 Z3196 126)⟩,⟨⟨Z608,Z4674,Z608,Z608⟩,⟨Z1754,(R (R Z5693 u27 27) u91 91),Z1754,Z1754⟩,⟨(R u49 Z2491 49),(R (R Z7306 u16 16) u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3434⟩⟩,⟨⟨⟨Z154,Z3724,Z154,Z154⟩,⟨(R u84 Z1018 84),(R (R Z4997 u27 27) u91 91),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2020,Z6072,Z2020,Z2020⟩,⟨(R Z2731 u118 118),(R (R Z7686 u64 64) u88 88),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨(R Z323 u23 23),Z4020,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R Z1306 u91 91),Z5271,(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2175,(R Z6660 u118 118),Z2175,Z2175⟩,Z2960⟩,⟨⟨(R u14 Z471 14),(R (R Z4473 u27 27) u91 91),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u30 (R u14 Z1525 14) 30),Z5619,(R u30 (R u14 Z1525 14) 30),(R u30 (R u14 Z1525 14) 30)⟩,⟨(R u109 Z2316 109),Z7025,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3244⟩,⟨⟨(R u109 Z660 109),Z4771,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u43 Z1802 43),Z5724,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2516 113),(R Z7343 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3560,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z808,(R (R (R Z4846 u27 27) u91 91) u124 124),Z808,Z808⟩,⟨Z1867,Z5760,Z1867,Z1867⟩,⟨(R u113 Z2558 113),(R Z7389 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3810,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u87 Z1072 87),Z5029,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2059,(R Z6240 u16 16),Z2059,Z2059⟩,⟨(R u87 Z2820 87),(R Z7843 u118 118),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z356,(R Z4196 u22 22),Z356,Z356⟩,⟨Z1336,(R Z5438 u22 22),Z1336,Z1336⟩,⟨(R u43 Z2225 43),(R (R Z6778 u16 16) u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (R Z3047 u91 91) u124 124)⟩,⟨⟨(R u43 Z516 43),(R (R (R Z4503 u27 27) u91 91) u124 124),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1625,(R (R Z5659 u27 27) u91 91),Z1625,Z1625⟩,⟨(R u109 Z2357 109),(R Z7171 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3632,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4931,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1913,(R Z5793 u124 124),Z1913,Z1913⟩,⟨(R u113 Z2613 113),Z7451,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3858,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1188 87),Z5237,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2081,Z6296,Z2081,Z2081⟩,Z2852⟩,⟨⟨Z384,Z4240,Z384,Z384⟩,⟨Z1426,(R Z5484 u22 22),Z1426,Z1426⟩,⟨(R u43 Z2244 43),(R Z6870 u118 118),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u45 Z3125 45)⟩,⟨⟨Z589,Z4570,Z589,Z589⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5679 u27 27) u91 91),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7255,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3679,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z923 84),Z4980,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1969,Z6000,Z1969,Z1969⟩,⟨(R u84 Z2673 84),(R Z7661 u88 88),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R Z294 u78 78),Z3884,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1227 u20 20) u22 22),(R (R (R Z5255 u27 27) u91 91) u124 124),(R (R Z1227 u20 20) u22 22),(R (R Z1227 u20 20) u22 22)⟩,⟨Z2097,(R Z6464 u88 88),Z2097,Z2097⟩,Z2893⟩,⟨⟨Z429,Z4430,Z429,Z429⟩,⟨(R u30 Z1473 30),Z5601,(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u45 Z2300 45),(R Z6927 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u126 (R (R Z3208 u94 94) u118 118) 126)⟩,⟨⟨Z614,Z4696,Z614,Z614⟩,⟨Z1771,(R (R Z5698 u27 27) u91 91),Z1771,Z1771⟩,⟨(R u49 Z2499 49),(R Z7325 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3451⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3756,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1025 84),Z5002,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z2041,Z6096,Z2041,Z2041⟩,⟨(R Z2757 u22 22),Z7754,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z331,Z4054,Z331,Z331⟩,⟨Z1311,Z5281,Z1311,Z1311⟩,⟨Z2197,Z6680,Z2197,Z2197⟩,(R u126 Z2978 126)⟩,⟨⟨(R u14 Z478 14),(R (R Z4480 u27 27) u91 91),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1575,Z5628,Z1575,Z1575⟩,⟨(R u109 Z2321 109),(R Z7057 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3261⟩,⟨⟨(R u30 (R u14 Z688 14) 30),(R Z4808 u22 22),(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨(R u107 Z1819 107),Z5737,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2520 113),(R (R Z7352 u16 16) u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3517,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z747 u16 16),Z4831,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1840,(R Z5744 u124 124),Z1840,Z1840⟩,⟨(R u49 Z2526 49),(R Z7372 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u84 Z173 84),Z3762,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R (R u84 Z1036 84) u88 88),Z5007,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z2048,Z6132,Z2048,Z2048⟩,⟨Z2792,(R Z7763 u118 118),Z2792,Z2792⟩⟩,⟨⟨(R u87 Z336 87),(R (R Z4075 u27 27) u91 91),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u30 Z1318 30),Z5294,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2205,(R Z6715 u16 16),Z2205,Z2205⟩,(R u126 Z2991 126)⟩,⟨⟨Z499,(R (R Z4490 u27 27) u91 91),Z499,Z499⟩,⟨(R u87 Z1600 87),Z5642,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2326 109),(R Z7066 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u126 Z3294 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3598,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z813,Z4859,Z813,Z813⟩,⟨Z1882,Z5767,Z1882,Z1882⟩,⟨(R u49 Z2579 49),(R Z7395 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3821,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1083 87),(R Z5044 u124 124),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2064,(R Z6264 u16 16),Z2064,Z2064⟩,(R u87 Z2831 87)⟩,⟨⟨Z365,(R (R Z4208 u27 27) u91 91),Z365,Z365⟩,⟨Z1347,(R (R (R Z5446 u22 22) u27 27) u91 91),Z1347,Z1347⟩,⟨(R u107 Z2230 107),(R (R Z6828 u64 64) u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u107 Z542 107),(R (R Z4512 u27 27) u91 91),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5665 u27 27) u91 91),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7185 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3652,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4953 u22 22),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1931 109),Z5853,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2628,(R (R Z7563 u64 64) u118 118),Z2628,Z2628⟩⟩,⟨⟨(R u14 Z256 14),Z3863,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u87 Z1193 87),Z5243,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2086,Z6332,Z2086,Z2086⟩,(R Z2864 u64 64)⟩,⟨⟨Z394,(R (R (R Z4322 u22 22) u27 27) u91 91),Z394,Z394⟩,⟨(R u84 Z1450 84),(R (R Z5588 u27 27) u91 91),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u43 Z2249 43),Z6891,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨Z596,Z4588,Z596,Z596⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5684 u27 27) u91 91) u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2480,(R Z7291 u64 64),Z2480,Z2480⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3707,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z957 u20 20) u23 23) u27 27),(R Z4988 u124 124),(R (R (R Z957 u20 20) u23 23) u27 27),(R (R (R Z957 u20 20) u23 23) u27 27)⟩,⟨(R Z1994 u118 118),Z6032,(R Z1994 u118 118),(R Z1994 u118 118)⟩,⟨(R u49 Z2692 49),(R Z7675 u88 88),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R Z299 u78 78),(R Z3991 u22 22),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1286,Z5261,Z1286,Z1286⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6540,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z446 65),Z4466,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1514 u94 94),Z5609,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2309 45),(R Z6976 u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R Z4739 u27 27) u91 91),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1779,(R (R (R Z5706 u27 27) u91 91) u124 124),Z1779,Z1779⟩,⟨(R u113 Z2509 113),(R (R Z7336 u16 16) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3525,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z752,(R (R Z4839 u27 27) u91 91),Z752,Z752⟩,⟨Z1853,(R Z5751 u124 124),Z1853,Z1853⟩,⟨(R u49 Z2531 49),(R (R Z7382 u16 16) u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3767,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R u84 Z1041 84) u88 88),Z5013,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z2052,Z6160,Z2052,Z2052⟩,⟨(R Z2809 u23 23),(R Z7807 u64 64),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u87 Z343 87),Z4088,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1322,(R Z5300 u124 124),Z1322,Z1322⟩,⟨(R u43 Z2214 43),Z6742,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u43 Z3002 43)⟩,⟨⟨(R Z506 u78 78),(R (R Z4495 u27 27) u91 91),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u87 Z1607 87),(R Z5651 u124 124),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2330 45),(R Z7108 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u126 Z3305 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z823,Z4924,Z823,Z823⟩,⟨Z1887,Z5773,Z1887,Z1887⟩,⟨(R u49 Z2590 49),Z7417,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3828,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R Z1143 u88 88) u94 94) u118 118),(R (R (R Z5210 u22 22) u27 27) u91 91),(R (R (R Z1143 u88 88) u94 94) u118 118),(R (R (R Z1143 u88 88) u94 94) u118 118)⟩,⟨Z2068,(R Z6272 u16 16),Z2068,Z2068⟩,Z2840⟩,⟨⟨(R Z375 u16 16),Z4220,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1354 u94 94),(R (R (R Z5450 u22 22) u27 27) u91 91),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u107 Z2237 107),Z6857,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u107 Z556 107),Z4540,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1670,(R (R (R Z5669 u27 27) u91 91) u124 124),Z1670,Z1670⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7192,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3351⟩⟩,⟨⟨⟨Z87,Z3660,Z87,Z87⟩,⟨(R (R Z905 u20 20) u22 22),(R Z4958 u22 22),(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨Z1950,(R Z5870 u124 124),Z1950,Z1950⟩,⟨Z2645,(R Z7617 u64 64),Z2645,Z2645⟩⟩,⟨⟨Z276,Z3868,Z276,Z276⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R Z5248 u27 27) u91 91),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2090,Z6352,Z2090,Z2090⟩,Z2874⟩,⟨⟨(R Z402 u88 88),(R Z4355 u22 22),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R Z1462 u91 91) u124 124),(R (R Z5592 u27 27) u91 91),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u107 Z2269 107),Z6911,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u109 Z3150 109)⟩,⟨⟨Z604,Z4632,Z604,Z604⟩,⟨Z1745,(R (R Z5689 u27 27) u91 91),Z1745,Z1745⟩,⟨Z2484,(R Z7299 u16 16),Z2484,Z2484⟩,Z3413⟩⟩,⟨⟨⟨Z146,Z3715,Z146,Z146⟩,⟨(R u87 (R u84 Z968 84) 87),(R (R Z4993 u27 27) u91 91),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨Z2015,Z6052,Z2015,Z2015⟩,⟨(R u113 Z2720 113),(R (R Z7681 u64 64) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z309,Z4010,Z309,Z309⟩,⟨(R Z1302 u91 91),Z5267,(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6608,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2942⟩,⟨⟨(R u14 Z460 14),(R (R Z4470 u27 27) u91 91),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1518,Z5613,Z1518,Z1518⟩,⟨(R u109 Z2313 109),Z7010,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3237⟩,⟨⟨(R u45 Z634 45),Z4747,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1784,Z5711,Z1784,Z1784⟩,⟨(R u113 Z2513 113),(R (R Z7340 u16 16) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3551,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z774,(R (R Z4843 u27 27) u91 91),Z774,Z774⟩,⟨Z1863,Z5756,Z1863,Z1863⟩,⟨(R u113 Z2552 113),(R Z7386 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3774,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z1065 u22 22) u23 23),Z5020,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2056,Z6204,Z2056,Z2056⟩,⟨(R u87 Z2817 87),Z7834,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z348,(R Z4112 u124 124),Z348,Z348⟩,⟨(R u30 Z1326 30),(R (R (R Z5431 u22 22) u27 27) u91 91),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u43 Z2222 43),(R Z6771 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z3021 u27 27)⟩,⟨⟨(R Z510 u78 78),(R (R Z4499 u27 27) u91 91),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1614,(R (R Z5656 u27 27) u91 91),Z1614,Z1614⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z7136 u64 64),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3618,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z827 u78 78),Z4928,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u45 Z1892 45),Z5779,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2604 113),Z7434,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3847,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1185 87),(R Z5221 u22 22),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2078,(R Z6284 u16 16),Z2078,Z2078⟩,Z2846⟩,⟨⟨Z380,Z4232,Z380,Z380⟩,⟨(R Z1359 u94 94),(R Z5460 u22 22),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u107 Z2241 107),(R Z6862 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u45 Z3119 45)⟩,⟨⟨(R Z586 u16 16),Z4562,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1676 u88 88),(R (R Z5675 u27 27) u91 91),(R Z1676 u88 88),(R Z1676 u88 88)⟩,⟨Z2435,Z7238,Z2435,Z2435⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3671,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z920 84),(R Z4962 u22 22),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1964,Z5972,Z1964,Z1964⟩,⟨(R u84 Z2664 84),(R (R Z7648 u88 88) u118 118),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z286,Z3881,Z286,Z286⟩,⟨(R (R (R Z1222 u20 20) u22 22) u23 23),(R (R Z5252 u27 27) u91 91),(R (R (R Z1222 u20 20) u22 22) u23 23),(R (R (R Z1222 u20 20) u22 22) u23 23)⟩,⟨Z2094,Z6392,Z2094,Z2094⟩,(R (R Z2890 u88 88) u118 118)⟩,⟨⟨Z406,(R (R Z4422 u27 27) u91 91),Z406,Z406⟩,⟨(R u30 Z1470 30),(R (R Z5597 u27 27) u91 91),(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u107 Z2275 107),(R Z6924 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u126 (R Z3205 u118 118) 126)⟩,⟨⟨Z610,Z4676,Z610,Z610⟩,⟨Z1755,(R (R Z5694 u27 27) u91 91),Z1755,Z1755⟩,⟨(R u49 Z2492 49),(R Z7312 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3436⟩⟩,⟨⟨⟨Z156,Z3733,Z156,Z156⟩,⟨(R u84 Z1019 84),(R (R Z4998 u27 27) u91 91),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2021,Z6076,Z2021,Z2021⟩,⟨Z2737,Z7695,Z2737,Z2737⟩⟩,⟨⟨Z328,Z4032,Z328,Z328⟩,⟨Z1307,Z5272,Z1307,Z1307⟩,⟨Z2176,Z6664,Z2176,Z2176⟩,Z2962⟩,⟨⟨(R u14 Z472 14),(R (R Z4474 u27 27) u91 91),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u30 (R u14 Z1531 14) 30),Z5621,(R u30 (R u14 Z1531 14) 30),(R u30 (R u14 Z1531 14) 30)⟩,⟨(R u109 Z2317 109),(R Z7026 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3246⟩,⟨⟨(R u109 Z663 109),(R (R Z4772 u27 27) u91 91),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1807,(R Z5729 u124 124),Z1807,Z1807⟩,⟨(R u113 Z2517 113),(R Z7347 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3561,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z809,(R (R Z4848 u27 27) u91 91),Z809,Z809⟩,⟨Z1875,Z5761,Z1875,Z1875⟩,⟨Z2575,(R Z7390 u16 16),Z2575,Z2575⟩⟩,⟨⟨(R u84 Z187 84),Z3811,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1076,Z5031,Z1076,Z1076⟩,⟨Z2060,(R Z6244 u16 16),Z2060,Z2060⟩,⟨(R u87 Z2822 87),(R (R Z7845 u64 64) u118 118),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z357,Z4202,Z357,Z357⟩,⟨Z1337,(R Z5439 u22 22),Z1337,Z1337⟩,⟨(R u107 Z2226 107),Z6787,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3054⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4504 u27 27) u91 91) u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u30 Z1626 30),(R (R (R Z5660 u27 27) u91 91) u124 124),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z7173 u16 16),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4932,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1918 109),Z5806,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2614 113),Z7462,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3859,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1189 87),Z5238,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2082,Z6300,Z2082,Z2082⟩,Z2853⟩,⟨⟨Z386,Z4250,Z386,Z386⟩,⟨Z1429,(R Z5494 u22 22),Z1429,Z1429⟩,⟨(R u43 Z2245 43),Z6871,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z3127 u62 62)⟩,⟨⟨(R Z590 u16 16),Z4572,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5680 u27 27) u91 91),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7256 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3680,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z924 84),Z4981,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1982,Z6005,Z1982,Z1982⟩,⟨(R Z2675 u124 124),(R Z7665 u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z295 u78 78),Z3885,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1261,(R (R Z5257 u27 27) u91 91),Z1261,Z1261⟩,⟨Z2098,(R Z6472 u88 88),Z2098,Z2098⟩,(R u49 Z2898 49)⟩,⟨⟨(R u65 Z434 65),Z4431,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u30 Z1475 30),Z5602,(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u45 Z2301 45),(R (R Z6931 u16 16) u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u126 (R (R Z3209 u94 94) u118 118) 126)⟩,⟨⟨Z615,Z4708,Z615,Z615⟩,⟨Z1772,(R (R (R Z5699 u27 27) u91 91) u124 124),Z1772,Z1772⟩,⟨(R u49 Z2505 49),(R Z7326 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3452⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3758,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1029 84),Z5003,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z2043,Z6104,Z2043,Z2043⟩,⟨(R (R Z2759 u22 22) u62 62),(R Z7755 u118 118),(R (R Z2759 u22 22) u62 62),(R (R Z2759 u22 22) u62 62)⟩⟩,⟨⟨(R u87 Z332 87),Z4056,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u30 Z1312 30),Z5284,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2201,(R Z6692 u118 118),Z2201,Z2201⟩,(R u126 Z2979 126)⟩,⟨⟨Z483,(R (R Z4481 u27 27) u91 91),Z483,Z483⟩,⟨Z1576,(R Z5629 u124 124),Z1576,Z1576⟩,⟨(R u109 Z2322 109),(R Z7060 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3262⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R Z4809 u22 22),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨(R u107 Z1827 107),Z5738,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2521 113),(R Z7354 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3498⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32572 ok32572)
