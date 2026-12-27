import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s39525 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408145) (lf 8781587004781436207116) (lf 57349)) (node (lf 97318390292645) (lf 900827140072210486) (lf 9002947961154144174142) (lf 97318390292645)) (node (lf 13893214411) (lf 927847087897952320) (lf 13893214411) (lf 13893214411)) (node (lf 7449976939) (lf 950352990869733412) (lf 7449976939) (lf 7449976939))) (node (node (lf 4899282953) (lf 3375425) (lf 91270203015206) (lf 4899282953)) (node (lf 16308920467) (lf 1144052856904466556) (lf 16308920467) (lf 16308920467)) (node (lf 62128917192777) (lf 9372026953419035902006) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946281) (lf 1062972119417978928) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3422724115) (lf 3375473) (lf 7674593222366639472676) (lf 3422724115)) (node (lf 173731159212093) (lf 1080980466318344216) (lf 173731159212093) (lf 173731159212093)) (node (lf 5973385289) (lf 8855446074954330406990) (lf 5973385289) (lf 5973385289)) (node (lf 139104664461525) (lf 6493884492663606050824) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 319523) (lf 107213927727134) (lf 828759092486406192) (lf 319523)) (node (lf 125907840344261) (lf 9298167906335885885470) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925351) (lf 1004410478438940684) (lf 1925351) (lf 1925351)) (node (lf 140754468946164) (lf 828737102253850632) (lf 140754468946164) (lf 140754468946164)))) (node (node (node (lf 1597575) (lf 3522841) (lf 7674593210272011567118) (lf 1597575)) (node (lf 11879669927) (lf 918841539252813888) (lf 1153051260938453072) (lf 11879669927)) (node (lf 100344827939109294114947084) (lf 1080976072298594380) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930661) (lf 1004396186532397094) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11476770955) (lf 3244363) (lf 882802294725836848) (lf 11476770955)) (node (lf 1499191) (lf 109955994943512) (lf 1499191) (lf 1499191)) (node (lf 1080978823360118984) (lf 8265069192104676802624) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507192107217) (lf 1071979319209607224) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1745045) (lf 3219847) (lf 8560145024297365651492) (lf 1745045)) (node (lf 140200686117047) (lf 1008893184392364062) (lf 140200686117047) (lf 140200686117047)) (node (lf 1007691) (lf 1004380791356112904) (lf 1007691) (lf 1007691)) (node (lf 16577781943) (lf 6493920521460625080328) (lf 16577781943) (lf 16577781943))) (node (node (lf 15369281669) (lf 1135014319085289502) (lf 7674728336952530599984) (lf 15369281669)) (node (lf 5302181895) (lf 918834384642424872) (lf 5302181895) (lf 5302181895)) (node (lf 7315693605) (lf 1004396184921784334) (lf 7315693605) (lf 7315693605)) (node (lf 141304358887615) (lf 1153025967338799112) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 9463472261) (lf 3309863) (lf 8781587005880947834894) (lf 9463472261)) (node (lf 12819161231) (lf 1135017068199903304) (lf 12819161231) (lf 12819161231)) (node (lf 1695823) (lf 1144046258291196016) (lf 1695823) (lf 1695823)) (node (lf 139104127590605) (lf 1004399485335765034) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 918828891447050372) (lf 3359063) (lf 104464342564924) (lf 918828891447050372)) (node (lf 101717107859607) (lf 138550008840216) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704738771141) (lf 8265060189303468556360) (lf 134704738771141) (lf 134704738771141)) (node (lf 132506789224625) (lf 1071979319612260414) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10330573028832560988180) (lf 86863767650328) (lf 8560081975002093977638) (lf 10330573028832560988180)) (node (lf 35738356228145) (lf 7600878300367170224158) (lf 35738356228145) (lf 35738356228145)) (node (lf 778319) (lf 122604673794056) (lf 778319) (lf 778319)) (node (lf 1153056760913527000) (lf 1071944681372106760) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 31339370061863) (lf 131954482479144) (lf 1062947375842558002) (lf 31339370061863)) (node (lf 57729259970569) (lf 954873077803057192) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944167) (lf 1004399483859370004) (lf 7449944167) (lf 7449944167)) (node (lf 17249050865) (lf 720654015100207116) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 9597689991) (lf 3277107) (lf 8707800032884510294036) (lf 9597689991)) (node (lf 12953460909) (lf 1144027568137027662) (lf 12953460909) (lf 12953460909)) (node (lf 1712209) (lf 7600977392753112088630) (lf 1712209) (lf 1712209)) (node (lf 13503521126143666995278) (lf 1098994318964588586) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1006739465) (lf 3309923) (lf 1044949473497514064) (lf 1006739465)) (node (lf 35737953443865) (lf 918844280247222296) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827033) (lf 9372026963314640552008) (lf 1827033) (lf 1827033)) (node (lf 68727329300565) (lf 1062977070374420584) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10551960982613777399822) (lf 112163272884248) (lf 7674638261661448142890) (lf 10551960982613777399822)) (node (lf 1153027620231053472) (lf 9298059819944828796958) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1153045214564909264) (lf 1004380791624548364) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 2089211) (lf 8781397851398063046664) (lf 2089211) (lf 2089211))) (node (node (lf 89462576903014139050622984) (lf 123156845821987) (lf 1062957271447273532) (lf 89462576903014139050622984)) (node (lf 119310502109321) (lf 1135030259721961512) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129454243913) (lf 122606956314666) (lf 62129454243913) (lf 62129454243913)) (node (lf 3285391) (lf 1153011673955860492) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 90119) (lf 3522833) (lf 747685508603494414) (lf 90119)) (node (lf 130303739125925) (lf 1008913531129298998) (lf 1153052359242137662) (lf 130303739125925)) (node (lf 13893197963) (lf 1135012670757371968) (lf 13893197963) (lf 13893197963)) (node (lf 16040960235) (lf 1004403882979688484) (lf 16040960235) (lf 16040960235))) (node (node (lf 109960357789828) (lf 3506497) (lf 1098969579281874982) (lf 109960357789828)) (node (lf 12013838485) (lf 864777994168942616) (lf 12013838485) (lf 12013838485)) (node (lf 114912858317001) (lf 7822320312737077985344) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856913457) (lf 140751649767472) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013723795) (lf 3506545) (lf 7674611236765148987428) (lf 12013723795)) (node (lf 1564735) (lf 1135030259721961496) (lf 1564735) (lf 1564735)) (node (lf 5973286937) (lf 9372081009808703979598) (lf 5973286937) (lf 5973286937)) (node (lf 2023543) (lf 7674476113383164837896) (lf 2023543) (lf 2023543))) (node (node (lf 1368227) (lf 878301993499017246) (lf 8560118009296671146032) (lf 1368227)) (node (lf 125907571875973) (lf 100067101294632) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925315) (lf 1044957718492545036) (lf 1925315) (lf 1925315)) (node (lf 2089087) (lf 8560117987306438590472) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597587) (lf 3490079) (lf 792711603769704462) (lf 1597587)) (node (lf 12819243175) (lf 1008913531800387648) (lf 1153051262549065832) (lf 12819243175)) (node (lf 130305886871749) (lf 1008919577772163150) (lf 130305886871749) (lf 130305886871749)) (node (lf 13429788191944845590604) (lf 1004407181648838694) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 13624500363) (lf 3457357) (lf 1071953479075741744) (lf 13624500363)) (node (lf 31339772698647) (lf 123151745089560) (lf 31339772698647) (lf 31339772698647)) (node (lf 696403) (lf 8265096213702441074752) (lf 696403) (lf 696403)) (node (lf 132507192074417) (lf 116011227922492) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1677910023) (lf 3441021) (lf 8707800041680603316260) (lf 1677910023)) (node (lf 12819292319) (lf 819749700785061918) (lf 12819292319) (lf 12819292319)) (node (lf 2056415) (lf 1004392885984198664) (lf 2056415) (lf 2056415)) (node (lf 17249001705) (lf 738678308946083848) (lf 17249001705) (lf 17249001705))) (node (node (lf 10847144912192706764834) (lf 100059182333987) (lf 8560226095687728234544) (lf 10847144912192706764834)) (node (lf 13490512007) (lf 1080963973643681832) (lf 13490512007) (lf 13490512007)) (node (lf 15906709733) (lf 1004407180038225934) (lf 15906709733) (lf 15906709733)) (node (lf 9445881521099733975230) (lf 1153029265873731592) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 10000375941) (lf 3195179) (lf 1153052356020912142) (lf 10000375941)) (node (lf 855780697633505422) (lf 927853686511222860) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 100949364644900102929465358) (lf 7600923349557583544374) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298240007368016167116) (lf 950363986388828202) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 2080497671) (lf 3473755) (lf 130852622024764) (lf 2080497671)) (node (lf 135801968418983) (lf 918834384642424856) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098997070630109332) (lf 8265069196502723313736) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 9445818464106941382832) (lf 1062972120760156228) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 2080595987) (lf 13086556184) (lf 936839987327369254) (lf 2080595987)) (node (lf 1441187619047669808) (lf 9371765731446508404766) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1827023) (lf 950373879711924232) (lf 1827023) (lf 1827023)) (node (lf 1153056760108089528) (lf 6493992579054663139336) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 57728185999399) (lf 139651063988264) (lf 140749836877880) (lf 57728185999399)) (node (lf 99135754527527676485877768) (lf 927853678659469352) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 6912794663) (lf 1004417076045676564) (lf 6912794663) (lf 6912794663)) (node (lf 141304224686273) (lf 6493893502061884063756) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 10134610055) (lf 3178809) (lf 1153052356423565332) (lf 10134610055)) (node (lf 131954281685164) (lf 1135023667417153620) (lf 131954281685164) (lf 131954281685164)) (node (lf 5436465229) (lf 9298077847537477845046) (lf 5436465229) (lf 5436465229)) (node (lf 140203907735783) (lf 950357389721616432) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5435940873) (lf 3228009) (lf 140751448309840) (lf 5435940873)) (node (lf 12953526455) (lf 1135017065582231576) (lf 12953526455) (lf 12953526455)) (node (lf 1728711) (lf 8855365009061525962828) (lf 1728711) (lf 1728711)) (node (lf 16980549875) (lf 140753059340392) (lf 16980549875) (lf 16980549875))) (node (node (lf 105014166282391) (lf 131952334995480) (lf 936842186350624810) (lf 105014166282391)) (node (lf 614467) (lf 8265060166213724373022) (lf 614467) (lf 614467)) (node (lf 843877) (lf 1004393985764278284) (lf 843877) (lf 843877)) (node (lf 68727732019261) (lf 7674611221371986198536) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 163830118498314) (lf 131952939393136) (lf 140751447654460) (lf 163830118498314)) (node (lf 128107132035209) (lf 1144052852273938472) (lf 128107132035209) (lf 128107132035209)) (node (lf 13282160193960349040680) (lf 14161281084) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3350935) (lf 7674638245168773726220) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227925) (lf 87970460172302) (lf 77978150488493595035746308)) (node (lf 130304007577741) (lf 1135014320695902262) (lf 9003074065242245660740) (lf 130304007577741)) (node (lf 59928820162629) (lf 954873083708735560) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846282987) (lf 950373881590972452) (lf 16846282987) (lf 16846282987))) (node (node (lf 13422895236) (lf 3227973) (lf 936842191719497770) (lf 13422895236)) (node (lf 16443187365) (lf 954849988058529816) (lf 16443187365) (lf 16443187365)) (node (lf 132505178595529) (lf 9371846814931498893376) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129722499121) (lf 1062965522482430002) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 46730922074117) (lf 3195253) (lf 8560081973902582349860) (lf 46730922074117)) (node (lf 69823216672799) (lf 1144052852273938456) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101272265) (lf 9298239993616737894484) (lf 15101272265) (lf 15101272265)) (node (lf 2023667) (lf 6124958618387998687240) (lf 2023667) (lf 2023667))) (node (node (lf 55528088969221) (lf 918841536971112478) (lf 882802288551755824) (lf 55528088969221)) (node (lf 7822338331541218279556) (lf 113261241024552) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8929278100447367282850) (lf 1099000914021089292) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 14093884496544365527102) (lf 1153022668803866632) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1409359877) (lf 3227941) (lf 936826793187835918) (lf 1409359877)) (node (lf 16040583345) (lf 1135014321366990912) (lf 1153055660864077932) (lf 16040583345)) (node (lf 114912724033677) (lf 1008922876307046484) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127639757) (lf 1044957720237375526) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5167489029) (lf 3440975) (lf 101165807665208) (lf 5167489029)) (node (lf 93696104730989123407855654) (lf 100067101294616) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1990867) (lf 8855446067257749012544) (lf 1990867) (lf 1990867)) (node (lf 141303419347177) (lf 127557509644348) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12282159251) (lf 3383707) (lf 8781695104366632828964) (lf 12282159251)) (node (lf 17114325151) (lf 927836091842150430) (lf 17114325151) (lf 17114325151)) (node (lf 137453853360330) (lf 950356287525617672) (lf 137453853360330) (lf 137453853360330)) (node (lf 17248985305) (lf 801728703729385480) (lf 17248985305) (lf 17248985305))) (node (node (lf 15503646887) (lf 107215269134376) (lf 1153035865627951152) (lf 15503646887)) (node (lf 1646665) (lf 918839882200645672) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 1062972117136277518) (lf 16443613413) (lf 16443613413)) (node (lf 17249067261) (lf 9002947931467330224136) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 13221666949) (lf 3326251) (lf 1044923084413141012) (lf 13221666949)) (node (lf 1071961176731336846) (lf 1080976073842098252) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 114912858267791) (lf 9298023804341949300790) (lf 114912858267791) (lf 114912858267791)) (node (lf 9298240007367613317292) (lf 950373881993625642) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10671480971) (lf 3440993) (lf 1062953976402378814) (lf 10671480971)) (node (lf 9076653869361651925142) (lf 1144014369366392856) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 974937) (lf 8265096218100487585864) (lf 974937) (lf 974937)) (node (lf 111830139851395719213236274) (lf 1044951125986181200) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1310868) (lf 107214597963800) (lf 8560226090190170095654) (lf 1310868)) (node (lf 141300197744817) (lf 7822284265248361283614) (lf 141300197744817) (lf 141300197744817)) (node (lf 12986944728738600517712) (lf 1062972116733624328) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8389615731) (lf 8560027915313891016712) (lf 8389615731) (lf 8389615731))) (node (node (lf 57727649128485) (lf 105564660326464) (lf 8560226100085774745656) (lf 57727649128485)) (node (lf 110514274869385) (lf 1144026463994478632) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 1062972117538930708) (lf 15638257831) (lf 15638257831)) (node (lf 9482770506746634698944) (lf 8781289767206029213708) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 13356032135) (lf 3178813) (lf 936838893184614436) (lf 13356032135)) (node (lf 1378164161560985618) (lf 1080987063388209219) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 6510223439) (lf 8265096208204882935862) (lf 6510223439) (lf 6510223439)) (node (lf 16175194319) (lf 1004407182319927344) (lf 16175194319) (lf 16175194319))) (node (node (lf 5436219405) (lf 3244397) (lf 140753058922600) (lf 5436219405)) (node (lf 16845889707) (lf 1008918473160097816) (lf 16845889707) (lf 16845889707)) (node (lf 2023647) (lf 9298113888429124780108) (lf 2023647) (lf 2023647)) (node (lf 16980549875) (lf 1099008066416705644) (lf 16980549875) (lf 16980549875))) (node (node (lf 999903581619609742) (lf 139646432731160) (lf 1153029268155433002) (lf 999903581619609742)) (node (lf 1613893) (lf 7822347315643144585246) (lf 1613893) (lf 1613893)) (node (lf 876647) (lf 1004399483322499084) (lf 876647) (lf 876647)) (node (lf 14020088513050675347516) (lf 7231916385199915925512) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1342130965958639626) (lf 138550008840259) (lf 1071986461069115452) (lf 1342130965958639626)) (node (lf 8560262138234951729288) (lf 927841590339813430) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789404873) (lf 127557510103144) (lf 132506789404873) (lf 132506789404873)) (node (lf 3293449) (lf 8707691942095406694412) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597573) (lf 3408153) (lf 1071944681774759950) (lf 1597573)) (node (lf 8707655931444491223180) (lf 1144021519950659638) (lf 8781695128555888640080) (lf 8707655931444491223180)) (node (lf 59928551661581) (lf 1144024268058640456) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 1071979317867429924) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2885804043) (lf 3342663) (lf 801737501433020464) (lf 2885804043)) (node (lf 134152768077988) (lf 1144001175226662936) (lf 134152768077988) (lf 134152768077988)) (node (lf 132506252353741) (lf 8855355995265201438784) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488242360368) (lf 1004410481391730744) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1220755) (lf 3342709) (lf 1153022670682914852) (lf 1220755)) (node (lf 12953575583) (lf 900806791724859422) (lf 12953575583) (lf 12953575583)) (node (lf 1007709) (lf 9372026976508780085344) (lf 1007709) (lf 1007709)) (node (lf 17114783987) (lf 7010402333927667777544) (lf 17114783987) (lf 17114783987))) (node (node (lf 10773348921001831055364) (lf 1008913529518686238) (lf 140749300006960) (lf 10773348921001831055364)) (node (lf 1630279) (lf 138550008840232) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 122606285078542) (lf 7047258181) (lf 7047258181)) (node (lf 141304358985967) (lf 140746615652360) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 4630618117) (lf 3162407) (lf 1153025967741452302) (lf 4630618117)) (node (lf 16040419495) (lf 927851479636181059) (lf 16040419495) (lf 16040419495)) (node (lf 936861435992506508) (lf 1080987067414872160) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132507057823917) (lf 1098994318696153126) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 112711552835723) (lf 3391829) (lf 1044936279357980728) (lf 112711552835723)) (node (lf 101717107957927) (lf 113261241024536) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327135043605) (lf 9372026958916594040896) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419347121) (lf 134154579509308) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 819742003734659206) (lf 3506559) (lf 1153014974235623462) (lf 819742003734659206)) (node (lf 17114325151) (lf 1135001674701570078) (lf 17114325151) (lf 17114325151)) (node (lf 6241820749) (lf 950360685572194312) (lf 6241820749) (lf 6241820749)) (node (lf 17248887001) (lf 882793497022201864) (lf 17248887001) (lf 17248887001))) (node (node (lf 26940786663461) (lf 113262784528424) (lf 8781713125362212110384) (lf 26940786663461)) (node (lf 57729259986953) (lf 1080969471201902632) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 950350790772703252) (lf 16443547813) (lf 16443547813)) (node (lf 17249067249) (lf 1153049057083326472) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1006706695) (lf 3260721) (lf 1153018271562596372) (lf 1006706695)) (node (lf 62126769446953) (lf 954876383787122766) (lf 62126769446953) (lf 62126769446953)) (node (lf 8191291231262545068174) (lf 8265042165009354391606) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826572574823) (lf 1062965521945559082) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 113810124955783) (lf 3539297) (lf 936856485370658884) (lf 113810124955783)) (node (lf 1515577) (lf 1008911876090232856) (lf 1515577) (lf 1515577)) (node (lf 581655) (lf 8855446071655795523656) (lf 581655) (lf 581655)) (node (lf 16846315699) (lf 1098994321514725456) (lf 16846315699) (lf 16846315699))) (node (node (lf 1302559) (lf 107215269134360) (lf 8707908129171172032550) (lf 1302559)) (node (lf 141300197630113) (lf 9371810767442782191646) (lf 141300197630113) (lf 141300197630113)) (node (lf 1585320401457315920) (lf 140746615840776) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 16980599019) (lf 6789149491433807593480) (lf 16980599019) (lf 16980599019))) (node (node (lf 31339370061833) (lf 112163273670732) (lf 1153051259327840312) (lf 31339370061833)) (node (lf 119311039013061) (lf 1008922871206674472) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577781927) (lf 122606553661476) (lf 16577781927) (lf 16577781927)) (node (lf 3219847) (lf 936836692819181580) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4899020807) (lf 3309885) (lf 765703206855852070) (lf 4899020807)) (node (lf 1466515) (lf 1144037463741677664) (lf 1466515) (lf 1466515)) (node (lf 5436448841) (lf 8855446061760190873654) (lf 5436448841) (lf 5436448841)) (node (lf 16040911055) (lf 1004417077924724784) (lf 16040911055) (lf 16040911055))) (node (node (lf 1225023082331226124) (lf 3162479) (lf 140753461575790) (lf 1225023082331226124)) (node (lf 16778772650) (lf 1008919572671741976) (lf 16778772650) (lf 16778772650)) (node (lf 2023575) (lf 9371954907919625748556) (lf 2023575) (lf 2023575)) (node (lf 2072821) (lf 5239505895649074839560) (lf 2072821) (lf 2072821))) (node (node (lf 123708011454623) (lf 107212987236382) (lf 1153049059365027882) (lf 123708011454623)) (node (lf 97926681079912863791333380) (lf 8855392005370522796062) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 122604942229516) (lf 1892581) (lf 1892581)) (node (lf 141304224768245) (lf 9002803816279254106120) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 11611234443) (lf 139649520484419) (lf 7674728344649111994430) (lf 11611234443)) (node (lf 5302231115) (lf 1135007173199233078) (lf 5302231115) (lf 5302231115)) (node (lf 15638241481) (lf 134155385176180) (lf 15638241481) (lf 15638241481)) (node (lf 3326221) (lf 7674728317161321299980) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 90117) (lf 3440913) (lf 1153035863212032012) (lf 90117)) (node (lf 97318390292621) (lf 918841538581725238) (lf 1153035866567475262) (lf 97318390292621)) (node (lf 15772262603) (lf 954868685662224448) (lf 15772262603) (lf 15772262603)) (node (lf 7315742763) (lf 1004396186398179364) (lf 7315742763) (lf 7315742763))) (node (node (lf 40134926082057) (lf 3408193) (lf 936839992696242214) (lf 40134926082057)) (node (lf 12416606373) (lf 86864103194648) (lf 12416606373) (lf 12416606373)) (node (lf 6510223433) (lf 9372080996614564446262) (lf 6510223433) (lf 6510223433)) (node (lf 62129856946257) (lf 1071979318672736304) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 82814444134824463330082835) (lf 3408241) (lf 8560036937906308562980) (lf 82814444134824463330082835)) (node (lf 173731159212093) (lf 1135023662652096536) (lf 173731159212093) (lf 173731159212093)) (node (lf 5973385241) (lf 9298167932724164952142) (lf 5973385241) (lf 5973385241)) (node (lf 16980549861) (lf 6789032397843495747592) (lf 16980549861) (lf 16980549861))) (node (node (lf 352291) (lf 819741997224189982) (lf 7010591507102250238000) (lf 352291)) (node (lf 112713432342661) (lf 9298239963929923944478) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990887) (lf 950373879980359692) (lf 1990887) (lf 1990887)) (node (lf 140754468946156) (lf 7010591485112017682440) (lf 140754468946156) (lf 140754468946156)))) (node (node (node (lf 1204363) (lf 3359007) (lf 7674611224670521081870) (lf 1204363)) (node (lf 12819243179) (lf 927848738507571264) (lf 1153052360450097232) (lf 12819243179)) (node (lf 100344827939109294114897932) (lf 1135019267827138636) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930637) (lf 1004399485067329574) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624254603) (lf 3375437) (lf 936845490254381104) (lf 13624254603)) (node (lf 34638441930803) (lf 112155286634520) (lf 34638441930803) (lf 34638441930803)) (node (lf 1080987069898670284) (lf 8855365002464456196160) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507192107185) (lf 1098994319904112696) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14295408773) (lf 3375485) (lf 1153025969217847332) (lf 14295408773)) (node (lf 12953575583) (lf 1080950779504033822) (lf 12953575583) (lf 12953575583)) (node (lf 614427) (lf 950340894362599432) (lf 614427) (lf 614427)) (node (lf 17249001717) (lf 6789068426640514777096) (lf 17249001717) (lf 17249001717))) (node (node (lf 1026915284114751620) (lf 1144021518340046878) (lf 8560172052492199690288) (lf 1026915284114751620)) (node (lf 98531217785703672605851654) (lf 927841584031383592) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564549) (lf 1004399483456716814) (lf 7852564549) (lf 7852564549)) (node (lf 140204578889967) (lf 7674728314962298044424) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 10000343173) (lf 3326247) (lf 1153035863346249742) (lf 10000343173)) (node (lf 16040583335) (lf 1135017070347386952) (lf 16040583335) (lf 16040583335)) (node (lf 61028331806735) (lf 1144052855360962684) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127590573) (lf 950357389318963242) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1171471) (lf 3424599) (lf 114359947362364) (lf 1171471)) (node (lf 135802102669479) (lf 139649520484376) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470204565) (lf 8855355999663247949896) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419117745) (lf 950373883738456132) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 84628054252196339615170568) (lf 86865915133976) (lf 1153018272770555942) (lf 84628054252196339615170568)) (node (lf 35738222010417) (lf 7822239229252087496734) (lf 35738222010417) (lf 35738222010417)) (node (lf 1040479) (lf 1004407179635572744) (lf 1040479) (lf 1040479)) (node (lf 1153056760913526968) (lf 1098966279136378888) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 26940786663433) (lf 138549404860456) (lf 8707800049377184710706) (lf 26940786663433)) (node (lf 57729796874249) (lf 1008916274136809512) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 116008409333780) (lf 7047274535) (lf 7047274535)) (node (lf 17249050849) (lf 6051171644292049518604) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 10134560903) (lf 3359031) (lf 1153035863748902932) (lf 10134560903)) (node (lf 16174686381) (lf 1008922877850550356) (lf 16174686381) (lf 16174686381)) (node (lf 44535523156041) (lf 7822338321638029361206) (lf 44535523156041) (lf 44535523156041)) (node (lf 13503584176538450182222) (lf 1099000916034355242) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 3288457229) (lf 3342691) (lf 1062963872007028816) (lf 3288457229)) (node (lf 1405158271937331240) (lf 927851479636181016) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1777863) (lf 9372081006510169096264) (lf 1777863) (lf 1777863)) (node (lf 1675407238955417700) (lf 1071984269629177960) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 10551960982613777367054) (lf 113262784528408) (lf 8707655929791062081578) (lf 10551960982613777367054)) (node (lf 1597507) (lf 9371846796239801221150) (lf 1597507) (lf 1597507)) (node (lf 1013431976446263456) (lf 1004384090159480844) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 2056435) (lf 1153012773199069192) (lf 2056435) (lf 2056435))) (node (node (lf 89464347826477860678582280) (lf 123156846370912) (lf 1044949469739221052) (lf 89464347826477860678582280)) (node (lf 128106595131529) (lf 1144037459110920232) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129454227529) (lf 116010289201200) (lf 62129454227529) (lf 62129454227529)) (node (lf 3293443) (lf 7674593209172499939340) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 155655) (lf 3424531) (lf 765699907113009166) (lf 155655)) (node (lf 130303739125901) (lf 1080963977066709046) (lf 8707800059272789360708) (lf 130303739125901)) (node (lf 15772246155) (lf 1144019870012129344) (lf 15772246155) (lf 15772246155)) (node (lf 16846266603) (lf 122606552842276) (lf 16846266603) (lf 16846266603))) (node (node (lf 109960357789828) (lf 3522881) (lf 140748629737510) (lf 109960357789828)) (node (lf 16443138213) (lf 900806791724777496) (lf 16443138213) (lf 16443138213)) (node (lf 123709085573325) (lf 8265042170506912530496) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856716849) (lf 140752455073840) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 945853788350218387) (lf 3539313) (lf 1153014974101405732) (lf 945853788350218387)) (node (lf 35738356211743) (lf 1144037459110920216) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101272277) (lf 8855446078252865290324) (lf 15101272277) (lf 15101272277)) (node (lf 8523800691) (lf 1152998479547695112) (lf 8523800691) (lf 8523800691))) (node (node (lf 1400995) (lf 878307491057238046) (lf 9002839867066505691184) (lf 1400995)) (node (lf 125908377247941) (lf 105564659515432) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925283) (lf 1062965519932293132) (lf 1925283) (lf 1925283)) (node (lf 69826975227967) (lf 8707691939896383438856) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 7158066364012550996100) (lf 3522847) (lf 7010555459613533536270) (lf 7158066364012550996100)) (node (lf 11879637135) (lf 1080969474624847936) (lf 1153052362060709992) (lf 11879637135)) (node (lf 112713566560397) (lf 1080977171810222158) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429788193594314358860) (lf 950367284655325222) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 909820592747806859) (lf 3490125) (lf 1098975076840013872) (lf 909820592747806859)) (node (lf 65424767508519) (lf 131948911853592) (lf 65424767508519) (lf 65424767508519)) (node (lf 679955) (lf 8855392024062220468288) (lf 679955) (lf 679955)) (node (lf 141303419363537) (lf 116011630624828) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3691192343) (lf 3473789) (lf 8781587017975575740452) (lf 3691192343)) (node (lf 17114325175) (lf 864785697058848798) (lf 17114325175) (lf 17114325175)) (node (lf 1728715) (lf 1004393985495842824) (lf 1728715) (lf 1728715)) (node (lf 17249001657) (lf 747685508200841224) (lf 17249001657) (lf 17249001657))) (node (node (lf 10847144904496058220550) (lf 100066497314856) (lf 8707800048277673082928) (lf 10847144904496058220550)) (node (lf 15503843527) (lf 1135007169977434152) (lf 15503843527) (lf 15503843527)) (node (lf 16443580645) (lf 950367283044712462) (lf 16443580645) (lf 16443580645)) (node (lf 9445881521099197104318) (lf 8560226073697495678984) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 11074117765) (lf 3244331) (lf 747685509006147604) (lf 11074117765)) (node (lf 1071961176731369638) (lf 954875282128011340) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 100949364644900102929432590) (lf 7822284278442500816950) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9298240007368016167084) (lf 1004407181917274154) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5301723143) (lf 3318163) (lf 17181179964) (lf 5301723143)) (node (lf 105015642742935) (lf 927841584031383576) (lf 105015642742935) (lf 105015642742935)) (node (lf 9002984002601856041108) (lf 8855365006862502707272) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9445818463007429755056) (lf 1098994320709419076) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 2080595979) (lf 11544059928) (lf 1062940778772791334) (lf 2080595979)) (node (lf 1441187618913452080) (lf 7379562407478526738462) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 2089183) (lf 936823495659749384) (lf 2089183) (lf 2089183)) (node (lf 1153055660596461752) (lf 6789140484234552836104) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 57727112241161) (lf 100067101294627) (lf 7674701319752812838968) (lf 57727112241161)) (node (lf 99135754527527676485861384) (lf 954875276826345512) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040927463) (lf 1044951121959649300) (lf 16040927463) (lf 16040927463)) (node (lf 17248952545) (lf 639588116927201292) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11208351879) (lf 3211577) (lf 747687708834709540) (lf 11208351879)) (node (lf 1466419) (lf 1144030866671910996) (lf 1466419) (lf 1466419)) (node (lf 53331750412361) (lf 9371864823832450269238) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175194343) (lf 950360688256548912) (lf 16175194343) (lf 16175194343))) (node (node (lf 5436219407) (lf 3342697) (lf 1062977066146562152) (lf 5436219407)) (node (lf 1581241) (lf 1144024264971190296) (lf 1581241) (lf 1581241)) (node (lf 2023635) (lf 9371873843126332932172) (lf 2023635) (lf 2023635)) (node (lf 16443662549) (lf 140753059438696) (lf 16443662549) (lf 16443662549))) (node (node (lf 105014166282383) (lf 131954482479128) (lf 1062942977796046890) (lf 105014166282383)) (node (lf 1614019) (lf 8855355976573503766558) (lf 1614019) (lf 1614019)) (node (lf 876645) (lf 950352989259120652) (lf 876645) (lf 876645)) (node (lf 68727329366077) (lf 1153014972222357512) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 163834346430498) (lf 131954482970736) (lf 1062977062656868412) (lf 163834346430498)) (node (lf 8560262142083443769540) (lf 864791195556511798) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807456308923179341512744) (lf 14966587452) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3449251) (lf 1153018271025725452) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1106053) (lf 3277077) (lf 936836692953399310) (lf 1106053)) (node (lf 130303739076749) (lf 1144014369366392867) (lf 1153051260133146692) (lf 130303739076749)) (node (lf 44535388872717) (lf 1008916279237279816) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943819) (lf 1004417077119418404) (lf 16040943819) (lf 16040943819))) (node (node (lf 1138699) (lf 3260741) (lf 1044928582776586282) (lf 1138699)) (node (lf 16443187349) (lf 1008893184392282136) (lf 16443187349) (lf 16443187349)) (node (lf 132506252353743) (lf 7600977398250670227520) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129454063665) (lf 1071979318806954034) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1243006692703223812) (lf 3228021) (lf 1153018272636338212) (lf 1243006692703223812)) (node (lf 1432179870104207390) (lf 94568603516958) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 1843417) (lf 9372026969911710318676) (lf 1843417) (lf 1843417)) (node (lf 2089207) (lf 6493893499862860808200) (lf 2089207) (lf 2089207))) (node (node (lf 1315073083908046852) (lf 927848736225869854) (lf 936845484885508144) (lf 1315073083908046852)) (node (lf 8412634141899923931268) (lf 116559775957032) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 140751649472524) (lf 1876069) (lf 1876069)) (node (lf 14093884494345342271550) (lf 882780298319200264) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 2483101701) (lf 3260709) (lf 1062927584633257998) (lf 2483101701)) (node (lf 16040468623) (lf 1144019869408149568) (lf 1153055660998295662) (lf 16040468623)) (node (lf 130306155323533) (lf 1080980470345105492) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127639725) (lf 1062965521677123622) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1207006482449645572) (lf 3457359) (lf 855785095008075832) (lf 1207006482449645572)) (node (lf 93696104730989123407855638) (lf 105564659515416) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728659) (lf 9298167925027583557696) (lf 1728659) (lf 1728659)) (node (lf 132507057856721) (lf 129756532932668) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10671546503) (lf 3408255) (lf 1153049058962374692) (lf 10671546503)) (node (lf 12819292319) (lf 954857689606422558) (lf 12819292319) (lf 12819292319)) (node (lf 6510321749) (lf 1004399483054063624) (lf 6510321749) (lf 6510321749)) (node (lf 17248985273) (lf 828750301493657608) (lf 17248985273) (lf 17248985273))) (node (node (lf 15503515783) (lf 109964249595944) (lf 8707908134668730171440) (lf 15503515783)) (node (lf 44535120453701) (lf 927847081589604392) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676933) (lf 1071979316391034894) (lf 15906676933) (lf 15906676933)) (node (lf 141304359002353) (lf 1153035862943596552) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 13221798021) (lf 3178801) (lf 140748226986004) (lf 13221798021)) (node (lf 1071961176328683662) (lf 1135019269370642508) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 131405666967695) (lf 9371810780636921724982) (lf 131405666967695) (lf 131405666967695)) (node (lf 1957999) (lf 1004417077522071594) (lf 1957999) (lf 1957999))) (node (node (lf 113810124955787) (lf 3473761) (lf 1071961175657136190) (lf 113810124955787)) (node (lf 9076626847213796245654) (lf 900825483422728216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 729111) (lf 8855392028460266979400) (lf 729111) (lf 729111)) (node (lf 16577896691) (lf 1062965524495695952) (lf 16577896691) (lf 16577896691))) (node (node (lf 1310860) (lf 105557411520536) (lf 8707800042780114944038) (lf 1310860)) (node (lf 141300197744801) (lf 8265006123018195828766) (lf 141300197744801) (lf 141300197744801)) (node (lf 12986944728738600517712) (lf 1071979315988381704) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8523833459) (lf 8781388844198808289288) (lf 8523833459) (lf 8523833459))) (node (node (lf 31338833158153) (lf 107215270019136) (lf 8707800052675719594040) (lf 31338833158153)) (node (lf 128107132035271) (lf 1008919572671741992) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577847527) (lf 1098994317488193556) (lf 16577847527) (lf 16577847527)) (node (lf 3162371) (lf 1152999579327774732) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7305658333200028598407) (lf 3195197) (lf 1044925284241702948) (lf 7305658333200028598407)) (node (lf 1499315) (lf 1080987068958376032) (lf 1499315) (lf 1499315)) (node (lf 7583965263) (lf 8855392018564662329398) (lf 7583965263) (lf 7583965263)) (node (lf 17114718443) (lf 950367285326413872) (lf 17114718443) (lf 17114718443))) (node (node (lf 5436219401) (lf 3260781) (lf 1071986464424575084) (lf 5436219401)) (node (lf 16845791403) (lf 1080976068271767576) (lf 16845791403) (lf 16845791403)) (node (lf 1826967) (lf 9371900864724097204300) (lf 1826967) (lf 1826967)) (node (lf 16443662549) (lf 140753327775852) (lf 16443662549) (lf 16443662549))) (node (node (lf 999903581552427150) (lf 139646432993304) (lf 8707800044979138199594) (lf 999903581552427150)) (node (lf 46734412161093) (lf 8265069173412979130398) (lf 46734412161093) (lf 46734412161093)) (node (lf 942183) (lf 1004400582834143244) (lf 942183) (lf 942183)) (node (lf 14020088513050675216444) (lf 7674638242969750470664) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1417387) (lf 138551552737404) (lf 1099008059235991612) (lf 1417387)) (node (lf 8560262142083443769480) (lf 954863188104085558) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257865) (lf 127558315409512) (lf 15638257865) (lf 15638257865)) (node (lf 3178765) (lf 936825693676208140) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138823) (lf 3424537) (lf 140748226936846) (lf 1138823)) (node (lf 1062946280693907596) (lf 900825489529700416) (lf 1153049061915164752) (lf 1062946280693907596)) (node (lf 100344827939109294114947140) (lf 927853684967718988) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 140751649669156) (lf 1941613) (lf 1941613))) (node (node (lf 2885902347) (lf 3375433) (lf 828759099197292592) (lf 2885902347)) (node (lf 134152768077972) (lf 11543052312) (lf 134152768077972) (lf 134152768077972)) (node (lf 132506252353737) (lf 9298077853035035983936) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312604388730732592) (lf 1044957721445335096) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14295408787) (lf 3252619) (lf 936838887815741476) (lf 14295408787)) (node (lf 17114341567) (lf 918821190502776862) (lf 17114341567) (lf 17114341567)) (node (lf 761883) (lf 9372081019704308629600) (lf 761883) (lf 761883)) (node (lf 16577880247) (lf 7674485120582419595272) (lf 16577880247) (lf 16577880247))) (node (node (lf 1315106069256880132) (lf 1080953531370700830) (lf 7674701315354766327856) (lf 1315106069256880132)) (node (lf 5302198343) (lf 139649520484392) (lf 5302198343) (lf 5302198343)) (node (lf 7047258149) (lf 1004392886386851854) (lf 7047258149) (lf 7047258149)) (node (lf 141304358985919) (lf 7231979435594699227144) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 2483200005) (lf 3211559) (lf 1153029266276384782) (lf 2483200005)) (node (lf 12819193999) (lf 954873085252239432) (lf 12819193999) (lf 12819193999)) (node (lf 1062963875027697804) (lf 1135030262943416416) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 139104396091597) (lf 140751649685542) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11610988677) (lf 3424597) (lf 1062950677867495480) (lf 11610988677)) (node (lf 135802102669491) (lf 116559775957016) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726248130400632900) (lf 9372081002112122585152) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057660081) (lf 950373883335802942) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 31337759285257) (lf 3539327) (lf 6789194543922755797030) (lf 31337759285257)) (node (lf 1581121) (lf 1144008873956327454) (lf 1581121) (lf 1581121)) (node (lf 8389369941) (lf 828737104602660872) (lf 8389369941) (lf 8389369941)) (node (lf 17248886969) (lf 936836692550746120) (lf 17248886969) (lf 17248886969))) (node (node (lf 31338833174565) (lf 123156241842216) (lf 1153051258790969392) (lf 31338833174565)) (node (lf 57729796874309) (lf 1135012667535654952) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369543845) (lf 950352989795991572) (lf 15369543845) (lf 15369543845)) (node (lf 17249067233) (lf 1153051256106614792) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 2617319431) (lf 3162419) (lf 1062930883168141332) (lf 2617319431)) (node (lf 7583703081) (lf 1008919577168183374) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092566125297806) (lf 8855337975369133785142) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856897103) (lf 1062972119015325738) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 13892706439) (lf 3162467) (lf 1062957274937262148) (lf 13892706439)) (node (lf 35737953558569) (lf 1080969471201902616) (lf 35737953558569) (lf 35737953558569)) (node (lf 974871) (lf 9298167929425630068808) (lf 974871) (lf 974871)) (node (lf 9224480056519836713138) (lf 140751650029648) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 34636696870927) (lf 109962102112280) (lf 8781695105466144456742) (lf 34636696870927)) (node (lf 869299194036617376) (lf 7600959365160463040542) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123709622460577) (lf 140751649439752) (lf 123709622460577) (lf 123709622460577)) (node (lf 2072827) (lf 7674593206973476683784) (lf 2072827) (lf 2072827))) (node (node (lf 57728186064937) (lf 113262785298510) (lf 936853181466918972) (lf 57728186064937)) (node (lf 128107132035269) (lf 1080980466318344232) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 116009618112550) (lf 15503777959) (lf 15503777959)) (node (lf 3227907) (lf 1044923083876270092) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1677795333) (lf 3326269) (lf 792724804620124198) (lf 1677795333)) (node (lf 1990835) (lf 1135039060579942512) (lf 1990835) (lf 1990835)) (node (lf 62128917192781) (lf 9298167919530025418806) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718415) (lf 1044951123838697520) (lf 17114718415) (lf 17114718415))) (node (node (lf 1225023082331226120) (lf 3211631) (lf 140753864228980) (lf 1225023082331226120)) (node (lf 16778674346) (lf 1080977167783411736) (lf 16778674346) (lf 16778674346)) (node (lf 9076798002143725928598) (lf 9372081008709192351820) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16443547861) (lf 720652915320127496) (lf 16443547861) (lf 16443547861))) (node (node (lf 15101075617) (lf 94568603475998) (lf 1153051258388316202) (lf 15101075617)) (node (lf 97926681115941660810297348) (lf 9298113863140357341214) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 950363984375562252) (lf 1925349) (lf 1925349)) (node (lf 141304224768237) (lf 1153018270757289992) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 15772000427) (lf 139651064365182) (lf 8560226103384309628990) (lf 15772000427)) (node (lf 7181279307) (lf 1144014372453990454) (lf 7181279307) (lf 7181279307)) (node (lf 16175145161) (lf 17181597856) (lf 16175145161) (lf 16175145161)) (node (lf 3162383) (lf 1153029266142167052) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 155653) (lf 3457297) (lf 1153051256375050252) (lf 155653)) (node (lf 130304007577771) (lf 927848737836482614) (lf 1153049060707205182) (lf 130304007577771)) (node (lf 13758980235) (lf 1008911881190768704) (lf 13758980235) (lf 13758980235)) (node (lf 8255299691) (lf 950356289404665892) (lf 8255299691) (lf 8255299691))) (node (node (lf 79791760605869319544422404) (lf 3440961) (lf 1044926383753330726) (lf 79791760605869319544422404)) (node (lf 12416606357) (lf 94568603435032) (lf 12416606357) (lf 12416606357)) (node (lf 7583965257) (lf 7527172407557188288576) (lf 7583965257) (lf 7583965257)) (node (lf 62129856946225) (lf 1098994319367241776) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10134659219) (lf 3457393) (lf 8781397866791225835556) (lf 10134659219)) (node (lf 21207416893) (lf 1144030862041055256) (lf 21207416893) (lf 21207416893)) (node (lf 6510288969) (lf 9371954909019137376334) (lf 6510288969) (lf 6510288969)) (node (lf 16980549845) (lf 630578718649188360) (lf 16980549845) (lf 16980549845))) (node (node (lf 417827) (lf 819744752982736926) (lf 7231952435987167510576) (lf 417827)) (node (lf 125908377215173) (lf 9372026940224896368670) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892547) (lf 1004417075508805644) (lf 1892547) (lf 1892547)) (node (lf 139105000128748) (lf 7231952413996934955016) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 1335435) (lf 3440927) (lf 1153014972625010702) (lf 1335435)) (node (lf 11879669903) (lf 954870336271843392) (lf 1153055658985029712) (lf 11879669903)) (node (lf 130306155323595) (lf 1144026467081896012) (lf 130306155323595) (lf 130306155323595)) (node (lf 13429788193594314408036) (lf 1004403883113906214) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11476787339) (lf 3391821) (lf 1044931881311469616) (lf 11476787339)) (node (lf 31339772796967) (lf 113254932480024) (lf 31339772796967) (lf 31339772796967)) (node (lf 1080987069898670280) (lf 9298086860234290741312) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 141303419363561) (lf 140751649833016) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1237015) (lf 3391869) (lf 7674728330355460833316) (lf 1237015)) (node (lf 17114341567) (lf 1134993975837786142) (lf 17114341567) (lf 17114341567)) (node (lf 1007643) (lf 1004384089891045384) (lf 1007643) (lf 1007643)) (node (lf 16577896681) (lf 7674512142180183867400) (lf 16577896681) (lf 16577896681))) (node (node (lf 1368103) (lf 11544059944) (lf 8707746005082144538672) (lf 1368103)) (node (lf 13893181639) (lf 954863182198259752) (lf 13893181639) (lf 13893181639)) (node (lf 7852564517) (lf 950357387439915022) (lf 7852564517) (lf 7852564517)) (node (lf 140204578824383) (lf 8707745983091911983112) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 11074084997) (lf 3424553) (lf 1153049057485979662) (lf 11074084997)) (node (lf 16040386703) (lf 1144024267454660680) (lf 16040386703) (lf 16040386703)) (node (lf 100949364644900102929465414) (lf 7379562420672666271798) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130307497500845) (lf 950360687853895722) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 2080497675) (lf 3490135) (lf 127554087092284) (lf 2080497675)) (node (lf 105015642841255) (lf 864791188308672536) (lf 105015642841255) (lf 105015642841255)) (node (lf 1098997070630109380) (lf 9371864833728054919240) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9445818464107210014896) (lf 1044951125180874820) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10330573028832560988168) (lf 107212987154456) (lf 7674674288259443916838) (lf 10330573028832560988168)) (node (lf 1441187619047702584) (lf 8855256897381701435422) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 778271) (lf 950367282642059272) (lf 778271) (lf 778271)) (node (lf 1153056760913395896) (lf 140748226887688) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 57727649128487) (lf 138551552344104) (lf 1153051258925187122) (lf 57727649128487)) (node (lf 99135754527527676485877828) (lf 1135017065582231592) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449927751) (lf 1004410478975811604) (lf 7449927751) (lf 7449927751)) (node (lf 17249050817) (lf 6124958620587021942796) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11208302727) (lf 3424567) (lf 1153049057888632852) (lf 11208302727)) (node (lf 16174817457) (lf 1080980469741125716) (lf 16174817457) (lf 16174817457)) (node (lf 53331750412365) (lf 8265060179407863906358) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203907735787) (lf 140751649718314) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5435940877) (lf 3178857) (lf 1071971071261786192) (lf 5435940877)) (node (lf 12953526455) (lf 954873077803057176) (lf 12953526455) (lf 12953526455)) (node (lf 2023641) (lf 7822347340931912024140) (lf 2023641) (lf 2023641)) (node (lf 13724936101522781798484) (lf 1099005866588143720) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 86441664369572064459407374) (lf 116561319460888) (lf 1153018273038991402) (lf 86441664369572064459407374)) (node (lf 565315) (lf 7600977379558972555294) (lf 565315) (lf 565315)) (node (lf 1153045214564909216) (lf 122606285062156) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2056427) (lf 6789167505832317108232) (lf 2056427) (lf 2056427))) (node (node (lf 89464347826477860678565896) (lf 123156845822019) (lf 1062963868517138492) (lf 89464347826477860678565896)) (node (lf 128107668971721) (lf 1135039055815114792) (lf 128107668971721) (lf 128107668971721)) (node (lf 62129453998121) (lf 122607358967856) (lf 62129453998121) (lf 62129453998121)) (node (lf 3318163) (lf 7674611223571009454092) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155659) (lf 3178773) (lf 792721504877281294) (lf 155659)) (node (lf 97318390243469) (lf 1080971125167358006) (lf 1153035866970128452) (lf 97318390243469)) (node (lf 8634004080183119200394) (lf 918844286689706056) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726091) (lf 1004407181514620964) (lf 15906726091) (lf 15906726091))) (node (node (lf 109960357789828) (lf 3547567) (lf 792727003643379754) (lf 109960357789828)) (node (lf 16443138197) (lf 918821190502694936) (lf 16443138197) (lf 16443138197)) (node (lf 132505178595533) (lf 8855337980866691924032) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129722695761) (lf 950360688390766642) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1220629) (lf 3391859) (lf 6789194542823244169252) (lf 1220629)) (node (lf 69823350956087) (lf 1135039055815114776) (lf 69823350956087) (lf 69823350956087)) (node (lf 14564368585) (lf 9298167936022699835476) (lf 14564368585) (lf 14564368585)) (node (lf 8523800679) (lf 720654014831771656) (lf 8523800679) (lf 8523800679))) (node (node (lf 1466531) (lf 900827138461597726) (lf 1153022671488221232) (lf 1466531)) (node (lf 125907840311429) (lf 109962706092072) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990851) (lf 1071979316256817164) (lf 1990851) (lf 1990851)) (node (lf 14093884496544902529118) (lf 8781478916191355863048) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1089541) (lf 3178789) (lf 7674638246268285353998) (lf 1089541)) (node (lf 16040468647) (lf 1080971125838446656) (lf 1153055660595642472) (lf 16040468647)) (node (lf 130305886871693) (lf 1135020367338766414) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091627) (lf 950373881725190182) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1155085) (lf 3539277) (lf 140749300826160) (lf 1155085)) (node (lf 34638307680295) (lf 138546786926616) (lf 34638307680295) (lf 34638307680295)) (node (lf 1745107) (lf 9298113881832055013440) (lf 1745107) (lf 1745107)) (node (lf 141303419363505) (lf 116012436029500) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3691241495) (lf 3506557) (lf 1153035864822644772) (lf 3691241495)) (node (lf 1564831) (lf 900814494077878302) (lf 1564831) (lf 1564831)) (node (lf 2056403) (lf 950352988990685192) (lf 2056403) (lf 2056403)) (node (lf 16577798329) (lf 765699906710355976) (lf 16577798329) (lf 16577798329))) (node (node (lf 10847144912192639614982) (lf 100060054863912) (lf 8781587024572645507120) (lf 10847144912192639614982)) (node (lf 13893165191) (lf 1144014369366392872) (lf 13893165191) (lf 13893165191)) (node (lf 15638241477) (lf 1004417075643023374) (lf 15638241477) (lf 15638241477)) (node (lf 9445881518900173848766) (lf 8707800026287440527368) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13221601413) (lf 3260715) (lf 792721505279934484) (lf 13221601413)) (node (lf 1071953479747289230) (lf 954875284275494988) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 100949364644899552838074382) (lf 8265006136212335362102) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8855504637150434525356) (lf 950367284923760682) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5301854223) (lf 3375457) (lf 936853186835775550) (lf 5301854223)) (node (lf 7010591510958326464662) (lf 954863182198259736) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098995421161226388) (lf 9298086864632337252424) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8255348851) (lf 1099000917779185732) (lf 8255348851) (lf 8255348851))) (node (node (lf 10805747853) (lf 11543273496) (lf 1153025969352065062) (lf 10805747853)) (node (lf 106115691389105) (lf 7527136360068471586846) (lf 106115691389105) (lf 106115691389105)) (node (lf 1826975) (lf 1004417075240370184) (lf 1826975) (lf 1826975)) (node (lf 2056315) (lf 7010501413119470108680) (lf 2056315) (lf 2056315))) (node (node (lf 31339370061861) (lf 100067101401142) (lf 7674728341350577111096) (lf 31339370061861)) (node (lf 114912455614661) (lf 1008918473160097832) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577798375) (lf 1044957719029415956) (lf 16577798375) (lf 16577798375)) (node (lf 17248952513) (lf 7010402336126691033100) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13355835527) (lf 3227961) (lf 792723705108496420) (lf 13355835527)) (node (lf 1378131176212152338) (lf 1080987063388209187) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 5436465225) (lf 8855364996966898057270) (lf 5436465225) (lf 5436465225)) (node (lf 140203907735759) (lf 1004403883784994864) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 3288440841) (lf 3178861) (lf 1071984265401319528) (lf 3288440841)) (node (lf 12819259563) (lf 927853678659469336) (lf 12819259563) (lf 12819259563)) (node (lf 1728663) (lf 8265096220299510841420) (lf 1728663) (lf 1728663)) (node (lf 2007283) (lf 1071986468652433516) (lf 2007283) (lf 2007283))) (node (node (lf 999887088878010510) (lf 138549404860440) (lf 7674701312056231444522) (lf 999887088878010510)) (node (lf 1630403) (lf 9298077834343338311710) (lf 1630403) (lf 1630403)) (node (lf 942181) (lf 1004396184787566604) (lf 942181) (lf 942181)) (node (lf 68726792364093) (lf 6789194527430081380360) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1342130965958639626) (lf 138550008840227) (lf 1071984262045827132) (lf 1342130965958639626)) (node (lf 7969930299079227113608) (lf 900819992575541302) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13282128667113555558440) (lf 116012436684880) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3547567) (lf 7231952416195958210572) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3293461) (lf 1044923084010487822) (lf 1138821)) (node (lf 792728653582860428) (lf 1144014371850010678) (lf 1153052359644790852) (lf 792728653582860428)) (node (lf 59928820162573) (lf 1080973873275338824) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943787) (lf 1044957720103157796) (lf 16040943787) (lf 16040943787))) (node (node (lf 1006739467) (lf 3293509) (lf 1062942981286101034) (lf 1006739467)) (node (lf 16443023509) (lf 1080950779503951896) (lf 16443023509) (lf 16443023509)) (node (lf 123709085556937) (lf 7822338327135587500096) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312605488510992464) (lf 116010825252920) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1243039678052057092) (lf 3277173) (lf 7674674287159932289060) (lf 1243039678052057092)) (node (lf 12953575607) (lf 819741997224230942) (lf 12953575607) (lf 12953575607)) (node (lf 1777865) (lf 9372081013107238862932) (lf 1777865) (lf 1777865)) (node (lf 2023655) (lf 6789041405042750504968) (lf 2023655) (lf 2023655))) (node (node (lf 1315106069458231330) (lf 954870333990141982) (lf 1062946276330930224) (lf 1315106069458231330)) (node (lf 8412670170696942895236) (lf 123156845821992) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315726437) (lf 140752454778892) (lf 7315726437) (lf 7315726437)) (node (lf 115457101795695841518534718) (lf 936823494652952584) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1409392645) (lf 3309861) (lf 7674701296663068655630) (lf 1409392645)) (node (lf 12819194023) (lf 1144021520621748288) (lf 12819194023) (lf 12819194023)) (node (lf 130305886822541) (lf 1135023665873649748) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307900154029) (lf 1062972118746890278) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11610988683) (lf 3539279) (lf 882806692772347960) (lf 11610988683)) (node (lf 93696104730989123407757334) (lf 109962706092056) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1744981) (lf 9371954901322555981888) (lf 1744981) (lf 1744981)) (node (lf 132507057856689) (lf 129757338239036) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12282224791) (lf 3441023) (lf 1153051257985663012) (lf 12282224791)) (node (lf 17114325175) (lf 1008900885134966814) (lf 17114325175) (lf 17114325175)) (node (lf 6510321741) (lf 950357387037261832) (lf 6510321741) (lf 6510321741)) (node (lf 16443580601) (lf 87970057519112) (lf 16443580601) (lf 16443580601))) (node (node (lf 127005875298439) (lf 112161125400616) (lf 8781695110963702595632) (lf 127005875298439)) (node (lf 57729259987013) (lf 954868679756480552) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676901) (lf 1098994317085540366) (lf 15906676901) (lf 15906676901)) (node (lf 141304359002337) (lf 8707908112678497615880) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 7231862348606289805445) (lf 3211569) (lf 792714902304587796) (lf 7231862348606289805445)) (node (lf 1450033) (lf 1144026466477916236) (lf 1450033) (lf 1450033)) (node (lf 131405532717199) (lf 7527172402059630149686) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826572574827) (lf 1044951123436044330) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 13892706443) (lf 3490145) (lf 1098982773421408318) (lf 13892706443)) (node (lf 9076653869361651826838) (lf 918839882200645656) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778263) (lf 9298113886230101524552) (lf 778263) (lf 778263)) (node (lf 16846332147) (lf 1071972723750453328) (lf 16846332147) (lf 16846332147))) (node (node (lf 1212556) (lf 105564055535640) (lf 8781587019075087368230) (lf 1212556)) (node (lf 106115288670369) (lf 8855301933377975222302) (lf 106115288670369) (lf 106115288670369)) (node (lf 1585320401457348696) (lf 1098994316682887176) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17114833147) (lf 1153011673687425032) (lf 17114833147) (lf 17114833147))) (node (node (lf 57728185999397) (lf 109962706837576) (lf 1153035866164822072) (lf 57728185999397)) (node (lf 114912455614601) (lf 1135020364117164072) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911047) (lf 140751649538068) (lf 16040911047) (lf 16040911047)) (node (lf 3187075) (lf 792721504743063564) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 3244349) (lf 1062939682751217700) (lf 1122313)) (node (lf 12282388627) (lf 1135030262339436640) (lf 12282388627) (lf 12282388627)) (node (lf 53331750395977) (lf 9298113876334496874550) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040943823) (lf 1004410480854859824) (lf 16040943823) (lf 16040943823))) (node (node (lf 1225005487863463944) (lf 3309933) (lf 1099008062188847212) (lf 1225005487863463944)) (node (lf 12752142506) (lf 1135019264605519896) (lf 12752142506) (lf 12752142506)) (node (lf 2023623) (lf 8855446073854818779212) (lf 2023623) (lf 2023623)) (node (lf 16980549861) (lf 140753327874156) (lf 16980549861) (lf 16980549861))) (node (node (lf 12953329823) (lf 139651063988248) (lf 8781587021274110623786) (lf 12953329823)) (node (lf 55531042054213) (lf 9298086841542593069086) (lf 55531042054213) (lf 55531042054213)) (node (lf 942187) (lf 950360685840629772) (lf 942187) (lf 942187)) (node (lf 14020088513050138345532) (lf 8560081958509419560968) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 11611234443) (lf 139649520484387) (lf 140753326932028) (lf 11611234443)) (node (lf 8560262142083443753096) (lf 1008906383632629814) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16175145189) (lf 129757338665068) (lf 16175145189) (lf 16175145189)) (node (lf 3244301) (lf 1062926485121630220) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204359) (lf 3473689) (lf 7674584203072756809742) (lf 1204359)) (node (lf 1062944631225090188) (lf 900827140743299136) (lf 8781713142954398154832) (lf 1062944631225090188)) (node (lf 100344237589254090412032012) (lf 954875282731991116) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727060930667) (lf 140752454975524) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5033517067) (lf 3408201) (lf 96767761154096) (lf 5033517067)) (node (lf 134152365310100) (lf 100059182333976) (lf 134152365310100) (lf 134152365310100)) (node (lf 8855446076609906966728) (lf 9371864829330008408128) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507192107241) (lf 1062965522885083192) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1220741) (lf 3449251) (lf 1062939679261163556) (lf 1220741)) (node (lf 12953575607) (lf 927828389891735582) (lf 12953575607) (lf 12953575607)) (node (lf 1007699) (lf 950336496316022792) (lf 1007699) (lf 1007699)) (node (lf 17114783975) (lf 1152999579059339272) (lf 17114783975) (lf 17114783975))) (node (node (lf 11611185285) (lf 1080971123556745246) (lf 8707718983484380266544) (lf 11611185285)) (node (lf 6912811079) (lf 864791188308672552) (lf 6912811079) (lf 6912811079)) (node (lf 7852630117) (lf 1004393985898496014) (lf 7852630117) (lf 7852630117)) (node (lf 141304358953199) (lf 7674701293364533772296) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 4630683653) (lf 3227943) (lf 8560226076996030562318) (lf 4630683653)) (node (lf 16040583339) (lf 1008916280780783688) (lf 16040583339) (lf 16040583339)) (node (lf 1062962225558880396) (lf 1144037462198173792) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104396091565) (lf 140752454991910) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13758472325) (lf 3473749) (lf 1098979474886524984) (lf 13758472325)) (node (lf 105015777091751) (lf 123156845821976) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762089264516544363790356) (lf 7600977402648716738632) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419314385) (lf 1004417078864248894) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10330428896601853558792) (lf 113262784528419) (lf 792724797909237798) (lf 10330428896601853558792)) (node (lf 35738356260921) (lf 7379517371482252951582) (lf 35738356260921) (lf 35738356260921)) (node (lf 8389369933) (lf 1004403881100640264) (lf 8389369933) (lf 8389369933)) (node (lf 17248755897) (lf 1044923083607834632) (lf 17248755897) (lf 17248755897))) (node (node (lf 22542605918217) (lf 123158389325864) (lf 1153052358302613552) (lf 22542605918217)) (node (lf 44535120437257) (lf 1144019866924613672) (lf 44535120437257) (lf 44535120437257)) (node (lf 9003074085041038983332) (lf 1004396185324437524) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 17249067201) (lf 1153052355618258952) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 2617368583) (lf 3195187) (lf 7674701299961603538964) (lf 2617368583)) (node (lf 7583834161) (lf 1008919579315667022) (lf 7583834161) (lf 7583834161)) (node (lf 8781650092566125265038) (lf 9298059833138968330294) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826572574799) (lf 1071972721200316458) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 13892837519) (lf 3228003) (lf 1071964474192019524) (lf 13892837519)) (node (lf 35737953558553) (lf 1135012667535654936) (lf 35737953558553) (lf 35737953558553)) (node (lf 103367511432038938879508502) (lf 9371954905720602493000) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2007157) (lf 140752455336016) (lf 2007157) (lf 2007157))) (node (node (lf 10551960965571011592206) (lf 109964249595928) (lf 1153049059096592422) (lf 10551960965571011592206)) (node (lf 1153027620231119024) (lf 8265042151815214858270) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 141302345441441) (lf 140746615939080) (lf 141302345441441) (lf 141302345441441)) (node (lf 17114816755) (lf 8560036922513145774088) (lf 17114816755) (lf 17114816755))) (node (node (lf 57727649128457) (lf 116559776604244) (lf 1062953972912341052) (lf 57727649128457)) (node (lf 114912455598217) (lf 1135023662652096552) (lf 114912455598217) (lf 114912455598217)) (node (lf 9076870068535266164902) (lf 122606687879206) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3252619) (lf 140748226920460) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2751668233) (lf 3244351) (lf 801732003874881574) (lf 2751668233)) (node (lf 12282388627) (lf 1144046257687216240) (lf 12282388627) (lf 12282388627)) (node (lf 6510223437) (lf 9371954895824997842998) (lf 6510223437) (lf 6510223437)) (node (lf 9372026984762366017742) (lf 1044957720908464176) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1225023082331209736) (lf 3285391) (lf 6494001601647080685604) (lf 1225023082331209736)) (node (lf 137451705614506) (lf 1135020364117164056) (lf 137451705614506) (lf 137451705614506)) (node (lf 1777753) (lf 8265096221399022469198) (lf 1777753) (lf 1777753)) (node (lf 2007269) (lf 6051162634893771505672) (lf 2007269) (lf 2007269))) (node (node (lf 123158188531870) (lf 94568940027934) (lf 7674647272159237783600) (lf 123158188531870)) (node (lf 97926681115943859833552900) (lf 9371900839435329765406) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876163) (lf 1004407179904008204) (lf 1876163) (lf 1876163)) (node (lf 139105067245805) (lf 6789203534629336137736) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1400971) (lf 864791194952532022) (lf 8707800055974254477374) (lf 1400971)) (node (lf 5167996939) (lf 900825490133680192) (lf 5167996939) (lf 5167996939)) (node (lf 1080992019110461640) (lf 17181696160) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3293455) (lf 8560226075896518934540) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 548869) (lf 3490065) (lf 1153052355886694412) (lf 548869)) (node (lf 95119232770189) (lf 1008906383028650038) (lf 1153051259730493502) (lf 95119232770189)) (node (lf 15772278987) (lf 1080969475228827712) (lf 15772278987) (lf 15772278987)) (node (lf 7449960491) (lf 1004399484933111844) (lf 7449960491) (lf 7449960491))) (node (node (lf 9195012228) (lf 3473729) (lf 1062940782262845478) (lf 9195012228)) (node (lf 16443187379) (lf 819741997224149016) (lf 16443187379) (lf 16443187379)) (node (lf 7584096337) (lf 7600959383852160712768) (lf 7584096337) (lf 7584096337)) (node (lf 62129856913489) (lf 1099000916437008432) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013707411) (lf 3482023) (lf 1153012775078117412) (lf 12013707411)) (node (lf 173731159212093) (lf 1080987063388209176) (lf 173731159212093) (lf 173731159212093)) (node (lf 6510288921) (lf 9298239990318203011150) (lf 6510288921) (lf 6510288921)) (node (lf 16443547861) (lf 7010393326728413020168) (lf 16443547861) (lf 16443547861))) (node (node (lf 1351843) (lf 819741998096760862) (lf 7674674293757002055728) (lf 1351843)) (node (lf 117111478853765) (lf 9372080983420424912926) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990891) (lf 1044951121422778380) (lf 1990891) (lf 1990891)) (node (lf 140754468897004) (lf 7674674271766769500168) (lf 140754468897004) (lf 140754468897004)))) (node (node (node (lf 1597579) (lf 3473695) (lf 6789194530728616263694) (lf 1597579)) (node (lf 16040468651) (lf 1008911880586788928) (lf 8781713156148537688168) (lf 16040468651)) (node (lf 114912724082829) (lf 954876382243618894) (lf 114912724082829) (lf 114912724082829)) (node (lf 13429734148749317144652) (lf 116009617293350) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 13624270987) (lf 3440973) (lf 1062946279820984368) (lf 13624270987)) (node (lf 34638441930791) (lf 116553870016536) (lf 34638441930791) (lf 34638441930791)) (node (lf 1080987069898653896) (lf 9371873836529263165504) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192074449) (lf 140752455139384) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2080579607) (lf 3416479) (lf 8560226089090658467876) (lf 2080579607)) (node (lf 1564855) (lf 1144001175226744862) (lf 1564855) (lf 1564855)) (node (lf 104576584825608356753915930) (lf 116009215262728) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16577896633) (lf 1153002877594271752) (lf 16577896633) (lf 16577896633))) (node (node (lf 10846928731713944436742) (lf 13087637544) (lf 1153029268558086192) (lf 10846928731713944436742)) (node (lf 15503794375) (lf 1008906378532012072) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 116008006680590) (lf 6778560549) (lf 6778560549)) (node (lf 9445881521099734106334) (lf 9002893888271801679880) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13221568645) (lf 3162411) (lf 1153051256509267982) (lf 13221568645)) (node (lf 16040583311) (lf 1144024269602144328) (lf 16040583311) (lf 16040583311)) (node (lf 100948774286038799349235726) (lf 7527136373262611120182) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127393965) (lf 116009885728810) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5301723147) (lf 3391835) (lf 129753110380604) (lf 5301723147)) (node (lf 100617327796375) (lf 900819985864507416) (lf 100617327796375) (lf 100617327796375)) (node (lf 972894631594852500) (lf 7822347338732888768584) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8892402629997261095088) (lf 1062965523690389572) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10330573028832560971784) (lf 10939072536) (lf 8560118003799113007142) (lf 10330573028832560971784)) (node (lf 1441187619047702576) (lf 9297978755151535980574) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1843423) (lf 936823494854443016) (lf 1843423) (lf 1843423)) (node (lf 1108019664322756792) (lf 6125057697579801018376) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 31338833174537) (lf 139646432772131) (lf 1062950674377441336) (lf 31338833174537)) (node (lf 99135164195684672269221896) (lf 1144024264971190312) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449927719) (lf 950373880517230612) (lf 7449927719) (lf 7449927719)) (node (lf 141304224686305) (lf 6272532573176966791180) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 13355786375) (lf 3506487) (lf 1153051256911921172) (lf 13355786375)) (node (lf 132504104607917) (lf 1080980471888609364) (lf 132504104607917) (lf 132504104607917)) (node (lf 62127843434573) (lf 8855355989767643299894) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194347) (lf 140752455024682) (lf 16175194347) (lf 16175194347))) (node (node (lf 3288457225) (lf 3211625) (lf 1098992669026058320) (lf 3288457225)) (node (lf 1515703) (lf 1008916274136809496) (lf 1515703) (lf 1515703)) (node (lf 1777815) (lf 8265069198701746569292) (lf 1777815) (lf 1777815)) (node (lf 1675407238955302996) (lf 1099005867393450088) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 88521357582479) (lf 123158389325848) (lf 8707691958588081111082) (lf 88521357582479)) (node (lf 581699) (lf 7822338308443889827870) (lf 581699) (lf 581699)) (node (lf 1153045214564843680) (lf 1004392886252634124) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2072701) (lf 7231889363602151653384) (lf 2072701) (lf 2072701))) (node (node (lf 1400875) (lf 123158389948512) (lf 1071971067906097212) (lf 1400875)) (node (lf 119311039013001) (lf 1144046255204073512) (lf 119311039013001) (lf 119311039013001)) (node (lf 13282160193960349040712) (lf 122607895838776) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3326211) (lf 792710504258076684) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 548875) (lf 3195157) (lf 828750301896310798) (lf 548875)) (node (lf 130304007577765) (lf 1135007172595253302) (lf 8707908145663846449220) (lf 130304007577765)) (node (lf 1679437) (lf 927851485944463432) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 1004410480049553444) (lf 15906726059) (lf 15906726059))) (node (node (lf 13422895238) (lf 3178821) (lf 828755800662409258) (lf 13422895238)) (node (lf 12416491669) (lf 927828389891653656) (lf 12416491669) (lf 12416491669)) (node (lf 123709085573321) (lf 9298059838636526469184) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129722695729) (lf 1004410480989077554) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 46730922074131) (lf 3178869) (lf 7674638258362913259556) (lf 46730922074131)) (node (lf 69823350956063) (lf 1144046255204073496) (lf 69823350956063) (lf 69823350956063)) (node (lf 1777877) (lf 9371954912317672259668) (lf 1777877) (lf 1777877)) (node (lf 8523800631) (lf 6051171642093026263048) (lf 8523800631) (lf 8523800631))) (node (node (lf 1351717) (lf 918823944785068062) (lf 855780690384879664) (lf 1351717)) (node (lf 8412670172896167502018) (lf 112161729380392) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1597603) (lf 1098994316951322636) (lf 1597603) (lf 1597603)) (node (lf 14093884496544902398014) (lf 9002839845076273135624) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 872488965) (lf 3195173) (lf 1153018271159943182) (lf 872488965)) (node (lf 12819243151) (lf 1135012670153392192) (lf 1153052362329145452) (lf 12819243151)) (node (lf 130306155323589) (lf 1144027566593523790) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057873069) (lf 1004417077253636134) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5167489035) (lf 3359055) (lf 1044932980823097394) (lf 5167489035)) (node (lf 93694038668630720082395158) (lf 139646432772120) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728707) (lf 9371900858127027437632) (lf 1728707) (lf 1728707)) (node (lf 132507191877809) (lf 122609505796156) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10671546515) (lf 3359103) (lf 8707908128071660404772) (lf 10671546515)) (node (lf 2089151) (lf 918828892587393054) (lf 2089151) (lf 2089151)) (node (lf 2056395) (lf 1004396184519131144) (lf 2056395) (lf 2056395)) (node (lf 17248985321) (lf 792721504474628104) (lf 17248985321) (lf 17248985321))) (node (node (lf 12282290311) (lf 105564055535656) (lf 9002947953457562779696) (lf 12282290311)) (node (lf 8486430125394151096454) (lf 900825483422728232) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241445) (lf 1044957718626762766) (lf 15638241445) (lf 15638241445)) (node (lf 9408965512754617893054) (lf 8781587002582412951560) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074183301) (lf 3309867) (lf 936836693356052500) (lf 11074183301)) (node (lf 1071961176731369614) (lf 1008918477656555596) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 131405666967755) (lf 8855301946572114755638) (lf 131405666967755) (lf 131405666967755)) (node (lf 9298240007368015970476) (lf 1004410480452206634) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 9961593097067773902854) (lf 3408225) (lf 1044939577892864062) (lf 9961593097067773902854)) (node (lf 9076653869361651925158) (lf 1080963973643681816) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 729159) (lf 9371873840927309676616) (lf 729159) (lf 729159)) (node (lf 7852679219) (lf 140751649931332) (lf 7852679219) (lf 7852679219))) (node (node (lf 10738630796) (lf 13087637528) (lf 1153029267886997542) (lf 10738630796)) (node (lf 106115691389089) (lf 7600923336363444011038) (lf 106115691389089) (lf 106115691389089)) (node (lf 1843297) (lf 1044957718224109576) (lf 1843297) (lf 1843297)) (node (lf 8523849851) (lf 7674584199774221926408) (lf 8523849851) (lf 8523849851))) (node (node (lf 26940786647049) (lf 107214598930486) (lf 8707746009480191049784) (lf 26940786647049)) (node (lf 128106595147973) (lf 1135019264605519912) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 1062965520469164052) (lf 15638257863) (lf 15638257863)) (node (lf 17248821441) (lf 7674485122781442850828) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11208417415) (lf 3277113) (lf 828752502127525924) (lf 11208417415)) (node (lf 1378164161762451490) (lf 1080987066810892384) (lf 1378164161762451490) (lf 1378164161762451490)) (node (lf 62128917192783) (lf 9298086854736732602422) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114734831) (lf 116010288382000) (lf 17114734831) (lf 17114734831))) (node (node (lf 5435924489) (lf 3195245) (lf 1099005863165591656) (lf 5435924489)) (node (lf 16845889715) (lf 954875276826345496) (lf 16845889715) (lf 16845889715)) (node (lf 1827015) (lf 8855392030659290234956) (lf 1827015) (lf 1827015)) (node (lf 139104664576213) (lf 1099008065611399276) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 999903581619609750) (lf 138551552344088) (lf 7674728333653995716650) (lf 999903581619609750)) (node (lf 1663171) (lf 9371864810638310735902) (lf 1663171) (lf 1663171)) (node (lf 827427) (lf 950356287794053132) (lf 827427) (lf 827427)) (node (lf 14020088513050675347548) (lf 792708305234821128) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1342130965958639626) (lf 138550009159804) (lf 140753058463804) (lf 1342130965958639626)) (node (lf 8560226109437932765320) (lf 918834391085056054) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16175145191) (lf 122609506451536) (lf 16175145191) (lf 16175145191)) (node (lf 3383707) (lf 7674674273965792755724) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335429) (lf 3375385) (lf 1062937482520002574) (lf 1335429)) (node (lf 1062946280693907620) (lf 1144014369366499382) (lf 8707908152260916215888) (lf 1062946280693907620)) (node (lf 59929625468997) (lf 1135017068803883080) (lf 59929625468997) (lf 59929625468997)) (node (lf 15772246187) (lf 1062972118612672548) (lf 15772246187) (lf 15772246187))) (node (node (lf 2885787659) (lf 3342661) (lf 140748898172970) (lf 2885787659)) (node (lf 101167016476820) (lf 1134993975837704216) (lf 101167016476820) (lf 101167016476820)) (node (lf 132505178579145) (lf 8265060184905422045248) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312605488510795824) (lf 950367285863284792) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1243039678253408260) (lf 3309941) (lf 8560118002699601379364) (lf 1243039678253408260)) (node (lf 1581247) (lf 864777994169024542) (lf 1581247) (lf 1581247)) (node (lf 761931) (lf 9298240000213807661152) (lf 761931) (lf 761931)) (node (lf 2023607) (lf 639585917903945736) (lf 2023607) (lf 2023607))) (node (node (lf 10773348921001831055364) (lf 1008895937332641822) (lf 1098975073886765104) (lf 10773348921001831055364)) (node (lf 8412670172895966150788) (lf 131952938975272) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852597349) (lf 950340894765252622) (lf 7852597349) (lf 7852597349)) (node (lf 141304358985975) (lf 1062924286098374664) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 2483134469) (lf 3326245) (lf 8781505941087655018510) (lf 2483134469)) (node (lf 11476983951) (lf 918844288233209928) (lf 11476983951) (lf 11476983951)) (node (lf 1062963875027697860) (lf 1144030865128407124) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 139104396091621) (lf 1071979318001647654) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13758472331) (lf 3375445) (lf 936849888300892216) (lf 13758472331)) (node (lf 93696104730988573316399126) (lf 112161729380376) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 64327672045637) (lf 9298239982621621616704) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303419347153) (lf 130856849883196) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12282159239) (lf 3473791) (lf 1153052357497307172) (lf 12282159239)) (node (lf 140200551833759) (lf 1080958479173025822) (lf 140200551833759) (lf 140200551833759)) (node (lf 8389402717) (lf 828737103797354504) (lf 8389402717) (lf 8389402717)) (node (lf 16443449529) (lf 855771899257929736) (lf 16443449529) (lf 16443449529))) (node (node (lf 1035927981061849222) (lf 112163272884264) (lf 1153049059767681072) (lf 1035927981061849222)) (node (lf 40136939708425) (lf 1008911876090232872) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 140751649488910) (lf 16443547845) (lf 16443547845)) (node (lf 141304359002305) (lf 8781695088973470040072) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1105927) (lf 3244337) (lf 7674638249566820237332) (lf 1105927)) (node (lf 4362477609) (lf 1144026468625399884) (lf 4362477609) (lf 4362477609)) (node (lf 8781650092566125297862) (lf 7600959378354602573878) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856929871) (lf 1044957720505810986) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10671480967) (lf 3514795) (lf 140750240350270) (lf 10671480967)) (node (lf 9076653868811560468630) (lf 927847081589604376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 974919) (lf 9371900862525073948744) (lf 974919) (lf 974919)) (node (lf 16443662515) (lf 1071979320820219984) (lf 16443662515) (lf 16443662515))) (node (node (lf 10738630796) (lf 105557613084696) (lf 1153035864956862502) (lf 10738630796)) (node (lf 141300197695649) (lf 9298023791147809767454) (lf 141300197695649) (lf 141300197695649)) (node (lf 1585320401457348688) (lf 1099000913752653832) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 16980599027) (lf 6494001586253917896712) (lf 16980599027) (lf 16980599027))) (node (node (lf 57727112224777) (lf 109964250415176) (lf 1153049060304551992) (lf 57727112224777)) (node (lf 128106595147913) (lf 1144027563506122792) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 116009483894820) (lf 16040911015) (lf 16040911015)) (node (lf 3195139) (lf 828750301762093068) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1677795335) (lf 3277117) (lf 140748495519780) (lf 1677795335)) (node (lf 16308953267) (lf 1135030264486920288) (lf 16308953267) (lf 16308953267)) (node (lf 62127843418185) (lf 9371900852629469298742) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718439) (lf 950373882396278832) (lf 17114718439) (lf 17114718439))) (node (node (lf 1225023080049508360) (lf 3342701) (lf 140753327358060) (lf 1225023080049508360)) (node (lf 16778772658) (lf 1144026463994478616) (lf 16778772658) (lf 16778772658)) (node (lf 1630359) (lf 9298167931624653324364) (lf 1630359) (lf 1630359)) (node (lf 16980549845) (lf 140753462091886) (lf 16980549845) (lf 16980549845))) (node (node (lf 15100813471) (lf 89620801191966) (lf 1153035865225297962) (lf 15100813471)) (node (lf 46734412128261) (lf 8265096195010743402526) (lf 46734412128261) (lf 46734412128261)) (node (lf 106994141370981130044981282) (lf 116007872462860) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14020088509751603462204) (lf 8707655911099364409352) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 15772000427) (lf 139649520787582) (lf 140753461166140) (lf 15772000427)) (node (lf 1663051) (lf 1080963977670688822) (lf 1663051) (lf 1663051)) (node (lf 132506789388489) (lf 130856850292846) (lf 132506789388489) (lf 132506789388489)) (node (lf 3293453) (lf 7674701295563557027852) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335431) (lf 3490073) (lf 1153011674090078222) (lf 1335431)) (node (lf 1062946280693858444) (lf 918839888039215168) (lf 9003074071839315427408) (lf 1062946280693858444)) (node (lf 100344827885064449117683724) (lf 1008918478260535372) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129722712141) (lf 950352991003951142) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 9597722763) (lf 3424585) (lf 855780696961564720) (lf 9597722763)) (node (lf 134152767963284) (lf 105557411561496) (lf 134152767963284) (lf 134152767963284)) (node (lf 1008921229322191048) (lf 7822347334334842257472) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 141303419363565) (lf 1071972722139840568) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14295408773) (lf 3187075) (lf 7674701308757696561188) (lf 14295408773)) (node (lf 106115691372703) (lf 954849988058611742) (lf 106115691372703) (lf 106115691372703)) (node (lf 679963) (lf 1004379691844468744) (lf 679963) (lf 679963)) (node (lf 17114783927) (lf 720657313366704136) (lf 17114783927) (lf 17114783927))) (node (node (lf 15369347237) (lf 1134996726899245086) (lf 1153025970023153712) (lf 15369347237)) (node (lf 4899528711) (lf 900819985864507432) (lf 4899528711) (lf 4899528711)) (node (lf 7315693637) (lf 950352989393338382) (lf 7315693637) (lf 7315693637)) (node (lf 141304358953151) (lf 8560145008904202862600) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 4630814725) (lf 3260711) (lf 8707800029585975410702) (lf 4630814725)) (node (lf 16040419471) (lf 1080973874818842696) (lf 16040419471) (lf 16040419471)) (node (lf 1062963875027648652) (lf 1135039059036438640) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 132507057627309) (lf 950356289807319082) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 13758734477) (lf 3490133) (lf 140749837697080) (lf 13758734477)) (node (lf 135802505339063) (lf 131952938975256) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726248130400632852) (lf 7822338331533634011208) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419314353) (lf 1062972120357503038) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10330573011789929414664) (lf 131954482479139) (lf 7674638259462424887334) (lf 10330573011789929414664)) (node (lf 35738356260913) (lf 7527091324072197799966) (lf 35738356260913) (lf 35738356260913)) (node (lf 794719) (lf 116007604027400) (lf 794719) (lf 794719)) (node (lf 15638143161) (lf 1062937482117349384) (lf 15638143161) (lf 15638143161))) (node (node (lf 57727112241189) (lf 131952334995496) (lf 1153055656837546032) (lf 57727112241189)) (node (lf 57730333745221) (lf 927851479636181032) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892455) (lf 950356288330924052) (lf 1892455) (lf 1892455)) (node (lf 141304358904033) (lf 1153055654153191432) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 4765048839) (lf 3227955) (lf 7674728321559367811092) (lf 4765048839)) (node (lf 1369155863667154984) (lf 1135020368882270286) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 8781650092016033906830) (lf 9371846809433940754486) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826438324303) (lf 1071979318270083114) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 927828394254614662) (lf 3260771) (lf 140750643003460) (lf 927828394254614662)) (node (lf 31339772715033) (lf 1144019866924613656) (lf 31339772715033) (lf 31339772715033)) (node (lf 1777875) (lf 9298239987019668127816) (lf 1777875) (lf 1777875)) (node (lf 68727329415253) (lf 1062977069569114216) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10551960982613777399830) (lf 112161125400600) (lf 1153051258119880742) (lf 10551960982613777399830)) (node (lf 1153027620231119008) (lf 8855337962174994251806) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 141302345375905) (lf 140752454746120) (lf 141302345375905) (lf 141302345375905)) (node (lf 17114816747) (lf 8707610875103090622472) (lf 17114816747) (lf 17114816747))) (node (node (lf 57728185999369) (lf 116561320181844) (lf 936856480001851452) (lf 57728185999369)) (node (lf 128107668906181) (lf 1144030862041055272) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908841) (lf 116009886548010) (lf 1908841) (lf 1908841)) (node (lf 3260675) (lf 7674584201973245181964) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4899151881) (lf 3350935) (lf 828753601639153702) (lf 4899151881)) (node (lf 16308953267) (lf 1144046259834699888) (lf 16308953267) (lf 16308953267)) (node (lf 7583965261) (lf 9298239977124063477814) (lf 7583965261) (lf 7583965261)) (node (lf 1974385) (lf 1062965522348212272) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 3342703) (lf 6789149506826970382372) (lf 1204243)) (node (lf 21206925373) (lf 1144027563506122776) (lf 21206925373) (lf 21206925373)) (node (lf 6510288981) (lf 9298113889528636407886) (lf 6510288981) (lf 6510288981)) (node (lf 2007253) (lf 6124949611188743929864) (lf 2007253) (lf 2007253))) (node (node (lf 303139) (lf 94568603738142) (lf 1153019372953288752) (lf 303139)) (node (lf 117111747322053) (lf 8855446048566051340318) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876131) (lf 950367282910494732) (lf 1876131) (lf 1876131)) (node (lf 141304224719085) (lf 7674647250169005228040) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1925291) (lf 878307492667850806) (lf 8781587032269226901566) (lf 1925291)) (node (lf 99740291179273090748661770) (lf 918839888643194944) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925227) (lf 1004393987374891044) (lf 1925227) (lf 1925227)) (node (lf 3375377) (lf 8707800028486463782924) (lf 3375377) (lf 3375377)))))))
set_option maxRecDepth 524288 in
private def p39525 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x182c961c60d0a614afe95d81eb1e12180c1098faca577025c0f44d4b9076351e490884885530aa496482a91a96060c6a352b18ed63e526a5d2c3257e4ab47d18d4b1f624ac40c392d50096068c2da8fad1f2a3c9425c85a31f0e0cf43b586e70607244c3ee88750605352e9618f25257e4ac47c3828b1efe3e5408082a3067a09b447cc8f910b5351e1108f6885530aa47ca4351820209b2154d2bf1eb60d447ce82a91ed24ac47c3833d054e060411382251f5e3c6c2e3805d035a20e447cc7d5102b21c417f480f8fc22182154d2bf25623e1c1a88f9d067a3d6c1548fb10b7206040c387ef1e121fce02581a28fdf025c17f81e90fd74b3443843519eb606049618f25257e4ac47c383511f5a088c7b487eb005a012c0298f091f46025c2cf8419257602cc7bf87f302020a943ea885b04d91fae1548fb10b724afc366c1870345105e35c8fb2876b09945c543519eb60aa47d88fb30b72060495f92b11f0e1ae43bf864b0bfe18243078faf1ed2171c1178f1b013201740f688490fb220ec0d682a505163dfa154cf5b25863c9495f92b11f0e061c36e8815054e3e741548fab0b5e4ab40d18fa3009612e496986b51f660d4413442aba59a1fca154d2bf25623e1c1538f9d1f2a06042e181c905521d9c3b58fad1f6616d435c864b0bfe183c7b4822f1e360264950883b0fb221240f642a9a57e4ac47c381c90b86165c9618f25101e17b41d892d10dce243c3ea8839257e4ac47c3859725863c940e485c3101e17b41d892d10dce24543f088930bd20aac15482a70dba4b5c1df83b51f450efe1b580530b760e4a1dad2c31e4a0ec496892bf25623e1c0e485970dba352c6a38d4906ca0dc401e83bf076a0df426e88c111861fbc3f588cd116224d426686cd1f5a105c2a88c351f661f0c61846cd91f2236c33f85c30b2e06046a585b50c9a17fc304860f0aee3ebc7b486cd25421e3c33183f9088d4b5e9618f25081e4b5c7d18365007a0df296bd2c31a920dac02985bb072a143c26452d1896a12e47d1891186d6014c2dd8394901f4afc958859725863c9447288e70faa1f6441c880f10e623bc48886e70dc612d425c85751f460dac02985bb072e103c96886291f594b467ca84351e120c1c01a8f870392170c0c082dd0226002c0d54815902a3d6a265c50f099520569618f25257e4ac47c392ad1f460d942d1803d09724b447d585c303924b5c3738767102a20e43ea888f11ca0df42f4840f0cfe188c3278fac902b3e1c0e485c3030206a23f2c7e510294b5e0e485c30302243c3ea883903514b569618154a5a73c247d18d491f5a10fc20c84cd18394b4695f92c3259f16bc0c381a300960552966c91f108d4b0e95f8187009e4b0c7d685b503454b2e41d892110b94b261148f9ca5874b0c963cf09029a3cea961d2c31ed2013c95f92ad015a186c95f81871f4610fc20c81a3257e4ac47c385af1f562e3c0e482211eb54b0e04b92c31f294afe95f8fa30b76083c7d68f95041a3c241008f69033a025c30192c31e4a20347bf828b1f6216747d8876b1e4a00d404b86031a924b1c47ac629016623d43fbc8cb0fed4b1e1b5840f07260e5c962c50d0991203601a836b012e060c08081ef108e1f543f9880d0166045420784b5072d4b0e301818305120a547bf8fb10b3a1dac36781ef2583211c3ea890f0dc54afe1068f0904023da404b820f1f5a180c0c1841900724af60f788470faa4a9295dc03906ca0a241458f251f6212e4059837d25731fd495bc91b11214ac69568fa3256200b40278f2505060a447bf8fb1030a040436784b9256b0454957880ca567025c05952b1a55a3e8c0c381a3051e0a0c14885930b6a3c947bf8fb11f2a3eb408084b9030a1b3c3b586e5121e4abe3ea885b04e14ab60c380530b76068a955c8f12553246c41852a78b4200ec0cd52a58fe602ca951c7dd11ba15da328c50b0ac5193e327857b0ca14a860c1805d03554a7e1b98fa2a53b1ffc94dc931104548ce26e8825123a230a65ed233197a330c2348cca997b11fc2398cbca53347548f4833d240548ce242847908da33a2916d23324594a5e02d85c303553e9e1b2803f06fa0de47d383bb09723c927d3cfb107763e9a919d2310d0248ca94ac19d023a0a7a949c0a90a614a462a3855d0ab61e9c2978456a51f151c256850b09f54a360e281b91ea14a2e2a385130f961592944c5470916100422c52878a92499a1efc3df079e13ea6bece751ce613ea6bdcd7b1afa13ea942d27f0cf94a0e17d83f58eca1d8c2c843ef87ea138c1f7528186d6130c2db8396a4ff184c3088530a4fb233c93dc927117149e649388cea4ef31e43118c7aa4eb0fe420e52738812117a938c54b09f61e5c29844d589b613543c7526f8a920e94200848908b149b63ad926b83e60be2934c547091e499e1d2845ca4cb1d843d552638eb61e12930c401086d497e2a5871f0ec21ebc92ec23f05f1496e7ab8f6d03923dd292cc8231262205a92bc78f24ab20a4929c8d7127149463018624a49f170430386608c8304bc0b946318c6219042c8524d8c66190c2c8524b8d0e1a0c8f552498a7e13fc2998554a48f14d423e8556a48b04b40af52438a6a11f420e52419f5e3eb43428f72a47f14fc24385070ab148f629a853f08fa48ee2838550a473028c2985237830607aa91ac17f032d) (ReplayFast.packedGroup 6 0x3d3c6a48d4d0b4e166c7d18fab05521ad43265337885614c299ac5c30bd94cce02e81aca66307ac0f48571001206b2997c76b06094cb63018628a65708b41108faf264a3da298dc68126354ca61d4802aa64321d4182531586ca12e41bd52d39ee6044c7a792d303723d6c15c818d03a23eac2e881b700d63c6c010817f04f60a141438f251f6200ec2d293211ed2066c0ff882d1062164448f891b0b52211c43a93151f594c860bf809903d24bee42592ef923620c40cd52d3a5f64c847b992fb057206346a48d4d047208d47d78f9d1f2a4bbc3448fab25a63eca993c09926254c8e425891b10620652990cf69264220b448f88472646026478d82451f5e4c963039236a5df4c8419f882f25de097a991c11326263d3a97dd2fb123e20b4990c1131e9e4c7c1438fb0872f16c40898f4f005a00fc01d80371f463c94784836b09860e5a98fc17f0b4a065297dc28525f63e5297fcfaf0b8e181c97f531d9f5a3ebc920931b8c02189297dc1131e9e05fc7b98f250076064c418891b10ea3d6c98b92fb1ed14c660f9864aa62f211c41c81eb03d215c400481aaa5f70bb497d531582263d3c0bf92d51ed20bb47ce8f95067e1dac18052f5a5ea20c2989c17f03d14c2e33f86488fbb025c0898f4f006e05fc41687dd03da15ac0cd47dd905a044c7a780371f3a05fc42587dd10be4c2c7ad819b032615b42d281bb1f623e1c1438f7f055a09ba987c50d09f54c2e41681131e9e00dc7ce930b1f564c3c3928f7ea6230f7c2fe47258ba206240898f4f02fe35246a6819b0b2616842d285a71f5a3ec47d186d706d6164431785fd0e4a0f7c163806f036d4c3e9858fab105a044c7a7803702fe066c2b685a504de3ec4151930d8e6a3e1a985c82d02263d3c01b930982fe166c0cd407180e206da983c051250124661228f1a8fd31fa448c53058d1e097a3a1c74309ca1d2a474c91b11d14c0e304864aa6030c5c17a52ff830620e442381ab25fb00240f652fb8fda3e7297cc18303d11f6641d87d9109207a297bc6071f5d1f4e3e98010a5d74abc7ad52e983020a9413747d78fae0042970c91b10e94afe0808270a56b06040d481ab055a01747ce823b1e354abe0c082a70352069c2e3805d1f5e08fc78d49178b821a242f444cb86d60e5e21a839686070d942d184b906f90aa621485308227044c7d882a91f0e132c181804f1e4a044c7d880531f4612e401682a91f0e0a0c7bf818502024ad2410c91f10b51fb619f82fe8fcb05143eac7ed10410c0e0898fb105523e1c18184cb8d9e132a181c2a91f0e0c0c265c2831efd0c0e1818f25030a09ac08092af09951b96297843a8adf1b9408a87e5122d132e0898fb11f2a132c7d6876b0b3a0c0c79288ed121e1b9425a84b91f460dac2dd8397081e4ba431486031ed1132e1818f2505523e1c0898fb1030e16d40d1820905063da47bf81830d9e040413892bf10be246c425430385520a3c7c342a99f2a044c7d882a91ee60d0c9708303099615bc2d18fa3255a08247b48f090fde3e52265c30302263ec41548f731a923ecc3ea8053009e3e8c79284b925d63eac3588d4905523dcc0898fb10faa013c79280531f4612e49758fab1f2a0d9401683030b6a0d0c26581c11eb617442fe83b106f6224644892f58fba21d417f44cb809e014c26552eb809e014c0ed84cb833a132a969c5d1036e01bc03887390e5213ea3ead2e11e120c0c3ea82091ed2060c7ca82a925d63dca48ac06d09f51f861b5839686072454029836b05523dcc7ca834302263ec47d6876b25a6067c2ce87e1081e0e5c1df84b50a1a4bd41448f7f0d9e0c0c37252f59a9213223f0c2a91ee63e541a181131f623eb43b5859d060e21d443b87dd0fc2244c47986290aea1b8a979c8f30fc24bca974c36b02263ec47ca8fad0ed616741548f73030e35246a686290c5617fc33f868f24823eac2e585910bfa1c441e786db0a5e1d7433e823f08b124561548f731f2a0d0c0898fb11f5a1dac969819f0b3a4b847848fa306ca00e420c92e91e4a0a247bf86cf122a0de41d892f50fc223cc315867f0d1e49047d585cb0bf94bd67d681131f620aa47b98f9506861dac979c877060124560898fb11f2a3eb43b5859d11261f8448a86e2a5e3224c976c8fd12294ba620c803906ca1dac2ce84b9060e0df495b8874a5a74b840898fb1255a1f547d1804f1e4a12e496952e185523dcc7ca834302263ec402587d5040e084c7b48fad03061dac95f87eb06012046312825f25de23ba3eac2a91ee63e541a181131f62061c0d185af0b6a3eac7d6868f03b61dac5cb8b8b17321f2436544cb89962e4a089cf9525d20aa49768209040e4b8478482a91ee60a54148828b1e4a3e1c7bf80350686061408082ff10e221cc43a87d50fb21f7442d885510220d4412f82df02254bbe4908854a5db16e41548f73030e068c14a8291051600b47928f871efe0d0c0c2810105fe21c443a87d50fba216c408835102260a8c16f8f9d062e2e2a974c5b905523dcc0c38f6903064ba40d1829100963e1c7ca8f0925d70d0c3f752e99ed2060c1548f731f2a4afc42382910faa3e1c43892e786860bfa972c7e911ed4b8e48f8838a5c33eb47b9868f25bf3eac3978fb2a5bb103c05952db8d3e3eca96cc7dd10794b5e42888e38aee1fa447152d58c0607aa968c6492593)) (q (ReplayFast.packedGroup 6 0x44c7a780071f3a05fc1128221044e3c6c7ad8faf055a01742e3826f259606b21a6c1131e9e1c941a6859b25bd1c960038f9d03323dfc0898f4f02fe15c41cb8f5b055a1c947d7822704663da478d805d01321f640d6472582263d3c0bf83971eb615c40cc8f7f000e3e7415686071ed2089478d805d035a20ec490885d0aea09ba1cbc221045a4bdc7b4434d800e3e740cc8f7f069a0e5c15682a31eb63e1c1168faf0b821cd47d5439782263d3c0bf83971f5e089c11682331ed23d6c78d85c300ba02647d581f11096246c41e81a703764c321cbc57303323dfc0898f4f02fe171c7ad822104563da478d809903e2212c48d885f04dd0d361cb8fad02263d3c3928921105e212442e834d1ed206647bf80071f3a08847ad82ad02263d3c44ac17f04da00140cd47259f661c943978faa8e4b20ec1cb8fad02263d3c44a8f870e4a00ec1498f24912b044c7a7817f1a9207547b4932325a90e5e1cb872583323dfc0898f4f000e3e740bf819b105a247c41c884703d64cac7b48f5b044a0ab49998f1a83234bf40d640078322001c7b441918e4a044c7a78223046a3dcc0dc8f5a800f1c940898f4f02fe001c48d884b267a3dcc0dc8f5b0486090499f40078e4a06647bf81131e9e05fc41888dd032223dc11482311eb63ebc0dd86070b8e3e1c0038fb1123222547d6400782fe1b3c003819a9233044c7a7817f248123de0c8885f10621c940898f4f02fe3dcc0e681b91f0e3d6c12182411f5e3c6c99c885110fe23dc48c8fad263a4ac47d8924185264a9c792491983323dfc0898f4f02fe24647d886cf1e13066c00282709233044c7a7817f112b0e5c0cd419190be06647bf81131e9e05fc2b68191257e3c920c8c1131e9e16947d885a11f5a169c7d18725032215ac0bf80512502103c21a8f09012e4af2392c1131e9e05fc3928f5b046a090c1208f691f5e3c6c99c884b123620c497747258e4a3da40898f4f25de4cbc4168f1b123e091c97f4007800e15da392c1991efe08f47d785c7256a225441c41e9809200aa0ccc1131e9e1c947b981e91ed24cc4416891f107206647c392e11f3a073497581e91ed208e40898f4f0e4a3dcc0f48f691f2a4cc4417892110aa06647c392e11f3a0d040e6825f0cfe20c448d887506021d9c7d792410d12183c7d585a9263106a615385c7035107a60cc8f870e4a3dcc0898f4f039a05fc99d9331105a247c423931703d23d6c04c8918a677044c7a7817f1f5e181c0f5884b123620c4998c1991f0e044c7a787251ee6073497752e183323e1c0898f4f0e4a3dcc0e6817f05da3da4977882d123e211c99d81991f0e044c7a787251ee607347b492ef105a247c0bf8243262e3d6a392c72504463da497081131e9e08a411793311eb54b8639281991f0e044c7a781bb04523d6a3eed2e110611c963ee8724a683145427d47259f3a1c940cc8f8704e63e5419e8beb17160b7c5594fa78c1610b244ac91f105a4bba3eecf3b06b23eca392c1991f0e044c7a7817f0e4a3e9c7b4472583323e1c0898f4f0e4a22547ad472583323e1c0898f4f1f2a05fc11582291e363e7404c833d03d2212c423891b123e20c443887dd0e4a0c04784803b04223c947d6876b051a3ec299fcfaf1e364ce630381eca5df044c7a7817f25dd22560dd8895045e4cc678d932f80ba05fc99781ab0ad215c40ca81ef03d94cbe0bf88391076247c490882d109206542b581ec912b044c7a781bb02fe3e741538895123e20b4977c195263e064c2d08fb1072e3eb2969c06909f54a4627184e5252121de47e8876a55f1d543c041ed813207b2392c1991f0e044c7a7817f0336064c2cd81bb1f561c947ad4fa7840a080c7d68f090b4200dc0cd882d123e20e46a441a982fe06ec0d44d4982263d3c11082231eb63e740dd92ae912b20e442393308d4715c40d6419982263d3c99c81991f5a044c7a782871f6216940bf819b1062246c43a932f1f290d360bf92d483df4b34416419983324b4c0898f4f02fe182c179875b1ed20a141438f251f6200ec2d2819b105a20d448f88cb108e22549928faf0d460d341088f0903de07a21a6c1131e9e3ec42d2864b0c9e16cc2d4840f1f463e9c7d54199a5a6044c7a78d491a9a066420782a9085a3e8c78485a7007e07bc1a64417919622521a6c1131e9e05fc05992ef0fe907be04b80951ed2089478d4199a5a60664102821105f23da4784933d02263d3c01b817f1096246c4188287069906660f7860f25a6044c7a7817f0442089c1128f5b1f5e3c6c2e3805d082e19342c985b30b523e8c7d5803f037e06640d592fba5c620b20f7c1ef005a3da496982f925f620b448f8847267b044c7a7817f04624cee97b81eaa5f7044c7a7817f25f63eac961c735069b3ec42d2819a83df4b0c0498f6925a6044c7a7817f069a193c35a86a31f563ebc30381ef1096246c41892fb267300ec1428f24a5f7044c9848f4e8c5b05fc0cd434da5a63da496192fb1e1218b496982f9069a09a297dcd491a9a48e2961cf692586030478452c382263d3c969817f006e025c961864f0d6a1a8c7d58faf0b364bea961c1131e9e00dc7ca92d31a9235343b3862d26724b0c326533982263d3c0bf859303364c86418891b264118b604b81131e9e00dc0bf86a30c6e18b47d7933925f7181c97d81ee885b10b429853398226) (q (ReplayFast.packedGroup 6 0x4af494047d98fb224ba489d3690e7615345c582d901222e6c46e8a9b065a05bc09a8b89061a4d949b590d5219e1d3c3a983450b2e0c1437188751236244a9b6c2e717114dae0488b9b1102222449888d7125e2354940851926a54da65c5935f81222e6c196935ea6cf0ccc5c453658a0e02445cd812b26c74a04497893126c3205c9778140a6bf15340b790d7026a0c345c440918122216c5c54f099e12208a9aec75f0eba16429adc4b10eba1b6a9acc54b0ec20cc43d75357895a13229aac37f09894d4e29f85550a0e2a6a84fd0b30686427a9a8c07502894d3e25684c4a69b235c46a534b85ce1d1299fc5030281496692c814081234cfc589833b0e26152c46e80910f621ee43dd8b99172e09a45ca853704ba14fc243855711aa236446b888d1112242440483310ec21ebc32986990d2e177c3118b8f26961d1c16c834b0ed63a148d782f70a620a142138154a697139c28a8a9b171a01fc07d80c302e5024699f8b130e2602449a3c54b067219bc3d640918e264cfc58993470676152c46e8b9704d242b4744934b0e824d3c27d934d01214d3e2a581690ec21ea29a6c3d3074a46c42398b90a6971454048ca9b171a01fc7bd808f811e004c04853498a1e144c28a8a9b17262e545c6853f0a66120c91d53478a964d2419c87aca67f1d8499f48478bea211a99fca9b024e1514389854b26961ee43dd8b97172a48fc24388cd1262208c457934706124cfc3d7815d0ca619ec291844917214d2e54d81270e26152c3d487a706124d249a38823126222041958b8905ba0d229a4c25d0cde2e5a9a3c545267e058a9a2c0ad02a94d0e3298698a67f152c0668b91065e19ec3d7533d818603ea99dc5df26670b643a4532b8ce619dc2c8532380fe0f1a46ec8dd17361c4c2a58761065e1ebc46e8b9b0ec20cbc4d289a705f2185433b93198dda1bf42c8531784720bd2963c27305e9494e13982f690c3150c4304f099262233218fc54d063e4b1a430c555119a24c4411892f10c1237646e8a9a834701140d148dd9e124c645c5932b134a269c46e82dd17121c5c13986fd064e4c5a46ec6ff172614ec98c8b8b24a62c4c093932b0dba1bf49918b8911ba043413989a50fe54cc619382f691bb140c25488dc8fe705543f98296a6471d3c0938503061e150c991532ba4a62c4c98c8b8b061e1bfc5c9854305b21be41738b9915362e243a78503024e4c8e940892f127224c446b8881102e20a41a4814501ce058a98ec8d511ae222298cc2eb24a62c4c37f8b931ed22e544d289a70df21bf45cc930d17120c5438b8273262f0bdc16781b107e94c4e28a85fb0e913da62a385131ed14c363a7924925c24bfe46692eb926224ba929d25325d605d45c552eba4a64bac0bb8b94a5d71bfc5c99249119a24c449786f917321d3c975928117124bf638b813525eb09cc17382d0a503150c387830d0f1d494e2a686ff17261b749409253173220c45ca891925df04340a852538dfe2e4c94086dd25de153454d816f026a2e2497a8b8b0e1e05c43a786ff172603745c8925306be0d84143822505e9494e2a187cf0f9a2e545cb92490cba2354929878ca5ef233492452f585ba0c3486b873321654bbe3a784a90a860c241948b890e1e1e3c497893102a222dc08684bf0a062a6a975c54306120ca43c7870f17114b862a1870f06221e3a96fc1ff0b214b2e19492c7826a05ba7b4c17b1ed14b0e5c88493172d4afe2838554a57b24bc498888106894ad65cb8b8b061e09a419392b184ba427a940c53b0a662e645ca92798a8e20c2920c5470ac93ec61d283f29eff249c4924f698f9e15927adc8b91e4b249c44e4f098df22e626a4c91d1175246625484ff097e49f492448f7924a249c49948dd897e0504435c8b9124e2062430c15f09b61e3a42ec32f0f51216e3b087130a961ef418d87a89063144c4184849a4f22492423c7130a9617bc2c8875f0cca1e9a41fc27305a120f606680fa8deb1ba437a85909073235c41448318f86159240fc8230fb324c444046a38e9e1dca328c5af03451766205853083d7151c3284197807e065a0cdc50d098d06462ed85d909f501c63b0871f0f51002e0c485db00e1001e0c88f7303323dfc0898f4f02fe002c7ad819b1f560744977882d123e211c42d800704e20034080931310723c92003c1911ee6044c7a7819b1f560744977882f12422154416891f108e002c7ad80071f3a05fc2ba81eb1ed208e47d7868904be0cfc7ca419b8fb21a8c7c3881f1e4a20c40cd48399ed208dc78d80e3258d066e0cc8f7f02263d3c0bf883d04e200140cd85a5107120f60cc8f7f0d9e20e61498fb0906306447b980071f3a3e5419f88f8903f1f643518f8702263d3c0bf803b25851f660038f9d03223dcc7ca833f25e91c960fb85908d47001c7ce81911ee63e5419f81991efe044c7a782a3039a4bbc417892110d60b8a1cbc8d7103d002e0c88f7302263d3c0dc81991efe001c7ce82ad02fe4bbc416891f1072216c0d3800b04d90d36410882c832306647bf834d1f621b3c0898f4f0b4a05fc3928f6903223d6c11583971e3602640f8884b123620c442f8f0883231c947b481991efe0d347d886cf02263d3c0038f9d02fe0ab4137886111fa20fc42686a31e3608cc7d786070b8e0642351c09900ba1a8c0f8472583323dfc1a68fb10d9e) (ReplayFast.packedGroup 6 0x4ee603e8144a48b1514188924480e3152c03853b783be3d529dac32726cd4ece254810d097d22fe46b88bea763223440453af8122023c0a38f7a9ec34db44014f539f6e3d4c0df8f60a75b24c445753ab8eb64ea637c8780a74f010c04353a58b9619f29d1c091011e3db40a3c07d01022ad209ec14709a604f29d0d2eb12011ece2a587b2a73f125c21f539da6da22129cdc4ad26c54d562569354a7332364445834a8f671ecc33787aa920b241c482539789ce13e43a253958e2a17bc3a053938a961ec438987a8a58b12b438292c4a71722041a4525ba282077c92d525389224a1a195c32b0ec2494a92fc32b24be4e2a92bc54324ad4e4611c82cca71f0c541728273271b0bd416681fd0fe606bc08c92bd823a00aa091c12325794e2e2a69389826a05ca9c3c4f709ea0b429bec4010a614dee30d8784906314fc29b874f1061208e411892f02be14943c747f38fe60a6c2dc8296a6eb09cc167c2f504420b3616684f9059d495e92b815ea6d70c549b3c75b24a52c4e2a587b716254d8e38284c8a6a710042534071865601c2965c54d25954c760af881f903e0d2297fc7d9068d2e6e25692c4973312a41b984ba90c724c44314b978ce62e52460c931118213725cac7190e3a16425c9d31d06912e3e29292e0971b151c24d85110ac12e2e3a79362911722344454b89926e22ce48388b296271d543d44a9b80fe05124d2c54506224d9a46ec40108ad20c63c792ff0aa917d62a6833102dd02460488b950a2620c446e85f517121c5c3a389a50ca309cc14d8299023a19424d3c54702ee4b2a2fac091172a3da45c58b930bea2c4c9b582dd153517d60488b951ed22e2c5c987cb172e20c40bb826904ba2a6c16e909a81232e4c4188091173617d43e28b990e9e14dc9a988cd126224bc5c78b1325c22e2438b831526ea02445cd8b930bea1f145cc874f11ba14dc9a988cd126224bc5c78b1325c22e2438b8831134a269c3a3937b171a17e42f992dea6f702445cd8b9311ba17d43e28b990a6e4d4c4668931125e1d3c5c78b1325c22e244188a9b024e141c468891d103601fc09f810d04e60a6a9bac4e7107d2e4618a835a971f2e4c2fa87c5173214dc9a988cd126224bc0488b9b0e9e1f345cb817526fa0c7c5c445518a0a12042a845f590622e3c5c487170bea139c193883e8beb2e3c5c487170a9e2e4c418809111ba26944d3874717221f442fa85ef25bf0fd496f4b91906223745c78b890e2e1d1c5c88b8d0be617e44d289a70eb64b7a9a4c4b10a614b7e19382f705f209fc96f4b9197261f045cb883111ba2e3c5c487170e8e2e445898a9b024e141c5c5809117360c3c2a183b109024d242ac8255119a24c4411892f02be058c29280c30eb60c9c3c887850ca616a412885d10bf94d265c987c1172e02445cd883111ba2e3c5c487170e8e177c2a1855911aa235c484869b0c36498a5c8c5df17262a6c5c88b970d7a17ec5c6808f2587120c95ac07f000d2e4654d8b8f171204d42a68b8b01222e6c12e923f090e235446b89090d3219745c8833326e92e3e5c58b8f15353c2603f8f3a972720c446e87430bbe4ad47b48b95258605d45898a9b0a0e049c7848b890e2e1d14287851526922e4c5c6808f11a201fc241891d1f7e227c40d83cb26bf12e409f4f09a56a4b0c0ba8f0916254b0e95a883125862e2418a835ea5874b0c58992b51e133da45ca80911e122e6a961d2b510624dea95ac83111ba2e2c95a8b950a8e144c3a285650e2e05dc5c48a9b16260b7496152b5971623742a7935f25622e6495a8b8902fa237441887170e8a139c194883e971f0b745c7535f906202445cd90bf15360b745c4935f16260c3c86bc32721ad4e1638b8744a7071d3c9704499893215829c0c4d9027d4dfe03f813ea6fb15342a1870f0f1e1e34184865d172203740b8537b86460d7a9bbc54d26ed4d9e3a7936724894de628284830aa54dde18c816ea6eb03740b952bfa57e049c46c815f105722344154f0986223c22418c2eb10614dce1598865923a21929b8c14126df23449b6c91d10354da638a87110b2120c616c8b8b10622c4c9b4936d26d702445cd830f1e122e543e187cb17322e5c12e874f06921f649704f0981222e6c2a18f0925c224bc49c893111ae233441493530a3649129b4cb8b10622c4c16c936d258702445cd830f0a86237409692b117321d3c95a92e1172a24bc49c85470a2624c446b8561110220a41a4816304ba03349615367a4aa4b82418c83117160b640bb8b9515362e3c9b652bd823600aa5c7c09117360c349b5834904ba2e5c95a8b990f822e3a95ac09117361d3c29b928125fe4d4a5c7c091173623743c387810c761d345c7928125fe48f2958c75b0f01244e159832d04d60bda418cb8b05b202445cd891316260c3c95892bd172a151c41887cb17322e5c3a7825d06922204498892f25c24ad45c452bd85b22a6c95e936ca6cb2204444893111ae208c46a815f0a36155295ec09117360c3c9b28f0981222e6c2a185250a3249147849352a56337f417392b1172a144c2b252b195362e2c0488b9b05b223745c493650e9a1d3c3c08b9892272e2c16c8091173615349b48913172a1f2c5cb92bd02de04d45c4830d04d24ac295ec091173615344188b990e9e1f2c5cb830904ba0d244408931125e4a049b350d5861a)))) (q (q (ReplayFast.packedGroup 6 0xe4a22cc54908b10ebe1b683ae88b7152422d44578a92115a22ec54908b9117e2a4845e8f5b152c3d747a78a961e9a3d5c54b0f5505b62a6816c82df15340b741718a9a05c23d4c54b0f511c662a587ac8c8314449f9431f82ea0c7a2b2c75527250f5e38c935a83471534320417382e6151c55980910a26068c3e5849925162e342b08bff02ee2ff4047846109262cac03e85091aba3004093839b07f2033422388af1262226c3ff8817079203ec0ed814483470244603856504d2096c0d18ab3012201f42898547275e15847bd918d07d20b7ca098748834702446038ab304b601f413481a317fa023c2428f2f0abe3dca0d1c7c318120244603825b04d2144c0d193f327cd068e3e18c090f76302c0488c071566096c03e82690aca144c2a389d10abe05dc595881b17d620a4a068c03034611fc2398bff18020e94944840110460e942a392890e2e144c4e889d307e60fb469883df070604c409b80d50055068e38b8f731cee068c39783d707c646bc27d91a1097204dc9d3905683471d1c8d486fd03aa068c88748298122096c559807d230e3db423f847317fe30041d292890802208e0308087017a011c21c481b824e150c12d82df27060c448c3893908fe11cc46b8bff180220a41d292890186058a2b2cc070a26151c559809104d201f412d881b0aca4ebc2b08f7b02ee123c5958c01019a40bc0308087002a037a40dc091180e096c559807d04d21cec40d8bfd011e4f3240dc091180e2acc03e82e70f76302c3e18c090e9e150c16c851315662fac095870f281a300c2818145102e24c449788230f1a2cac0bb93f0901314542fd87468e9704340a74173a77205ca264c75f0eba19a442393190e8505ce559809100fa3014283853f0e960b7c5f588d5281a300c2999249119a233c46888d91262249c48e888d1172227c40d880909922ff4047848311ba22eca088d5f1f660dcc5958bff026a1234600839b0792076c0e480fb275e3d8c061822902e5132655982df17d61c5c28a85fb09921d2246ec92f0f72302c3e08c090e9e1c5c04889250dba4d4c3a384e111ba076c0ea8f4f0d6e1b0c7bb876b1edd3d3e0898f4ea6a7177c35e8d4d11b92496254940f097d155605680fc8993301455985070a7e1f0460485370aaa23644468809119e249c49288b90f72302c3a782df17d61c5c28a85fb09921d1c60186dd095212ec3b7837126a64dec2308471278a0faa9bdcab305be2fac03e80fd01ee076c061937b16564e7e09a8333271315340b9537b82b203340be8c01092243829a9c61b06e202b420c939f17fd235655980910e960b7c5f5871700fa30146038269247e096c24388d511b2235c4468909101203ec9a9851526f61d247bd83e923614d4e6028ab3180e48fc46c888d1012234448e889f11aa235c48484870122096c134807d011e3dcc69993d526a612929bdcc05180e121c38b89d113a614549c487d10df21d1c2ef85f30bf21a6c9ef937aa713030c2a593a316560cdc9c453a38a96030c0668c01066a0e9433d845f0a5e1eba3a5cab3012201f460285070a7e4e8ca0a8f91011e14542fd87490e961c5c5f5812b27f60514601881b0dee247460488d10a6e1552a0acc0527462acc048807d0a0e14fc3e087b91812302c29b855511a2247440d8145024a136c095883117d61c5c184883ea7472acc048807d0a0e301c134923f04b6121c4688e6d2746461c7b68e6b123a14541ea881b028a049409584fb28271c5c5f554118122020c093813f281f04344e887f2a81b143c264540b8a2a1be43a287430f021c542fc93de899312b409084c890471c3c1888822a80f0dcc1e353b9980a4ee4a038ab2a81311ec3119220a80f14fc2838c090a6e15541738beb02560b64468891d10360514a02c07d0121500e0ae8523088d132637f84c8a80304ac91dc5070a7e05149b7923aa7f7141c3f29248a7734fec9dc53ff880210ea9fdc50f18062acc04893fb17fa020c16c850705ce2fac924812b0fcb1f9446c53fd8bf61d029fdc51527732acc04882d90a0e0b9c9b18beb180604ac92488d1123a206c9dc53958f821be49ca87810c6e4f7a9fcc041010d1fce13987f2a6c712b409093628c6f18dc3818786a7ef15241d284fa90bb152c389885ca7eb0f5c27d53f38a8e12542b153f18a8e1974600848f0ac522ae46b88aa917f22fc49648bb8a0212a444f88bb079612ec2ef86dd0e8512662a38498a7df0e6c93a83c71e4b3c9445253ed8b5e17f29f5c7130f724fa246ec50107920f2c1cc84d707360dcc3c68c0117fe194c24688dca7d3152c42ec76110b94f9e5ff864f0c46429a9f2c53f0aa94f8e2a2812702bd1f663ec8348a7c322041a353df8eb21d5c2c853dd923a227a9edd36f02794f662848144a7af24c42a1892f0f1d217e48d885e8f171e2c34c534b8e2e1be49a553d5980e096c243854f17fa129428280810bca0f2407d86990732030c329845e90c3218426984d124ad4f4e0568420a7a34eb444d53cf81f2076407b52678a9a037493344bd895212f2262c4c526aa0e1432653cd8bca3dd29e5c0811ef54c762a2931ca793240434c53c78c122e529e2c3a518014e6e287939aa7871c4c61e53c185b609641a453bf8e261d123f1c01111961f8a3d9c75b0f654afe2a292bea77b049c0a053bb8372426a3d9c32f0f65) (q (ReplayFast.packedGroup 6 0x530a8c5c53b23160242a61c175165146960ba8b3aa317121c12d807d1cda461c735918b1eda48ec1ea8723024a13ea8c2d24911b24ec4468936d090e05cca5882eb234a4612a60c1ff05f152fe06680f6a97b033461754bb819a05728d2c6dd06b219fc048825b05be01f407d817501862ca409380cd027e2fc408684b924de0a7c3278bef255a188c8d25185a49223449b6848706b2024412d807d230e3db409e83dd09724612a5cc74f296952de190935d0f5152d67bf927b0a7612ec25f87730ede00f417f86230c4221d495b83789f4f100c21c8fa7086d52ce18e835ca96352c455d8507186152c628184ff157952bea0293faa95b01f448e54ab912e20daa54cabb186a2fcc618807d0a6e2472a53d1a709724162a52c5b30725528e494876ea94303349e2549f89764d4c21148ab915624e2a4ec12d27061c3c26e8934a8d751ac0ae549b875a036c9445499834e4512a4bd2a310e952562db838ea9274d349f25491819a404aa47c7610f59523627a83f2a9170e9422b54898a421082a43c7110db552160268390a90716dc1ca4df187362aca6edcdd71bb606fc6f85481872a16cc21d547fa712035e06880d7005550fe1cd943ea4c31234930547d8f7251ee3898748a8f31ec43aa94778e261e9aa3ac70f25a94d0e06180e72686117aa39c5bb0fc151c69a280f6a8df438484181bf20e151b645988d2a8d71364223546988ca2acaa33c61b28b9519632e94638896112426c94618a460572a2fc3a5094551762ef869b04b60242339c6770ce61bd2a2dc4f508bd516625d88bf917e1dba3a5c0ad0e95515e09380cd027e50469b69410a8ab03640b653e789224f9aa29c49b28a314442b1544f87360334a27941097fb2ff425f544fa7ba0f229c0c3cb079212e49c0544d884214843b747df90ee1f7aa25c12102a9512626c8144a88f14bc21e544581864e22a21c06101115106093943f819a2372a1ec33928771d843d45439926a04ac26e5437896a0dcc9dc9212a86b1ea43d383090ca6058c22494339166209aa18c74f0f1950be27a8748a85b148c20e542b90d604f2a14c4030b21509e38d82770db55096290878ca84714943c75421a4720302a0fc817248b4a6c9758b8f971e4912a0ec50b26c5506e2858560a83322a44735417a4aa1e3aa0ac0430111504e3ea893a9eb70f2c7ad84ba84eb04c413a53cd816e4f32a08c82511622372a07c6210edd500e188939325c1500626c83c6a7e70104060801b01114fc630d869688ab49fc22a840ca7cf0e9422c53d58a1a4d8a9e6c40508714f161cd8446a773011c1c853af8b62192a9d1c4030a61238609b88e0a72724e441c8162a6f7144c3e58560a6f3144c3e18560a6cb492493ed27d09754d6e466929b02b94d561b984bd08364d4e45288bca67312f493d88cf0aa53c961e28f2508354c6e097802aa5ab1d3c3c752bb8c461a5a953c5070ab14a5e273816c93a327441f8528d8bbe1d1a13ac275021549ce2db8392a4cb100422b52478a26158a7a7c3f9088d357629184469817166c91a4c098aa649f425f4c07825e042a602c4cd077e0a7a601c7e3113130060cc811305312ffe2d6839297fb21ac09f4beb828a4db4468855896574a6c466855895670fe422249d384e60b324e8c4f50e8d24c60288392925f109429849258cba11121cfc095073e2492493c5ad071d24963ed87f492431c5c3a3491f874a0faa48ec2df2801246e36e876e9233010c02384c6921b04dc483c06709f523fe1c5934e91fb188c34d48ef8dba23ae30d876e91c304c401548df883611149d688a291bb1504a0144c5895a131246dc53f248d235e29f93648fdf060c3f748478f72211a46ac5331231232e29f9378832f169c0cb48c98b2a4c6a0f6c18103d9231e0e1928c86a306141a848c583964a5a461c183257522ee0c192d48a8b05fc95341618a8a05820d3c181034d156629f855884df06141374271830a09c2136c18504d906ae0c081aa835b06040d641f1830607c21bcc36506f10dee1b2837a86fb0d941be419582fe0652223c541088d12fe25484be897712a425d45578a7e155a3c7c5430f1d05962a2816482bb15140ae41638a8a058a3c8c5430f211e362a1878c8f2b150c3ca444d8a821132225c541089511162a0844488931504224419382fe064a3f3c8d70fcd201e46b88068fb7246c3ed486d923621b23ebc9210fad21ce4908872905f248441748a9924223ba452c90711512016483880489bb247426e4103923a040a422c91d10891b4649386d09017249c405487f924e22921d1c87f074522e643f88fe915f21fc475489790fe225a3fec8cb0ff91fc646587f090df23f4437481391fa204a450c91f11411f4e48f87d28ff7247c3fd46d1921a1b422bbc8df0aed228646d8576913323842bb45279192149a405c8c70a4d137646184dc8fcf231426e43ff91420ffa1d1c8990745040e405810280231f9c00847df8fbe00423edc7db0021154629f8550913f04b40afc54502bd223628385538a7e154a414c50d26a91e4e2a18792833712b40cd4303807a0c0a411c1832671206e2a592648f5f1524939438f86d60e3a1cac36b07291b6e25886da821712cc08541b7831206da2b3c5470acd158e2a385628ac3151c2b044cd895a1332263c4ad098d10361b7840c87230dac1c8439386d6) (ReplayFast.packedGroup 6 0x4e222aac17302ea0b3ca58855515762a1492488cd25364bac42d8ac3171e1d46558894f12964e3a368c27d005519460d7802a8aab05cc0ba8b130aaa19444ee8b33182248fc093807f0d4723449b6813f021a1a8a328c17302ea14cc92488cf11a2236493d93dd26da4ec4243865112f625fc59682e90e2e01fc75284bf09760444087837301220e7e03f85e504b646141e480fb073e03f2351c2e90fe5194638b817305d24924467927b11a24db424388d927624f747bf85330ea205cc38b82e9024e121c92488d9276223449b693dd119e3dfc93d85330542194403f93fb027e3a94086811109760dcc43c82ff0d4627bc3f9465182e61c5c17489d5182e52e436e86508aab05cc0ba8487247e233494d92eb125214cc2aa94d48aef12a47bf927b09761dcc3688375292e0bfa2aac12702e648fc46684870a66278425488d9276223449b693dd119e3dfc93d887f25d64eb494d853f13ea1c24460836710162fe44e58bfb17da1d3c03f943f073a1e349fd813f17e21954088810f0aee533425d876f17de0dc430d86850802155421e45778dbe1b849c085770bca21bc17149f5824e14cc91f88d9276223449b693dd119e3dfc93d887f119a4bac94d84870ea22e3c5fc89cb139a2fb43a7807f27f604fc7528111021e53343b982ff10f321d443c886d0fee30ba3a8c1271832310c4fc89f500fe04fc0868111021e3a9425d837528e2055406280c9015a1f8c07e887905fe1ddc3b9861d0d1e1d441e4839d11313a9636e928d270130be8c282e29627216c0b949e185b253124a6c2e5107d0b3e28a82ce907f139c2728315107d0ffe5c78c42869f121ca6942cf859e05cc1a783ff13c6279c3e2940a90cf219c43288390f6f24d45c743ff82e60b3c1ff834f02e61edc5618abb249205d454288cd25d64a6c5c7936b15611ede0b986f9247e234c48284870f6d24a661b8bf3171e2cca405c53329a51ede3e2874328ce1e1a1ffc34f0f6e279c4f183fe8f6f1edc4ef89dd07fd1ede3aa87b70f06186c92488d3120a121c40543ff86360ffc3aa87b70f0616c458993c70f55202ea2e947a87ff1edc957434f869e0d5c958875b050e0bda190c5b1063b18242c842cf82e60bac18e8c31090e0c8413983ff062a0b3a1ffc27313ba277c1a9938c864352a4048431d82e652c4175831d158230ec2439249119e49ec29989ef064212fc08687f329a62fe2190cc3b249205d459c86dd06420ffc5fc42cf859e0d721ffc6dd13de3a9a190c8cd25d64a6c5c78c430f7a4efa18ec53b095205cca5882eb07620c744a68abd02ea14fc9248487150a233c46c927b276224a455889e1185e52d425d84bf007a04348c58f7f06421c7c1ae87a904aa1d340aa876f101602b431186210c3a03e41bc80c5019a4adc1ff49e1876205cc0ba8a8512522ac492488cf13c23a948c5d4b915853a963de81729853226420b837893c3252c8c5492982e6225e98687f990b62b0a18ec17329620bac752889702ea2cd49e18929063a0d74a0287f908c211fc2398c1f18520e9493788bd880208cc22b47f98a76049c5fe810f0222095445e84bb13c6279c1d881730e2e1d242f985f9296e30f44f087f92972240a4f2c76105ed24a60b98175166a4f0c1ac8173076219fc3de8c3d13c2024412d807d1252118423f8473183e30a41d2926f0802115c06180f5015a10e421d8381260524a6093853b00fa2ff4088810f12512786a5c8800925301f412d89e513c219fc07d80c3018a033406487db18521fd443a926f230a193c31182ff232922f64f289e1116e22f46a4929b100a229449494cb01f54f0e4f1918b8dba3a9e38b86518ca21d1a44bcea50a7605cca5882eb2492121c46788d911a649ec9d88905112e3a9c25d84bf007a1fe61d887170e921fe4a2e4ea785d630be36e9384912f3a940b994b105d630bc0b983592492234c48288d92762233c7bf927b090e14ec1d887bd1d4e469425d84bf0e9e00f43b787f98c4618841bc88970ff202448c2c25b00fa03ec07e8095016530be0b983591d4a52c41758c2e9f4f0334a308448985f049c92488d3120a23649d888cf1efe49ec43f88cd2536121c29d83b102e61ef475384bb097e52e41b2803d021e27d4a668c25231604ec048825b01f6030c066926f185d3a9e38b86dd0e8e0244a2e825b00fa1dac7b783e923253a960b994b105d64614a648bf502e605d459a94d713c6279c1d894d90e921d142f98091263201f416f8f911d4e3a949e183e907c611fc7d38c1ea7874754a6b812b280a4f0aa6cc713187a4e0ca5c8932a7870ec47c8814507d220643a494b92785535e09586dd0e8a1c4c0488c3d00fa0b7c9c19413a8260512a6ad4c329a7533ca6254c9a30a05cca5882eb2492234c48288cf090e14ec1d88173299252e4a6294cf29a3216c5fd54cf85be0242a64c6dd0e865174048876b00fa47a41f48f98a30b14ec0b9835906a646145fa817502562cd4a6487bd1879532ea6680c3019a307c9378c28a99319fc3a7938306222694a0189330a46030c066887f185249bc3278c1f08fe188c21080e323394616a589249119e4614a6483b129960242a66c6230eee1dbc292852102ba108417f809501921f7aa65c17305be1ef4a5c8bfaa993121c0b9853b298b531404854c782ba52d629294b4a98b01f491d891d024e))) (q (ReplayFast.packedGroup 6 0x37d46f2954929ee19fc3478df31bfa1cbc3c292af0fa153de6f28deb1bce0d0c301825f29ee214aaa4c5292a8f0a0c17d5545806e064a890c1ef03e13d367a68e9b1cda074470442b7825a0c4443382b69e9b3d3473e81d51c0d3d360e681db1c290ac615881d503a63e7a158d12103be3d32157c2b109b60abaaa1c1d103ae3db2046c5150119550614c84c3052d54fe0199234aa7b00dc91a553b87ba0efa2b4c5690ae2189aa9cc0dd273d54de3048648aa6b143c37b934e81a7034c05555338732194c22f553187c616b4023839493a314544e854bf88d252faa4fc501293d11ae282846b0aa553ce28294f2aa5f14142ac552d817e0552a95c46f0cba54a43c684d109ae154ca368444aa5324dc49c88b3269a11142678552a5d31b3c9745527808e16b41f18392aa4b183c2da82090c99548e87990a90d1e43b2a90d521222e440c0e38f50aa4354840dd81d31eb954867c481bd228d547e48288d2aa3b062ca8dc18d05e9542e2d985b70f0d3d5e7ab81d1038a07747a34f57aa16075c0df8f56aa17542c7a455199e7a42140de9072aa2f06fc0ca55158866128aa89c5b50d99543ea878300aa2306240db80212499543e43a92a90c59302627f8c08aa1b4ec446c550b839643f2a84c50b24812bce23e848715e5541e0ba8152aa0b112428b8552aa0705d41b055018a6a154aa7fc53508f6154a06cc0d901a600aaa7ec0e7203553ee0278053098d225e44b93e4a9f32e542c886770f4d53de9669236a9eb4dc446754f38a6e154aa78c67b103553be290844491570fe432e842111561e32a76c409005553ae27b9388a9d3183420654e78a1a0fcaa72c049009a131aa71cb950e31253623f894c972f4d743d5c7a9172e1eaaa70c50727c9537e91a94dd8bd6536e4578836a9b3166c91a94d7a5f606aaa6ac23f2711534e3878830a99b1c3c15954cb82ea05429bbd4ab06f104be0979376a99304bc0b754c588a6128aa61c3f9089152e631e8782a96f07cc17a54b58a5e1eaaa59c65d0f254c6e099931a924b11dc1fc839b124952c606e8170a9531034298480b90160592a4fc53906e6527a92cc12d24b2227aa05c39b281551ee3af87ac8feb4aa43fa5467820a04e2a30c63d042d5176093925927c5515e02887e0a81701fca2b53c78a324f929e1c3e507a613ea2e7c5cf0b9a13ea9b9d37308b14efe29984bea71b13fc281850115cd4dce1238456a6e321fc21047dd891210e2183c1950fba0c1a9b5d37124794d960958140a6ab0dcc25e531381324be2981c4930acd4abe18b926aa4c307cc17d51a58a2249028c5c70f26e624d28c2cfc11e1a03b48064ea7890e155a08fc387023e066a752d2cd03e118ee31d926091fb0ba438b88fc985f14542fd83ea89931c4c3d484c90e3127e600a808893eb14049aa49e180fa03ea4eac0a5005525fe329840112f7037422f494d8c46108241fc71705d220fc139874705360a6402785af0d990b3e0b9817b059d202ea19844a859f05cc1a782ce8f931f2437c835d10161e1a494d249112f4914466486f80ca4fe2405c6b50e8519be18b82f68aef011c3f045558cde1c621dac66f10350b3e0b98175059e0ed455d8abd15822afc54287cd10b62b0c9868577156114fe04080fa876b05cc0ba94b1059e2c4c1da853f05d215544058b368aab0b3ca588b13076a14fc0b985550fe630ca2aac173059e52c458983b50a7e155461c87f302e51556174855510171f3413294b28fe71f342bbc2e90aed1a8e46c93b101f51556299812713d2305403f86a3119514fe0b981750a7e21bc0b9880b02e605d429985550fe61f3424189e10aee05ca1dac173059e225c1da48fd8f9a4c4a44bc71705d2145444b8749262617e42f989e913d64b7a44bc7cd13d227ac9c743b5962605cc0ba94b1059e0ed459a8b392986469459b870f10621f34184826510f30bac1ae43b5962652c41da886f986a30c45f98c370e1e0c4441843b5962605cca5882cf076a202e61c87518f9a0bac2bbc2650aed0ed628a82cf02e614cc2aa87cd0bf60ed423082eb26261d0c27a86dd07d60dc49b243b58bf605cc3e685330a2a27841ff93130e86233c46c84f50dba49ec7bf93b109760dc41f883eb00ea124424b83b517f22fec5f88bef0e9e03343b7841901ed0ed60b9891d076a15de18b835c8aab310461f930d17ed14fe59a8b3329862cb4299848300fe247404843ff8a66154a1cfc66d08ad0b3e0b9817b02e60b3c1a7c7c527550b3e1a7817329622af461d82cf182605d459a839f17ea278c4f3938e873f049c03f817310b630f49c1893526da533c0a2434f82e605d41a78abb15822a1444b8750873b177c34c434f82e615544a6817302ea0d3c91f88cd25364bac42d8928869f05cc0ba82cf0a7e52c425485332492233446788d125d63dfc9ee936d10b6121c3f9807f069e2ce44bd897f29864694095874f0e1e4fec46088310f1a0e7415186550aee1b7c370938111421a0443882ff0ee90d3e92488cd25364bac0b9885b073e0c5c1a7439f87fe2fe21a7c17329620b3c2aa885b02ea1fcc03f924911a24db4093813f021e0444243853313c2234c48288d927624f741a789cb139a202c1ae82550122179447e839e901705cc16783590e7202442f2825b011e3dd21a7c533069d1fce5968bed182e4c3460c477389f2) (q (ReplayFast.packedGroup 6 0x21646928d9b1a82039c6d788c51b39350607982471a8219fc350825f1d7a0cfc7574d418a9a152404f80df00ae18242a585470cfa16fc0d58d431c5d349671b805b035615c491b48598a92153442c8d2501ce36ca692c5490a9618242eb867d0d42039c0798dac9a43397c6cd8e57118a38841228da0805b00141ab8255060237cc0f98217042a00b472f8d5310ae36cc9978e3700823494771859b032a34844164d2580ca022c1f480eb1dad215e2a4854d2aa500b62a4854d1b3600b472b8d4f10ae554c6d748579b364cbc718885710a634869669326805b166c0ca882d105e4b3442a802d1a5e350469293271a4134962a38d250cfe1a4c0038d4388665312692c25f067e091c6a1402d8b36065441788550a92153442b8d4d2aa6166c0ca882f10aa00b4692825e9a9b15242a384330d42128a692c6931ca636b49978e2e90af18242a4854b048a175c33e867f0d4200b412f449d893a08e46b4449d8b8606ac02e823f1ac10bb633f85490a96185411c867d047e16fc2e582ed0d1e36c46b38e3485db38c46b38dae800b07cc002402d8676151c2a6802d01d605f46cc402d8a8e15340be8dee800b0c041ab82ed04aa37cc10b8005105a20d497192cd082e00b424e88570a9215346a680e701e636b404f80df00ae01ac3f68e2e9a3f181c0f8485780ea1524277854709c20fb41f884330d66128a24ecd51007e169c24e83b11ae2215a24ecd2506f2355c345849d0866347a6abcd250a92151c6a68d1f08da120c680863f19cd35362a485470866127a68fc5490a9a347a692c5490a8e1534207849f1a3e15242a3847d08d211e4664449d8a92151c2a6867f0d16127468fce531a9a181c41181f11b5a024ca7b48579aa20ec41bc840f264a34bc72b83e91ca611f4aac402d800a013421a85b309960e4c1d8802d1ae2215a002c193000a065242bc5b3009a10d41c988570c0e132c4168833259a204c0f880031a4a048468f402d876235c442b8607006600b40f7819290af395c6ab88569ae3166c34485c129ba0652016c3b10066064c4198837102622bc016859b1ac71a242e085ea805b00b472b8d5787b603cc729402d896a00b407981211b9a0f6c6e44d51a64a393a692c04d086a132c1c984b5005a215e69783e31cad00b60f8800d022900162d2859b0b4e15b42b58593005a000c00280330076215c0f8884b10be34946e28ecd051a09c47474d25886a0e4c68f93071dce549c6ab4d1f9a4a0f8c6e648579c9e36f473184350986515a176c35704aa0c046f9821f042a0bb433f8d5110ae4aa40c98d1f032935462a3854d04be0cec0be8d6485db35e427784f109e613846b181951aa220d4417841710aa35c419f82ed1af535c62a4854704be1a2c6c284a5094610bc1d8840f1b0200fc1bc4d638b3616946c48d910e5e365268fc5a51b22166c6c485a71b0200cc01d8d1f1c16358a6a8c195106620dc97688af1b2a35cc6a88d9105321b3c6b687670dc535b62a5854705d61f426a8c72f122e36221abc4ef09e213cc2708dc11aa20d5c10182231af50d5e1808d5106ae20b49668dc11ada37d46b8932f1b4636a41198ec09b4708c41178db29ae3368c6b84df59c9608c472f4da3813207c43018eed042237d26b6c357105a4b349718d6d0c0e208c0f880090fda35c66b8822f045236726b8cda9045638a26a8cdc1060237cc6b88e711c2e085c7208d51105a4b8c9668e191d06090c1238e23265e368a70cc607104607c46d1800904821fb47114e179b8239c46b8830104163a042d08195105a4b8c11d8235047a368c7118e831c1b01743f64dd180ca00aa6e0c529061249aa6a8c17f09de13c427984e1032e064c98f8d7d00763a1c21a93071b810d5e0bf819703260654019803b0b3616942d083571aa208446c08d1f1ac6382c6c84d519aa237447788ec91c17130ca984e03a59a4c926b6c26304c215242a38d6d0422396c2d08601032a20dc9728e030c52189420786830946394a701c54b0a8e1d9c3e88e669acf01740d543579dc208446c443019be614a46b381f306ae0c0470c8e031c0e08c417c4e039b36095410b4d9b8b9615242a586090d3a19f2180c30104c2366c70695691bb1366e32985490a9a0c246cd43018a520c0417c4d9b849e092c42cc09f00d6037a180ce0310b20c0470348598452366c2e38dfe8603380c3039237259a214c42688771c16152c2a3885904be0c0433f87670fa2387242cc3431c121cec70e47ed8b8e06aa1abcdf303e6380c6b395611c2e0844ab280bf1bb205343f683571c391fb619d8e071c160a7c2d895691c1a0d743f6877f10e221dc9668859264a097c70c956b8cfe54daab4c3531c39559e31a8590aacb37cc2a3854d2ac705f46ec55619c2a186c7018529042e0be41188d9b0b8238626cdc229046208bc6ff8e191b364a846a58822aabf0ec424f555d80ba170c0d5555b88e211f45e455598a92151c5e984691799555e1478154aaab0a2417d5553813e53daaa7c5570ab2145caa75551919a0ffaaa5c5292a95553e2678446aa9b1d243a285ef26310ffe27f83feaa9709cc17d4df38a524abc6f98ebf8a8e15340be4df59bea3afa6d0c0e71b4155264578842a9ef018406f4eed89de13c427984e11ae236341188d7a9beb3bb41218e349be714a42a585471aca081c109820d1bc2) (ReplayFast.packedGroup 6 0x487c83084b92415465e8cb90c6a57f240448192eb10fe1e3c95dc519291148662919370a32f47d42af91e4a3230c9c4e9515b8a16397a898c41923414416a5e8b3aa13f0cbc3b0926a9f6f02ec7abc11d02ad3d4e05a81529e9b0db425784fa8047008c25994a89deb37040db4ef1881202aa776c18d03120b4a775d191232e12e482a4ee787e60fb4771c5ad0fc13b5e06a87ae84b309640484989930a26240154ecd933e26840154ec9865a05c20f4c151023207a40a94ec18a22123c2b14ebf8eb649b417c8ebd83fa030275bc50b1d5f04849ab4ea58a724d52750c133020a00aa6b8c1d11ae13a6e09694029b8306246e04e9983aa550a604c53318111f262cd951689570bac3e441038956040a1d1c367074536f62db8dbc9d271d3c9404e8f80c6519a069c40901a5065e0bf81969d0f13fc29993389d07142c26343d784f60f5a740c65d29de1e4273ec45d08b60eb4a764e718aa2120446989050d3539b6256930e88ab14c4053845491bf0fe446f4e678a9a3892731c36b1cbf04842634e5ba13e0cf419f909a9caf1f1437c87869ca7392c4f94e4f8a1e4d3a725c9d90c4627aa455c46711553906285934e9c7b276c4fd865d13d5386670c8f530396075c8824e378242054271ac5491c5138c690b91a90d0a486270ccfb722b606f489848c79eae38644639103039e3d720afc4db02bd38be03e923a9c530dbc2578e258eb614c2711c7550a9638861b784af0a61387645288d29c333d5c7ba9111037a4502617c36b06da30ba70ac50f098d38265108373144937fe52b8a4706e629aa6fcc7b928ed22fe29d88bf097d377623f92ba923f124448f4dcd83e6085c14582f49b7b130c1ca47778dee4ac2308c5cb0c2216423b8c7710a321dda595cb2b02c5366606681629b2b146429292be9ac32ef458b83111739132e02685b30995349614281508ccf19ac333859090b315242a38edd1dea54546ca40058d7e00140b946bf9a4a37346fe88591bba0cec0028dc91b3236f419d8d251b9a21646fe80051bba37e46e486bf1ac221bc7044dc98d7209a26dec04b1c15357e0c6818b05f50ade38782b69a9f18642c84d2b807e48d2462c1811189349619d8ebf1a4a14a40a882851b920bda694cd2b1bfe38540e58d289a57357c69581bf1a9d357e0de81d71c61355e114822105f1349600280911a4a355c6af8ddd10de360439d8e8a9abf34946ab8ddd0676151c2a69563039e21bc6c0873b1abd36066c08dbc9aaf14a414182f7046a0bea692c0051bf234946fc833b0a8e153439d8d57051e05f40a84e17a9b617a2707c8d70691349671e8e8b0372070c0e28e1d1abe378477546bf8d7e3492704ce091c1e38540dd8e309c1f07240ea8dfe9c13389474d81bf1c11382e2dc86cc9c0f012ca894dc59b8a48d26fcc005012137de2d78df580961b326f9d399249137ae36782709bcf074404847e98fd220da6bdcd7b0c59069e97d81a69bc316bc6ec4ddd9b9a054a6ecc0450d99372611182fa9ac335846e48e089b9b0cec75f4dc99a7a075c74d4dc58fe220d26ccc5290f0a35926bdc82d104209c26b2c4f10a96151c27087d10d7e1d1a002c00504c23afc24e822f1b3200141308ebf093a08c41118de11bee208c002826104c6371469282111d7e083c2a3854b0fa21be442592a91aca37e46ec85a51af5371600282611d7e37f224ec52924d507de0fb81f51b8212740db4daf90e236a696688ba9b0336046a781cf1c2936060e88d809b370a3c0a84d7d8bae06da002c529255e00126b9c3f90e9e54aa699cd731afa381c0e98d329afb07640e68d289ae739b470481cf1a7934be1f4808a800b14a40f982fb000a0a246d448579ae63792002cd9b0a5207cc17d827b031a552c00284f10a96151c2708f4d042a085c6ce85a910ae1744a8881b7002600842c885ff0c5e1f443a286ff09963afc6be8dd90b4e00fc316882d259a48dc72081cf1a5d366e29481f31b5e0bea42bc8571b3537062c281b3005536f67038d3303ae39f26d9c065010d366e6cd8da3049a36c62e881b69b5f0a146d4cebf02a1368e0328061049919460fa86509afb13bc27884f309c2383c6be81cd1d3136860668d989b3b36747368e070376388a6cecd9d1bfe07347124d9d838206e47044d918ba2363603281b69b13180c0f84d85840e05526c0c1dd1a510d36136834d0c5935ee01b862c9af3181c7524d739bba07046f34d6d9ada388c69981bd1c0d35b66b681b9038634a26b6cd2b039e37fa6b4c6010c4d110e221924e9ac335840ef81d31c2935866a781d51a51355e6ab8d611bfe07447184d61838a06e470a4d579c0e39f40df8e229aa7213443b82fe800b14a495780049aa34bec70640059d7e00126a6c52924c100160028d41815a054a42ccdeb1bca0d0c6f3449d804216421abc74f10c10c060da82d285db016c3f6402d813207c2002c3011be60d5c12a8005005a00cc0c9882d105e4b8c966885510b20bb410f8d8d1b3612746c442ed9be60c041ab8005005a00cc0c9882d25c64b34417885510b2082c05082ec9a4b14a42a585470fa21be43c242ed8a9214a42a680e705da037c11f82370476015c75b8e371d82069c15682a7067e3a4c750825f050e19fc3c28d6d1ded0bb62a3854d1b663664176825f1a430cec0be485984aa05fc10b82151a42))))) (q (q (q (ReplayFast.packedGroup 6 0x15642ab85070a6e2c0a6aed3ad253603340b1816109b23572b45c12702c559ce283960e90f31f3443c55d3815a574a96fc3272ce64b7a95dc47b2575581625c91a08bef17dcb454ebf865e3afaadcc04b2c09398e2728e632b715a369358172ad1717c42c85689815a52fab43c647043934469248559090e3442998c27326615a16241848719195a0e21e843f08021292b40c1af232153b60c694ecab0f0634ac3567f8802116ab3ec4870ab1212642487749127204c449561d8802587422f561f9abe587ab3dc25d17ed59e6243847118d957a623895e8acef05640be5553a8060d226c2cd852aa54af60fe92bca6fb15249be4e0b84e605546c28297053602f47054beb890601fc5f55465819a5192ab1c0d52ac559d63298696ace706c4128566bacd63e9e2388fa690e721cc41d5671819a518ab37c10d2a5a0b3a99bc4ad2896048499b84ccacdb046413a53f188021224b33843b0ca64fc2b35c4d908953016602813eacd302fc322821f0b7610f2b33c4010912522ab32c07f01f5598e3d387a90ca60c24a8281610a36148c2a9946d08914d262c883f52691598628d8552a8d70fe4066946aacbf05747d3851b275a23344465505904e4a6c45988cd2a090e7e200848d073d3eae7d59127037a4542b2ec1a50ca60932b2dc3ab09f559662ef8694acaf16cc3f05655a0ee06e48455653806659462d092349b7b01446de548991124d34a97545da8ba4ef428d948891e70c1443b88f2a8d30e6ca9788cd275a51a2b27c3272add524ea498888ac9b3d1483b81bd2115592e096830b02c559264179234ac8f547c34c564583860bb2b21c33d06824272b20d0e90f424332b1fc0c324dd58f672d90c0ac770e6c23183c6ac73093cb1bc06b036d58d62d985b1269d58ce45a882b02b958c62d9864aa5a701b496954a98a6e52a2b17c0610055352e6a581f0a903520421c562d84ae571ab15c431290958a6185812d26394a7694e80faa6074c0c0b0562781e61562b12c48301f9588e0fc82fa8adb09c42b6862cac43169c31654fba4721032a72c25d069101561c3891929ca53ec02a4df188c637c2b0fd32b291d58762748530ac374b643f656198916158ab0bc4832a5d585620181ff0c31584e05f8152ac2318fc05f843aac1f14dc9f2560d84ae0d22b05d09f04d1582612e8ddcac0f0e6cafb55e587f25792adcd5b9172957d6afa85309fd73fac7bd80e1205d57de06683f92bed58161038ebcac074c1c958560187ee117aaffc5b3071d57f61fc80cd2bc957ee9da8ac6abf314442478560a7a7085c10a861b27a557de0b194332bc957d63b092932be70be430bc617081957c62349274abdf194ca4755ed86e2456aaf5c10d02a957a606680f8abcf0c9c96355e588d2111aa50c47907f252821dac7bf065e0ed2af1c50b26ad578628883a5091e0fb2aefc4cb02a956f619395bca6530db499455dda6da0c242aa54b988f203f23e3c7c72971513643f8f7f2899576e08693448c9b1d6c17c926d03fe1932aecc7ff01f5575e0d583a310855756820855f2031574e30d841eaba34ed462255cf988a09cc0b98327296d573609081552b97142ca729272ab9316cc2d483ea99bf097466f55c784ba2f922aac88506910cd638f83350aa922b605a88e08fab1f5445655c58ce21b1a981d29d01f14a463df866d09264c0c9488560ab871c7c19a87188c7b18f493155c1861e0c2c63e55bf89ae1112adec273296d56ee0be8e36ab731c1c9ab55b78fc62102adac41706f556ce0418144ab6314ac22f55af832206daac7c5792b1d56b61068df6ab57117c3558458ab530204553547380a651caad3c0811f51569603f8f44ab47023c7a255a1aa160e3aacfcf6101f5567643383110565566e09d8f42a4e7142c9ab92731d05108e0c3818b0429107e20f851708455666aca85b30a621d943244bff87b62ffaacbc76105f156562d9860d0c91564e01f85a706f6105c41a9234ab23183c324558f8b021922a7ecf4529fa42b25e0c07f00fa2f025c8c31526ea2e42ac6c4e509ce0b42ac5c0cd088d56260308086ab0f061c14e55858426193aac1c5b9041a37d2ac0c20f0c9d55fe2db957d809a1f82a5dc127297555ee14894eeaaf3084432744e189c214c2abbc26106b555d629782f6aae70c4492c54ef973653ba3dbc8250f6d55c61d6845eaadf07cc127556d83e6092aab4c80501e95596338845caac7036c01555618c5e1642aacc3250aa919461288651049d361613982f51b0a0a5aaa9c27305ea0a5c0aa80a1009603021b0c26506c1532ea65811d2aa54dae095936aaaa7541c18c8ea182de05c404f8ea0aa97282c506802aa8bf0fc4a2f83eeaa8716cca2b551780ca022a93ec47506e649f42a9551588b6117c1d284a6aa2716c4a3dd53728f61922a7bc53124fe53da949c54b0ec24a4c17c551184c20d72a7cc371099953de33d840ca9df0efc26654ed830e0a5aa6ec1f317ed3016086813b28e1131628684c48e0b04843828c04a97b36543c754a9a77a52269b794e09eaf52147ab83909f6314442478fb0903f207c0b150b3a166157c8e5540384ae02429ccd30f23754dc67b080fca4c31d6c930535581ce0d2299cc7b50eaa1e0c3c086330c861bc4a7c52598256050492c88170a4a4bac9705327a37e42ac2af91aea61f429c2af91aaa5f7) (ReplayFast.packedGroup 6 0x2a6e2848a9aab4701fcad154b1864652c27abc40f096a0dcc7ab8f38ad67047405d8154a85750ac752559d8e1e5672449c89306f95ac60de81cf22855abeb56945f094d5ab628a8513094d5aae203845ead531a24347922eaaef0c5cabb56a7964a2c8c3118b1aa9eb14f41fc84650c4653d42ab550d91b64fc6a8680f8a46748cc9f854d5866250ec40d84f929a95a96b5291b70d0e46c2b52c68b0d12486ab08c401091a5842750c14d1d415a8e2ca85c307861a342f556a188e2518ab4fc3312beb1d842a595f4a4bb1d8492e935880ab143402a569d8a9a3882b4dc4db1f4d5a669d692eb0891599633687551bf154ce2898560a98f183c30582f8a84b443488b81c521fd4fc6836906f03b641ca919d23303a2073485c5233a14a075484d4b898e1e0ad23cac2630cce1b1228bd26f018609749f84445920224249d6934d0aae156428b84cf0889112e24196648893112c22484d7284905963ca878f126a24e426e88390a3e05923cac5250a3a48cc0b2444d88e259c44669533298d05860b1816109b2136c2918525089a2e243ca566188e25104a8288cd2cc15a5e0bb816e8f4f1d843d35691ad0a322c2428cb0ad1f144c3dd9240acf30c3ca1f54778eaa1ec433d9476a87f4bac94d943eacc3058c0b084d32cc159c69d6929b2ce159be12b853eaa0b209ca8288b3099e112aa63c5570ab2145ca6354638a6e155a38cc0cd25364eb46ae83090e32194ca31566b861e598e23893d79aba23349eb48ff8df6143c47f53bf89fe4efaacac4292b293a962808ea483ef06240fb53818a124e029a1c0e9268550de1d89436a54b00e495244c98f721322a4ec54329393d6e2808f5a97fb140c5fe53ef88c64fbab18d6310871556638987bd2ab1516ea2d8718ac7f17cc3a056338d9210bc36248298dee20a2a17c4e3285d587e187865d1d0157a616c8348ab170cbc2b253f181f202b49f84657825a195aaa8c47128825542a19c30b061e31da9ebc0cd08e24f5c2ac851b0a2e133c0b094332b15531e26994c6aa67146c2ab54c7819a58cc22454a98e2650d633d92569017033423893d70aae0c2446687ad25364eb4329966a8f531ea418480cd08e2598c26984cf286a148c4054d11a48a3442a4cc63f087951062388d5ca87f05840b1852509a94f5e23885571aba23329e7c50509fe331a9d7c0bf0c7e07cc131821aa66f19e422f5257865e523a7d3d3d711013a0694d92eb0f221e4c292815e91af0c3c440888911ae4bac9a693c709a939c616c87469cc717947384e0b810234862f28fb89a2323342ab4c5b8f8a1dda602d36f027d300e1b7836b08791dd63a7877497bf3f3c076902c938f0b6c1a4497385b602424b8c79309ae3a02017c02f02b2153c690491d8e9e1e42368c81726da4a6c46886d0863749bc1199666805f00bc0ac854f02fa427c18d82ce91bb01f44e34707890e52b218dc76106360be40ff89e504f6357c2a58e210242398c99b87072c3d21a69a688390da3538428d93e28cb7141c09383110e1e225c6ca851b24ad00be01781590a9e0d3c0be46578e1e495a2e2c50f26ad122628394a887930b5416881af0da100beb4881590a9e05f4017831504e60bdc3b2852f05ea0b94166951d2cda56f40d781fd1c16053408e802b107e0dac9d7843c8743020c48e407b8b3e300a017d691005e492403d940d2d1e121c580407b8a0e583ca068d10805f05642a7817d062e5474b4888cd25364bac175807b005e121c4348b0e805f01ec0ac854f02fa5a44a0682eb11a6241446c93b111a24f7446692eb275a4a6c2e28ad1160a2c444b98971161e04b427f8aaf04b600bc57f840109120f24575402f89fe23649d888cf24f623349d6929b019a3e9c46e865b0cae57a407d815d074202b4017814b029205543f1810d11324efa3ebce730a6117165c78acf159a519427f8acb08022a7412d8489158e0f2604085e501f61a641e480c32a65122612d926f2cce12249f880c30466461c05693ce80f705642a7817d2d220bac468936d119a4bac94d83172a3a049c28385c500f6121c241886919022f9c3eb89c785be0512434c483090e2e3cb3c8c7f141a316c2a484010e9e1454b3386530cf219d43c6934926321c242fc874680f71714283812702b2153c0be9691281a0bac468936d119a4bac94d83172a3a01ec5c7886917d601fc16f813f021a54b40484869824e23449b687d7028a301416f80c317ae49bc5e347d780ea01f45eb89c9178e152420085152cce0e9424486790cea0fcc2fc934880f7141c3eb807f00fa01ec29b8baa8faf049c468936d138d01ee09385070fae01ecb1f88688faf23649d888d126da31b43eb8ba290d323649d888d126da2e7c62d87d780fa096c5ef407b8a0e049c466929b02ba3014b4b814b029201ec03b89ad173e26a45d187d30fae49bcb33848910d220ec12282e329312f7e09f95db01f9271eb37813e8b8b141c0939691281a233c46693ad253611c406696991f4e50fca20815d06ce17141d0814b0292301403d969b17be2fa44e38be70fc6195ca6388998dbe1b8444c569b9aba4eb494d831128ca2ea2602c12711b24ec4468936d180a0512b4cc0cd08e2233494d81272d2e146c0ae56978a0e049c46c93b111a24db403e8c051c5d5a563a79693819a3a6ab48c1590a9e1d440be568fa492)) (q (ReplayFast.packedGroup 6 0x5c8638a85ef0e915c7eb8f9187228a06e488a571fae3e443c0e09100ae3f06ec0e6913eae3b3db47ac81b91e950bf60ff82fcae37451c0e8913aa7b3020c9ec571986e64fbab8bd06b03a24212b8ac1cf20d55c4e283971182562372b87cab1025a2a12b86c47d29593d6e29c8f5aae170334b3895d8ab3f01fcacf8a9aa6df4dbc9b257099536305ab83c43117fd5c1609d8f38aa9313ec16195aea543170c2f5954925415c0e0209588a62b00f498a570180c6021aa43c3dd011137ae0808deaa5db12e486f45738b4a0f040eb9487106620dc97688af0dc615cc2f64b9b809a0e4c5cd87e0ac4b011ca5255dd89ea1d02a83c3b1011115be25c803d0add271e12b89c68f8f1d6c3e354dd861e3a02224c82b1276209c45980cd0cba1122a5ad4ab032d52261878e81271552162688144a8f350540448041029d51c698d84faa8d752241a4545b9cde1dac74254458eae509aa1ec059025204fa9aac7bb0e2650ea99ed39d027938be389943c990352d4a2d4c7f891610e263cc25701f531ce1d8837308f23f64a4290d8989f173c2fe4ba9a7e2155a5a2c67328f12b3e0929444941701fcb12415b82b6313c567940d18e62d1446c888b26aa282a5a2ce2f249231e2505ce2f18f25034639853319022d140ad8c4f159e141c92488d92762282c1a48309175201f49ed93fb021a04940aa9389015a030c07a4a0b941631fc0ad8c4f2db259ea640cc8114164eac63f4c81941631fc99e87b119014cf6567815b189e0c3c7178c790a0e235ca068c7324922334b3c933d26ab0b845d4533d98f21b44093850702b6313c9aa81449c5f282c63f86f9141631fc3e192b098cf05dc5fbc151065a3a82506d09f0fa1282e5058ba88c27184c2064a0b82b6313c5fb8257159e0b8403e8a0b281a31ca505c15b189e282c506853b0a0651ac5a2947118f238bc9ed93fb11b20434092888b276254b41a48c67061211f499e9388a8e305dc0a8810d1d42577409e4555a6da1552a35c15b189e049c0a2936d110a427c1a4830f190138beb078507159d31b6403888885d3599c123926e82b70c5c0ad885b1901056e1918b45159e049c19d8e2f02f631e40178c670a6a11f41748c6d06ba056c3e28c7e98db09845fb415b8e9e2b3c1918b451c5e05ec63c802f18ce48f446693ad2536049c23e815b28d605746368bf701864bac95781f30a5a14bc12782490ca619e43c687090a92002cb6196ad08b1056e5678323168a38bc0bd8c79005e319ca6e815b159e0c8c5a28e2f02f631e40178c67247a23649d8847d024e2ea403e970528e1537691e88cd2536049c0b18e810186194ca6e824e9c5f5c041918b45159e049c283866f18fe583c468936d2e060542174c2d91c5e0ba2191ca0d14160c8c0ba816f2a0e4c6c7db8bf6aa0f0c8c0ba8171013e541a9fbc51527ed5c1663c8c67247a23449b685072e07043409f807d175105e618c8178ae033da463c42e997520ba45dc56ff831a062416656fd8ec20cc417c40098b8e181c00452c1a58244a41068ffea58308441078fde8ae31b3c960931283db4b8c96692a10ae207b27d5d6fd2202072c7d556fd831e075c7d556fb861e049cafb4fbd9f7a48ac1e092148acb0cc42b256f98b521922b0ec5492c395bde19c80dd0f5a14bca75845ea7b74f6c9f250d3a1a21a0486956f58fea02cab79c2ab03e15bc60c6818b05f90f1620d8681078954fe0329414a9f7500c0b9524b9faa038479752398a961e6491c924b0a614ae695c80b2a9ef53ec29854878b4a54fa9a0c1890316093297ec54b0f3253da925d27f089e1032194c32925f917362e685cf07be47b62878394a3cf17f438b9340a3c7479c92591e30d0247928f3d1e723da1a348f8466f8cde05420a1c2df00fa050a7adc47906e63d6a423c6a7108d22562c883f50dda09eca43434d912a212c0f88003001a0d3244ad2a910be2252b77c0432b115bb6b7691290b3e4492b76c5a70b42482ab75c65d08e61d3c6ee890115674eb49758ab309ae1e32b72c623186505e60bc96e4add3141c4184ea1823a3a840a9435f863205d41af56e788f6155a337c7c50eb64ac4146866e86c30c8c1b056e582a2541cb71c11d1d410d1ea498346adc3124c9bd56df8e265b763dd93e8ab3b04b4930826b2b395b6e3e193aaadb30cb493656d7891659fa97ac71725e95b5628987c32d9d5b4e3e596ceada3144cb67c1772481211e423875d1bf1508e2689422ac871f049d5563d8a261f0c9a550d585ba43523b9c7730f5956a63f1884ea7c30c3c74093e0a4e7246493950b18dfa16a43a14c2986ca30a272dd63d1cb6590c8584d7ba5f248dc001800d0ad715ac2ba8d7a9a9f12bc258852b0a5a353a978c5a325e12f065e095a915c95b362d68394805b180c01656cb87b60e3aadac5a1007656d42a252f189724c5497886e68adf1b3c080856ead93139c16096c28adb212c954885f0ad955f62d6957cad8f025c6c456c58ba25b0e00581b700de13eab60c317296d56d641a84b92b694aae955862c9aa3354491a56bf88be12824fcc01b13f15af60728fd4802b006c00a8086ad771684316882d259a180c0f64d698d0a35a2449c6831ad104564498114ad73169401d9234ad6f06ec91a51ff90862144004c1ab001207c2869d1ff21a6157c904536585ba4d92b5ac5110ac1) (q (ReplayFast.packedGroup 6 0x260406683231e193ebe00c802101123d3400884710a9e00bc0be898d00fe1d444d180110b12161433e84a5133a19747d753479e9a008401380df0a0e00442a785890b0a30bc33e9347005e05f44d1899d2cfa2334975897106124f4424e8980a7a33d3401789a300320dbc2578029004e0084298874d28ba26049e88988a68f3d3461780112c26260471e9346a8bb1974387878c985f125c617545385b21d0a235c96f08d625444ba88cd25d63a4a9f0c4b920b531e603e8c78a68f049c06684712a0a597a6f8c46929211416a7f946d1be10f1623783ff11a24f74467887f0a6614141cd83f906e60f14a34527d85ba2a6a47bc8f70ee925261918948a4b31b0c35c896298db31b41a44e2186d60dbc05f9498864701fc03e89b2863f0c7c1914b8b89fe49f2530c96f00fe290a52fc0110b12161433f865d0cfa128c9114a5da81a298a192c3252a2129661b580190052009c01089952a6a3b32511c2ab1b1128163dd87cb14fd11ae235855712ba11842378c2f12d5276e24d8c2e9373503453344998a261f2c24c49938a2a4e721a7ca79143204d41a7496386d60dbc21b493d8e261ee49a3401180224f821d1c5471c41004652e80111722297a1a7c717149100461a78a2312c6298452c8503095226e449e836313b62e2c4c9830f2b7a28144d287df293a496443081490296172402f83a3022200425c5ca6114b20d3c511896314ba140c4dc832902ee2e2c502544f80fe51161b98fa8a87f02fc6014a6186d6456c52e49b992c60d3c51182e1137129761a78a231e9a2984a1f8a5f12c62974283960f119a4bac7498a052b7a276aa1fc34f14461afe35f8e28a8431d84b4e54178ed6106a9f0ca611e9b152c3b08e209723151c7144a498a8e144c7a6434f94920d3c52f4a49a81a29647b48a5d05d6216c53093e113264c34502831504e62e440178a491b0a11f40868c090dba5b0441f53e185d605d4abb89daa7a30984b27539d8e2e153409a8f4c8a5314b429484faa71f049cb92538b8c7255829aac8b910a1198e3038662a647038c77d444787360dcc1fc963b27a2111a97bd60f09a24b52633c30929a5310e0c085c711c530fe32e8ab2984704ac6114c3badb600c261acc1b185b0d249ce8a9a984701fc28482dd17f315540a24b3984ba0c344b8938a90c3049c92282dd10c12b069da803093e706ec8c449ef8a62109ca1047cf8de25112018c9ef02e62b0404882e10f9e2fe4195803093df1f3c5fc89f313de4e3a4f8d36d15351f3e56087cf1876503461a924911a24db4b89809093db01d4a2f471b8e3609fc16848d7a9ba4bda430c81715351f7e096886717110cd63dc83348063310c0188329167100c63e78c3b0a0e27c44f68127061e235c6ca945d0da205141a2940d006230d49248533021e2334430943f02960c1402c87de982f0dcc99147cf8a261f3c7b4817702e62ce4560812718ce30fc3e58499171a4dec6118c1708c2124c284807f185a5044a27972705b2177ca3e8c4298cf1f3c7b4817304ba4f8456081771672024417093552dba0d246338c42a7c31f3c560817716723da40b987170e262fe462191a5861a491416e938a98cf319c440444988e611223e7cf6902e61f3c9458c3e8f9f27a419d825d090a1f3cb478b3918864d5463387ff102e2b0403f812701fa1d2c9bf47cfa51630fc9aa825d0cfe144c0bb92cb2d9e2fe4b478c430f9e22041a482dd15811f3e3e78c3f12e230b46338b391d0305dc5974c6782e63a0463391a49d0305cc6338ac1024e3a04b844971a5d64eb432e847312e14d56184935518864f843e78173061e0c3459c89a717f14f8618493551886505cb688b39061e4f82a0bc51324814f860bd81729d034a6c74081630ca6030c0669269185946969b688852aa5319e5608c1b85c20242224c30f02c3197422480cd02c12e2e0958b8a93d327a460d928b1829306e4f48ab51ed205cc60d8c0d234a2cb4b478c190a26158c230848b18ce303a8d2d1a50bea0cc427c925d02e146967b4817313d2097455a8c1b181a3064289856308c2122c607865d2596469416e8beca34b4b2c7648bed01860c34b4c938a983727a493c8c170c4619fc207864f1ed205cc23f825d18352cbe06e8ec893d33da44f48b2f0c822adc0b991a51d822ae412e927915825bac3dd8ac2965f27a47b49279165d4bfe119823102e1319e09380cd061e11240b14b2f8cfe190432785110ac6118476091a502e6097459792ff18ce05cc2b18461185a4f845fc92cb1672049c06681632d1e112462153e184ba0b741a4888125d65a3c621865d0e1e1e4a97fd1a502e64bfc9f087bb18854f86186830f17f24b2c59c52ff8a2219048d28ec1165e05cc12e867f0c9e158c2308c678c46306e1349398965f158c2308c1b0f76308c0b9825d184a1d3c32e8c6702a60544a068049021a307406085030a76027c5978791126624dc93d8905097e1dac34b4b2f86120c3c0b88b2e98cf4f845978c6706120c340b7813517dd319e97f879093d33da4a29864118423b046158c6713d22cda633c173157e049c06692792d1e30fc620874f061e5bec0b184d7282d27a64f589e918cd5cb61728b90ae5701f47b6537f8a124dfab94c50928155c9e1cd96faa8230334236839b024e504454d57258a1201fca2745778b6e15dab91c3e9094d) (ReplayFast.packedGroup 6 0x30bc13280df04a11416b2789e6889b0e741a78011089a56f44f3444d9332282435f969514ed0d3e1ce834f12ce11341ce834f0a9a38a453b8505127a29e41948a09061a1c3c16e812b1d2624d443289e7065a0acc13594b68a0b0e741a7854d1c52113419d80110b12161453984730a0a29e43e8867d0cba15049118a0913261292282c39d069e427c4f3434f82ee11341ce801124f214142a984732d1e0d3c540897502a605444fd80ad021a5034b098a6b14ae14e428183f90c464d943ea84208aa714142898a052d9d14163c492790a264e7400885890b0a141433f867d0aa628442a0896e8aa7097400c80212dd6154c32080890cba0974239836b21ba3d04326895112ba0c341e089712791193603f85411401154e4b08a030a830b7459c4505a4f214149458a7a8a0b1e2419d874f2516056c4b5945d05ba04ac9759361281a140c533444d889a3da423580110b1216142be8a2d02ee49e451883a30ec228d433e865d02e6584c51086490c4643ca235c5132da511361ce8a2902ea0e74226831902e2216c2c485850cfa08cc3e69502889b0c6496589e70b0a008413081b72ad9111629a8d10878b076c0ea8f48873b15040088027004211ac06f839d078a14142228653002211c422687130f7250ec184966113222684a61946d2d411136329801108e211344c889a113461d3c255444588e211144d087a7150219342a98a31061e4f5a2a9c2651ae51116222855313461e9e38987b90f4d154e2a996628c9b11c418493d68aa70c242a9864d06164fac4fd8a190f8b098cb27464d82e6427c51a455384ca556412781f313f5111628284710e9e11149eb94631d360c2418788cd275a154c32682632add1936a5089d7139e23f40b9455388e24f5c1878a030fe62882282c471019a26444d093eb13461d3c2558653088b26041318444895714d41fc952915661e3446684d10aa511160f980190052009c010964f049e2624184947512724d34b5043c5ac860e7600884710a9e0dac1b684a3095611143b38505019a26444ce898b14b2562c12e83c507fe268c4c688d30cba14541f5890507391416222854f0946008401380df002211c46d68e28888b12ac2a784a30042009c06f801108e216242be86490a0a1c4c3b08445207e19344ce8a510a6a202a326c4710c9a4f5c22683092bdd19364c886231341111623880cd132226744d0898b24ae097432984451bb914162be85890c92153c2518021004e037c008847113fe27643e89409208603344ce44ab8a9e128c010802701be00442c485850956216c33e8505019a26444ce89a311ba2682282c57d0b121924238903f2082394c282899d14fe294453d874f1be2410c74d83592c9e056a282c68504c240b2255c7c50a9e128c010802701be0044238885b095603344ce8a5f134512ae238904288d71504008846b0a0a368425589c5063215f43268e56938b2a045298a7b07f214d4a95874d255e00c2255c46b0956294c23584ab12de14d41948a112e1a2712255c319095536862a0846b0a9a36847148a309b43153471485410a0a11ac00884711502294c29a8557119a4bac1948a1125021d34196926b0061276654087d114be29ea282c46b002211c42a7836b06da216c389893d0aca4d642518a7b1462294c4b7865304ba141c28284450d32290c2ef851507d511ae3b3857d0b1211ac324854f0946004423889d921c6392c6d094210fa243a26d0d0c30ed655dc874873321cd27660ba89d908d600445108a2d11ba28d43b083392d1927663b3857d0b1211ac324854f09460044238833b2d42233446992eb120a27646d087d1281229fc3a7832928b936863899359213e194cb0489ea93b31d9c4ff909f13b127fe52887d114be295a235d0c9002224f429b84710b0a00842ab88cd25d60ca423589ff144228d4a3a874f15660c240b986531c4111ae3b380110a6e11c449e8557119a0ca49758e3d08d6368450c970d1391399e28a83f09b4311c429b8557119a4bac2c280210e9e3a4c55989cf0ca607cc131832d1b4138f652b8e93140538860f982631b4306dc1254d7384a230be2c280210fe606da46ec5351ae50d863e6836090f30c9c97a45418a8200441b784af004e008443c8e671c52037c4a2802f1b4121e600884711e9a25d446e896507fe23349d6929b0a66009c0108c2f1c42037c4a280cd2882519480d9679061225ac92c887912b138860088f4d11ba25942998c2f065238f423590c912b130be7a6802f128a05d4194846b12b123761b588dc8a830dac617854111bb048470a45419f5e004446e832900220e6c7d78541268e3884b0b53479f5e004423893471c7938867a685071c4243244e788d126da23340958a9b27a20b742548a24a7a304ac16e88c10e1e28d2864c7cd05d60d7a46ec50708e228ec1ff88d126da0ca4500812b11ba26ca617cfaf0a2a30bc9ce90c9268f141c00884711e9a5a740ba874d0ab2233446888d325d64db448293472a5a4f44a2ec15b14fe4a0451653d1939e51744fd534786d60dbc086814d087a186c9a393d128ba197434b825d13fd4f460ad936514594d1e50c9365146943267d78c2f002211c471b8e3d86de12bc733857d0b12584c32585851e9a19f40a8810d1c7a00c44ef90c921e61dac6044faf8042009c06f801100324d1c0448faf2c26)))) (q (q (ReplayFast.packedGroup 6 0x6f46a847f185ca0c8472283551bbd15a673083211c8a14b414382fa85cb38fc1728de71ca90b961728e1f03720242172ce470642391404881cf1a5a364415e8e49067e0b940b943218fe2387c7f7856906410c7625884af0b520c721a9c3531cc915a671f88550ad2367a42ac0e301ce03ac6b58d2d1ca217a602080651a5d15a61208e5286433fbc71f81cd1c8e0d0c72a859b032a20bc42a8321260a3962190cddf0bd234b47f78e3f039a39542cd8195106e22bc97284ad064215a41ee84cb1ca203c46b543218bd234b47f78e3f1caa063c7268321042a379a190c7f11c3e0624725814d1b760c841d883bb1ca210cc7a08e6486433fbc71f81cd0b36065441a84170fe2387c0c484b1095e35c452f8e5d1cc2175c19045e99caa3fbc71f81cd031e12b404885e9042a0f042658e4c9fdf1fc470f82291ca53ebe1d883c107863934b158e508bd31fc470f8d7101ce39741228d9e8ad3011c25693b9072a103c2d98e590d1e15a42f44f499c7e35ac0768d2c9e8314ac274855f093e56ac25347f19ca612b43f885a70b42166c7268e591caa132ca988f491ad51fc672987f1045e3d04723883310ee3eba3f8cf411c8e20cc43b87f11f5f4b9c71f47f183763d043f88e4d007e367c6a88e5d0462394a7aecd2d134303cc72847f1906e22bc72981bb031e1fc46b58f5d1e9212b4a988e550b863fbc7d7852b095a26827f7ce470a5a12b41ee8391290610bc7308e59043a1e147f6c76b00613d7672980471e9334b407080ed1b3e08bc71f49a1a9020e423f8c837115e20d43f881bb095a01347f68e511eba3954a9896cd1a5a0ec4019805b13423d227f6c04d095a5c1c2188e550722170c7d7c3b10bd93d7625684cb1cb2170c34685e89e93395c6dd4f419e8206ec25685a70b42393472c84cb2a8a35aa7a0d6b7007600dc6dd8d6b1caf05346ef4e538a5a0be2725c041095e12cc04f962e89c3137c2704e3d8d86129a714c4191d85388620a8ec69987120c2438cc29c0f12b42984b998a022e626f8d6791199330623f8487198136b66d68ffb241a10549094dad9b5a488420990049b5b104420c90029b433fbc7f884111fd936661d894a49a97181c6a582ec9093156429b88489ae701fc7d44c818b2a170446494190bd51abe35794c4985f00f49784beb89f25b225c8c33124b92e2e2848bea932700fc4c9456f8b4615ba1a7c509069d2ce629a970c95e7142c9394a7b8b424cb2382d3d50e0929ae29a8b8a86fb169c1be4a5f8b464c5230bc2131c0d02a6054861694b34d0496f4651a6821942502c47328c92806283936a93ff103ca1b49f58a7227d24f9c507277927ae090957a86fb00fc1be49dba15a42fc0e0908a93b311f4a8649d784ba58a41a4851b11124d3475342d583620b524e2c763284d26f62cd803b29bd268609d80849327169c9bb8196931348a489a81d71f7523f602684cb086a539ca5247f391da23c496692a91b12000c31647d5a22e072c87f4797a94e46fa3b9c7730f2e496c0ed81d91eb91e5e3b98f59227607748a347738ee61e5c0e181c51f111e5e3b98f6d039646223b9c1c10392071c7ba46bf8ee61afca1281c1039244423b9c7732e3607340ea91408ee743fc87e81db22051afe0dc81bf13e519365798b0708fe2bc22fad5230bea1a1434490ea8beb429c34090a48aa71ca49e14505a1f243a434190f6889b17d427c9358876b0ce433d80dd19025bdc3cb8772873b486c910868124450d6681f855f208d0d3e236940a84cb1d6c9574251864e2822008c2511ed209941a7825100220d641ce89a3133a262c00c8029004e00844c089450a8256f44c4435993b6263424c89910f960dac00c8021128a022403f8fa906e657344ca426584ca0ed41ac839d14690ed63c4826504a20d3c0088589004e16140108359076a1f2c516867d0cba037c06684732ba90ed61ac82510a261584230844d002209940668021069e009c06f825106d60ed424c89db143a382481d444d84ca09441a7801106d6009c0108e83021a256406f80cd076a276cb948a1c876b1e2400885890b0a28b433e865d20910d667b4825084cb0d641288265069e00442c480270afa00841da867f073a037c5c880cd08e62a042268a570c92188c81f90470abe405a226c975003200842268495148e022403f8f0d0abe3c72226c36b06de16242be8437087202fc32543b5940a01c44ba8a7f13b6291c4e482e128210d661ac830f04a209941a78011004e008406f80cd064e40e43e595bd13d50d66224801084cb094400880190052009c010826506b2552c1ce8449143105862398160873b5b7c128435986b20ed450c43598932280c4ed8a0107365bec4a8426584a25b7c1288547002209941ac8b9112de0b742a0941114f6276c52143599c522a02132c251002209944ba82dd061604b4066941102c6291c94d89db1102539453f42659d2624e441c830b025a36640084251873a094453c832f073a094453c876124d6279a128c39d069e26640088589004e16140108789089a28a412882650cfa154c06680df209240dc1888a0920320d642824553873a113418b8a2884cb0e742268a29062e0e742268a29069e266400880270042037c066801900421fcc5048967010e26f4188807d1e3109461ce844d14520d3c00880270042194c32e8a73062e) (q (ReplayFast.packedGroup 6 0x1f627f7d34d2ce53fb6320945115de190424d8cef089215045b392cb18c53ebe0df8f5886fb52d41be4f5d831606349804f49882a36827a0c50727b5399627184e50bb9398608481389cbb199c1254e5986da0dbc22b80109caf09e417b4b9989c657723abc53917311bbe3ab86ef0f01199e33880110ccd3956b2a90ac972f11dc1b9841e8fd3114c5cb46e78fd21b9a168c4ed09d60b4238ec25501e6039c5ef46778cee1c7492b4e519e5206fc7954e4d80fe2c62351c4870d4648fa724c48727e248fa723c4870d3539163ad815304060be2721cbd117ce188c5f442cd84e606bc1664e3f9c7e074c0ec91109c7f46240e791168f071d543d887829c6b48f4093935a9c534bac9a692f69c431a0c34590a69c3f145438987b927f9380609a833328fd37ae98d945503d10f1e28493dd26da51241e34de19bc203ac0798f0c9bc33cbc074900c9bbf166c0eb92348dd3025c0de8d4a8db71ba436d43df8b5a0f7c8f684fa9bb31d3c74d4b9780222e5c33e475f8eba1d7c99594e29b9f58d43244dbbac62193a6cfce350021057e0af92d49ad70cb4a3f456f8ade38a47694d2d8b424aac3134c818b5a5b2a47cc3dd2771217e6e78eef09723b1a42ac76b1dc91f2629584ad28e624441ed843a8d9b0714aae462b895a13a426f96572bfe011c1f9456f882638822b6c6a12a6d15ae2d2862c8ad3212c42f8dea893f15ac2b681f086a737ac407884d25f10d463b58d3e86074ae4181418f808a021a05cc0b91cae35aa05cce470ad238fc0c78e010a5a02e41a195471c890a8e33f9584817302e4151818f1c0235ac0258e470ad238fc0c3852b095e12cc27486171cb21dac0b98e611cca0a441458e450f921cbc72a81db0d1e2ee43e580b5017e00ac032806b1eba1b34ad5849e81730a8c6b58e470ad238fc0c78e010a5a0d4472c83531c8a0d0c0b9856f0f0a1e0c14587c90e5e39540ed868f177202e43668d2d1e822eba05cc5691c7e3954347818f1c02012c0c384af095a12cc27484df00ca00ac04580b9076255fc1f58c810d5639722b7c5691c7e063c70081871776076c0e081d91caa387c6968e4b10aa367a1a9cdbb06a2063c70082831c8614b41488e610f0a00c46b5818f0ade38021a8cd6b031e185c70042a3831e38046b586171b76063c70082a30516398419d8dd906a20d4c3158e4d097214b42568785160518ae0c78e01051639846b58e470ad238fc25694730996103c2188e591ca2167434892f30c550d4e7228d6b0ad238fc0c78e01030e12b409d8d2d1c96367c1a98e4d12220f740758e5086a735ac09d8d2d1cc2063c700804b0ad238fc29684ad09720d4c3c2808717ba01940e08e1e86a715a471f818f1c02061c6b5813b1a5a392c6cf80eb1ca2084c21993f3076230ba1a8ce611ad6063c7008e470ed6185c72c42a39c8e36ec19d8dd91c8a390c1a982a311f20d426eccd6b031e380429682830522390c73086170f0a391c6b5818f1c02185c72c876b006215be256856f1c9a02fca394dc9ab1236cc1264d6b831e38046e480451ad615a471f958901c6367a6e4c5691e910d4e6ef83531c911f267228e430ad238fc27584ed1c3e0b4c152c1c1054a2e72366c4ad09d2137c1f883f3086251ca2b4c18f1c0214b4aaa818f1c021f240c78e010ad20a54ac181548ad339842b4818f1c02013c27584df051e1b342d787468ad3063c7008569259e39522b4cdbb031e38049568e4d097215a469684ad09d2137c2ef83c107e230422b4c569031e38046e481871c9605526e4d6ef0ad3063c700852d1bc20a5473085691bb216d472387851fda39622b4c18f1c02378414a8e611b9201140c3852d0a5612bc25684b3041a083c0558e470f0a3964015876b00ca15a470f8e591ad639140c78e010a5613ac2768e4d087a106414482d31c860a946344de1831e38043e48dc9031e380427584df1bb237846f3c5b90e8d37260c78e01052239841478dbb1b92376495685b50506393472c8e471c861dac2b74dc9831e380414787c9841a05522b4d47312220f7421d418f831e3fbc72a85691b76010cb778db31b3e387c0df85c300ba535c3e448c58d6e19222b4c8c50ad126860239656918b00ec7f78e550b3618b441692e3118a39344d08e1f1fde39542e181bf1b92359c6cf4dc9831e011cac449a1831e011c6d948c580763fbc72a859b0c5a20d420b818f05ca297a3f8c3e9011d0c86b81815485cb0ec404742198462117a0c7c3211c8a372469682e5031e395410c83c31e8239447d7821c84333954696803303ae064c41b88af0b36086472e83558b8217b210cc2191c7e1fc41908e4509da23146ef835502fa08c49c448c5843238fc72a8d2d0066075c0c9882d25c6379a10ccd2d134234b412a88c504323fc2462cd2d118a3fc672a8fef864239146e4c73b1cc923160e780330326039c6cf8837115e20b4971859b1ac6397412288c51c3d0866172818f1e823ebc10c47f18fe234b471f89a11b9239927d7c4ad07620f04726842f2bfd1fc67328dc91a5a00cc3f881931ca220b49718de701d2367a6f3c233045639741768e1e863b172c18e4dc98abe377a3f8cd2d064239140eb873b1ca90b963f882e51b9209a473282e50d72379a7a0c4ad1f5d372673287f10ad21b74172852d1b921e126f3ce590ad200c43b58e469ae3) (ReplayFast.packedGroup 6 0x3bc7e84fc781d2038480043a187423f940748fc6874303840779022858714d41d042c185820b0a978d2f116a543fe1b6836f21fd3c167828f6f1fce03bc8c9546588fa2ec29e8c47f19f140a61f493d09e2f3c5c814545d80fe3cd2a0cd41921394b9eb2994db25cd49fe1d884a683db07b44169652920f018c48347a38e5a1cfcb8093f5011d174e93f85d30f4619f2660c485198150ee93f94f6a05340a47f34f05a8763c12a2ad40d28e551462a69470a8934c6c0b65441a6364e22a1dc0f301da3fcaa0cd419202150de0a695ca9f9723841694df7817e37da48ac0df286e24524f5c9eb28e53c1678280f102253c5e7e58f0501c63c5a7e5c0e701da3f2aa1bc06901bd50a60b5817ca84b3ae475584b91b8550869668008a833039c79a5377835e4dda9a3c5d10e7e4d1a1f3c06500820f9aa05c3b109410e4e1d88392a803536c6b153fd832e47829edc03f27b54fc62438bd2a7db4acc3fa953ca7b74aa4b1053d78c0e5bcc959c0372565288e51180b28557025c15580b2a7a30114a8b535b87d24d6a9e4cda31a5d224e0dc85a1112623b447892e325521fb40009650a6b71a9c9ad53c584721b129dcc4412abd4e8ea8f94fe85870b0c27d539d8d825c8a1f3d70101160f541f39548a71f01940c74d2f808234ba661c47d19854df62e185eb115e47fa9bbd66d005544868908196a6d707b44168196a57300e495c5361851e1d0a9adc5cb27d94ae695c837899df1924b7c8ceea68f1cb4b61434d8c060d32676c59b19d94d060208154a60b0114ac4466d8cda1e9a978d5c1196a0c446264e4d9c9a2a2c0408a829c9b01f472647758a7a1dd2390cb4d0c462d5a155c2ab1a3d0d7603f850927ba4db41ae46f5ac6a192a378c1c3220d0b5639082d48caf0c4432b467387ea4c121aed40126fd099e13387cd06b918c637886770c62498c33992f10de940a67b780e12051210e6218842a65756f4a0153238b4e48d2413c5b10ebd118e2318826a62b56f40ad53058e4a0be2980c55f000d12ae03f8081155d119623284aa8fbf0c443ef4e7d9cb239f2978c7652c29110e343844297d713b45f552e783965a8a333c36d0ccd377e0198ddea5bf0134b8352cf8cd2199433680110b2131ce25a8c728b9b15e42e64ea1aa3a3a827abc3b11ead4af61d895a282cb150c0b24fab80ea3eaa925c46d271d46168c2924b01ce4c8a72ec1911cb94ad6131956ca55b10149a444639166118a955c0e31e391d7e19c875ea27b4c6c89e529184f2301a3d5cfab000d118e1fc84628ccf15f42c6866688ab0db41b784548ebf1d7c3d5528d87a2022a939c9c524cb46440d882fca4bb01f479942fd84e64644193818905f933ce0f98cf288c7118c9e2525b8616320a1ebc3d719cb339492b5259adca00c28dfc25d0fb30c343ec518f890a4ad28c4d3ad2bc9451e03e82e1028944f6196913ca28319b46fc513dade251fa89dc71526d20fd49d15117a6fa1d941fa93692cb5244e4318912a2231c5c1738746a20712b4b1a92d0874311d41d050ff88b2004265fc623197d43f60c4818b0491192e964864a888f14042318446860307ec0fc859100561c84180497b84764772388c7150e224e2a333c66706de25ec00850dd88fa11c463050c989ce13e43a0491f8bf6145448f4e718dba39c282cc2dd05b62aba824c6dd293d17562ea92848db71d6c388827b0db50ade16e82b6a06f361421f843b070250a2802d1650abe45827fdc48b24c93fc6946869a9e9f0cb49354ec1ac4623826f3c39b08c64eb47a743cb8bca0f2a6c2c6452acd1bc637883d699e758e4ab64cf189164ffa677c5b307dd33b670b819499cb19ec008932a854f46048c782a7227932fe23d86968f8f1d9c3e34c9580fe11b407d4c63861a308a60ec6c70abe1b125e5d04d20b2157c82b4b67a1ee08447ee42fd87ea0bf42c84aef88f2001a3ded36d2e210c963de8324949b14bc9574a4b8a5e10e24ebc0ed2135211e2d78de688ab117c008444d8e261eb21a2c431043d0ade1868507068a0adc86a41a58a0e4a0416e87d9025624d449c936d269a589c0a24071889a06945268a4b00e2532c5b34071908e01c467681a519e62bbc32d8bca889b32540d289d716ce29345258bf6834b3fec0d242b78a32524a0d2cc1d18c6211c679807119da0adc64a8175034a2d9a15bc84719e61c3c0388ced13ae0c345b396d919e25ba457741a58cb62bba0bcce9b056e030c0d2824880e301c45b3817702f201c42268b6682f301c45b38a4d149611540bc8c9488ab11546788cf315de3fc47604bcbae5a318a22ad6d516ce01c60388f691929113619887610a9a05dcb4b844d02e213b422a49d79b0a211c679830f248a22044e38bca908f427c60e4071949a292c0388cef0a261f2c4eb8cf30e2654cc423933319c9275e577807119de1f2c5c68cbf10c23612038d00519e61eec4eb807118c540167fd8c63061e49144408aef05ba53924ebc9d727d633ba672c7b915de4a446729411171a32fa4ebcaef05ba0c2c4eb96df19d91f1e3e38c3a9fdb03346ae95d89b0b3fec63142cd864e0b9cb3682cd1b0a4af49634ec18e9e144c94585631fda33947608cbf200a1f6463192cb16ce049c61682e117954016186830f18c654e45b34ffbab7a30727f6c4411fda12827f8d28b04ba33ba3ecd28105ba))) (q (ReplayFast.packedGroup 6 0x552c3b1827906ee5acc056814d11de067c10987d30c46526421082ff0a4621d44388e3510da4b34989916322ce096c17147d383e6280c63086730cf220fa133c26729d6056a133ca87090e518c46688cf25364eb47bf8a050e9e098429b82eb1eba0c5cabb92af03e652dc4a88acb04f20ddcb599563016a053412488ef1b82067c1fa410382ba0c945a48ad129d6056c91f8487119e3dfc43f88d1024e141c5098a17142a2864130853706760c5c95781f3296e552c3a6826b18d6188c424876f05fe50341bb82792d6621c40818c7682f3044408787da82bb04bc0ae832504ce346c5c092af0e9a05e2133c12f29d6099a326c503283d099ea06815d04ce1c3c3a785ed1de219345bf8b690c462da45bf8999132e098417583172aee07cc52694b7298209ec13c83772d6602b405a814d115600ac5b980db0eeb545433c87078ce64c640cf829e8c9b1d3c0bcc26102f1050e095814284cf099c0ae83251a3217b467c847f281a343c2818261062e07cca5b8377015a2f8c9fa844580fa4dc4b884179862e07cca5b826b02f1099e09794eb02ba17b4549832502ba2c2c130940d1de22bc4583864d0c46269492285231146108418b81f3296e02b41bb415d825e1114133815d29d62e0c91f88d126da5c4c5924445825e099c0ae8a9684cf0574222812f0e9e1c3c13385072dd20c24b0788cd25d61e34329826103e652dcab68377049e09e4b5980b500d63bd2133d40d0e0e099c27f8a908e0f1c3c3a7940d0a6e0cec2f68b6b04c20c5c0f994b70aae2a444a08943152a2a341bb88cd119e188c05692eb10fe3dfc3ba876f084250c437082ff0dbe0fec32c94968bdb02fc130831703e60ddca5b4445825e057419294eb0a6e1c1c593426785d6319c133415d888a0574192954b0cb655745f444458a6e0574130832505d6552c7ae95770bda0c5c95781f3296e1f343a682790cb65384b5988cf11a23dfc9b68377015a02d40a688ef033e5c4c4e48be717a200ac1fa94f503662f5cab1824886ef54ac0aa4103815a02d420f842100560ddc25c852307fa015c08187d282bb098419282eb2a9617b418b87cd0c9a0574588844515e90576aa5812d0a6e518c68888cd119e234c57b8b0f25363dfc4828aaf0c4614dc12d8e631bba2bac329851502ba55b27f5cfeb1fa74aac07380ed1fa50a061fa802b05ee0a0433954eb8f9a17b2679c29f020e0a623d7d4eb0f5e5102435c86b26fd17b617585ec91d709cc96389d3270e08dc11c845c864b0bac192415d83e633cc12787150ba2030c3a3815d0dba373429288eaa3af44cc8eb81d31f714e869d09430a7eb096c68c453f890a14fa627d3f5189d55ee0e4907aaadf14d42998070aacf18cc92693692c7d133e09384691aba57dc40b84cf0289507ea0f9710aaa7141c03e87e5247d52d6090815696d711f45b55051a96a554c79481dd20e5412e82581c520a11bc6ab795672d621bc2793cfbf1f5212e4793556faace3d540dc8f62aacf3decb589112868b10bc1a2412f863205d4a8e812f02e23edca7f55618a0612faaaecc83167233eaaacc07d01ed462e096831123164e0a383cb8515321c1c5a45553a96a07440e78f3caa9700bcb0955499e6a3d0c3b58f3eaa8f141c09387e529c154462838127180a5382951c6090cf91c9610f821b033e1c925b5c48716d521f6922815a8c3b591c9f245ed862e5442189c74f0f221e34189870d0e1621f447492a30c3a1a5c34a825b0bd914fe12d853e91df0a7c4778216aa570a2410a540f808a010c14f483faa2a092c06d80d51de907fe18b82eb13a656f496381b1047220fc11b81ff08aa4c62370c6e1281d54a637e829e879702041e54ca388e2328aa91c73b118d547e0c6818705314fd639493f4aa1b1a048d6550580fa096c351550380ea1a8a1aec48306b953e692b82272df9521e08694f8987f119c61f52ad808e521a0d2c30d034907b60de81ec8fe716843f94beb89e62faa333c58f0ccd0c060c58300a22f152488b513b89d644ea012c0252559296622a8a588ca311543284c73881e31caa7fc0dd0022035aa60c765298138a6175835a99cb0f1c468492d924638a449643d78e26339437683d68107020c24085e52701509e3769426990b120c23e8c84a9e3076c0e09084a9cf19ecae15495865e53c26f3cde71145249ea4a89270e85539616f95b2a9031404a4054e384ae3dea9e5c2572795537e2ef86dd1eb54aae9558f0aa9b73ea478584191f75535e0df8f62a5db1c5c6355053a0a64bb487d54cb87365284afb88b309b624dc96a54b980fe52e2a03c50900fe11e4a03533ba8224cec925547180fe12147d94ef18a7651c26e8ceed1ba23f2a0fac1f51de1530e678869f1ff551e60318067251d27e64fc802128f127e6a3c89f90026007c030944891ef23dc7495183988e0b7c5d850d381220b848c1483d88e620f2579c5471d062bcc1e88e6ca19f434c86754b59e5e42940eb906c9faf2a241888ac493af3ccc4eb8fd6a94f2d5c1888c508deb12b437a549f85c25caa92ec2e124b9520e3119482a933188c3ba549388e63572a48c30d061e2d1aa41c07f1e7d520629c9718a873150c38794391d2551c629e80709df303ac0788ef89f9303bc7e4546d82ee5a5c2738562a52f05dc94b8562a8d3039478a4fd189562f1a7e3cfc72082) (q (ReplayFast.packedGroup 6 0x5dc5424315a86a2fc2171d6df00bd096612e8abe8343548c378405f957a017c0d0885b1879017e0b9825900be2cd20d0c1a117ea017c59a9245102e0ad6a0681410a0619a20d0c05f166a09640b9831526ce0e3202fc05f06522fd202fc12b05c605d40b982dd281a06840a0958b275612a42818c3d0f82150c186870f187209742a08c6306922204442886311824db415a971100be1724aeb42e385c605cc4a182dd034225ccac587c1187a30e412e894085c7279c171438d806209640b9885b187a23bc5fa874f281a050428192e1107e24d20d0d40d13ce06840b982cf05c50686a0681410a0604ac01882dd034230e449e8c3d1d261d3c186870f126a1f649b68865028a0ad40e1809083430b74095803113c6279c33f85bd06621d84acb87130342395c9ac8c130ca601fc54d848504ba2074402890501fa377434b80ad183e186c1eb886d071a5a0a2dec33b006230f43e8874f12e609543ec41a18cfe278c4f383312b2e1c4c5c8938909da13dc38993590c2a0cc43b08e570a2a153433b83d710da4c642fc81a1071216f41f5892f0c9d1ef63ad854d1c0e048c20680bd02a9096655e891304b22fd49f5940d0282140c048830b18724f043de888492270cac12cc159067630f44898031157a4eac3e08c39061e024412c82e10692220492293b517e9261ea06814092272cd40b98abd0122261c5fa817d1225261e170874f024e1f7c92287d9102e070ca0681450a0605024c1c74f0a0612a416e87df287255cc4d28e9b00be17240878111029656dc6b3497382e60ca47178bf5187a0c341969403233d250e4f189e71286054c0a883392dc5250e0b9897305ba250a4b9cc3d04aa05cc4a08943a5962fd24a0c12b061a1f6463183490e9e304c442803127aa4db40a88141021a4cfa489cabd11de05cc4898c13265624b2489c78911de05cc187876712260b9c38b89e710121bb437e9264925b0c3c0938c3492271f4486b48efa81a0cec167972c915b4b1c13982e7272121ce36e876b1fe10ade28394d302560b7415b8b890692051418288732c8922ae03f961709063392436c1fd227906960bb8b3a8283050461881a5186622ac9bd8493184d06960a08c310a2621b455d88ad1876069461b874f04ba1f645f9871702aa09cc1738297108e37d2455c8ab16660504618886d034a30dc4778c1109322aecb93807091df05044898c30915b069461b886d11562ccc1878141186223bc60888ad184e058461989138f962e32456c8ef182222b40a68141186230ec3b383a5091e57e4489840119e23feca6186091b75244e4368141186222ac5998abb034a30dc1878c3b0e9e1d9c038937b1866193c92c825d08fe47f43ec832717e523be4368141186222ac5998abb024e04340d28c37061e277c4ee8861069e4dfc5f98c27102e4a6ca6e968b0ca6030cb6b82cc915b22ac599886d157604340d28c37028230c44ef89dd13d2491c430834f17e6309c24582cc91570504618886d02ee4a2c61981a504ba27a461b8abb18c64b2c5f9486d82e605047b48c308ccb3da40b941a582825b7c618414182822ccc0d28bf3273e030c55d85070cca05cca9c8c2708e2156446c93b1056506960a08b331576141c332817302560b744368c370e1e0c340d285190e9a4f9448988cc90db0504599886d0aca00c2436cabb0a0e2126b0788d1107f4db4334d711012119960a08b3313be11be0ba82e386323a840a842b38122500c4f041ff910222249d6934d2a9d05061598c3702822fcc32d8aba82832b044ee814103fe05ca0a0cabb0a0e583c4668127056630dc187967929ba030c32982e7012209cc46c888b11a24db417081410692043412a8297053616e452c42b396260cac5f9876105c630cc4b982b285c70cac5f9830b025a277c4ee8df90cca19a498c8abb0122387c36882e318210ace3b0832b17e6562c018830b025a1c4c1979257286a0bdc3298c2704d611bca3188cd2536218c9d6889f0566148cadf443b84aa10ec2f642bf817e5a1a15dc2bf05760bd23e9cfb9037a45723bac6870d0644bc8ac81bd1f691d2eb5291bd24561a4c91147078e0e46a48d9868323691c1e383868d0d0e46e2383d50d235517b6718868b0d22489a21dc6890d2648721e4c40308750c9684d81dd1e650c4e113822508a90b8e28494e484cf14dc3a7892d0edd09962338c3f0cba240434a410384ca040a130c5190cad084e661821284934a74b4542139982336423c8cf483eb5bfc05d80b5079205ee05d88ac82bb02d40fa4103ab7a040a097cb970e963a92081c2eb020605ecabb4103825e53ac0ae8103064a31ec5a3954b18d2283c5088c8305d6056c46d88cd062e55dc95781f3149a52dca60929b275a09843b18a0518de5acc13c83772ac605343ba4103a9d6040c2f6815d02b6319423f927704c2282450382eb062e55dc95781f3296e53043b1940d2d6609e41bb8c71016a053401587070af206ccac787e10492092c6e694c525f5040e0ae810329d6099c1098983130e056c24385072c1e234c48288cf1efe21fc46692eb0e9e098429b833b062e07cc52694b7281a17b413c83772d662d0c59f80ad0dc223743118b9716820c4c329883e8427056c283960f119a4eb494d8a0502b6121c4678f7f10fe1d3c130853705d60cec7ae83172aee4abc0f98a4d296e) (ReplayFast.packedGroup 6 0x225c46b8653012603043a7803102a2054c08680ad11aa1b7493192b10c361f049da874d00be59e4061815b2c3e4aec5f8961d17dd0306060809302a2017c29984ff00f205cc44b93e511a24db40868ab1183627ca060c0c10dba01e40b9830f00be13fc29993e5119a4bac3c7870911ae194cb3c80c308aa09a2159d3751cb509a6173827305320c9c939958d108d030602f84ff0a664f94467927b012603020a3c1552ba6498a049c093028e0966558807902e60c3402f84ff0a664f9446c888b138e02420d2c4ff0a664f9446c888b11a24db446692eb10c60c3438782b70f25051e049805f09fe14cc9f288d92762222c468936d00f205cc02f854f02fa035e04882e100be500cb89807d0692051418481252712030c06e82b308e22fc2049c05f0a9e01e4194817c80f312d419d82cf2e5a01e402f84ff0a66225c06b809311a24db403c805f01225c4c54240d781ae00c46cf846e81af024c46692eb00f21c3ca1880d729622ae432e8361157d035e03c809311a24db415a4093a492017a03cc05f249219bc02f88cf24f601e45f6833b00621d440ad8487062e38a4175809301834bbc9df409380be14cc28a8255119e3dfc3a786e111a6241436e86df01261c2443987472182177c3c54093919e3dfc46692eb13962734a1886590caa19744718bf1063621ec5f782ff293101e603c805f0a66154446c93b10122096c02f84810102350407e4079876201e43e68091011e051c7a2407982a2043403c8b37157e0c7c02f84ff0a6604ac241807f180a223203cc05f02a204342998abf00fe544202fc05f0cca017c0d280d7071a01e412c8c3b05c62afc2248ab91296253c289830f0e9e151c049840129360304a6082690c3610dc678804d016e00ac25982e9222e4d2427b84938cf23fea174cc3b070216dc55a848523b61dac9004269a982100455f894b129e151c1348485156a0e94b33831b0cf24674ae4934884d3158c61d87670a8e3aec8fe864b0b621bd42d98dbb240205048fc814d09724172060c4011296253c0ac8543064e0ba49b9970f15622ad427b839909d2195c3db870f222e147c26e88ff0a020502049cabf067630ec3b3864f156e11fc3118269235501e61c6805f034a035c171833b18761d9c03c855f157e09642248ab90916193c55b862304d246ea03cc38d00be069406b8259187627a41d882e3061e1d9c55f844902a62ae40a8848b0092193c9f98ab701823af43118093212a3cfc86890a725f201e404082290462212c843961b21e5096602f81a501ae0b8c12c438d80be069406b82e3071a27a42498861265659ea249c92d13d10e36249805f0abe0e32249c05f034a035c249849904ba049c187940d0282140c04882e100fa2fe22dec2311cf9126661d874f05c60cec0ad94fb0fb1124e995832700be069406b82e30926126461582e711d5126602f81a501ae0b8c187833b019a0c9c173826923224b1c11b902a8927035c0d2805f04ba0b8c187833b05ce09a419390d2871b035c02f81a505c6144c61d874f067615841c6848f09260244a7d826905c20b9c8c64493892630acb49815a8927112412e87d917e10e3602f85130ac2035c09381a505c60c3c61d874f0ece0e34249886100fe59ec0ad8c2d08920b645f8848b281a193c2de8141124e188c1b989ff1f51124e60a91bf17d90e3602f85130ac2035c0d282e3061e30ec3b3838d0916193c2498c0d182a188c19392068927069406b833b29f624b21c6c1a501ae017c28982e30e2e0e34093830f1856303c12e8c34871b112499d8c1485c70c3c3e5928b09324dec2498b8d08c20b8c048808f071a501417082e71f210e360488ab92806051c7f642e3861e0564171970f156e2ae4b038ab485c70b8c5f78bf12e4e2fb2171c12718761d3c2a182dd2502462c32b92450e1e1f6474d8939030a147c40b825501860b8c1c681552b96050428181450fce01f41b38982871b05347f542e380ea4fccaf5813c81af017c0d280d705c60e343e58b8d011d0e3602f80d702ee0e340d282e318761d3c59b825d0fb22ca438b85130676151c173826901220b84735890d0b934fe41a6d3a702a90b8e0bb898112fa0e3461d82e30f9612649bd8493171a2cc4596839b0a1201fc6ac9439059a2ca2171c177071a30ec3a78b3704ba1f645948177166e09741c6833b05ce09a4a4f809081af017c0d289e90762035c171815113f20f5c289834d129e0dd61968ea0869b017c945805f134e05440a980490a8e27a403f8d2713de043461d81a50e9e38dc0a0853b1eae16f4b0c843308620044aa48f3f1e723a8436e8295051a0bc41ba8bfd1e523cc4796812b069916f661091bf17dd0f5e196946c85c730ec4f482e30a26054c0a88e370ac602b4086814108c214ec542850900fe097407e8c6310024ec4594927b12161c5c1738873097d035e0a8805f13d20ec461d81a50e9e151c06b8a850a2643546f4945d1652505438b890c81af017c0a980490232144c945856302a627a41d889f928ba253c4a580d702da5124a0c84f7016e028c97f96be85c74a2c59b41a585c62b0c02f82e313ee27ec1eb8b3b034a2fda1ebc98718360b8c1eb8bfb0a06500c1858349107e22121ebd32b04e60b8c173815913ee27ec19d805f059a0c9c8c88499115a4b1c9c38269046e3fec8829026871b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fc15982e113920c3c7bd82311f410ace093825d002215241b784af29122a6c52b881d120a38946ee8a8082db0dac00880830182578408183630b0a15f4516893f147e01fc2fe89c102da095c1708461091629444dc83731eae50ac7b883c702ee04440878313100626747b380fd01f6025c97c80c92b510a9e389968f0f7629240bb94e7027105b61b580112bc228fc289836f06da54cc2b187bb02ee29fc4ce830f26e6001c7cd83bb1f3d030600c8021010d020e04189b9010629cc0818a2d00220aac0ad81a5295229fa041c031054e140c15984872cfa234c48282b70c360304041869702da194c22a80c306461a8a060c10301810ade0188103287e0304041c2b3054e140cb3e88d9276214cc243836b0032008417186530c3a177c04180fb018643fc04396ae81070acc24382a70a0614cc17186530c3a177c15b967d11b24ec4041836b00ea01fca2f96af146e43fc06180f9015a0b3a171c2b705660a9c281967d11b24ec424384550186541407c80ad136e0b3e20c95eb1d0d0ade15982a70a0659f44698905090e0dac72386970bbe194c72c84552d5e030ca8142b3820628a412e8d9f14ee0aac5048f4d04d229e2153ca5d0062040c159816d281a289412e82a68567367c15982b5a81a01c2159c2b3281a29a2159c5072cfa234c48288d92762121c041810306d6188ca068a2504ba391c34b85df0ca6115406180fb13da0a9a155d5bd006105b6008836b06de02fc3ee40838a2a143c018810302da28b45148a252d22287429988cb00fe23449ee936d055602fc0aa810d1812020c4d842ab8a2a040c50e801900420224287836b2d5a38247d1416d8032008428a80890a1e0dac0b68a7314ce28fc241807f05565ab494f8a50855714540b68a3f0a1e299c539853300fe00c405f8155021a3d0417089c082db14542878031020600441b6825d02da05f415382ab147a121c92488d3120a0acc05f8c030c3625fc34b42b3803200a42c796ad29fe43fa155c50f0a2a0974153810302da05f400c80210112139c018807f090a0aacb568fb30e621cf460042ab8b1e097400c8029017e300c30d82ab29fe4e241848c2304a10aae242807f04ba00441b7836d24921a8c46980c3120a59d422f42a780220dbc1b68a3b14c601fc242923f0d46236446980c32762241422f90ff1416194c25380ad0d2e186c601416d84ba006401085150112143c018836b02da28ec03f84852b4a3cbc79c8f3b0e7a129c92e840f017e300c1be820f1e5105b600c80210a2a02240b686dd0e621cdcad28f45217e28f409d88d482db00640108515011200c40b695a5147a121c8749613094d05b601882a7021a097400c80210a2a0224273836b0e7a49741558f2f1e723d0c25b816d090a3d5c60084a7017e300c77d820f040a3ca479682afaa8a1fd4959416d947a1a8ca8880c302da2632155c0190042022492e8948854f0064010851501120dac829873d24ba0a9c4a48f1e854f0a9c25c970521690a9eacd90bc84d31d3c3ec4103820600c212cd09f0061087601c82aa843705cc00885890afa43fc72c93790ce208fc119864902eb086c018417380220dac1b78c7e828302fc01840c184ba096c4d84091aade155a03cc011091a19c472c405f843a00c60488079158600c412c94fa8063017ca0681412492234c48288d9111613fc048894b129e030401881750e260abc5588173066224f47178b91291e2afc9c48653090e13b434b876b11aa04349498269288105ce02f80c1006214dc12c817302ea0d1c1a5830905b2495cb7e94f904720a9a157d25f02e903061578175018202443c1894b1c461dfc41342af81821d543d8878084b3024403c87f882eb03040488a850ec2017cac580310a6e1c4c40594351571030604880791585024602f854f018205d412c809102820ca4add409182e60ca402f924911a24db428380791676049c048425991de03020bac32b018102468a3809081af039c0798b2a818305d438981750ec20cbc17c89e500be153c06080d702fa05cca4782271a4a396a06bc25902ea03040b9805f0a0e0ed419c80112dfa5304a8e94d503fa035c1578b9126b24e24a2084ed02661ef41348141021a4dbc92442af867254741da801109d618c4b4f40d7818205cc02f85070062583c46888d926da222c06b426982aa02f497e40d7a762035a12cc17504b200c42b2805f02ea096401887b302b648fc469890511b24ec424380c102e659ec2a78b2902fa054c0a880ad0092392450580cd17da2fc428b8ebe84b305d43b0805f0a6e0964594871310160c5212cc05f0a0e583c46c93b1111623449b680c101ae05ca0c0c181030a0aba0bac0c100f22fec12c805f00f205d4612425982e60b7402f850704b22124018425980f2017c0958b8b183220a4a57814082eb2ce404840c180f2030412c817510b62cea12cc0c100be01e442d89fb16760bac18c835f02e23a841ad87cd0186055c12a8c41015a3922060c33b0182503416740c1a5de0304018825900be141cb0788d126da533c9de425980f25342060c66f0676316c16740939c3a490a03cc98701260304965807902e6017c1348259034a273c1ba425981260304965825884d3024c0a840c18182024c03c817300be2a140d28b2905ce0c9c15940c180be13fc299807902e64f94467887f119a) (ReplayFast.packedGroup 6 0xc2101c203006107ee0fd8030816b02d4018462f8c5e00c2131c263006118fe31f8030843f087c01846458c8a00c2321c643006118e631c8030833f067c0184215842a00c20fcc1f90061191e32380308c774cac0ad44c5a836142c9cd86f72a6a1bbc38087810f0e01443ac842f294a18ec2624701aa161c0472046a3824e1d3c28182dd248a1f7c3ec8983102e1a8a37ac32d074518c6318803089334ed40ad43b7820612621d9c3b7076603f2370c12326ad126624c82591a311266583849916fe00c465886e1262a0b74ace46e1960e12645bf8127196229b45388d170e9e0aac0ad82dd0fbe1f643db936d281a342c28189830d47070c0a2449980625acc5838cb114de1a8c08681210232342c24c850302b64d9440b92eb1d265b6468b46a38d4600c4b598a6f02aa02d435dc32d0b111a8e01896b314de53fc08c92908cef0464339d4ff0b1919beb6c80308cd30c34a6642bf857e00c2333c10316a9199625787468c9f4b8ca10417b897247ca042c13b03a637140424011802205ea325c011206d07d600881f48c770044ab3428180220a02318c0110e49187600895628c2300443d740d9802203622fec0111ba117de00893768b2300447e5458f802251422c6c0112891162600894408b0b0044339457d80221d7a17ec01105f90c0600883008ab300443884557802236122a8c0111d81145e008913a89930044aa642cd80220b3225bc0111bd512be008936889330044700448d802251fa240c0111ad511be008938a88ab004498d443780222252211c0111d410fd60088794878f00442fb43b980224d221d1c0112dc507a600881e8873f004499c438d802223821bec0110c210dd600884c886df00445a2436d80224f7a1b5c01127290d8e008931882470044091436180222e521afc01126b90d6e00883f48697004494143238022493218fc0110b2100ae008802a825f21fc93d812e86373bf40dd8efe8633075c8374317a42e454c0e491d2862b475c18a81d503ae3e4218ad3b7223107ce0f98030804b00440124313876217f20b7c011263605ba175ce111c2614c2171c2e905c611a42388cf485d311cc23f848719cd0b8e680847d19d10b5e60394fe859f518401842b7aa9600c2159c71f0312063419b813505ad0a9e35d805e84a3162c2bf8563248210cc462421b884600c210bc217006105ce3ad8d5e82db3d4c01840c1a4d600c205fc17702a1020e442936d11024bac94d93e328464ef203cc0c318f100a6008818b13a9009e283812706160b74368814480434e8c65f401982ee054a008c0790106009c00880190cda29e200cc083005201e40818027018228f400c8021011228a403f8667133205f4187886104a23cda041c0272dc2004203cc0270cce009c060810300f22874241802900fe02fc29b854f00320084044801106d605f44c58f391e765444246810d1c2a382203cc16d0206153c00c8021004e03040448029010601e4333817d2b4a263203cc0290a0e02fc0b6960f010623649d880270182040c333801106de0db4ad580c30a9e0064010808906d605f44c6807f090601e496180f71e72264435b84191e7d05b605f81031e9a14dc01380c1005200441b7836d148e28d403f848329e6233446c929b276205b4ad580c30896199c4d1954706825a2a0b6c1031e9a009c0608a470052153c00c8021011205ccad240bf817e153c013816d003200840608089005200441b5821b2a6a59943e08dff1ae6291a10dc0190042009c06080890052040c2c6858f0afa2a0452187b9259e569422a9429103505b6008836b06da18ec1cf8a80817f0064010802701820224008836b017e18ec2468a4314c239644b1848325b502fea068027017e590c52940bf817e009c0b68667132905b6014854f0032008401380c10112040c1b5816d00fe0dcc79c81738cce05f20b6c0270182590c52140c180220dac48f40bf8052040c0418d9f1461020e283830f10d2365449c87910ca6396422a8461018637c42ac40298052251408189590022009cb7089671e9a25d4018961112c2236c46696790ce2030c22a40298cce009e6cf8029004e040c4b5801112de020c05f83b512e902fe4ac8967090e518c46692eb00223a4ca9c895081073a040084029804e040c4b5803100220dac1b7858906da15f44a28d9f12de00a44b086490c46020c06095e112ba0e8ca0682ab0e9a1d844b2895112ea12a42808373293a491474d8fa5077224049a1408392de25ac4a2802912c2188c2be85890c9205f450690f6805302fc0b9954b12cd009e00880290042020c153808300223a040b6836b0022020c06095e1020616242be8027143a01fc2428007091628846cf86491462188c79f855f1f75009e0b68083018200c41b580112bc2144c1b7858906da15f412e802721fe39649bc856304364dcc11f8233017e05343248217296e0a2c1918f77000e3dbc7b88f211ef2121410cc76b185d009e12e836b002257842c4857d08c2122c15987c30abe192401383231e7e08641878a570c462a0210cc01106de0db479782491e6e030c10c4027803200a40138021131a2644a418ecc856716142be82b3131a01fc2fe8d2112f10ace12e81270566115406182b72b3e291c187881e856f0b844e4830f06460922159c25d0ca60acc523948905c226ca159c65304ba)) (q (ReplayFast.packedGroup 6 0x5fc45046578c0a0d9432b8599033607840bf88a1105a18b232bc36503ca078c2d3819b908606b208fc07505c204f4086814527b213f4268850325aa066c08f808f0cae058c05f8b788caf3a0c48c83dd28361f2cac4929726f22e0a08fc5070a06195c351811f258a29d45c0832d002a56242c4465799b64e6c668419b89a21e4c96a85070a0652cc02a86570a0e140c047866507ba066c351cb770cde3432332c08f0ca60cec94392672e0605f40a7465799fa4e6c68140558ca6023c32b80bf26f2023c5bd8b7500aa5624943465787ba123c7418cff2daa2dc231bc127061e0d2498e8881110a1494975936d290a1e3a0b2c12d02c918c6a8f8664879712141e545f7864e22b22c2c6a11a850bde01f962081ab0624475403181aa00c213fc3272a3a0d6c17b94c104fe0c7a28fc18d0dae0c7a28ec1c526f9145ea8e858489e313c428b4463831217da1b5c373114622dca0b875686cf11a41b9836b01da039c6f39274830b140c43382dd23160d9c0c286a2888f118cb45436b888e038ca40416582ca147c28e865682cb150c38784dd0f6d058e0b281630c622ab44a3836a8c6305943e58b8d011e058c31b863115d118de0b287cb171a18dc040895b06d518de12b87cb171a023c1318f7a8c63098c9e541658f962e3404781632da21d7c0b28e4d0c622c9458d8b190c6e1ddc1c79445163d18c63e58b8d011e18c21b5c51306d5059618796e10d720334b45929b11020594170960c82cb0c3cb7086b902c61f2c5c6851302ca590c5e246b984c61f2c5c6808f02c65b4428986b912862c745d18861177d1ae6047894326962f520b1c7cb171a5b840b186b9128a0c3c13194cb129201fc430808f12863e841938ba292931f2c5c681630d72251418794cb04c65b8404793cb154925163e58b8d2da2098c4a28e4d011e538c54149458f962e340b196e12da21d7c4a2894916820c3416e9475025627c449a49498ebe1f2cb688b8d128a058c284807f04c60e6c04789431ab250e458a494584c6023c4a189770599219e4d2851f28711ae69bd84610f962e340b185132dc21d7c4a2830f0d72219c57680c31aba1ffcb378aa2928b1f2c5c696d10ebe098c546808f12862c6a433c74f061e1ae457680cd1d3640e41938ac88d730c3c0b2808f179218c6131894282cb1424093933b0736033438481648bb34d1420e44c988de098c31842fd8d7208520c0c35b0bb20c7a0b1c46b0ebe1f2cb70851326f6058c3a78a8b03022cf43ec82571631060654582e7011e2c6472682e11f21058e18784610e9e058c4ad8ae3019a357474d8881158e1c5c550825706920b64139972109921fd40fd834a82c750340c081630e2e0b9c13987452e421fd437682fc82c7049c1878c5518ae5bec06684d702c6495496a4181861e1d3c74d82dd10ce03340c08a390d46331a4a1c25700fa3dea041c30f04ae0b84041834889b313648c446b98d72017a4a0c073005524fe0a0863f087d24be0a0863f04c6087a471ce331c721dac71348558a5a14ac47188551d6124b67cc8fbf0ed63eea014c061005121b6436892d1f8203c4806492d81d65af2493cde12146404c0738f3a923f428c8538411214122560408aee8e3b1c1c00388950e3a3c4a489d4ab14bd223678a80eb1ed91c1e383888c811350549a08088921b047408c802a91df3cac79781b91e5115d6323843e84db4b34410826d04de00342ba81f091d7027c035802a91c73b8476f85308faf39d43eb471d8e3a3be2309c44f0c251eb68b98fe5083245ba1afc35f0f5923861e083bb1f0d235e0e68f74918301c423e846919f9225607580e51e011c1e0748706911b2f7c0798fc890e738fc43981d722190c0e01c830290f74b3495247e9848e1fa2424c849049d21ce0ee8e3e90db428c7ec80e3202521a631c8e5d08dd219623e847f076d218e651885b890e11cc6504849857a0932423c713291d20fe28193508217042c01548298eb60be2413c03303251c1e38e8bdf01c23fa22f6c59f265910ee383843b0d1e17b240fc23d0b11206e2ee831e90170a3c1418c068ff307e405547e78a1e440a0ffc1ff04b22c3a0ffc10315b60aac0ad81ff152a4914440830f0fcd1fd642386fd05311bd696381f9071907fe4b481ff076e131605f86f5003107fe0818adb03fe04d40ad830d0cde2c34a6984ff098907fe19693890186037457d847103fe0aac0818adb02b60c343f3c9c7155519a649a88650cd11f7e08c94fe8fbb1be493147cd8282191c67844c5a81a2c020aec7c3098900c60ae80308f8b39140184011802200c2325c64b006107d60fa803086ef0ddc0184281850200c21a2c345006116162c280308c7b18f401847c18f8a00c23ded2b500610c0618080308ab3156401845578aae00c22a8c55100611eee7a780308f672d9c01847afad6600c2237c46f00611e5696080308f234f4c018478bac2600c21fac3f500611e0eab680308ebf4ebc0184759acd200c23a8d4b70061194632880308e4b4984018471f9f6e00c21cfc39f00611c466a6803083ef07dc018449d893a00c2380d52d00611bde94a80308ddf49b40184323864600c231ac635006118ce3198030841f083c018419d833a00c2103c20700610836106803084230844018420b841600c205dc0bb006108261048030840308040184205840a) (q (ReplayFast.packedGroup 6 0x4e123e7c7cf0645243e7e884ab00fa2baa475c61d1cf9238e1979596817b02f405b8462885b4b2421694f691c3406c0728fdc918b1c5c2898748918300cc6b848b7a94e32ea456c1891b820ee2450c1d7037e3d7a0e5c1cb20d5219e112805e8d831b04361874290c30c341858b2690bf11f407e880511a6236a42acf2903be41ca422d133220e072c7aa4843a8ca2eda40ac1c903be3d1a407c5990b2e165490847c9844e017a3d8c25d03fd1e4e0198d508c2b185430482168eef08f410b443d828210f224fc099093d1d4e26980188c33050400c45fd82421c022b7c2250a31137e1128351845e0be218ec56f1afe362c2088d8285a7186414483c685a31fac182426d841a555a10cc26d043212b414a826e84db09b410c84ad28e60a3c380426d843209b4256828904df1c04a39426d8a5a09b410482fa84db12b410c947309d6137c0a087c90e8d0866296875304320a3c14a828902061ddc137826d063a0b44739945b05a610643c98d6e85a7326c5e782e115e90b463a98219051e0a54144877704de09b418e861b033e061c25882d30bfa076c0ec81c110aa238c2e8831f06a20b440fd8d4e86a30d446aa42d19b22090c16845fd85a609bc136810304320a2414a87530a5a17f45d887b10f27081c17d45fd85a60ec43a98219051e0a543bb826f04da0c7430d834306823aac754859f0bfa05d43d887932572025411d8da685a71d4c10c828f052a1ddc137826d063a040c16982070172203c2fe8bba901f040c16981d90bfa326c1528eab108a34fc20883e91d5917f61a1814d1bd10b4e2fe83431d5635dc20c82d28bfb186c64d8bbb03b607642fe8d7f1d8a35141f4856e8bfb104420c8d831b0e0fa468e431d82063a547358e971d461dac15280b9040e35d420c8c9b05a7095c5e742a59b5e0c12137c52d04320a543c2818709620c8c14785f3108909b610c8289051e13ac27682a505a20b4c1368235017109b627584ed04320a3c14482a505a60a843bb819f052a1d4c1d8818704da17f47518e9d1d1a1b3c42f826f063a203c74f884d264909b67428e731cd239fc36785a30c2e09b41378d6f111e203c04b803906f2213420981f11d1239dc2ff88c48bfb0864144828f054a013c40a8eb30c2e079c27584ed05a60b4429584b3048202ac2fe8842908b13ac26f8746902b0a8402788151d22185c0f384eb09da0b4c168852b0966090405585fd108920561a1826d10290a9610c82890a5a0bec3bb819f02060864144828f009e08247598e7f1d3a3a441a18861054a38ca430c4b1096607da42fc4e909be0fc403293a6908b34d40738da4908734fc0738da68eef086414486198a5a080417d421984320a2c29682fb0c3205522f8c103153d17b6359952484330f1c10c81550c323a1475c81031ba617b46aa85f105063a8c0ec813b06862a7a2f8c52d05f517b61e382191d96055430c80b91d0a185c777859f1ba600f41d881871c9636d4016884b256e0de42088ed907d23b949c78776878f08340aa421982aa0ec41e38e731b7e39bc30b82191cfd0f1e0aa86190172012c0c3852d09d2137c1e38eab0206185c0cf87851d8e16743b585f124a223b4966802d1b56392c2f683ec8be3097412d8bba8bdb12cc27484df1c9603541f88d451c5617c442143c782aa0ec41e38dc3284a297c44792cd030e13a426f85ed07da3ab472580eb1b4d17b630c80b9030e12b427484df0206185c0cf8eb30ff600b42f88da71c960fc21e3c5a302aa186405c804b030e14b40818617033e0f1c3c2885f09721dac30188451c96365c016885125ca17b431284110d1e371c1f48dca908b12cc27484df07e20fb469185f101ce365c06a8db91087070cae38bba8c331d4cadc43c782aa012c3a983b1030e14ac25684b30206185c103819f1086392c3fd93e7078e0fa430c80650eab02d40154619817213a427586190bba353a30cc67f0d563bcc3aa8db6878f14b429584b1095a13a426f83eb078e1864352856111823b6a421c103095a13a426f83f107da17c43fdc7fb04ae096c65547fb976a09745ed47b18f261064765876b1d551e4e6bb876b1b1d1e06055802a8be31a9c2f88d4e8eef3b2c777859f1dde1a3c6da87558c0600b442892e50c4a238c42a81c525411d4e0c3852b096213ac26f8141087a155c380828f052a17cc3a346e388fa2f821e2c1df07891aeeb0e95148d730f0c47091cc8d470eb406d84588ccb241c0434657a38e07248a54605809e012c0ab451989da13a4259894089a70e8c05f42a7854e085208fc8cd023d0dbe19e919a86770c341a4888111124bac9a693c725010796283936f2ce5078e18792451102271a0f0c0a929d2085a044c0610111066e16e8b9282ff3a949a98b9682531d543d8836f0f01047eb0792f709a64e4a02ac5352dcd005699e8348801f01d419d82e10692220444292eb26da04f4086811f09b61e3c3a6800f1abe05440aa97030082005435d817c801f0b841a4888125d622149b6811f09b64b540958075027a0434007816302b602fc9da8b82801f0b841a4888125d62214422807526da04f40868883023e134c26d812b02521e3c28c87530f26181496a8887100a49eca59865900aa044432b84bb03361b8c0bf890f001e4b8c3fd81ad019e078c34380fa833716942cb81e482ff1b8c0cd890f03c2) (ReplayFast.packedGroup 6 0x47aa044c52f0f0900d688e91c703764cba004c001045a47c2000c00123ca002401a8ff5011203bc9828f96811300d47fa800123ca0394819403580024794004820d232a00d40759032806b002402580352b123e5a01ac009041a46544c88001806a3e5c000919501da3fd4004865301120654103824a832b00d47cb8001232a039c819823b22d602248a596451076022e6a393248113431c01a8f97000246540768ff50116053482d8103011206548e3813b153d065600480351f2e00048ca80ed1fea0a448f9808b218e040c044814d028253bc82d9455176a12e48f0408b806a3e5c000919501ce40cc863824123ba00240768ff50096035408184610682471c8cb880b02f900d60ca914b011601840009195006a45ac30381750012011432994431a5e0ec41ee91eb12b247842cc851c832b4e3c004408b800200d48b58009008a46540449033013259748a5951720520ec41ee91eb23c216646b18d7911c900d600091950012081c7fa930501c640ca000c009040245ac3038009041a3fd404b81f11096213c96c87f701163e5c00092dd218e47d40458f970c0e00241068ff5012e07c442588e90abe0224a9d8e3d273a47841d891eb0b320d52000c089000200d401c87ed20b647848a583dd2a7d022e004820d1fea022c8a5822b01c240ca045c089001208346a580971fe902260449033011600241068ff501ca47940458195011240cc004820122d6208c42592b7041a3fd41a68065011e1fc41d883dd23d6478432b80390b3206b64c0837a832b00240458089206608347cb80e11fe9022e0449033232a2634004808b0096194c1038dc881170224819919501c63fd2044c00901123e5c0458195232a25fc0ba4195801202247cb808b0456452c0e391c700123e5c115914b00b617ac7fa8225045e45ac8ee8607012e07c442592d9035a0ab42d5408b811608348ca408b809607740e191eb229601ac6d8966d01a902269828009a23a110c004808901163e5c030819510ce087a0caceb31d6a34bc8f581bf03aa262c8a5408b839e06f44bd40898886002404581951f2e01848ca911d255a47842d38197106e22bc04483b107d2358c8f541958d0e06548a546878886022c11b8216832b022c10f9195001244740ca96448bd7171c34345e988c2465a045d11d01163e5c0048443045608948a5805f05da06562f4883a8117110c0308009011647ac6978866811744742cd8443032a20b411582252296193c8b540098886447432991e5132a3e5c030800910e62664b77899720b647ac8f1803b0b3617046058837115e17ac1d883bb0116011c8f04999888626547cb9703043d21ce88e8999232a085c0dc8872933344744cb91eb037e1a1a4cbceb31d6a089402f80410f450026221911d238e00240e681bb12f74654343c22b229500268e3911d0d0e416c01d8009132e110c11b914b223a20b4971897a80134474343905b0076002441689968d0f110c4ca8f9700c24474021868723d62664416808b07c64ff24ccc443238e44749718009046e452c4bdc1a912f5002696692e3088645ac10b822b0012452a343c443132a3e5c8f2911d0b3617043438e17223a48d401b97031fe9265e0c9911c932b26448ca8443223a08ac8a58995044a45aa4cac1bd0066193c4168192932303cc8f2498d81ce3e5a2f4c82f1319110e81984430bd23e5c0739194931b377c0cb91eb25be47824c5c3e7238d17a62219195206617a407591e48bd3110c8ca9033223a17a48a5805d03721fb441d882f032e47841ee808e8bd3261c0208443232a44742f4951723d60ec41ee859b03a2358c8f088e7007e5922221c987206644747598eb5131a3e5c020820322d6208c42592a925b2110c8f2898b229617a4a8b83e723d60f748e3859b23c20754695498b9c1a06fc3f891ea888726347cb8987040645ac819882310a222e422191eb10964b649548041223a47d44c8951707c6262a4c8d033229638340dd873b238d263603a9033130e44747cb80e923ca080c8b5882310964aa46ef91eb25be262e17b91e0930f07cc02f4983876236f22d5c283238113962d5851e877f0efca3984e51cd92606148828f27c247ca4bfc1c310e708dc8a5481b89d6206a40ac36d0f091f5640a87d48a3721cc28d47d5aa421f547d78f4a8fab075c3ea4319a1720c64799497d9f163e1420c8f0292630ec449849798d2242b2309c979245648a434291b6884f109c3094979ad5246ec340868f237925de83390690d0241924bac277053125ce2bf858b0c9225224b7c0110a5125ae5fc969b06911396272948c92d305b4091815092cf496c5c34965847e3faa036c06d09f50df62d5837c92c716a41be496195ba2d5c6288cb30cb632ea4aeca9f162e2ef45db865b173925668ca91eb0d1247c205bc0b712192286a8c8e190d02228483a49519b42104c7a491ce8237046c2e2481b89d212c440d4815aa42075440a48639ffe3ff4340900090b7405480c8681202d053e05d8051029d207e431885b076d146e7c48e991e950986688851b04c1114611f881e875f16b4988406d80da4f0c22883ae91eb00e42cf841911e909963a7862304c9123622a848c929f0a5402f494b803a12cc08295ae9293061c0c58216928f57cc2984945803a0eb499484a0816f02dc0a949418c3a55c401549198a26)))) (q (q (ReplayFast.packedGroup 6 0x1096081825919160d5c1948b5c881b3a4c16e812b0cd10dde05d875486af33741558c5903c62f0a1aac2e72bce5a040aa81fd83fa24321a3c2ad06aa0d1c5ae4355adbe2a2c5b1854102c62d7a1a3d6a1119a4bac7498346869b040cadd434784b22d8a156c103055a332464396df199e058c1a38b5b003205dc923814109410d1e0818c87055a332457196df199e058c665825d234a0d1a156cae302060ab4a068cc7190e0d345ad8565199e0ca40d28c56855b503466693cf2c1e040c666834d16b6321c46692eb0652315c74982ac869b09646678ae30cb60d1e1558c56855b0964667429985ba0cea137c12b24f9099e14e8733052d03d605a80f482bb166c48b88e511ce4b344178d1f0006302a0a5d15d0782453a088c10317662c5c1a78a9e81eb07e410a40d98472085a068c0b501a21fe2063c0211756031cac58bac818f040c5ce80211756590c0ad807b174e121c3ad866f0e4a07cc58a966b056e2e8c5d0853500aa233446794dd2cf221fc32980c30d760fdc0be815102a61f7414482110f2101ee0108bab00f619bc58a407b820601ec5d08a9d00422eac5ce89ab2dbe1f0c5d6816302b605742248ba5174657e45cf808f2b42513a03dc10300422eac5ce875f02b601ec58a96df26f22eb42458449174501ee01096d5175500860108ba7018e01ec30c8b1480f7040c0638021174e2e7403d815b2dbe2eb42a389ab08922e8c0a08cf10802191431a83b90756124a063c10300422e9c54e8b9d00f6056c12e96df175a1d9c4d58ba10c465bac23f8ba3018e194c0658b15061e0364afc848f24d2522c061852f080e09240608075045e33bc98740d980f6056c5d08021174e2a7423f8b9f011e01fca0687af174a0e441b98f5726023ea2065c03102ee006406e80bb0b19031e0818021174e2e7403d815b04ba5b7c5d689ab1bba240497594dd123a2c54184875280f7040c0108ba7173a058cb6f8bac8043040c5ce854f0a6e008458a80cb018e2a74b3988cd27d6098c5d694dd0ca605f438f81f31b9201ec093850701ae551c1a18f348197040c0ad8b9d00422c5429b89a9135a0adc12c8ba1175a0154311847b061e0d5c46688cf11a2099c291814902965374b3c887f26da2a7432a86590842106c28380cb113200e425c943d0fc500864d5832d01b22eb408880f502b6008432e8ba301ba1ebc30840f584c607cc3a880f50f79044606c8bad0e9e194c010815b0ce22e8c232875f174100860818b9d153a59cc19688d3120a141c12e848700421a5c5d0861b03e61d440a087010512017a06cc103173a2a74b39832d281a2e944698905119e49ec2838537127a582c423815b0ca6097424380210d2e03645d0876b27661c02087c141173503d63d78279049e03541bb407b82062e74b3988d9111657a403d40cba81a2e92063c103173a0c3c9f58bac80f71d3ca068ba509fe583c46c93b1111623449b693dd119e49ec46692eb09aa20c448e84d701ea01ec5cf937f0906305c0868701174101ee061865309fe20c4385870d0e1214dc4d489ad1012494c36e8ba3097e12ec13380cb018e197c087811100f503d6a068ba509fe20c4385870d0e1214dc4d4844b173e202436e826f097e12ec13380f5022218042cf8419185109be081940d174a14cc2838b9d0dba12fc09d834881b342740bb8ba702064664737854d173a26ac54e8507055a460414c940d174a14cc9248347119e0c247bf80d920aa04ec7b7826f0dba1be4398872305162eac33287710082186c10f426f84de0a7a06cce6f0a9a0a240a68107023a085410f8fe7069a0bcc3078f6f1e2e14c407780d9014a10342129192855b040c5ce82d90e661cf46f98eaf17490a66081854d23320ab40a6810d153a141c7378b9d024204745d288d50a66492436e8347119e0a64184927b097a0dc41a68f6f1e0a3c5c03f8167173e154c4e8434da74e56240999388855b2a747379055055a460409d829705363dbc3988723008a1992156c2ad0e664662156c29d281a2e94137c26f1dd507460938a9a835b47348e984191b4106ae056821e832b00048f7868123ed063e592807d152d05ee17082db159505c619682f881db08542198216819f532406a8170814338643ba87aa80bb1fcc53d40098b3606fc99a4001801246540ca903301c63fd40a08195206600248ca80e31fea0284103916b013203b40738f97000247c49ad91eb218e063c8fa86ab0206128c220938f2296017436688410ffa59dc06740a1800247c40049195032a40cc0718ff501da085c0508427223a431c0738f97031e47d435581031d663ad40d584a707620fa41ee814d0a6247ac8f0923920b607443e895930ef205ea0d5c009232a065481980e302823fd20cac00123e208fc00091f1031e03b48fa86ab298a00240a08174831f17a4076c00123e200248ca91e501d640cc0798f9700c2063c01ac23f042d002600091f101da00d47fa8009229600048f880e501c247947cb819504024d6c8b591eb0356195c047829107620f7440791e1007206b444792cd262506ae00091f126b647ac2e1916b00ba06ac41d8d472625065600087c923e103b61199032806b00d47cb800123e2089c8b580092296083488e81bd04664cbc81940358012452c106911d008200048f8822722d63acc75a8233206600d499781bf0f46) (q (ReplayFast.packedGroup 6 0x1fea405c10310852026081881e8ffb040c8c147f982063f5a390c1030e411fd60818d648fe7040c51747f1820628aa3f6c103176d1f8e08189ae8fa3040c51347cd8206255a3e4c10312a51ef608189548f63040c62947a9820631423d3c10313f91e8e0818c9c8ef3040c5d847758206324a3b8c10316991d560818c468e7b040c64c47318206325a38dc103143d1c360818c9e8e17040c65346f582062b5a379c10317651b460818b4e8d9b040c62446bb8206328234bc103195d1a1e0818c4a8cdb040c65446698206329232fc103196d196e0818cb28cb3040c65646578206326a32ac103177119060818b168c77040c5da45f782062eea2f5c103177917a60818ad48b57040c56e459f82062b622c8c103158915960818ade8aa7040c3e84551820628ca26ac1031975134e0818b52899f040c5a844c982062d5a253c10316b112860818a888927040c655448d820632e2232c1031969110e0818c4c88471bcc18f4375921a055213dc27b05f50d560f98214839754640eb81ca868f252421a821a867714548f64219895a086448840058206001219bd5490d6e3cea198c3ef0041099e084810504cd0c063208020855b191c9ff4299880209aea45802083eb178c9f6407b82ea08542da8648805f0cdc1738374804309ac0fa807b00420964670402180420a6403d802f0ebe5b7cb708b63198a0ab41558c5f20b2243c18584ce853301ec13596df15d509ae12c802f03ea01ec135402183ea01ec0178299066233842358020853307d403d802f2a3a1d4c3dd876104d7008467041f584b207d20b7c16f0176055a109c0c30b11066e0cd92a683eb0aac03d802f18be07d41358aeb05ba04ac109830b04ba0a64086870102aa054466280ad286e11fc66b85392db6338c3118349263a48644414299805e01ec57582130556317c18582dd04ba243c00a421380f60aac62f802f03ea09ac57582dd148a2d8c00c81770f1602b426980b501763314184858d08fe09740618c6d01f107d603d8aeb00f600bc1558c5f05ba04acaa98bc682fb040c0be81528107186c02f407b810601ec71b821315ca0c0454581f504d64e3429988972bf5084e041964300f638dc017821319a649e49da826b034a056a109c02f00f6020c14c96430f16054c93c87dd04ba084c10890a28533020cb21807b0f1649e425341f5810601ec93c4083810607d40178299088601ec0a98355248e144c3c58ae10c4614f43d884a102da256c2308151009202b408c890d128a06d4563870f061a3a4c95f89330d2e21fc30e86532c0210820dac71704e60b9c3fa81b481070aac04141b582a20464024816d05ce09cc38b837705b616440da834a81070cec180807b02a204340178b3d0106031a19dc1f500f638dc0a8810d005e3a4c16e893526da4d9409e850317810c0603d82f182a20cb4211429980f638dc13581f5005e0a6446692eb05563a4c081807b06aa1e243e8878b04d6056c62a847b094e43a214cd2492ce62b920fac02f067607d4135807b005e38dc66a84ff1482337c574829905e107d60178ae91482337c0fa8b61234a0bc605e8c5c83eb01ec0a98a41068d01ee1aa807a826b04d477681f480f70c0403d802f08960bc4a0696db19be119466981850c751196017825d00f5112e13c8356860301ec1808355805e0cee0b1802086031ec401742f180f600bc0b1817704ba2d7a03dc2ab00f50b6e16d827305ce0bc4a13855106010b6e37a92f480f7040c03d827902f901ee16d802f02ee5b6c03d8b6104d22cf203dc2db005e469403d833385c201f431b42db805e2b1c16d81771516078c55042db805e5034572826b271a0cec16d8aa085ab056c05ec35505ce464405e82cc83eb0ccc0fa82d50e361322221c16303fd1096155815a881b04343804357820605f2188c153042242b2017c279005d02de2ab9446805f096408180b7191e2d2c648831104d600bcb4282612ba102de0818b4b062209ac01796850ece1f4415b84a702fa43a2017c1031922590c647835702062d2c188826b005e05440868a1b281a02dc6448ad31252122462282d92d010d5e0818c9106222d2c1358c8504c2573a188c10306222b4c50d940d1912140c1ab82cd102e3114b888bae86af040c18896df19220d5c5a58a1b25364bac5c782cd18890c46188840d0cf63fec27a9434881b040c2068c8f19221d3c188835716961094b6b8ffb018613dc74d887918891096081840d1922323c188840106ae2d2c5698547143619d433c83b9084a4a241cc88ff191212a4281949d0bee3112212c10319221034647874f06ae2d2c0618e9b188a08fcaf3440d8f9a0c46081831104b23242188c10306ae2d2c156875f191a058418895ce86af05dc3c5810308d605dc9238a1b019612821a3c32d09a50086155940d2c8609ac0108347127a2bac66b8c5f05ba04ac48793fa868f0d5c2068b61068e19b45b1440d8616598c156866d15d6243c013435798be2cf43b087130f4e1ee48a086530f520ab2010c26b2c86503413c835718ba2b1c59e8507024e0c3c368914700410d5e387830d081a0d5ca69440d96c2196c5744357add213fc5724279865a547419687bb0ea214bc13c87af01a21232135c103191609641ab8b5d04d619bc66d426b8206322c12c835716ba0cb45738cdd084a3164206826b0ea1) (ReplayFast.packedGroup 6 0xf3c01043cd879a00821ecc5fb00410e161c2802087030e040104389871200821e9c5f300410ea62fc8020874f0f9401042d587a60082166c3e300410ade1f48020855b0f64010429b87c2008213bc50d004109ce1d48020848f0e9c01041ff8a2a0082042c03b0109035e12c80d682b759cc283812b05ba1f9206bc0d703fe0adc28182d50926091c5c1815b004201fc21282dd0931056e13b827302b509de06b82471706124c16a81ff056e140c16e849900fa2c8a139c2ad0a22091c4cd82e704e609dc8884273859a035c1238b83056e266c3a681fe848f124c16682d5055a07fc15b8503048e06140ad82730a2212540a0829b0dba22fc30d86e50e020a3446b429b85ce4444a8f82778dee17cc2fc829a84e70adc15682d50926091c16681ff030a056c1738513004201fc2a3814104e609dc36e8919081b157c0a9427783fe01fc29d8127081a2ff2139c53b024e140c25a8701021a04fc5fe88190dba49ec13b424781ae07fc123807d17c9091e06b81ff056e140c16a8493061e049c1238d07019a18da123c2cd055a035c15b82d5092607fc2818533024e49bcb33865329ba205c0a282d905ba056c12382728a670c3c0ff81270a0600842998d070caa030cb6b865329ba205c2ec465583fe049c2818637ad1620949b685d9a28e2f92299c30f019a11b4b16824889270b3416a81ff170a124c1708be689271c04155810d02b62f9c185807d04ae0052166c49317ce0b5429982b703fe0b340ad8493030a2c8a299c49301ae2f92166c493137e0b3224cce930256504a249c2d504ae07fc06b849317062e143a787d90849124e16a81ff056e140c12b807d05c2049c31b8bf914fa0c2c166815a891b0b9c24988c485ab0adc0ff86670caa12343f88503283e0b52249d4df12310ede4d292450a46228c2ec42b7856e503424942b783fe0adca068d1317b61fec19942b7a81a2de2156c3b7055a0adc5c280d7170650345bc9249119a4bac7498424856f0edca06849914ca344c15b807110ca098416a4499876e0ab429984ff2492236444582ab02b60c2c44b89c717cd0ab624683b701ae197ca0684930cce4c3421240d784b21d6c06b849903fe1cf446682ad0f864ea239ec48d276a21f2156c3b7247a4a9c39e84611012050415649a387564cda06bc499275607fc155815b1346009e16e830b024e141c70780d7004d268e3e183b68933096433381ff170a50345bc89a3034a12624d1d6db076d26869ed884a91af07cc17d484591ae3eca3e9c8450fa6075ca6b499d8a5e02a417c427384e64b1c9c389d32aea08dc11c845e933313a4ad8449b893600820d5c61b0355262e24a80208e071c0c78380e51e311c0e07480ef1f990fbe81a8ff701c23e72047c08f008e0fbc9ea87e10e06498a1f7c9a127aa589208ac03d02290f0e11b8fea877b0fbc01083bd0786262c7b943c387760f0c7b843bd87de00848d48f75077a468a382d47313d61c12487c42f2cad235e90d83c1241921ae21887e090b348a47dd83c12425209e27693888faf1f5c880912d038e1cec88a47d783a606f48ab873b228918561f7890e891f123c010458b83f6073a2c3c50910d612f2223cf1d0abe3c6a1a0c0cd2942504422388b506824ec464a4581a28e3d8463c419f833e18e410b4281aa3a0a020aed0a321ca4384848815d20e1146e17b834b9c0620b20e7c2150b02162c10b851b0af60d2c305860d0c2a17fc0a884e1051a041c1bb80051d5e368c29884cb017248dc42592a91a4e073c6eb451b8a36238c10b82150c66161c2c58581015a186c23787d70a8e15242a982e310b11f5e10a80bb01ea16042c58587042e11bc306860b09c2146c31986150bfe14c488184e9096602e42658377128248dc6d1884b2552235c251855f1c360bdc6a281cf904e0bdc0e787d691af13847738021197a001c1758081104d146e0a08214878b146c1e28e3f11ae3d424cbd0e321ca1a148514979a1d225e487b49959f6a0ef490749919cce0082231c19d08c5263678e903b078241120a5c14b1ec5262e8d083c12351143e28792d302452606104843e884f427479a81dd2189028e051842692ff244cb5c43f187e200824bdcf3501e6427224bc49700412586afc802092bb1e642a9451d8b2a14724adcf351e5a3cf47a18f3f0c061a3c312449f807e127a4acc21f0b62192a226c44d0aa5255e11b91848b87170c0df94d892ab1cec4a9c72f053d254616c829e929f163c1ab44e789ce0e34b624945adbe159248bd32105ed244610b81e10ef614c2487c3c1004111d60f9894e828f11d453583730dba051a25bc7af02da12da47fc1410c8e087a28bc5170756030429793368c97087cac8821485b73ec4010429bacda09cc16d834a84ef0b9ca8f86f72222050447f83712d9a12f42f9810d0c9609dc14d48ff8282292c21f93cd0872509c2ab838d0a56173a45fc74f081a22fa3a6c2730a761bf4b3686dd02821c043d7810d052a0b6cab082fb00be35243a6861b294523ce107843e916f144c0da815291331ccc2e2488f97264a9a1d2c3a50041220e9fb802090f314440104873ad6a0082312c59d0ed623cc3124867847e08cc10a46b98d724742423d1d1037645420d6c9510359210e13195c48207040c45b484182064bc2418c10312c1207e0818d60901f040c4ae47fb8206))) (q (ReplayFast.packedGroup 6 0x18e02281c520f6071c84d4045857a023410e80d705060404022821702ea16bc0e681c11a5e09c412d80631bc6313c85641c183820734046821d01ae071412181df0e5e42b20e0c1cd008a071484390a7038242ea0efc08d0506087415e8045042e16bc06b81df0b960c4c16681cd038a090c84e907b211a426c85590a1123e180c2ce876b185e18a482688ed05122084974909884871a4484181c1216d0736046873b0399077e4cb8e2121521a4487941cd808a0a0c046873f039a0adc12141cd811a0af40228217050637ec0ef4045843a035c12d804482030714046810110ad01160228617039a0faa022c28305ca0af40468215008a0adcac4886c8507087406b825b1e5d087615e81c50cfe15a410e8f2d07ce3cd47978f2b084e070430b8f331e7e0a441a98f42843b0af40e2808d043a1ac435281752e06093210ec569038a395404682830c2e1a7431f9527057a425c7ee90e921f2437c209821c850719fc15e90cb212e43dc141829106a643ea2b4c2bd011a1a9c35986bd02ea4f247a244279df63cbc0788f3a87d7426c046873b21590f9e4778325864a06f40e1906c864b0714b8a907a857b26bc04682bd064a1cec0e693bb20dd0c964d781c51ca90af64d781c51caa26bc0e681c520fe1cec04641cd838a0af483d81cd20d50af60e081bb20d90a0e0e289da84e30714046873913b5090e1ec873b12f2035a0efc005008a1cb40eec9072a0d071604681c5048606e404681df230a081c0ee82831352266c7964243811a06e40ef9185040e0774121896b211e0764796424383720a240a841dd837242740ee81df201a461430b8207214e423404c8d89109a21dc182909d011a1dac856872f2155077e04685d1046e0904963963683bb02340e2c2ab1b2106e60f9808d042e16a42e88189039e10da080c73b1bf90236080808d032307cc10b408d811a04040dc971720a2064436341b9838a06e483941918416054a080c3250202064410489b305e906460808325032217d4121931683230404192808d03be06440a9820705ea090c38889a901720f9a0c8c101011a077c213819107d605d20c8c2070522256c0ee90eb21de0d4c849410183be0234192810105220af40c8828f209609c40e290870d1e0d4c4d7907886a7180c3124271a1d642bc0a98207212615a445d410185220af40c88617051e412c1048101038a3f6c84990af012e0d4a080d07d0d9e0404138882110e2095c17f43258506077a15ed089038a43ba0c8d081038a4312046c1df214a023483d81bf20da0a0c0ef808d214a41ec0df906d052242ac4d79099213a42344d686171faa0a3c04b8353209902360ef808d0506427404681df0ea207cc1218241211a42a44d58607214e17d431282912155023604690a503be414415e904d20da00ec0328d7d215241b40f9908d06964c22046c1891bc637940ef828f20a2019402183251b1a02340c8894b1d1e53fc764432583be0af615c82bd0ea1077e4d88325214a426c0ef88e91e5d26ce12089aa936326c4a7890b9038a41fa4d8d0a52af6426a474c325246626c484e908d11d20bd414590ab136626b685388bb0ed60b42474c04500ca541c8468241048640348548823109623a44d689b38c2e054a4d6d0a9214a170485385f5135926c691989af840e054a192d233135e076c1928045038a36cc83f49afa46642e40ec81c11e7a4e3c84249ad8b2a179a4d5c617271e46124d4c96b05ea090c12089a9271e1b1e437821487cf0f9c30b843b88761b1a4d4d185084e414414886170bea256c0ee90ed21de43ac303862492d70bd41938711048236444b5899b1a4e4d1a4cdc08104b6223a4b5d18512d60764073900e92d73c3479a8f33262607344268f2910ee185c18295490e5e3d12363c6c701ad24ee49d888b2781259e13984c4911f0f6406b45d987a61762092c50704ae0b84953888f11a22364184936d2762451c5678c7880f3095c17084832c2e2e2c44788d9024a0c249d880792711255e48c80432681246617283a52b12021c22c852b120d084e0aa80ad017602d41098ba8917f0f94047802090fb269c0634873931621ca435c2771d5d20960ff83d905ce51f240cc4010a1920260239531059a506c3f8d5070e5251e23f2c53b28b11f5e483928d09f51d36a3995290fc11cf61ab81508a2b177c28a46718ce2035a37bc3c107e11b561d295648d7318fc06b46678b6e0e522bec1ff0e2615f437e83a90e81197e0a083928cab098c06b463792d60d242688fa68bf70f842fcc3a507c917ce2ef8f5b07b10cce12b8332866b0cd406b45d9848e0f922eac5df07c914ce1d2845c8a3b07fc1d2802081af09e406b451586e20cc2288c2dd025601f412b8bf8898b008477183e2880b1314196951c81a31014068450d874a1162252c32f27d2525427595f4893314f4a2644958fae3eaa249c6b90661124627785d486d714f41b544518d1e14720e5c075039510960c5845087e7075c97343ed92ce13520f4c16d03d10fae110895687d3191c40a43678a720d9a159c04d10d500be159802e86fb1b541be43b1876212921c7c3b1071d0e561d8839487230ec41c8402187e600821f2c3eb00410f8e1f68020870f0e1c01043e1892200821edc3db00410f761ee802086ff0dfc0104383870600821eac3d500410f461e88020879f) (q (ReplayFast.packedGroup 6 0x109ea8f872f0fa90ec61ec83e10a3902de297852d0aa61d7422883b1016e109a228c52d14961b9402885b30aae0e5419d85cd04e110ae17184a3000d109e2a981ff24e101b639c87290b9e01b205bc3cd048e02da121c2430661047608e93892a3a1f7a209c0d710ca121c52743fda08240f4340903e87e71aac22983b087df0e94247881904663fea1f5c203041a0afa1f3c46707f2106c46f887f0732240cb2c802081d71f2c07543bf9abe10da1b1c879074a13121a1d6e101ad0c9619687508603021c010419fa78a067a167c56128e221e2075c2630a26126c1ec86cb0d92182433583630e822e6407584ae857b1c0c1f74271848e0082121c4851089076635085b5085e1c14a9b41c58c261b1406b4055838602ec0a080450006090c02a8bcd08e22f240e2801d03b2187449341d983862f342388bc9090e09c406b41c5874a02ec0a081c480ab000c02281410386090c05d847d08d22f4c1d28055038b07fc4b48087098901560e18045000611f42348bd310ca050402a81d90176047c39d81c504e3018436a41d983b2070c0a08045000609c45e68487111d09c600183d910c9090e4dd847d1369076605d814103b24fe41988243031a15fc0c395410fc1090e1bb8331028225a4abf947319e5076602a8141038602ec13981c503b2077e0ff83e483b3007c00180451016396c02a8de3213a379408f808f053604ec08087230f3e42ac2a9876b0ab2429a0e2c273003a42946f28003124e0cc479780d500d223f483d83bf214e0fcc836411f823e0154856415d88f2120c398411f8caa09542b38003090e11cc23f878b149e1cc467381d90a0a194c08f820d016a02ec83b8233045a16348458bcd16d206ec33d948919f1047e11988e081ef20641d288bc81d716cc1f24003a1d207cc08f909101d6011407b8003105a4b340ae946f045a21bc872815710465bbc809415d838a05720ecc21102a50716001882d259a03ac02281f3023e41c484881bb210608b4872822b1046404a001c11f20e2000c17b90d881ef03ac08f907100063cec07b81d302bb1cec85b4117900e03e2075c0eb03e6045c18481cd1052491c2a94117822e428c866815d046243920aec11f20e2000c86c81f3032e20b4848864f0452420a08bc11f03e603ac12a8217042a045c0a09247038a154c0e6964102ba162cb7c41cd8612565a0e2c11f20e2000c86c85a7007e430c3b3950e822f03ac12e80d681d7047c0f98263008a03aa046c217086a0852001c0030282023442787f70006103c08f907103e642449598fd8811b000c0f99091011a10d44618fd8811b045c87140038006047c83895271e7600cc04690e30b4218b441692cd022f07cc45d9090811b000ca938f3b03e6047c8389091011a08447ec80e1202608ac84186e904664392001c08d023e41c4870859b03e6424486182630006017c7ec85b3012e00dc08b862d105a20cc966887703e20c142ff87670c91045e08f81f321c2098c06b8117057e0c0487481c184b2154a001d0e104c6035c08b81f3023e37b46f7821121c61a0487290e900060afc21583010aa61e64298410184e6241c010400384c6084487180d721c21a0487281c1009a1f8408081eb21d207cc08f90712122430c18480030ece565c2a94003860a21d443892a9259a000c98441c183e6047c8389091218616dc873876b060a21d443892a9259a15ac001c0031b11045e08f90710b36430c2f28117009a0844871814107260e442db84b521ce1dac373931e822f07cc08f90712122017c7ec85b32a7a20cc4098117081e4fb208bc11f20e200dc1c9838f00a2011c25a904f1e7601fc08b411f811a08340a941018462433207bd0e11e76185486c408da146015602281530282015405680f70202097406b808d179a159c0b187bf17a102360228153015a01540a080f70202097406b808d08f207cc075c0eb21d104063f6877903d631cc31d40f7808a015407b82e5258617c207bc04500aa120c874808d04ba035c0f980eb842e1ac434f815c80ab02340c8804502a6050404681c3015a186c10580eb01ae09743f687791016015429a90712122233c43f8791083e0fec1fe912081d701140a9820b0282023416780eb1c6e132a075c6390c5e070c08f80eb1016040407b89ba82771b8c5e7411fa0e243a486c86b10d3e065c2d390e128024392080c1ff0bb210da07bc47108fa2f3c5e48b2f11c62c6c5e8830f2cf2047a046c04502a6185c6cd808d0002438c85d834301ee070c3f686171016121c2388df701ae210c37940f78c2e438c0a084790ef102366cd804502a6023407990c3216e0d0c2f882e51e1103ce3488479090611b406b8141179a5b845e4408d9b3601140a9808d028207040e180f3217243841a1880a81e701140e181530382366c080814101e642dc1a180f72026354c01640f7808a054c0a081c11b36061c0e180f3216e0d0c3bc87ed11b623649d890e9016a181405680c32e0603dc39c90b70be204ec827890d0242259a079c0f301d6202c1a18f332e06403a0e1c8790ac507060a990c312f603acb819010811b02340a98101840e424407980eb1e5a5c0c805408d82a6185c2ef843b00c6023484180f301d63cacb819008811b054c05a82450bae249c2318d8c80c7180c2284045808a0c946cd8045038a018c0e181d920fd) (ReplayFast.packedGroup 6 0x35c3408f8d045a08cc7ac87d526d63c5201cc04b001a08340318f8512fa00e2031c06300963e2c006820d1e0616e43018053260e3c8c406847880c70a2c20780391f0a014c0258f8b001a083478185b90c06018a01cc04b1f1600341068f03012e00e4511404b801a083c006804b040a3d9202ec9a103e1012e0068f4b04223c0c04b806b1f121ad402586350c12182c3068f8d1a3e07bc06b80971a7a347c42787f7256611fc7c38e0719020df2025c00d0d6a3d2c1088f03012e079c2d8804b00ba19247c6840f27ad01ae7a5800d04223c0c01b85b10096166c316800d1e960844781809703ce20b441a92cd0fee4acc2078f9105fa19242ff81f0809714143b3800d1f16012c10682010b723c0c7b280970c0623d47c280530516018e14a8f7d101a3c8a025cf8b00923e247a5804b1eca017c15f8f9100c61a043468f8d1f0e028c69e8d391c49018e0248f890b2a1d9c00680d724a21b0c47881d925524c1c2a28f2280973e2c7c88f4b001a080c7818037009619fc36186ad1f0e3e3420a86011a59012e0248f89001a035c34082271f1901263978f90801b3db403180ed1f1a012c7c3800d1f161a140fe80d6801b012c7c38f910746018c7c8872f2a3e0034031804b1f0e1acc7c88d3d1a721ce4394806b0866012493f82d509f604140a680b50ce612d2035cf6d00c6012c7c38f911a7a34e478189d701c63c54036816706ad0036031804b1f0e3e44791806b081e10cc2178f031f0a1cbc7c783030b4612e4006811480d701ac7918f6d00c603b47c6804b1f0e1acc06b8f9104b649fc1ed8f8501a63d2c2f686171eca3c0c04b8d1f10964adc52f808a81a725fc045c72f1f1d01ae02580d31f0d012e03180ed1f1a3db434580d704362234025821700d608dcb8e406b8096085c446823700d6012c7a58f6d1f16018c0768f8d0d16035c0788f031eb2224c0a0846910165b84379406b8096085c7b68f81111a0cfc11d8f828097018c0768f8d1f1618047b6868b01ae03c4781888d040e3d940258f590b8e01ac8ff88b90cc211b41ec406b80c63db47c080ed1f1a095c6a99324809716bc025809f0ba201ac120828080c73db40458f8701e222347818063078a1dcc30b82450875018e0458f6d1f0e03c4781888d1f1206747c5843b01e600d41038f6500c609147ac41d99f0e3e247c283bb066106767b68f8901163e1c34980d71e6603c4781819d1e9618fc317863901760534791829f052e147c2df89bd07760e4c7c2419d9eda022c7c380f10c2e3c0a045cf891eda10d4045846301ae08243448f650c2e3e347c88f0313ae076407180970abe3e1478a859908a60fcc251840f2571022e21a8f890116034c7b682571f161a3c06b8f811f221aac7c682d7092e067497988c8833b17047c585950d1e3e043b58f8f0bce239447392cd115206746b4447985163df20cec295264a3d940ce86ff040e1d344be42d79f163db434780d71f221aac7c686010b82165412f955f0882198447d8f8b115235a46a3945512fa081c9928f6484bf1d7c06b40d387463e42045cf6d1f123e2c34780d7086a022c23c86ab1f21022e7b68f8b0d1e035c2ca8f81030e3e443558f8d0c02022c0f98175017612d4408825f0ed6214c7c792cd052a0a2c16b80d281173e2c7b68f81067e3e0c0458f0302ea038c11d8f1481171a3c06b8f910d563e342ca820702823d9404588e711f6358c9dc924e886b3e247b68f4b078a10d47c5868f01ae3e443558f8d0b8233b225ac3571e6511e67b68f891f161a3c06b8c1d1e6510d67b68d3d1a7210d423180d70d123e347c880a31e6614c42af87990ef6154a21acf6d086a035c231c6b71f2110d678180e31e2a1a244338f8c86fb0bdc7c2421b8d623e4202ecf4b1eca172c1be84e51f1e017410d8f152626212c95482f70ad63e1401b92df1e050df6076830784620bd210dc23301db3ccc076821b060e028c69e8d390a620534a76837d053d0c1e7b6821b0d4e035c07686171f163e442d78187060e172c12d825d0e5e1de431188150bed0e8e2af8f32860f0504076421b81da3db47c383a301ae1a447c586171e96086c207843504b612144c98f8484373db47c383a301ae1a447c585a9060e3e42076cf6d1e0603b40ba823f0ab103b678184790ace12d478a823f04363d94076842f012e3e1443d84628acf3db4781840f043615660718f148a0b1dfc7c844b59eda038c781421b8b521a74a9b84790c12086c2e58453274a1fa43da842a860f54dc3bf830688f33db478180f11f0d118e10488c31ec901767c3805d060f3db40788f03060e185c23143079eda03c47818f8f1f023d2c2d284790b521a7410580d704b60974242847f13260c1c7c28767011a54da23ccf6d08c73e2c34883a301ad01767c3805d2b5a3c0c119946880bb1aa406b847f1f1e118c7c58f810ed63d2c113805d1ec9118e35480d7044e3d94108820f1e063d2c01b856b106a11fc3fb92b287471a947c841fd8d7a3e4208ec49b01ad034e78a8f6510463e32055c11d0156062c09981fc815702ac08e81332a3a0e8c069890c8157118c23c80a9023a04cc25a951d133a02ac1ba44b582ce054a23cc0a92a360e8a179c28905e902a608e84ed08c602a42a6853105e60c92231c11d02665474068890c88a311cc2438af8816f14b43bd80b725a1))))) (q (q (q (ReplayFast.packedGroup 6 0x5aac76b82ad0112075c1c38eaf260e05441ab84af0b1d022612080ed079a00e410d80a304c6128c22f83f701ae04cc1ed83dd08c20dc42c985b30b6e0e1402f8089015a024c0e08195245a1dac4969135208e457c3c9922e81272f845e780930121090607683cd0072086c05182630946117c29780d700620f6c11482410b6616dc044844d048b48149048681240d090607680390436028c13184a30452075c1c382410699075ea2b82b302a9028e01c8215042e50342654031861200e410d81d70062085c10a85b30d42161426581b90146128c87e89a30a920db4703403183ae00c41848039043603b41ed83dd04c608cc11684a30cf6067c019d10b1ed645e48129139006601642e1424184c6086430840318062075e184951d093a1d4401c821b01da0ab40e6882905f214b43b181d7042e0854127824b2b32013406a810910d1075e18482f90a5e14b4414951d093a1d4401c821b026603b41e682630946566422f805f01ba036c1bb827d0347031c0a7c861103d00c6184951d0072086c07681cd10520be43b181b9042e098c11984a30a2e00c41c48589061200e410d88290372085c131855301da0f741ab823305f214bca60849d0ea200e40a8815302da053c08380ad0346422c7a29077203607b43d941b98b6615b20d1c22d115a16cc10b419f9052154a099c13301da0f6c1ee8039033e0d5c0e5413381da0f6c1ee8039033e072c01c80ed07b60f740cf88c70fa61b0c10c8d290faa06e41e682ad03ae08c441381a30e661cacac384fb02660ddc0aa4219844a037410d84a283af03b41ed83dd0072067c46387d30d8634a43ea83cd055a075c111833902d2154c39582bf09f6266425141d781da0f6c1ee8039033e231c3e986c30faa0f3412981a3031608140fc81d709460e0c015845500e5075e22f83b50aa61ccc044419f833e03b41e68229044208b411582630501067e01c80ed07ba0f6c0eb82190482503415984cb033d09061e182a6843300e40eb86b70321075e01c80ed07ba0f6c0dc83cd055a035c12d824503ae086488941d7807203b415683cd07ba0f6c06b825b048a06e40eb82191ef5075e01c80ed055a0f341ee83db01ae096c12281b903ae46dc10ccd81078a0b04399872b053a13ec084806f04f204e20dcc1b9048203b41e68219045608b4110822905030a04251845f051714bc06042818072086e0a0842f00bd08660dc82410432014407683db07ba00e41a283c51b0203d498382810312014407682ad1d5e0464486890f00de086a140c15329fa046406a41b98482086401c82630371091673d8e0503ae34c210dc72b0435090610c80ed07b600e41ee81ca8437014407683cd055a13ec294852b0f0a05b43c585530946515c33d857f1281086602880ed07b60f7401c814d0432231c1ab80ab0446017ca06890e8433053402880390432087ca25890e843308a40ec41cbaa32072c72841fd8442017a0f3c4ad28ae05520ced60302a903b601c80ed033a079c0fe81150c7206420fec039043e05542d9893083cf098c07641d981560d5a0d5c07117a22f343bc81a515450676076803904c60d12076c0ed007249fc0a0842f130d03ce6c98d5b01c236da076c0f30b66045421780ed072503ce07985b71306055408ac04d0cbd04060268141072103ce01c80f30282261a079ceb7072203c602680ed80a20552073c3f92be206ac20d40e38dfe199a069c2710a3d02ceb19874b01ad02760738fb881373b74745868b1ded022e1f080d6807300e4a2a406d87a60c7a035c747079e13ea031d5550e0100e601c870100a70a2446b403980d616ec0c3835b0072091c00280530432018c43c84f107a6040418040638282018a035c0390862262c031c70102a60a2419283568073014c2dd85fd072900367c0800d00723e3c016820f040208347c58f651e061dac18287eb2d8d0126006802d041e3e2c1008f6500723e3c7c0867f06a500b600682631f0200e47c78f4b0b4a003406b80491f161dac0168f8d0c021a043418f891f0e018c7b282031e0600dc316883725ca18a4207897d19022ffc1ed80512bc649fa031c0d700923e2c0168f8d0d063e1c3408f8900723e3c7c0876b1e96079c02f92df122e3e12016c0491f1600e47c78f810ed6003411382331eca3c54168802c809300e47c78f4b0b4a003410282111eca3c0c01b862d105a4b3402493131e29012600682051eca3d2c01c8f8f0b4a084478180370c5a20b49668097001a08cc0f886071f1900e602480391eca0034101815480971b0c06b404980723d9400682031e0608047a58037009220d43fb804b260e103c031404b809220d43fb80391eca00341008f4b04063c0c01b804b12fa018e0598095044a3c52024c0391eca00341008f4b04063c0c01b804b1f161684316403980963e2c0f3860300723d2c02f85a1009216dc031884b10a24aa497285451e46130c98382b3081e3e1c313868d1f221cbc7c4406380c6012c7c5806d106600b4035406d80963e2c01c8f4b0a8a0a34791406b90ee079c025803900be02b47c58f81001a095469b8d3b1b12026c04e83050ed21db4ab4852680c700e47a58d7b1ef901260258f8b1f0a018c2088f8700720034024806a80c700e47a58f85007e012c7c586031a5a19fc7c8872f00c501ae03186c31f21018e7c48f4b001a) (q (ReplayFast.packedGroup 6 0x35c6ce873b013506862c1892f0625063601c808d006208dc07a80652a0e0b3207ac1410e3901ae085803100660cec02a80390b16549c3f08393095a0f4c1ec818d031212bc18f86eb00d6035c39d8beb01360eba035c189007234cc03580f509cd0636085803100660e4c1ec87e1095a549c19d80eb00aa00e46b686f103421ca439784272e3e01ac2e2810511d60b8a085c055006200e40238051032a1bc40d0895281d700c401c80eb00a2144c4aa856081d7144c01880390b1600cc08584af0a8e03ac1c98395011a1d7c2b084ad03f20c4c39785cd09ce11541c695e303164b4ca3340eb80624de401c858b0066042c1e980eb063e06343f0864b03d61bac0b7418d807207cc046418b83e609320b7c14d2bc5042e0c6818b0266506c39d954081db0d842ee807281a7023c32540b38a160d5a02ac0ed0f060cb40768055009b00e409981f9006200cc2c580b3021601340a087e0816700e4099818b006200cc0239531072a1f8421d881b0536050447f863f0166151c257890706e902ce21d80b30aa6152c3cd82a880ab03b401880330072162c07a805501a6050408a9527011e09dc21d8dcf041609346d180df2dc20d32069c03906a901560858141006200cc08a816f173609dc01c858b034601541ab941b03e6085c3bf86490d62034c14b410b806200e410f810b0429068e0188141022a05bc02a8b9b06ae1ccca0d410b841608ec38e40ed806200e40ca80ed021600e411a86c6821700e4018819501da08d40998033011a0e4c13b82150b1603d40b78b9b021606762e88270821712b40c4831f0216147c36981af0e225b0a085c18902460ddc0db8131058a042a0cac04d008e059e10a82370e3903b607681670072085411b80311b660af20b3c031006604540b3816f829a01520b3c141006200cc5cd87e1022a09dc0c480390b16108c2e88db304e1053e0fc808c81db03b41848189007203d4055816f0e02153401880330b1607cc41480c1042e04cc12781ed0c9214b43b18167098221a2076c0ed0362053a076c189006200cc18480cf86b60302039c36106bd00ce2d985ad087500c607683db0062126c06b819d00e6157c06785f5019e00cc01880730abe0674076849b01ae151c1ed83cd055a11840ca8189045208843a981b9219e0bd40fe84fb0592053e0638259029d065612a80cf006201cc2af803302da0674076849b01ae123c4c5854707b60f341ee82ad08c200e412c840502a24c1c9318195219e08bc193885b018e067c87990eb1e7e41d487a90870b2e1e4a0cfc0d71c865a9c0b08aa50de609a45ea419584b207cc18482530182037c29681370345033e01880730abe05b40ce80ed091e126c4c5854707b60f741568039019e03640ca8233044e017c17a804d031a14640a88947260e174c1428746832b00e40ce819081b308c43bb40cf845a0362019c03301da00c4039855f033a0f6c1ee803903e6085c11681ca806703b4018849b01ae01cc2af819d07b60f7401c88a1033a00e40c882290442394c01880730abe08a401c819d0442017c02680cf01da151c1ed83cd07ba0ab42308195056242cc16087330e5613ec03781fd0065065601880730abe065411487c4832b00c4039855f045200e40ce822100be013406780ed0a8e0f6c1e683dd055a065417a81fd09f61cac39195490632074c42a419585ea07f427d82c92b2e040a039c19d01da00c424d80d707b60f341ee82ad007201cc0cf81d704361f4c115822904421f4c0ca854713120c5412282f505825b7c1438787219248b49c4876b0207040ca4883ec8437075c11687d283af035c30982170472231a0cfc19d007206440ce8039130e067407680310936035c1ed81d704060ab4920814d2d9e01cc247898b0a8e00e4252819f0af616dca7b87410e860aec14e80c705de053c12241d7844e03b40188547091e01cc01c819d00be126c12c92850af2067ea0682b280e703b401884b309da067424d80d707b60f341ee8039033e087c4a48613042e0ddc11f823900e5067e29684ad01da0f740dc819f009a02d415982030afe0d4428c41b98a5a355a0cfc19d01da0f7401c815500be01440c581f90add06760ce8031033e03b44c581d6833b00c40cf81b9033e03b4018898b0432126c2a3819d2b3106e62af94b4833f03b4018898b0432123c24d8547055a00e4265820b042202d40dc819f2a1108662d984ad0996079a0fec06f058e39820f6cb9b02a906e6265814d085a4d5c3be9102826f04dc38b84fa833f12b44889102814707f43254093a03e3d540708fe081131824b554033a8ce0a72018c1f3011200e410d809301da0ab40188385006608c410b93630371024e1318092806712b4251951d0a92113c33a8679063e0bd436c8530806300e410d8089014600c407683db07ba04cc131822d0462128c33d8219033e4534019920720723e840f69122843300e410d81330422075eaa181548267085c26582148147531435780938d42085a044c0310072086c099846106e2028c12a82630112030c10c809303ae16cc02f80ad01f22004402887f11a602445e68b2117b24c0c29c942c83af024c01c821b03ad024e01c821b0146098c251808901b60864117951d06ae25a2044c0390436028c13184a301da0f3422f852f1abe03b41e680390436028c13184a31332) (ReplayFast.packedGroup 6 0x26625680a70131026e274827301be027c053805f0a624b243bd8dcf2cad0266298877b2205023e00e8031074a00cc43c85630ac2036c078808700420d8ca258033029a1cbcaf140338052007401980f104c6035c0188039011e121423f8487013216cc2d6838105c62f3406d808701410266018802904c6035c0478485003a08bc04c82e3074a0a2c22b4099813200c4014826301ae023c2428473090e0074112822f006603c401c837f02820afc02f95950c6a0a645e98a5b1036026c07685532b121f4a04dc03909ee13bc1e881550fa602dc2984099813200a426f801c813300a413180d7011e12141e7801d045e00c4297845705c61e2c04bc1d90e01023e12c802904c601342a9801d045e0894414404d80520074112822f006600c401c912d22ae488c90182f522ee4c9442592a925b206a48ea8287244a15ac01d803721d2418c0a69002805b44b48ab81bf24350076018804d003a00b4035408d84220552016c01d009a00a413180d70062121423984870a662dcc5e9825904c6035c24384730d7634141998450803b03c4016801d010d01b6896915720864cbc8bb401d805a03c400f801d2e021202016c04d006600b40f98253065a00c4035c357000500b6016804d0052098c06b80310072121423f8473090e14cc673814100be05540be8223015500b6035804d006600a413180d7006200e4108806d090a11cc243853317a600b404680ef1f8606f47e2408d9e3a3c3c788873b03763c52016c0e501d20c6c016873b1e1501b60198029040a08440188039000e3f1c1d08055092a01ca035c04d006600a41318031007201ac108820500da001c3d58fc707420154039cd4b0132025c7e7406d81ae121423f8473090e14cc5e98ce70fa60afc0e0406b809a00cc014826301ae00c401c80a100d601b423993f080db00a4019803104c6035c078806d009a001c1fe839d01c2218c00182030282053412987e100de0ce41ab406fa736154a036c06d005200cc01c803104c6035c050806b009a164c1c082e308560ff40708863040601bc039917522aa4cbc89540738d02449c460915080df00c401c917322a64cbc894406d805200cc01c803104c6035c050804d04aa121400383fd00fe038443180030406053408a82530b6e0c244a885f128d62aa2035c0f1006201aa026c0f100620134035c45d08b614ccb3f84e3075a10241c883930afe16dc370404d80624a5c019804d03e6094a02ad02101c23f8a026c04d006600a413180d704aa00c401c83090446015403586f30c8201b42f8405580aa01ae01c803101e200cc02685470a261254003856100d6021c037808d108e3b44039408d83aa06fc716914500e71cac483406fa24e384488081c9120e1cac88a406b859a1fc4a9840558052088c184804d0066098c06b8255006200e403580551506524c06687ff01f2408480e904120461ba407d40558052088c184804d0066098c06b8255006200e40368055110225c4b6f8b2680ab0c241a482dd00a901b6a4980cd0ffe03e4810901d2082408c374824880d72c7455296df17ae469402ac327018d0136019802904c6035c12a8031090a11fc239853303e6094c1849297065e0c9c0268055163a2a945eb91a5018d01560bd8349110222149b68055151e2bfc9228aca80ab01f409e810d0e0231845b291a519d5013636886f30eea1bd438586cd06fe507c281870c806700a4018826301ae00cc24280f1009a17442ed8db300d50136014822904420bd4018826301ae00cc242818901e236cc026806b0b5a033a026c485031200e4139800b04fe09f42d9802b016a017a019c03310de00cc0a08029006200cc003804d0452062407880550fc209dc0ce80ce80ab00c40198007009a16b4001814d00aa01ae0ff802080ab0624139800b04ea0dda026c029044208a4115826301ae0954018808100fe05040608259105214bc22d84ab15462a94b758aac806700e4014822100be08a411580f104c6055402686ef0065013601c805f0b6606242148635093a0bd40838781003622b2019c5b30fc212b424e9598805300c401c8055009a00a40238195118d00a60028031009a10ec01980390b1600a4035862b068e206a035c0310072162c026843b00e601ac02a80290d7e01b401984af0e560d1c364897280db01b4018807300660cec3eb406dae0201ca014c031009a10ec039806b00660cec01c858b031201940148583036201b4ad7806f042a023432486c904ce0dda037c33b00da019403795ae805300c4019833b00e600e42c58189095e023c032831f036e12c427d8029029e0e32047c4f709d21f5a039c0310066013421d80550072162c1e288c70312059c265820b11fa176c005831f10921bac08d80d480df082c0fb810502a901b601c84b3095a07dc099406b8c8e023a014c03100661f841c982770072162c0c4831f0962013427984f709f201bcb61802105964fe4098821500521942026c10b006200cc01c858b00d60d1c02684ad09620e54036404d807201540188033021601ac0c6809b0de21cbc6b6858b068e12bc04681f9009a0e542e2850f01e901360188033021601ac1a380390b16026c02a80eb031a1bc439783d307b20dfc1f48553009a01ca04dc03100660154085806b031a00e42c58347095e0cec1669531095a068418f85ef03ba))) (q (ReplayFast.packedGroup 6 0x25c36886f500fe049cb6f81050e165034386853906e6161c0868189091a19a41db86cc812f00a408e80972942070432a84a100fe0414a0684cf06ce0dcc7bd88f9234d025e08e88b52762025c06780a71289033e45893dd023a0e6c0e080d0812f22c49ee811d0736070404b80cf01a31284284807f280e58ecaf684ce819f22d406782ab0b21033e9d880a780fe0d3caed94be812f22d441581c1036e025c292874f0b5652ec2644097916624dc38782a111624f7408e839b03821e3c97087f9280e133c047c03122b5019e0148d9880c701142fb405385ca021c13983e4806f002c6c683f0805300a40a08037007205545258052805307cc072825f0282018c01b805f042a19140338485014e21e4014833104e2007404780f701ae073415e402981ca097c2428879006e00a42a38097006e039401485470282033a033c14100be191401b80e50052151c03382e510f20344067c0cf04c60552068c0e505ca21e401b80290a8e025e0478047010e01a429680c080cf050402f864501ca018c01b8067066221e4047827104ea0302033c037000e0504072806704be038c0408a830be25b7c2558449061e2a940fa84010872023e00e8039028208c411e821480cf034400e803900ce0504047878b0032025c13386b901b103460338141011e00dc21f86b90c32020c19c80ab02a9019e0a0806701aa00dc01c8a4b02e1019e0a0878b01de006406880970e0209ec0218067084a08c410a406780c600dc01982e5010e019c0ef427b8282018c01b8feb0caa08c4019824284eb54741ad41f58282018c01b840f090a47ec7fb916d03ea447a133c7a1010503de119801c814f00dc07b406380c600dc05380e4801b0b8403e800c84c7010c034808681df1e2c0b5870081c700dc8c740998a8e152c041406381c6018c01b81410131038e32a806381c6172c0318485006e03bc2a48401103219d41d29373046654743ac83b881df07cc07188e30b9600dc01480ec81c7018c24280370052050400e8a4b087e357c2d483d3086d035601b80391301018e0a0815501c203540318255006e038c6af82630872100412c82670aae026c1728007010203ba133c0d500c6081413d42638b5218d4257820505f6023c21484e104c6160c36b83b90fea1d12131c5570b960072071c78b02aa00dc525876300a2098ca8f83570e5e038c439426392c60072031c0d500c60d520b5c16b0155018e01b82090072292c03140d5806e10fc01c8986811f191c01b808f07d615d406a805f04a7089c00e408f8c8e00dc0a0808e849f21e41f24037828200da126c3150fa60fc4114800b05720bd2125c86f010e376c483424584e60fc206bc67f2545026604c80d6848319fc4ae406f8cfe01ba069c67f01a5067e33f819e814719fc05140498092035a11dc5f301ad08e641280d6844b19fc93f42238cfe502a10ec3b101ad086e33f84a283fb19fc20941f9843a035a0fbc5fb01ad077633f895880f719fc03d41d9866e035a017c02f01ad04d609a80d683af19fc4b941d58cfe1fea0e9c3f501ad072e36080d6839319fc248416382c6035a0e0c46b01ad06ee33f87e6837318f406b41b78f8e035a0d8c7c101ad06be33f9102835319fca8941a38cfe4b420d0d3eb01ad067649e80d6832b11bc06b418d8cfe5be20c4d64301ad05f633f91e682f719fcb53416f8cfe563a0b3c67f28f5053e33f9594827319fcacc41318cfe560208dc67f2af1046633f928482234dec06b410b8f72035a082c7cb01ad03d635b80d681db19fc33e40938c72035a041c67f0aa501a600f84af120d00de072898b05ca03943af80d70032122c4c5846100d203b401b8083012601fc54185f1154a1124078d6df155d024e2078f551e160abc0f98f6a8107030c06b80810bca096c29f93b112163dec34d8225010500de07296df02a603b403480e50ebe035c00c848b131600c4230840f012603c40408f0b1f52111c01b82f7012a5bd2078cfd301df1c04155810d018e04444308c2315062a942248aae81db103407240698e0201a4018820f288e0804aaa406981ca054c2af855b006201a421e840301da16bc1478187095e0a543a240ed80d205d40a980e50abe1d7c06b89650c2501a608c820900d203b4296806280d303940a9855f003201a4af3813880d301a47f540ed81ca151c0a98645051e0a5431a855b13161d7c31885cf062503ae16a83a70b5e12bc27d40e58e0203943c540e9875212ba072c35701c30cb405540dba34e3dec1e091b681ab00e447940cf8a5610e205bc87907c5029e39f873b0ac1028624a8198811f023c21f409b83fe176204cc93f0c7e023e01c821e8053050431a83c8804b54741ad82f8803b00c401c802901e2007411782250066151c047809910f20e041f7946d0282562402f8635013609c40108273004a037a04dc08f00520074112803301e20264439873b005203c400e822f044a00cc04780990072050402f803128da21cc43c8547079e050401c872f0e520f4ca8f85570962028427d815512ea519a04cc03901320e542d9814100bd02661c581152895023e0198029003a089407880310072023c1c983910b6616dc0f5816f00bd023e019854700520074112822f01e2098c018803910f2023ca3685612b12026c01084c5095a028406f809f0132017a050c72925a5) (q (ReplayFast.packedGroup 6 0x2a8c0f18ac90e2e022c0aa80bb0022246494784c4811700a400b8717090a0e9443c854708c2053404580b70a3a16b4028930703ce0f4c1ef89c503020e32045c0431231018e00b80290056006c0bb804b08fe018c5b68017005211fc12e8269017a2cfa031c01704ba006c0258333234a02f4063404b802e00a423f81fd0e3629540bb898f12be0ccc4da402b88c24de4017801b802e00a4243848508fe11840e182e903fa1cc412c93d1096e2da457883331799005e00d802b012e09e41ab80630dba005c045804b099d024e022880e811700ac053808b0a6e025c13c8357002e024c0a8810d2a2201f431d40938056018c36e809704f20d5c025408b812e09e41ab802b00c61b7400b801b03121964025d2ef11a901260148576805700a400b8097005601d439880630dba029c00d866d0a7209e41ab84d3024e4bbc5fe402b80c61bfc0148017012e018c33686fd0f5e1f8404580290f5e005c04b873100c61b7405387ed00fa08ec37686fd000a1f44399804905be110cb36804b1322024c274824704e614c418f840b0055012e01480a700fa018c36e8017012e05741b98f5b1f46076c0258f7081272644123835a811700a400b80970e62018c36e80a70fda01f411d86ed0dfa1f447d483731322091c0ca81d280c7018c08e809280c700a404980a700c6005c04b87ed00fa022c336873106ae038c1728f568127018c00b80970fda029c045866d0a0606e432d84432e22205c975809308ca51d413c88408127042c07382e50052005c04b8063011619b43988373014e1fb403e81b90cb624b4049838f1f51022e053808b00fe21aa045c1210052005c0dc809700c6196c398853d099a4d5c1b884fd04ee055405693ef019e1aea031c1b9002e029c06880e500fe018c0458f41290e22aa045c06301160b64090829e80c7022c0dc80e500c6029c00b850701a24f9446880ef05b20a7c086811081df00a4053807f012e005c0ae80ee811700a40dc80e500c6029c03f8097002e057406880391c9e022c077d23b115604ac07a8754811700a40538507002e06e406893e511a2039403180391c9e0444086808b012e057403f811326da4f74467927b05b21ff40e58135058617dc31d83731e4e03bc3ab41358052005c05387fd00fe025c0ae80c70d0e0dcc3ab938103b63dc2088c029014e01fc9b68507002e0d7409f813d02561ff407ac3730d0d022e17280e480c700a405380e500fe025c00b815d01160b94aaf953906ae018c0ec92bc81cf1c4c08581ff111e1d02072c25901c6039432a809704f20d5c02280c681cb06e40538507002e03449f288d126da025cb898279101d018e0dc80170caa025c1ab806281c707fc44791108117029c03f807985ca001a017c66f06ad005e0c48016803f01fc1984017802e006e04b844b1c6d005e1558029005e029c00f85072ade4f9446893dd119a4bac00d801718ea03d40148c6908fa320c053809706ae040c5a380032aa252f463784d7280e022a017c029014e007c283956f27ca23449b6801b002e0cd40ce8b47024e451c063401f8036005c053809718f6007c017810b04720d5c95e401f814e005c04b8d0d0a06006c63d8d1b0052025c67b80a717c201f412b8333170254e49cf8d03018611a407d858109b21ffa00dc017012e006c03c801f1a3501e604b8655033a0d5c0228be0803f029c00b809700363434281830d0221006e01480a7002e04ac16e8b8b0a0e55bc9f288cd11a24db48a38145003e2f7400d8be8803f00a403a821d012e1c4c08589c302762f542be8719031d006e0d280a6802f00a400b801b014e3bc400f967302b62334467807525d621fc74981a10052029c09582dd1716087444781ff012e06ac0728bd70caa039c1f8827907322184afb8b26803f068400b801b012e2f64053809704f22f8c0c28b208037029c04b807d0caa112c0fc40178556031c00b86550216029c03e809703f238bc1ab401780523bc4155801b014e031c03e82e1012e007c00b8a07010e551c03c89848037029c063807d012e006c13c83570caa0a0a03cc029014e01e4092821d21b9006e06380970036021c225871e8037025c009801b00c204d41ab80e2826b095c05382e1012e05642c483090692003c4448fef18f904761738717026904462888be0820b049406340f58052029c0638c6908fa0492078c4e91ab63b3c37b8ee881cf00a41b8945501cd03be7c980f50ed63e92072c0292ab5029e13c80a681c7195402240d5808a17aa068c0290a6e14d432b40a7812e0d5c0538655008a17c2053c09706ae029c04b8655008a2aa2053c09701a206841ab8655008a029a068c09706ae034400181a1011654bc466867101aa19540228aaf0caa01141309679018606c406340d5812e0d5c32a804515050346014847d090611c444781ff15da07dc067c0970ce200ca053caa5150659ac557409782220d0c04b8163014e033cb6f8afe819f5b7c04b8163014e041408e8343019e2f5a053c0a7023a070404b81632dbe2a640828b27019f0b9432a8942814f04741cd809702c6118406680a72bfa0d0445a93b12cde03c2053c029012e058c08e96df020a144c57b941126760b749764097805204740e08343012e1dc43ba85e907361424a08924b05b2177cb6f81050f4623140b28754812f047423081c10686) (ReplayFast.packedGroup 6 0xde2d982990039002e24783a50239001637e86ff050e0a4417387330e6a1c9c14980050e6e00dc020800b03ba0a8c02481a301160712024c1a3042d002e0058227060d002e00e8243013a5b7c05f800b00925b0c051811b02a9028e00e824304aa0ba4052803b032620b441b92e3115e028c24780db245200248af40db818e067c0bd830b103d028e0a588591f7a0bb41318fb8809301242ee83ab0446091a024c22104520bd2005c7d30632002c1f84041806e00143938737052605540208664806f1bf437f829105ce1ccc39a82930e6e386c7748dd50076036c0248ecf006e4c8c0aa883710de22bc71d82e5001100de7748e1b037e04ec71d803710de05bc05140db81e20a8c0aa40a5a26644dc1319134813b084c121408b847e029407881c5013a0fc404583a52dbe072204ec0db10b2263412f809c814b0ef40528331030206744ca4213844a022a0fac5b1047502964228330813f444c2478879013e0294b6780df046e08fc0309143237a3dec37882ed107620bc6ef91b707b6065c8d3409f8186118410b82150c3602b404f8097022f045c484409f90f2123c10a81df0062027c7448e8b0bbe0fc427a96cf1229077e04f80612d9e037a0d2c3a5049d066e12e801b213245f42af917e829f151c48385c88253123c177411d847a0a7c04b86530bbe0074127410b8b66053c14c826a81c70974170807d0c6d02468c3836f2325022e10d8031074a2642025c3a5043500ae19c80ab0425009e094802b0096024408e80e3004e1d843dd808a8123012c094802b04ba006c186819b01c5012e00d802b009604a4337958b0dde024408583570089042e085826101e90246184801b0cde562c11880332a6a01c4171809109fe236444589c70216225c07a4129809600ac0ef866f034a072c0fa812903b507d60f181108097012cb6d84050115012e025825900560c2c12e82dd184646941a4811d11024de4163848f03e9012eb6d80e2805700ac02581b8820b086c001404ba76a038c015c04b005604141558274820b089410d810503fe0b9c37c951f12420f4c1d4836d0f9e1e12082c01b036251dc1388267020a0762015d6df005609d413896d506370764133c333018d00aeb1e802a802f099c00b40998132005a18cce0b002d035e06b80168483090400b406f80de005a069c39d002d00a600b802901a5067e014819f002d0866014821883db00a40f640a3802e00a40514315805255f2189c3e7002d0c0e4a68016844b00a411280168447005c01482228437005c014821a859f0b3c00b4301805222fa121c243002d0bf601484c485df00a41b141dd802e00a40ee407b805201ec00b42e992ee005a0ebc0170052075a0eac1d5002d0996132801682ff05fc00b41c98392005a0f0c02903c106ee00b8029037502460148090825f04bc00b42e3805255ba16bc3cb002d0b56723801685a3541400b42cd9cc6005a165cc3f002d0b2601487fc858f524c00b42c580522bca161d499002d0b0641e8016857f00a4a1d42bb80521c8400b41af802e00a40d742b5972e005a0d4c017005206a2159c8dd002d068e00b802903450ac62a08016855f112400b42ad8052550a0b0c161002d0636014818d002d0aa6b75801682fb05f400b417b802e00a40bd42a7940a005a0b7c017005205ba0b3c0170052059a151c0292afd053e0a78016827300a409c80168263005c01481308543005c01482a2823700a408d80168233046400b40238052008a14fcddd002d0a6ea0480168533005c014956a851f249400b42838052515a140cea7002d09f69a1801684b7096c00b425d84ba005a13dc65d002d09d60148c6884e300a463542698c3e005a131c681002d097e347801684af188400b423d8c46005a11dc0292616005a11cc0290fc108760148b6e83fb00a43d141f980521de20fbc02915e107d60148cea83cf00a43ba41df805233da0edc02919f107660148b3e80e300a403841d380521dc20e5c02916d10706014895e837300a456441b780521d520d8c02918c906ae0148730834b00a452741a180521c6a0cec691002d06562338016831311dc00b41818d26005a0b8c47b002d059623f801682c7121c00b415d80522bb2076c0ed002d056e34a80168283178400b413b8bca005a09ac485002d04ae2f18016824b00a432b411d805233ea088c0291799042e0148b1a81eb00a45e840ef80522a8a073c0290bd103960148af681c700a457a40d180522a32067c699002d020e0418016814f00a452a40978d36005a045c02916d900ae01496df19f6269c0158b6c8097006c001804b26f200ba025c0290096006c5b683d719ee04945e7404b8052006c001815906ae5b7c9bc8cfb00570ccc5e7401b84b2005c014801b090e11fc015804b27a233dc014801708fe121c3988bcd01163194749830d1275022e014801708fe121c17480632a722da2031c15906ad012e00b80290036012c239847f02ee018c2f487750f461dc40458029002e11fc3bc8755283e140c15a4063802e00a423f806315ee006c0bb8b6f04ba118424288790ac211cc675854700962f44170807d011631ac1858511002a140c0868071113217147418387001a1c8c48c408b802e12141d288790e2e022c998896f02a9018e00b802908c2121443c801b02ee151c025847308fe018c5768a8d074a)))) (q (q (ReplayFast.packedGroup 6 0x1de01396db002205dca99848f00ee1324049c6d10552096c3204077804e0124a9982b7091e01d4b6d816500ee19a413d967100e21ffcb44407780220124a9982b707ba123c013823d24260d9428981f322f6060c038814d03be131c8339047019a032406293130e1a05e4425407183e6055402f847526c10126013801100e201fc0b29301004e144c008807100fe5b6c2a385611ab600c47d4804906e608f47dd81af034616a418c863a8093009c6ad8fa906e6196470a80490df605340d194da80e3009c03b80110abe01c4018823d091e21e4b6d81650a8e024c05183a90de601f46ad81a31f75028e1f88b99000a50ba038c077091e004403896db02ee1e243f9866902c202f4081407780ee009cb6d8165000e01f42fb4077804e5b6c167887902ca08f40538077014a001a03bc02710f205941d282db07c61cec1d4872f021600e47d6921f2252474c03b85a5010a4184a06828280e3009cb6d801102ca05dc26482bb0e9e144c03880a3014e1b441d283e30216190403e8fac814f009c29e827b0626145413240a38abe123c04986d080e305dc15d84c90a1201fc013816502ee503426783730fca1b74038811303323eb47d182ad053901c62af80311f5100f60138933126e21fc482841b02b60dc42ea401185e20044038803d01461b440a980ad014e4914068c2ab0d99029e01381270e9e14f411e8165102e228c491841f0ede0dc436e8e410e1a140c25c813f014b01f437940a3804e1d3c29e83f90596228c6a08302807b009c0b2803d099219a413d80cd2ce2054c3ff80ad2ab217da038c011007a086c0384093804e1d3c29e823d03fe0fe413282cb0bbe228c491841b0ede0dc436e8b9907e101c63c48083023d004603880270f1200f4264874f0022018c28482bb281a133c1b9812f113a0b5c3204011804e132429e82bb09a605c42839501119e3dfc3b780270dba134c04184c90a7a152408f803121be393c267837309720e940088075056e514c7a04071804e152401e8789024e01c403183a50106047c230803103fe004403a82b7012608f43a790f7014a028c002804905ce1fb4336864d0885028e3c4808301461d2406187171bb2110a052c0270a7a08f428395012476233c16c8f7f123603c2049c0270106196c418853524761c5c999401181063d1403e811f1bf6084c1e983a90fc6203c0be801102a501c60388027031208940014071804e049c2a4803d248e01fc0388151021a4dfc40e880502a602b4a5c825503ae05b401881d5095a142ca848049024606bc391872f120e3cf412f8f3e80e3009c093853906e64bbc2c34063891e070a01ec789007a49e40a987dd276a0844049403d804e0544086816524f21be401e84b7020900f6013951f0fa20b641738a010f4d009e0318027007a19bc0924063804e074c052807100c6009c07380a500e2140c0e9803d024a029c0fe81f9283e58f40db40a7804e068401e839f02490296013803d024a50741a6406380c609640fe4063804e06ac01e812512521d6c99881b6804f009c01ec03d014e018c15582790396076429b8281119a4bac74982590439018e05380630149029eb6f803d014a09740bb80db01a208743a787d9014d036e15596df007a036c07281b903c603ba06dd40d00e25b7c01e850301b609c418580f481b700f412e874f06661f6406340a785560762052d2ef055600f405280a703ca036c0ec848901c70b8406340a7807a029405380db0396503403880e3036209640c281da81c7029c01e80a50ece0b9c08882e1217e0cac04140db814e006c0018b2f0435029e05280e3014e0aac3a7803d04ba1f6418d40a781c65b7c01e8151021a029412e80db00e2140c10e80a7116e09c416e936506161552071d6df007a02940a880db00e2140c05583290612038c13880f58a2203d2071c0ab061200f412e80a50e9e1f6407180c681b7142c0f580311cbd02960a8811d021a00f406d80d1014a07dcb6f80e50a7612a42a192470a26070412e82af02a606d40ae80ad0372123c09687b70e1e491428084dd1a921ffc1d984bc81b702940fb816d0382006405f80bb0ced029605282ab0371029601e8537050223349758e9304b2039201ec03d014a074c07389a7036e0b2401e80a503a602fc08681a10ea60c2412c81fd01ce51d449a936d027a01f40fc40a581b624e441c80a481b709640fe81a1270602f40db40a584b207f401e80e7014a049c49a893726da22cc0e882a703ce50343d78071107e04a2052c0db01490476a06807081b7068405e40a58592039a01ec767007a025612c8082807b07e412d81ab02c6503403883ff11b24ec4468936d0a6e036c073803d2e260b4403e861b036e03f416682e70e2e025405240f18e8e1d0c389808281b7039c0fc825b0356058c1ff88d927620b64168807d059203f438b8095014a0b941128fb2814b058c1ff88d3120a233c93d84ff0a6e07fc3a287490dba177c25d82d504ae4ae201ec1ab02c6503403883ff11a24db401e82e701ce06dcb8981f8807b06ac0b1940d00e20ffc467927b09fe14dc8e491d923aa095c3b58225097612fc01e889106f1028e04490b10475027612c8083047a09e41ab825d062243da04cc09902a607cc2af807b02ea006c73b92c88117199402982191da501269a78e41044a09da020d60520ad) (q (ReplayFast.packedGroup 6 0x39402488f681cb002c013830b0a020dcc29e823d01ca4a6c44f85230836229c9ee82d7155d0396005825d110241641a440498092009a071c00b0112039407196df160a0aac56681e3154d038e072800b04b201fc284812704ba0aaca198bf91846038a072c00b04f20974548825916fa0aac3a787d9168503868ad8088808f02242a38767008e142c0d74047804e002c12e829f03e609644848397008e2c1413795e718ed036e013800b00621d9c0b7808904f2194c14c86090b6216a472080e101b6039412e829f12120e5c2898047160a2df40e8826f05b2248463b4047804e002c12e829f12120e5c4818f7f12024bac13c891d0586011c187833d09b62a6c54840e58cf6088a070c089091e096407640db804e002c329823d06e6097414f890310fe49ec20f80d5abb63a92068c027264a4be4057900680cb015c03285c3227d032604491bd0abe46b2053c089014e157c8d082f7221d029e8d382f7222502968028088813b02240a9855f01e5026e1ab90f680df009c0b2806f24450226013800b0ece0272037c00b004e059412e91b1047a48841089003015e083c896820522ee194c30381f110964aa417b804d241901ae013816500d5007e03a801e80cf009c7f9841923bd018e2bc83d30c6100460568010809716d40b3400b84b2002a008c027021a05340bf806280170aac013804b002211940448155021a01bc0bb84a702ca503434b85650a06019c26a87b10bd6096cb88807d05be2074a158805120a0b04005870a811302b4008940d0d2e159428182ab0f6217ac013816504b61112037c02700960044232940d0d2e1594281806709aa14f411e855102a2054c45b810d015a1ec40bf80630e160fe418188a726da050c2f5406780960044ac596db08c9012e12c8027014e186c2a7817100220324033806f1c2a1a5c1ff88d911a64ec448280d10096029404485df0136025a044c011010607fc051807507aa086c04480c3013603ea052c0270022153c04181710a6a07d40c6874305ce17ac2b294ad0f61012e01380d10a9e05c400880c900de385434b83ff119e21fc03381ff0aa2029c30d85350c8618cc0aa80ad0842086c02583f70a920ee41e9802100ea0292068c06f00ce07fc05385d901a21d6c3218633077d0346013854f02e20044064806f1c2a1a5c1ff88cf014e186c04184d520c647a490684b9244a12640fa81fb0fde45da037c0270192029c2a781712bbe00c42d98219273601bc76e81a280cf032405380d100ce02ec0aa40d1804e14d42a788cb119e21fc06481710022385434b814706e6020c112920c819303842a78357014e054c0088211029a0352053c0270a9e029c064821b0882236c46989050fba004442e81f309aa08f48bd85eb04b60a7c16a85c1264a4d5433140c9804e1f74008829b04b2135205ec027226246aa053c54f0fba0252052c85f0137096c2f5408b8f4a0afa03bc2451219012e112804a80932694922852306d50046013808b002201242d593b50e4a19bc0a8859109420a340b292b104c21f0c2cf4049804e004404d85910ece0124250924512460b0c3e487cd00ed01260458b2f080a012204dc7bd0179022e00887bd011602f42c8408b804e112c20280110942022c3e487cd0b56491449180770585024e27581a281174eac3e1802e80ef009c29e8dd9134a491417f80c50192148c0a488a310ea0c0c05887da8093009c00885ab0b3e0acc37a4047804e4e8414f403d804e059403c4011807a112c0084021804200c41f8403d80920b94b6d803d02de186c2898049002205dc2a38789008e157c24783dd01ae06bc03b808b004e1d3c29e804900ea00440b2817704f60aa4559921504b6075440b89230c82140c3b7812726bd01de013804900ea5b6c008816502ee13242fb866904b609ecb854047804e00f428996db02ca158403b873b07521ca4397818d053218341358093008e19a413d8ed48127009cb6d801102ee00f403b83a905320634306826b0bbe151c28981af04ca022e36886f30e1a140ca0f80d080ef144c01e807709d208641f24077adb600f428980490a8e053c27a813907c900f6013851300925b6c008816500ee157c01e808b01263b4c2fb814f0e2a1c5c3958d8d062d024e045803d2db6004402480770f12009c0bb84c90abe144c0b285470bee024c0a784f50e2a1c5c39583e50f52040c6c6801d00720b7c35f82312395024e01385f704b601d40b284eb1da2255c131970b0cd1022e013803d002201dc2af80492db6059439d87290e5e20247208659008e3b64761831d029a12e46e340478a2601242a38046807b009c00880770abe144c02481650a8e08f4769803d0e761ca43978047a81e199201ec0270022059403b855f047a3b4c2898049007a194c00e83e509ea053a01ec027007a00440b280770abe08f476980490a8e1e2490e81190af2026c023940d047100f6013808b024e00440b280770abe144c0248075074a17e41b880470126194c05280270e9e14f411e841b007a229c452878d26da24ac38484d1028a39c43b74093874a115c299843b0a5e137a045c01100ee157c28980930bf2022c329801c81170124289801100ee157c04985f9008e0e9404580a587ee562422c408b804e1d3c29e823d0a2601240b28547007a1e34384808a8127009c00881770125) (ReplayFast.packedGroup 6 0x9c0128165002e01ac12e85df002602b406180f92762242c0678653074a5c0c00e80b6802f037400980bb0016009c00c80250a66004c0b2825d002e46c48219063041a0844101912d244245dc01d96bb045a455a00bc0250a1a102429780171abe162200bc0250a1a00640a8852b0a664a5c1d280168033009c00981650081004e005802702ca004c00c825d2362009400f853302aa08c4055401f81ba004a00cc013004a006401b85328033004c00c8025074a00dc286852b02aa054c055801782d2007c00b403782aa05ac0a9401382aa00940358879074a0144009804f0022002c009806b004a258443c83a504ba00542a48061123200dc275879d0e520c0454b8137164a2e1c081800e80a3009c01283a502ca000c1ab80530086014405b4053804e00940b2800306ae21e41d28087009f048417e404980160044013825d10be2e02020c14d0005009613c80110016009412e8015152e09641558b8718c62d1a012c0150cde009c0b282e5000e225403f8a82803f07fc4418729060100060338000802b002c013825d02ca000c00a801f004a053401c8041008f02f47f44041802a0094100804105121d42020c04f030e08bc020852f05f6041c2de4025803e00541e38024808308c422d4029804e47e48fe84191fed009600580270022059412e9193235600e405e8fe9040e0a948b0401f802a185c0aa8027001609740b28015041e39dc2da85490346007c3ad804f0412061c17d81070c39007e005802700220594107825d0412458401c91a1205a46c43bf91af0b4615c4144917c802b0054012801f02420ab200fc025011a007a012c02702ca000c012805f029a007c00a801d01ee0364145850d08b2045408084e30b6e4d5a012c01f04a6005200fc0270022002c00a8165000609740ac9193221e007c005802702ca09742d98025041600a47b98707047e0072012c00b004e16cc0b2825d0a9204cc10a80b3029a043c0d7877f23610056008800b004e059412e80152326468448b910e803f087c8d5814d20ae4c842a24015804e00940b28015003e08141088041000e0e840238231045214cc7e38055010201ca023c027001600440b2800702b20af412c882905ea0c3c19e94c7031a0fb45f4849305721eaa020c01f040a084401b823105f214bc0aa86a3274d00de1728532804b009c0b28015003e081488d9031004e05948b491df13424c4a00fc02702ca007c8ef911b20620004062826900ce080c02e9168803f009c0b296ed0006007c8928011004e0594905830510ea4aa431685450162417c0a68ff8803f0044182887510e24aa496682f700490056013800b02ca08bc00a91df2236476c185801f1f2a08ac8a481bd00b6069c0cb40158022009c0058165045e0c1443a887125524b3401282f723f20c3c00f822b002900960138165224a00947ef8795040622ec8844025804e0594057841925f244a41029108803f5bbc1904015804e00440b282590dde1d440508be88023009c0b280270022022411e81f3002a00940aa815308ea017c00f803905120bd41188229045e0d6498988510082009c044823d06ca011c2af9231245e471401b915e808f0d9490f921d2386454c01bc5a30c0e1b3c62140258022005412a81f3015a0834023804900a6007c012803680a7009c008801504aa02b40238049041a07cc11e9075212a009617b81ef00490126013823d0112482c909855f21b5011e013823d06e2007420f865310fe240c14f4041a416157c9094037804e022411e91350abe44a2012c0270022005412a93252626045c14f401f804e022411e917b0abe45ca00ac0270016022411e825d273100460058767003e046c150858b0476164c0fa818d002a0044044825d2342443c8d483bd235e02ec01f862d00ca491c41a9507029a105c020837a803f009c00a80110ece05bc044802504aa096400f86530532035c14f85a9034a240c0638046803f009c00880250112054c0aa80150a8e09e43b3806f0aba06ec01b818d00a6001c1988895003e2a0c0248aa680a7010c02940378112083c0f980150022151c305860d25920bac76a80b90a363b0a012c1f30ece01ec304800b01121d9c12e809900dd00563b380368023002c008807704ba036c018876703e600540aa82a102360294064834b014d0056005808904b207cc03b855f04ba123c018876702de151c0a680150b520adc01281a31d1208bc04e401580160434044825d10f21d9c13c809305b2001414282f501461d0418480750e120d2400a8881110e4bac40292d501f62bfc0668a98812702242a387672162024c3a44077811221e424780db00621d9c0b681f302a60544150811b04a2073c0c6807700161d9c044815302360a840a881f302da097413c80971b4603fc08380df03364284846906d093e403204bc0890ece046c10582511b460dda008c2230016009c06d808900620384071850106e6097411e81f3018e240c04b812b02820354086801113ea054c290836907f6157c3f291710dbe060c96b80d081ab009c11e815501aa02b482440d5811200c43b3815502a2046c2af8796818f009c11e887f24f6035415a40498016009c28083730a7a08f412c82ab00922b4418780e525364bac96a815f09ae148c792813b018d0396013850106e6226c16b80c68093009c005853d047a))) (q (ReplayFast.packedGroup 6 0x23c0094007800204d403f8007006201e2003c00f000201fc002813500220b94003855f1f5202340054011801e000403f80050a16151c74181af029a000409a82e5000e157c05c400f800201fc0029247006200348ad800a801b0004172809c8017002400280352dbe014c0618050801301bc0028001134e05dc05f80ab0612491c11180cb010e029c02d400580020894002807f0079001601b8001044a004c02080890002232c46693ad013604d4112800300de0d5c043802b00b90006004840504b2001400b80050012005400f802101620064000806f10f21c5c012800f06120304296814e800b008400a8259000a015c0618022800b008412c800100ea01bc00d80af019a09240f98309258e02f2000c0110042008c00e800900de006c03d800d00fa001400380310abe000405680fd10064db409e8fa901423efa000c01d0012006c03e80070abe00c4005800110f2151c05c8d5b040a09342d481a2803b00440108023003a054a011c009002a019401280af2dbe013a010c009002a00ec02080af2dbe017200ec00b042202b400481c300620004037801b00fa02dc03d8f3f1e523ce407e800510063d0c9b695b5027900462028008801700042c5800910f2002c010818d0321002e000858b002a091c12c80ed003a002c13981d7001201bc00d854700220ddc01181f306b6085c1d485b1264e0cc42af906d21423cbc05290a48023002c004806f0131002e000800910f21584018924100de006c7bd91a72226027c2d38feb205e053402c8bcb0016021499380052319002e01f89130ad5000600488790072000400580a30b5e0024037801b0a8e07cc8cc8e8922ca01a40d188711b524e62005c00900025b7c01c806f0036002c2af83bd0e5e4c9c2d7800900de006c01c91a11cee151c05081a320ae0534023400b801201bc00a80451e5e0194024804f015e02c443e8010800309b41068155001221e4000856105a604c41068201030e151c14a828905f61d94038939701d50006004820d0262080401c801b0002103400d80070176009c0148231045208bc0054001861200b42af800100ee009a016c2f302ad002e02a8fc7038e01ca004c095009a012c00480150436002c030802d070a00cc06c806721d2025c02f814d000a07b2016c21b005a019c02f8315045a034a016c21b005a019e1138032805b017c18a80d3005a08cc036404d8096005403085b305320132025c01504360184004800b225a48348f482f7106621dc034400b841a04c401c80b28013002400a806102090026005801500c201bc10d8e79236239dc04180671fd2024c0258009042a16d40d14009802a01843078209031a443c8d49309106e08d44578009227d012e037801500c2086c8d880830e26059c0d4804b0b6646bc10a91a1014201ac054905680cf39dc73c820b085a1e6c0e6919a80170054030806f043639e48d88e770106019c05a808b03c214c4120879b08761cec005408b80ce053482b8e771cf200e410391a1039a466c045843b0e5e02848d74067843e00e4023406182c6019c030400b8122002a006c00d0015030e199800a802300440c74027835a009a05ec01107d902ee3d68026801f003c00540b9a9b6009a05bd25d001502ce6d6802681630ac400540af855e002a053cc2300150296008857281430044617409d9eae009a04dc28f004d025e94c800a812702c4013408d86e6009a044c535004d021e008896c80f70b840054077867a002a037c25d001501a6008830480cf0654013406580222f52030c0111a0501760088b1080b70044507405780223422029c0111a2901460088bdc809f00445f4404980222ab2021c011160501060088afc8077004454b403780222c2201ac01116f500960088b24803f00445ba401980222d1a00bc011170d005613c800b0026123c12c808304ba0064013801f0026123c00b82590106005410783571fba055c87890770162084c02180871b66015c2e1908a803f004c247801704b2020c04d8027003e00c420c835721bd007e1ab8fdc802f004c247801704f20254005825d00330d5c8564017804e002c0088013091e00540568279041a02ec12e854906ae005c024885f16122f840ff821304960ccc3898d1a802f004c247801500ea084a00ac279002a054c009848f06ad0056008800b002e083405a80bb002a004c1d382b70bbe123c1d28549003e2e0453a8be100322664b5580e909f6253c2738b092c9a1cec006401f804e002c2ef825d015a27641d2885f0a6a0a04469890504fa101c29783a907a60efa00bc011015a004c2478017031e012200bc5df002e0066013800b0022004c12e848f08c2194c0678901121253749a688db0cf6346a00bc1d7016a02ec00a8013074e0e942a489992d5603a427d84e7031500560058027002202b4009825d091e118406180f913b21ffc5c0929b2c960f4c1d4827f18f5004e00980190026007c00b802500d60e9412780390216007411980348027002c0138011002e005400f899f0026009403581c3029a21e405683a502ca09742a485330a1a194c29583f7080e00dc16d824f00ea0dc401c80fd100221fc20e853916f64d5c1c28005095e01a4162837702120a5a01bc0270022002c00a8017003e004c056816504ba177c0678909100e063c07e401f802e4de403540198016) (q (ReplayFast.packedGroup 2 0x1b6c392873d03d2000c3198323050a06cc10d82250cf20f4c732806280030014004800700765b7c02e80af0082004c018800122b6010a000c00b000e000400680810091002e0038005001200ecb6f805d015e010400980310002157c0058043011a0b94ad380488017001c002800900765b7c02e80af0082) (ReplayFast.packedGroup 0 0x25b6c000801b0df205cc01787dd0cde)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39525 : (runProg 6 (evenMask 217) (s39525,get4 s39525 0) p39525).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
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
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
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
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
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
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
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
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h29 h64 h76 h78 h84 h87 h90 h93 h110 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u94 := (R u93 (R u90 (R u78 Z1551 78) 90) 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s39525 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3393,Z7024,(R u1 Z3 1)⟩,⟨Z1122,Z4480,Z7806,Z1122⟩,⟨(R u109 Z1918 109),(R Z5466 u22 22),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2682 49),Z6298,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z160 8),Z3614,(R (R Z7311 u16 16) u94 94),(R u8 Z160 8)⟩,⟨(R u93 Z1299 93),Z4732,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2066,Z5704,Z2066,Z2066⟩,⟨Z2841,Z6480,Z2841,Z2841⟩⟩,⟨⟨(R u1 Z414 1),Z3826,Z7405,(R u1 Z414 1)⟩,⟨(R (R (R Z1541 u22 22) u26 26) u29 29),(R Z5043 u76 76),(R (R (R Z1541 u22 22) u26 26) u29 29),(R (R (R Z1541 u22 22) u26 26) u29 29)⟩,⟨(R u43 Z2244 43),Z5843,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2989,Z6719,Z2989,Z2989⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4196 u22 22),(R Z7643 u94 94),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1769,Z5305,Z1769,Z1769⟩,⟨(R u113 Z2511 113),Z6076,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R Z3207 u94 94) u110 110),(R Z6839 u94 94),(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3439,Z7089,(R u65 Z27 65)⟩,⟨(R u87 Z1175 87),Z4560,(R Z7839 u64 64),(R u87 Z1175 87)⟩,⟨Z1967,(R Z5484 u22 22),Z1967,Z1967⟩,⟨Z2745,Z6352,Z2745,Z2745⟩⟩,⟨⟨(R u65 Z226 65),Z3665,(R Z7336 u16 16),(R u65 Z226 65)⟩,⟨Z1360,(R (R Z4943 u76 76) u84 84),Z1360,Z1360⟩,⟨(R Z2098 u72 72),Z5769,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2869,Z6560,Z2869,Z2869⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3868,Z7463,(R u90 (R u78 Z504 78) 90)⟩,⟨Z1605,(R Z5203 u84 84),Z1605,Z1605⟩,⟨(R u45 Z2309 45),Z5960,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3045 107),Z6752,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u90 Z929 90),Z4248,Z7667,(R u90 Z929 90)⟩,⟨(R u43 Z1802 43),(R Z5355 u84 84),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2529 49),Z6120,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3246,(R Z6862 u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3505,Z7160,(R u65 Z62 65)⟩,⟨(R u87 Z1191 87),Z4614,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1996,(R Z5505 u22 22),Z1996,Z1996⟩,⟨Z2777,Z6404,Z2777,Z2777⟩⟩,⟨⟨(R Z296 u72 72),Z3716,(R (R Z7362 u16 16) u94 94),(R Z296 u72 72)⟩,⟨Z1394,(R (R Z4964 u22 22) u76 76),Z1394,Z1394⟩,⟨Z2195,Z5791,Z2195,Z2195⟩,⟨Z2885,Z6620,Z2885,Z2885⟩⟩,⟨⟨(R Z588 u16 16),(R Z4053 u76 76),Z7507,(R Z588 u16 16)⟩,⟨Z1630,Z5251,Z1630,Z1630⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5996 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u124 Z3099 124),(R Z6776 u16 16),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z994,(R Z4300 u84 84),(R Z7701 u94 94),Z994⟩,⟨Z1853,(R Z5384 u84 84),Z1853,Z1853⟩,⟨(R u49 Z2576 49),Z6188,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R u124 Z3301 124),(R Z6885 u16 16),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3559,Z7279,(R u65 Z115 65)⟩,⟨(R u87 Z1229 87),Z4672,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2049,Z5680,Z2049,Z2049⟩,⟨(R Z2810 u23 23),Z6442,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u8 Z354 8),Z3773,(R Z7383 u16 16),(R u8 Z354 8)⟩,⟨Z1430,(R Z5021 u76 76),Z1430,Z1430⟩,⟨(R u107 Z2227 107),Z5813,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2963,Z6676,Z2963,Z2963⟩⟩,⟨⟨(R Z748 u16 16),(R Z4092 u76 76),Z7572,(R Z748 u16 16)⟩,⟨(R Z1675 u94 94),Z5283,(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R Z2482 u110 110),Z6032,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6803,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z1010,(R Z4349 u22 22),(R Z7778 u94 94),Z1010⟩,⟨Z1878,(R Z5410 u84 84),Z1878,Z1878⟩,⟨Z2634,(R Z6244 u16 16),Z2634,Z2634⟩,⟨Z3324,(R Z6945 u64 64),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3399,(R Z7054 u16 16),(R u1 Z8 1)⟩,⟨Z1128,Z4496,(R Z7816 u64 64),Z1128⟩,⟨(R u109 Z1931 109),(R Z5471 u22 22),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2708 113),Z6312,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3618,(R Z7318 u16 16),(R (R Z189 u72 72) u76 76)⟩,⟨(R u90 Z1341 90),(R Z4927 u76 76),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2076,Z5755,Z2076,Z2076⟩,⟨Z2847,(R Z6490 u64 64),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z446 65),Z3831,Z7417,(R u65 Z446 65)⟩,⟨Z1572,(R Z5049 u76 76),Z1572,Z1572⟩,⟨(R u43 Z2251 43),Z5852,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2999,Z6725,Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4208,Z7647,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1773,(R (R Z5315 u22 22) u84 84),Z1773,Z1773⟩,⟨(R u113 Z2516 113),Z6084,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3211,Z6843,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3465,(R Z7109 u94 94),(R u65 Z32 65)⟩,⟨(R u87 Z1179 87),Z4572,(R Z7845 u64 64),(R u87 Z1179 87)⟩,⟨Z1975,(R Z5489 u22 22),Z1975,Z1975⟩,⟨(R Z2759 u22 22),Z6372,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u65 Z239 65),Z3675,(R Z7340 u16 16),(R u65 Z239 65)⟩,⟨Z1368,(R (R Z4947 u76 76) u84 84),Z1368,Z1368⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5774,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2873,(R Z6570 u94 94),Z2873,Z2873⟩⟩,⟨⟨(R u43 Z521 43),Z3876,Z7475,(R u43 Z521 43)⟩,⟨(R u93 Z1610 93),(R Z5210 u22 22),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u109 Z2320 109),Z5972,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3083 124),(R Z6764 u16 16),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z958 u23 23),(R Z4265 u84 84),Z7673,(R Z958 u23 23)⟩,⟨(R u107 Z1819 107),(R Z5359 u84 84),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2549 113),Z6140,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3260,(R Z6868 u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3519,(R Z7171 u64 64),(R u65 Z66 65)⟩,⟨(R u87 Z1195 87),Z4624,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2020,Z5665,Z2020,Z2020⟩,⟨Z2781,Z6418,Z2781,Z2781⟩⟩,⟨⟨(R u8 Z305 8),Z3738,(R (R Z7367 u16 16) u94 94),(R u8 Z305 8)⟩,⟨Z1401,(R Z4994 u76 76),Z1401,Z1401⟩,⟨(R Z2204 u110 110),Z5797,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z2891,Z6640,Z2891,Z2891⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4060 u76 76) u84 84),(R Z7533 u94 94),(R u45 Z631 45)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5257,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6006,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u124 Z3103 124),Z6781,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z998,(R Z4312 u84 84),(R (R Z7740 u64 64) u94 94),Z998⟩,⟨Z1862,(R Z5390 u84 84),Z1862,Z1862⟩,⟨(R u49 Z2591 49),Z6212,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3305,Z6889,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3581,(R Z7291 u64 64),(R u65 Z125 65)⟩,⟨(R (R Z1253 u72 72) u84 84),Z4688,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u8 Z2053 8),Z5685,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2818,Z6450,Z2818,Z2818⟩⟩,⟨⟨(R u8 Z360 8),Z3795,(R (R Z7387 u16 16) u64 64),(R u8 Z360 8)⟩,⟨(R u124 Z1446 124),(R Z5027 u76 76),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u107 Z2232 107),Z5819,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 Z2973 124),(R Z6686 u64 64),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z756,(R Z4106 u76 76),(R Z7599 u94 94),Z756⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5287,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2490 49),Z6048,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3167,Z6812,Z3167,Z3167⟩⟩,⟨⟨(R (R (R Z1063 u22 22) u23 23) u29 29),(R Z4354 u22 22),(R (R Z7786 u64 64) u94 94),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨Z1882,(R Z5417 u84 84),Z1882,Z1882⟩,⟨(R Z2650 u60 60),(R (R Z6258 u16 16) u94 94),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3328,Z6976,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3415,(R (R Z7059 u16 16) u94 94),(R u1 Z18 1)⟩,⟨Z1137,Z4508,Z7828,Z1137⟩,⟨Z1955,(R Z5475 u22 22),Z1955,Z1955⟩,⟨(R u113 Z2718 113),Z6326,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3635,(R Z7326 u16 16),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u90 Z1348 90),(R Z4931 u76 76),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2081,Z5760,Z2081,Z2081⟩,⟨Z2856,Z6518,Z2856,Z2856⟩⟩,⟨⟨Z474,Z3843,Z7429,Z474⟩,⟨Z1591,(R Z5056 u76 76),Z1591,Z1591⟩,⟨(R u107 Z2273 107),Z5858,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z6734,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z899,Z4224,(R Z7653 u94 94),Z899⟩,⟨Z1779,(R (R Z5320 u22 22) u84 84),Z1779,Z1779⟩,⟨(R u113 Z2521 113),Z6096,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3235 u64 64),(R Z6847 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3491,(R Z7139 u94 94),(R u1 Z37 1)⟩,⟨(R u87 Z1183 87),Z4584,(R Z7851 u64 64),(R u87 Z1183 87)⟩,⟨Z1982,(R Z5494 u22 22),Z1982,Z1982⟩,⟨Z2768,Z6384,Z2768,Z2768⟩⟩,⟨⟨(R u8 Z260 8),Z3683,(R (R Z7353 u16 16) u94 94),(R u8 Z260 8)⟩,⟨Z1382,(R (R Z4954 u22 22) u76 76),Z1382,Z1382⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5779,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2877,(R Z6582 u94 94),Z2877,Z2877⟩⟩,⟨⟨(R u107 Z554 107),Z3881,Z7480,(R u107 Z554 107)⟩,⟨(R u93 Z1614 93),(R Z5215 u22 22),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z5982,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨(R u124 Z3090 124),(R Z6768 u16 16),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u87 Z980 87),(R Z4276 u84 84),(R Z7677 u64 64),(R u87 Z980 87)⟩,⟨Z1837,(R Z5374 u84 84),Z1837,Z1837⟩,⟨(R u113 Z2553 113),Z6156,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R u124 Z3291 124),Z6872,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3525,(R Z7183 u16 16),(R u65 Z70 65)⟩,⟨(R u87 Z1199 87),Z4636,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2029,Z5670,Z2029,Z2029⟩,⟨Z2786,Z6426,Z2786,Z2786⟩⟩,⟨⟨(R u87 Z340 87),Z3760,(R Z7373 u16 16),(R u87 Z340 87)⟩,⟨Z1409,(R Z5001 u76 76),Z1409,Z1409⟩,⟨(R u43 Z2213 43),Z5802,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2916,Z6654,Z2916,Z2916⟩⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110),(R Z4076 u76 76),Z7552,(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110)⟩,⟨Z1660,Z5271,Z1660,Z1660⟩,⟨(R Z2456 u64 64),Z6016,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u45 Z3111 45),Z6788,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z1002,(R Z4330 u22 22),Z7754,Z1002⟩,⟨Z1867,(R Z5396 u84 84),Z1867,Z1867⟩,⟨(R u113 Z2605 113),Z6220,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3314,Z6898,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3598,(R Z7301 u16 16),(R u65 Z130 65)⟩,⟨(R (R Z1279 u26 26) u29 29),Z4695,(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u8 Z2058 8),Z5693,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u87 Z2823 87),Z6464,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u8 Z369 8),Z3813,(R (R Z7391 u16 16) u64 64),(R u8 Z369 8)⟩,⟨(R u93 Z1507 93),(R Z5031 u76 76),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u107 Z2236 107),Z5826,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u90 Z2979 90),Z6696,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R Z774 u77 77),(R Z4117 u76 76),(R Z7617 u64 64),(R Z774 u77 77)⟩,⟨Z1731,Z5292,Z1731,Z1731⟩,⟨(R u49 Z2495 49),Z6056,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3180 u64 64),Z6822,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z1068 u23 23) u29 29),(R Z4363 u22 22),(R Z7791 u94 94),(R (R Z1068 u23 23) u29 29)⟩,⟨Z1887,(R Z5447 u22 22),Z1887,Z1887⟩,⟨Z2660,(R Z6274 u16 16),Z2660,Z2660⟩,⟨Z3357,Z6997,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3433,(R Z7065 u16 16),(R u65 Z23 65)⟩,⟨Z1144,Z4512,Z7834,Z1144⟩,⟨Z1962,(R Z5480 u22 22),Z1962,Z1962⟩,⟨Z2731,Z6340,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z206 1),Z3651,(R Z7332 u16 16),(R u1 Z206 1)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z4936 u76 76),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2089,Z5764,Z2089,Z2089⟩,⟨(R Z2865 u64 64),Z6544,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3849,(R Z7452 u64 64),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u93 Z1601 93),(R Z5199 u84 84),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u45 Z2300 45),Z5865,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3037 107),Z6740,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z907 u26 26),Z4236,(R (R Z7659 u64 64) u94 94),(R Z907 u26 26)⟩,⟨Z1784,(R (R Z5325 u22 22) u84 84),Z1784,Z1784⟩,⟨(R u49 Z2525 49),(R Z6108 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3239,(R (R Z6855 u64 64) u94 94),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3498,(R Z7151 u64 64),(R u1 Z42 1)⟩,⟨(R u87 Z1187 87),Z4595,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R Z1991 u110 110),(R Z5499 u22 22),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2773,Z6394,Z2773,Z2773⟩⟩,⟨⟨Z283,Z3708,(R Z7357 u16 16),Z283⟩,⟨Z1388,(R (R Z4959 u22 22) u76 76),Z1388,Z1388⟩,⟨Z2175,Z5785,Z2175,Z2175⟩,⟨Z2881,(R Z6594 u94 94),Z2881,Z2881⟩⟩,⟨⟨(R Z559 u76 76),Z3885,(R Z7500 u64 64),(R Z559 u76 76)⟩,⟨(R u87 Z1618 87),(R Z5220 u22 22),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2334 45),Z5990,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3095 124),(R Z6772 u16 16),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z990,(R Z4288 u84 84),Z7682,Z990⟩,⟨Z1847,(R Z5378 u84 84),Z1847,Z1847⟩,⟨(R u113 Z2557 113),Z6178,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R u124 Z3295 124),(R Z6877 u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3548,(R Z7237 u64 64),(R u1 Z89 1)⟩,⟨Z1219,Z4652,Z1219,Z1219⟩,⟨Z2044,Z5675,Z2044,Z2044⟩,⟨Z2792,Z6434,Z2792,Z2792⟩⟩,⟨⟨Z344,Z3764,(R Z7377 u16 16),Z344⟩,⟨Z1413,(R Z5016 u76 76),Z1413,Z1413⟩,⟨(R u43 Z2223 43),Z5807,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2937 113),Z6666,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z724,(R Z4084 u76 76),Z7557,Z724⟩,⟨Z1671,Z5276,Z1671,Z1671⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6025 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u109 Z3139 109),Z6796,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z1006,(R Z4340 u22 22),(R Z7765 u64 64),Z1006⟩,⟨Z1874,(R Z5403 u84 84),Z1874,Z1874⟩,⟨(R u113 Z2616 113),(R Z6236 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3320,(R Z6926 u16 16),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3603,(R Z7307 u16 16),(R u8 Z148 8)⟩,⟨(R u93 (R u90 Z1286 90) 93),Z4708,(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨(R u8 Z2062 8),Z5698,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u87 Z2832 87),Z6472,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3818,(R (R Z7396 u16 16) u64 64),(R (R u8 Z377 8) u16 16)⟩,⟨(R (R u93 (R Z1516 u77 77) 93) u94 94),(R Z5037 u76 76),(R (R u93 (R Z1516 u77 77) 93) u94 94),(R (R u93 (R Z1516 u77 77) 93) u94 94)⟩,⟨(R u107 Z2240 107),Z5831,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 (R u90 Z2985 90) 124),Z6713,(R u124 (R u90 Z2985 90) 124),(R u124 (R u90 Z2985 90) 124)⟩⟩,⟨⟨Z813,(R Z4192 u84 84),(R Z7626 u64 64),Z813⟩,⟨Z1754,Z5299,Z1754,Z1754⟩,⟨(R u113 Z2506 113),(R Z6068 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3185,Z6827,Z3185,Z3185⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4367 u22 22),Z7797,(R u93 Z1076 93)⟩,⟨(R u45 Z1892 45),(R Z5452 u22 22),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u124 Z2668 124),(R Z6288 u16 16),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3380,Z7016,Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3394,(R Z7026 u64 64),(R u1 Z4 1)⟩,⟨Z1124,Z4484,(R Z7807 u64 64),Z1124⟩,⟨(R u109 Z1924 109),(R Z5467 u22 22),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2688 49),Z6300,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z161,Z3615,(R Z7314 u16 16),Z161⟩,⟨(R u90 Z1335 90),(R (R Z4921 u76 76) u84 84),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u8 Z2067 8),Z5707,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2843,Z6484,Z2843,Z2843⟩⟩,⟨⟨Z429,Z3827,Z7406,Z429⟩,⟨(R (R (R Z1542 u14 14) u26 26) u29 29),(R Z5045 u76 76),(R (R (R Z1542 u14 14) u26 26) u29 29),(R (R (R Z1542 u14 14) u26 26) u29 29)⟩,⟨(R u43 Z2246 43),Z5845,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u90 Z2990 90),Z6721,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4205,Z7644,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1770,Z5308,Z1770,Z1770⟩,⟨(R u113 Z2512 113),Z6078,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R (R Z3208 u94 94) u110 110),Z6840,(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3460,Z7101,(R u65 Z28 65)⟩,⟨(R u87 Z1176 87),Z4564,(R Z7841 u64 64),(R u87 Z1176 87)⟩,⟨Z1969,(R Z5486 u22 22),Z1969,Z1969⟩,⟨Z2748,Z6356,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z227 65),Z3671,(R Z7337 u16 16),(R u65 Z227 65)⟩,⟨Z1361,(R (R Z4944 u76 76) u84 84),Z1361,Z1361⟩,⟨(R Z2099 u72 72),Z5770,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2870,Z6562,Z2870,Z2870⟩⟩,⟨⟨(R u90 Z505 90),Z3873,(R Z7467 u64 64),(R u90 Z505 90)⟩,⟨(R u87 Z1606 87),(R Z5204 u84 84),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2310 45),Z5962,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 Z3079 124),Z6754,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z932 u84 84),Z4252,Z7668,(R Z932 u84 84)⟩,⟨Z1807,(R Z5356 u84 84),Z1807,Z1807⟩,⟨(R u49 Z2530 49),Z6124,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3248,Z6863,Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3506,(R Z7162 u64 64),(R u65 Z63 65)⟩,⟨(R u87 Z1192 87),Z4616,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2006,(R Z5508 u22 22),Z2006,Z2006⟩,⟨Z2778,Z6406,Z2778,Z2778⟩⟩,⟨⟨Z300,Z3719,(R (R Z7364 u16 16) u94 94),Z300⟩,⟨Z1395,(R (R Z4965 u22 22) u76 76),Z1395,Z1395⟩,⟨Z2201,Z5792,Z2201,Z2201⟩,⟨Z2886,Z6630,Z2886,Z2886⟩⟩,⟨⟨Z589,(R Z4055 u76 76),(R Z7511 u64 64),Z589⟩,⟨Z1636,Z5252,Z1636,Z1636⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6000,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u124 Z3100 124),(R Z6777 u16 16),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z995,(R Z4306 u84 84),Z7719,Z995⟩,⟨Z1856,(R Z5385 u84 84),Z1856,Z1856⟩,⟨(R u49 Z2579 49),(R Z6198 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R u124 Z3302 124),Z6886,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3572,(R Z7282 u64 64),(R u65 Z116 65)⟩,⟨(R u87 Z1231 87),Z4676,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2050,Z5681,Z2050,Z2050⟩,⟨(R Z2813 u23 23),Z6444,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u8 Z356 8),Z3774,(R Z7384 u16 16),(R u8 Z356 8)⟩,⟨(R (R Z1435 u26 26) u60 60),(R Z5022 u76 76),(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,⟨(R u107 Z2228 107),Z5816,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z2968 u26 26) u60 60),Z6680,(R (R Z2968 u26 26) u60 60),(R (R Z2968 u26 26) u60 60)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4096 u76 76),Z7574,(R Z749 u16 16)⟩,⟨Z1678,Z5284,Z1678,Z1678⟩,⟨(R Z2483 u110 110),Z6036,(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6805 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1014,(R Z4350 u22 22),(R Z7782 u94 94),Z1014⟩,⟨Z1879,(R Z5411 u84 84),Z1879,Z1879⟩,⟨Z2640,(R Z6246 u16 16),Z2640,Z2640⟩,⟨Z3325,Z6953,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3405,(R Z7055 u16 16),(R u1 Z9 1)⟩,⟨Z1131,Z4498,Z7819,Z1131⟩,⟨(R u109 Z1936 109),(R Z5472 u22 22),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2712 113),(R Z6316 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3619,(R (R Z7319 u16 16) u64 64),(R (R Z190 u72 72) u84 84)⟩,⟨(R u90 Z1342 90),(R Z4928 u76 76),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2077,Z5756,Z2077,Z2077⟩,⟨Z2850,(R Z6492 u64 64),Z2850,Z2850⟩⟩,⟨⟨(R Z455 u77 77),Z3832,(R Z7422 u64 64),(R Z455 u77 77)⟩,⟨Z1578,(R Z5050 u76 76),Z1578,Z1578⟩,⟨(R u107 Z2269 107),Z5853,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u43 Z3011 43),(R Z6730 u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4216,Z7650,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1774,(R (R Z5317 u22 22) u84 84),Z1774,Z1774⟩,⟨(R u113 Z2517 113),Z6086,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3229,Z6844,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3467,Z7110,(R u65 Z34 65)⟩,⟨(R u87 Z1180 87),Z4574,(R Z7847 u64 64),(R u87 Z1180 87)⟩,⟨Z1976,(R Z5490 u22 22),Z1976,Z1976⟩,⟨(R Z2760 u22 22),Z6374,(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R Z244 u77 77),Z3677,(R Z7341 u16 16),(R Z244 u77 77)⟩,⟨Z1369,(R (R Z4948 u76 76) u84 84),Z1369,Z1369⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5775,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2874,(R Z6574 u94 94),Z2874,Z2874⟩⟩,⟨⟨(R u43 Z522 43),Z3877,Z7476,(R u43 Z522 43)⟩,⟨(R u93 Z1611 93),(R Z5212 u22 22),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u109 Z2322 109),Z5976,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3085 124),(R Z6765 u16 16),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z959 u23 23),(R Z4266 u84 84),Z7674,(R Z959 u23 23)⟩,⟨(R u107 Z1827 107),(R Z5361 u84 84),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2550 113),Z6142,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3261,Z6869,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3521,(R Z7174 u16 16),(R u65 Z67 65)⟩,⟨(R u87 Z1196 87),Z4626,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2021,Z5666,Z2021,Z2021⟩,⟨Z2782,Z6420,Z2782,Z2782⟩⟩,⟨⟨(R u8 Z307 8),Z3756,(R (R (R Z7369 u16 16) u64 64) u94 94),(R u8 Z307 8)⟩,⟨Z1403,(R Z4995 u76 76),Z1403,Z1403⟩,⟨Z2205,Z5798,Z2205,Z2205⟩,⟨Z2892,Z6646,Z2892,Z2892⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4062 u22 22) u76 76),(R Z7535 u94 94),(R u45 Z633 45)⟩,⟨(R (R Z1651 u16 16) u64 64),Z5268,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6007,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u124 Z3104 124),Z6783,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z999,(R Z4321 u22 22),Z7742,Z999⟩,⟨Z1863,(R Z5391 u84 84),Z1863,Z1863⟩,⟨(R u113 Z2602 113),Z6214,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨(R u124 Z3307 124),(R Z6892 u94 94),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3582,(R Z7293 u16 16),(R u65 Z126 65)⟩,⟨Z1254,Z4692,Z1254,Z1254⟩,⟨Z2054,Z5686,Z2054,Z2054⟩,⟨(R u87 Z2820 87),Z6454,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u8 Z363 8),Z3800,(R Z7388 u16 16),(R u8 Z363 8)⟩,⟨(R u124 (R u90 Z1452 90) 124),(R Z5028 u76 76),(R u124 (R u90 Z1452 90) 124),(R u124 (R u90 Z1452 90) 124)⟩,⟨(R u107 Z2233 107),Z5822,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 Z2975 124),(R Z6688 u64 64),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z758,(R Z4108 u76 76),(R Z7601 u94 94),Z758⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5288,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2491 49),Z6050,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3176,(R Z6817 u64 64),Z3176,Z3176⟩⟩,⟨⟨(R (R (R Z1064 u22 22) u23 23) u29 29),(R Z4356 u22 22),(R Z7787 u94 94),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨Z1884,(R Z5444 u22 22),Z1884,Z1884⟩,⟨Z2651,(R (R Z6260 u16 16) u94 94),Z2651,Z2651⟩,⟨Z3333,(R Z6981 u64 64),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3417,(R Z7062 u16 16),(R u65 Z19 65)⟩,⟨Z1140,Z4509,(R Z7829 u64 64),Z1140⟩,⟨Z1956,(R Z5476 u22 22),Z1956,Z1956⟩,⟨(R u113 Z2719 113),Z6328,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z194,Z3637,(R Z7327 u16 16),Z194⟩,⟨(R u90 Z1349 90),(R Z4932 u76 76),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2083,Z5761,Z2083,Z2083⟩,⟨Z2859,Z6524,Z2859,Z2859⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3845,(R Z7433 u64 64),(R (R Z480 u14 14) u26 26)⟩,⟨(R (R Z1593 u23 23) u29 29),(R (R Z5193 u22 22) u84 84),(R (R Z1593 u23 23) u29 29),(R (R Z1593 u23 23) u29 29)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z5859,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z6736,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z4228,(R Z7654 u94 94),(R (R Z904 u22 22) u26 26)⟩,⟨Z1780,(R (R Z5321 u22 22) u84 84),Z1780,Z1780⟩,⟨Z2522,(R Z6098 u64 64),Z2522,Z2522⟩,⟨(R Z3236 u64 64),(R Z6849 u94 94),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3493,(R Z7141 u94 94),(R u1 Z38 1)⟩,⟨(R u87 Z1184 87),Z4586,(R Z7852 u64 64),(R u87 Z1184 87)⟩,⟨Z1985,(R Z5495 u22 22),Z1985,Z1985⟩,⟨Z2769,Z6386,Z2769,Z2769⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3684,(R Z7354 u16 16),(R (R Z272 u14 14) u22 22)⟩,⟨Z1383,(R (R Z4956 u22 22) u76 76),Z1383,Z1383⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5781,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2878,(R Z6586 u94 94),Z2878,Z2878⟩⟩,⟨⟨(R u107 Z556 107),Z3882,(R Z7482 u64 64),(R u107 Z556 107)⟩,⟨(R u87 Z1615 87),(R Z5216 u22 22),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 Z2330 45),Z5984,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3091 124),(R Z6769 u16 16),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u87 Z981 87),(R Z4280 u84 84),Z7678,(R u87 Z981 87)⟩,⟨Z1838,(R Z5375 u84 84),Z1838,Z1838⟩,⟨(R u113 Z2554 113),Z6160,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3292,(R Z6873 u64 64),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3545,(R (R Z7187 u16 16) u64 64),(R u65 Z71 65)⟩,⟨(R u87 Z1200 87),Z4644,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2032,Z5671,Z2032,Z2032⟩,⟨Z2787,Z6428,Z2787,Z2787⟩⟩,⟨⟨Z341,Z3761,(R Z7374 u16 16),Z341⟩,⟨Z1410,(R Z5012 u76 76),Z1410,Z1410⟩,⟨(R u43 Z2214 43),Z5803,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2921 113),Z6658,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110),(R Z4081 u76 76),Z7553,(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110)⟩,⟨Z1661,Z5272,Z1661,Z1661⟩,⟨(R Z2457 u16 16),Z6020,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u45 Z3117 45),Z6790,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z1003,(R Z4332 u22 22),Z7755,Z1003⟩,⟨Z1869,(R Z5398 u84 84),Z1869,Z1869⟩,⟨(R u113 Z2612 113),Z6226,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3317,(R Z6900 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z139,Z3599,(R Z7302 u16 16),Z139⟩,⟨(R u93 (R u90 Z1281 90) 93),Z4696,(R u93 (R u90 Z1281 90) 93),(R u93 (R u90 Z1281 90) 93)⟩,⟨(R u8 Z2059 8),Z5694,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R u87 Z2828 87),Z6466,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u8 Z372 8),Z3814,(R Z7392 u16 16),(R u8 Z372 8)⟩,⟨(R u93 Z1510 93),(R Z5032 u76 76),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u107 Z2237 107),Z5827,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u90 Z2982 90),(R Z6698 u64 64),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R Z776 u77 77),(R Z4119 u76 76),Z7619,(R Z776 u77 77)⟩,⟨Z1742,Z5293,Z1742,Z1742⟩,⟨(R u49 Z2496 49),Z6060,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3181 u64 64),Z6823,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u93 (R u87 Z1070 87) 93),(R Z4364 u22 22),(R Z7792 u94 94),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z1888,(R Z5448 u22 22),Z1888,Z1888⟩,⟨(R u124 Z2662 124),(R Z6276 u16 16),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3372,(R Z7003 u94 94),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3434,(R (R Z7067 u16 16) u64 64),(R u65 Z24 65)⟩,⟨(R Z1145 u94 94),Z4554,(R Z7836 u64 64),(R Z1145 u94 94)⟩,⟨Z1964,(R Z5481 u22 22),Z1964,Z1964⟩,⟨Z2734,(R Z6346 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z211 1),Z3652,(R Z7333 u16 16),(R u1 Z211 1)⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R (R Z4937 u22 22) u76 76) u84 84),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2092,Z5766,Z2092,Z2092⟩,⟨(R Z2866 u64 64),Z6552,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u78 Z492 78),Z3854,(R Z7455 u94 94),(R u78 Z492 78)⟩,⟨(R u93 Z1602 93),(R Z5200 u84 84),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u45 Z2301 45),Z5868,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3041 107),Z6742,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4238,Z7661,(R (R Z908 u22 22) u26 26)⟩,⟨(R u43 Z1789 43),(R (R Z5326 u22 22) u84 84),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2526 49),Z6112,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3241,Z6856,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3500,(R Z7157 u64 64),(R u1 Z43 1)⟩,⟨(R u87 Z1188 87),Z4600,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R Z1993 u110 110),(R Z5501 u22 22),(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2774,(R Z6398 u64 64),Z2774,Z2774⟩⟩,⟨⟨(R u78 Z290 78),Z3710,(R Z7358 u16 16),(R u78 Z290 78)⟩,⟨Z1390,(R (R Z4960 u22 22) u76 76),Z1390,Z1390⟩,⟨Z2176,Z5788,Z2176,Z2176⟩,⟨Z2882,Z6606,Z2882,Z2882⟩⟩,⟨⟨Z579,Z3886,Z7502,Z579⟩,⟨Z1625,(R Z5221 u22 22),Z1625,Z1625⟩,⟨(R u45 Z2335 45),Z5991,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3096 124),(R Z6773 u16 16),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z991,(R Z4294 u84 84),(R Z7684 u64 64),Z991⟩,⟨Z1849,(R Z5380 u84 84),Z1849,Z1849⟩,⟨(R u113 Z2558 113),Z6182,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R u124 Z3296 124),(R Z6880 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3553,(R Z7261 u94 94),(R u1 Z91 1)⟩,⟨(R u8 Z1220 8),Z4654,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2046,Z5676,Z2046,Z2046⟩,⟨Z2793,Z6436,Z2793,Z2793⟩⟩,⟨⟨(R u87 Z345 87),Z3765,(R Z7379 u16 16),(R u87 Z345 87)⟩,⟨Z1418,(R Z5017 u76 76),Z1418,Z1418⟩,⟨(R u43 Z2224 43),Z5809,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2942,(R Z6670 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z738,(R Z4086 u76 76),Z7558,Z738⟩,⟨(R Z1672 u94 94),Z5278,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨Z2479,(R Z6026 u64 64),Z2479,Z2479⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6800,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1007,(R Z4344 u22 22),(R Z7770 u94 94),Z1007⟩,⟨Z1875,(R Z5404 u84 84),Z1875,Z1875⟩,⟨(R u113 Z2617 113),(R Z6238 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3321,(R Z6927 u16 16),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3604,(R Z7308 u16 16),(R u8 Z152 8)⟩,⟨(R u93 (R u90 Z1287 90) 93),Z4716,(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨Z2063,Z5700,Z2063,Z2063⟩,⟨(R u87 Z2833 87),Z6474,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3820,(R (R Z7397 u16 16) u64 64),(R (R u8 Z378 8) u16 16)⟩,⟨(R (R u93 (R Z1517 u77 77) 93) u94 94),(R Z5038 u76 76),(R (R u93 (R Z1517 u77 77) 93) u94 94),(R (R u93 (R Z1517 u77 77) 93) u94 94)⟩,⟨(R u107 Z2241 107),Z5837,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z2986 124),(R Z6715 u16 16),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u78 Z819 78),(R Z4193 u22 22),(R Z7629 u64 64),(R u78 Z819 78)⟩,⟨Z1755,Z5301,Z1755,Z1755⟩,⟨(R u113 Z2507 113),Z6070,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3186,(R Z6828 u64 64),Z3186,Z3186⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4368 u22 22),Z7803,(R u93 Z1077 93)⟩,⟨(R u45 Z1898 45),(R Z5453 u22 22),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u124 Z2671 124),(R (R Z6290 u16 16) u64 64),(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3382,(R Z7021 u64 64),Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3395,(R Z7033 u64 64),(R u1 Z5 1)⟩,⟨Z1125,Z4488,(R Z7811 u64 64),Z1125⟩,⟨(R u109 Z1925 109),(R Z5468 u22 22),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2692 49),Z6302,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z165,Z3616,(R Z7315 u16 16),Z165⟩,⟨(R u90 Z1336 90),(R (R Z4922 u22 22) u76 76),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u8 Z2068 8),Z5753,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2844,Z6486,Z2844,Z2844⟩⟩,⟨⟨(R u65 Z434 65),Z3829,Z7408,(R u65 Z434 65)⟩,⟨(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R Z5046 u76 76),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29)⟩,⟨(R u43 Z2247 43),Z5846,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u90 Z2991 90),(R Z6722 u94 94),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4206,Z7645,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1771,Z5309,Z1771,Z1771⟩,⟨(R u113 Z2513 113),Z6080,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R (R Z3209 u94 94) u110 110),Z6841,(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3463,(R Z7106 u64 64),(R u65 Z29 65)⟩,⟨(R u87 Z1177 87),Z4568,(R Z7842 u64 64),(R u87 Z1177 87)⟩,⟨Z1972,(R Z5487 u22 22),Z1972,Z1972⟩,⟨(R Z2756 u22 22),Z6364,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u65 Z232 65),Z3672,(R Z7338 u16 16),(R u65 Z232 65)⟩,⟨Z1362,(R (R Z4945 u76 76) u84 84),Z1362,Z1362⟩,⟨(R Z2100 u72 72),Z5772,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2871,(R Z6566 u64 64),Z2871,Z2871⟩⟩,⟨⟨Z512,Z3874,Z7468,Z512⟩,⟨(R u87 Z1607 87),(R Z5206 u84 84),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2311 45),Z5964,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u124 Z3080 124),Z6758,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z936,(R (R Z4254 u22 22) u84 84),Z7669,Z936⟩,⟨(R u107 Z1815 107),(R Z5357 u84 84),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2531 49),Z6126,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3252,Z6865,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3510,(R Z7166 u64 64),(R u65 Z64 65)⟩,⟨(R u87 Z1193 87),Z4618,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2017,Z5663,Z2017,Z2017⟩,⟨Z2779,Z6410,Z2779,Z2779⟩⟩,⟨⟨(R u8 Z302 8),Z3722,(R (R Z7365 u16 16) u94 94),(R u8 Z302 8)⟩,⟨Z1397,(R Z4992 u76 76),Z1397,Z1397⟩,⟨(R Z2202 u110 110),Z5795,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2888,Z6634,Z2888,Z2888⟩⟩,⟨⟨(R Z590 u16 16),(R Z4056 u76 76),Z7525,(R Z590 u16 16)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5254,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6002,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u124 Z3101 124),(R (R Z6778 u16 16) u64 64),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z996,(R Z4308 u84 84),(R Z7729 u64 64),Z996⟩,⟨Z1858,(R Z5388 u84 84),Z1858,Z1858⟩,⟨(R u49 Z2587 49),Z6208,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨(R u124 Z3303 124),Z6887,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3575,(R Z7286 u64 64),(R u65 Z117 65)⟩,⟨(R u87 Z1236 87),Z4678,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2051,Z5682,Z2051,Z2051⟩,⟨Z2815,(R Z6446 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R u8 Z357 8),Z3793,(R Z7385 u16 16),(R u8 Z357 8)⟩,⟨(R u90 Z1440 90),(R Z5023 u76 76),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2229 107),Z5817,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2971 u26 26),Z6682,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z750,(R Z4100 u76 76),(R Z7577 u64 64),Z750⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5285,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2484 u110 110),(R Z6040 u16 16),(R Z2484 u110 110),(R Z2484 u110 110)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6808,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1015,(R Z4351 u22 22),(R Z7783 u94 94),Z1015⟩,⟨Z1880,(R Z5413 u84 84),Z1880,Z1880⟩,⟨Z2647,(R Z6248 u16 16),Z2647,Z2647⟩,⟨Z3326,Z6965,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3412,(R Z7056 u16 16),(R u1 Z12 1)⟩,⟨Z1133,Z4500,(R Z7822 u64 64),Z1133⟩,⟨Z1939,(R Z5473 u22 22),Z1939,Z1939⟩,⟨(R u113 Z2713 113),Z6320,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3620,(R Z7320 u16 16),(R (R Z191 u76 76) u84 84)⟩,⟨(R u90 Z1343 90),(R Z4929 u76 76),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2078,Z5757,Z2078,Z2078⟩,⟨Z2852,Z6494,Z2852,Z2852⟩⟩,⟨⟨Z459,Z3835,Z7424,Z459⟩,⟨Z1579,(R Z5052 u76 76),Z1579,Z1579⟩,⟨(R u107 Z2270 107),Z5855,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u43 Z3016 43),(R Z6732 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4220,(R Z7651 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1776,(R (R Z5318 u22 22) u84 84),Z1776,Z1776⟩,⟨(R u113 Z2518 113),Z6092,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3232 u64 64),Z6845,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3488,Z7112,Z35⟩,⟨(R u87 Z1181 87),Z4576,(R Z7848 u64 64),(R u87 Z1181 87)⟩,⟨Z1979,(R Z5492 u22 22),Z1979,Z1979⟩,⟨Z2762,Z6378,Z2762,Z2762⟩⟩,⟨⟨Z247,Z3679,(R (R Z7342 u16 16) u64 64),Z247⟩,⟨Z1371,(R (R Z4950 u76 76) u84 84),Z1371,Z1371⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5777,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2875,(R Z6578 u94 94),Z2875,Z2875⟩⟩,⟨⟨(R u43 Z531 43),Z3878,(R Z7478 u64 64),(R u43 Z531 43)⟩,⟨(R u93 (R u87 Z1612 87) 93),(R Z5213 u22 22),(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R u109 Z2323 109),Z5978,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3087 124),(R Z6766 u16 16),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z962 u23 23),(R Z4267 u84 84),Z7675,(R Z962 u23 23)⟩,⟨(R u107 Z1828 107),(R Z5362 u84 84),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2551 113),Z6148,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3262,Z6870,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3522,(R Z7176 u16 16),(R u65 Z68 65)⟩,⟨(R u87 Z1197 87),Z4628,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2022,Z5667,Z2022,Z2022⟩,⟨Z2783,Z6422,Z2783,Z2783⟩⟩,⟨⟨(R u8 Z309 8),Z3758,(R Z7371 u16 16),(R u8 Z309 8)⟩,⟨Z1407,(R Z4996 u76 76),Z1407,Z1407⟩,⟨(R Z2206 u110 110),Z5800,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u49 Z2898 49),Z6648,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u78 Z708 78),(R (R Z4063 u22 22) u76 76),(R Z7545 u64 64),(R u78 Z708 78)⟩,⟨Z1656,Z5269,Z1656,Z1656⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6008,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3105,Z6785,Z3105,Z3105⟩⟩,⟨⟨Z1000,(R Z4323 u22 22),Z7748,Z1000⟩,⟨Z1864,(R Z5392 u84 84),Z1864,Z1864⟩,⟨(R u113 Z2603 113),Z6216,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨(R u124 Z3308 124),Z6893,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3583,(R Z7295 u16 16),(R u65 Z127 65)⟩,⟨(R (R Z1275 u26 26) u29 29),Z4693,(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨(R u8 Z2056 8),Z5689,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2821,Z6456,Z2821,Z2821⟩⟩,⟨⟨(R u8 Z365 8),Z3810,(R Z7389 u16 16),(R u8 Z365 8)⟩,⟨(R u93 Z1503 93),(R Z5029 u76 76),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u107 Z2234 107),Z5823,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 (R u90 Z2976 90) 124),Z6692,(R u124 (R u90 Z2976 90) 124),(R u124 (R u90 Z2976 90) 124)⟩⟩,⟨⟨(R Z772 u77 77),(R Z4114 u76 76),Z7606,(R Z772 u77 77)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5290,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2492 49),Z6052,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3178,Z6819,Z3178,Z3178⟩⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R Z4361 u22 22),(R Z7788 u94 94),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1885,(R Z5445 u22 22),Z1885,Z1885⟩,⟨(R Z2652 u60 60),(R Z6270 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3339,Z6994,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3418,(R Z7063 u16 16),(R u65 Z20 65)⟩,⟨(R Z1142 u94 94),Z4510,(R Z7831 u64 64),(R Z1142 u94 94)⟩,⟨Z1959,(R Z5477 u22 22),Z1959,Z1959⟩,⟨(R u113 Z2720 113),Z6332,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3639,(R Z7328 u16 16),(R u1 Z195 1)⟩,⟨(R u90 Z1353 90),(R Z4933 u76 76),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2086,Z5762,Z2086,Z2086⟩,⟨(R Z2861 u64 64),(R Z6534 u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3847,Z7447,(R (R Z484 u14 14) u26 26)⟩,⟨(R u93 Z1599 93),(R Z5196 u84 84),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z5862,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z6738,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z4232,(R Z7656 u94 94),(R (R Z905 u22 22) u26 26)⟩,⟨Z1781,(R (R Z5322 u22 22) u84 84),Z1781,Z1781⟩,⟨(R u49 Z2523 49),(R Z6100 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3237,(R Z6850 u94 94),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3495,Z7146,(R u1 Z40 1)⟩,⟨(R u87 Z1185 87),Z4588,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1988,(R Z5497 u22 22),Z1988,Z1988⟩,⟨Z2770,Z6388,Z2770,Z2770⟩⟩,⟨⟨(R u78 Z281 78),Z3688,(R Z7355 u16 16),(R u78 Z281 78)⟩,⟨Z1385,(R (R Z4957 u22 22) u76 76),Z1385,Z1385⟩,⟨Z2155,Z5782,Z2155,Z2155⟩,⟨Z2879,(R Z6588 u94 94),Z2879,Z2879⟩⟩,⟨⟨(R u107 Z557 107),Z3883,(R Z7485 u64 64),(R u107 Z557 107)⟩,⟨(R u87 Z1616 87),(R Z5217 u22 22),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 Z2331 45),Z5986,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3093 124),(R (R Z6770 u16 16) u94 94),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z982,(R Z4282 u84 84),Z7679,Z982⟩,⟨Z1840,(R Z5376 u84 84),Z1840,Z1840⟩,⟨(R u113 Z2555 113),Z6162,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3293,Z6874,Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z87,Z3546,(R Z7229 u94 94),Z87⟩,⟨Z1201,Z4646,Z1201,Z1201⟩,⟨Z2038,Z5672,Z2038,Z2038⟩,⟨Z2789,Z6430,Z2789,Z2789⟩⟩,⟨⟨(R u87 Z342 87),Z3762,(R Z7375 u16 16),(R u87 Z342 87)⟩,⟨Z1411,(R Z5013 u76 76),Z1411,Z1411⟩,⟨(R u43 Z2221 43),Z5805,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u113 Z2924 113),Z6662,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),(R Z4082 u76 76),Z7554,(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110)⟩,⟨Z1668,Z5273,Z1668,Z1668⟩,⟨(R (R Z2458 u16 16) u64 64),Z6022,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u109 Z3134 109),(R Z6792 u64 64),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z1004,(R Z4334 u22 22),(R Z7758 u64 64),Z1004⟩,⟨Z1870,(R Z5401 u84 84),Z1870,Z1870⟩,⟨(R u113 Z2613 113),(R Z6230 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3318,(R Z6920 u16 16),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z141,Z3601,(R Z7303 u16 16),Z141⟩,⟨(R u90 Z1283 90),Z4702,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2060,Z5696,Z2060,Z2060⟩,⟨(R u87 Z2829 87),Z6468,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3816,(R Z7393 u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R (R u93 (R Z1513 u77 77) 93) u94 94),(R Z5034 u76 76),(R (R u93 (R Z1513 u77 77) 93) u94 94),(R (R u93 (R Z1513 u77 77) 93) u94 94)⟩,⟨(R u107 Z2238 107),Z5828,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 Z2983 124),(R Z6700 u64 64),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u78 Z806 78),(R Z4120 u76 76),Z7620,(R u78 Z806 78)⟩,⟨Z1745,Z5296,Z1745,Z1745⟩,⟨(R u49 Z2499 49),Z6062,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3182 u64 64),Z6824,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u87 Z1071 87),(R Z4365 u22 22),(R (R Z7793 u64 64) u94 94),(R u87 Z1071 87)⟩,⟨Z1889,(R Z5449 u22 22),Z1889,Z1889⟩,⟨(R u124 Z2665 124),(R Z6280 u16 16),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3375,(R Z7005 u94 94),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3436,Z7076,(R u65 Z25 65)⟩,⟨(R Z1146 u94 94),Z4556,Z7837,(R Z1146 u94 94)⟩,⟨Z1965,(R Z5482 u22 22),Z1965,Z1965⟩,⟨Z2736,(R Z6348 u64 64),Z2736,Z2736⟩⟩,⟨⟨(R u1 Z213 1),Z3653,(R (R Z7334 u16 16) u94 94),(R u1 Z213 1)⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R Z4940 u76 76) u84 84),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2096,Z5767,Z2096,Z2096⟩,⟨Z2867,Z6554,Z2867,Z2867⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3861,(R Z7457 u94 94),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u87 Z1603 87),(R Z5201 u84 84),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2307 45),Z5954,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u107 Z3042 107),(R Z6747 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u90 Z926 90),Z4240,Z7663,(R u90 Z926 90)⟩,⟨(R u43 Z1792 43),(R Z5353 u84 84),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2527 49),Z6116,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3242,Z6857,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3501,Z7158,(R u1 Z44 1)⟩,⟨(R u87 Z1189 87),Z4604,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R Z1994 u110 110),(R Z5502 u22 22),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2775,(R Z6400 u64 64),Z2775,Z2775⟩⟩,⟨⟨(R u78 Z291 78),Z3712,(R Z7360 u16 16),(R u78 Z291 78)⟩,⟨Z1391,(R (R Z4961 u22 22) u76 76),Z1391,Z1391⟩,⟨Z2177,Z5789,Z2177,Z2177⟩,⟨Z2883,Z6608,Z2883,Z2883⟩⟩,⟨⟨(R Z586 u16 16),Z3946,(R Z7503 u94 94),(R Z586 u16 16)⟩,⟨Z1626,Z5249,Z1626,Z1626⟩,⟨(R u45 Z2337 45),Z5992,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3097 124),(R Z6774 u16 16),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z992,(R Z4296 u84 84),(R Z7686 u64 64),Z992⟩,⟨Z1850,(R Z5381 u84 84),Z1850,Z1850⟩,⟨Z2574,Z6184,Z2574,Z2574⟩,⟨(R u124 Z3297 124),(R Z6882 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3555,Z7266,(R u1 Z100 1)⟩,⟨(R u8 Z1221 8),Z4656,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2047,Z5678,Z2047,Z2047⟩,⟨Z2795,Z6438,Z2795,Z2795⟩⟩,⟨⟨(R u87 Z346 87),Z3769,(R Z7380 u16 16),(R u87 Z346 87)⟩,⟨Z1419,(R Z5019 u76 76),Z1419,Z1419⟩,⟨(R u43 Z2225 43),Z5810,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2946,(R Z6672 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z746 u16 16),(R Z4088 u76 76),(R Z7560 u64 64),(R Z746 u16 16)⟩,⟨(R Z1673 u94 94),Z5280,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨Z2480,(R Z6027 u64 64),Z2480,Z2480⟩,⟨(R u109 Z3143 109),Z6801,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z1008,(R Z4346 u22 22),(R Z7772 u94 94),Z1008⟩,⟨Z1876,(R Z5406 u84 84),Z1876,Z1876⟩,⟨Z2626,(R Z6240 u16 16),Z2626,Z2626⟩,⟨Z3322,(R (R Z6931 u16 16) u64 64),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3609,(R Z7309 u16 16),(R u8 Z158 8)⟩,⟨(R u93 Z1292 93),Z4718,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u8 Z2064 8),Z5701,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2834,Z6476,Z2834,Z2834⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3823,Z7399,(R (R u8 Z379 8) u16 16)⟩,⟨(R u93 (R Z1518 u77 77) 93),(R Z5040 u76 76),(R u93 (R Z1518 u77 77) 93),(R u93 (R Z1518 u77 77) 93)⟩,⟨Z2242,Z5838,Z2242,Z2242⟩,⟨(R u124 (R u90 Z2987 90) 124),Z6716,(R u124 (R u90 Z2987 90) 124),(R u124 (R u90 Z2987 90) 124)⟩⟩,⟨⟨(R (R Z828 u72 72) u76 76),(R Z4194 u22 22),Z7637,(R (R Z828 u72 72) u76 76)⟩,⟨Z1756,Z5302,Z1756,Z1756⟩,⟨(R u113 Z2509 113),Z6072,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3189,Z6829,Z3189,Z3189⟩⟩,⟨⟨(R u93 (R u87 Z1082 87) 93),Z4474,Z7804,(R u93 (R u87 Z1082 87) 93)⟩,⟨(R u45 Z1899 45),(R Z5464 u22 22),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R Z2677 u84 84),(R (R Z6292 u16 16) u64 64),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3388,Z7022,Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3397,(R Z7035 u64 64),(R u1 Z7 1)⟩,⟨Z1127,Z4494,(R Z7814 u64 64),Z1127⟩,⟨(R u109 Z1930 109),(R Z5469 u22 22),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2694 49),Z6304,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3617,(R Z7316 u16 16),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u90 Z1337 90),(R Z4925 u76 76),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u8 Z2069 8),Z5754,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2846,Z6488,Z2846,Z2846⟩⟩,⟨⟨(R u65 Z440 65),Z3830,(R Z7410 u64 64),(R u65 Z440 65)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z5047 u76 76),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u43 Z2249 43),Z5848,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u90 Z2992 90),Z6723,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4207,Z7646,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1772,Z5312,Z1772,Z1772⟩,⟨(R u113 Z2515 113),Z6082,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R (R Z3210 u94 94) u110 110),Z6842,(R (R Z3210 u94 94) u110 110),(R (R Z3210 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3464,Z7108,(R u65 Z30 65)⟩,⟨(R u87 Z1178 87),Z4570,Z7843,(R u87 Z1178 87)⟩,⟨Z1973,(R Z5488 u22 22),Z1973,Z1973⟩,⟨(R Z2757 u22 22),(R Z6366 u94 94),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u65 Z233 65),Z3674,(R Z7339 u16 16),(R u65 Z233 65)⟩,⟨Z1365,(R (R Z4946 u76 76) u84 84),Z1365,Z1365⟩,⟨(R Z2101 u72 72),Z5773,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2872,(R Z6568 u64 64),Z2872,Z2872⟩⟩,⟨⟨(R u43 Z519 43),Z3875,Z7474,(R u43 Z519 43)⟩,⟨(R u93 (R u87 Z1609 87) 93),(R Z5207 u84 84),(R u93 (R u87 Z1609 87) 93),(R u93 (R u87 Z1609 87) 93)⟩,⟨(R u45 Z2312 45),(R Z5966 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3082 124),(R Z6763 u64 64),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z957 u23 23),(R (R Z4256 u22 22) u84 84),(R Z7672 u64 64),(R Z957 u23 23)⟩,⟨(R u107 Z1818 107),(R Z5358 u84 84),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2532 49),(R Z6134 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3258,Z6867,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3517,(R Z7169 u64 64),(R u65 Z65 65)⟩,⟨(R u87 Z1194 87),Z4620,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2018,Z5664,Z2018,Z2018⟩,⟨Z2780,(R Z6414 u94 94),Z2780,Z2780⟩⟩,⟨⟨(R u8 Z304 8),Z3735,(R (R Z7366 u16 16) u94 94),(R u8 Z304 8)⟩,⟨Z1400,(R Z4993 u76 76),Z1400,Z1400⟩,⟨(R Z2203 u110 110),Z5796,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z2889,Z6638,Z2889,Z2889⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4058 u76 76) u84 84),Z7526,(R Z591 u16 16)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5256,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6005,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u124 Z3102 124),Z6779,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z997,(R Z4309 u84 84),(R Z7737 u94 94),Z997⟩,⟨Z1859,(R Z5389 u84 84),Z1859,Z1859⟩,⟨(R u49 Z2588 49),Z6210,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3304,Z6888,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3578,(R Z7289 u64 64),(R u65 Z118 65)⟩,⟨Z1242,Z4680,Z1242,Z1242⟩,⟨Z2052,Z5683,Z2052,Z2052⟩,⟨(R u87 Z2817 87),(R Z6448 u64 64),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u8 Z359 8),Z3794,(R Z7386 u16 16),(R u8 Z359 8)⟩,⟨(R u124 (R u90 Z1443 90) 124),(R Z5024 u76 76),(R u124 (R u90 Z1443 90) 124),(R u124 (R u90 Z1443 90) 124)⟩,⟨(R u107 Z2230 107),Z5818,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z2972 u26 26) u60 60),Z6684,(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩⟩,⟨⟨Z755,(R Z4104 u76 76),Z7593,Z755⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5286,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R Z2485 u110 110),Z6044,(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨Z3158,Z6811,Z3158,Z3158⟩⟩,⟨⟨Z1042,(R Z4352 u22 22),(R Z7784 u94 94),Z1042⟩,⟨Z1881,(R Z5414 u84 84),Z1881,Z1881⟩,⟨(R Z2649 u60 60),(R Z6256 u16 16),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3327,(R Z6973 u94 94),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3413,(R Z7058 u16 16),(R u1 Z14 1)⟩,⟨Z1134,Z4506,Z7823,Z1134⟩,⟨Z1943,(R Z5474 u22 22),Z1943,Z1943⟩,⟨(R u113 Z2714 113),Z6324,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3632,(R Z7322 u16 16),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u90 Z1347 90),(R Z4930 u76 76),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2080,Z5759,Z2080,Z2080⟩,⟨Z2853,Z6508,Z2853,Z2853⟩⟩,⟨⟨Z463,Z3842,Z7428,Z463⟩,⟨Z1582,(R Z5053 u76 76),Z1582,Z1582⟩,⟨(R u124 (R u107 Z2271 107) 124),Z5856,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u43 Z3018 43),Z6733,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z883,Z4222,(R Z7652 u94 94),Z883⟩,⟨Z1778,(R (R Z5319 u22 22) u84 84),Z1778,Z1778⟩,⟨(R u113 Z2520 113),Z6094,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R Z3234 u64 64),Z6846,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3489,(R Z7117 u64 64),(R u1 Z36 1)⟩,⟨(R u87 Z1182 87),Z4582,(R Z7850 u64 64),(R u87 Z1182 87)⟩,⟨Z1981,(R Z5493 u22 22),Z1981,Z1981⟩,⟨Z2764,Z6380,Z2764,Z2764⟩⟩,⟨⟨(R u8 Z251 8),Z3680,(R Z7348 u16 16),(R u8 Z251 8)⟩,⟨Z1381,(R (R Z4951 u76 76) u84 84),Z1381,Z1381⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5778,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2876,(R Z6580 u94 94),Z2876,Z2876⟩⟩,⟨⟨(R u107 Z551 107),Z3880,Z7479,(R u107 Z551 107)⟩,⟨(R u93 (R u87 Z1613 87) 93),(R Z5214 u22 22),(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨(R u109 Z2325 109),Z5980,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3089 124),(R Z6767 u16 16),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u87 Z979 87),(R Z4274 u84 84),Z7676,(R u87 Z979 87)⟩,⟨Z1833,(R Z5373 u84 84),Z1833,Z1833⟩,⟨(R u113 Z2552 113),Z6152,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3263,Z6871,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3524,(R Z7182 u16 16),(R u65 Z69 65)⟩,⟨(R u87 Z1198 87),Z4630,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2025,Z5668,Z2025,Z2025⟩,⟨Z2784,Z6424,Z2784,Z2784⟩⟩,⟨⟨(R Z326 u23 23),Z3759,(R Z7372 u16 16),(R Z326 u23 23)⟩,⟨Z1408,(R Z4998 u76 76),Z1408,Z1408⟩,⟨(R u43 Z2212 43),Z5801,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u49 Z2902 49),(R Z6650 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u110 110),(R (R Z4064 u22 22) u76 76),(R Z7551 u64 64),(R (R u78 (R Z719 u77 77) 78) u110 110)⟩,⟨Z1657,Z5270,Z1657,Z1657⟩,⟨Z2435,Z6012,Z2435,Z2435⟩,⟨(R u45 Z3108 45),Z6787,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z1001,(R Z4324 u22 22),Z7750,Z1001⟩,⟨Z1866,(R Z5395 u84 84),Z1866,Z1866⟩,⟨(R u113 Z2604 113),Z6218,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨(R u124 Z3309 124),Z6895,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3585,(R Z7297 u16 16),(R u65 Z128 65)⟩,⟨(R (R Z1276 u26 26) u29 29),Z4694,(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨Z2057,Z5691,Z2057,Z2057⟩,⟨(R u87 Z2822 87),(R Z6458 u94 94),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u8 Z366 8),Z3811,(R Z7390 u16 16),(R u8 Z366 8)⟩,⟨(R u93 Z1505 93),(R Z5030 u76 76),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u107 Z2235 107),Z5824,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2978,Z6694,Z2978,Z2978⟩⟩,⟨⟨(R Z773 u77 77),(R Z4116 u76 76),Z7612,(R Z773 u77 77)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5291,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2494 49),Z6054,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3179 u64 64),(R Z6820 u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z1067 u22 22) u29 29),(R Z4362 u22 22),(R (R Z7790 u64 64) u94 94),(R (R Z1067 u22 22) u29 29)⟩,⟨Z1886,(R Z5446 u22 22),Z1886,Z1886⟩,⟨(R u124 Z2659 124),(R Z6272 u16 16),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3341,Z6995,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3432,(R Z7064 u16 16),(R u65 Z22 65)⟩,⟨(R Z1143 u94 94),Z4511,Z7833,(R Z1143 u94 94)⟩,⟨Z1960,(R Z5479 u22 22),Z1960,Z1960⟩,⟨(R u113 Z2726 113),Z6336,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3641,(R (R Z7331 u16 16) u64 64),(R u1 Z200 1)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z4935 u76 76),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2087,Z5763,Z2087,Z2087⟩,⟨(R Z2864 u64 64),Z6542,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3848,Z7448,(R (R Z485 u14 14) u26 26)⟩,⟨(R u93 (R u87 Z1600 87) 93),(R Z5198 u84 84),(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨(R u45 Z2299 45),Z5864,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z6739 u94 94),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R Z906 u22 22),Z4234,(R Z7658 u94 94),(R Z906 u22 22)⟩,⟨Z1782,(R (R Z5323 u22 22) u84 84),Z1782,Z1782⟩,⟨(R u49 Z2524 49),Z6102,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3238,(R Z6852 u94 94),Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3496,Z7149,(R u1 Z41 1)⟩,⟨(R u87 Z1186 87),Z4592,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z1990 u110 110),(R Z5498 u22 22),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2771,Z6392,Z2771,Z2771⟩⟩,⟨⟨(R u78 Z282 78),Z3707,(R Z7356 u16 16),(R u78 Z282 78)⟩,⟨Z1386,(R (R Z4958 u22 22) u76 76),Z1386,Z1386⟩,⟨Z2172,Z5784,Z2172,Z2172⟩,⟨Z2880,(R Z6592 u94 94),Z2880,Z2880⟩⟩,⟨⟨(R u107 Z558 107),Z3884,(R Z7487 u64 64),(R u107 Z558 107)⟩,⟨Z1617,(R Z5218 u22 22),Z1617,Z1617⟩,⟨(R u45 Z2332 45),Z5989,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3094 124),(R Z6771 u16 16),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z986 u84 84),(R Z4284 u84 84),(R Z7681 u64 64),(R Z986 u84 84)⟩,⟨Z1841,(R Z5377 u84 84),Z1841,Z1841⟩,⟨(R u113 Z2556 113),(R Z6166 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3294,Z6875,Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z88,Z3547,Z7232,Z88⟩,⟨(R u8 Z1218 8),Z4648,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2043,Z5673,Z2043,Z2043⟩,⟨Z2790,Z6432,Z2790,Z2790⟩⟩,⟨⟨(R u87 Z343 87),Z3763,(R (R Z7376 u16 16) u64 64),(R u87 Z343 87)⟩,⟨Z1412,(R Z5014 u76 76),Z1412,Z1412⟩,⟨(R u43 Z2222 43),Z5806,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2928 113),Z6664,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),(R Z4083 u76 76),(R Z7556 u64 64),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨Z1670,Z5275,Z1670,Z1670⟩,⟨(R (R Z2459 u16 16) u64 64),Z6024,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u109 Z3137 109),Z6794,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z1005,(R Z4336 u22 22),(R Z7762 u64 64),Z1005⟩,⟨Z1873,(R Z5402 u84 84),Z1873,Z1873⟩,⟨(R u113 Z2614 113),(R Z6234 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3319,(R Z6922 u16 16),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3602,(R (R Z7306 u16 16) u64 64),(R u8 Z146 8)⟩,⟨(R u90 Z1284 90),Z4704,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2061,Z5697,Z2061,Z2061⟩,⟨(R u87 Z2831 87),Z6470,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3817,(R (R Z7394 u16 16) u64 64),(R (R u8 Z375 8) u16 16)⟩,⟨(R (R u93 (R Z1515 u77 77) 93) u94 94),(R Z5035 u76 76),(R (R u93 (R Z1515 u77 77) 93) u94 94),(R (R u93 (R Z1515 u77 77) 93) u94 94)⟩,⟨(R u107 Z2239 107),Z5830,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z2984 124),(R Z6708 u64 64),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u78 Z807 78),(R Z4190 u84 84),(R Z7622 u64 64),(R u78 Z807 78)⟩,⟨Z1749,Z5298,Z1749,Z1749⟩,⟨(R u49 Z2505 49),(R Z6066 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3184 u64 64),Z6825,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u87 Z1072 87),(R Z4366 u22 22),(R (R Z7795 u64 64) u94 94),(R u87 Z1072 87)⟩,⟨Z1890,(R Z5450 u22 22),Z1890,Z1890⟩,⟨Z2666,(R Z6284 u16 16),Z2666,Z2666⟩,⟨Z3378,Z7010,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3437,(R Z7081 u64 64),(R u65 Z26 65)⟩,⟨(R Z1147 u94 94),Z4558,Z7838,(R Z1147 u94 94)⟩,⟨Z1966,(R Z5483 u22 22),Z1966,Z1966⟩,⟨Z2737,Z6350,Z2737,Z2737⟩⟩,⟨⟨(R u65 Z221 65),Z3654,(R Z7335 u16 16),(R u65 Z221 65)⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R Z4942 u76 76) u84 84),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R Z2097 u72 72),Z5768,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2868,Z6558,Z2868,Z2868⟩⟩,⟨⟨(R u78 Z503 78),Z3866,Z7462,(R u78 Z503 78)⟩,⟨Z1604,(R Z5202 u84 84),Z1604,Z1604⟩,⟨(R u45 Z2308 45),Z5956,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3044 107),(R Z6748 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u90 Z927 90),Z4246,(R Z7666 u64 64),(R u90 Z927 90)⟩,⟨(R u43 Z1793 43),(R Z5354 u84 84),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2528 49),Z6118,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3244,Z6858,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3503,Z7159,(R u1 Z45 1)⟩,⟨(R u87 Z1190 87),Z4608,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z1995 u110 110),(R Z5504 u22 22),(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨Z2776,Z6402,Z2776,Z2776⟩⟩,⟨⟨(R u78 Z293 78),Z3713,(R (R Z7361 u16 16) u64 64),(R u78 Z293 78)⟩,⟨Z1393,(R (R Z4962 u22 22) u76 76),Z1393,Z1393⟩,⟨Z2178,Z5790,Z2178,Z2178⟩,⟨Z2884,Z6616,Z2884,Z2884⟩⟩,⟨⟨(R Z587 u16 16),Z3958,Z7506,(R Z587 u16 16)⟩,⟨Z1627,Z5250,Z1627,Z1627⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5994 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u124 Z3098 124),(R Z6775 u16 16),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z993,(R Z4298 u84 84),(R Z7687 u64 64),Z993⟩,⟨Z1851,(R Z5383 u84 84),Z1851,Z1851⟩,⟨Z2575,Z6186,Z2575,Z2575⟩,⟨Z3298,(R Z6883 u64 64),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3557,Z7272,(R u1 Z104 1)⟩,⟨(R (R Z1223 u22 22) u23 23),Z4668,(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2048,Z5679,Z2048,Z2048⟩,⟨Z2801,Z6440,Z2801,Z2801⟩⟩,⟨⟨(R Z348 u72 72),Z3771,(R (R Z7382 u16 16) u64 64),(R Z348 u72 72)⟩,⟨Z1421,(R Z5020 u76 76),Z1421,Z1421⟩,⟨(R u107 Z2226 107),Z5812,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2952,Z6674,Z2952,Z2952⟩⟩,⟨⟨(R Z747 u16 16),(R Z4090 u76 76),(R Z7563 u64 64),(R Z747 u16 16)⟩,⟨(R Z1674 u94 94),Z5281,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨Z2481,(R Z6028 u64 64),Z2481,Z2481⟩,⟨(R u109 Z3145 109),Z6802,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1009,(R Z4348 u22 22),(R Z7776 u94 94),Z1009⟩,⟨Z1877,(R Z5407 u84 84),Z1877,Z1877⟩,⟨Z2628,(R Z6242 u16 16),Z2628,Z2628⟩,⟨Z3323,Z6940,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3613,(R Z7310 u16 16),(R u8 Z159 8)⟩,⟨(R u93 Z1293 93),Z4720,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u8 Z2065 8),Z5703,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2840,Z6478,Z2840,Z2840⟩⟩,⟨⟨Z406,Z3825,Z7401,Z406⟩,⟨(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),(R Z5041 u76 76),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29)⟩,⟨(R u43 Z2243 43),Z5841,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 (R u90 Z2988 90) 124),Z6717,(R u124 (R u90 Z2988 90) 124),(R u124 (R u90 Z2988 90) 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4195 u22 22),(R Z7642 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1768,Z5303,Z1768,Z1768⟩,⟨(R u113 Z2510 113),Z6074,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3195,Z6833,Z3195,Z3195⟩⟩,⟨⟨(R u93 (R u87 Z1083 87) 93),Z4476,Z7805,(R u93 (R u87 Z1083 87) 93)⟩,⟨Z1913,(R Z5465 u22 22),Z1913,Z1913⟩,⟨Z2681,Z6296,Z2681,Z2681⟩,⟨Z3392,Z7023,Z3392,Z3392⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39525 ok39525)
