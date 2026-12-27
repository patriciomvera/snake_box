import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s28421 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309867) (lf 57349) (lf 57349)) (node (lf 999903581552427150) (lf 7822320290746845429784) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 17114325179) (lf 8707745985290935238668) (lf 17114325179) (lf 17114325179)) (lf 6510321749)) (node (node (lf 79791760533807327459983364) (lf 3260771) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101716705222793) (lf 94569274638376) (lf 101716705222793) (lf 101716705222793)) (node (lf 57729796874309) (lf 96768163708966) (lf 57729796874309) (lf 57729796874309)) (lf 15906676933)) (node (node (lf 17043571204107) (lf 10603487262) (lf 17043571204107) (lf 17043571204107)) (node (lf 16040386703) (lf 123159127523406) (lf 16040386703) (lf 16040386703)) (node (lf 8707854107422429315212) (lf 17181474884) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17114718439)) (node (node (lf 117108257235091) (lf 864770297587531792) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228325415) (lf 7010501413119470108680) (lf 4228325415) (lf 4228325415)) (node (lf 9003002018649834406084) (lf 8707664940288851722288) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 141304358772929))) (node (node (node (lf 1335443) (lf 3473729) (lf 1335443) (lf 1335443)) (node (lf 95119098552453) (lf 900812289282998300) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197728433) (lf 130851414065166) (lf 141300197728433) (lf 141300197728433)) (lf 2089183)) (node (node (lf 92919001391241) (lf 3473785) (lf 92919001391241) (lf 92919001391241)) (node (lf 12550758539) (lf 139649252048936) (lf 12550758539) (lf 12550758539)) (node (lf 128106595131529) (lf 127554758180906) (lf 128106595131529) (lf 128106595131529)) (lf 15503777959)) (node (node (lf 113810124955787) (lf 13087637548) (lf 113810124955787) (lf 113810124955787)) (node (lf 11215908654132547092496) (lf 14161412144) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 44535523156041) (lf 8560036937906308562980) (lf 44535523156041) (lf 44535523156041)) (lf 1990771)) (node (node (lf 10268893319) (lf 94567664025616) (lf 10268893319) (lf 10268893319)) (node (lf 12953526441) (lf 1153051256106614792) (lf 12953526441) (lf 12953526441)) (node (lf 2023635) (lf 8707718983484380266544) (lf 2023635) (lf 2023635)) (lf 3482023))) (node (node (node (lf 11074084997) (lf 3391821) (lf 11074084997) (lf 11074084997)) (node (lf 22542605918217) (lf 14227767324) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734412161093) (lf 134150351650836) (lf 46734412161093) (lf 46734412161093)) (lf 106994141370981130044981282)) (node (node (lf 13624254603) (lf 878304191582781456) (lf 13624254603) (lf 13624254603)) (node (lf 130303739125925) (lf 105565599039546) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980235) (lf 101167015591986) (lf 13758980235) (lf 13758980235)) (lf 7315742763)) (node (node (lf 10035389090457605734408) (lf 13423370312) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12550824083) (lf 2097247) (lf 12550824083) (lf 12550824083)) (node (lf 6510223433) (lf 8707691955289546227748) (lf 6510223433) (lf 6510223433)) (lf 139654554599654)) (node (node (lf 972861642219094152) (lf 837753097467166744) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015911211163) (lf 114358605185036) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973286937) (lf 8707908139066776682552) (lf 5973286937) (lf 5973286937)) (lf 3277077))) (node (node (node (lf 11208302727) (lf 3473751) (lf 11208302727) (lf 11208302727)) (node (lf 57727649128457) (lf 9371720695450234617886) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412670170696942895236) (lf 1153049057888632852) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 8929278100447367282850)) (node (node (lf 42334217707533) (lf 107212987154460) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879669903) (lf 116561118134336) (lf 11879669903) (lf 11879669903)) (node (lf 130306155323595) (lf 13154877508) (lf 130306155323595) (lf 130306155323595)) (lf 7315497005)) (node (node (lf 10134659219) (lf 15033720928) (lf 10134659219) (lf 10134659219)) (node (lf 16443220153) (lf 8781289765007005958152) (lf 16443220153) (lf 16443220153)) (node (lf 1008921229322190992) (lf 8781695105466144456742) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1144052310303654074)) (node (node (lf 1279038238836817932) (lf 92369177608216) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35738356244511) (lf 6789194529629104635916) (lf 35738356244511) (lf 35738356244511)) (node (lf 679963) (lf 1153049061109858372) (lf 679963) (lf 679963)) (lf 3440927)))) (node (node (node (node (lf 1106053) (lf 3227955) (lf 1106053) (lf 1106053)) (node (lf 352291) (lf 112160387203096) (lf 352291) (lf 352291)) (node (lf 35738356228145) (lf 1153051256375050252) (lf 35738356228145) (lf 35738356228145)) (lf 6241820701)) (node (node (lf 84122371432583) (lf 3408241) (lf 84122371432583) (lf 84122371432583)) (node (lf 8560118009301034123428) (lf 9371783751342576058408) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 99135754527527676485877828) (lf 107763280150566) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 15369543845)) (node (node (lf 43432789794823) (lf 900827139132686376) (lf 43432789794823) (lf 43432789794823)) (node (lf 1071953479747289230) (lf 139652204838996) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 100949364644900102929465414) (lf 17181573200) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7449976913)) (node (node (lf 14295441557) (lf 6346391609265000529936) (lf 14295441557) (lf 14295441557)) (node (lf 1396146674166186006) (lf 8560036922513145774088) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 9003002017000365523092) (lf 8560118009296671146032) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 141304291655872))) (node (node (node (lf 872488965) (lf 3178821) (lf 872488965) (lf 872488965)) (node (lf 15369347237) (lf 1144008871808172060) (lf 15369347237) (lf 15369347237)) (node (lf 1153027620231151800) (lf 90169885884436) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 12986944728738600517712)) (node (node (lf 6198790635083801870468) (lf 3219847) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26941055131685) (lf 105564659515436) (lf 26941055131685) (lf 26941055131685)) (node (lf 7969930299079227113608) (lf 17181261866) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 860233)) (node (node (lf 13892837519) (lf 12482723875) (lf 13892837519) (lf 13892837519)) (node (lf 12953460905) (lf 1540179) (lf 12953460905) (lf 12953460905)) (node (lf 53331750412361) (lf 846770199440212004) (lf 53331750412361) (lf 53331750412361)) (lf 16577880243)) (node (node (lf 1253401) (lf 7527136352371890192400) (lf 1253401) (lf 1253401)) (node (lf 105565532782744) (lf 6051198665889813790732) (lf 105565532782744) (lf 105565532782744)) (node (lf 1630359) (lf 1153049059767681072) (lf 1630359) (lf 1630359)) (lf 3211529))) (node (node (node (lf 13221601413) (lf 3359055) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128487) (lf 6862945487022662680606) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926681115941660810297348) (lf 7231862348601457147924) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1876163)) (node (node (lf 11476885643) (lf 13087408144) (lf 11476885643) (lf 11476885643)) (node (lf 103915728511117) (lf 7822347331036307374138) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928820162635) (lf 129754318340146) (lf 59928820162635) (lf 59928820162635)) (lf 15906726091)) (node (node (lf 114908697059465) (lf 13691543628) (lf 114908697059465) (lf 114908697059465)) (node (lf 12685090995) (lf 122608164306980) (lf 12685090995) (lf 12685090995)) (node (lf 114912858317001) (lf 1062952877159186468) (lf 114912858317001) (lf 114912858317001)) (lf 206715971371064)) (node (node (lf 972878684850651272) (lf 6346391613663047041048) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 7010609527555859234970) (lf 134149814779916) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14564368537) (lf 1044949475376562256) (lf 14564368537) (lf 14564368537)) (lf 3424537))) (node (node (node (lf 13355835527) (lf 3391835) (lf 13355835527) (lf 13355835527)) (node (lf 92919941079177) (lf 7822284265248361283614) (lf 92919941079177) (lf 92919941079177)) (node (lf 6912811079) (lf 97867541135396) (lf 6912811079) (lf 6912811079)) (lf 7047258181)) (node (node (lf 112711552835723) (lf 107214866432028) (lf 112711552835723) (lf 112711552835723)) (node (lf 16040468647) (lf 113263120072776) (lf 16040468647) (lf 16040468647)) (node (lf 130306155323589) (lf 15973449838) (lf 130306155323589) (lf 130306155323589)) (lf 130307833233580)) (node (node (lf 12013756563) (lf 17046986878) (lf 12013756563) (lf 12013756563)) (node (lf 12684927125) (lf 93467615510536) (lf 12684927125) (lf 12684927125)) (node (lf 942163) (lf 7010555475006696325162) (lf 942163) (lf 942163)) (lf 1720444884026638398)) (node (node (lf 10478164980977407000588) (lf 7822194189957278826520) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 69823350956063) (lf 8707655913298387664908) (lf 69823350956063) (lf 69823350956063)) (node (lf 104576584825608356753915930) (lf 1153051260938453072) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3178789)))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 1597573) (lf 1597573)) (node (lf 1400995) (lf 9371900836136794882072) (lf 1400995) (lf 1400995)) (node (lf 1441187619047669808) (lf 91268994875406) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 14832804045)) (node (node (lf 110511187370119) (lf 3178869) (lf 110511187370119) (lf 110511187370119)) (node (lf 1400875) (lf 109962437656616) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485861384) (lf 130853024677926) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 7449927719)) (node (node (lf 113809185431691) (lf 1008898686447255592) (lf 113809185431691) (lf 113809185431691)) (node (lf 3288703017) (lf 116011094343692) (lf 3288703017) (lf 3288703017)) (node (lf 100949364644899552838074382) (lf 17181769832) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 7315726417)) (node (node (lf 1677910035) (lf 9371657637358869921808) (lf 1677910035) (lf 1677910035)) (node (lf 4362543129) (lf 8560081958509419560968) (lf 4362543129) (lf 4362543129)) (node (lf 679959) (lf 936852088397889584) (lf 679959) (lf 679959)) (lf 3195139))) (node (node (node (lf 1409392645) (lf 3342661) (lf 1409392645) (lf 1409392645)) (node (lf 10847144904496058220550) (lf 954873077803057180) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1597507) (lf 97866467393556) (lf 1597507) (lf 1597507)) (lf 141302345474257)) (node (node (lf 7379454317793767399558) (lf 3408255) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 59926403964965) (lf 112161729380396) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262142083443753096) (lf 104465416306736) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 128108608430249)) (node (node (lf 26939175854093) (lf 1144016568389754938) (lf 26939175854093) (lf 26939175854093)) (node (lf 97318390276241) (lf 13959323728) (lf 97318390276241) (lf 97318390276241)) (node (lf 53331750412305) (lf 6789194542823244169252) (lf 53331750412305) (lf 53331750412305)) (lf 7852679253)) (node (node (lf 10330573011789929414664) (lf 109960827043856) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11585104751532957843482) (lf 91268860657676) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6510288981) (lf 140750106329144) (lf 6510288981) (lf 6510288981)) (lf 3211535))) (node (node (node (lf 7231862348606289805445) (lf 3375445) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31339370061861) (lf 92369580261406) (lf 31339370061861) (lf 31339370061861)) (node (lf 112713432342661) (lf 846770198366470164) (lf 112713432342661) (lf 112713432342661)) (lf 1892547)) (node (node (lf 15944059559947) (lf 900827138058944536) (lf 15944059559947) (lf 15944059559947)) (node (lf 130304812884109) (lf 9371900854828492554298) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928820162629) (lf 104465953177656) (lf 59928820162629) (lf 59928820162629)) (lf 16040943787)) (node (node (lf 114910844559497) (lf 13825064995) (lf 114910844559497) (lf 114910844559497)) (node (lf 12685041829) (lf 950373882396278832) (lf 12685041829) (lf 12685041829)) (node (lf 114912858284177) (lf 846770199574429734) (lf 114912858284177) (lf 114912858284177)) (lf 8523833459)) (node (node (lf 3959660571) (lf 7822131139562495524888) (lf 3959660571) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 846766899294666764) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 761939) (lf 140753327587436) (lf 761939) (lf 761939)) (lf 3375389))) (node (node (node (lf 1122313) (lf 3408225) (lf 1122313) (lf 1122313)) (node (lf 128104984289447) (lf 112160789856286) (lf 128104984289447) (lf 128104984289447)) (node (lf 6912794631) (lf 107763145932836) (lf 6912794631) (lf 6912794631)) (lf 7852564549)) (node (node (lf 112711552835717) (lf 123158389325852) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819194023) (lf 123158724870216) (lf 12819194023) (lf 12819194023)) (node (lf 130306155323533) (lf 127556100358206) (lf 130306155323533) (lf 130306155323533)) (lf 130307430383788)) (node (node (lf 46730922074131) (lf 6346364587667236257808) (lf 46730922074131) (lf 46730922074131)) (node (lf 846777896962130068) (lf 114358336749576) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 1990867) (lf 8707691958588081111082) (lf 1990867) (lf 1990867)) (lf 141304358953199)) (node (node (lf 10551960982613777399830) (lf 7527109335172172431384) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523341855) (lf 7010591487311040937996) (lf 8523341855) (lf 8523341855)) (lf 1826971) (lf 3326245)))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 837756396002066460) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197744825) (lf 12617629710) (lf 141300197744825) (lf 141300197744825)) (lf 1040479)) (node (node (lf 110510650499205) (lf 3375481) (lf 110510650499205) (lf 110510650499205)) (node (lf 12550774955) (lf 8265096200508301541416) (lf 12550774955) (lf 12550774955)) (node (lf 128107132035269) (lf 101166478721066) (lf 128107132035269) (lf 128107132035269)) (lf 15638257863)) (node (node (lf 10671497359) (lf 954870334929666092) (lf 10671497359) (lf 10671497359)) (node (lf 35737416572945) (lf 14161313828) (lf 35737416572945) (lf 35737416572945)) (node (lf 8781650092566125297806) (lf 17181818990) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1657385143260479568)) (node (node (lf 253975) (lf 92368640737296) (lf 253975) (lf 253975)) (node (lf 466969) (lf 1044938476770623496) (lf 466969) (lf 466969)) (node (lf 1827033) (lf 1098981674983522352) (lf 1827033) (lf 1827033)) (lf 3285391))) (node (node (node (lf 4630683653) (lf 3408201) (lf 4630683653) (lf 4630683653)) (node (lf 1035920284480454790) (lf 13690830876) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1614019) (lf 114359142055956) (lf 1614019) (lf 1614019)) (lf 1153045214564942040)) (node (node (lf 2885804043) (lf 3539327) (lf 2885804043) (lf 2885804043)) (node (lf 59926672416781) (lf 116559775957036) (lf 59926672416781) (lf 59926672416781)) (node (lf 5167996939) (lf 129754184122416) (lf 5167996939) (lf 5167996939)) (lf 1049465172316979368)) (node (node (lf 10035389073414974177288) (lf 12885450816) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1466419) (lf 15839518828) (lf 1466419) (lf 1466419)) (node (lf 44535388905489) (lf 8707655926492527198244) (lf 44535388905489) (lf 44535388905489)) (lf 16443547861)) (node (node (lf 10330573028832560971784) (lf 9371900831738748370960) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 103916399583387) (lf 101164465455116) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510288969) (lf 8707746009480191049784) (lf 6510288969) (lf 6510288969)) (lf 3440913))) (node (node (node (lf 4764803079) (lf 3539285) (lf 4764803079) (lf 4764803079)) (node (lf 57728185999397) (lf 7600833264370896437278) (lf 57728185999397) (lf 57728185999397)) (node (lf 117111747289221) (lf 8560081965106489327636) (lf 117111747289221) (lf 117111747289221)) (lf 1925283)) (node (node (lf 42334217674763) (lf 1008913529116033048) (lf 42334217674763) (lf 42334217674763)) (node (lf 8707709976289488486540) (lf 109964048269376) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344237589254090412032012) (lf 129754720993336) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1941613)) (node (node (lf 936845489248256136) (lf 14228414548) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 16443138213) (lf 140753461166163) (lf 16443138213) (lf 16443138213)) (node (lf 123709085556881) (lf 8560118003799113007142) (lf 123709085556881) (lf 123709085556881)) (lf 17114816755)) (node (node (lf 12550660251) (lf 7084306412609045069848) (lf 12550660251) (lf 12550660251)) (node (lf 12953559213) (lf 6494019602851450667020) (lf 12953559213) (lf 12953559213)) (node (lf 778323) (lf 8707908142365311565886) (lf 778323) (lf 778323)) (lf 3490077))) (node (node (node (lf 40133852274697) (lf 3514795) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318121808009) (lf 116558836432926) (lf 97318121808009) (lf 97318121808009)) (node (lf 13893165191) (lf 130852890460196) (lf 13893165191) (lf 13893165191)) (lf 16443580645)) (node (node (lf 918828891648401546) (lf 1597468) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16040583339) (lf 123158993305676) (lf 16040583339) (lf 16040583339)) (node (lf 130306960629901) (lf 114362363281476) (lf 130306960629901) (lf 130306960629901)) (lf 8523735119)) (node (node (lf 46731190509573) (lf 7822104113566684741648) (lf 46731190509573) (lf 46731190509573)) (node (lf 1098981675118133396) (lf 17180983304) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 102762974726248130400632900) (lf 1044938479052324906) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 9445881521099733975230)) (node (node (lf 105014032031887) (lf 7600923333064909127704) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575583) (lf 1062952875548573708) (lf 12953575583) (lf 12953575583)) (lf 1663131) (lf 3162411))))) (node (node (node (node (node (lf 155653) (lf 3244337) (lf 155653) (lf 155653)) (node (lf 8191210140077751713934) (lf 8265042148516679974936) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200551866527) (lf 8707800028486463782924) (lf 140200551866527) (lf 140200551866527)) (lf 6510321741)) (node (node (lf 79791760605864921497911300) (lf 3309923) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128105521225897) (lf 7379535391378320605224) (lf 128105521225897) (lf 128105521225897)) (node (lf 44535120437257) (lf 97867675353126) (lf 44535120437257) (lf 44535120437257)) (lf 15906676901)) (node (node (lf 17043571204103) (lf 10940039198) (lf 17043571204103) (lf 17043571204103)) (node (lf 16040583311) (lf 139651802185806) (lf 16040583311) (lf 16040583311)) (node (lf 1695823) (lf 127557308317776) (lf 1695823) (lf 1695823)) (lf 17114718415)) (node (node (lf 14295408787) (lf 927820693310242832) (lf 14295408787) (lf 14295408787)) (node (lf 4228276263) (lf 8560027915313891016712) (lf 4228276263) (lf 4228276263)) (node (lf 8117540287063797563540) (lf 846777896827027504) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 17249059040))) (node (node (node (lf 1597587) (lf 3506497) (lf 1597587) (lf 1597587)) (node (lf 11342749829) (lf 1008898681950502940) (lf 11342749829) (lf 11342749829)) (node (lf 141300197695665) (lf 134149948997646) (lf 141300197695665) (lf 141300197695665)) (lf 1826975)) (node (node (lf 110511187435657) (lf 3506553) (lf 110511187435657) (lf 110511187435657)) (node (lf 15772115115) (lf 7527109346167288709164) (lf 15772115115) (lf 15772115115)) (node (lf 128107668971721) (lf 129753781469226) (lf 128107668971721) (lf 128107668971721)) (lf 1908841)) (node (node (lf 13892706443) (lf 900827140340645946) (lf 13892706443) (lf 13892706443)) (node (lf 11879686313) (lf 14966718512) (lf 11879686313) (lf 11879686313)) (node (lf 53331750412365) (lf 6494019616045590200356) (lf 53331750412365) (lf 53331750412365)) (lf 7852679219)) (node (node (lf 10671546515) (lf 9371720687753653223440) (lf 10671546515) (lf 10671546515)) (node (lf 12953526425) (lf 1153052355618258952) (lf 12953526425) (lf 12953526425)) (node (lf 1728663) (lf 8707800048277673082928) (lf 1728663) (lf 1728663)) (lf 3514795))) (node (node (node (lf 13221568645) (lf 3440973) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241189) (lf 1144030862041055260) (lf 57727112241189) (lf 57727112241189)) (node (lf 55530505183301) (lf 6272631656766815633428) (lf 55530505183301) (lf 55530505183301)) (lf 1892581)) (node (node (lf 10403045515) (lf 900827137522073616) (lf 10403045515) (lf 10403045515)) (node (lf 103915460059277) (lf 7822320309438543102010) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893197963) (lf 12617924658) (lf 13893197963) (lf 13893197963)) (lf 7449960491)) (node (node (lf 79724190736521) (lf 1144024269602144328) (lf 79724190736521) (lf 79724190736521)) (node (lf 16308986035) (lf 2097375) (lf 16308986035) (lf 16308986035)) (node (lf 53331750363153) (lf 882808892064038948) (lf 53331750363153) (lf 53331750363153)) (lf 7852597305)) (node (node (lf 972878684850667668) (lf 864774695634042904) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 138001528610987) (lf 127552744914956) (lf 138001528610987) (lf 138001528610987)) (node (lf 729113) (lf 1153049060304551992) (lf 729113) (lf 729113)) (lf 3293461))) (node (node (node (lf 13355786375) (lf 3490135) (lf 13355786375) (lf 13355786375)) (node (lf 57728185999369) (lf 7822257243650597011486) (lf 57728185999369) (lf 57728185999369)) (node (lf 8412670172895966150788) (lf 91270471270436) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1876069)) (node (node (lf 42334217805837) (lf 92369915805724) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040468651) (lf 123158187999296) (lf 16040468651) (lf 16040468651)) (node (lf 114912724082829) (lf 13960183888) (lf 114912724082829) (lf 114912724082829)) (lf 130307900154029)) (node (node (lf 10403094675) (lf 15033983072) (lf 10403094675) (lf 10403094675)) (node (lf 12416491669) (lf 81372987424776) (lf 12416491669) (lf 12416491669)) (node (lf 1008921229322158224) (lf 6567833617236861780010) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 2089087)) (node (node (lf 10478164980977407000588) (lf 9371702677753190219800) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 69823350956091) (lf 846773496364531724) (lf 69823350956091) (lf 69823350956091)) (node (lf 1007691) (lf 1153051260133146692) (lf 1007691) (lf 1007691)) (lf 3473695)))) (node (node (node (node (lf 1138821) (lf 3277107) (lf 1138821) (lf 1138821)) (node (lf 417827) (lf 113259898847256) (lf 417827) (lf 417827)) (node (lf 1441187619047669808) (lf 81373390077966) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 6241755165)) (node (node (lf 92918464454791) (lf 3457393) (lf 92918464454791) (lf 92918464454791)) (node (lf 8560081976655523119240) (lf 7379562412976084877352) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 99135164195684672269221896) (lf 114360350015526) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 7449944167)) (node (node (lf 9961593089371192508422) (lf 954855490918711336) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1071961176731369614) (lf 139653010145376) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 100948774286038799349235726) (lf 129757942218856) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 7449976881)) (node (node (lf 14295408773) (lf 6862900443329807499280) (lf 14295408773) (lf 14295408773)) (node (lf 1396149973103722518) (lf 6789194527430081380360) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 729159) (lf 8707691961886615994416) (lf 729159) (lf 729159)) (lf 141304291655872))) (node (node (node (lf 1409359877) (lf 3195205) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565637) (lf 954865381221548060) (lf 125905692565637) (lf 125905692565637)) (node (lf 1153027620231151792) (lf 91269397528596) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 1585320401457348696)) (node (node (lf 7379382255801213173892) (lf 3416479) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26941055131661) (lf 7822320301741961707564) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560226109437932765320) (lf 97868346441776) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 860201)) (node (node (lf 7600770206283894702214) (lf 12483584058) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11879653521) (lf 1728700) (lf 11879653521) (lf 11879653521)) (node (lf 5436465225) (lf 7010528450110397169700) (lf 5436465225) (lf 5436465225)) (lf 16846315699)) (node (node (lf 31337759301641) (lf 105562780467216) (lf 31337759301641) (lf 31337759301641)) (node (lf 1531963) (lf 846758103201513484) (lf 1531963) (lf 1531963)) (node (lf 2023575) (lf 1153052358302613552) (lf 2023575) (lf 2023575)) (lf 3227913))) (node (node (node (lf 11074183301) (lf 3440975) (lf 11074183301) (lf 11074183301)) (node (lf 31338833174537) (lf 7379454321087469649950) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681115943859833552900) (lf 8707601874500905631764) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1876131)) (node (node (lf 13624500363) (lf 1144021517400522768) (lf 13624500363) (lf 13624500363)) (node (lf 130304812916909) (lf 113262180548666) (lf 130304812916909) (lf 130304812916909)) (node (lf 59928551710789) (lf 134152364916786) (lf 59928551710789) (lf 59928551710789)) (lf 15906726059)) (node (node (lf 97316510998665) (lf 13691805772) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416606373) (lf 122608164356138) (lf 12416606373) (lf 12416606373)) (node (lf 123709085573325) (lf 1098981674178215972) (lf 123709085573325) (lf 123709085573325)) (lf 206715166064696)) (node (node (lf 1269787) (lf 7379409281792660979736) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029098) (lf 17181016076) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101272265) (lf 1062977068025610344) (lf 15101272265) (lf 15101272265)) (lf 3473689))) (node (node (node (lf 11208417415) (lf 3490139) (lf 11208417415) (lf 11208417415)) (node (lf 128104447402149) (lf 105563719991326) (lf 128104447402149) (lf 128104447402149)) (node (lf 4899528711) (lf 101166076067876) (lf 4899528711) (lf 4899528711)) (lf 7047258149)) (node (node (lf 95117487743109) (lf 112163272884252) (lf 95117487743109) (lf 95117487743109)) (node (lf 12819243151) (lf 8265096218100487585864) (lf 12819243151) (lf 12819243151)) (node (lf 114912724033677) (lf 16376103028) (lf 114912724033677) (lf 114912724033677)) (lf 1067481769849749676)) (node (node (lf 7748434236364146507923) (lf 17047249022) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16443220133) (lf 96766150443016) (lf 16443220133) (lf 16443220133)) (node (lf 679955) (lf 8707655929791062081578) (lf 679955) (lf 679955)) (lf 14093884496544365527102)) (node (node (lf 1279072873654419468) (lf 8264916047727113371672) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 4228341791) (lf 8781442889593360089100) (lf 4228341791) (lf 4228341791)) (node (lf 1810635) (lf 1153055660595642472) (lf 1810635) (lf 1810635)) (lf 3227941)))) (node (node (node (node (lf 1138823) (lf 3506487) (lf 1138823) (lf 1138823)) (node (lf 1466531) (lf 123155503644696) (lf 1466531) (lf 1466531)) (node (lf 175926222979120) (lf 93468018163726) (lf 175926222979120) (lf 175926222979120)) (lf 123160135106764)) (node (node (lf 110512261111943) (lf 3277173) (lf 110512261111943) (lf 110512261111943)) (node (lf 10994736881380184383522) (lf 112161460944936) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 128106595147973) (lf 134151559610406) (lf 128106595147973) (lf 128106595147973)) (lf 6912794663)) (node (node (lf 87420906365063) (lf 11274616867) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737416605713) (lf 122608164110348) (lf 35737416605713) (lf 35737416605713)) (node (lf 131405532717199) (lf 130857722298476) (lf 131405532717199) (lf 131405532717199)) (lf 7315726385)) (node (node (lf 2080579607) (lf 7084306408210998558736) (lf 2080579607) (lf 2080579607)) (node (lf 532537) (lf 1153018270757289992) (lf 532537) (lf 532537)) (node (lf 581655) (lf 1044938479454978096) (lf 581655) (lf 581655)) (lf 3227907))) (node (node (node (lf 2483134469) (lf 3293511) (lf 2483134469) (lf 2483134469)) (node (lf 11342766215) (lf 1008916274136809500) (lf 11342766215) (lf 11342766215)) (node (lf 565315) (lf 101165002326036) (lf 565315) (lf 565315)) (lf 141302345441489)) (node (node (lf 7379454317793767399556) (lf 3441023) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 59926403964941) (lf 9371864818334892130348) (lf 59926403964941) (lf 59926403964941)) (node (lf 1663051) (lf 107763951239216) (lf 1663051) (lf 1663051)) (lf 128108474212521)) (node (node (lf 26939175854089) (lf 1144021520219095098) (lf 26939175854089) (lf 26939175854089)) (node (lf 106114751766673) (lf 13959422032) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436465169) (lf 846773497975144484) (lf 5436465169) (lf 5436465169)) (lf 7852564565)) (node (node (lf 10330573028832560988180) (lf 112159850332176) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 11585104749883086422042) (lf 93467883945996) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 5973385289) (lf 8707718987882426777656) (lf 5973385289) (lf 5973385289)) (lf 3293455))) (node (node (node (lf 1105927) (lf 3391829) (lf 1105927) (lf 1105927)) (node (lf 26940786647049) (lf 6862963501421172195358) (lf 26940786647049) (lf 26940786647049)) (node (lf 125908377215173) (lf 8707628896098669903892) (lf 125908377215173) (lf 125908377215173)) (lf 1892515)) (node (node (lf 42332338626571) (lf 954852741401444376) (lf 42332338626571) (lf 42332338626571)) (node (lf 6936768500368374268044) (lf 123157785346106) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388872717) (lf 107764488110136) (lf 44535388872717) (lf 44535388872717)) (lf 16846250155)) (node (node (lf 792713258540826760) (lf 13825065027) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12685041813) (lf 129756533588076) (lf 12685041813) (lf 12685041813)) (node (lf 123709085573265) (lf 6789194543922755797030) (lf 123709085573265) (lf 123709085573265)) (lf 8523833451)) (node (node (lf 3959676955) (lf 8264852997332330070040) (lf 3959676955) (lf 3959676955)) (node (lf 12953559227) (lf 7231862344203410636812) (lf 12953559227) (lf 12953559227)) (node (lf 761931) (lf 8707746012778725933118) (lf 761931) (lf 761931)) (lf 3391773))) (node (node (node (lf 13745036271623) (lf 3440993) (lf 13745036271623) (lf 13745036271623)) (node (lf 128105521160359) (lf 7822347315643144585246) (lf 128105521160359) (lf 128105521160359)) (node (lf 98531217785703672605851654) (lf 114360215797796) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7852564517)) (node (node (lf 774698310208405636) (lf 286748) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11476983951) (lf 139651399532616) (lf 11476983951) (lf 11476983951)) (node (lf 130306960629957) (lf 129755123646526) (lf 130306960629957) (lf 130306960629957)) (lf 1957999)) (node (node (lf 46731190509587) (lf 7379382255796850196496) (lf 46731190509587) (lf 46731190509587)) (node (lf 1098981675520901284) (lf 127552476479496) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 1728659) (lf 1153022671085568042) (lf 1728659) (lf 1728659)) (lf 141304358953151)) (node (node (lf 10551960982613777399822) (lf 8264979098121896673304) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575611) (lf 7674674273965792755724) (lf 12953575611) (lf 12953575611)) (lf 2056403) (lf 3162407)))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 1204363) (lf 1204363)) (node (lf 10773348921001831055364) (lf 864777994168942620) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 141300197744817) (lf 104463134605326) (lf 141300197744817) (lf 141300197744817)) (lf 778271)) (node (node (lf 92919001325701) (lf 3408249) (lf 92919001325701) (lf 92919001325701)) (node (lf 11611234443) (lf 116559507521576) (lf 11611234443) (lf 11611234443)) (node (lf 114912455598217) (lf 12617859114) (lf 114912455598217) (lf 114912455598217)) (lf 15638257831)) (node (node (lf 113810124972175) (lf 11543085091) (lf 113810124972175) (lf 113810124972175)) (node (lf 4362477609) (lf 14966620196) (lf 4362477609) (lf 4362477609)) (node (lf 8781650092566125265038) (lf 17181868148) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1657385143260282928)) (node (node (lf 188423) (lf 9371702673355143708688) (lf 188423) (lf 188423)) (node (lf 4362543145) (lf 1062952875280138248) (lf 4362543145) (lf 4362543145)) (node (lf 1777863) (lf 7231979457584931782704) (lf 1777863) (lf 1777863)) (lf 3293443))) (node (node (node (lf 4630814725) (lf 3424585) (lf 4630814725) (lf 4630814725)) (node (lf 1384489) (lf 954876376337989660) (lf 1384489) (lf 1384489)) (node (lf 1630403) (lf 127553281785876) (lf 1630403) (lf 1630403)) (lf 1153045214564942032)) (node (node (lf 9597722763) (lf 107212584542232) (lf 9597722763) (lf 9597722763)) (node (lf 59926403915789) (lf 9371900847131911159852) (lf 59926403915789) (lf 59926403915789)) (node (lf 7181295691) (lf 130853695766576) (lf 7181295691) (lf 7181295691)) (lf 1049465172316979368)) (node (node (lf 82209907429028706310520840) (lf 13087801408) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 3959840787) (lf 16376291444) (lf 3959840787) (lf 3959840787)) (node (lf 6510223437) (lf 8707664933691781955620) (lf 6510223437) (lf 6510223437)) (lf 134706416615636)) (node (node (lf 84122774184073) (lf 123154966773776) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015911276715) (lf 12617613324) (lf 105015911276715) (lf 105015911276715)) (node (lf 794713) (lf 1153029269094957112) (lf 794713) (lf 794713)) (lf 3457297))) (node (node (node (lf 2617368583) (lf 3359063) (lf 2617368583) (lf 2617368583)) (node (lf 57727112224777) (lf 7822194193255813709854) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670172896167502018) (lf 8707655917696434176020) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1990851)) (node (node (lf 15944059559941) (lf 10939990040) (lf 15944059559941) (lf 15944059559941)) (node (lf 8707709974640019669132) (lf 9371846814931498893376) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827885064449117683724) (lf 134152767569976) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 7315742797)) (node (node (lf 936845489248239752) (lf 14228676692) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 16443138197) (lf 76974940848136) (lf 16443138197) (lf 16443138197)) (node (lf 123709085524113) (lf 8707691956389057855526) (lf 123709085524113) (lf 123709085524113)) (lf 17114816747)) (node (node (lf 12550627475) (lf 7379454317788934766616) (lf 12550627475) (lf 12550627475)) (node (lf 105565801365676) (lf 6789167508031340363788) (lf 105565801365676) (lf 105565801365676)) (node (lf 778315) (lf 8560226106682844512324) (lf 778315) (lf 778315)) (lf 3522845))) (node (node (node (lf 40134926016521) (lf 3539297) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104984289445) (lf 9371900839435329765406) (lf 128104984289445) (lf 128104984289445)) (node (lf 8486430125394151096454) (lf 134151425392676) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15638241477)) (node (node (lf 918828891447050372) (lf 756694358199435294) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16040419471) (lf 139651667968076) (lf 16040419471) (lf 16040419471)) (node (lf 8707854109071898132676) (lf 127556503011396) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 140203773485263)) (node (node (lf 10182981044251920580612) (lf 8264825971336519286800) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1098981675520786580) (lf 6125057697579801018376) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 102762089264516544363790356) (lf 1062952877561839658) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 9445881521099197104318)) (node (node (lf 999886538786652302) (lf 7822284261949826400280) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114341567) (lf 1098981672567603212) (lf 17114341567) (lf 17114341567)) (lf 2056347) (lf 3195179))))) (node (node (node (node (node (lf 155655) (lf 3162419) (lf 155655) (lf 155655)) (node (lf 303139) (lf 109961363914776) (lf 303139) (lf 303139)) (node (lf 17114325151) (lf 8781587004781436207116) (lf 17114325151) (lf 17114325151)) (lf 6510321693)) (node (node (lf 79791760605869320014209030) (lf 3285391) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 128104984289417) (lf 7822257249148155150376) (lf 128104984289417) (lf 128104984289417)) (node (lf 57729259970569) (lf 101166210285606) (lf 57729259970569) (lf 57729259970569)) (lf 16443547845)) (node (node (lf 43432789811215) (lf 10603749406) (lf 43432789811215) (lf 43432789811215)) (node (lf 855780697633505422) (lf 123159530176596) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 61028331806735) (lf 129756331606096) (lf 61028331806735) (lf 61028331806735)) (lf 1144045712696983758)) (node (node (lf 10268876933) (lf 9663905808) (lf 10268876933) (lf 10268876933)) (node (lf 4228276247) (lf 6494001586253917896712) (lf 4228276247) (lf 4228276247)) (node (lf 9003002018649834406036) (lf 7010591507102250238000) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17249059008))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369314469) (lf 11274616860) (lf 15369314469) (lf 15369314469)) (node (lf 869299194305118384) (lf 1153011674090078222) (lf 869299194305118384) (lf 869299194305118384)) (lf 1843297)) (node (node (lf 110512261177481) (lf 3539321) (lf 110512261177481) (lf 110512261177481)) (node (lf 8633913990596238000266) (lf 7822257251347178405932) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107132035209) (lf 130853293113386) (lf 128107132035209) (lf 128107132035209)) (lf 860263)) (node (node (lf 10671480967) (lf 954865386523361338) (lf 10671480967) (lf 10671480967)) (node (lf 12953460909) (lf 14161428530) (lf 12953460909) (lf 12953460909)) (node (lf 5436465229) (lf 6567806592340562624548) (lf 5436465229) (lf 5436465229)) (lf 16577896691)) (node (node (lf 10671546503) (lf 102264245534736) (lf 10671546503) (lf 10671546503)) (node (lf 12416524441) (lf 78074720927756) (lf 12416524441) (lf 12416524441)) (node (lf 1826967) (lf 1153035865627951152) (lf 1826967) (lf 1826967)) (lf 3547567))) (node (node (node (lf 10000375941) (lf 3457357) (lf 10000375941) (lf 10000375941)) (node (lf 31339370061863) (lf 15033171996) (lf 31339370061863) (lf 31339370061863)) (node (lf 42336097181701) (lf 6493992585651732906004) (lf 42336097181701) (lf 42336097181701)) (lf 1925349)) (node (node (lf 11476787339) (lf 918841536031588368) (lf 11476787339) (lf 11476787339)) (node (lf 130303739125901) (lf 109963645616186) (lf 130303739125901) (lf 130303739125901)) (node (lf 8634004080183119200394) (lf 114361155321906) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16040960235)) (node (node (lf 97316511015053) (lf 954875284275494988) (lf 97316511015053) (lf 97316511015053)) (node (lf 16308920467) (lf 828752496960143396) (lf 16308920467) (lf 16308920467)) (node (lf 5436416017) (lf 936852087592583204) (lf 5436416017) (lf 5436416017)) (lf 206715971502168)) (node (node (lf 7969822186296669536392) (lf 1008889885857382424) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 102816351084699) (lf 129751768203276) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272277) (lf 1044939579771912254) (lf 15101272277) (lf 15101272277)) (lf 3375385))) (node (node (node (lf 10134610055) (lf 3539287) (lf 10134610055) (lf 10134610055)) (node (lf 97318121824421) (lf 102265185058846) (lf 97318121824421) (lf 97318121824421)) (node (lf 1630279) (lf 93469494558756) (lf 1630279) (lf 1630279)) (lf 7315726437)) (node (node (lf 95117487743115) (lf 107213658325020) (lf 95117487743115) (lf 95117487743115)) (node (lf 12819243175) (lf 139650862661696) (lf 12819243175) (lf 12819243175)) (node (lf 130305886871749) (lf 15570796648) (lf 130305886871749) (lf 130305886871749)) (lf 130307497500845)) (node (node (lf 12013707411) (lf 1144037463741677664) (lf 12013707411) (lf 12013707411)) (node (lf 16443187365) (lf 90169080578056) (lf 16443187365) (lf 16443187365)) (node (lf 1008921229187940496) (lf 6789194546121779052586) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 1720444884832075870)) (node (node (lf 1279072873654468628) (lf 6862963498122637312024) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 4362592287) (lf 7010555458514021908492) (lf 4362592287) (lf 4362592287)) (node (lf 614427) (lf 8707908152260916215888) (lf 614427) (lf 614427)) (lf 3490079)))) (node (node (node (node (lf 1204357) (lf 3309875) (lf 1204357) (lf 1204357)) (node (lf 1351843) (lf 8265096191712208519192) (lf 1351843) (lf 1351843)) (node (lf 175926223028280) (lf 1153002877996924942) (lf 175926223028280) (lf 175926223028280)) (lf 15101305045)) (node (node (lf 110510650499207) (lf 3482023) (lf 110510650499207) (lf 110510650499207)) (node (lf 8560118009301034123400) (lf 105564391079976) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 99135754527523827993837576) (lf 127554489745446) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 7047274567)) (node (node (lf 87420906365067) (lf 954855485616971816) (lf 87420906365067) (lf 87420906365067)) (node (lf 1071961176731336846) (lf 9395920908) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 100949364644900102929465358) (lf 130857453863016) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7449944145)) (node (node (lf 954846693886673028) (lf 7600770206279531741200) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1515577) (lf 846773496096096264) (lf 1515577) (lf 1515577)) (node (lf 729111) (lf 1153022671488221232) (lf 729111) (lf 729111)) (lf 17248813248))) (node (node (node (lf 2483101701) (lf 3260741) (lf 2483101701) (lf 2483101701)) (node (lf 8412490009117514285188) (lf 12482723868) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1153027620231119024) (lf 93468420816916) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1585320401457348688)) (node (node (lf 7379454313395251101828) (lf 3359103) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59926672416811) (lf 109962706092076) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262138234951729288) (lf 101166881374256) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7047028777)) (node (node (lf 1187857) (lf 13087752250) (lf 1187857) (lf 1187857)) (node (lf 12953460881) (lf 1827004) (lf 12953460881) (lf 12953460881)) (node (lf 44535523123217) (lf 8707628904894762926116) (lf 44535523123217) (lf 44535523123217)) (lf 9224480056519836713138)) (node (node (lf 31337759285257) (lf 9371810759746200797200) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638576115755) (lf 7231790286609372577804) (lf 34638576115755) (lf 34638576115755)) (node (lf 9076798002143725928598) (lf 1044938479991849016) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3293449))) (node (node (node (lf 13221666949) (lf 3457359) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999399) (lf 7822176178857304195102) (lf 57728185999399) (lf 57728185999399)) (node (lf 117111747322053) (lf 6494019607249497178132) (lf 117111747322053) (lf 117111747322053)) (lf 1925351)) (node (node (lf 7453250302387237781643) (lf 107212584484888) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915460010125) (lf 8265096210403906191418) (lf 103915460010125) (lf 103915460010125)) (node (lf 42336231399437) (lf 17181327410) (lf 42336231399437) (lf 42336231399437)) (lf 16846282987)) (node (node (lf 114908697043081) (lf 1144026468625399884) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416606357) (lf 116011094638640) (lf 12416606357) (lf 12416606357)) (node (lf 114912858316945) (lf 8707718976887310499876) (lf 114912858316945) (lf 114912858316945)) (lf 1693417238545760312)) (node (node (lf 2080612379) (lf 7526983234382605828120) (lf 2080612379) (lf 2080612379)) (node (lf 9224227824150620029082) (lf 6272631652368769122316) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101272217) (lf 140753059151976) (lf 15101272217) (lf 15101272217)) (lf 3490073))) (node (node (node (lf 13356032135) (lf 3318163) (lf 13356032135) (lf 13356032135)) (node (lf 101716705222823) (lf 7822320294045380313118) (lf 101716705222823) (lf 101716705222823)) (node (lf 6912860231) (lf 12617809956) (lf 6912860231) (lf 6912860231)) (lf 7315693637)) (node (node (lf 112709673787525) (lf 116561319460892) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040583345) (lf 116561655005256) (lf 16040583345) (lf 16040583345)) (node (lf 130306960662733) (lf 2097340) (lf 130306960662733) (lf 130306960662733)) (lf 130307833036972)) (node (node (lf 1220629) (lf 5829855753602429288464) (lf 1220629) (lf 1220629)) (node (lf 16443220117) (lf 101164197019656) (lf 16443220117) (lf 16443220117)) (node (lf 1745107) (lf 1153018273038991402) (lf 1745107) (lf 1745107)) (lf 141304358985975)) (node (node (lf 1302559) (lf 94568200896536) (lf 1302559) (lf 1302559)) (node (lf 8523341883) (lf 1153018271025725452) (lf 8523341883) (lf 8523341883)) (lf 2056413) (lf 3260709)))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 9371954879332323426328) (lf 1351717) (lf 1351717)) (node (lf 106115691421873) (lf 96766553096206) (lf 106115691421873) (lf 106115691421873)) (lf 794719)) (node (node (lf 84122371432581) (lf 3309941) (lf 84122371432581) (lf 84122371432581)) (node (lf 10994736873683535806474) (lf 7822347321140702724136) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 110514274869385) (lf 96768432144426) (lf 110514274869385) (lf 110514274869385)) (lf 16040927463)) (node (node (lf 9731956871) (lf 11275624488) (lf 9731956871) (lf 9731956871)) (node (lf 4362477613) (lf 14161182740) (lf 4362477613) (lf 4362477613)) (node (lf 8781650092566125297862) (lf 134156257230956) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7315529777)) (node (node (lf 1677910023) (lf 7379454313390888255504) (lf 1677910023) (lf 1677910023)) (node (lf 3825541145) (lf 846777894142672904) (lf 3825541145) (lf 3825541145)) (node (lf 12617996333166321254422) (lf 1062952877964492848) (lf 12617996333166321254422) (lf 12617996333166321254422)) (lf 3252619))) (node (node (node (lf 4630618117) (lf 3342663) (lf 4630618117) (lf 4630618117)) (node (lf 15503532199) (lf 13422362652) (lf 15503532199) (lf 15503532199)) (node (lf 581699) (lf 12617678868) (lf 581699) (lf 581699)) (lf 9445746397716005191888)) (node (node (lf 1138699) (lf 3473791) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 7822347323339725979692) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302231115) (lf 114361021104176) (lf 5302231115) (lf 5302231115)) (lf 128108541542600)) (node (node (lf 44531361898505) (lf 12885426211) (lf 44531361898505) (lf 44531361898505)) (node (lf 106114751733905) (lf 15570108499) (lf 106114751733905) (lf 106114751733905)) (node (lf 53331750395977) (lf 7010555471708161441828) (lf 53331750395977) (lf 53331750395977)) (lf 1675403390463279188)) (node (node (lf 84628054252196339615170568) (lf 113259361976336) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 138001528627387) (lf 96766418878476) (lf 138001528627387) (lf 138001528627387)) (node (lf 729173) (lf 1153025970560024632) (lf 729173) (lf 729173)) (lf 3375377))) (node (node (node (lf 1006706695) (lf 3424597) (lf 1006706695) (lf 1006706695)) (node (lf 57727649128485) (lf 7379472335485979164702) (lf 57727649128485) (lf 57727649128485)) (node (lf 117111478853765) (lf 6789194534027151147028) (lf 117111478853765) (lf 117111478853765)) (lf 1990891)) (node (node (lf 24740957888523) (lf 954870333587488792) (lf 24740957888523) (lf 24740957888523)) (node (lf 8707709976289488486564) (lf 139650460008506) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928551661581) (lf 114361557975096) (lf 59928551661581) (lf 59928551661581)) (lf 15772246187)) (node (node (lf 936828446616682632) (lf 13826023502) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16443220147) (lf 129757338894444) (lf 16443220147) (lf 16443220147)) (node (lf 123709085556937) (lf 846773498109362214) (lf 123709085556937) (lf 123709085556937)) (lf 8523833403)) (node (node (lf 10671579283) (lf 86871619387416) (lf 10671579283) (lf 10671579283)) (node (lf 106115557187757) (lf 8707601870102859120652) (lf 106115557187757) (lf 106115557187757)) (node (lf 1007709) (lf 8560226103384309628990) (lf 1007709) (lf 1007709)) (lf 3440925))) (node (node (node (lf 13745036271621) (lf 3473761) (lf 13745036271621) (lf 13745036271621)) (node (lf 128104447402121) (lf 113260301500446) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893181639) (lf 127554355527716) (lf 13893181639) (lf 13893181639)) (lf 6778560549)) (node (node (lf 918813498284261508) (lf 1335324) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040419495) (lf 113263388508236) (lf 16040419495) (lf 16040419495)) (node (lf 121509793800333) (lf 134153170223166) (lf 121509793800333) (lf 121509793800333)) (lf 7449960527)) (node (node (lf 15944596496389) (lf 7526956208386795044880) (lf 15944596496389) (lf 15944596496389)) (node (lf 1098981675520901268) (lf 129751499767816) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1744981) (lf 882808892466692138) (lf 1744981) (lf 1744981)) (lf 141304358887615)) (node (node (lf 10551960982613777367054) (lf 102264782405656) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115691405471) (lf 8707691942095406694412) (lf 106115691405471) (lf 106115691405471)) (lf 1728667) (lf 3211559)))) (node (node (node (node (lf 1335435) (lf 3408193) (lf 1335435) (lf 1335435)) (node (lf 10773348923200854310916) (lf 954849988058529820) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115557171377) (lf 114358739402766) (lf 106115557171377) (lf 106115557171377)) (lf 1843423)) (node (node (lf 110511187370117) (lf 3424633) (lf 110511187370117) (lf 110511187370117)) (node (lf 15772000427) (lf 9371900844932887904296) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906181) (lf 107763548586026) (lf 128107668906181) (lf 128107668906181)) (lf 16040911015)) (node (node (lf 13892722831) (lf 11544059948) (lf 13892722831) (lf 13892722831)) (node (lf 3288670225) (lf 14161362986) (lf 3288670225) (lf 3288670225)) (node (lf 8781650092016033906830) (lf 6494001601647080685604) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1657385142991847472)) (node (node (lf 10268893331) (lf 7527046280379342618640) (lf 10268893331) (lf 10268893331)) (node (lf 4362543129) (lf 7231979435594699227144) (lf 4362543129) (lf 4362543129)) (node (lf 2023641) (lf 7674701315354766327856) (lf 2023641) (lf 2023641)) (lf 3318163))) (node (node (node (lf 9463472261) (lf 3457353) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663461) (lf 1008919572671741980) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663171) (lf 129752305074196) (lf 1663171) (lf 1663171)) (lf 1153045214564909264)) (node (node (lf 10403029131) (lf 734170311808974864) (lf 10403029131) (lf 10403029131)) (node (lf 103915728511147) (lf 123156845821996) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893214411) (lf 134152230699056) (lf 13893214411) (lf 13893214411)) (lf 128108541313192)) (node (node (lf 10035389090457605750796) (lf 918844288233209928) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 7718002739) (lf 16376389748) (lf 7718002739) (lf 7718002739)) (node (lf 53331750395921) (lf 7010591500505180471332) (lf 53331750395921) (lf 53331750395921)) (lf 17114783987)) (node (node (lf 101715094446217) (lf 139647641436176) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015911276699) (lf 104463000387596) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510288921) (lf 8560226100085774745656) (lf 6510288921) (lf 6510288921)) (lf 3490065))) (node (node (node (lf 9597689991) (lf 3408215) (lf 9597689991) (lf 9597689991)) (node (lf 31339370061833) (lf 8264916051025648255006) (lf 31339370061833) (lf 31339370061833)) (node (lf 7822338331541218279556) (lf 8707691946493453205524) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1990819)) (node (node (lf 24740957921293) (lf 13087473688) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707709976289488437388) (lf 112163071557696) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114947084) (lf 17181376568) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7315742765)) (node (node (lf 1204243) (lf 1144030866671910996) (lf 1204243) (lf 1204243)) (node (lf 12685090981) (lf 7010393326728413020168) (lf 12685090981) (lf 12685090981)) (node (lf 1008921229322191048) (lf 8560226090190170095654) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 17114816699)) (node (node (lf 12550627467) (lf 7822176175558769311768) (lf 12550627467) (lf 12550627467)) (node (lf 1564735) (lf 846770197829599244) (lf 1564735) (lf 1564735)) (node (lf 680011) (lf 8707800059272789360708) (lf 680011) (lf 680011)) (lf 3359007))) (node (node (node (lf 40134926082057) (lf 3195235) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168319113) (lf 123155906297886) (lf 101716168319113) (lf 101716168319113)) (node (lf 1646665) (lf 17181212708) (lf 1646665) (lf 1646665)) (lf 15638241445)) (node (node (lf 918828891648401540) (lf 878304192522305566) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12819161231) (lf 116562057658446) (lf 12819161231) (lf 12819161231)) (node (lf 8117504253868195217548) (lf 129755526299716) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 17114718443)) (node (node (lf 10182981046450943836164) (lf 83572547584016) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4228325427) (lf 6493992579054663139336) (lf 4228325427) (lf 4228325427)) (node (lf 102762974726248130400632852) (lf 1098981674580869162) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9445881518900173848766)) (node (node (lf 999903581552459926) (lf 105563317338136) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140200686117023) (lf 8707718963693170966540) (lf 140200686117023) (lf 140200686117023)) (lf 9224371956932425629850) (lf 3244331))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195187) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319523) (lf 8265060162915189489688) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 1153035863212032012) (lf 1581121) (lf 1581121)) (lf 6241820749)) (node (node (lf 79791760605869320014209028) (lf 3375473) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 6789194545579406164104) (lf 102265856147496) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 57729796874249) (lf 12617826342) (lf 57729796874249) (lf 57729796874249)) (lf 16443547813)) (node (node (lf 43432789794827) (lf 13087522846) (lf 43432789794827) (lf 43432789794827)) (node (lf 1071961176731369638) (lf 9371954912317672259668) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 43435743043599) (lf 134154378182736) (lf 43435743043599) (lf 43435743043599)) (lf 7449976937)) (node (node (lf 117108257235077) (lf 6198817656675055681552) (lf 117108257235077) (lf 117108257235077)) (node (lf 1396149973103820822) (lf 6789149491433807593480) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 9002984002601856041108) (lf 7674674293757002055728) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 141304291655872))) (node (node (node (lf 1089541) (lf 3547567) (lf 1089541) (lf 1089541)) (node (lf 11611185285) (lf 11543085084) (lf 11611185285) (lf 11611185285)) (node (lf 9445602264933595545776) (lf 1153018271159943182) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 12986944728738600517712)) (node (node (lf 110512261243017) (lf 3187075) (lf 110512261243017) (lf 110512261243017)) (node (lf 1417261) (lf 102266124582956) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769540) (lf 134151828045866) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 860261)) (node (node (lf 13892706439) (lf 954870335869190202) (lf 13892706439) (lf 13892706439)) (node (lf 11879686289) (lf 12348710968) (lf 11879686289) (lf 11879686289)) (node (lf 44535523155985) (lf 6789167521225479897124) (lf 44535523155985) (lf 44535523155985)) (lf 16443662515)) (node (node (lf 711652314142883974) (lf 9371783738148436525072) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 106115288604825) (lf 81373255860236) (lf 106115288604825) (lf 106115288604825)) (node (lf 2023623) (lf 8707908134668730171440) (lf 2023623) (lf 2023623)) (lf 3178761))) (node (node (node (lf 11074117765) (lf 3490125) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663433) (lf 17046683676) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926681079912863791333380) (lf 846766899831537684) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1990885)) (node (node (lf 13624270987) (lf 10939924496) (lf 13624270987) (lf 13624270987)) (node (lf 97318390243469) (lf 112162668904506) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 127555295051826) (lf 1679437) (lf 1679437)) (lf 16846266603)) (node (node (lf 114908697059469) (lf 1008918479804039244) (lf 114908697059469) (lf 114908697059469)) (node (lf 1089973376418857106) (lf 116011094540324) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6510223377) (lf 1044938478649671716) (lf 6510223377) (lf 6510223377)) (lf 206715971502136)) (node (node (lf 972878684850667656) (lf 10200776728) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 138001260109995) (lf 130851279847436) (lf 138001260109995) (lf 138001260109995)) (node (lf 14564368585) (lf 140750240579646) (lf 14564368585) (lf 14564368585)) (lf 3408153))) (node (node (node (lf 11208351879) (lf 3359067) (lf 11208351879) (lf 11208351879)) (node (lf 101716168335525) (lf 9371783745845017919518) (lf 101716168335525) (lf 101716168335525)) (node (lf 5302198343) (lf 96768029491236) (lf 5302198343) (lf 5302198343)) (lf 7852597349)) (node (node (lf 112709673787531) (lf 107213926793244) (lf 112709673787531) (lf 112709673787531)) (node (lf 11879637135) (lf 112163608428616) (lf 11879637135) (lf 11879637135)) (node (lf 130305886871693) (lf 15839232108) (lf 130305886871693) (lf 130305886871693)) (lf 130307833233612)) (node (node (lf 12013723795) (lf 17046683683) (lf 12013723795) (lf 12013723795)) (node (lf 16443187349) (lf 91268592222216) (lf 16443187349) (lf 16443187349)) (node (lf 696403) (lf 846773498377797674) (lf 696403) (lf 696403)) (lf 1720444884831944766)) (node (node (lf 1279072873654468620) (lf 7527046284777389129752) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 8523358271) (lf 7674638245168773726220) (lf 8523358271) (lf 8523358271)) (node (lf 1007643) (lf 1153049061915164752) (lf 1007643) (lf 1007643)) (lf 3522847)))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 116558433779736) (lf 1368227) (lf 1368227)) (node (lf 175926223028272) (lf 90169483231246) (lf 175926223028272) (lf 175926223028272)) (lf 15101305037)) (node (node (lf 92919001325703) (lf 3506545) (lf 92919001325703) (lf 92919001325703)) (node (lf 8560118009301034107016) (lf 7822320299542938452008) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 99135754527527676485877768) (lf 129753513033766) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 7047274535)) (node (node (lf 9731956875) (lf 954870334661230632) (lf 9731956875) (lf 9731956875)) (node (lf 1450033) (lf 14161117196) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929432590) (lf 134155988795496) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 7449944113)) (node (node (lf 1237015) (lf 86871082516496) (lf 1237015) (lf 1237015)) (node (lf 4362543145) (lf 7010555456314998652936) (lf 4362543145) (lf 4362543145)) (node (lf 680007) (lf 882808892869345328) (lf 680007) (lf 680007)) (lf 3162371))) (node (node (node (lf 4630585349) (lf 3293509) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 12885426204) (lf 1368103) (lf 1368103)) (node (lf 1153027620096901296) (lf 96766955749396) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 1585320401457315920)) (node (node (lf 7379454317793297612932) (lf 3383707) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 24741897609229) (lf 7600977387255553949740) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262142083443769480) (lf 12617908272) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7047028777)) (node (node (lf 9346855575561) (lf 1144016570873266234) (lf 9346855575561) (lf 9346855575561)) (node (lf 106114751766697) (lf 14161576004) (lf 106114751766697) (lf 106114751766697)) (node (lf 6510223439) (lf 6567833613938326896676) (lf 6510223439) (lf 6510223439)) (lf 2007157)) (node (node (lf 10330428896601853558792) (lf 7822320286348798918672) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11585104751532957909018) (lf 90169349013516) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1777753) (lf 1062952878501363768) (lf 1777753) (lf 1777753)) (lf 3326217))) (node (node (node (lf 13221798021) (lf 3539279) (lf 13221798021) (lf 13221798021)) (node (lf 57727112241161) (lf 8264898036627138740254) (lf 57727112241161) (lf 57727112241161)) (node (lf 125907840344261) (lf 6789167512429386874900) (lf 125907840344261) (lf 125907840344261)) (lf 1990887)) (node (node (lf 1155085) (lf 878304192119652376) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 116560715481146) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551710733) (lf 12617973816) (lf 59928551710733) (lf 59928551710733)) (lf 16040943819)) (node (node (lf 114910844559501) (lf 1008919579315667022) (lf 114910844559501) (lf 114910844559501)) (node (lf 16443187379) (lf 122608164405296) (lf 16443187379) (lf 16443187379)) (node (lf 123709085573321) (lf 8560226089090658467876) (lf 123709085573321) (lf 123709085573321)) (lf 2056315)) (node (node (lf 1946378251) (lf 7600770210677578252312) (lf 1946378251) (lf 1946378251)) (node (lf 9224227824150619963546) (lf 6493992581253686394892) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564270233) (lf 1071986466303623276) (lf 14564270233) (lf 14564270233)) (lf 3522841))) (node (node (node (lf 7305658333200028598407) (lf 3375457) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318121824393) (lf 109961766567966) (lf 97318121824393) (lf 97318121824393)) (node (lf 5302181895) (lf 104464611000356) (lf 5302181895) (lf 5302181895)) (lf 7315693605)) (node (node (lf 112711552868493) (lf 123156241842204) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040468623) (lf 9371900862525073948744) (lf 16040468623) (lf 16040468623)) (node (lf 121510062301325) (lf 114361960628286) (lf 121510062301325) (lf 121510062301325)) (lf 1067481769849749676)) (node (node (lf 15944596496403) (lf 6198790635077291409424) (lf 15944596496403) (lf 15944596496403)) (node (lf 16443023509) (lf 12617580552) (lf 16443023509) (lf 16443023509)) (node (lf 1728707) (lf 8707664936990316838954) (lf 1728707) (lf 1728707)) (lf 141304358985919)) (node (node (lf 10551960965571011592206) (lf 9371720692151699734552) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 69823216705567) (lf 846777894411108364) (lf 69823216705567) (lf 69823216705567)) (lf 1810587) (lf 3309861)))) (node (node (node (node (lf 1335431) (lf 3391803) (lf 1335431) (lf 1335431)) (node (lf 10773096719422698307588) (lf 139648178307096) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 141300197744829) (lf 101164599672846) (lf 141300197744829) (lf 141300197744829)) (lf 778319)) (node (node (lf 92918464454789) (lf 3252619) (lf 92918464454789) (lf 92918464454789)) (node (lf 10994736881380117200906) (lf 113260972589096) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 128107132035271) (lf 97867943788586) (lf 128107132035271) (lf 128107132035271)) (lf 16577798375)) (node (node (lf 113809185431687) (lf 13087604776) (lf 113809185431687) (lf 113809185431687)) (node (lf 3288702993) (lf 14966489108) (lf 3288702993) (lf 3288702993)) (node (lf 8191291231262545068174) (lf 17181802604) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 7047094321)) (node (node (lf 204823) (lf 7822176171160722800656) (lf 204823) (lf 204823)) (node (lf 466985) (lf 8560117987306438590472) (lf 466985) (lf 466985)) (node (lf 1777875) (lf 1071960077219250224) (lf 1777875) (lf 1777875)) (lf 3260675))) (node (node (node (lf 2483200005) (lf 3375433) (lf 2483200005) (lf 2483200005)) (node (lf 15503515783) (lf 954875276826345500) (lf 15503515783) (lf 15503515783)) (node (lf 614467) (lf 107762072190996) (lf 614467) (lf 614467)) (lf 1013431976714764496)) (node (node (lf 2885787659) (lf 3506559) (lf 2885787659) (lf 2885787659)) (node (lf 59926672416805) (lf 113261241024556) (lf 59926672416805) (lf 59926672416805)) (node (lf 7181279307) (lf 127555160834096) (lf 7181279307) (lf 7181279307)) (lf 128108541542568)) (node (node (lf 26939175837705) (lf 12886237248) (lf 26939175837705) (lf 26939175837705)) (node (lf 864788446778294416) (lf 15839420524) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 5436448841) (lf 8560081973902582349860) (lf 5436448841) (lf 5436448841)) (lf 16443662549)) (node (node (lf 10330573028832560988168) (lf 116557896908816) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 138001394393267) (lf 97865930522636) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973385241) (lf 8560172056890246201400) (lf 5973385241) (lf 5973385241)) (lf 3408145))) (node (node (node (lf 2617319431) (lf 3473749) (lf 2617319431) (lf 2617319431)) (node (lf 31338833158153) (lf 7527046288075924013086) (lf 31338833158153) (lf 31338833158153)) (node (lf 125908377247941) (lf 846773496901402644) (lf 125908377247941) (lf 125908377247941)) (lf 1925315)) (node (node (lf 42333143932939) (lf 1008895936929988632) (lf 42333143932939) (lf 42333143932939)) (node (lf 8707655931444491223180) (lf 7600959383852160712768) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947140) (lf 127555697705016) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 9224444023324234301610)) (node (node (lf 936845489248256140) (lf 1008922877850550356) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12013838485) (lf 1044939574134595646) (lf 12013838485) (lf 12013838485)) (node (lf 114912724066449) (lf 8560081975002093977638) (lf 114912724066449) (lf 114912724066449)) (lf 8255266875)) (node (node (lf 10671579275) (lf 9371657641756916432920) (lf 10671579275) (lf 10671579275)) (node (lf 12685107373) (lf 1153011673955860492) (lf 12685107373) (lf 12685107373)) (node (lf 761883) (lf 8707800055974254477374) (lf 761883) (lf 761883)) (lf 3473693))) (node (node (node (lf 22541666230281) (lf 3490145) (lf 22541666230281) (lf 22541666230281)) (node (lf 101716705222821) (lf 8265096195010743402526) (lf 101716705222821) (lf 101716705222821)) (node (lf 13490512007) (lf 129753378816036) (lf 13490512007) (lf 13490512007)) (lf 15906709733)) (node (node (lf 7527046280383705464964) (lf 548892) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819193999) (lf 116561923440716) (lf 12819193999) (lf 12819193999)) (node (lf 130305886822541) (lf 17181425726) (lf 130305886822541) (lf 130305886822541)) (lf 7449927759)) (node (node (lf 46731190542357) (lf 7600743184681767469072) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098979476094877844) (lf 134149546344456) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 64327135043605) (lf 936852087995236394) (lf 64327135043605) (lf 64327135043605)) (lf 9445881521099734106334)) (node (node (lf 86441664369572064459407374) (lf 9371783742546483036184) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140200686117051) (lf 882808890453426188) (lf 140200686117051) (lf 140200686117051)) (lf 2056395) (lf 3309863)))) (node (node (node (node (lf 1597579) (lf 3440961) (lf 1597579) (lf 1597579)) (node (lf 11611218085) (lf 10603446300) (lf 11611218085) (lf 11611218085)) (node (lf 141300197728441) (lf 129751902421006) (lf 141300197728441) (lf 141300197728441)) (lf 1827023)) (node (node (lf 110512261111941) (lf 3449251) (lf 110512261111941) (lf 110512261111941)) (node (lf 102815948431499) (lf 123156577386536) (lf 102815948431499) (lf 102815948431499)) (node (lf 119310502109321) (lf 114360618450986) (lf 119310502109321) (lf 119310502109321)) (lf 16577781927)) (node (node (lf 10671480971) (lf 11543273516) (lf 10671480971) (lf 10671480971)) (node (lf 4362477585) (lf 14966669354) (lf 4362477585) (lf 4362477585)) (node (lf 1712209) (lf 6789149506826970382372) (lf 1712209) (lf 1712209)) (lf 1657384043480219696)) (node (node (lf 10671562903) (lf 7600833256674315042832) (lf 10671562903) (lf 10671562903)) (node (lf 3825541145) (lf 8560226073697495678984) (lf 3825541145) (lf 3825541145)) (node (lf 1777815) (lf 8560145030894435418160) (lf 1777815) (lf 1777815)) (lf 3326211))) (node (node (node (lf 10000343173) (lf 3539273) (lf 10000343173) (lf 10000343173)) (node (lf 31338833174565) (lf 13825064988) (lf 31338833174565) (lf 31338833174565)) (node (lf 1613893) (lf 130851816718356) (lf 1613893) (lf 1613893)) (lf 942147)) (node (node (lf 11476770955) (lf 837759150552727568) (lf 11476770955) (lf 11476770955)) (node (lf 95119232770189) (lf 139649520484396) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772262603) (lf 17181311024) (lf 15772262603) (lf 15772262603)) (lf 128108407095464)) (node (node (lf 10035389090457605750792) (lf 1008916280780783688) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11289920815357025861650) (lf 2097235) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 5436448785) (lf 8560118002699601379364) (lf 5436448785) (lf 5436448785)) (lf 17114783975)) (node (node (lf 828746454143238280) (lf 711652306021744664) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 138001528610995) (lf 107761535320076) (lf 138001528610995) (lf 138001528610995)) (node (lf 729161) (lf 8707800052675719594040) (lf 729161) (lf 729161)) (lf 3522833))) (node (node (node (lf 10134560903) (lf 3424599) (lf 10134560903) (lf 10134560903)) (node (lf 57728186064937) (lf 94568603549726) (lf 57728186064937) (lf 57728186064937)) (node (lf 8412634141899923931268) (lf 8560226080294565445652) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1597603)) (node (node (lf 42333143965709) (lf 1144021517937393688) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879669927) (lf 113262583201856) (lf 11879669927) (lf 11879669927)) (node (lf 100344827939109294114897932) (lf 12752224318) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7315693645)) (node (node (lf 3422724115) (lf 15033172003) (lf 3422724115) (lf 3422724115)) (node (lf 12685090965) (lf 78074452492296) (lf 12685090965) (lf 12685090965)) (node (lf 941365585509941392) (lf 8707908129171172032550) (lf 941365585509941392) (lf 941365585509941392)) (lf 16846250171)) (node (node (lf 837756402512576650) (lf 8264898033328603856920) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4362592315) (lf 8707628891700623392780) (lf 4362592315) (lf 4362592315)) (node (lf 1007699) (lf 8707908145663846449220) (lf 1007699) (lf 1007699)) (lf 3408159))) (node (node (node (lf 79790579942186610048679940) (lf 3228003) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104447385737) (lf 139648580960286) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259986953) (lf 93469628776486) (lf 57729259986953) (lf 57729259986953)) (lf 16443613413)) (node (node (lf 1171471) (lf 1008913529518686238) (lf 1171471) (lf 1171471)) (node (lf 16040583335) (lf 9371900865823608832078) (lf 16040583335) (lf 16040583335)) (node (lf 8707854109071898132620) (lf 134153572876356) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 140203773452495)) (node (node (lf 10268876947) (lf 837748699420655632) (lf 10268876947) (lf 10268876947)) (node (lf 3825623079) (lf 846766899026231304) (lf 3825623079) (lf 3825623079)) (node (lf 134704470204565) (lf 8707718980185845383210) (lf 134704470204565) (lf 134704470204565)) (lf 9408965512754617893054)) (node (node (lf 999903581552459918) (lf 9371810764144247308312) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819325087) (lf 8560172032700990390284) (lf 12819325087) (lf 12819325087)) (lf 1810525) (lf 3260715))))))
set_option maxRecDepth 524288 in
private def p28421 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3daa714c60b01be1f2471481e29ebf3d7c3a44f718316060c0124f6f8d52123a7b6c0df03c53dae0d98e8d0e910f2e1e581f09ed317b42f783cc9ecf07c474f84109ecb3a742074f6382da07927b0c0a31c613d7e717889a8113025404480249ebb0fec21248179156205a407c8af101d3d6e37e8f549eb30fac1fd8cf69eaf3b0c44c485b915e216c2ca4f558e7a1cfc3304ef587ca3a867508ef49d8f3b1c2084ebf8bce3afa7a9c72f0e91209641388249ea322d4426c88d10993d3e03c81b69e9b207c7a54f498c2a3d227a5c31f08253d2679d887710f2208c1c9840c9e8f05dc0d94f4581f23d0e06f8bca9e83037c5e24f3f874606fa79ec3931d453cee2dd86050c553ca630c8f289da718543aa83ed1da53ce61ef840519bd3cde18f8cac9e6b0f7c2064f338c461d742018f310b561e343bc4eeb87260f9c30c85bb0c0a3baa798c623080638022c2c1890b093cbe2df8f2d8d521d2a313c5b90a82189a795c69b0d713ca61f687669e4b188c7924f278b72150c3144f2587ea3802791c8af115a3b02790c6051d7939fe2b68e7e9e3f3af40c9887b03e21f9e41387e69e3b183c2ac86369023227c4084f1b8c0a16f475e8f1983663c5e4398f15913e1f22767c8af1d9d3c4e3aa8f0e8fbb206c41188af10f21f7443b81f10bae18aa788cea103e13c3e1f38ebb9d763b0274ece9d11593c3640d840a9e17188c1ff8e009e13188c783c3ff1d313c1631083fd03fa17ec3bc4ed59daa1f72781c75b0eb21982780c01b01f51cb62b887590e593bfe45787dd1c053bf6310875d08061dfa77dc11b0a2d3be62b686110b093bde2b685848b0311342c04ef583323ada779c6770dd13bc606781e69ddf15b42c04eed90f221da775cec90c553ba60cb81b29dcf07440f24ee583ca3b8e75387c69dc307340c98e9b03e102ce70581b2816302c400480b29dbf1f74457881b081d3b7634a86770d713b6e37e87010cc13b6630a8dfb10de22bc3ee8df89daf18647694ed5915e21ba767c6191d9d3b4e3158ed190de22bc767c8ad0ecd3b360eb810d03f53ac62db85671d613b2e6fd8ec9881a3b1e43b887910453b164378ec3915e22b2760c61907ce1d9a75fc61907e21d9a75ec5bd0c553aee45688af1036103275cc475095d3ade30d83e103a607c275ac8711bf53ace248885390a620e6455883890ab227c42a4eb18afa06cc757c85311561f1a756c4010ef13aae3ea81e48eef1a543bb47e590f21f92754ce2503c93a9e45587d29d4b21dc43c88a29d470f947018ea1881a3a7e3ee8e9d915e206a74dc1e50fba22bc3e84e99833e3802726c61d1c993a5e0eb81fc843300ec10c4e958c2211342c14e93873a170c0db4e918986385a350c6a10d3e16b2036c20f0d4201b2747c04501f53a364518e8b90f21f32744c0bf01e5124e33d84929d0f084405f82c305493a1610283ad0562396a739c14501e503f636580bf058a0a92064c0c90bf903e607c800b01f91ca610987291ce608e2741c6770d3609c435b4e818d8602e414a4e7f8c1a1612417c86d105d39f63f987e89cf703ec73cc4e709f217f273bc477004939d62198577089139ce00a83469ce319dc35b449389261ae2737c6790d6d01b603682389cdb1b143744e6b83ba076c0124e6987e60f22733c8af11311e3e3c780069ccb076c1e647918f22001a731c6830dd1118e21c84f708c5201621986710aee112a272c4f309ca17f23e7c8a710091e963d287ce912b1cd40be879d8f3a2252730c809112e1ff2034c0690b59397e21c84629cbb01b42d64893910a224a3ccc15f105a1e643e0839902f51fe63fc88a710511fce45387f29cb71b041494e598dce1b2636386c90bf91fee45487fa90171e6440547c38872013c344845e8f3b1e743e14e57914e1fe272ac6cb0dd5394e3fa88079152201a728c20d009e1a2411647eb912e1faa727c66f006e087243fc6d501960a923cac79510fe1902726c60d0b8a18da378c2d10ddb1bb432286f09c97082402d82309c9322bc3ee4e478cf61ad26f2c5370d523792722c0570d1e08c2721c28d050e19f435a4e41819617f271fc7270cf21cea71ec74b1c771044525c89d113e207a3d1c6a90d56292a3d0c8a111461e843d1883d0f9a123c2c981b49c73228471bc88d10791afe30e85cb0ab618da35ec6bf0c861af271ac61d0ada17142d64dc1849208f45c1449d8c3a152c25e85168927127424985ac8d9f1b3c38b87151b811b3e6c487111b1512c60eb8024895712c42cd84aa8d9b1b3c36685fc9c67173c0e24e318b9e071a717c8ab10a538b6304857b03c638ae42a8e29913e1f52713c60503c618a4712c7d3115621c2711c4b509b13886261851c9c3f2ebc13b8bb49c3b187c23a84bd0a92145a70dc29906460c2a70cc61d0a9e11d428d4e1788ea18742a785169c2b1d743bd4e138c1a29e2708c61d0aaa183c31a4e0f85f60f3a706cb85171609345c84e0b8fba22bc3e243cb8ece07263f28879116d06fe0e4859f037d0ee61dc80c905490f261e585fb079138260d181d50405381e33c86b49c0b0c7c29f80df0279380e30d81cd1bf938060ec81fc9bff170c1cc87489bfb0f946fc4dfb8c2a16c4300862a9bf306640f84df78c2a151c2de862e9beb180c30a853d1be716f43134df1817a03042fe4def840a08626f6c04501e9) (ReplayFast.packedGroup 6 0x5dc7a384411c59401e3cd8866a00b0e647a3447f88fe216a801c67b08bd3fee38385089ff30e647f1c8631fc53f3e05f80fa9f0f1b441524f27836e3c547934f3b9d4a18ba793c8730c5d3c6e2e1862e9dc312d42844e5b8c0a3f3a727cf8f0a113916026845e9c5b3abc2bd44e189c217f2713c6f90a111e463c887a89b8311d425348af872a3fe2455c03f0086160a454c0630b59229e397816d0b0d227e30b8ffa913b185478d47dd8c2a1f7244bc61b1dc11e862e087a0911b159c71648858c2a389a441c3931f0d220630a8f26843319d410c487d8c2a3cea43cc2471b8121b61278e4490d7082472d4869840a393a0f9c61b03e518be30a862e867f082c19f4231840e08c214ac20905290a4e1048292852f082414b44478866111a224c4330891112e219844a843b081410e450b8c2e142a2bec5670af915e62b385788c5b185431647678c321d9a0fbc61b03ed07be30d81ee83eb186c0fa47658c321d923b5c6190ed5144630b85108a1f185c28745098c2e1422286c6170a19086e102821a842f081410b45e990f217a241ac87910691ef643c87bc8fb321e43ec4793912e1e4a3d5c8970f55219645488648f2322a43c8482b915220aa422c88d10891eee44687ba90bb227c42e4863913e2272430c8ab10c121064558840903322bc4314815915e20523cfc8190f3d20c640c883088e721b423947b390da1eca3d6c86d0f591f0644287c08f1f229c3c7464191021902433c8830c81219643e86408bd321ac2f4486390ce17a2430c8690bd11656430859490bf21942ca485d90be165241ac8630b2920ce42e859488e720cc239479f906a11ca003c79f000d1e5e3cb80068f271e4c0034f738eaa074c7b946278c2a189a800c19903e3186c0f84fcf8b7a18a630a86288b03171c30885809e3b067c0fe47698c321da26fec61b1bf91dde31087769d2f187478e4e818b9e3f3a394c6231d2d1a7e34f8728900b00e44024e2184123a0270ac6211c29187e30f8e2088b710e422d4461887211821dcc211077105ae2b9816a845b08341164239841e08e231dc61d0c7518e630e86388c6f187431b46358c3a18d22c4c56d0b11160e2b685828b0f15b42c344c5887a131222ec43908b9117e21c845e8a2f187c28b463d8c3a18f223dc43b08f50a9610882a48a33187c28c45158c3e145228dc61f0a35147630f851c8eff18843bf477b8c421dea1a3c213068d0806311820083f7188c0fd41fd8c4607f20ffc62303fd1de631087788efb18843be4fed8b963fb2396c73d0e5903f610880fc90ff084443f4e118b963842704c6231c113ffe0ce81c09ffb047424e42038c46080a7fdc1ef0bca142a7fcc1971be716f430a81b71e2e37ca7fbcf570e913fd601e80a89fe7155c2544ff1832e0e2a3bbc73f0eed3b363118ecc9fdf01c421f84a89fdb18747f6484790f2211a41cc83910813af60e681e48e331bcc38c4ead8c421d74756485390a6122243bc6151d7a21dc43c88a31ccd3c8630a8f20891b01f4246410d821a044c0124e678b860e7c7334fed8c1e155431b483d8b761aac7e2862b8c2a18aa3e6c5a9095d12362b685c3073e1abc7f5874b0b262284451888d10f220f43e6848d035e10fc0b685829fd7170c1cf807d0d5e3fa67d981b69fcf183c2a584fa9fcb226c3a24fe38b861d2a7f0c61b032607c27efc60902ee3b9a7eec5291f5d3f561cd86ab06363f527edc87710f2208c1cd84129fb3150438e4fd782da3bda7eac413103e227c44e8f9c9d3b3a742054e678d5e1d2a424ce6710913f4e2a684fa9077227c41d4827903e10323edc8270fb53f463048177035e3b8c7734fcf833e028c0e04fcd839a37e27e5c74b1d9e2262404c89710113f2645687c49f8f1854790886f115b22bc4568f298eaa3ca276bc6050eaa07441f78ed70b1a0f2a768c6191da2189a5e0c0df17813e067c088769df7188c23a85511df53f1643b887911463e727dfc6231f7d3dee2dd86050c2a3dea7e1c0cf09b93f0631185ef1f7f10140fe4fbd9f1e20da7ddc0ed00493e2e2dd8ed38c0a3b4a2bdc5670af53e0e7c584128f933e0c3e44eb18c1205dc7584eff87ca3bfc7864f678c363d9a7dcc3e51c793ede753881c9f6b04fc3dcc83b113e1ee27d9cf810f993ec63048f769f5f119c2474f6d8c163db27d6c44109111e6e003886d0f353eae30281cd1e3f186c78f4fa9832606ca7d3c61b1e763bfc4374fa580ee06da6fcc61b07e237e27d1c3970e913e862b3816d0af91f4e43888ab0fa6079a7bdcf7b15013e7e3578f9d872e1d2a7cdc5cf0146056c0ac80bb01f6012402284a90b5207027cccea70f6d3e5e3a5889d1f07227c7c14f95823a385a7c2c74b0df23e144504f938d7a34427c8c61d0b9a18e23dfc8270f7d3e3e4578848837300f407941af837216340d74f078c3a3c1a7c6c5e70baa07927c5c1b31e2a207a2c0c56d0b013e2606f852702793a562b68e949f0f0f9c2064f858e3a222e446888a9d8f18547634f83903e104a74cc4030c423a627c0c87911461d2a7bfc38f081938063118e009e8f16dc7a34e0d9aae098c7064f7d90ee21e441184129d8f3b1c79d4f7b8c5621dc43c88a30b763de61cb86ab0e953dde0bb81e49e23186c78845858ada161274fc3e10326103474f8eb69eeb1d547b9c3ef079718641e54f6b8b86)) (q (ReplayFast.packedGroup 6 0x7fc0d284b0a31b3d543be5149821e04540124f5b812e022c0124867862e32e225bc7791eb61dea239c543229101662ee84b5096e216c433805908e5462e2de862a9dab06640e683f11daa07c28c4c1d903fd461e2cf85a9095946166ff8ea51e4134ae0c9911a8f6320ac3d8411788f2045c28b479f856e34aa342c68509591a36346879ea3070bec10151819e5229ea0d1c1d5034607f2805c1d5201545fe1fa81fea217036c885517d896a14328bdc299079145e62fb877aa03f1be43b45019834a4062713c537096a119c7134ffb8a6e12d47fd901ea2ef04640ff515f8c1e457a8bac1770b6e45ce0e680b29ebf16d47af51718aa618ea8b7c5b50b7e28028b3c78122cd45b61fc916b823208028b3d1670c7216742cf8f04906b20d43a551698b96156c25751678bde17b41fe906707fa1de2891c5c3224545961fc8200a2c7172c2ad863ca08b185c2339044a2c320dc247513587aa44d28afc5590c75457606f860b03cd41e62e19078a2b7170c038902ca2b304a40ff5157888234028aac3fb085541a62339068a2a71d6c3bf51518b3e18e28a5d14b22a645446b3515385520ad45ee5151855e2f8a8a5cd33229634a28a7c2a9056e35ea8a6c2b11b29452e1558bd082c305840d351438b76450a059c19301663f828a4c0791be5451e7ab874aa0d301e483451458baa18aa8a1c5b50b86283224bc4a3092e16b234cc6990d2e16b2181c517060614528a0c84109b9447e88f86289e333c646fa513f94f20fc4584513d888215ea89dc74922733a9431451378bae17541e5513587e644ce14c83cea2630a64169512f865e0b727b5c1971ed544b66ff912b9eae3ca27fbcff71e512e965d28b5f026e3052894c5470c59449e2dd8884a24b16ec85b4ebd8c0a3af23eec3e503321f7420650d9a1b218aa891cf15205944860e881e69eeb064c0e68f74a23f3b3c4374eb59d4e3ad288ec53d01be221288dc177113944660948e1ca22f065c44e41cf839e1e6a705ce0b20fd445600580aaa22705dc30491119dca4012887d005221b382c7e650e9a1d21f42885c0df01a2111c884c831000d441e02380f2a0eb41d46fd510582ee0e6444e5103866a109a880c329115d398e3658e629d5305dc3048ea8a1ff38947904ea99d523c8287ec5eb0c6943ee29e87f0a1f30d0c3304fa5873e3e9286dc72f21b543de75f886ea1eb10f42fe50f3a1c618aa878c07b027d43be1f98426a1db18043144ed59daa37ea875c1c90ed143a6724907ea1cf16ac10150e59bf6438e1f581d310de39248004813902620443f28df9916637e2870c093013e0092358c6b10d6619823cfc79f000d437e1198286a1bb43646fd50db90c637fa86ccea51bfd435e1fd8778a1ab0ca454050d3873e1aac3a650d18e061dfa867c2a3079d433608281ee915f21cc78a886f101e065c0d981b702da01c445750cb8652109a864c009047122be1ba828d067208bc1c447f180ee22ba37fc8310fe11bee37f86fb0cc1048601281d7024207ea863c6a90b7e186425a84670df21424425884d215a22d42ef87648b2316fc2338617039a0414287884b109e42b43f3859103dd43160e681f0a18711ec2d650c183323dca7f2cfe50af142b6431883b10ba1d2c247818f071a42b285fc57d1fcb38bc7f24835906a228a85ec7d11c923e3c841d08303dd3e267c4870b09b942ee0cc81eea1731f9c45250b79c4a18aa85aceed0c5542ce0d080aca16302ec07950af8eba1dfa856c071038d42ae23a8514a1531cbc3a250a78b3a16ac0e050a58b56070a851c4671dc1407630085b10a6a110480e50a1822e009284fc203213b047c0928024a13721cc84cc8630e89425e3578744a12b08cc03750939daa18a2848c0a1037d423e05081c6a11b143c099871ca117166c2d481c4a1131a2472f4e3f86e238fc1bd50878b56071a842c19f038d420e2c9850aa103148c770507f87d6074c800507d8de61dfa83dc061051141e603c902ca0ef169c28e507590e63c54802c197200941ce42688b50ed13ace22086071d6615ea838c6f30ec941be024845ea0db18640cb8835116e1d92835c5091ea21d92834c193020a06c478a889ea0cf16ac0fe506588ce041444f883b091d418e21f816d0b053d4e7a98ef6a0c3137442287d6a0bf179c0f1483f80f2170423386a9091e20fc3d2902ca0bb0174055505b880a41663ae87789f431cbc7d050578df21d9282ac6a30959414e0e581e2a0a3179426c504f808a03ca826ceaf035d412e28490498bc61d92823c2a1079d3afe7248ec31bf33afc6fc50458b2a38dc247504380f217043548e8da05a3a34819504183b2080a81fc03f015540f601e84fca07719e470390398c9e1cea44fc7e11096227a81bd02d1d1a37fa81ac78f0fd13f5e3aa87668d9b1cbc7eb45138d9a144c262503387321d2a818c4750a2d40be26084fca05b065c1cc81b6a057010c22e50298cfe1ba2813c0bb01f53a460888e90a04b04740ac5023832607340f750218c0a18ac0e6886f1c9207ba80fc4410af6135c4228856a03b15ec71788710c51214e303844110a615ea41cc4891072135a80dc39903653dbe2338f6ea033068c01250178bf2147280ac32b02a5404e3c2863ca0231a1422f500f897a14527afcf5f0af940362f2850aa017068c0b550098b121f0c1bd4e2d8c16) (ReplayFast.packedGroup 6 0x36642bb8c569f0b028c931924c9d5b12bc254867b1cbd393e3c68eac9443159c30388608c831aa4510458b8df23e1438e858b1c9e221a043c189252102164058640800302140008086888714dc36f844309ad3ace29b86a91d654a4e37c87691ea245f2948c3a52121187e1bd83710e4e0d1a091c1230c3d4a3e481890700494a360d0809103814a2e05383a5037d4a261ff9188a2a307fc10085ef22a140c608e855120614a1e3aa86f920d54a1618a840aa507172c2a78636a0fb119c25a85670c0e110424488371f1e2064284874f20f94a0610081ff0b3e17bc31b527f8b3618da93ec11d0e06146a3a6cef724721cbc21f874d1c72122293dc5530c6e166c2cf85170bf207ea93cc607227949de329820f0422196438283069a1b18148d346cf8d9e343293ac5c31f4940de2e19036a1a7170c8694f2d8b723cb2746c5c31d193ace2d98eb290a716cc429495d8742257211bc20f046d484e0a89212a29b0aa48a650338b8640ca816c5c3205949ce34a8e70a38b183c8e251ef80be47ba5c2c0bf170945be2e1916e8433081410c5271833e3c9291cc5c524711cb63aa83e30ecd144e1a1872c892b17f4063851288f7018c24a847aa45b48b41bd526f83b207ea936c19f038e3b34044526b8aa2490292bc4390876194432485c724ad49a6196842ea4cf0fcc212526592421b844a552638ca2192435b526181421ae27f3c439087a3f9a92fc5c50c1a3bba92ec43d0876154c08e8516a4b710e421e860f0ab213ea92cc4390876194432485cb0ab6495e25384a9014a1ada92ac33324a70f64217525187f610b2927c557248148fe21c85c90312160a5bdc6a911a121e65bd923f10f234841298b88a49b10e421d85cf0959492e8c38e30a49308548e15247878217f2922d2431ae20adc6b2524385520ac46c55241887210ec05185cf09512f6e5f08bf5055a2f6a91fcb7b172234dc1208d568fa718043e990eca47b09ec910495d843e0cbc147494d929a250c220895ca4770e748d044c38222130c28b4ffb88ce182c2e0844102ee15ec42988511f1e3fea91cc60d0b0548de06e80df14ad48d61eb829904520b4a919c3eb1f5502ce1f58399016542ee08290baa46321bc72490baa1ef43dc3164f1f8baa179c78f512b8b8644ac819522f86f619fc916c3710e4e1cea5a4cb4f16922d2a915c3f301f9437e004801301ed118e024868108c5022e04590dea4530fac4d3486d86ae0f32103c20710d9489e0a58336a44b0534079522384220a9432b802496930aa45a44b5596aa2d3c15b8b48975b011c5d652218cfa487e023822ca43b3df46fd521b8e460cfa90ccb1316920ad45a7427f8cfa09fc904c041045909d613a9208a42f1eb43f752158c9a1baa909c285066d48069008304a4231a7411c520f872a45d211bc651046e0092906c69b0471482e34d86b6a4131a6c903c06104713fa60c98fe8a40b00fc05651d9874210925a1c2130466476432d80248f131e24596469180ae1a423c4c3d90c4218743c48b42a40702e414a52018d3a1c128ffc05b04611a463488230a3fb1b8c33051fb817604aa8fcc68f046147de0e6860503c543b62d890eca3eb1f4c31651f38f56200a8f8c3971b1147be0dd81609bdf00b46f751ed810620c43d7517787f245da8f5c5cd1d2d47a61968424a35f00f40a191aea3cf1b1437351e580be06ec8ef4461894219ec0218460a3c7058c06180249d9316e43174dbf8df241cc7134dbd8c0a3b243154d3b97c634cc15d8d949a1b36fc6c387131b7932ee6898cbb0e2634325c2c2bf008e03ea00ec00f003a03ca5bec6ab151d28863558a2096f72df412a824904c22dea5becb7d04b6090c5c24b7d9a762df26bccd791a8e0aa46c951e18d562a028efc03f015d47766348c830486331a8edc37b23b305941a351c3a3b2470c5ee82b117a1470e15991c2a3b32fe46a482af1af5475e005801b0319475600480150319432e1d090caa2070e8488151d3803e004407d51d18d5224fa8e7c1df0bf9473600b80191ea92eb6341822c806700dc01d8033175924f64a785410a7624f24a7c93f0a56253a8e5c7bf10f5472606f8140a38f0cb421551c58a9618d28e1c2bb1a51424e84981eea38337c48275139875a32a27c0c87f0da20ee42fe4d81a2721d2a6b7c09b011e00926b1c2b1187934ee1278d1c9a5f16ec3558f810c5534966928d2f1b020aa469d4d2f855a0ac46974d259ade358c15b8d24a37f37c48c880f2a37b182c07181e883d718342e2863883c307842eb81ea92eb151c29d8974a377013401251b98b7618aa8dbc3fd021946d6301853b0c5146ce65f841f195d46c602491af817603d28d6c0bf01e93c5e2de854300f218bc78b902ca357012c0278582a3531cbc8c25137833216ec1f89137234f43dc31546cd90c63c543664f3b8b76150479d8f2c9d2b171c2c08e950e5e05b47b551a5840e082c1c45141a28221c28d1c7e3109a1f8430d810508ce21742ee850aa343170c0d946cd8b861b346ff519f840217e42d4851ca33b218c797484990923cba366c6cd0365466e18b8bb49ea717b42f783ce8167170c83f81d30fc202cc431816d1ea5466614c82d4a1d70fc48758fcca32f1d247ab8764a32b158c2b091938b8e3a528c8c0450092160a086c1a30219463e4268594821b0434258c1a30402))) (q (q (ReplayFast.packedGroup 6 0x2aa23a6c3990e99213e42787e703dd1d364138ef115c639342ad8ad90aa62b7c23386a90a3e18342e28add145e182c0e685c3032646743a687d5113e05b40f180ff1f52033c07187cb15520c9c71b815300e23eba98bd3170cee4e2a9c7c32702a511162229006a71b170c1cc8834a02b087c14c83d705a93bc69c681cd03263c844378e4903de21c475386050c4a170c778878d073203fc79088731e2a06a40db8cdd00e240541d4538d904e28ba9c5c64d0dd14e262d48eaca70f1b2c1dc5385a292054a9c1c6590dd14e0636c8bdb05660ae46b2537f8aae113427e537d812e054a9bdc6ed25b13e7e2df8f9ea6f3103c7dbcfb703cd3b3e1c98ece911b037c220888c9ecb3d94396532b948228d42208a38a5472b149958ac69ecf3c4c4fa482787264a8c413416b83b605aa77ac39303a63d9a413cef5104d3a861c98ea0a69b3edc20648278726209a751c09b030a06fa413cea3104d3d9e1f281991ecd1a6634c8e06a68f15647264cf18c164d1a413d34d148e209c51683e5033233c2973c5eb1c2d33c62008cd1074a289418d86ab082233c440d86bd101e3fb41c38a3925ce0ce467993730dc2289a413c3e5104e271a9a6d34526994d1e07181e6904f4d1c413534987ae4d2222bc73908ae16229bbc31f081d4dd62f58f94a6e710049b353718e0649fa9b7c0dd03cd4db618a8412a6d70f949b4ce530fc14d9e1eb917aa357464407a405188aa22ac8c891ab00a13b7e76f81f0a1471484851535590de4d541e553658f0a3e429b1c78522bd023622685c71cee023425453618b7e1aa4233856710694d7e077815a9deb0e4c77a527f8c1e152c93f900ea6bb152c31b535b8ab639329acc5cd0c6d4d5e22b925e8daf12fc15186d6a6ab175c315513b8b7644ea9a9c2830d793d368ce8f4ca6a30e4c20950bd820a12d485e81e6a69f0e4c701919d0fc14d3679e8a44a697149451f531987260f940cc9318a6930a647a95347832e0f9472953458b760e4c3ee4fb98b7e1aa47dc4b7d8d522df2545c6ab0d522a2a2bcc4410af13f9630384410d523f9297bc3a525ed2a0e3558a82a45b087c16e45798b6a181c2bc4ecf83323b3a845c8631bf11a162e780a7074a087c845922d06f638fc342445b9bb61a0422d4fe58b7e3f929a1c5bf0c0e11042bc8743091142a635190a89f5b14dc7d653418dc22f1231ac5cb0a9e18d27e1c2d505a61b647e152a383324a8a6f1c6e11bc538ee71d8748898b1b54262533f8a4e388a41cc46710714cf63549032a6771b844d053398b8a39fa99bc5cb08ea153c254533584520b52999c12b060939de21d8e76a6633ab402484a8a27b181c89e8e2f11363cba997c5c523224bc2996c0e118114cae2208acea653207c20853278f7604fa992c53f01c24c8e37084dca6430c8c554531f8b1e218208bc553022d4c762a98e4ca6370e4c3a45319863e3d9a98bc6770d693c461c981991e2148ee25a8a209d27207c729c39d10c63c5440890331bfe48ec749838707161c8c0af8e52a1a71cbc8694e53867e394c10348078fea201c19f53158d4208e296fc64325bd4c4e328865b0e824a52988c6490ca21ad2987c6990d694c3629b84411bb54c2e3258653041e0834984c6b505112776178828892f3277403d8978a5370c5c94d53079d861da2844c49b09320a3c027c04f21114c163559300a6070fbc6e953018eaa0fbc7e552ff862232e2950ce491d864a8297ec0771fd14bee25286bc8aa3154481252f9814a0a3297bc21f06f5476e8ed8372a5eb0fec3c152f38c8a191c3b05147a28e1d9a049d07b01260a3a8a3c6ab228d4bc62e28e7f202248e222fc49b1156117a977c20d04220b4a26fc6e11a2d136e26d85d309bd4bb610f82d2a5d70a3c143869b1c0d4aee3c083f7257618e2961c78125853a3603b86ab1d194ba6217842507ee1e0a897c21f225d400e24c900293732a7418e89b8a5cb0e8497252e78cee4b7c73852e586521092971c6ed1a2d4b8636586e6a5bf1934373522987e248a296ec05d01514afe3c092bea5b34b6466c52db8c8a195439d42c78d0e0b1c90f52d9987a06b45ba4da78622369a349d2d10d254b5e0c990cca5ab16642fe52d38cfe1a042c452d18c8e195437350a1864a1092088c11121414b3e3978372853f0a7c1e752cd83263dcc58546938cfe1cea042c38707160cfc34980849bf31f846fc52cb8732218c4088dff070e1cbc19c83749c17382c93a52c985320c1a963c3f71c2941ee83d828ea58b257410f907ba0f602aa961c3f708514b061f78fd6a57f0fec2144f19832e3c627b5c3991ed54af608d81fea577167482c52b9a4e621e295bc7030efe17dc95ac5190a3a11d42b25153a3ce454c3734e418c421d7472083cea5670c9421350099dee171c80451018d464402958c6af09214abe04f8223050d4ab6301918aa55722ac0e052a983263dca4cac6a90d56265275cc5cb0a9e3ae2953c31b06262a02952c31b062a2a02951c3e91e22179c75d4ecf87d210447b3881b0bce3b3a950c7670bce3f8294fc3e31d3a1cb294ec5c3073a1d2a7f4c5c31fd14a6e29f80e10dc2137c38f9299908e223a94bc4b508ce4a1a94ac43b0ade16b2852c6e10e35425607280eb00493ffe2e481811ffd05ae1a0819d02d5363e2ce90a480df06840374477822a11dc84a4c579b1e) (ReplayFast.packedGroup 6 0x189e2dd86a92136189a9d3c46d274d478e0e381c300ba00fc8f15403a12202841b48286a2cb067c8b252ab8b92061c9555401833e45b29ffc0ed02b54ff60cf8ecd03f605640ea8088a7f7074c0cc83eb03ed00a602a8029025e020a9fcc669040e111c41587f49a773dc499c4a8f9a762a3a9fbc49521cd4fd62c68593091d383e0ec875d1c1e3bf2436c36910d916162e4858480a3171c0284c498da60a925e9c5bb0c5d2ea67c78ec30a191d162e1839d0e9100d60b6874480671e040f54031806600c45d4803917a500c6018803518914fce6988d3f0492347a69dd3f31a760ad45fc53f385760adc5f14a8f9a922a3c69d53f198f630a42bb8c70a1871a8486153ef864a0f5421253ed833e38c26aecf8f1c9235726e0c5491b8149ee301853d0c593ae60538eb8a093101c043450da09214327c4c11b24f617ac2f785170b5207ea288c86f1d861cb4439819707ce394a0fac1f503e6164c2f285e70a223d443b5484f896a149c082860b01be07340f7884f0fbe1f8c42087bb1f114fae0cf82008ccb00a433284d527d3121422353e799ba32b42108cce9dbf0f940cc81cd1dbd4f9618f8f7d22514f8e4598766a7c3181431553dfa0d64f762ee90aca51b03e47a04c218df2308244bc177112d43c618c90f088ef029423b52798b6649e22edc5cf251901662ed80588b2314b42c850ad8b7e42b2366c3990d99431e29290c6a11b14cc84651bf8ada46fa84bc5bf212d2d0e0b28b429d2b0e6474a51a38a5a468a716c5b71c593fee2928ffa8efb41dc3be507188ca41c428e52a19d864b021e5c1990795213e082884f0a193ed63818bd09d933ed424745438a863b225e8c401215d2a3e15c8bd0932f265c03c8a8e8aff15fc95053db887a10e428053558e064f323eec5bd07221f72066c2a101993f863e28f151c9221cc7f0518b9c3a0bbc9ca408b8656022a7f0d18b0bae3f8278fc5bd03260fc48d38f1f0bae0f2a950d0290a0140367c78e49020a07d40f985932019370e78f81930b764a849aa4dbb9b7612146e153c7874a4f1a9ecc5a70a351c663518718a7af38fc14753d5874a029c10f8323051d4f4e1c983e5082143d62b790f4a7a3151c3175307a60e21ba9e7c0911c654f3608e854d279712f428c53c98f8220b2037c23300dd4f1e0538e328917122c03881c4a78b11642c14f278a8601e479353c38972401a880c3a1220134be1cf8d2ea7830c5c85253bf80e2257238fc3170e3d4ef6819839927771a8c45753b98e064e529dbc07b091d4e5625e85492155420e25a8d5d820a420a6a7c605272a18a25cfcb9f1a9e09046ae538586564e1285bc605216e47da751c3a51d4546661939198a0e71be48398ee0839307240fb4ead8b523ab402684a8a10f167484353b58b763432823ce6b208e00929d9c19d02fe07029d8d1d523bd4ebe35493ae8afb05dc2be4853819e214a9d7cff91bf14eb61f891749f67170c1cf86ab1f663d1a9d5c8632679389e29b8e270df212d4233884b20d6177c42e53a99dee16242e387c2a74f11bc80353a58562326a75dc02d0cde086a3a6cebb0e9a10329d1c0ef20dd4e863f98230a73f01c4146539d81de054a845d08b1e5d4e2618a840ea6bf15043174fd98d523f62773c16d1dcd4ac62c190111ded44c629a9342a103119c764886f1f1e420285ad0b51045429e18d8e3c82d705fc0b5501d864e0a64182501383320f940fa4f8d864e44c2772c5d51d7539fe0e681e690a7054c0ad80ff0a3e142a3a6c81d1d4e3e323a2c72f26711bd60bc90068ad3089c16944c38c123d1c0bb8ee488131024657444586620562221c21304220f220f8c55726bd021e413874d127624dc4fe808715c207c456c86a9088647ac2e68add0a6e111454680a1074a4a4475181c702da05fc2d481a110a600942338adf0aa6130a222c74d104e27f422185cd03e22b643548199010e2b842da85670c360e5c41a846508ce2b7c2a9927d2025110e41381f115b21aa40cc808715c216d42b3874d13fa186c571878d0c02189c2a0886f10e6216c431883b08ce1d2c56f838d08862b742a68d0883e3209c043874d13fa028c2e781f123d6156c2229389151911160f891630f0a1afc2f6855b0e9a209c4fe91eb0b9e028c0cc808715c216d42b3861b072e1aac41a846509523ab40268049214e05540ad82ef05d61dfa0f8c827010e2b8457186010f1a06642da874d13fa28bc0e68dfb1a1a20f44378ae5151a39241d281f120fe3d841ee8ac10b564162221c5b5203a14d4220816d252206fc54680712561021e3a6882713fa24d449c861b010e47ac7268add0a3e156c2a98ad915be28bc2df86a908ce12d430581991cfe1cbc3a28899113622847c7885b108238dc851850b0ad215ac22184890dee1bd40838109088939fe2e481891cfd4e6e71c8f2e810f1d3441389fd15c628bc302883d010e2a329ccc07102da06fa9cbc8630b7e1d129cac8711d4e3af29c9c10f02b14e261d28ea327123d829c8c4670a42122a41cc4b510713bc6185806704713aae340867f1ddd1d364138ef115c61d347f68ad90d523a5c2e28a2f07322b840bb8609039a3f8c755474d87321d327d4c04503191d364138ef115c62b74517874d15c205dc30581cd0b86064c7a3913d0f8a1f1c56c8e491d4e156c0f781e301fe033c0718157064e)) (q (ReplayFast.packedGroup 6 0x15c615386ea892f15cc2b885f30bea2c94172834705be0d241e7410b85ce1a6c7418c7719922cdc59c8c1f006e1fe413a920d092e124c5ba82df05d2014c6828cfd1946344c1a78483026a19d405c85051a2a042c3d88e748417128c105420584e619c400384a3040a082e6148c2b04163a0c61e420b85ce302c58a8b170d361fe413a920d16c60b7c1748053185a30fc24b82b1187204d42828800840b09cc3388007094616b434d8e6f0cee0b9c34d815f0416081459d8c7b18462cf43fc8493006e19bc67f8433092e341c268827516ee0154241844710521e3c05c82df194d125e24b86bc840b19dc39182e702be0b9416f87ab040a2c7458f869b00ce32a4211878d0b9a0ea23fcc59f00cd1fb60a780f8840b081436082b10fd2395c74282950172306a3d5cc0f18de319436087aa8cef19dc90546c399be0eb464d467785ce057c33c86771a2a307c39182e505be0ba46798ca31a261b0c3d5c0b9075a0a5c730833e8b5b09cc0038c870b5a323c34ac2cb0cee4e2c73845ad990e16b41b08c928b5b09cc00384a318c600dc2d68c91190e107434a87ed0f820ea40d48ccd0aee322435e84990f551a562518c63006e16b46488c87083a21a415382bb17620cdc0a787aa8b5b1a543fc44a386ba321c33e920a800f3044003406780da08e403585ac800f320434d8273000e08e41d485db0d79001e6178c67006e320434d8b23164219c4139806d04ea08e4004801300a6019c03585ad092632cc65783d906c20d2465e8cab02be001c5da80f309460562608c35d195d1a7e1f993668ce319c413a82730b3a16ac0e083a90d3e46ca5d0c41f197d1a7e34b82e505d2108c20e86b70c8e19f433c874106f2385434f467184e630ac640867116ce00ac34b8e71191e169c2ce86bd0d6e11f4331867d0cf619e46318c890952324c2bb8449105e1fbc43482a705762ec4643814f083a0cda3fcce71191e1af435b847d0cc619f433d867918c632246498577089220bc3f7820505c631fa338c2730d2e32047388c8f185619c46448ba105de0b8c60886bd0d6e31fc252867d0cf21b046458c631926134415888050ff2480a5d0c2730d2e39c46478c910d7a12943d5c709191509ce1418273190119c62508ba0840b0ac4434417d974e1e745db40d98026002c05640d798da32bc11e8c8681ab004c00580a8800f15dc10286710866035c10e80d5000e1e5c41887c1100a038c0be40d581aa03643d5817c81af15dc21987e90fda1fbc3c787c1105e05f406b8804999b057c0bd44a389461af2339c673006e086a3d4c02f0f52020a400c0b91c421ece08587b31001309e11f821a97db46c48d784a897cb0e4479a4ba387223ba25d0c67b0d752e762e08f4e9727173c73b8025012212a25c7c3f922b12e061f88dbe96bb067c0e3926d168705240ea81fa946f413493c49119f1e39240e6908291fb154c7c448fb838642cc0df48e3837e117c72648e199ee44e466642cd859a48823cec15f0aee1c8c0bd879d0e691eae9e4844a8d67007c00880f68ca71b8422340018746000216bc52520e50b0e29292928443058c0ef40018586028c1998e31037e06740d080011f0a42540a98185229107c61f993ee81cb16d485f400181460ccc0f880011c6206840ce908705fa0b0c072815302b6043c2ad9089230e1acc16b822112c60092072c0a3037e0ccc0f8800102da38c40d0819d05fa0b0c07580e5212a496492688f1128e0f6410f89570d46182c21282870b6a0fcc5a192cf217d0bf619986250f560e841ec925525ea109216bc28705fa0bcc216865305ad1eae051833303e200041618f850f5606840ce909511c6067c0c788e091c718043018605146d23862dd833302b6147c314887310c6200c2dd833302a603fca04887310c63de451248039ef229423fdc605039a48c431647eb8c0636023d5c3a31ec1194e8a9878285870004051833303e2192c329800f0eea397c1d182c286431adc8c342c381461adc925400181460ccc000877526b60b0c1904775841a083c1d382868643083410786530c96244435b887885875004000820d041e194c32580a306660b0c1d386b710f22452161c20d041e194c32585cf1c6206fc14385a902da1adc25788790a3e23ec6a788e280034d6c051833303e211f47ff86490cae49047c2926b04760e9c71893ed031e48fc37385ed0bfe258c199851f0002033c0a980ff120e424c47c40018666501c0df816d0a3e10e40d482c300021dd4a0883208eeb23a41f588e086433af40f481d111f90b0e32b86510666101c153812d0f061c145d08bed028e0b0a000d0870666101c15381a9025a49441fd877f0eea2f945ae832123e600023bac333080e0a9c0d4812d0eea47a416687fb0642200c3f587ab00022e0410c8b9c8ff72e3c6cd8d3500021ea690b82188587195c3288407054e1e0c382842f05862e845c98d6d1b5600043d487fb1c42309a5d0c32110061eac0008ba30e162e82a05c60b15f13ffe051940b1ffe42540c485da9b0316ec6c051f78c0a47dca08cea710e218b2a05c3a32815503e96f8e71095950364318f78a12707342dd86052125502e051833302a63ffc0df81872291353e2dd8d4ea81316ec810540787aa4ba279fc0a31e7d501693d91cb0279460e20181d920b238542d59182a137334464c83ad1981) (ReplayFast.packedGroup 6 0x2ecc0168b69029600f433782a701e6014c650828501b2090441787ef184e09d463f40538db24c1c1588053185a0db468a82150e8620aa029c21510560ac40168b6905762ecc15b8c950cde1b64153816d04361fa43f787f3105e03dc9a6825900a611f4158802d16d219bc36c86e10e22111c64f849b26b9014e029826f18fe1a3c0a5803d01e602ec8ff8c1280a7052c01e80ad00a601848fc8c7e81ef19bc15882b7192a0aec5d9802d16d20854415821b0fde20bc0a586d9050a03dc6648241856200b45b4866f042a1b6423e84a1094a4dfc64f84d1088d03de01e82a70162035423e84a101ee4dfc26384468437086c613825918fe09d4650402d842a090441582570db2358c9bf802d05620aec5d982b7192a19bc9838ebb0fde20bc00a8c9f029e47b4223866908fa32849058c2d06a6325c35e827127170dfc63f520b900a329c33c8355192e0dfc63f8f2b84e23caa8f6c2a7194b131c07c4241856e0ac464a86d9260e107410a8d6326fe0aec5d982a724160a0c19b8241029e120c64f4241805a19bc19b814f23da327c1208c7f05d21c24652520b8db2482c9a651ed825a05140a78c13193e01548f68014a4171b6410a8d6326fe121415b82b1192a4c1c20e802d05762ecc15386e10e22327c0a7833704da4fe463f4d638db24c1c15b82b124164e2c0d48c95274a358c0d68c99083a0d8468a86730fd21fcc1d4828304da4d341038c7ea793057c90d53a58db24c1c158920b271608541af83991055482e11d825b0482328463f867b24154e2e15882bb17660adc64a866f009200b4153821b0fde1eb49c5807f025a012407c90b109d6304c09a8c9ea71701546098e73817639ca3f6c4c70fd94dfe9ae8c70905731ac1588c988ca720ac3294d1b9a362eea68acca70562345259bcb1d05622cda9aeccfd056232726b1cd6318594d3665082b11a154c1e9d28ce6a5fb326c1578c6ca59f0dfc64352c38e8633aa949c7431931346e67382b31935344668d8d110e863372937d26f17660aa45d7526f856a0aac632526d97760aac64d526b8e86328292ac2a70dd9493615380f8a497492c15c82b31929492e65182ab197149265da8bc5055a2eca7f4c39d0d5201e47f4524190fa21cc78a85c3174548c62069217903e3c545d1520da7ea2e72901c87d10f620948fac31f26a134a675180248243067c75183a51a52071c0e1855f011e05fc09051f394964c6a8d9c1970d9946c619182d29cdf18140e887e781ba47d2286c7e711721f8c42681050df2143237fc5cb0a9e43f485544cf874639ba224c6750892086637f821889931324267813ca29b453493c51799962108466f485388ce12d44298e22a2b30cd405081528a1f119c296850e8cc7198c876515382ee15ea8a7d3071e4145364288f8f214544e608c810d232222ac0a947b19e62100c3ae85ab0f6207fa879d35b25e204340b683dd269a0792873c333084942fe07f81fe8afb18242be50bd8e061df68bc877c80a3062c02850b38f1a33b2844c3d92141420e0e6915ca0e7004c07a41e38c1205dc0f1504d8c16037c99f501b8f062c8a7ffc3f91ad93f6e2e683a3031208740df4fc182da033c85b4f89874649527a7c09b03893c167ed887c9687067c7668b4301113bfe1a3837690d3067c4344ee9839a037c29390bc9d8f24443e84e858e061dea737c3d32585398605081c49cbf04649444e2181c22f12046ce210bf217bc2ab919326fe058c073808d1ee138862fc85ef0aae114407684fc9b57114404c84a89b3713ac8d84d6d833e1eaa334c66927d1353e0ec875d08060f3a6a4c40502521dfc2fb85fb0a3a16a41014d29874a348e0538e309a27427417b81a2946f01f451b40c990fe1b2c06482a494bb0a3c14682230466411a097c12f036129662b085810ac529561f3841110363b0c77f876910421eec40f88631d8e29743798f2f0df2295452c8e19272a03fc08e8a571c0a2622683c0bd01e933ce109821107a1333626b87070911332635e8283050a06fa0fbc19907d616fc08281d3234607da4c9d2a515520c4418b899299232ed40978b6a915306844544c839906319a647c2b31a453226321938a990732541578bb4983f4b6c8144c1b8ee20c32378c4f10de130461ed8cae98171aac1cf92fc97531f6c42f4b7596ea453c8a68d6696eb34cc6a482ad1a512cf60eb81fa96730fd41a340918122027414fc0251cd60a7a592c19f24dd2c8e1e983f321952c8604d818504464f5a58bc60f26b926be1708424932f0ff40cf8f1d04023c142ce91e292f31814879486b87263c3a434cfc11f2120062a593ca8f6312543bf47ab8b9a19de33b93ea8dd7229434ac8250ce119de8f181fc8ce30e4c79a4663975221ba2f9c3ff0799176e0d080911c61128e0cb901a892f0e447874493a1ce1dfa204c39d1e2509ce45592b0843b183445592f081d303a407880248417337c2048cce840b0fcc152410ba5a6162477b84f70b8e41ba018c031132e01f403b89ae806325e4500401589a2120c223400784e619c400384a3040a042c10584970d361b6490682df0012004c00a806b0d7a176c1d48423083a0c941968b2d0d6e124c32386630cf20de41a383ab01e600c46369249043a1fa472b886b1951082e1058c828b5b173431e420b8692321a085c20b0946042c6478695190d)))) (q (q (q (ReplayFast.packedGroup 6 0x30404084ef037637c210ac37f18c506ee1be8c6f082a0ed41ed408180aa00bc336843f0db231cc27d8483026a00543088831031a1ebc0d4808082fb00bc336812d029e31cc241801510621ebc040839f01050576096814f0102120c63940b5805e19b400a844b0fda31ca02dc209017201543c74053805e19b42198209003605740798145029e303c63980b900aa442400a4039806e009c07b803906d20dac6878cd7005e30ec0d6805306a2331a029c66d0f3900e601b802f01ee19b402582b3055a0da401c8bb9174e06b41b5835102fa2f2201cc2a706d200bc336922106d609ec1a88cad185e32f465581ad0f3900de01380f700960acc156802d054e00dc01c805316d62d6c91e8b7280a70a9c13f8cb71786335c1b5814b1a1e0da41a88c3b042a331a01cc02d16ca00b40138c75054e012c07b82ad18ce0acc5d782850296035419b403786ba319c5d78b65083a0a04913402781ee19b4219804b05661b04156802d054e009c23e84850902014c01c835d18ce2ebc5b281bb050200f401b405384120da46338baf16ca06ec02280f321620364607823b04de016c34782310fea21941b68c7b0e460d4c6344039804e121423e80f700960acc156802d007230a45b18c33174e30bc13c8041029602b41a8806118620dfc6154039804e1204242847d01ee10cc02582b3055a00b401c805318ce2ebc41581bb016a31a41aa8240816b0a9c0af8b65007a082407990b1016a0364607823b04de016c347879b0fee392a120c74318f5086e2c4861101f1014e013848508fa03dc02582b3055a0a9c1b5821b197a2ddc0298bc88437009c242847d00960acc15682a70e862db46568bb900a709e40208052842b15dc01c866d054e1e64652844a8377052c0a78b70804f03dc02582ad005a009c633836b06ba1282013c1bb01ee012c10482a7004e09f402382c7045a0da41a8835d0c86085413882410172481c133805b0436332c1bf8cda843719b421982cd0072086c41487430f1e057c6604215804e03dc0dd827d06ba0b1c13a802701ee06ec13e835d058e0b9410a826685cb06ec013827d058e03dc1a8835d05ca127c67a8ccb06fa336a24fc1bb004e09f416380f706d20d441ae849f0cda1d0c10d909b198220a43e793c8893f3104166c743186509f602580f7004e0acc1b5835d17921d0c5dc4267893e3212120cc230e86305a013c02d004e318c174870718f103562108c7c804f00b4013821516c9009e013868f005a012c1598baf03761a8c07b866d054e052c01e824118d609c460780f901e6131c06a8267037a30a2133c05b017208bc2198209088e20a43f9878f1c96057c1a491dc84830acc5d7803d0d1e0a9c12682411c9642c46074027805a012c1598baf037603dc1538027005e00e45b28c29029603cc06a81bd059906ee07b804b005a06ec017803904ce09f45b28c2905020b36415874306da31ea13ec26704ee09e41b5827596da1d0c5bb4267855a319c5b5836b04fa12820ddc0f700960ab401681bb0d1e099c0dd868f01ee09d4166449f8e86324a166c02d03761a3c34582cc837703dc02582ad005a127c0dd8267093e06ec07b8275005a127c0dd8c0f05ce318a329c85b0f69127e11d824101ee012c156802d1c961c1c24f826798ce3204133836b094332b43a18cbc893f09d4166cc6305d231e213ac27704ca32143a1836b192509be1378b6704ca2d92137c26f04f2318a120c66d0ca61fd20ddc21500960acc156802d054e09040dd8279175e303c138c03d029642c20ddc2a718ce2ed460a8041037509061538b6516d62d6c5af80471ce503de02582ad005a31b465780f704f209ec1328b6f19ca321c10ac485005e1b849fc40f78db200b46368d1b00960ab465782a724420b1c6728ceb01ee30d49618ccf0696330c3918ccf0aee19b41538ced0846085410d882d11261cd210ac485244e2dba07bc2ad195e0b1c67582a7244233941b18743199d012e64d8215193a19b4025847d005a03dc632421b807239d207bc0f706d200e46164215843632640168c65042a329c1b58c9a843700b4632835d193508560168c65054e394410a802d18ca0dfc64b83511935012e0168c650436012c13d826504ee328463f8c9904820d641bf8c9684831d0c65340f786d20dac6168ca7048239d2025c0f716d200b463286d9054e394464e802f04e2328433e9221045a346c5d9804b06d613546168ca704822012138c02d18ca09c41b48c9a84e303dc5b4802d18ca0a9c7288c9d090a00bc10d86d9185a09c468d8bb30cca394464e824186d6329c2bb824084e3394464e866d058e329c2bb8e75193609061a8835d192e1e6464c421b81ee2da40168c650db20a9c9258c952492326c10d82cd1ca2328464e836906ba12141308c2d193206fc0d689da843700b46328c9b06d6329c1a8835d192e32641bf821598fe09ac93540f7805a319407b8c9a8377050c85840f7854e0dac653827f19420d749494053829600de06c80f2805b1b641539307056e0ac415d8c95176600b45b4814b006e10741408336806f0adc1588c9505762ecc0168b69029600f458f86d9166e4c1c10a82a71056014c01d803726ba30b41b6835301f203cc64b8013003603dc2c0849f031a06ec053837f262a31fa07bc0d904de4e2a029c21510560adc1588c950576) (ReplayFast.packedGroup 6 0x2af42e691eb046209f40438ab114be14dc3548ce319ca2d741d286bc84eb101c0438a5f1cbe21f443d88250ce22a9a138c87310c63e7a137c53306fd09b651389a10c72183c7a28ab084cf3b0c80f42658326099472490c5144d09964d0886f046237dc55e42419f56289a118c231155a09045138fed06aa03e413382651562037c5e58781157d0996376899d13461e04132426786aa26847f6835501f2099c52f927104da2ac430580df0a4e2c34553875507f209c2136ca5f033e09b406f8bcb156e4a0c2f781fd082e2eea136cfed06ba2aba133cfed06aa03e47f68ab104ea06641374241955a08c455483830482289c13685cd1fda03e44d0826705d64a0c31b8ab70a3e0dfa175cfed0c6209d2136c0870483289c19f89a105d60cfc5548fed0482067c1c983b484832aa418f80f9155209b41208337246e0764608426d81f22aa4691838d076a07641db80df04d90ede14b8aa2876b0c7c52a426d84da2ed2175cfed067e0ed42a783b701f22aa452f8ab1063e067c0fd81fd01be0baa1dbc99d1312267c0cf81fb03fa03fc1ee82c2876b1d8c3c285ac84eb268413a8ab085d70bac5da4383955a08c41c1827d84fa0cfe35f85ef067d0e0e556823113423fb413e838301f20ed45148a6101be2eec78483da876b289c1d6c0df14be2eec74c83da87072aa45598a571d320f6c79c8aa286ff0fa40fa42cd8df20b343b2435da50617bc5c78a5e86ab4d6c7f685cd0ab6458c7cd80a30846071c75681be867f297c176c19f023207ea172c19f1f7d0b36943931f11610b1e3aa886a852f0f8c7b241f58df2143408281f485033a4c208427d904e2aa2118c231155909de0949288846327b47f6823104ee1afc13e426d9c3e0a0c136866b178509f607c8aa90dda2ac451389a101be0c7c7a082410dbe09b41c88bb884db08ec5da8e1f050609b41408bc317622d6c1038e7d1bdd09de7f68231155217fc3068a2715622ae42b385b702ee099c3188277025a021c1ce8a5f11fa2adc30b8525032e401461c8cd51f661f143e383a906c6216c71780a518e611bc2bd87a916e109e60228f01031909de55880f9134209d629f8bc084cf3fb4558916301f23d0c4d04241866e4a945da4231955a289c12082670462459c55f860b1fda187407c89a101be14fc5e08bcb161e2c342a78631156e1be45e383f904e21d3c3aa8aa703b212548bf42718df212d430c8765116222d4430884d039642fc8be423184621afa133cfed1561090651389ed0482297c0c985cb1fda2afc55887810c7a099c137c54f109e2ada133cfed22c61bb44ce8265a676345a120c24114be268475f935b0f8a401455c42419fda04b407c8a5f25522a9c55880df07e20fcc5de42318bde45da10dc0df01f22efa10ad39100e2214a104d1a310ba178486641bb839a3b1c7b641b181be2fca01cc039205606fa0bec52d20c905ee2a985ac82bf17040aec07920c9053e72e90c2829704b494641459c4a4572025c1cd1f9a012c3ef40f79dc606c206ac0a31ec2176c0df819d237502e61c88197016b3f7c041cee31e8d020619a92f880b7006401181a72529014e6ac82551aa5012e753915c8073013422e40378b7a065c7d2402d81fe42f2013ceaf036900563048896800f182c774400589d6400a001c02d00960acc01b8baf000a31c4003882b055a319c63682a7007203540138c73025a052c5b28145181e000c1d583da800702e402a86c100a631ec04080b518f2005400187a71cae0a5a00ac24b0029000e001807f010606b402d8c2918c60d4c1bf8c688007000c0158c2906a6486c63440b5817214143d98296810302e4360880b0ffe0a5a02dc47d090e31d433d8f2a80a702e402a820906aa0db46348c2902be00ac02987fd052d014e40487930c7e0cfa01cc02d00960acc01b8baf000a31c4024800710560ab46338c6d16362c6415380f901e613d46f88081076e0ed4634837d18dd00de003800500960acc1568037007232cc5df8cd3054e0dac67f923d0e8633ea01cc037000e012c15682a71ca20dac1a88039195a32f46558743196e09ac1bf8c8080730a9c1a88e510566099401c8053004e2ee45db837f1761014e66a8cc506fe322a01cc2a71ca2099413d83510e22331c66b837f191900de002804b055a1b641538d1b19c232bc728827b19ca009c3888ce2804f053c01b4007800a012c15982ad005a0a9c0038c6d19c232bc13b8e50800f0d740038c67175e31c4013871118e600de27580f8804f053c3888c72802b0ba4631400786ba319c5d78c75083a0a0c01c8c7306be0d240038c690e1231e4176838318dd001602582b3055a00b415380f7004e00dc002835d005e19b43608c67175e31d420e8283007231cc00a88291cae0cdc0a28c0f01721c2414b8c7905da31bc1d6834918d100e60a78336800b00dc038802701ee012c0168039105631d402981bf18520acc5d782ad18ce00bc3368433054e00141aa867918d2057c02d8829002a31cc0a780f9098e111c23e8f2b0429016e02d8c0f05ce0852002c2b3175e0ab4633843f054e4fc405a843f27e230a40d682b3175e0ab4633802f054e20b441887c10f5e05ec0028a0f02ba086a040c0d507b5014e01680391056012c01b80f706a60a9c1568c6705662ebc0228e73181e01540298b1b163231a40be80f901e6)) (q (ReplayFast.packedGroup 6 0x1aa46f38de11b9a0f6c33688cb0abe0c7c3078da905960b249ed466da2be07ac4a6466b87222e72334c26d10f91996891881e8cc7184491f463fa4720dbc92f44478a6616fc3548467088d178646e80791281176e19692508bb31d544b545d18fae2114826459587c616463aa86f90ed515ee2e192170ce114160bb8ba289eb188c0ec90f489d70e7c1888d828973183491f44a187b244ba24fc8ad0fa112562dc8fdc890f03b404c815a89074644858415f8326057a240c6c91de51116052844488ff0e9c691444d8a8e39ba223d08d1f5d009e2d9802724f104c60988b5a87d3119c22084b527223ef428543b7908a13621dac397199d0eb676291b8842b185c29084670ace181c220883310b616544208837109a08521c1c6f91a310cfe1fc82eb8c46046472f917722da0cb417585f503ae167c2d580670c9a1a74152830a85d7046472f9177065a0c1418681d71f0d0a061968211041e04641fc830484fb0cd48ec42758a8243b2138c52f0df2198a133c31f07ce099c78642658732065c1f3929f050109061c9831f1f7108fe25784ab08a239da10dc4670a561be48254187847e362203ad2a11e263dcc41b88510b264d0a01ac11113da01d455e8035030e297a03ac03514be04444f6819700ea08c404383991fd62a041d08cdd0f02422c55f418784ca2a9c1f5824083031b344394035944e01d408889ed043600d455e8f2110de21ec761882503022aa41c88274806b01d448e89210436061c513811113da00d49a382710bc21744554839921e5086e0c3811113da248448e80090016086c554839104fa2af401a8d3b164e0d84594427d822227b410d8aa90722289c03a8f2110f6209413acf351cbe2a9a10dc187144e04444f68271157a3c8410d886e84e3061c03a811113da065c47e8231006a4d1c8b38ab70b7e17645588e27157d086e0c5811113da1814790887310c63c5410d8aad0b8e11548d48586843704444f685bd0c2a0e6443b821b15020e84593421b832e40cc23f902c830f289c08889ed032e2ae42b38035220a2af20c0c921123a04341fa91b704e900d6513807511fa08c455b84670c2e00d203ac11113da060455e85bd0c2a26840cb891f12360e6478b8aad030e2ae474a85c71562180c6fa853d1e3221bc4388d811be644ec0b6884100ea01cc3978587087e289c06f904d02de13642ee84b90d1a216a0c3c11113da060455e8399032e446c5134035822227b41cc85c3032e217c42d87a511323d1c8d08dff006a2ae20c0c27d0223061c52f821b155249c4553819f02222af40c08601124224746fd886f1d863ca455f83fd0402068c41e8a811d46427210dc21b13420c7c1c981810222487455e426d8d2a21ea0c3ca270302044455e8dfb10de39247e6907f1c062afc553833f155106060888abd043626840c08ab124f621c4753818722ba289a0c3c27114be0734513418184e2297c55c826d155a289c0e68111157a18148c98181030e05b4308844d04362684490891d05d618b48fb886f019e39241c1854921762ada175c21b134204442a38abc84e32ae41368aad144e09c49388aa705d62ac40c4919285d707440888abd043626840a2c14524f509c65548ab904e20baa1c1d02f17250bae0888abd04362684513819f04da2ab40c491931c664f1c5588071254e14f493d91cb239109c61c68aa902222af410d89a1144e18149f2426d843626840888abd0a8621ec41288711d4e289c1368a5f04e22a041758aa907060e3479a8f09154d0e0e1368a5f033e0d762e4818903850bae0cf8111157a18142e49271074e2a9c77381c284eb2a9c7948abe84db289c088886f1c92380c83f8aa906ba2a9a10dca270436297c0cc8111157a09b455685b907062aa49f0902110e603fc4318f9f15020e9c8488fc122b109b610d8a5f07062aa40888abd1e7e289c0c481cd15723b6489b83eb157e0bac553421b8706500455441118222268410d8aa904ea2ac451380f9063e09b43c28edf075909d6513821b1552268413a8a5f06ff0c7c76f428387261d2a13ac9a104362aa430785cd033e08c413686370f0a1aa418f8e9907b630446729213066e0a0c0e3421b93421734490891d046216fc1d186a90a8a086c558860f1f2218dc3c0854b157e2adc37c8467144e164452f819f0f56071c1ee807104ce458210dca27046211f42638fdb157211041d1803904362682088c23108fa47ac5588a2704ea2aa41d18fdb00722ae42208d0106fe08c48f58ab1144e09d4554847d1fb62ae422085370d520e8c01c85cd124224743c08631157e376c86386bd156e423c19a8ea301420674088815886ff289c13a8aa923d62ac42e682311f2218dc3c0837e870709d4513426d8b9a09b21bfc553157e431c55b435d957a0cfc89b8abe867f0fdc1e983a3084a289c302883d21a90bae1e982eb099e0e8c55e92e9144e0cd47bd42eb83da06644f683d307ee09943c0823122063fac540426594be099455e808707a6289c302832d25d20e8441e8a8084fb09f44d042659342297c4f682eb155209947f4823084cb2aa40c989a1073a170c55e8f2704c90bae4d08a5f04fa2af42a3827d157a27b42e181930c5e21cc1e98f15144e49d47d58a8107ba4b9213ec9ed208608c2132c3e504c909d613a8407010e397c52f4275880e0f6c490891d04ea) (ReplayFast.packedGroup 6 0x397c2918019002202ac31289550ca219243f6832905ce0c9435d89170d1e158c297822d173d1fb600880190156194432483d3084a0e8411c86bb122e21e41a593670459148e3f681d922ee148a3f7c4390876129c0a484ac8a4723743f9872f0b76255421c87f10b8e16042c38eef02da17fc291862910e63c543f745238a62148c46247f192aa14bc47c87ed11ba3c844398f150fe240144db47f19e4221cc78a88630c0a0f4c008801f200a0e643f89033205a243c35180710742257448c80f301ba2fba3f9c7f30fea23723ffc3d308721ffc2c1835b06ce26bc1e447ff9ea63da4170834f08491fd62e385bb08721ffc3fa85828fff05b47b547f58bfe43623f9c8dd21ba461447647ed8222233c3f6856f924e15bc08889271bf621cc78a88cf0fdf16ec25147ed919e16ec21c85c711d23c8443988631e2a1f021d6c3ad120d1fae1c9936c8f93067c8b543ad875a1f1e088892c875b1f1c1d684f50e9e21ac49d47c78f8e25aa1d6c3ad0f8e255437c896a875b1f1c2ff896b075a1da41f3893a8f8f189479947c19bfe229c25147b39dfa16ac79847a7874e423a213c3f70f021e9c1e482e3084d1e9e3c092c68707496c3d383828f3b07340f9450d8a6614323ccc00319711a360708c028cc70e443e48ba28bb323741c882668adf05dc47444958d5a3eba23fc4010eba188421e856f269217f21c1c439087a156430784fc85fb0e8c1e991e8859707648bf4111822223e20d6c6051eed044608885d90c0a25542dd852f0c5221c475381ad0c0a074446e8f7712b506b64aa85d9059604443248657035a1b9c30285bb0a5e18a4439886310e23a9c0e8843911ba252c0f281e722ba33c40b680cf119200d419982fd0f32171c48b90d30b0d06b630285bb0a5e18a44388ea703a223740d681e485fb16ec297862910e620ec98889410d5221dc24a93bf122d06b630285bb0a5e18a4439883b0f3a25043548495035a3cea088c9550bb218142dd852f0c5221bc76187af12d617643028955059616ec297862910e6218c4378e49022241fc7bc8907122e067c23f411192aa0b2c2ec852f0706044417e86252622158c3468dc885fb493c98882fd0d1e339217ec3a7066a3d72088c9550596176417e81110bb218144aa85bb0a5e18a44388ea70f810bf61c185d90c0a255416585bb0a5e18a44388ea70f82172432486570dce339c3d982fd24c90e0e2ec860512aa0b2c2dd852f0c5221c475381d10f8e198c0f2816d0222172479f87b2822318142dd852f0c5221c475381d11296256c1c18cf112820bf408846638cc6493c988865b0c921cec30285bb0a5e18a4439883b10e23a9c0e881e51282256c23386a9091215dc68747c78bb22554165852f119239bc1ec81108f830744464915d12951ece30281d1087207940b685870e5e189c4a047af8eaa415a3d4c5bb12f117664b187a912b61ecc4aa87a90f5e23742e1843924be1cbc4b585d90df20e648cb47b385961ea4019895a8f5f12e44ad47a9802215d401187a9031a0b2c4aa88f911ba05dc3d7925926222504354852b1ff6317c2ac894a8f5f255400f801911921eac8b38781120e04ac0828c0c8f57255432b86510e0a25ac37c8c3e8f531ea430488f88f530b2c2b389550c2e23e40e887a912d6176437c9057116222cc45a88611076213444584b512963fb48f58941088e23223d4d1670f023d6448347a781de1ba2166c6170eaa0b323cec16d02ee464c4ad479987b248b23c5c3fd1e391c460bb8c368d1f1aa435589088c5f041424288c285a30c6478242cb859624ec4aa82d10d1e19a429785bb07260f7c38888cd032e18bc437887310f6203c4318f15104a0e2c8198f79205a1044942822f0d462394038830f11ce087c1454711872610e421d85cf0146493c25688eb0d461faa347c93b05960b4492c8955087223c40e8868f12ae171c92b8557128e12d430587110f1623642bd867102da207c86d85868f173cf447f855d833e1572388c93b12aa185c32b86510e0a25943c587550e5a1be44588b5910c11a3e478868f0b9e02e446c468f8d1e23647c28f3d11fe0e94360c19f1ec11a3e21c843b0e210b46165893b12aa1b0434782d111911c461ce8fdf1fa21f547f1807120a90b464b188f903a2182418f853305a21c444a5478fa3e6104a347c8f90d820b2c49d895503a21a3c4db8957063e14cc16889450c161c4606f86df87be4de2168c5cb0872004421e843b003e183c2aa84fd094e12a427d80f324c60a141688d908d1f1b0449d8963087248e492f84b90d1d1b3640e86708d8324ec33488f88d2b0e747a5466fa1fe3f7a2aec40522d50e0e29790ed10e620ec43888410c0216e423384b50882333484042cb8596258c32d86490596255449d878d07061cec98883ab087214bc4a0895b0d5243b46f08de71bd621cc2bb85631076318424a8dcd00e210e41af83691b760e6c48b828f06620f6a1c1c55d0cc60e0c46e455da622157449e868d1bcd0e0e1ce89631e762502165c93b08720b2c1c1866f2472497c347c36706da23741ce8cce8cdf23e446e866f0d1b1aa44a0466f873a256c7ef8fe30fa919b60cb938c8707250435485bf0022008c00f801911f20e4c9a7874b251e229441284051e964fac08c88c8859724ec32b86510e0a4c441d5895508721e141c189430a56))) (q (q (ReplayFast.packedGroup 6 0x3d3a419c78d1c2920c67b89192905f497c7229338905b38ac93c482b87320e4c4ec48298c86485235bc003178a328c1578c7684f719f413d86b690130ff495e475b8e723bda3acc7590eb63b6c8c646c38d86330a402c3eb00291ffe8d190cc8ff33a9c7b147f5a25226da3f7c7030dfd1f1e2fd81fc8cf71e047c846798cf619e477747aba33a28123c8c5bd07220f7c6de4089811207023bec0a106560a3a3b6c55320491c4655a86f915751c2624d902a8e0f0a240298a808d1f1b14814467580de0092328c59725a90ace6ca8be30566359a317d38117b60aac6b844d5a702362a269c4d3056a0ae41558d2c89a7134c5ea82a917bd134e15682b7179913462688de909a63022268c4d109aa301a301c8631ccd178656c844115c10f0e1e192468bb305940c645b9a4de320a173c31705cd164e2d587f88947170c25144878aae121a224c60321f501be047806e807700ec224457f8b6e454a10ec5c50439112e33a844a85830b047314147828e366a2bec5b70af915be302940a898b497401742cf859e2eb2065c0cb098910de7f3802e810b164c0424059886e01622b5c52120f9158e0cb92ca8a7b0cbc96245298c32389a219c4332215143e2da913c8127002404945018a4a4a5a27fc53f278112a60ee8e40892716e49af447f8c1a4cba225c03b089510c63b28f510a1d109e29e940484b307349b7424b807a42c2121c03d017e489211ec6112789061e0c3823d1c1a097c12e8b88847b061c5c38d5304c235620c3c187047a091c1248b96847b061c5c5824f1b11061e122824d04962e42029c053030e4fcc122824d1a6d014e11e805304a209646ab423d9a3e347412f8d20830f08f41218186877308440d183212446006409284b08707188c2fe85a303f90c86108800b003e0314258420387b20fe410182e1018a068c0929223054a1914190864d0742088c957930886430f64190820286b74b6c77f4321818a0a94365864d0c8a0b8417d86b705fb32ec17e870b0e1e342a17eccb90e0e32da142c5cf013a0702101c3f903460f6443f862303fe08042f785f50bf6075c9c383b90b5206947c086450c9a1474911830d065a10841949151040603e4024803d09f60c842b14203884221fc2d4851d050a1584101428589fe158c2288500829305244c242039a3234243848d1683770c8c80a415d8e0635220a8c4050e0604a43be8d490eda124a088c703033e10140948d490406169c80b410981320432054c5592501016e1d28e60805f044447c802f1e7a24ea017c11111f2057401789630b7634344b5402f805e1f1c1fb82fd11f2016c088895510fa21bc72481cd2176232202dc15d12c500be0ae811111f21f1c4aa865b0c9200bc39d914307a623740c989630a5e21f484980a910e604141d08f15200a26dc19a839900b622ba054c60510fa21cc78a9005107a243a03fc21f1c7d016e93183a102ba1f1c02d83d325d1016e1949262805f05743e38439002210f432b843b003e00bc02d85c707a601fc93183a125d20cbc14280f3095215848ca8a590c2215fa03fc7c70b8e0f4c0ae8439002210f432b843b003e006425684a7015215848ca8a5907421844974832f01e615fa02dc11103da006400f812b12aa10e400880ab2622158c02d8b711a0630743178cf880b72554297894e805f1f1c0dd83f707a6471c3e383d303760fdc017827d24c500be3e381bb07ee188408881ed087210ec3288019005e171c92b87ef095a054405282391836016a017c95502221f1c47c815d06b604b430b802f11b224fc1c185c30326119c59a8834805f14bc43e8873107621bc30285bb0c2e10c46c0819907320e5ca0488d11176042408384670912123c42d802f00fe15ac3c84383873223621adc3d323a21a3c5bd85bb0c0a18ac1d08335230a0e6439788ae83771f1c1e9815d0f061f1c1f991c682bb1f1c21c865b0c9205740dd83f3065a148a0ddc65b0c92057421c873b24720d6c0b683670f8e0f4c25c872f084e393432b86510e0a044400c81ed003e04ac4aa80110376155405583831186232c2df86a9213206021c1c10507061be42f08b608707250c46f85bf08fd06ee28f88f90222255446481bb1295057647c811103da255432b801f0ca200640ae925902562324082838312d61c1461043838f023844003894a82bb10e492f895b11f21f1c4aa811102ba185c2b385b51282119c0cc885d0fc23f34267896a82bb250421c925f0a5245bc0088023031a4c44354852b0ade251446a8193070605744db43838cae19241c1456f91ba05dc61d45298872497c0088023031a10e44ad84410e222372291c73b24720f4c1b3842488ff14b483443ad873a38b2173c0dd027904463e382e70222258a173c90705ce0eb42cf81d908fe459c1fa917f0a460044011818d11ba23e44ad81770f55148e21c87ff24bd11fe49d890708fe25541738e5f0a4511fe48383ad0b56076432b864908061d7485781ff09ea183c373847f05f6383c93283d106920e4c66c4523919217644b543ad9e16241a173c9071e121f1a0c0c84b1166086a088c907075a044493887c6822304444aa852305ce233c49185290ade065c78b88c122ee45b447485ef0b3e060472d456f82220b9c2b788ce8fe7065c42d47f19dde0dbc2c147ed86ae0d642c446bb951e2a02173c3f52312) (ReplayFast.packedGroup 6 0x1b8c14e82d880ab2bdc50780550d762b3a3a0c0e71f751aee35d862515c2125c7998b088d772904790886f1c921a6653c8e0315c101565678a41141e01541e9869907420ca435d473796461d8c392c6250f051aee790887310c616f435d46999e4221cc78a81d922ee26dc243c0371535041e243810c80ab283c790887310c618141e985bd0d320fcc1e992e5032e16f481080ff1e4221cc78a886310de203c3028399107a46848198b7d234a24340ba80551c3a041c54a47078c4a1e0c41e90cb15391a861e989ed07e618140cb85bd12b629e47d5913f0eba0e6441e86a115351a461eb82991a9d16860dd8e1b0dca3b6a2c9c3e7072216f42d044978722125a123c751048e201c348449787ce16f42068593092d1aee8c2839920661cbc9dd445188a2461a350c3a106523c844398f1510c622743a4874b036e05b439786a300e20dd41a08a5c8d3346141cc883d20661cbc8808a4c8ccb461c82045dd81ba07822d0c06b0822164e2ea90b48a470c5c06e8be0892b0e64667447b863e199420941d78eba075a230c6a92255117e9ef818084a304140c9861b0b8214b423382098412227a103d10d205907e62ef85dc83af0764311840320b6168470a41a7880e3cca0b0ce9f26d1032e28f8d8080d73b041c88e9c80cf183c2a586370b36127407f8fed15de12f4354806711fa29ec8118ff90fc1019e0d489b700f215145b88d0320ba118481e404d8a560e7c9cd849480674d6c2e2860d268e1f0c196935b0c1a075c35e8a551c9a154c0f58033268e17142b6861d009a019c004800d115646440a980cb02c201ac2c986a10232069a0a7c2dd029e0b4a0b0c41f07b21af437682f3055e2a048f0820717222e5c1288b82819718342e28067115646440a9935b03ae1af47268553268e07ac2b6861d10f201ac20f83d90dda1c1c15780cb07a600340058c490232473a035c9db00d60b740a7ceab25c101ae37686ba80cf4d6c9a392f1009a075c35e8a5500663934033814d23ca02bc03080631c6a1c9496f836706da0b74547870680cf4d6c9a392f1009a183452a8e4d0aa600cc2e2856d0c3a0d9c39b873906da019c212806b029e1bb48f386e71cb21b2c3fb80bd044207e4184414f8c3a15b49ad85c5006639342a98a5503ae4d1c978804d0e6e0db41b3842500d61af422f847a80d7053c1fc806b02c111ee38389d91f9e2a3a22fd35b268e4bc4026836d06ce1094033873705aa4d1c7268553019600cc306856d0c3a0a741fc8761112d019e9ad9347009a404439b873907e6148a026d3390306171422f8e4d0aa600cc306934726b620bc32186450e0a192c3238eef009a075c26281eb0ada18743a0806722920c240a9830d01960f0c743841923b5117e7268553006618349a3935b105e190c2e286471dde4ce40eb91e508f61d0471a41d78c1a00cc2628e4d0aa64d1c2e2935b0ada187419a83a126161f0c34c845f267220bc0c186470cf2232c7ad83350512053c8f781d722ed117e3e1873908be4baa34cd35b0b8a18349a387c3066a0e840198e4d0aa615b430e923924be1cdc1b692eb084a1a641fc91ee8d33053c34c82888f871f0c3f8414f829e1a843a04a55a6b64d1c7ed45dd8bba41aa2c9c8790b261c940a74a29a0d61774836459187de164224ac5c100fa1252513c6e11b4d14062808a3e889717340cf81c08433086422549ed8422084c73449dba2960b4c54049d990f22dd454049af82b200f40ab499f933e3512392c7250e81268e1d3909093430e84167499f9aee0aa46c8496599360aa465749579b062fbc15c8dae92ab0d04732494fa26e26fa4a6c0bf0549251e0628156928b02fc1024083839a064c04181e29287185c91d493f9b322fec1558d7c927b2d3c5a582ab16250ace159893d127e0aac5fc493f9af624f615c82ad17b9248e00d800d01f523fe47f8c44924303ac0a949099c5646f2468c90911a1247e05f9222923b03745dc4897912e17f248dc31727cd23ae84e84b091a3234469848e985d604649be47d3862e0fbc8bc479f8f3e23a2317c5370882136a269c0030c5e134c65c462f8006328a269c2a918ed0abe26982ae89ab03742a387d2857718bc26a42b181ba181447542af855e0ac415d8c8e85632f3c1588bd891d323a469a4909a48a242248cc00d02d239ea484cd27055a350247fc8cf055a312a476c01b001a03ca475d12503cd23a66d082b11ad1239e18b8d8c8f3f1e7c6a682a91afd1e7e156879e91cb36146d982b71a79237e1588c5a91a3490c6b248cf98a6313415b8c42919b315462e82ad189d232e1d0828e918b190c81c47018e021cfc5e848c38a8e16ec7bc8ea517a523062a5863a9177070c0ce861e915f06240df485f90be22ca456c6a91521229e6b685cd0032004401790850c6e153c056480b8bde3e423fbc2dd05a619fc970479b87460e840584797812a06fa3b5c329255d095e0d093ce840f081c12b825d1a6d081e6c482531a7d01568c28399206605bc81680550f2e1e6c40587f72792081c1c44515866a500a0e4c5150a2e1bcc07f81c90ed5225e2fa82211be2030c0a9489382ee38a47a34877897a3f4a432c3a71ade06fa423c87124f50abe2698d391ad60abc5f447d981be1f64423905122b9217e78a856302da128a429c3931f2d20de2ec83728b4316849fb4835874a)) (q (ReplayFast.packedGroup 6 0x20472f80fb941e086407d89b700622bdc06f808108920fcc53c8aed0d42064c1ea8299109e3d4c9418afc843303ec4db847d043103ee22480310102096419682cd15fa154c08e9025135e055c29480fb1d222bb2294c32d07e60f5414c81f1060a3d4c1d080610d7e02ba166caf70a4a2bb42ad86bf0bda17bc89a86ed04621b846824259889209643c0808100622bdc58482cd15fa154c1f98af70a6e44fc67742cd94f217040c9852884b302041f9832d085610b41ea83a1006a32fc1888a9a83574fd40d58f2e840f12d41664081941e112412c916700622bdc3058acf1612170c895819707323ca41f686a30d561aa445888b315362bb475388631e2a20441d0838b045e02044db8897040d1a8637680f9268200d212cca0f0d4211240188af716121e0412c89b714f208640c9884f0fde2bf212cc44922c62b3c576825921724cf2350cacf255229e2224ca41141e2c143ff86a107a607640188af722ee26dc06f844915360e8419488650d3e44d43af86e690cb00d437680f90dc20c5c5f446e7853206ec10f86e70cfe0b4c1bd885f808a1762350c6a1141d17de0b6889c879b17dc2fc83cc8d431ffc3508b048fff1ffc567482f81c64c8a3ffca41141e2c140188af71e4221c475381f510e63c544319143040f00d48198f79205a1a8c9df8a9a83eb074467841c987f24542033c1d30eaa0fbc0e440318062019c0fa927114f107d6033882f1fda00c453c8f250b3e3a5c42f4067905e3fb4018860f2576019c8f585cd0c6e147c2a58a41136e2bb40e681ed040e44fc0fa8afc840f16fc57f81990ffd019e5208a0f105e00c430792bb1fda2bb403389b700f2081c43240679fda2bb430d8559275e019c57f88d50d52119c598866c91ab019c2958afe914f17dc2fc913490cb410c57748078b82119c37c8a28806300c4567445f81fe45621dac3d307460fcc2128329076a2a620afc0dd179500c60af8865105e183c01888a70b9a18dc403851f0a960f6422f415f905e1e04708860f0cf6459c43280310c76457c28f854b136e0f645558a5b13d22ad4354815e90cb20bc3078031114e47ac7c889b7082e108418b886507da32c2453c82f114e3fb446a8f29161102a608c80a8914f20bc3c08e1122be217e4db8219941e410c5764031806220bc30788a723d6173433d89b70c6e201c7f6851f0a96086422f8b09062e243407f916510be0ca4657490d95da10c457e47119f32050222fc5cd04622aec3888ab50d521864233845e914f20bc453882f1fda3ca446ac8b310c6283c99e8aec914f33b4432c781161110c637c84308f370fac223cced199e106466f4031806220bc30791eb0b9a3e4433d86371fda147c2a58219088e0e8421184190d7a2df46e28d9307da26e2223c67b161226dc3cd832f084a0f747eb88b3116a22dc41d884d11161f941fc8fcd14da29cc37c84468f371e6c42fc3ed1fae22cc45b88630fca3f345368f9f14991e6e2e6819f210a070c902801707f2229a10cca43146228ec30c86a90302119c9ee92868063086441787811c22217c1d0915f0f3600c45bc485f84324afc417c4c709131d5c5824219898e1d5c4178a4314222c1c10c83a1153a3fb40338aef009a2bfa10cc5c307320a9c2638fed00ce2bbc57f933d0d52185c2958467009a22843368a9d1c6e087c2448219168920be2638757105e3fb442f83a10d7a2df4672485f913e217c43248d387f2109244fc3f92111219686089d090bf43048c083ed10bd20be5069143073244ac7948ff707da1a8c35486ab11661cbc5758a990742087c4ae8563013e20da3fcc5bb0e511d5e02a8a408e53438c9e8458da54221bc9e8858d1ee5041e0d1909d0401015602a81070cd22b82237c5df0eae401c0cd846f10b515363029128890f03741899378820f041c02a84870e5215323fbc44d00691ca60cf83fd0e52068c0e8860512b2256c41e887d153621c43fc88648a9b153402a47f590de392412c454d8f5229e2243c055020e121ca0089b71f16113455d86050c4a20f454e832507421e0c92944879f161ea453d42eb81464982083c055020e0bac3c88ae085d7041c3fb8054820f015450781d1020e26dc175832907423c844398f1510e23a9c3028399205a079c09b8cac85d73c844398f15090d041e57b8055141e3c844398f1510e23a9c4378e490b7a041c1fd81d10c0a0bac12cd07f14f1041e0838f2110e63c5443188711d4e16f40e88605105e096417589b7112e3f1c55d9033006e40b435193bf15390bae196916d023215340c7838d074206dc1758071273915361968119050242240f380cf11d2055c086854d005d041e5088ed713a218143aa88d511a63ca41f688b71da23bb450087f507f20cb4083489783a24dba417c3f904b1201e3aa8b088fef19a44fd42598c0a18ac4378e491d8641fc8c0405594820154567410f833e1ca469440cd81ce13040ee810f0199015602a82590fcf3c2453c47c386264d4212cc2591f4e2b8212cc05504b22bda383c51d005d1b8e2a387e684b349c43e1825914f1168638081bb26e61b9437190f884b318140cc83f307460f4c8f48443136e21f4a04887101fe041475387070fe200bc41e8259152a2ad49b983430b411fc625e870320ee2f423e1d271276a29e235dc83d149915a633086e5266903c60788568853b) (ReplayFast.packedGroup 6 0x782238c82d03c1066e3c98795033611c442e47118e22225a248c2f1050d0c6618c8f64817302e44be407b8a7e16cc03d86ad088247243dc8490871f0f9c18f8a51071e3dfc133881b104229d476187bb0ed21bcc3fa8a710a7e38148e480ff00f6386453747f590024e5407f87f514dd121e24380348c6b4b9c31a490f9f420dc2486c54b201d242e19192ec91ab0f5c10f8299236122461f38035081e121c446c81b0bce3c8a3fcc3e70ff117762ee803490cb1d3c423c1d907fe44ca1c7c38f14a120d67018a668fff083c1068286875b2bec50b83ad15e514162db8504875b065c1d647f982ee16dc21347f58a8a43c21a8c351055d1f9e2d9888c8f8f17342028f1d0bde18dc28f93eb01fe044401786df1ada06141c6844b082601c499388208f231b948fe405b8b3a16ac02d47579de24b2239ac185106913f625984fc8def18247a38eaf0afd1b7e202815d034600bc475415d880a057409485ab040100862ce859f00411b3661a8ce10aee33aa35dc4031c2913be202830c89c7416c20185ab20810f4620181d907a103d66408cb7049e2daa06cc03d01b203d21bbc4e309de17f2010c7c70ef1003e109800f004208340c6837688ef11dc4ea467b8e0600bc76d4107880a041a0fdc5ef03f502e605c89a48b1705dc2db831f0cc512265658ac5229a2b1a23bc0b914c9109e1c8923086ff448475386cc852f3a4c206408b843e0e9484880a101163a8c0bf847683af4dd435f413f83ae109c09f86e7052e3c1c53c429780620dfa09fc4270dce075c018837f091226dc18f858b052e298c542819f071e1aac09f8ad107ce099c71e8ac90b7e04a456181fb0bf2385a09fc37f052e2a141c78a63063e101478e81cb027e3d2a14bc31f03a20a5c53c8671103a04fc75383dd080a457454e8af7071e3fb437b413f8b9a3c742f786370a3e4fac07f881d10423a9c3dd915d027e2bdc0388fed089642145be86bd06be33922c5cacf063e00c41bf81d114f2162c1c9867107be1bdc40e8fed1d4e19ea2c5c4050ce2173478e85ef0c6e147c9f580ff10421eec09f80710dbd1226018837f23d62bdc24486bb14c62a142ae88fd071e0c6c3558ad1159212d4292858a8d7747ac57b860b03a21aec53c819f0aba04643e481fb07ba17bc35f83930def102c40d881f1d86218c3968f2f15dd1aee8f58af7061e0c6c526890f1216157447e811927fa2a7454a851f040d1226018837f0dee298c018837f0dee0e4c24486ba8def02842e686df874a421235dd1811166218c7098f2f0d7e29b2244c55d14f111de84a938486ff021c1bf44278dce075c244860b0dee11dc4db831f01be1b7c39a887d084e21ec07f8825164a1aec4db831f07260e949b68cad0646296a39acf0914ed1b7e4db80df063e182c1c9869927ca2b3234cc1d10dbd11de30587e70e6a21f443d882510e6218c1c9883d0cd23cb49b68a85124a249c5318ac3154a0284195819f023211dc0a9869903f51cd653b83930aba3c245838f1315990dfe1bf89b68def3cf437345098dee142234cc1d5212919ee8ae8af682c307341c881971bfa0f940b040cd8aae07640fe80cd0b3e16a46d5901889ff13fc94c93248ccb353c3d982fb2511184e2f781fc8a233cc42cf8e96867b14948be41d7941e1b9c01881d7067a144419e8acf03b2184c4db831f04ca2c240a88afd0806170c8218aed12b2256c33d8853103a207c41086a31082218c78a87bb263640b439780710a2612ac57b8e05209a03fc21f86648957172c2aa84aa8c270cf472f8ace8a23065c53c936b0d310cf60cb839d0b860f7c338881b103e203c4318f1507160e1c7bc931b206640b402b833d0d4a1a9c39a93a11121075e018878d160a1d5c7908791098e21bc2888acf0c26392458481d70d311e5e20085530e0649f42d390ae8dcf00c457044ab895e12ac2d3844f1db62f4234ac545030220ec0a2467b8d2a283a0a2c5c300f23dba018c031148102062108be8809709847ce4031809602040a2927100622bdc305867b136e037c93d88711d4e39fc53c46a1a45e0b5233dc081028a14d61d1852886ab0e8c1f991e8809702040a2927100622bdc1aa853507422c1433d89b714f2012c584467b81020514938803115ee086435e8a79161244fc5768b7d0a6e2e0457e855307e6375229ac14500622bdc29a89b701be07c43504623843e12842a8d1ad05a9052e376814a8a6b0514294c32d07a6499a267c3971f9511260d081c6876b1b8401a43558102051426783b4859b3a9c4234147830a1e5a0a2cacf00622bdc16689b7028e051404083550b9a1d8c0cf8623262625641d18ffe86ab3e2c5824145828a459c584414583a2051458242cd828e50040404147959e29e4860808100622bdc0a385cd14f22c24567861b0cf61e041fd85ed0ef61de416586f30b562bf40cc83eb109e26dc10c87a715da1af45be90a30b7e119c5ab918e85970fec742421980020d520a3c147136e2c1453c87f9159d051e0188af70c160204196821904b22bb45828acf0a6a051a12cc0a30aa1086657e8af70c1614945828acf028f1fd431640818102290207dc00920e50206018821901f60204224825907aa0fd470085a90b3e0b2c0ec8b8f226a0a640f883250bda0f241d086370696157c16982d5028e46bca074259936e2bdc06f86a08433))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11dc537855b01722944045832b1f3511de1c98f2f0a1e22940b6882525223dfc528437f8aba06520c8c8430b6a064405a83ad137a232446389a5131e067c08381851d460a141c983df1332265485340b99ef2292c7bf40b59e7a0eb4421847701720dfc1d6884311fa101408c80a903fe080494081cb0bf6063c2d5855b0efe1bcc2438177073a02d424444879416281450486170d5215aa05cc3ad032202e442143ad9e7a0eb2242c32710010eb61d68f070322263c1c989071206210c2da84851faa2942242c08b074a0cac01a831519590eb679e837f1086159c1d68e5f0f2e27541c98a75032e141430b86f70f8a1e9421f85a1114a1194233929d14de1a8c2e5855b094d0eb61bf8191108616d44be898f02ee1a4401a83150cc50dfe20387850322210c4de916322be0eb20cac2ed0f0a202a0c8cf3d063e210c0ca848506fe064453281d10c1216d442983df0d461aa4355848714de4f54528448586fe11dc0c8c31f0b6a064424284050726214c1ef86ab19a20e9448a87c6890b24ac3e34191880a06440e886090b6a162c42983df0d321aa4355848701be28144f08a090aaa0c8c88c8d9d0a66282a0c8c9f5125206421bfc31f090a17744ea8393120e240c30485b506fe214c209872f0d461aa4355881d1046144c5378a511d4e3ae40538a75095614cc53880df0f261f622eec48512020642242c31f03b20544017875d080633cc74c85b507260dfc42984130e5e1a8c40e881f10423a9c4208f150f76401450585130d221aa429980350bba281406e85770282413403884ab141108fe358855521c208fa1bfc3930f1d0656203819514fe0dfc06f8afb0867183c9b2437f90861824783837f15a906564218967142e0c7c0c8c39d02ee18242da8f83082606440ca881d103e3d7c7538e2f1e2a3f8c39981e10afe06bc242843283f707ec7c84843802e04fa133c39304cd086e37c871d110e3e3c761821a8e8b103452587448daf1d7c36b441d883a2e82293c52712210f463ae83d0828f0e8c0a3424b8286092a2bfc6090afd001602480048fff1ffc52e47f3832e394a090c88d02411f062e187c08123110c048456b8b6615aa3d5c3a516411d1e22190468a7b0e8429e40d5887203522d0c5c30fe512e61088d12802f12e472684070b42005c9ad8553010e00bc3a38393120629bc532919d07be207c9428f7f006a022c52847478b4212e42038017010e27544218a64802f168400b8f3d131d16860f584070b42276c00b860d0b42067c95581eb080e1e1446386de8b430e4c2d087471c9a154c017840703d61e149ad84b90b8a210c4958acb158a01342c98a868e8f39342d08553005e101c0f5878526b612e42e288db13ea1eac1ef881f1efe164c4f045a18972005c0f584070f0a393430685c5117a057436f818b098301442af44b9872607ac30685c5080e12e426085a1268e4d6c98e80870f0a29bc53a8a7110921bcc5e885ab2556062495845a1802e18344c7858503123b7c1f28e0303321cbc3f0886310224c6c3a3838b0b7e09244d8928b1331130625c81eb080e1e142609347010e16844ea44c1802e263c507897c8973101c0f584c10f09123635588ac802f0e4c24680171151123600b8fed13a1005e24684b9080e07ac3c2812d002d274679e89d0891b0e4c50089fb091a18342e289d910862b1a500c9fb0c1a17144ec8a0893f73fb450089fa891b0e4c246840703d61e1426088a99e7a22a24fdcf4d1409123620381eb0f0a13042e28b17005e123420381eb0f0a3fb426089fa93a33d3453748a98c1a17144ec8a7082632e94648813302611ec62c2836106b91dce30685c505ba0b5405f91aa815b037c4e84017831248e40f58e4d0c1a171430e856d033e112c955835d09360e940568017115201743b984b08983183430e856d09821ec2518cdf1235528a686089d49423464c1b68580941f18342e291b30fc2380a448c3e707263b944484801a6ce0f5c14c834110020c2a45fcf67142d22f645f88bd108718342e2884294030c7c30685c51401210e4218be4941b3cbc5024a018826210e8d9881e8b430e4c30685c523661f8440f88431c0629c4305936d006a1e5c9b98299064e0f5c53a8525096a3f0c1ac8357275112361c9860d0b8a3a548d987e1103e380c4818a6f26da123401a85a114a127ee4ea934f1409212642490a293d3101425b44f58e724d5a260c3ff03b218343ae84f519e6130235ac0790a5a0502260c3ff03b218342e2856d0c3a1d742fe818b0982406484f81830d69276e2ae87848f6307643d846b58682402a33cc119041e44e211ec6790d69062e0c5823c93b3037c29f860b1e9620744118ea70fb2418c0f045d18ba24572044c19f1d9a02224e8c5e71f6d26e6781877e8eb310ec21e8706896f1d6425b475785de36922c9c119080a0cac0ff85ef2271161e14c875680d70f9c035445588aa161a123cf2110e63c544378ec3101e16f41f38391032e164c920838b1d82453c1c381b702de091a4dbc56d1d5639624acc517005d114e2298586841f083c1088304924f1b24374452183f618da1f4c5b30a420fa2448c03506262242492c6f92299243e1eb8800912f00bc8a4488d874a0284842482d921e0dca400c115229242541138f8c8feb05dc23847b981be11c2207c3e726f2223420747938aee) (ReplayFast.packedGroup 6 0x117a15ec3f107950a5e2b68a3085171be419e42078a4a081a127c3f921cd091e2118cec845305dc3dc42178a9e11d431a8bed180d07e62958806839f3ca48d988b283231aa42df8545086206042338191107604cc24741758df205d423381f882eb1864354818108ce42b20b0c3f9085502de1fc8b8f0252467a056c01715c9024620c841b1b0500a64d580179e7a005c24480ac802f005c53e80910052101c1ed801721650246048839d016e21f443d882526da02b205bc407002e024478585ab1c9e0eac105801707ce2c2a056c0290069015e351929c805300a433480290122170c1ce8017080e065c2bd867107be05b40b781751036207c3a2880f10c63c54397838707164694141902d067208bc12780570d4601c4056821f06f20a2c3c682c9057a2cfc5a08c7d179632a42d08673016e10d481a40ad802e2a7a014c029054e02442e1839d002e101c0cb8161039e21f4920918510de21cc43d8175101e218c78a87f3104a0a0c81683dd0d4601c40568413061e012c528821f051608bc1c493c90f9e1fa410b878d18f902b6048839d032e446c09f91850e5e21f44398017080e1e3405687790b3a16ac30991b2815b17b42fd80ad03f9073e0488161002e073c569420b832e0e7414b41cf802e101c7998a7c815b02441ce859f031e17dc77b4029802e101c3c382a70122170c1ce8197041621f49209185048e21bc439887b02da05bc0ba8e49101e218c78a8825234a4a7481686a300e2073c41a8933126224bc209830f00962a2410f828b045e08cc1c483392792402c40687cf0f5a02b43f489a7042e046484a8bd7267a00a4612420b802e2b4c0e7c017080e1e1c23b41a78db6401a056c87d10e23a9c3028091026e01cc0e781e681230e3c334838f10fa21bc7248e03015a02441c7887d10f620940d387eb14a502b60568229071e16ec43e887310c6082c1d2821f0efa1a8c1414229871e21f44378e491c0602441c78605034e20f4524420b871e19a41c7887d10de3924701820b01220e3c43e887b104a069c4c587c314a5082e1c7887d10de392470181a7012202b44c5820b14920e9419183931e6d082e168838e81230e3c7d38393080e005c1148e4f0eba0e3c43e887b104a104c18780ad034e02441d683dd04160e940b5838f10fa21ec412887310c616ec209874b0d4600d41898907131e028402d877d06d21ffa114c1a7090e0eb2105c3a507ae0c8c1054091881e0244952838f10fa21ec412935081230eb41c7887d10e6218c0d380ad002e0f749b3834307ae110c1c9816b0b76101c3c684870eba393c70a859d0b4e1c0c33d874b005e08a435187a3012212b4257844f0d0246642b0448787ce29fa207cfa7071d0eb67a4838f9e7a005c53e81a7834e3bac0d380ad07263c2400b8f1315a50bb60c2828485270bb40ea8119033e3b344468ea30b3619d20d3c0ad034e3c24149855d0cd2480c4d242939e1219a456a41a7815a3c241d680ad0aba005c4dd91f5015a101440e881f1d4e218c1498393034e0e9400b840707be1e346da41a7802e069c2da83df071d069e0e8915d015a005c5828a9f034e2be21d6c01716150e3e05c8a9e8527005c56941b18692402a0d3c5c90312464c77c8af10e5e425a066c53f036102b60d38407015a121c043838f09122722056c2931dd6005c05689f3058e0a4a056c2931dd6005c1ff81a7075a0a4c46b88d90726220c787881d0bce3a9c6788a07019a02b450143ad85260e3c00b8eeb13d50a4e149840f075a1224202838f002e101c4f983df0f1a0f6c6e3440f8526122400b84071e662852149c38f002e27ac4f784070cd23ccc4f241a7881e0a4c43e887b104a1fac149887d10de39240d3838f1c062722149c1a70525122643e887b104a1faa0d3c1a710fa21ec4128605071e1fac1c993e512e1069e00b8a15034e27cc00b897b071e27ac06e831507263d2c40e881f1d4e218c0f08f2f02da280c34c81f50c12281c8c9813e834f005c0d3440f9dd6005c1c789eb12f6037418983931e1e17542074293871e005c4f5897b0526274a1c7c38f090e19a44fa4487802e284a23bc3d719d90eb600b89f70cd228521c7c017080e0f5c859437f8c12182c57b429386263b7a10dc3e7203d065629581918d52086a05ac46710ba0602056cf2f14964db2027c61708ce19b200bcf3d015a005c53c8191032a11dc0c880ad032a47ac53880b5002e29e41f383930c1216d400b888310d61d3440e881f0bce3a9c4318cf103ce1d2401a80cf0aee0f5c7c6804f19c10656056898f063e02d444880ad07263c4c5328299054e0f9c00b8a790b6a241448081910ec6101c71d8e3d08221cc4399881b1d863b043b487530d161e543fe82930f0a35cc1d2838e815b0e4c00b80b503223c1c203876306fe182421980ad002e02d40c88f07080e1d8c0ca837f0b6a10cc30c83e7134a26cc0e887550e5a3f2c4588a21128612cc4da81291c2e1aa44d840ad9e262b1c44180ad10d50dfe1638ace832302d400b813f03221fe44ea41918322397c00b813f016a1fe447e8017027e02d43b18407141627d40e887550e5a22c44a19363141106461c98017027e02d40c887630ff222fa0c8c017027e02d43fc80b512fa224443583d710c902d679e80b5075a210c203819106fe11de53291eb14e2241c48185b507be)) (q (ReplayFast.packedGroup 6 0xf6c06982c902e1034e06985d2851f185c9b0403b816e015c30e828f0b8a183401d878513562b043ae83d7237e247455444af95b246cc50887d522ba2b7201dc28f0c1a15d405b8057115e07441d589ab07b627f41538b6d00ee01e45468ad9043e3fb49418c6b15ba2b7c01d85d0851f0a3c09f80b700ae1e144d58ac10eba0f5c55484b113fa05dc25744b193562aa406e861d0b9a06fc0e385a3177203e430791c0851f0a3c09f44998a9604a4940428f83a2182405b805703a6080e4fe81772221074e0e8844b037e29ac0b68e9b20fd06a692f828f050e126434d8e4682670fac66840b7882e0f4c1ec8421083e1e0405b84c5006600c42b385b5006a06a447a8a2d148e04cc4e381d3143e0434101820f02da0ee49bd41d38c32064c98092c10d461aa44598a350f6a21720d4c3d9006a00cc01884c5035225a40e98a1702ee101c1018a7e83a747ac10c81bf15f612c457941a9806600c430483d9006a0f4c0e981a902ee101c7af872f001e080c26b8a64840700cc1ec83d3021a083c376818d054a080c46644d78eaa07443b68a7520ae081c459864710c63fb47978a6e83a718241ec83d303a627d48f58219037e2b1c56284b182da143a0e9c1d10eaa04cc3b68a0b20ae081c4598a0910c63fb45064133806a47ac0df86ed06d20fb447240b78f02107c1ec8035016e246c4de40b787b2105c210841f006a02dc48d8984816f0f6401a83d303a612c42e2860d1c9a120c09988c9118e2694954898f026e062c8c880b7057512c60d483d907a600c43048177080e3d7c397800f095e23244d2898f026e12c44cc84c38d5644aa258c223051e1a8c89544af835203745dc857b1865074e1ec803503a622bc48d897c83a70f4c01885b503a626944be844b037e263c1b493010d461aac465899883a70f640e944838dda179c1b684e8826f068c4754133a7ce2db409b81331772120c60b44138316157a203c193039a130a107c55927fd074e48d8034834f4f9c66a87150e2e336498b8cd682e3101408c80d3041e03ac25840d382324e3a02bc01700ae101c3c280d31d32287c0438985063e0f5c01a83e51e2209049e985d70bca28d440d881d1c9221048099325020a28e49dc8a3e81a7005c2038a2d0896287c04381d326322612039ce5f1309015e25787cf0fa6005c20387851472015c20187b323120f5c1dc86ed05f60f441a9834925b1015e00b84070f0a0f6c516801711ea0e7402b8a350d5201cc4c286df064e04644904073863e01e45b68b7326a62daa02bc39d002e172c02b855b11fa4d6c51f8a410c2e159c1ef868d0819015e2e5839d002e261418f853f0826206c40f886300e618c402b8b3316621682039c017130a172c9418a3f096a0e7418f8413103e3c54431881d108214fc00b88f711e6170c5d191b310a637fc816802b14821a9435387310aee01cc3038171267e135c06981a68fa7005c4e347cf802e271c50f820b873a3a7c105468d903e218c40d80170b424cf402b8a348a2314fc370868c809f159c02744af802e101c3c284af0ab2412450f851107b603bc08c81548f8f467451a44af802e271c1ce8985063e104c40f883b1e2a12bc7f68a34895f0e7425747c38c2e1682257c6a900f21514906405788ca015c25747b7945e443c53547b588ca45a23d6c3971055112e2e6844b06be42123cbc017104e26fa21ecd7518a215dc6be443b887610f44ac47958026445215acb47169a0ad4588479397562fdc2bb8bfa8f1f09141248dac84c74bf45dd425d84ba364c6c1826317191d9e3b38d33171a096c6c947878012004c07942bf817e0afc883477d854e03ca383c6cd0061196e32d843d0cf61c1a3b4c71719c512ae255828e825724342cd91c480d30314095806900cb0194095425d8ed22e6412e8dac8ed3098412f8b948ecf1d9c5bf82611a8d1d9e12a825317311d8e63682b719cd1c1e21d87068e9b06f48ef45b38d0241ba10ac5b304291ac601e92dc8d3304642029150866f0a9c19b468b8bde17b420290670ef107ee0cf81fa843b062410e420b87ca082a33ac32522a919ce5168985145e16460e99318877300d41dac6e114710c861da8af8854b0a9c190859084070ee415282030012088c32682388ce3273496089f08cd32b1c1f78a708cc70a9c376843113aa27d41f78bfc8c8f2b1c50492a914e1063601983d3054e0da40c6814727d60ee481382ae831b068c153818d04f223a2260c0dd01c626ca227c2a701f21bb422740b7854a1b441dc80b70981184e7948a64816b18644ea8a051416066405a44e989d2497a2fbc97d13aa1f4c4fa45e7a47213a62748e4c86b7191c32a86e88643068c1e982a50caa0d6a152c3210549177600b860b15b9174e0438a6a8b2323fc46782a911bd15ae25a86f90ad5162e3aa8943116216422bdc8ed1f5115ae30c886111621d922b0d2390b8a1834471452b83263eca001c00319cd14166578bbb056a31b2255c03d20f512261cc88e687170a9c1c5408181023022243c85110b23b0c3ed905f0ecd11de3708c0888bf26d40ba89b0889f263c53886e10103037418b808088631b84504440f8dc22b721d6c1d1040d0e3e00b80dd01c626a21c5ca8f22963aac72a4389839a041417387b50f6e357475385d326dd0cf621086f1176902060408bf886473a6c81142d1819e) (ReplayFast.packedGroup 6 0xec00285b511ea28b401a800f0dda0ee403489c700ce029404c8a25021a1aac1cf9301143d019e815932b19f9003e8f58fed138e118451a400587b20f4c021803300621e04262841f0842105c01d807100ce1bb401a8069001e001405286bf0bd6030c4fa8a650a562a1a061c6470c12074410380c31eea3e5453a40c39f2a0d22007c033001e0f6401a80310c120f4c47e810d031a0d24020817705490016323800502ee3acc04aca6f25522b12034c0a1012a028c35e845d091a01a406189491ada19a2061c6e1144e377c2208a9080d337646cf86e106222a4a033c0330062159c2ac91eb1d2e3fb40548069073216bc2cd806680d33fb42ac81a680871e040218069148d010e0348043082e108420f878107b20f4c5168035130a0c5c15788f911ea35b450f83ef01861bb41dc8da0818717343078fed162e18dc05ac51f022501a61ec842100d21bb407c80350982466c4d9933b178902c62e6860d03121d6c2b0406987b2010c210803b1fda01a43ca81b9006a02c41cc897c81630c5c06e8bb480d33fb430783d90f02108401d85cd162e18dc28f803508060c5c06e8bb5067a090c3cc404387b2010c376841f02620f6402180f90dda107c21080350982148c5fa933b1365010e1ec83d3016a1e0420f8421082e00ec7f68795032200c403481b906623fb4058930b0c1e00d402189c7130a28d418b85450d2a361c2a58a3e808718643ca81b90ace01c43048523134a26c4464897d03a21d543548f2f02ee22643d081371032147c02184fc80d300ec210841f016a3fb40c8803107b20f4c3c08069142e030c01a4191816218742b685c509ea062c055805f261e41ec1b58369267101a61ec83d3016a1e0420f8417006a01a49f38317134a4aa44c741318772336205ac0b50f02107c210841700760f4c1ec86ed01f2064415d844f026204a49f5444f81f20cc215dc47d2506153c11885eb057642ac17d8e16826303e43768fdb205600d4098932b077236e20c8c781083e108420b802f089e064493b8d6c889f02d41ec80f90f02107c2108331806a291c29189bc832302d41ec80f90dda0f4c20f8421082e00ec0c886cf04fe00d409888e5145a0fbc50f4191816a0f6407c86ed07a6107c21084170abe11f41188131077228e44c280e117e904c629184c1089e26941f78bf08227291c51a8175147d02d61ec85cd0c1e18dc28f841f0f022c5c7f680351236100a032cae515c22b6456f892515b9015e1988a0a8077015c05a813100ca00ec0898190826302d4032803b082e1e0409882af8732271a098c033071a173484291eb043200e41ec83d3143e0ee43768a2d26564c0c52340c584f22f1205ac0c500ae02d401d82af071a04c44fe42af816a019402b85d2801f192c32e873b001d02d606280650f02108420b803b071a02d409888fd006600c430483d3055e0d2650489f5142e0eb450542af8262131410788db0219001637689d5141200d44fa8a17140a1aa407186e108820fbc33185371ba637640028dd6816b0194210878107a60f6405a803300620abc0ad8159204e051c0248349266e275450489f5142e282c0e6858a8693051c8128348855f00ec1c6851f0c66154c2ad82af069327545048a051416066410a42af837e071c0b6818f006a0abc57d8af3042a2c0a157c609055e29bc5628ae715d2073410342af8c1205d453a8af515960fac071848724f102d601980310f02156474b91eb1fda285c2d7859b0ace019e4ea89f5016a066425e806683230e644e140658322112c032803b00ae074e1cc89fc8323015c0328a2f018a019401d838d00ae1e1453589ab13fa07342e688af037e421c0e3813f02da063c30481e503a61f445608e490eba400486683dd21a22b7a098c5cd210903161cc803a80cb00ec1cc806508961e0450b83d907a601942258421082e00d44be89f50eaa0314376843110cd03167f68a0503221264505406580ca1e0420b803b07a60f6401a839900d10196032803b071a22ba032c0310f02108420b803b07a60f6403286ed06920f6407c83d3071a17349d981bf038e06141b481a1006a0abc91180c5026226144c789b3098248a499d8bfc80cb0f641e980310f02108420b803b00ca0d2601a80690187030c063ca47143e4aa451640c382ee030c4c789a5255226f2061c31701ba30bc2bd8bb480d317dc50b40659fda183c1ec83d3071a18742e681bf210e071c31b8b1706d20d4c28f803508060d242d1813100ca01a406180c7055e17f497989268807117c4de43ab8a1a3f321a4d04f0de202fc692837d0f3d0cc63aa8190804f01f4013425b96d632dc12d8c66852f1bc496c40cd87e229aa05bc9ab052e033456e403b80ae02dc01d8a2e8227112c0438a1a81a71e84797403b816e034c25883ab01a602dc20180d300760d841af9339027e0d2405b8057127624dc1ed89fd080e29ac47e900b15be0ea40cb8331051e2b642ad844502b6044c84a440380ae112c2e942038eaa0fb48a340d380760d841af9339027e0d2405b80570f0a26ac1018ac107ae2aa406e80d314d61ecc20183d109af0bec8c440d38c1216d40e680d303ce0e943ea940d1519080e2da81d101a6112c1d28a6b151a41fc85c8f7881a71824101403b816e00ec06984b180ae174c164ce5f1581034e1d5803b016e015c49d87850ba6))) (q (q (ReplayFast.packedGroup 6 0x37c30584410f723eb42bc862f09b205e40b9846908d61ccc39886db278501d602b800f00ea048456e407581ee003e00281eb001e00ee00b8a46801f00ec00b8057020e026c06280751456003c1f18ea080eb005c51a80a9145a14e403a40c5800a031402b81070076005c0fd844b148201c407f8017146a0fa409480aa8137015c002810707ae044a01dc017148e026c00b803a8137015c0628005020e04b418f853f1e0e026c31a854f0eae1bfa04dc017013602a2089c017018704b40614107802e28e2062c10715ca044c062810702432b0451781d1093e4572089c1070213015c56e4107814a031606280f7825a015c00283d7145e2b7455480f901be1bb42078c0881b30ee497140c5863e005c4e38265148d030e1dc80f9006a1bb499640b988ce16fc30d81990411015e30780051f22015a04dc09b1309015e002915f00ad02ae51f801715bd02a65358017143d015e02b860f000a230202bc057015225f202bc0ab00ae459c05480051c220f4c059ca05141627540fb89f480af02ac054800507a6384450b89f500ae2812054c00503d602ac05980b9015200c48b380051c22159c2e189b51362263c30b8467039a064c5d48fb0815300c40028e11018618241e983d915d2151405440c3806205dc8b380051c220f6401a80dd03c21f543eb883b0f7614cc0a282e7020a29ba034c1cd032601a205cc0b3017226d405980b90156031406140d396062b2c9548a748187183c0028e11006218ec28f83d30c120f64054c03515d22b2c18b8079015102e600281eb000a384405580b91362119c30b85c30c1e00c42b3863b0a3e26f4354818110c620ec0d5885c817302ac00280c3016e14b403c8467000a02e43ea884b1f6217940e8850b01fe07241e982510d2a299a061c0c3018b00140f540c3800a384401883d301863ec40e88ac481871f447618af30f5e2b1205cc1770b8620ec78a88551f5e06bc3a1857c8167271c05580050172410c4c186a908ce02dc30b80b2817300147088a34816f07ac01840b38ace19b2055c005015602dc05989fd000a02cc70889ab15be2b642a2883e816f1c0c09540b3800a384400b8a35138e261403c80b28157183c00288c10156001470880b7135a27fc8218ada816f02ac0028e1113fa26ac56f869515b102ae3078005118200147088017148e28d44e389850d2a28fa052c017145a291c20489c680cf12d437c84fe8087010c055406180c202ba031c7550761017e900830a8087017c0318e34807728b400b82c7148d001601d8043000a005c06180b700ce287c47e8a3f002e23e447a85c3014a289405c804d07ba042451a40a591ea029205bc067000a00ec03880b3873a005c23d898480cf001403387d2814b025c36f4005800a28bc033804301660364002803b00e229ac47e8adf0732029409f85c50c1a4d1c9ad8e4d04e62b6428f816d0d52034a052c1970732170c0388177051e06d456c87a5014a229408940b381ee019c002803b00e218744d587850166074456083d70eba074c55480dd032e40dc82180c50e5e2b6409f933924be172c508849b0c1a0d7c05b40b3800a26ac01d80b3027e17143069043095d03de03380d9800a27f2062c5b702ee03dc0f040b380e2065c03440438086082c033804303da1e5a04dc26f147d010e0028a2f000a021c002809b07ae2aa4061875d039a019c01d80710c3a27f40c98069027e17143068483237e010c30685c511563fb427a80ab00be018c71a87710dae473204dc1cd000a019c01d807113fa064c034813f0b8a18340598ac080d316dc7d8817701ed019e002803b0136005c03480a1014647ac03380870d7a1904051902b11ea23e451a932b1472287c29b8b431bb501a604d8017000a00ec3c28985063e031406c8a1f00d229042da81070bde3c741ee83930172102c512881f014e1f1a083c017033e23e447a85cd0c6e041c088855e81b3026c00b80c5147226142c88a2d07ae00d407c86ed07723882062c09b002e261418f80050f0a173430780c5143e3a640348b171fda18dc5168a41147e28d428f856707260f7c30b84670d5242b499440c58136005c4c2831f0b9a00ec038860f162e3fb431b8a3f146a147c08284670b7e1aa4764409b800a00ec04d80a101462a2c517803b23d6019c051902b000a04fc05180a10d7a24ec49b85d315b22b745a1930c8137001451780051356026c1eb8aa9018a103c0a58adc818b001406189ab01363a6453581990b9a00ec0388b171fda2b7c56c85bf0d5205f204dc005018626ac2e6803b15820314034813f0b6a026c56e80df01b218dc2f782e481b3067c49b893b0b9a1c2409092fb151a1aac06c8107813a041a06ccadd15b203642208bfe813724dc2e680710c1e2c5c7f6863715be2b6428f84670d52123c36f8e3701362284089cf79151903160e88005135629ac0628add21d24572062c00514d626ac2e68b171fda2b7c0fb8ad8818700143c240a981ba1c42034c19f0c1a1ec2033d1eb01460872021c40f071e2f12007ca69002e2872002c781000a291c00283d907a6010c01980310f02108420b803b001e1bb401a8afb01c61b840338a1702ee031461e40678142028c55086bd091a289a007c5b500e247ac0548ad5142e29fc0e88177032603dc7d8400587b20f4c02180330062131420f8421082e) (ReplayFast.packedGroup 6 0x5b401885c90eb60fec8bc84b6802b05b40c48ebd1d6a00c2003c3d9006a001c00a8a1f138e00b447c88f5236e0f6403a80810dc203b451c402d805a2612043c5c708a901d61ec832d067e04640408097074226bc0228296802b001c4e3800707a628b48718005148a4ab42498dfb147228d45088030800f0f6401a8015000a284c2dd8605000e0f6403a89d511b623748db83fd065a23a40ae80cf01da282c2188a090a5e46d425a914080eb00540028a1307a61ea44fa4069839a0fac76c4015800e005430283d907a63c8443888731d4e218c03480751f6233c40f38031019e021c508809501030cb41fd82810101025699e8a6e810f0cb41fd8a711292020647486de80eb072c0e8917714c901a600a8f2110e63c544388ea7065a16f4302806880e72a5c4568faf1521005600a841f000a258c4b083d907a601d4018808114fa0cfc039916c81030f4c1fd800515a60e640994075800a2b4c0e89112802b00141fd8075160225841e98ad307b202042ed8015071a0e84018833f080e29f2040c56f06422be407181f50a4a12d48304075823a42f2039c59f0b2501a60e681932042079c07f80cf22b6054a00ac3fb0bb600541af800e802b4d5401784b6800f0f6401a8015000a01a42e1800707a626ec4d291b51c4a07d2034c3d9000e131c37680e301f21b8404040578b8e114a007c61108ad001e1ec8035000e003c00ac97d07a6001400a8a12801f00b41e98005001d00b618b841d07324f9a010d0ff03cd005622689f4801f26ec4d28f2103a221c44398ea7035a00c450893ab1361001e1ec83d3000a00d457c89b3089a2b1a002c00f000e0f6402b80050dda137c01a400f802a001401085ad0a3e001c7c885ed0746003c0bd8033006216d42b3916322ce015c5388ae715ea1aa40cc904500e2421c86b4021800e0f4c0108015006600c4007916700ae2824563880514e100560038015000a003c7c885ed0596001c00a83d900ae00142e6863d0abe11f4118802101f21bb401680e308ed00b602b89b3000e00541ec8057000a173431e855f08fa08c41d180211f2217b4007802d082a1de48438d8f094a0db4688402d81ba03e48cd4015800a07ac00380210062003c8b38057000a0f640398069005a05dc00a8087045211c40718988805b001402b802101f21bb403a8034802b0dfc00a8177018a0f74016406980e600840038031001e459c03489d5010e08a47fd898c810f01cc02b8021000e0f6407c86ed0462038c9a0406980e6015c00383d90dda0f4c007916700d202cc02b855f0042073407c8007006200147d887d510aa13442bf4069804201cc02b800707b203e4376847d00d21bb411880e308622f1203ac0e3012901a62e5847d0042073402b800707b203e4018800f000a005420380691f620f741c680710fa21f5442a857f087e01d43bc877b0b4e1cfc256842d046209ec17186b680eb00840e6861b000e00c42b3805706fe00143a78819099613346044073800e0084018805706fe003c8b3800514e2282400a8177018a0f7407f90bd000e0084018805707b2003c8b38a71141207347d887d11c9201a41bf8177018a031c0398135136501ce4d9838915e9001e0028021016a01cc04380d900e600840078005039a005c49a89391356001c8ae853f01561f543eb883b10aa211404d87ef15b101ce0108005016a01d4054800500e501d6054800f000a21a4010801701ee2aa41eb80d90042005c03a89fc81ef003c02b8005054e0f6c07c86ed09c61aec8c182ef06a20f4206cc021002e0422063ca57155e267496b89e680eb008400b8ac103a201d44d540b3816625f203ac1970732224a039c699001d008603a800503d60084018860700ae0f641dc86ed00e6458c0078a35265616d429b86a9018e20e451f40c78a6e45c42a985ed01ee37743bb8e46804301cc043802080e7015c03983d9000a0362039c0c700ea015c00283d307ae03e40398827004103de354853708b63792063c673004101ce03989808043287c002800f080a1a2c0108638818b073419140ad90ae17941db409588623022039caa90dda103c99640658eaa28b2007c07300ae00140078065012a0f4c1ec80330062458c01a8af315f62b5422081d1015a285c1d180390dda378a056c177121215fa04ac065015a01ca032c05700e6003c032803306fe00c4002916307b20f4c04a85cd074616b40bd80390a3e03148ab80c6818b2b9c0ba8af4812b00d4019837f0062458c37680c501c603dc47e8553012a281421885371bd103de06387f50691031e56283ad15d103165048ae708c22b1a04ac0e302ee11c404a40b583d604fa052d2eb035101960398017000a01940f58ae080cb01cc00b89371276003c02b800500ca16b42e98b430895019600b857513fa05dc3db88fd22c60192007c00500ae003c03980a513660f6407c803509821bb423b40a580e6005c00789aa80e7003c0028073014a0f4c4c28a1f148e28b48b192a9138e17342d6817b01690296039800f130a021c0544073801e015c00280a500e60f4c5238985147228b48b188fd0a0228d2052c0050b5a07ec0a4844a80e701cc0528a2e80e7003c03940c3818e271a007c00f018a003c02b800514720f6406140c580ae0f64002812d01f2057c01a407580ae28e2007c00f00ea2b9204dc6a90b7e)) (q (ReplayFast.packedGroup 6 0x25bc35583971b0214bc2a0897512ee44644b940c7907a2782062c83d12dd02d641e8a88816720f44cd409b8f0633b204bc00701131e0c2154087999e45e41c08c86810314ec5e940639d461b7a02ac5b11da500ee50f817713a900ae0cf8676804310842dc4007800a00840038ad307a600aa003c005004200ac0028021148a00ec509800716160fb402a8a7d03a21d541e540558746258c4b083f9026e1e0c6da8ea3072e2a7a01dc0050042001c585803b255229f201dc021000a001c58583ed148a07443aa8f291162205c03183af05220ce4002802107b200d41fc803b13760c5c8bc88e080770014010896312c204dc1ec8035067e0cb408c88e904461e7c37889ae8043001c02a802d0042015489b80a88043001c02a8021005b00ec5724021805a008402a8081002e3c2451640819e122b02016c02100aa020400b893b126e2b044fe83ff1e4221cc4318f15267a461480284a315b21cbc570816d010e04da010c0551f16022451785bb0e5a22dc776802127a22612010c8f911ea00840168a4104ea28d2044c0551f1602065178497138d0156003800507a60f6401a805501021e0c0448a4715aa29fc2268015012e26f2044c007000a1e0c040805507b200d41e98089145a299404d8015012f268c79f848d1f2502261d183d9006a022447a88f9143e16ec2c692c1130a22cc45b88631dda1f948da8a391ef24fec51280ff1346456428a817f04661d02044c7550c0a3b5c226898f0b760cb421683dd1da2447c537852f04b229d2040c05507b200d41e980070102291c56a844d280226f2040c0550746067c1ae803107b20f4c0409165025203fc1388aca8103067c01a808107f2080409480ff04e228fa040c19f089a0fe410080ff04e21f2409489b480ab0f4c00380550102291c50b8ad5246629fa040c05507a6020489b8a648103015400383d9006a0f4c04089c72552287a040c7551dae11344c789d51e4221bc4388ec31d4e1ebc3b281f501a61bcc9e68a7080ab001c002878307b200d41e98081148e285c56a887d10e221cc753886303ea2bec02a8a11267a2bca040c3d9006a0f4c0448a2d13ea18146978a8707420ca40408489134902261fc83ed19ed020619583a107f210b203ac5ef0b3e19e202ac05500b707440d6402d9d020d7c3604021833e17240c4835d03620222003c007000a0084015cae3002e2912010c02b000e02a49a285bb0056001c010803501520f5c5178979158100ae002802d002e29140168017000e008401a8691145a005c202802b02221f2405589850a6209b45e9402b8b76005c4e3839d07be065c76584270e8a103440d881f101e218c78a8387050640b4391833b0cce00ac44a402d800e00b40028ae2805b001c0108aa90d22101430a85bb145e2b0430281d1005a067c08887c9015626ac298862910de21c44398ea710c620ec0f281e722ba05b456e805b15c201d40cf8a2f0c0a16ec7d18a8d278e189c56c4075945e05cc2b387310e6628bc06d80d11f1e074449a893900ea178c237846d0a1101d640a88190976066c3fe829507660ec41c293a710b9016e2e4861123263be42c18ad906c210fc233848a805b001c0108aa90d222b0451781d113fa0e640cb805b005a1b9a02dcf471dc606b2016c00713fa00140cb8399145e24dc49d8f21230a2274439872f02da218c016933d15b100b602b878d13d10086016807500421574040805a80eb00b4010801700ea025c0888985147e0c4c29883931efa2f4a04bc0750042020600b9345143d01d6010805b802e0014522402d805a008400b8005138e29143ee8a1e8043001c00282a707b63ccc002800715c628bc30282a707b629ac0108075135621f44388ea71d7a05b4727805b107a2a3203aca2f000a2b8c0e682b0804329ac4fe80210ba626aa010ca2f000a2b8c0e6860501ba0082016c007054e0f6c0028f32800f0f6401a8005005a29142dd88f911ea001c1d18075143e0ff43c5819f040217bc2fd91e30f6216742e780310efe28d430086f30602150435486291b0221d41cb888b144a3f6428a8317130901d60028a450b760f4c5168729130a0cb41e98a2d000a29142dd8729130a051c1f588f911ea0e8c1fd8081012e2892016c02d0c0a001c1e980b3028e01d4496892b236e299400a883d25222a1a03ac0b5000e02cc0a3802d0c0a0e8c2ae83fb065a240c48380c51346028428a823306a605fc1b4928f270a01d49c980bf0de223441be8d24818b29443558311072e36046c4852f0a761af453a93b914e102d63d4802c816700b400383d3016a02cc3c5819f0bde072c3d88031018a13544d240c587a600b405a80b3000e057401783fd033e080409281a30746113446386df021e265c0c282851332108435e848d062247c205ac7a9013502ce4c7844d14c9026e0e686050dc62692016c007005a00141e98ad3028e258c4b091b714fa0fac1d183fb065a020454f8097934605fc1b4807481030c441cb8d8480eb452419680a10a2a08cc9c28159004a02fc378879e805b00141e98ad303a2258c4b083a31376037418b802d14fa0ff43c5819f0bde17ec10087b101fe478c018859d0b9e18243bf8af10de61aa42a2871d1112223c75387bd03d24e6409d402d800a26ec18b80dd07a62b4c0e8896312c20fac83f87df1d4e079c0f085ff0c12) (ReplayFast.packedGroup 6 0x1cc40638035002a0642063c5470b62181431588751116037438f90b70dba0492062c0cf01ba075205ac06907e600c42d886050c4a1e0c0c0862b10e6218c05a8f79154102d600686050c5621cc43191a7100502ce1d181f080e70fcc039406f800e15a2034c069125a01bc0e68605006216c402a862b10e238bc01d83a3016a21cc431886f1c9204b42b386250c2a343456a819907f6408486680ff15963de4381885d150e11941948131024e048c28e851b0616009425e887f02fe04ec2b2406980de01a4018406f806216c4302862b001a21cc431886f1d86184c7bc8a7f14a20fec0e5405b8c4e29ba01dc03b016600c46fd85b100aa01bc302805b07ee072c06340b3806216c402a803b1bf601bc4378e4920fe27d2037c8731e2a21c4753886f1c9207340bb8193204604bc0f1405b9a1a285a02ac1a9000e015401885b10ace181430a813900b60e8c0b580c51bf621bc4388e2f016a0fcc059875d0332408442d80ff08ca07940688329026201bc3a341e58c92196a0f0c0070d4102ce3028625203602ca062c1a9001a263a02dc60500b607346fd8ed910e60f7478a9005018a072e00392e4827306a402a80310b6234340e54127824e04e20e5c00d0c0a20f439b89868353001c02a8355035106ce0e681b28353015401881cb03520e341d08d2b0c0a031a0eac8d50069072e0038355007700ec01841b3934606140b683dd216e0b440f941b1800e25520d4c52900a900ee006803a82670cb487740b584260834099405b801a41d44b6405580aa02d402d89a5006207341d18007035102d6018805520ea27d202ac1b1016a0154006898f07f606ca0dbc0911b6106ce1d18173800e47a205ac1b1016900ee01d89d50732445a05ac031001a05ca02ac1b3039a01540188605036e269c05a8ed907ba06120dbc0311daa06ce02a805b801a299202ac03121ca016c006805513220e8c00386250f0649a202dc05b03634394018405b83a200c4006805b1d52275a02dc1d10062003402d8ea912d9016e0e886050eaa185401885671bf621bc40c84b310e620ec43188711c5e3a9c761800d00b61d543d78765139e1bcc81893cd023a272c338907122623cba02ac055006106a676c83dd23d105ce33789d4827311e4037412582e61bd202bc00721650036003800d00ad00ae2a882dc801b00340cf802b07460d7407a402b827200340cf812507fa08043c585fb24e20e8c496802b0b3a1dfc18083a3000e10941878087085104e600683a30271054618e8109883a042209cc125001a001c1fe8425061e10a40cf82010f1607542fd927105c21b0c1a3873d0efe0c04043413787f204da092c00d07460fe40038725085103d6109864b041a197439d817481b7193c46281ac80eb08bc0cd407387aa4aca02cc04b00610036006800700af18948594037a05a01c481986a3006e03d2025c3f922da01d48bb4037809640b2006c1af00e6036c01b8691001900de2a3812d0c0a18941c683a1018e16f472d886f10e221cc43d884110c63c543df8197006e06dc0d98f4708e6245c489891502da04fc5489033230a171c8c986a70d4a1cbc8d987c11526015c2f5843f01be136426d8e2300b21c4c2648a970e4203fc37d92b4801b06bc03980db064a0494083821f000e153443a888b10f61efc439886310e238bc192854707fa27d446e88db03a216ec0068e09035605b4893911d019e2824250818d053a1b9436c8f5502720a2438c84ee827308d417a89b8801b16ec4fa81d111b6237410f8325025a181400b80ff023e04e406780df0942063450482f3001a0a1c373812b007e176409941398b76087c09c888500e205b44ae90a902f104962a688731e2a218c43888410a8e18140638037094640cc802918502da22b409f872f1d2a171c0d48a930f8217bc06f843f02a2388c54b400d824a0bcc7b88831050e06ac006905c8213091c65740db835e036c08481b10742001c24a41b187fa1814697800703622a1a084c3fd000e06c44fa40db8fee01ce03980db064a04240e4c3a1020d042600381af00e6036c068832507fa45b48bb82810212439c2cf818f0bde1b7c397838d00223ac433c813e81b701cc0d780db034b0e8419481079e4216f48c2872f020d036e1fe80d1030a0cfa068c60501b501ce0d783fd0392034430280c5064a06bc1fe80070c0a189408c916d22ee0a04069859f0b5606942f785fb0dbe057428f877f0022089c316921102e219e443980710132450c41d80d700e503460d783fd0c0a03440e4c18512f906c63d984d71a9d041e4398863020d06be312809a835b001c8ed41ab800e187a0d4c0072011069e0028cce83370e647f84091882e02420b0c00502c1064600392f6831b001c48540f1800e03c20c2c00704f9060600390ca8287050c358417d800e0de20bdc00706e905e6003837a82eb001c1b9415f800e0dc20a9c4f70b65021621a80848297001c311414987f223a20a2c01b123101fe003807e8277001c3424135800e158a03dc31d00f504ce003882c8263001c3d5412b800e48ba090c005195d044e2a28144821f0e843b5410987f245dc8b690e70bde167c0c7838d113a446c0b68ef70061041e00393bc8137001c04d40f9825200bc84e40f7800e089c1bd804505a5036e41e899881b31d7c86740d3887626bc08640d1867e)))) (q (q (q (ReplayFast.packedGroup 6 0x4c0138a25066602240198031000a0134036842b07ba45d403a409787f2294203ac033006201b48b18a9314a223f45488ffb152d01b60e886090f022a845498f75040e294447e8a96809b05dc2ac80ef1fda1af40ab815b00ba22b43a68c3a804f040c009c05b006e00cc0188013009a01b40bb83a306660e3403a80990176065c04b802709862bca05dc0050ab203bc0ab815b00ba02bc11380f1016f0bcc06b40998b96156c35f85eb20621aac0cb81770b6a159c895874b1606226444d88a30c2e216c7178e8b08ca15fc7f781b4812f130c57d407582ee00148b3878122c6457c21583dd22ea29c451b8a6e80db0e8c199838d00b316d405d8203142d01361d1801300b600dc025c9c7066602ec2618a468027016c01b80330062004c51683a3002627d40cb8fb2806f012c01b805b009a004c01d8ad3161629f41d192a91425012e009803700762a7c02d804b07fa001c199815d050245dc8b6802f236e17ec2d5822701d61dfc16982f501ad012e0038013006e00ec1c68ad30f3629f201bc05b006e012c026c33300d9012e01b83a300b60ccc02688f90096180402c404d8666288c47888ef138a46dc0ae8171147a02640268a328097016c19983fd071a01d40178281009604640b891b701a6026428f80c480eb0ff408d8809040217e42d48efb0a2e19040654037944a0e8c04b805b0666271c5228a1f0b8641fc1f587e11fc2218c4088075006d025e0098a2c80db0fe404b405b874202dc07d806d071a041c08b83a3024600c42e2860d00b6073c550405b874600141c6805b13c5048e4f0819715423f247a3411781f604563c080050ce9041e036810380262a1a07dc06d002602dc1d0803b153d02de03683a1144902261d189e080d308ec034406d864a03ec03680130746040c0838089074604543aa838d07da1aac7e585b5016d045650b819724ea1f14724907f02c229fa044c01301f60e8c0818107083202247468a16820f3a344fa4103937a25f426189a48203089c00580050b8a18340c580d081f701b405dc0050f02455204ec985138e287c0cc8e0a81130fb418e8cb080df27044bf8c0b143101b60368151137501b600983a30076261474689c680b70fb4223404984b6041c5b2826118e9004e1ea804907e627b44538299064a0f24044832507aa0a641f983c906960b4c1d0804913da004c16a806d01760d0403786c500b603e409480f125be1c1202dc38d074202741d1805b00620c941ea829907e60f241a582d3019e2894528808313c102761ea83f305320f2419288a713da012404e8089811213141a0834b121e121416982d5203a4254362869d022e1c1204ec3d507e60a641e4832500920e8400983a306820d2c16982d500da02ec0a1806f06024ae2037c2990b0e4b2496f80f1046d01b618583050d3a1b1403692110e0a127407d401387e60f5414c832513da01241d091670eba1e0438082cb20b21dec009802f0e7a1bf433d806f020648d2044c3f70f0210aa024c04907aa0fcc19280888037291c50f8f1f138d004e00f80130016006c04e404987aa1d744238048818b00c400a86010c823602024c3d507ee0a641e4875d226a076c0ee8701064a0124018844307420e341d18343069e0d341a585870cf60b4c16a87030c92033c23192730f22040c062901d240e040408a89df149e020c5114115a7e2041e12d825504a62dca080c015144a00c49f8810104aa096a081c0fb24224cca080c0310b6a3f146fd40c5822a452484a822b1f19016e19280c4809301241fb805a81a346ac0a740c79a0e26da062c00707e60a6434f9349069e0d341a58ef70b120b5416985c702a502d63b48ce480930fcc00388a705321a7c9a48325069e0d341a58589012e3bdc16982d500921d7432884f71a0d02ce1ca8cce813b110c14f4055800e110c3ae805503621d1a02dc0070d3e4d241a7834d0696162477b8f8d23321a042e393a280ab00bc08e81e48077003402d85bb007629c48da887310c6200c04e83a710e23a9c02a80150c0a06240fa8035043e06440d5872f033a189c9e38a6e813b003402d85bb007629c48da887310c6200c4388ea700aa27541d081f5020e0cbc01a405b8f52015600a8055031216ec0068a65039a00ec56386050c4a21f44378e491a1a066441e900115aa502454383dd01fe06cc4d2852715964adc38185ab0b4e4f1c2b2851a80ab27d42dd887d10e6218c7bc81a5150d00ee00a8611007616140c4872f2326016c02a8ac480b718140068015007618442c2872f0312464c3d4805a80d31abc541405590fa1aa49cb88728077005401d887d10e6218c4fa8e95267a2b1201dc7a9002a00344ea887d10e6218c74a8094802b03140348007016a0fdc221875d007605ac1d18055006216c40cc902101fe0794059803501ba42dc0b6801504ae1d1c04e81be802b00c42d880c50332408407f8069016a0fdc02a812d0c4a005438187f1215e15949ec401580aa031401885b10c0a18ac4378e49039a0664866887310c62ba44a989511ef2005454b40c580d202d4380803b0eba0fdc0b583a3000e015401885b1001a1814483862b107a21c45288ea7065203140988747034208cc0478e43050e38cc0b6905310d900560cc80310b62181402a862b10de159c30a885b20420404081803b0d52189c234872f0e66) (ReplayFast.packedGroup 6 0x1cc0f487d1102a0ec4156806f9b9e1c3c6e5405380720e9c19a80b280730e8c0b983f3000e00e4029806c807349a420d842f00a608648f580330f0200e4018806f154102ee003832d084a0be400086ed000e000c01a4053865a014a04fc64b270502762cb85a3038d014e1d18052812308ec32040538476000401a8007085e10940298147045a1914341867d013a02ec04f80c3018a364c6aa824d012103163c780c51abe097c6ad40c5855a3542061c0011289027e000809f00fd02ee0c38001006a053403f895705f202ec12f82451abe1c2c6b040bb9b2609346aa409d800e014c11d8001028e08b4321867d240e0972029c007084a000401a80bb003e2a3c05f82050c8a193405f821104760bc402986b905d63d8406a81bf013a3a3a05dc0010dda47ac059c007084a4bd421740a585ee056204fc947040902762d4859f1fe5026614c803481270004269803481171b8456340698dc229c2017c0010dd9008e108820d25de452c01a401f85aa2dd401a401980021ba2008c001006a1964108820d0c961ba45ba400b813224ec00880190002195c32486ef23a6258c0498439000a18fc00540118002024c01784390022195c00f86490c2201a404e80f280330044011865f003e006447c800d251e44dc0cc896b01165022034c0930cae1924034409d8dd221da034c61100d1024e04c8093005e10e432b86491276256c0008035013a1bbc4a59265098a232435980e10a2230042a784411281027604986570c921ba421b4099802e23e2049c8f90126005c49d409391f200544b1408b81fe0792044c327006901a637493da801700d4034800b151d01fe15982d9006901ce0038cae80d30b6c8e1803480b712fc36484fa80b30fe40e5404d826a066c819816d045e1a8c9cf81b48087183c460403fa4322d545a483bb01f900ee3b1810880432a3c7448b7480270084131400b85c60b843ac4001800e002c009824f000100de37990ea804f047444b4001806e002c01d8033006218241998013084a0f7401380010086013410f807f02da00fc39780e50d460a24178818d05aa03bc349404d801600cc018804d00b22a1c52892a913c1016602c920f0986299202cc00b066627d41cb8058809b29fc50b920f15410006005803b006600c42da8333002610941ee80f5004e131400091eb01161af401c8043009a01bc02d80691fae3d5c401406f8d7a47ac2e688ad15222a4c863853708822a5c2a98dda80d300e42da805b25825034459405b80d24a8c1cb8db6809b1af45508af315f612341cb84411b6d00ee0058013004e1e0c7c48037026600ec02d8ad3259a29f2025ca13142e4ed44ea40378086002c1998013006e10941ee803301ea009c262804b011601fc01f872f138e28b48968a468097002c512804d009628b2026c00b006600c451285b5000219045238065099d010e00583330026499a01bca45004e18943c18037001618943c18f890185009e00983251eb9002e0138007065e004c469806f00860134013821f0f120cbc04985c50112002c0808739013e0272021c04d008601ba026c013004e01bc10f804d00e501be013832f0026494c037878280e701cc04c4089804e0cbc0808013043e01cc92f81ad0112193c723853c813f13d42e2856d043e187419780131c9a3fb4052853d23de4c3a04ec56d043e004c0af81ab2326059c987853c80e717140028072807f087c41b80f7007e1242049c099004e087c00980db000a0cbc212807f23aa475c049903f1c864bac17880f7106d024e0098027065e0014212807f1fda024c6f6810f05e2063203fc21f03c201fc4ee4099802603d4013821f000a173475188bb011e05fc0498b17005e0094074829b0319024e013821f065e004c0a592d10d2606b203acc471a8615dc6a5400b8c1a1714002809d00160342021c027043e0cbc009809900ea171430681010a7a08f434b869b00860a1a03ac027043e0cbc009807512ba024c255903f0256128203ac21f00fe40ec03a8fa911a90266013821f065e172c04c81011fda027630680050c3a1dcc063814e8133009c10f8005065e004c04c895d013e0fcc14c917b0bb2078204cc013000a01fc1f9917b10be2352047c08f08910226013821f065e004c0d6858125a2052a03ac17902ca05d2039c189117500de0098072804f009c01b807513c201340028013064a1094217878107f22a8454392a914a101d601b800500260c9401380b312fa0c74090405b93ea28a450b4037806e0c940368013280d00de02d80130f0600da02dc05b07fa026202dc027009a01d402d406f80260fec844405b813a01ba013c089002600140138325084a016c04b40278112009c1fc80ba804f013402d808901760f740098397018a032c1928a7f004e1d5435580310b6a3f2a065c115011103161cb8013000a262c18e81b68177001400990a081130134044803b00b602641fc8a7c8133004c844408980b6004c44f8a1e80b7004c02d8325009a01b4002842507f601340cc8a871ee62a82036ca9f0076289202dc01300b60014192842507f601340368027006101b61cb85b5011201b498289bc811301b44d2405b809a016c03ac03b064a004c4dd839700db0c74656405b948a230c4c2404d802607c201bc39719b9009e2e48189016204048c988fa80270e841c6805b006e)) (q (ReplayFast.packedGroup 6 0xe847fa8093249a13c4079801d0832046c0578125047239c443c80491c9a042c0298783095201b2024c0bd1f5201d2008c013000e02f4049800101f6004420c81750026001c05e8001015e2d24049925500920efc1de8e788093004420c8001012604540d640118026001c05e8011000202bc5a48093084a06141a683c9023649540738221024a01b40728d79195e012412a8249240e318a0a6c4c70029052e38687171b2d03ee07d811b89f2495207dc0bd021601d605e80010062118c62b843d055201d2049c013012500463c08010810f2cbc58a85771675004e21180130836108418780868027004c16f842100060002009c001024a03ec16f83290002004c34190c9018503ee174842119d203ec2788ce30e1a3a0c67240fb86520cb400080fb023608e20a3c14700010526278924c828f02fc091410987ce104440d88231d863bb48a28ec080ab100402a405986ca016206dc0db000102f68a580bc800b001408440958b960252078c57301e1030654780c0828b005c1cd8a2480f32b5c03c89f882872c745a682ad16a502e6082852d017104ee5cd8b8d056e2dfa09cc51b0a32166c87e413780024c8454641358e0620ca099c72b0ec104c627684e0809b01345e8412f8d921a042b840bb8d0602ea020c041024f001c67641018d06049a020c20d0f0a00041fc800b065a0104080412b802e003457140b3854e02ca02ec2a700b9028615380a080b30a9c02c4129854e2532093c2a71cd9027e153809e80430a9c0104035a2f600d2015c02b006900060008034824b0a9c6444123854e06e200ec2a700390486153878682370a9c86f4117854e487a08ac2a706b5043e153904e821b064401a41098ee600d2083c2a7124d040e423803482030a9c0a440fb854e20a207cc2a7238103de153910681eb0a9c12540f3854e23b2078c2a70289032615380c881df0a9c77940ed854e1a3a075c2a7132503a6153824281cb0a9c24040e3888a00d2070c2a7183d036e153820481af0a9c62440d5854e40a2069c1bb00690346153827e819f0a9c72840cb858a00d2062c21f0069030e153822c81830b7401a40bd85a600d205dc2a70dd102de1c5814f006902ce2fa85f10bf602f48e081b9037d01763c380f300ba02fc1e74025833e0e9439a81c3011e05fc07c8b3d004902be58e8b4d05522d1a050c8ed0aae248a04ec3bb0849021649f8c570f260aac62885771ae901661b78687241206fa020c0ed00b100ce00080350037339c63682b7195d00560198015003600e40088a1312be29140208a7d255207340c985c30c320e641f882bd1d7e37e440991730bbe1d4c3a8889902de21743a4874b0cce0212005c00b026d025e0058292812b002c11f4091801619e2046c00b213d022e005808c80fb002c80c4073801612e2037c00b0e8d01a600591b680bb002c735405980160432029c00b1ee101360058f548097002c33040258016009200ac0150037000402c833e802b004401c8015009600e40198041129e005601980390082006c1cc887d10e6218c00a85bb0e921cbc2c08f1f012901060088b0b148e00e450b80151e423a54439832d15e6180c0e48aa08067004401c8001006a1e0c00386ed006610c46e8403395f600443c18001006a00cc190804100d2003451c4041800e370c1ee91c6806700049714011865a004402683a1144a004400080350066156c7f681d707721bb41888da3269628e2019c011012201341d086bd008232da008c033009a00c400883a100722784550838d00024eb419f8a50802300e400080350022014c376843125fd014e019803102ee0044029804d07420e3401c8001006a1bb4020805d275a0cfc538405d81c61b8462d827917d10106000831100690046029804d006600c402081770021010674b859b1fda00e40008035140a0c440ca8ffd14150046005915f083200cc1d08fed0d7a15640028011071a00c401c8001006a01bc03e8041015e043402e807302ad01062ac8005000200d407689af008202dc8a5407d80163fb435e8559041e056c0868073819e020c3d1831118b101be01983a11fda1af401c836323aa477c0244053806601341d080310072000401a8a1702ee014c7f68af30d7a1ab403e831118b24ec45c84053806600c401c8a17009a0e841c68001006a2bec0718083067e29fa026c0330062013402980050072000401a806f154213ac50b406f800a109401c806f13c20e649d6809680df16d43048005084a159c000803509d601ba029c04d000a10941ee8033006200e44e38a25148e16dc355839f1f960fcc032404d800a00e40268495142d01360198031009a1824002842507ba159c2da83f900de0fcc0bb85b50732014c8b988b30c2501be1fc861907ba00e44ea83f3039a06644fa8fd70eaa22cc45b85e910ba1f9425984650f3a141c5058553060501360028425006600c401c8a47138e0f742db819707e6013403293e280a7065c026c8111e2a218c1cc804c807300e419a80a100a6173410c91eb00661db43d38031031e01bc51a8a3f042a28e2037c00b0072014c2e687a7033a00048f586ed134600cc1d3808f01420cd430e80350a6a001c21283dd085e02743ba837f028e009c9c2802502b2247c06080bd0c622dd42fe80bb0e9e0c2413580b3011601bc03940b3819e05b4000803503a2) (ReplayFast.packedGroup 6 0x5c5464039832e19aa01ac0010f0900ce000812b145d00c61f18318805f000402b4007800e17ca015c007027500a600381028043001c0104027800e00d2011c0070055007600380d88037001c05b4019800e353a00ac00719bd004600381d907fe0f3a000c001024d003e003801500220074060800f00ae006c15187010802008c2e6875d0032012c289806f00b100660038017044a03ac00c8be2803b001c00b800f00ae004400a801b05461d7431082c124aa00cc07782b50c1e00741e2813126b10076003817d02ea06f41d287671519006e00385cd0eba01fc05e84010e0204041e4877f060e0d2c2d580c2803303744d54011800e015c926860f001e1d7431093590292005400882bf01ee050c6f84015800e003c02b85cd0eba0cdc200806e8023001c0078057249a183c9ac81490035003e0078057002e00442e286e7005203744fe83990105004600b89ab000e003c02b875d0802110c06e80110027023c92692551789004600380dd03da005c58b8fed1776048402e91fb007a30645b7810500f1003e00386650151002e00386648007005c4c240018026001c657803f0006001c007802f09ee13e4365800100820062000c0070026000c01f800f005e13c40008b2d0422011405f810f0016056401381630ae639e4263809d0029003e005803f000602fc10880130002001c00d8b2b008e2e1407b803900622cb40078363084a036c36986d500223ea40b183770149004630881830786473a007c03f0006004c003800100362e1400883a1003a033c1b2800f0e0d00460038001165a00fc00180bf0026006c07b8b851656002c21280db0caa1b4c008817b07760bdc0ac834702d20dda008c001007e004c003801b000602fc21280db0c8a045c36986550c9a2cb41088b85008e03dc0188b2b001600ec1e082f105ee077c14681590142381a005c0070026000c01f80010022006c915842500160d9c000803f007a000c05f877d000e004c008801b2456109400581bd01fa00bc263804923aa015400a40498026001c0008011003600bc0058003007e48ac21281bd074200f407a84f10b0201841868edd0169002e0038013000600fc00080110036002c0a3817d000600fc10886cb005e01340a640418cfe4b4c3834011800600fc0098001000e00440208419003a0d2c322868902520f347b48b8501d213ea020c001017e109406d80d100221b4417e4011a45626842124003807e004c0008007000600bc00884f112ca31b466182cf13421094667800719c64b3c003826b19ca1c3417f8ce8807f00040098007007e14141608013000e00049368cae807f339c65782b9177500c6034804080230044005802f06b20d5c27c810b006200bc27b80070d99004601f80010016004401784f30026001c05d811505821b1c49e8075011a05a41de8346807f001c005834b01150046005802f00220d5c00083590026001c01882c10109004630887ec8017004c00080070016004405e80c100671b2c06a401180161c9c0098001000e00cc1a78425007e48ac00883fd07ea2ce407280f08067004c0038032807712fc32285fd0c221cea00fc0fd078e39e2005c01f005e0124308856d00260004003800b0022014c777803b0b32109402d83bb0e560322029c4f70a0900ee308834d0b11002e01786110002002c01d83f903fe07f4039859f08b23bba005c02f0c22084c05e810b008a002a024c053003e004c003806d009210949158011015e0d147d481788093007c017806d09ee139c27c803100a600040038049002203f41e3803b165a03c42fe8fa9010d012620c801f005e01b427384f900a6004c00080070346012401d80fd078e0e0a057c3f523b5016e21283bb23b5014e00f802f00a613e40364053800e016c009805280b7007c059802f09ce016c07e80bf078e194406b8e790b4a02ba06bc5a3015f00e40008123021e070202dc02f09e213dc05980130002001c5a48011015e016c938878b026639e2059c0390026000400385ef007602f41d180b2807717ec2f885f50bde0f14064401f800e000401d801e813b1d7406b401f800e004c00f809d0026001c00f80c1000204a432a91da81971d54560408d89ca04ba006cae30a8e28bc00680a9011a02ac08287fa811b2b8c5178605011a2b64440886f1c92003405481cd1f9a400483f802d07ba04d4560408d95c6151c517800d0152181404690f7005902369dc8add15c60b349dc8add145e2b8c0069083015101f603e808c809b19fc07e80cb01da0132073c72f021902b606f860b0fce49e422080ac81cb1b1c3b040e1862e0c544d540cd86360c744d540c386ae07141349206811f103c00b83b4804b1734012406f82d60e940478ea300dd027e0668ae4803b011c00e409391ea005c49b408b8026109203acb1d16220aac5a6406d80260004003850480a71414000401d80020e8406140118126004433f80130002001c05780bd1692027c92a812500a601b400e8e070116038200ec013000e02f4049801100024954278899f01da0072036c0130002001c05e809300224954278899f01aa1b1c092811b01da02bc5a480f901c2464c703801d829635e2008c0130002001c00e8093017a046c00880af169210940bc80f90bf61dbc02992f3077e05d2029c11b020d00760088013000e02f41d180010242))) (q (q (ReplayFast.packedGroup 5 0xb4031807f17020b0c16b804501fe11942ad80a30046055200ac02d0df2002c00a8e5f21d6018a00ac017009601e40e88f2903f222c40228fed26b6013c4a186e680170054001804d0062002c016804d07ce0094034821b117220947bf803b002a000c03781191cbe28b40329389012e271c02481f9148a01142ad80e2802b002c016802500d2099c026400b809a00bc031800b080a28b41ef8014805f0094034802f000614cc026831f009a0f94806881b27a500be017804d2092011c0314025804a000c035803d148a057402a8062807b00f4026406b804a000c026809b007b23f4018d04900c50096026831f007a2914036802d009a01bc040806304ee28b4032803100d600ec01289c681033b3c026406d807a2914026831f02ba1c0c031927f147214fc0368a2d08020f941208cef0a9e0112036cef5009900f60268625007a06bc01c80630e0601b4026803d008a150c43d882526ed00f62a3804d063e00f42a4918b196900f60268a39010a271c01e802d0722020443d8825009a0c7c20883e502ba018a01ec9c70b7a013418f803c810b28e40408625009a0c7c04d887b104a21bc7248625009a04443818063010a1044036c3dd07c201b45164085809a0e3404280a7028902160888063009a421c7188fb5031e3adc5164055a68a0132015c0f70055008e7f68e4d2661000e00180548043008401140838dce004e026804f04520062000c00100250036000800c80ff000404f40798002032a03ac001019901ce00080e080df0004049402d800200b2036c001106501a600080aa80c7000405440618002178202ec0010ba5016e00085dc80b30004219405780020cda02ac0011355014e0008ae2809f000456e40478072101408c855b250100fe00087ad0752069a01cc001007228bc0008039008e27f42ae80010072011c4fe80451356014c00085bf0126119c031803b1f3e38e401f40478002011401c804f15ba14dc2ee802f01264cf444d88a310823a2c83c89ab11fa02ac7fd84b515c220bc023404f800200bc02286a900aa23f49a380ab009e04fa02ac0010072011482189aa808f00bc0f5860d0b8a101402380890121014e0ae80aa807301142df803900a61bac14140538d52011201cc053001e005c0228e5f130a000400b8e99138e00e43e58e3702ba044c0554053801e005c516400f8002003c16489aa801f003c0254019800227f2007c001003204b4007804d800228ba025c0011581003e0078098809314bc2ca8ec51e35011602280171469011e00085c51c9a1e140ae84130dbd01160008ad8808300040e9403f8d5a15149db403d8722042201dc001144a) (ReplayFast.packedGroup 4 0x11943e14009807201bc0cf82ed0dbd00160058017009e172c096861d003201040cb8e8d112600ec09b813f018a183400d800500a2031a003c00b005a005400180170a66001c025807903a23ca445a884d00120164016800b002e00640fc8045006a3842004c6f9002e016c0278ee10b1e15aa003c00b005a005400180170756018c29986f90a0601bc78381d907fe006400e8007004e0264014834306821d3c82b81f9116a0114426888b00120c3c03a805f007603fc08f828b012a013a004c71b0db2034c01f40078016005c016801500060eac0318f0700320ffc29986f901ba01cc00380110e9e415c0fc88b5008a1eec44585cb05ce0504852871d01fe01c402786a3208215543e640078016000c06e83ab00c60ffc37c80071c1203cc17082fb17d5001e150800b0006037400b83ab00c63c1c00c819707fe076429986f900de01f4003905703f222d402287bb11160b9c0a090a50e3a03fc038804f0d461144820400783b20ffc150806f00fa0024005800301ba007400b8f07003214cc30b85d50bbe1d3c0338007009e0d0c00f804508ce1ad42e08652803f000c30e80950aaa00ec02b8b5117ce01dc7fa801f00550056016800b002e005400c85cd23d6013c011819f02321f2429083dd0ab636fc02240238016005c8f5804f0b9a)) (q (ReplayFast.packedGroup 3 0x2c00b800100ba000a000c0011fda002c00b804f01be016c00085cb000a018c0cc81cd025a213c29f80690e06153c23a8e19215603fc5f684b303de30143ef87e310821eec26e870b02790006005800500c60734004800b002e013c06f80450d5204b4000800f208600640588189074a11fc35e8bc2801f002c00b804f025a1b9c00987e700f605b401d8137021a03147518693004100260028063008a02e49b88068800b002401c812d0016005c00c80410022013c06f8001000a074400740058016005c00c8041000a00460cb85cb0016005c2aa8e950dce159c80286f70f8a1e9421f88a520661a8c6e084a700d2) (q (ReplayFast.packedGroup 2 0x5c0028053000200d4004800700d2000c027853f01be003402286a900b61b9c030808300f602b47f2929b007605b4073400d8b96085a004c001006a002c00b800500a600b400a806911fa04742a98063006e04e2002c1af000300040058017000a003400140058002002c00b803300b900060008003008e) (ReplayFast.packedGroup 1 0x16005c00280530002001c03480350086002c00b800500a6000401a81eb0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28421 : (runProg 6 (evenMask 217) (s28421,get4 s28421 0) p28421).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6271 := (m.poolC false [15, 39] [46] 0 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6309 := (m.poolC false [17, 27] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6609 := (m.poolC false [30, 51] [40] 0 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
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
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h16 h27 h30 h56 h60 h62 h64 h78 h80 h87 h90 h91 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have good : Claims4 f s28421 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3524,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z775 u80 80),Z5023,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u87 Z1613 87),Z7018,(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R u45 Z2330 45)⟩,⟨⟨Z163,Z3771,Z163,Z163⟩,⟨Z1032,(R (R Z5325 u62 62) u126 126),Z1032,Z1032⟩,⟨Z1849,(R (R Z7308 u16 16) u80 80),Z1849,Z1849⟩,(R u113 Z2554 113)⟩,⟨⟨Z302,(R (R Z4245 u62 62) u126 126),Z302,Z302⟩,⟨(R u87 Z1193 87),(R (R Z5845 u62 62) u126 126),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1994,(R (R (R Z7382 u16 16) u64 64) u80 80),Z1994,Z1994⟩,(R u87 Z2831 87)⟩,⟨⟨Z489,(R Z4758 u78 78),Z489,Z489⟩,⟨(R u27 Z1365 27),Z6785,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2202,Z7639,Z2202,Z2202⟩,Z3300⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3617,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z921,(R Z5079 u78 78),Z921,Z921⟩,⟨Z1666,(R (R Z7065 u16 16) u80 80),Z1666,Z1666⟩,(R u109 (R u107 Z2420 107) 109)⟩,⟨⟨Z184,Z3862,Z184,Z184⟩,⟨(R u87 Z1082 87),(R (R Z5417 u62 62) u126 126),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1879,(R (R Z7327 u16 16) u80 80),Z1879,Z1879⟩,(R u113 Z2617 113)⟩,⟨⟨Z341,(R (R Z4364 u62 62) u126 126),Z341,Z341⟩,⟨(R Z1222 u23 23),(R (R Z6246 u16 16) u80 80),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2050,Z7406,Z2050,Z2050⟩,Z2893⟩,⟨⟨(R u107 Z547 107),(R (R Z4811 u62 62) u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u90 Z1450 90),(R Z6880 u64 64),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u107 Z2233 107),Z7663,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3672,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z992,(R (R (R Z5181 u62 62) u78 78) u126 126),Z992,Z992⟩,⟨Z1742,(R (R Z7186 u16 16) u80 80),Z1742,Z1742⟩,(R u49 Z2505 49)⟩,⟨⟨(R u65 Z227 65),Z4008,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1128,(R (R Z5715 u62 62) u126 126),Z1128,Z1128⟩,⟨(R u109 Z1925 109),(R (R Z7343 u16 16) u80 80),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u49 Z2688 49)⟩,⟨⟨(R Z379 u16 16),(R (R Z4616 u62 62) u126 126),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u90 Z1286 90),(R (R (R Z6291 u16 16) u64 64) u80 80),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u56 Z2066 56),Z7449,(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R (R Z3047 u91 91) u124 124)⟩,⟨⟨(R Z613 u80 80),(R Z4910 u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1506,(R (R Z6926 u16 16) u80 80),Z1506,Z1506⟩,⟨(R u43 Z2251 43),Z7759,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3721,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1008,Z5221,Z1008,Z1008⟩,⟨Z1781,(R Z7286 u64 64),Z1781,Z1781⟩,(R u113 Z2521 113)⟩,⟨⟨Z263,(R Z4124 u78 78),Z263,Z263⟩,⟨(R u87 Z1177 87),(R (R Z5777 u62 62) u126 126),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1972,(R (R (R Z7363 u16 16) u30 30) u80 80),Z1972,Z1972⟩,(R u56 Z2750 56)⟩,⟨⟨(R u65 Z434 65),(R (R Z4702 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1346 90),Z6745,(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R Z2099 u120 120),Z7558,(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R Z3153 u126 126)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4950 u62 62) u126 126),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1575,Z6972,Z1575,Z1575⟩,⟨(R u45 Z2308 45),(R Z7826 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3557,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5034 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1630,(R Z7033 u64 64),Z1630,Z1630⟩,(R u45 Z2336 45)⟩,⟨⟨Z172,Z3827,Z172,Z172⟩,⟨Z1037,Z5372,Z1037,Z1037⟩,⟨Z1858,(R (R Z7313 u16 16) u80 80),Z1858,Z1858⟩,(R u113 Z2558 113)⟩,⟨⟨Z318,Z4280,Z318,Z318⟩,⟨(R u87 Z1197 87),(R (R Z5862 u62 62) u126 126),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2017,(R (R (R Z7387 u16 16) u64 64) u80 80),Z2017,Z2017⟩,(R u56 Z2843 56)⟩,⟨⟨(R u90 Z501 90),Z4769,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R (R u27 Z1384 27) u59 59),Z6801,(R (R u27 Z1384 27) u59 59),(R (R u27 Z1384 27) u59 59)⟩,⟨Z2206,Z7647,Z2206,Z2206⟩,(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 Z927 90),(R Z5101 u78 78),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R Z1674 u80 80),(R (R Z7173 u16 16) u80 80),(R Z1674 u80 80),(R Z1674 u80 80)⟩,(R Z2457 u16 16)⟩,⟨⟨Z188,Z3868,Z188,Z188⟩,⟨Z1096,(R (R Z5471 u62 62) u126 126),Z1096,Z1096⟩,⟨Z1885,(R (R (R Z7331 u16 16) u64 64) u80 80),Z1885,Z1885⟩,(R u60 (R u56 Z2645 56) 60)⟩,⟨⟨(R u87 Z346 87),(R (R Z4545 u62 62) u126 126),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1232 87),(R (R (R Z6257 u16 16) u30 30) u80 80),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2054,(R Z7414 u30 30),Z2054,Z2054⟩,(R u113 Z2934 113)⟩,⟨⟨Z565,Z4860,Z565,Z565⟩,⟨(R (R Z1464 u91 91) u124 124),Z6902,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u107 Z2239 107),(R Z7681 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3680,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z996,Z5197,Z996,Z996⟩,⟨Z1755,Z7195,Z1755,Z1755⟩,(R u113 Z2509 113)⟩,⟨⟨(R u65 Z237 65),(R (R Z4044 u62 62) u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1135,Z5732,Z1135,Z1135⟩,⟨Z1946,(R (R Z7349 u16 16) u80 80),Z1946,Z1946⟩,(R u113 Z2713 113)⟩,⟨⟨Z386,(R (R Z4642 u62 62) u126 126),Z386,Z386⟩,⟨(R u90 Z1334 90),(R Z6316 u30 30),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2076,(R Z7457 u30 30),Z2076,Z2076⟩,(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩,⟨⟨(R Z617 u80 80),Z4922,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1513,(R (R Z6930 u16 16) u80 80),Z1513,Z1513⟩,⟨(R u107 Z2272 107),(R Z7782 u30 30),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3735,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1018,Z5271,Z1018,Z1018⟩,⟨(R u43 Z1792 43),(R (R Z7296 u16 16) u80 80),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u49 Z2525 49)⟩,⟨⟨Z283,(R Z4148 u78 78),Z283,Z283⟩,⟨(R u87 Z1181 87),(R (R Z5800 u62 62) u126 126),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1981,(R (R (R Z7367 u16 16) u30 30) u80 80),Z1981,Z1981⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨(R u65 Z449 65),(R (R Z4730 u62 62) u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1350 90),(R (R Z6766 u16 16) u80 80),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7570,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z696 u30 30),Z4960,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1582,Z6978,Z1582,Z1582⟩,⟨(R u45 Z2312 45),(R Z7839 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5046,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z7054 u16 16) u80 80),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u109 Z2360 109)⟩,⟨⟨Z176,Z3842,Z176,Z176⟩,⟨Z1042,(R (R Z5388 u62 62) u126 126),Z1042,Z1042⟩,⟨Z1863,(R (R Z7317 u16 16) u80 80),Z1863,Z1863⟩,(R u49 Z2588 49)⟩,⟨⟨Z330,Z4294,Z330,Z330⟩,⟨(R u56 Z1214 56),(R Z6066 u30 30),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2022,(R (R (R Z7391 u16 16) u64 64) u80 80),Z2022,Z2022⟩,(R u56 Z2852 56)⟩,⟨⟨(R u43 Z516 43),Z4783,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u27 Z1419 27),Z6824,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u43 Z2218 43),(R Z7654 u30 30),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3641,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z959 u23 23),(R Z5159 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1678,(R (R Z7177 u16 16) u80 80),Z1678,Z1678⟩,Z2475⟩,⟨⟨Z192,Z3882,Z192,Z192⟩,⟨Z1102,(R (R Z5486 u62 62) u126 126),Z1102,Z1102⟩,⟨Z1889,(R (R Z7335 u16 16) u80 80),Z1889,Z1889⟩,Z2664⟩,⟨⟨Z356,Z4551,Z356,Z356⟩,⟨Z1239,(R (R Z6269 u16 16) u80 80),Z1239,Z1239⟩,⟨Z2058,Z7424,Z2058,Z2058⟩,(R u60 Z2949 60)⟩,⟨⟨(R Z587 u16 16),(R (R Z4874 u62 62) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1490 u30 30),(R (R Z6918 u16 16) u80 80),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u43 Z2243 43),(R (R Z7740 u30 30) u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3384⟩⟩,⟨⟨⟨Z87,Z3707,Z87,Z87⟩,⟨Z1000,(R (R Z5206 u62 62) u126 126),Z1000,Z1000⟩,⟨Z1770,(R Z7218 u30 30),Z1770,Z1770⟩,(R u113 Z2513 113)⟩,⟨⟨Z249,Z4088,Z249,Z249⟩,⟨Z1141,Z5742,Z1141,Z1141⟩,⟨Z1955,(R (R Z7354 u16 16) u80 80),Z1955,Z1955⟩,(R u113 Z2720 113)⟩,⟨⟨Z398,(R (R Z4665 u62 62) u126 126),Z398,Z398⟩,⟨(R u90 Z1338 90),Z6470,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2082,(R Z7492 u30 30),Z2082,Z2082⟩,(R u45 Z3117 45)⟩,⟨⟨(R u45 Z628 45),Z4931,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1518,(R Z6937 u30 30),Z1518,Z1518⟩,⟨(R u45 Z2298 45),(R (R Z7793 u30 30) u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3451⟩⟩,⟨⟨⟨Z141,Z3759,Z141,Z141⟩,⟨Z1022,(R (R Z5290 u62 62) u126 126),Z1022,Z1022⟩,⟨(R u43 Z1804 43),(R (R Z7300 u16 16) u80 80),(R u43 Z1804 43),(R u43 Z1804 43)⟩,(R u49 Z2530 49)⟩,⟨⟨Z292,(R Z4172 u78 78),Z292,Z292⟩,⟨(R u87 Z1185 87),(R (R Z5809 u62 62) u126 126),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1985,(R (R Z7372 u16 16) u80 80),Z1985,Z1985⟩,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨Z463,Z4736,Z463,Z463⟩,⟨(R u90 Z1354 90),(R (R Z6773 u16 16) u80 80),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7593,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3242⟩,⟨⟨(R Z747 u16 16),Z5004,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u27 Z1591 27),Z6993,(R u27 Z1591 27),(R u27 Z1591 27)⟩,(R u109 Z2321 109),Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z906,(R Z5062 u78 78),Z906,Z906⟩,⟨Z1658,(R (R (R Z7059 u16 16) u30 30) u80 80),Z1658,Z1658⟩,(R u45 (R u43 Z2394 43) 45)⟩,⟨⟨Z180,Z3858,Z180,Z180⟩,⟨(R u87 Z1070 87),Z5403,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1875,(R (R Z7322 u16 16) u80 80),Z1875,Z1875⟩,(R u113 Z2604 113)⟩,⟨⟨(R u87 Z334 87),Z4348,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1218,(R (R Z6234 u16 16) u80 80),Z1218,Z1218⟩,⟨Z2046,(R (R (R Z7396 u16 16) u64 64) u80 80),Z2046,Z2046⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R Z4797 u62 62) u126 126),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u60 (R u27 Z1423 27) 60),(R Z6851 u30 30),(R u60 (R u27 Z1423 27) 60),(R u60 (R u27 Z1423 27) 60)⟩,⟨(R u107 Z2227 107),(R Z7658 u30 30),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3653,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z986 u91 91),(R (R (R Z5170 u62 62) u78 78) u126 126),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7182 u16 16) u80 80),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R Z2484 u80 80)⟩,⟨⟨(R u1 Z206 1),Z3886,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1111,(R (R Z5497 u62 62) u126 126),Z1111,Z1111⟩,⟨(R u45 Z1899 45),(R (R Z7339 u16 16) u80 80),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R Z2677 u120 120)⟩,⟨⟨(R Z375 u16 16),(R (R Z4583 u62 62) u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1254,(R (R Z6280 u16 16) u80 80),Z1254,Z1254⟩,⟨Z2062,Z7430,Z2062,Z2062⟩,(R u90 Z2992 90)⟩,⟨⟨(R Z591 u16 16),Z4893,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1500,(R (R Z6922 u16 16) u80 80),Z1500,Z1500⟩,⟨(R u43 Z2247 43),Z7750,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3394⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3715,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1004,Z5215,Z1004,Z1004⟩,⟨Z1775,Z7233,Z1775,Z1775⟩,(R u113 Z2517 113)⟩,⟨⟨Z257,Z4104,Z257,Z257⟩,⟨Z1145,(R (R Z5759 u62 62) u126 126),Z1145,Z1145⟩,⟨Z1965,(R (R Z7358 u16 16) u80 80),Z1965,Z1965⟩,Z2734⟩,⟨⟨(R Z404 u80 80),(R (R Z4686 u62 62) u126 126),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u90 Z1342 90),(R Z6705 u64 64),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2090,Z7526,Z2090,Z2090⟩,(R u109 Z3143 109)⟩,⟨⟨(R u109 Z660 109),Z4942,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u90 Z1556 90),Z6959,(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u45 Z2302 45),Z7808,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3456⟩⟩,⟨⟨⟨Z159,Z3763,Z159,Z159⟩,⟨Z1027,(R (R Z5301 u62 62) u126 126),Z1027,Z1027⟩,⟨(R u107 Z1828 107),(R (R Z7304 u16 16) u80 80),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2550 113)⟩,⟨⟨(R Z297 u78 78),(R (R (R Z4184 u62 62) u78 78) u126 126),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1189 87),(R (R Z5830 u62 62) u126 126),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1989,(R (R Z7377 u16 16) u80 80),Z1989,Z1989⟩,(R u56 Z2795 56)⟩,⟨⟨Z477,Z4745,Z477,Z477⟩,⟨(R u90 Z1358 90),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨Z2176,(R Z7600 u30 30),Z2176,Z2176⟩,Z3260⟩,⟨⟨Z764,Z5014,Z764,Z764⟩,⟨(R u87 Z1606 87),(R Z7005 u30 30),(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u109 Z2326 109),Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3547,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z776,Z5024,Z776,Z776⟩,⟨Z1614,Z7023,Z1614,Z1614⟩,(R u45 Z2331 45)⟩,⟨⟨Z164,Z3773,Z164,Z164⟩,⟨Z1033,Z5364,Z1033,Z1033⟩,⟨Z1850,(R (R Z7309 u16 16) u80 80),Z1850,Z1850⟩,(R u113 Z2555 113)⟩,⟨⟨Z305,(R (R Z4246 u62 62) u126 126),Z305,Z305⟩,⟨(R u87 Z1194 87),(R (R Z5852 u62 62) u126 126),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1996,(R (R Z7383 u16 16) u80 80),Z1996,Z1996⟩,(R u87 Z2833 87)⟩,⟨⟨(R u90 Z495 90),(R Z4761 u78 78),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u27 Z1371 27),Z6788,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2203,(R Z7643 u30 30),Z2203,Z2203⟩,(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3618,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z923 90),(R Z5083 u78 78),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1669,(R (R Z7066 u16 16) u80 80),Z1669,Z1669⟩,(R u109 (R u107 Z2421 107) 109)⟩,⟨⟨Z185,Z3863,Z185,Z185⟩,⟨(R u87 Z1083 87),Z5456,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1880,(R (R Z7328 u16 16) u80 80),Z1880,Z1880⟩,Z2628⟩,⟨⟨(R u87 Z342 87),Z4520,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1228 87),(R (R Z6248 u16 16) u80 80),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2051,Z7411,Z2051,Z2051⟩,(R u49 Z2902 49)⟩,⟨⟨(R u107 Z551 107),Z4812,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u90 Z1451 90),(R Z6882 u64 64),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2234 107),Z7674,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3674,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z993,(R Z5182 u78 78),Z993,Z993⟩,⟨Z1743,Z7189,Z1743,Z1743⟩,(R u113 Z2506 113)⟩,⟨⟨(R u65 Z231 65),Z4016,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1129,Z5719,Z1129,Z1129⟩,⟨(R u109 Z1931 109),(R (R (R Z7344 u16 16) u30 30) u80 80),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u49 Z2694 49)⟩,⟨⟨Z380,Z4620,Z380,Z380⟩,⟨(R u90 Z1287 90),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2067,(R Z7454 u30 30),Z2067,Z2067⟩,(R u60 Z3067 60)⟩,⟨⟨(R Z614 u80 80),(R Z4911 u78 78),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1507,(R (R Z6927 u16 16) u80 80),Z1507,Z1507⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z7762 u64 64),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3722,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1009,Z5262,Z1009,Z1009⟩,⟨Z1782,(R (R Z7293 u16 16) u80 80),Z1782,Z1782⟩,Z2522⟩,⟨⟨Z267,(R Z4126 u78 78),Z267,Z267⟩,⟨(R u87 Z1178 87),(R (R Z5781 u62 62) u126 126),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1973,(R (R (R Z7364 u16 16) u30 30) u80 80),Z1973,Z1973⟩,Z2770⟩,⟨⟨(R u65 Z437 65),(R (R Z4704 u62 62) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1347 90),(R (R Z6748 u16 16) u80 80),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R Z2100 u120 120),Z7567,(R Z2100 u120 120),(R Z2100 u120 120)⟩,Z3211⟩,⟨⟨(R Z693 u16 16),Z4951,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1576,(R Z6973 u30 30),Z1576,Z1576⟩,⟨(R u45 Z2309 45),(R Z7829 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3559,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5040 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z7037 u16 16) u80 80),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,(R u45 Z2338 45)⟩,⟨⟨Z173,Z3829,Z173,Z173⟩,⟨Z1038,Z5373,Z1038,Z1038⟩,⟨Z1859,(R (R Z7314 u16 16) u80 80),Z1859,Z1859⟩,(R u49 Z2576 49)⟩,⟨⟨(R Z323 u23 23),Z4290,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1198 87),(R (R Z5868 u62 62) u126 126),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2018,(R (R Z7388 u16 16) u80 80),Z2018,Z2018⟩,(R u56 Z2844 56)⟩,⟨⟨(R u90 Z505 90),Z4773,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R (R u27 Z1385 27) u59 59),Z6819,(R (R u27 Z1385 27) u59 59),(R (R u27 Z1385 27) u59 59)⟩,⟨(R u43 Z2212 43),Z7648,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z928,(R Z5142 u78 78),Z928,Z928⟩,⟨(R Z1675 u80 80),(R (R Z7174 u16 16) u80 80),(R Z1675 u80 80),(R Z1675 u80 80)⟩,(R (R Z2458 u16 16) u64 64)⟩,⟨⟨Z189,Z3875,Z189,Z189⟩,⟨Z1098,Z5475,Z1098,Z1098⟩,⟨Z1886,(R (R Z7332 u16 16) u80 80),Z1886,Z1886⟩,(R u60 (R u56 Z2646 56) 60)⟩,⟨⟨Z348,(R (R Z4546 u62 62) u126 126),Z348,Z348⟩,⟨(R u87 Z1233 87),(R (R (R Z6258 u16 16) u30 30) u80 80),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u56 Z2055 56),Z7415,(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u113 Z2937 113)⟩,⟨⟨Z573,(R (R Z4866 u62 62) u126 126),Z573,Z573⟩,⟨Z1466,(R Z6908 u30 30),Z1466,Z1466⟩,⟨(R u107 Z2240 107),(R Z7686 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3683,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z997,Z5199,Z997,Z997⟩,⟨Z1756,Z7198,Z1756,Z1756⟩,(R u113 Z2510 113)⟩,⟨⟨(R u65 Z239 65),Z4048,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1136,(R (R Z5736 u62 62) u126 126),Z1136,Z1136⟩,⟨Z1949,(R (R Z7351 u16 16) u80 80),Z1949,Z1949⟩,(R u113 Z2714 113)⟩,⟨⟨Z391,(R (R Z4644 u62 62) u126 126),Z391,Z391⟩,⟨(R u90 Z1335 90),(R Z6416 u30 30),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2077,(R Z7459 u30 30),Z2077,Z2077⟩,(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩,⟨⟨Z618,Z4928,Z618,Z618⟩,⟨Z1514,(R (R (R Z6931 u16 16) u64 64) u80 80),Z1514,Z1514⟩,⟨(R u107 Z2273 107),(R Z7787 u30 30),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3739,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1019,(R (R Z5275 u62 62) u126 126),Z1019,Z1019⟩,⟨(R u43 Z1793 43),(R (R Z7297 u16 16) u80 80),(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R u49 Z2526 49)⟩,⟨⟨Z285,(R Z4160 u78 78),Z285,Z285⟩,⟨(R u87 Z1182 87),Z5802,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1982,(R (R (R Z7368 u16 16) u30 30) u80 80),Z1982,Z1982⟩,(R Z2783 u120 120)⟩,⟨⟨Z455,(R (R Z4732 u62 62) u126 126),Z455,Z455⟩,⟨(R u90 Z1351 90),(R (R Z6767 u16 16) u80 80),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7574,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R Z3237 u59 59)⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4961,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u27 Z1584 27),Z6979,(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u109 Z2315 109),(R Z7848 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3578,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5049 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z7055 u16 16) u80 80),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R (R Z2381 u78 78) u126 126)⟩,⟨⟨Z177,Z3847,Z177,Z177⟩,⟨(R Z1064 u23 23),(R (R Z5395 u62 62) u126 126),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1866,(R (R Z7318 u16 16) u80 80),Z1866,Z1866⟩,(R u49 Z2591 49)⟩,⟨⟨Z331,(R (R Z4305 u62 62) u126 126),Z331,Z331⟩,⟨Z1215,(R Z6068 u30 30),Z1215,Z1215⟩,⟨Z2038,(R (R Z7392 u16 16) u80 80),Z2038,Z2038⟩,(R u56 Z2853 56)⟩,⟨⟨(R u43 Z519 43),Z4789,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u60 (R u27 Z1420 27) 60),(R Z6828 u64 64),(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,⟨(R u43 Z2223 43),(R Z7655 u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3649,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z968 87),(R Z5160 u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7178 u16 16) u80 80),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2478⟩,⟨⟨Z193,Z3883,Z193,Z193⟩,⟨Z1105,Z5487,Z1105,Z1105⟩,⟨Z1890,(R (R Z7336 u16 16) u80 80),Z1890,Z1890⟩,Z2670⟩,⟨⟨Z359,Z4552,Z359,Z359⟩,⟨Z1241,(R (R Z6271 u16 16) u80 80),Z1241,Z1241⟩,⟨(R u56 Z2059 56),(R Z7425 u30 30),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u60 Z2960 60)⟩,⟨⟨(R Z588 u16 16),(R (R Z4881 u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1491 u30 30),(R (R Z6919 u16 16) u80 80),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u43 Z2244 43),Z7744,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3388⟩⟩,⟨⟨⟨Z88,Z3708,Z88,Z88⟩,⟨Z1001,Z5211,Z1001,Z1001⟩,⟨Z1771,Z7223,Z1771,Z1771⟩,(R u113 Z2514 113)⟩,⟨⟨Z251,Z4098,Z251,Z251⟩,⟨Z1142,(R (R Z5745 u62 62) u126 126),Z1142,Z1142⟩,⟨Z1956,(R (R Z7355 u16 16) u80 80),Z1956,Z1956⟩,(R u113 Z2725 113)⟩,⟨⟨(R Z400 u80 80),(R (R Z4667 u62 62) u126 126),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u90 Z1339 90),(R Z6586 u30 30),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2084,Z7502,Z2084,Z2084⟩,(R u45 Z3119 45)⟩,⟨⟨(R u45 Z634 45),Z4932,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u90 Z1546 90),Z6939,(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u45 Z2299 45),Z7799,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3452⟩⟩,⟨⟨⟨Z146,Z3760,Z146,Z146⟩,⟨Z1024,Z5292,Z1024,Z1024⟩,⟨Z1807,(R (R Z7301 u16 16) u80 80),Z1807,Z1807⟩,(R u49 Z2531 49)⟩,⟨⟨(R Z294 u78 78),(R (R (R Z4181 u62 62) u78 78) u126 126),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1186 87),(R (R Z5816 u62 62) u126 126),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1986,(R (R Z7373 u16 16) u80 80),Z1986,Z1986⟩,Z2787⟩,⟨⟨Z466,Z4742,Z466,Z466⟩,⟨(R u90 Z1355 90),(R (R Z6774 u16 16) u80 80),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7596 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3244⟩,⟨⟨(R Z748 u16 16),Z5007,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u87 Z1600 87),Z6995,(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R u109 Z2323 109),Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z907 u26 26),(R Z5063 u78 78),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1660,(R (R Z7060 u16 16) u80 80),Z1660,Z1660⟩,(R u45 (R u43 Z2395 43) 45)⟩,⟨⟨Z181,Z3859,Z181,Z181⟩,⟨(R u87 Z1071 87),(R (R Z5406 u62 62) u126 126),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1876,(R (R (R Z7323 u16 16) u30 30) u80 80),Z1876,Z1876⟩,(R u113 Z2605 113)⟩,⟨⟨Z335,(R (R Z4361 u62 62) u126 126),Z335,Z335⟩,⟨(R u56 Z1219 56),(R (R Z6236 u16 16) u80 80),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2047,(R (R (R Z7397 u16 16) u64 64) u80 80),Z2047,Z2047⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z4798,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u60 Z1431 60),(R Z6852 u30 30),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u107 Z2228 107),Z7660,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3654,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z989,(R Z5172 u78 78),Z989,Z989⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7183 u16 16) u80 80),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R Z2485 u80 80)⟩,⟨⟨(R u65 Z221 65),Z3898,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1114,Z5498,Z1114,Z1114⟩,⟨(R u45 Z1904 45),(R (R Z7340 u16 16) u80 80),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R Z2678 u124 124)⟩,⟨⟨Z376,(R (R Z4584 u62 62) u126 126),Z376,Z376⟩,⟨(R u27 Z1266 27),(R (R Z6286 u16 16) u80 80),(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨(R u56 Z2063 56),Z7440,(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z593,(R (R Z4896 u62 62) u126 126),Z593,Z593⟩,⟨Z1503,(R (R (R Z6923 u16 16) u30 30) u80 80),Z1503,Z1503⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z7753 u64 64),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3716,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1005,Z5216,Z1005,Z1005⟩,⟨Z1778,Z7234,Z1778,Z1778⟩,(R u113 Z2518 113)⟩,⟨⟨Z258,(R (R Z4114 u62 62) u126 126),Z258,Z258⟩,⟨Z1146,Z5760,Z1146,Z1146⟩,⟨Z1966,(R (R Z7360 u16 16) u80 80),Z1966,Z1966⟩,(R u56 Z2737 56)⟩,⟨⟨(R Z405 u80 80),(R (R Z4688 u62 62) u126 126),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u90 Z1343 90),(R (R Z6715 u16 16) u80 80),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2093,Z7527,Z2093,Z2093⟩,(R u109 Z3145 109)⟩,⟨⟨(R u109 Z663 109),Z4943,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R Z1569 u78 78) u126 126),Z6961,(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,⟨(R u45 Z2303 45),Z7818,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3458⟩⟩,⟨⟨⟨Z160,Z3764,Z160,Z160⟩,⟨Z1028,Z5302,Z1028,Z1028⟩,⟨Z1833,(R (R Z7305 u16 16) u80 80),Z1833,Z1833⟩,(R u113 Z2551 113)⟩,⟨⟨(R Z298 u78 78),Z4190,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1190 87),(R (R Z5837 u62 62) u126 126),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1990,(R (R Z7378 u16 16) u80 80),Z1990,Z1990⟩,Z2827⟩,⟨⟨(R Z483 u26 26),Z4746,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1359 90),Z6779,(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨Z2177,(R Z7601 u30 30),Z2177,Z2177⟩,Z3261⟩,⟨⟨(R Z772 u80 80),Z5015,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u87 Z1607 87),(R Z7007 u30 30),(R u87 Z1607 87),(R u87 Z1607 87)⟩,(R u109 Z2327 109),Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3553,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5027 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u87 Z1618 87),Z7024,(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u45 Z2333 45)⟩,⟨⟨Z166,Z3823,Z166,Z166⟩,⟨Z1034,Z5367,Z1034,Z1034⟩,⟨Z1853,(R (R Z7310 u16 16) u80 80),Z1853,Z1853⟩,(R u113 Z2556 113)⟩,⟨⟨Z309,(R (R Z4247 u62 62) u126 126),Z309,Z309⟩,⟨(R u87 Z1195 87),(R (R Z5855 u62 62) u126 126),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2006,(R (R Z7384 u16 16) u80 80),Z2006,Z2006⟩,(R Z2834 u120 120)⟩,⟨⟨(R u90 Z499 90),(R (R (R Z4766 u62 62) u78 78) u126 126),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u27 Z1372 27),Z6794,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2204,Z7644,Z2204,Z2204⟩,(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 Z924 90),(R (R (R Z5086 u62 62) u78 78) u126 126),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R Z1672 u80 80),(R Z7081 u64 64),(R Z1672 u80 80),(R Z1672 u80 80)⟩,Z2435⟩,⟨⟨Z186,Z3864,Z186,Z186⟩,⟨Z1093,Z5458,Z1093,Z1093⟩,⟨Z1882,(R (R Z7329 u16 16) u80 80),Z1882,Z1882⟩,(R u60 (R u56 Z2633 56) 60)⟩,⟨⟨(R u87 Z343 87),Z4530,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1229 87),(R (R Z6250 u16 16) u80 80),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u56 Z2052 56),Z7412,(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u107 Z556 107),(R (R Z4857 u62 62) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u90 Z1453 90),(R (R Z6885 u16 16) u80 80),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u107 Z2237 107),(R Z7677 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3675,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z994,(R (R (R Z5185 u62 62) u78 78) u126 126),Z994,Z994⟩,⟨Z1744,Z7190,Z1744,Z1744⟩,(R u113 Z2507 113)⟩,⟨⟨(R u65 Z232 65),Z4020,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1131,(R (R Z5723 u62 62) u126 126),Z1131,Z1131⟩,⟨Z1939,(R (R Z7347 u16 16) u80 80),Z1939,Z1939⟩,(R u113 Z2708 113)⟩,⟨⟨Z382,Z4628,Z382,Z382⟩,⟨(R u90 Z1290 90),Z6309,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u56 Z2068 56),(R Z7455 u30 30),(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩,⟨⟨Z615,(R Z4916 u78 78),Z615,Z615⟩,⟨Z1509,(R (R Z6928 u16 16) u80 80),Z1509,Z1509⟩,⟨(R u107 Z2269 107),(R Z7771 u30 30),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3724,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1016,(R (R Z5266 u62 62) u126 126),Z1016,Z1016⟩,⟨Z1784,(R (R Z7294 u16 16) u80 80),Z1784,Z1784⟩,(R u49 Z2523 49)⟩,⟨⟨Z276,(R Z4128 u78 78),Z276,Z276⟩,⟨(R u87 Z1179 87),(R (R Z5788 u62 62) u126 126),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1975,(R (R (R Z7365 u16 16) u30 30) u80 80),Z1975,Z1975⟩,Z2779⟩,⟨⟨(R u65 Z440 65),Z4708,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1348 90),(R (R Z6764 u16 16) u80 80),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R Z2101 u120 120),Z7568,(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4955,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u27 Z1578 27),Z6974,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u45 Z2310 45),Z7833,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3560,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5042,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z7052 u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u109 Z2356 109)⟩,⟨⟨Z174,Z3830,Z174,Z174⟩,⟨Z1040,(R (R Z5380 u62 62) u126 126),Z1040,Z1040⟩,⟨Z1861,(R (R Z7315 u16 16) u80 80),Z1861,Z1861⟩,(R u49 Z2578 49)⟩,⟨⟨Z328,Z4291,Z328,Z328⟩,⟨(R u87 Z1199 87),(R (R Z6037 u16 16) u80 80),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2020,(R (R Z7389 u16 16) u80 80),Z2020,Z2020⟩,(R u56 Z2846 56)⟩,⟨⟨(R Z507 u78 78),Z4777,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1413,(R Z6820 u30 30),Z1413,Z1413⟩,⟨(R u43 Z2214 43),(R Z7651 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3637,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z932,(R (R (R Z5146 u62 62) u78 78) u126 126),Z932,Z932⟩,⟨(R Z1676 u80 80),(R (R Z7175 u16 16) u80 80),(R Z1676 u80 80),(R Z1676 u80 80)⟩,(R (R Z2459 u16 16) u64 64)⟩,⟨⟨Z190,Z3880,Z190,Z190⟩,⟨Z1099,(R (R Z5479 u62 62) u126 126),Z1099,Z1099⟩,⟨Z1887,(R (R Z7333 u16 16) u80 80),Z1887,Z1887⟩,(R u56 Z2647 56)⟩,⟨⟨Z353,(R (R Z4548 u62 62) u126 126),Z353,Z353⟩,⟨(R u87 Z1235 87),(R (R (R Z6260 u16 16) u30 30) u80 80),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2056,Z7419,Z2056,Z2056⟩,Z2942⟩,⟨⟨Z579,Z4867,Z579,Z579⟩,⟨Z1477,Z6910,Z1477,Z1477⟩,⟨(R u107 Z2241 107),(R Z7736 u30 30),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3684,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z998,Z5202,Z998,Z998⟩,⟨Z1768,Z7215,Z1768,Z1768⟩,(R u113 Z2511 113)⟩,⟨⟨Z244,(R Z4052 u78 78),Z244,Z244⟩,⟨Z1138,Z5738,Z1138,Z1138⟩,⟨Z1950,(R (R (R Z7352 u16 16) u64 64) u80 80),Z1950,Z1950⟩,(R u113 Z2718 113)⟩,⟨⟨Z392,Z4648,Z392,Z392⟩,⟨(R u90 Z1336 90),(R Z6458 u30 30),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2079,Z7464,Z2079,Z2079⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u45 Z622 45),Z4929,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1515,Z6933,Z1515,Z1515⟩,⟨(R u107 Z2275 107),(R (R Z7790 u30 30) u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1020,Z5279,Z1020,Z1020⟩,⟨(R u43 Z1801 43),(R (R (R Z7298 u16 16) u30 30) u80 80),(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u49 Z2528 49)⟩,⟨⟨Z286,(R Z4168 u78 78),Z286,Z286⟩,⟨(R u87 Z1183 87),(R (R Z5805 u62 62) u126 126),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1983,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u80 80),Z1983,Z1983⟩,(R (R Z2784 u120 120) u126 126)⟩,⟨⟨Z459,Z4734,Z459,Z459⟩,⟨(R u90 Z1352 90),(R (R Z6769 u16 16) u80 80),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7577 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3238⟩,⟨⟨Z724,(R (R Z4964 u62 62) u126 126),Z724,Z724⟩,⟨(R u27 Z1585 27),(R Z6981 u64 64),(R u27 Z1585 27),(R u27 Z1585 27)⟩,(R u109 Z2316 109),Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z883,Z5050,Z883,Z883⟩,⟨Z1653,(R (R Z7056 u16 16) u80 80),Z1653,Z1653⟩,(R u45 (R u43 Z2383 43) 45)⟩,⟨⟨Z178,Z3848,Z178,Z178⟩,⟨(R Z1065 u23 23),Z5397,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1867,(R (R Z7320 u16 16) u80 80),Z1867,Z1867⟩,(R u113 Z2602 113)⟩,⟨⟨(R u87 Z332 87),(R (R Z4306 u62 62) u126 126),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u56 Z1216 56),(R (R Z6170 u16 16) u80 80),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2043,(R (R Z7393 u16 16) u80 80),Z2043,Z2043⟩,(R u56 Z2856 56)⟩,⟨⟨(R u43 Z521 43),Z4790,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u27 Z1421 27),(R Z6839 u30 30),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R (R u43 Z2225 43) u59 59),(R Z7656 u30 30),(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3651,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z969 87),(R (R (R Z5163 u62 62) u78 78) u126 126),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R Z7179 u16 16) u30 30) u80 80),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,Z2482⟩,⟨⟨Z194,Z3884,Z194,Z194⟩,⟨Z1107,Z5488,Z1107,Z1107⟩,⟨(R u45 Z1892 45),(R (R Z7337 u16 16) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨Z360,(R (R Z4581 u62 62) u126 126),Z360,Z360⟩,⟨Z1244,(R (R Z6273 u16 16) u80 80),Z1244,Z1244⟩,⟨Z2060,Z7426,Z2060,Z2060⟩,(R (R Z2971 u26 26) u62 62)⟩,⟨⟨Z589,(R (R Z4887 u62 62) u126 126),Z589,Z589⟩,⟨Z1496,(R (R Z6920 u16 16) u80 80),Z1496,Z1496⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z7747 u64 64),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3710,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1002,Z5213,Z1002,Z1002⟩,⟨Z1772,Z7228,Z1772,Z1772⟩,(R u113 Z2515 113)⟩,⟨⟨Z255,Z4100,Z255,Z255⟩,⟨Z1143,(R (R Z5752 u62 62) u126 126),Z1143,Z1143⟩,⟨Z1962,(R (R Z7356 u16 16) u80 80),Z1962,Z1962⟩,(R u113 Z2726 113)⟩,⟨⟨(R Z401 u80 80),(R (R Z4668 u62 62) u126 126),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u90 Z1340 90),(R Z6588 u30 30),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2086,(R Z7503 u30 30),Z2086,Z2086⟩,(R u45 Z3121 45)⟩,⟨⟨(R u109 Z657 109),(R (R Z4935 u62 62) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1547,Z6942,Z1547,Z1547⟩,⟨(R u45 Z2300 45),Z7803,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3454⟩⟩,⟨⟨⟨Z152,Z3761,Z152,Z152⟩,⟨Z1025,(R (R Z5296 u62 62) u126 126),Z1025,Z1025⟩,⟨(R u107 Z1815 107),(R (R Z7302 u16 16) u80 80),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u49 Z2532 49)⟩,⟨⟨(R Z295 u78 78),(R (R (R Z4182 u62 62) u78 78) u126 126),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1187 87),(R (R Z5821 u62 62) u126 126),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1987,(R (R Z7375 u16 16) u80 80),Z1987,Z1987⟩,(R u56 Z2790 56)⟩,⟨⟨Z470,Z4743,Z470,Z470⟩,⟨(R u90 Z1356 90),(R (R Z6775 u16 16) u80 80),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨Z2155,(R Z7598 u30 30),Z2155,Z2155⟩,Z3246⟩,⟨⟨(R Z749 u16 16),(R (R Z5010 u62 62) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1601,Z6997,Z1601,Z1601⟩,(R u109 Z2324 109),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3615,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z908 u26 26),(R Z5067 u78 78),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1662,(R (R Z7062 u16 16) u80 80),Z1662,Z1662⟩,(R u109 (R u107 Z2409 107) 109)⟩,⟨⟨Z182,Z3860,Z182,Z182⟩,⟨(R u87 Z1072 87),Z5407,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1877,(R (R Z7325 u16 16) u80 80),Z1877,Z1877⟩,(R u113 Z2614 113)⟩,⟨⟨(R u87 Z336 87),(R (R Z4362 u62 62) u126 126),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u56 Z1220 56),(R (R Z6242 u16 16) u80 80),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2048,Z7399,Z2048,Z2048⟩,(R (R u56 Z2865 56) u64 64)⟩,⟨⟨(R u107 Z542 107),Z4805,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u60 Z1432 60),Z6856,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u107 Z2229 107),Z7661,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3656,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z990,(R Z5173 u78 78),Z990,Z990⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7184 u16 16) u80 80),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R Z2486 u80 80)⟩,⟨⟨(R u65 Z225 65),Z3974,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1123,(R (R Z5501 u62 62) u126 126),Z1123,Z1123⟩,⟨(R u109 Z1918 109),(R (R Z7341 u16 16) u80 80),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨(R Z377 u16 16),Z4592,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u27 Z1267 27),(R (R Z6288 u16 16) u80 80),(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨Z2064,Z7445,Z2064,Z2064⟩,(R u107 Z3037 107)⟩,⟨⟨Z605,(R (R Z4903 u62 62) u126 126),Z605,Z605⟩,⟨Z1504,(R (R Z6924 u16 16) u80 80),Z1504,Z1504⟩,⟨(R u43 Z2249 43),Z7754,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3718,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1006,Z5217,Z1006,Z1006⟩,⟨Z1779,Z7253,Z1779,Z1779⟩,(R u113 Z2519 113)⟩,⟨⟨Z261,(R (R Z4116 u62 62) u126 126),Z261,Z261⟩,⟨Z1147,(R (R Z5766 u62 62) u126 126),Z1147,Z1147⟩,⟨Z1967,(R (R (R Z7361 u16 16) u64 64) u80 80),Z1967,Z1967⟩,(R u56 Z2738 56)⟩,⟨⟨Z406,Z4692,Z406,Z406⟩,⟨(R u90 Z1344 90),Z6723,(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R Z2096 u120 120),Z7552,(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u109 Z664 109),Z4946,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1572,(R Z6962 u30 30),Z1572,Z1572⟩,⟨(R u45 Z2306 45),Z7819,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3460⟩⟩,⟨⟨⟨Z161,Z3767,Z161,Z161⟩,⟨Z1029,(R (R Z5305 u62 62) u126 126),Z1029,Z1029⟩,⟨Z1837,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1837,Z1837⟩,(R u113 Z2552 113)⟩,⟨⟨(R Z299 u78 78),Z4212,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1191 87),(R (R Z5841 u62 62) u126 126),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1991,(R (R Z7379 u16 16) u80 80),Z1991,Z1991⟩,(R u87 Z2828 87)⟩,⟨⟨(R Z484 u26 26),(R (R Z4749 u62 62) u126 126),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u27 Z1361 27),Z6781,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨Z2178,(R Z7603 u30 30),Z2178,Z2178⟩,Z3262⟩,⟨⟨(R Z773 u80 80),(R (R Z5019 u62 62) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1608,Z7012,Z1608,Z1608⟩,(R u109 Z2328 109),Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3555,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5031,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1625,(R Z7026 u64 64),Z1625,Z1625⟩,(R u45 Z2334 45)⟩,⟨⟨Z167,Z3826,Z167,Z167⟩,⟨Z1036,(R (R Z5371 u62 62) u126 126),Z1036,Z1036⟩,⟨Z1856,(R (R (R Z7311 u16 16) u30 30) u80 80),Z1856,Z1856⟩,(R u113 Z2557 113)⟩,⟨⟨Z315,(R (R Z4248 u62 62) u126 126),Z315,Z315⟩,⟨(R u87 Z1196 87),Z5856,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2009,(R (R Z7386 u16 16) u80 80),Z2009,Z2009⟩,(R u56 Z2841 56)⟩,⟨⟨Z500,Z4768,Z500,Z500⟩,⟨(R (R u27 Z1383 27) u59 59),Z6796,(R (R u27 Z1383 27) u59 59),(R (R u27 Z1383 27) u59 59)⟩,⟨Z2205,Z7646,Z2205,Z2205⟩,(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨⟨Z35,Z3620,Z35,Z35⟩,⟨(R u90 Z926 90),(R (R (R Z5100 u62 62) u78 78) u126 126),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1673,(R Z7117 u64 64),Z1673,Z1673⟩,(R Z2456 u64 64)⟩,⟨⟨Z187,Z3866,Z187,Z187⟩,⟨Z1095,(R (R Z5462 u62 62) u126 126),Z1095,Z1095⟩,⟨Z1884,(R (R Z7330 u16 16) u80 80),Z1884,Z1884⟩,(R u60 (R u56 Z2639 56) 60)⟩,⟨⟨(R u87 Z345 87),Z4532,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1230 87),(R (R Z6253 u16 16) u80 80),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2053,Z7413,Z2053,Z2053⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z559 u91 91),Z4858,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1456,(R (R Z6901 u16 16) u80 80),Z1456,Z1456⟩,⟨(R u107 Z2238 107),Z7678,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3677,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z995,(R (R (R Z5192 u62 62) u78 78) u126 126),Z995,Z995⟩,⟨Z1754,(R Z7193 u30 30),Z1754,Z1754⟩,(R u113 Z2508 113)⟩,⟨⟨(R u65 Z233 65),(R (R Z4042 u62 62) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1133,(R (R Z5730 u62 62) u126 126),Z1133,Z1133⟩,⟨Z1943,(R (R Z7348 u16 16) u80 80),Z1943,Z1943⟩,(R u113 Z2712 113)⟩,⟨⟨Z383,Z4632,Z383,Z383⟩,⟨(R Z1306 u91 91),(R Z6314 u30 30),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u56 Z2069 56),(R Z7456 u30 30),(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩,⟨⟨(R Z616 u80 80),(R (R (R Z4919 u62 62) u78 78) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1510,(R (R Z6929 u16 16) u80 80),Z1510,Z1510⟩,⟨(R u107 Z2270 107),(R (R Z7775 u30 30) u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3733,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1017,Z5267,Z1017,Z1017⟩,⟨(R u43 Z1789 43),(R (R Z7295 u16 16) u80 80),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2524 49)⟩,⟨⟨Z277,(R Z4132 u78 78),Z277,Z277⟩,⟨(R u87 Z1180 87),(R (R Z5794 u62 62) u126 126),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1979,(R (R (R Z7366 u16 16) u30 30) u80 80),Z1979,Z1979⟩,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨(R u65 Z446 65),(R (R Z4729 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1349 90),(R (R Z6765 u16 16) u80 80),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7569 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4958,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u27 Z1579 27),Z6976,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u45 Z2311 45),(R Z7836 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5045 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z7053 u16 16) u80 80),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u109 Z2357 109)⟩,⟨⟨Z175,Z3831,Z175,Z175⟩,⟨Z1041,Z5384,Z1041,Z1041⟩,⟨Z1862,(R (R Z7316 u16 16) u80 80),Z1862,Z1862⟩,(R u49 Z2579 49)⟩,⟨⟨(R u87 Z329 87),Z4292,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1201,(R (R Z6038 u16 16) u80 80),Z1201,Z1201⟩,⟨Z2021,(R (R Z7390 u16 16) u80 80),Z2021,Z2021⟩,(R u56 Z2847 56)⟩,⟨⟨Z512,(R (R Z4782 u62 62) u126 126),Z512,Z512⟩,⟨(R u27 Z1418 27),Z6821,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u43 Z2216 43),(R Z7653 u30 30),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z936,(R (R (R Z5155 u62 62) u78 78) u126 126),Z936,Z936⟩,⟨(R Z1677 u80 80),(R (R Z7176 u16 16) u80 80),(R Z1677 u80 80),(R Z1677 u80 80)⟩,(R (R Z2460 u16 16) u64 64)⟩,⟨⟨Z191,Z3881,Z191,Z191⟩,⟨Z1101,Z5481,Z1101,Z1101⟩,⟨Z1888,(R (R (R Z7334 u16 16) u30 30) u80 80),Z1888,Z1888⟩,(R u60 Z2648 60)⟩,⟨⟨Z354,Z4550,Z354,Z354⟩,⟨Z1238,(R (R Z6266 u16 16) u80 80),Z1238,Z1238⟩,⟨(R u56 Z2057 56),Z7423,(R u56 Z2057 56),(R u56 Z2057 56)⟩,Z2946⟩,⟨⟨(R Z586 u16 16),Z4870,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1489 u30 30),(R (R Z6917 u16 16) u80 80),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨Z2242,(R Z7737 u30 30),Z2242,Z2242⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3688,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z999,Z5203,Z999,Z999⟩,⟨Z1769,Z7217,Z1769,Z1769⟩,(R u113 Z2512 113)⟩,⟨⟨Z247,Z4080,Z247,Z247⟩,⟨Z1140,(R (R Z5741 u62 62) u126 126),Z1140,Z1140⟩,⟨Z1953,(R (R (R Z7353 u16 16) u30 30) u80 80),Z1953,Z1953⟩,(R u113 Z2719 113)⟩,⟨⟨Z395,Z4656,Z395,Z395⟩,⟨(R u90 Z1337 90),(R Z6460 u30 30),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2080,Z7474,Z2080,Z2080⟩,Z3105⟩,⟨⟨(R u45 Z627 45),Z4930,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1516,Z6934,Z1516,Z1516⟩,⟨(R u107 Z2277 107),(R Z7791 u30 30),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3439⟩⟩,⟨⟨⟨Z139,Z3758,Z139,Z139⟩,⟨Z1021,(R (R Z5283 u62 62) u126 126),Z1021,Z1021⟩,⟨(R u43 Z1802 43),(R (R Z7299 u16 16) u80 80),(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u49 Z2529 49)⟩,⟨⟨Z289,(R Z4170 u78 78),Z289,Z289⟩,⟨(R u87 Z1184 87),Z5806,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1984,(R (R Z7371 u16 16) u80 80),Z1984,Z1984⟩,(R Z2785 u126 126)⟩,⟨⟨Z460,Z4735,Z460,Z460⟩,⟨(R u90 Z1353 90),(R (R (R Z6770 u16 16) u30 30) u80 80),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7584,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3241⟩,⟨⟨(R Z746 u16 16),Z4965,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1588,(R Z6992 u30 30),Z1588,Z1588⟩,(R u109 Z2317 109),Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3591,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z904 u26 26),(R (R Z5056 u62 62) u126 126),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1655,(R (R Z7058 u16 16) u80 80),Z1655,Z1655⟩,(R u45 (R u43 Z2393 43) 45)⟩,⟨⟨Z179,Z3854,Z179,Z179⟩,⟨(R Z1068 u23 23),(R (R Z5401 u62 62) u126 126),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1869,(R (R Z7321 u16 16) u80 80),Z1869,Z1869⟩,(R u113 Z2603 113)⟩,⟨⟨Z333,(R (R Z4308 u62 62) u126 126),Z333,Z333⟩,⟨(R u56 Z1217 56),(R (R Z6172 u16 16) u80 80),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2044,(R (R (R Z7394 u16 16) u64 64) u80 80),Z2044,Z2044⟩,(R u56 Z2859 56)⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4793,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u60 (R u27 Z1422 27) 60),Z6843,(R u60 (R u27 Z1422 27) 60),(R u60 (R u27 Z1422 27) 60)⟩,⟨(R u107 Z2226 107),(R Z7657 u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3652,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z981 87),(R Z5166 u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z7181 u16 16) u80 80),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R Z2483 u80 80)⟩,⟨⟨(R u1 Z200 1),Z3885,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1108,(R (R Z5492 u62 62) u126 126),Z1108,Z1108⟩,⟨(R u45 Z1898 45),(R (R Z7338 u16 16) u80 80),(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨Z365,(R (R Z4582 u62 62) u126 126),Z365,Z365⟩,⟨(R Z1253 u120 120),(R (R Z6278 u16 16) u80 80),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u56 Z2061 56),Z7429,(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u90 Z2982 90)⟩,⟨⟨(R Z590 u16 16),(R (R Z4892 u62 62) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1499,(R (R Z6921 u16 16) u80 80),Z1499,Z1499⟩,⟨(R u43 Z2246 43),Z7749,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3712,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1003,Z5214,Z1003,Z1003⟩,⟨Z1774,(R Z7229 u30 30),Z1774,Z1774⟩,(R u113 Z2516 113)⟩,⟨⟨Z256,Z4102,Z256,Z256⟩,⟨Z1144,Z5754,Z1144,Z1144⟩,⟨Z1964,(R (R Z7357 u16 16) u80 80),Z1964,Z1964⟩,Z2731⟩,⟨⟨(R Z403 u80 80),Z4676,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u90 Z1341 90),Z6609,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2088,Z7507,Z2088,Z2088⟩,(R u45 Z3125 45)⟩,⟨⟨(R u109 Z659 109),Z4936,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u90 Z1550 90),(R Z6945 u64 64),(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R u45 Z2301 45),Z7804,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3455⟩⟩,⟨⟨⟨Z158,Z3762,Z158,Z158⟩,⟨Z1026,Z5298,Z1026,Z1026⟩,⟨(R u107 Z1819 107),(R (R Z7303 u16 16) u80 80),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2549 113)⟩,⟨⟨Z296,(R (R (R Z4183 u62 62) u78 78) u126 126),Z296,Z296⟩,⟨(R u87 Z1188 87),(R (R Z5826 u62 62) u126 126),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1988,(R (R (R Z7376 u16 16) u64 64) u80 80),Z1988,Z1988⟩,(R u56 Z2793 56)⟩,⟨⟨Z472,Z4744,Z472,Z472⟩,⟨(R u90 Z1357 90),(R (R Z6777 u16 16) u80 80),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨Z2175,(R Z7599 u30 30),Z2175,Z2175⟩,Z3258⟩,⟨⟨Z750,Z5011,Z750,Z750⟩,⟨Z1602,(R Z7002 u30 30),Z1602,Z1602⟩,(R u109 Z2325 109),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3616,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 Z920 90),(R (R (R Z5071 u62 62) u78 78) u126 126),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1664,(R (R Z7064 u16 16) u80 80),Z1664,Z1664⟩,(R u109 (R u107 Z2419 107) 109)⟩,⟨⟨Z183,Z3861,Z183,Z183⟩,⟨Z1076,(R (R Z5410 u62 62) u126 126),Z1076,Z1076⟩,⟨Z1878,(R (R Z7326 u16 16) u80 80),Z1878,Z1878⟩,(R u113 Z2616 113)⟩,⟨⟨(R u87 Z340 87),(R (R Z4363 u62 62) u126 126),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u56 Z1221 56),(R (R Z6244 u16 16) u80 80),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2049,Z7401,Z2049,Z2049⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨(R u107 Z545 107),Z4806,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u60 Z1433 60),Z6869,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u107 Z2230 107),Z7662,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3660,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z991,(R (R (R Z5176 u62 62) u78 78) u126 126),Z991,Z991⟩,⟨Z1731,(R (R Z7185 u16 16) u80 80),Z1731,Z1731⟩,(R u49 Z2502 49)⟩,⟨⟨(R u65 Z226 65),Z4006,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1127,(R (R Z5508 u62 62) u126 126),Z1127,Z1127⟩,⟨(R u109 Z1924 109),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨(R Z378 u16 16),Z4604,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1279 u26 26),(R (R (R Z6289 u16 16) u64 64) u80 80),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u56 Z2065 56),Z7448,(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z612 u80 80),(R Z4904 u78 78),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1505,(R (R Z6925 u16 16) u80 80),Z1505,Z1505⟩,⟨(R u60 (R u43 Z2250 43) 60),Z7755,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3719,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1007,(R (R Z5220 u62 62) u126 126),Z1007,Z1007⟩,⟨Z1780,Z7278,Z1780,Z1780⟩,(R u113 Z2520 113)⟩,⟨⟨Z262,Z4120,Z262,Z262⟩,⟨(R u87 Z1175 87),(R (R Z5772 u62 62) u126 126),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1969,(R (R (R Z7362 u16 16) u30 30) u80 80),Z1969,Z1969⟩,(R u56 Z2746 56)⟩,⟨⟨(R u1 Z414 1),(R (R Z4701 u62 62) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1345 90),(R (R Z6732 u16 16) u80 80),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R Z2098 u120 120),Z7557,(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z665 u78 78),Z4947,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u27 Z1573 27),Z6967,(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u45 Z2307 45),Z7823,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3462⟩⟩,⟨⟨⟨Z162,Z3769,Z162,Z162⟩,⟨Z1031,(R (R Z5312 u62 62) u126 126),Z1031,Z1031⟩,⟨Z1847,(R (R Z7307 u16 16) u80 80),Z1847,Z1847⟩,(R u113 Z2553 113)⟩,⟨⟨Z300,Z4236,Z300,Z300⟩,⟨(R u87 Z1192 87),Z5842,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1993,(R (R Z7381 u16 16) u80 80),Z1993,Z1993⟩,Z2830⟩,⟨⟨(R u90 Z488 90),(R Z4757 u78 78),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u27 Z1362 27),(R Z6784 u30 30),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2201,Z7608,Z2201,Z2201⟩,Z3263⟩,⟨⟨(R Z774 u80 80),Z5020,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u87 Z1612 87),Z7017,(R u87 Z1612 87),(R u87 Z1612 87)⟩,Z2329,Z3522⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28421 ok28421)
