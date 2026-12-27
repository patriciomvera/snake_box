import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s41355 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1711436586065756268) (lf 1004384090159480844) (lf 57349)) (node (lf 7969822190145161576584) (lf 12080930844) (lf 6789149493632830849036) (lf 7969822190145161576584)) (node (lf 4362592287) (lf 8265096187314162008080) (lf 4362592287) (lf 4362592287)) (node (lf 1826971) (lf 9371720700947792756776) (lf 1826971) (lf 1826971))) (node (node (lf 40133852209157) (lf 3522841) (lf 122607493185586) (lf 40133852209157)) (node (lf 125906229502117) (lf 927848737165393964) (lf 936849888300892216) (lf 125906229502117)) (node (lf 57729796874249) (lf 7822257240352062128152) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852630117) (lf 1135001672419377196) (lf 7852630117) (lf 7852630117))) (node (node (lf 112709673787525) (lf 3424585) (lf 1004407181917274154) (lf 112709673787525)) (node (lf 59926672416811) (lf 918844288233209928) (lf 59926672416811) (lf 59926672416811)) (node (lf 61028331806735) (lf 954857684640038940) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943819) (lf 1008908577555349562) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403094675) (lf 3219847) (lf 1099000917779185732) (lf 10403094675)) (node (lf 101716973625493) (lf 1008885487810871312) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771141) (lf 1080956280149180446) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577880243) (lf 9371900862525073948744) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1204359) (lf 17114816703) (lf 950340894765252622) (lf 1204359)) (node (lf 837756402512576650) (lf 123158389325852) (lf 936836692953399310) (lf 837756402512576650)) (node (lf 175926223028272) (lf 900803493189877784) (lf 175926223028272) (lf 175926223028272)) (node (lf 778319) (lf 918826688061112360) (lf 778319) (lf 778319))) (node (node (lf 84122371432581) (lf 3326245) (lf 134155385176180) (lf 84122371432581)) (node (lf 22542605918217) (lf 123158390014048) (lf 8707628904894762926116) (lf 22542605918217)) (node (lf 8560262142083443753096) (lf 9298059816646293913624) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9003074085041038983332) (lf 9298113870836938735660) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9961593097067841052682) (lf 3359063) (lf 122609505796144) (lf 9961593097067841052682)) (node (lf 15906218149) (lf 954876383787122766) (lf 15906218149) (lf 15906218149)) (node (lf 44535523156041) (lf 900822184887795740) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057873069) (lf 9298086856935755857978) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 99516071190675) (lf 138551552344099) (lf 7674476113383164837896) (lf 99516071190675)) (node (lf 7986470963) (lf 7379454313390888255504) (lf 7986470963) (lf 7986470963)) (node (lf 974919) (lf 1008905283181477918) (lf 974919) (lf 974919)) (node (lf 16443547829) (lf 9371900865823608832078) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 2483200005) (lf 3252619) (lf 950373880114577422) (lf 2483200005)) (node (lf 8191210140627843104910) (lf 900827138461597726) (lf 828752502127525924) (lf 8191210140627843104910)) (node (lf 117111747322053) (lf 9297870665461944008728) (lf 117111747322053) (lf 117111747322053)) (node (lf 8302034753247350751392) (lf 9371873823335123632168) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 1006739467) (lf 3260721) (lf 1044951123033391140) (lf 1006739467)) (node (lf 57728185999369) (lf 954870335869190202) (lf 936853181466918960) (lf 57728185999369)) (node (lf 42336231399437) (lf 9371954879332323426328) (lf 42336231399437) (lf 42336231399437)) (node (lf 1908841) (lf 116560312827968) (lf 1908841) (lf 1908841))) (node (node (lf 26939175854093) (lf 3539297) (lf 855785089840693304) (lf 26939175854093)) (node (lf 130853293572238) (lf 1135030264486920288) (lf 130853293572238) (lf 130853293572238)) (node (lf 114912858284177) (lf 1008916274136809500) (lf 114912858284177) (lf 114912858284177)) (node (lf 1648386740300103782) (lf 131954817695808) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 2080563219) (lf 1144003925214478352) (lf 7674593206973476683784) (lf 2080563219)) (node (lf 101716906541208) (lf 98965710700560) (lf 101716906541208) (lf 101716906541208)) (node (lf 1630359) (lf 131951999057950) (lf 1630359) (lf 1630359)) (node (lf 2023669) (lf 116009886015530) (lf 2023669) (lf 2023669)))) (node (node (node (lf 2617319431) (lf 3244303) (lf 950360686377500692) (lf 2617319431)) (node (lf 417827) (lf 1008898681950502947) (lf 1062942981286101034) (lf 417827)) (node (lf 6912860231) (lf 7822194189957278826520) (lf 6912860231) (lf 6912860231)) (node (lf 1876131) (lf 1008905284121002028) (lf 1876131) (lf 1876131))) (node (node (lf 1155085) (lf 3440955) (lf 950367284655325222) (lf 1155085)) (node (lf 1044936279962452104) (lf 112163272884288) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 114912724033677) (lf 774711497837576220) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175145161) (lf 1135020367875637326) (lf 16175145161) (lf 16175145161))) (node (node (lf 88520417992841) (lf 3162479) (lf 1004417078864248894) (lf 88520417992841)) (node (lf 133603213615283) (lf 6862873421732043227152) (lf 133603213615283) (lf 133603213615283)) (node (lf 8855446076609906933904) (lf 1144030862041055260) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507192107241) (lf 1144030862041055296) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10330573028832560988168) (lf 954870333587488792) (lf 738678309214519308) (lf 10330573028832560988168)) (node (lf 12550824091) (lf 927820693310537744) (lf 12550824091) (lf 12550824091)) (node (lf 1777865) (lf 9298113863140357341214) (lf 1777865) (lf 1777865)) (node (lf 8523833459) (lf 950357387037261832) (lf 8523833459) (lf 8523833459))))) (node (node (node (node (lf 155655) (lf 2072821) (lf 1004396184787566604) (lf 155655)) (node (lf 1946378259) (lf 107214866432028) (lf 936825693676109836) (lf 1946378259)) (node (lf 8523341883) (lf 1080987065535692816) (lf 8523341883) (lf 8523341883)) (node (lf 2056395) (lf 954862088324022312) (lf 2056395) (lf 2056395))) (node (node (lf 40134926082057) (lf 3473693) (lf 122608298491966) (lf 40134926082057)) (node (lf 8412526037914533249156) (lf 1135001675037114412) (lf 1044939577892864062) (lf 8412526037914533249156)) (node (lf 99135754527527676485861384) (lf 9371783742546483036184) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7852564517) (lf 9298059827641410191404) (lf 7852564517) (lf 7852564517))) (node (node (lf 918813498284261508) (lf 3490125) (lf 1062965521945559082) (lf 918813498284261508)) (node (lf 26941055082509) (lf 131954818703432) (lf 26941055082509) (lf 26941055082509)) (node (lf 100948774286038799349235726) (lf 1144008871808172060) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9224444023324234301610) (lf 7822320309438543102010) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7748434236364146507923) (lf 3441021) (lf 1071972723750453328) (lf 7748434236364146507923)) (node (lf 16443154581) (lf 6198817656675055681552) (lf 16443154581) (lf 16443154581)) (node (lf 8117540287063797563540) (lf 6862963501421172195358) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727329415253) (lf 9371873843126332932172) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 1597579) (lf 17114833137) (lf 950349690858405902) (lf 1597579)) (node (lf 156132597514252) (lf 16107724828) (lf 765699907515662356) (lf 156132597514252)) (node (lf 565315) (lf 131951596109848) (lf 565315) (lf 565315)) (node (lf 1827023) (lf 1134999473396121640) (lf 1827023) (lf 1827023))) (node (node (lf 110511187370117) (lf 3309863) (lf 1004396186398179364) (lf 110511187370117)) (node (lf 57727649128487) (lf 138551552802940) (lf 8560118002699601379364) (lf 57727649128487)) (node (lf 5302214667) (lf 9298077831044803428376) (lf 5302214667) (lf 5302214667)) (node (lf 7449927751) (lf 9371954890327439704108) (lf 7449927751) (lf 7449927751))) (node (node (lf 9731956871) (lf 3359067) (lf 130856849883184) (lf 9731956871)) (node (lf 12819194023) (lf 1144027568137027662) (lf 12819194023) (lf 12819194023)) (node (lf 44535523123217) (lf 1135009369000722460) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507057823917) (lf 9298113878533520130106) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 117108257235077) (lf 878296495001272336) (lf 720657313366704136) (lf 117108257235077)) (node (lf 11437512784544570589206) (lf 1080956279209656336) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 1777875) (lf 837756396404949022) (lf 1777875) (lf 1777875)) (node (lf 134705544077493) (lf 1080987070099095636) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 1062965520066510862) (lf 10000343173)) (node (lf 123705863954585) (lf 1008913529518686238) (lf 1062939682751217700) (lf 123705863954585)) (node (lf 117111478853765) (lf 6862945483724127797272) (lf 117111478853765) (lf 117111478853765)) (node (lf 827459) (lf 9371900844932887904296) (lf 827459) (lf 827459))) (node (node (lf 2885804043) (lf 3195187) (lf 1071972720797663268) (lf 2885804043)) (node (lf 101716168335497) (lf 131953878917178) (lf 8560226106682844512324) (lf 101716168335497)) (node (lf 59928820162573) (lf 756691601501437980) (lf 59928820162573) (lf 59928820162573)) (node (lf 13282128667113555558440) (lf 139650057355328) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 44533509398543) (lf 3309923) (lf 950373882933149752) (lf 44533509398543)) (node (lf 26941055115281) (lf 138554572824700) (lf 26941055115281) (lf 26941055115281)) (node (lf 132505178579145) (lf 954875276826345500) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192058063) (lf 1008918473160097856) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10268893331) (lf 878294296514854936) (lf 7674647250169005228040) (lf 10268893331)) (node (lf 67624193450035) (lf 1008905282241953808) (lf 67624193450035) (lf 67624193450035)) (node (lf 6510288981) (lf 1080973872335487006) (lf 6510288981) (lf 6510288981)) (node (lf 2007273) (lf 1004379691844468744) (lf 2007273) (lf 2007273)))) (node (node (node (lf 11208302727) (lf 3440913) (lf 1044951121959649300) (lf 11208302727)) (node (lf 1466531) (lf 131954482937896) (lf 101165807632432) (lf 1466531)) (node (lf 15503794375) (lf 9371720692151699734552) (lf 15503794375) (lf 15503794375)) (node (lf 1892515) (lf 837764092986343468) (lf 1892515) (lf 1892515))) (node (node (lf 24740957921293) (lf 3375425) (lf 1044951123167608870) (lf 24740957921293)) (node (lf 10994736881380184383522) (lf 116561319460928) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 130306960629957) (lf 918826688060915740) (lf 130306960629957) (lf 130306960629957)) (node (lf 8855486620552901755048) (lf 1135023666410520660) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 114908697043081) (lf 3342703) (lf 1062972120357503038) (lf 114908697043081)) (node (lf 8929061900174174208146) (lf 8264825971336519286800) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 680003) (lf 138554572242972) (lf 680003) (lf 680003)) (node (lf 132507192074449) (lf 138554572243008) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 88520954929289) (lf 131951596429336) (lf 828750301762093068) (lf 88520954929289)) (node (lf 12550840493) (lf 1134986279256588304) (lf 12550840493) (lf 12550840493)) (node (lf 679963) (lf 9371954882630858309662) (lf 679963) (lf 679963)) (node (lf 16980598971) (lf 950363984107126792) (lf 16980598971) (lf 16980598971))))) (node (node (node (node (lf 548883) (lf 2089087) (lf 950363984375562252) (lf 548883)) (node (lf 2080595979) (lf 113262784528412) (lf 7674701295563557027852) (lf 2080595979)) (node (lf 17114325179) (lf 1144046256412147728) (lf 17114325179) (lf 17114325179)) (node (lf 15101305045) (lf 1144013272673927208) (lf 15101305045) (lf 15101305045))) (node (node (lf 79791760605869320014209030) (lf 3408159) (lf 116012436684880) (lf 79791760605869320014209030)) (node (lf 10847144904496058220550) (lf 12080119843) (lf 1062963872007028816) (lf 10847144904496058220550)) (node (lf 128106595131529) (lf 954846689523925016) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241477) (lf 1080976072298299436) (lf 15638241477) (lf 15638241477))) (node (node (lf 918828891648401540) (lf 3539279) (lf 116010422517808) (lf 918828891648401540)) (node (lf 11068262641749675245580) (lf 927853686511222860) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 131405532717199) (lf 112162266251292) (lf 131405532717199) (lf 131405532717199)) (node (lf 68726792429645) (lf 9371846811632964010042) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 46731190509587) (lf 3359103) (lf 1071984268823871592) (lf 46731190509587)) (node (lf 3825623079) (lf 7822131135164449013776) (lf 3825623079) (lf 3825623079)) (node (lf 729171) (lf 8264916051025648255006) (lf 729171) (lf 729171)) (node (lf 13724936101522781798484) (lf 9371900864724097204300) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 1089541) (lf 2072801) (lf 122605076348942) (lf 1089541)) (node (lf 10551960965571011592206) (lf 139651063988252) (lf 936836693356052500) (lf 10551960965571011592206)) (node (lf 1663171) (lf 6346391613663047041048) (lf 1663171) (lf 1663171)) (node (lf 1585320401457315920) (lf 7822338313941447966760) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 110512261243017) (lf 3244331) (lf 1004400584444756004) (lf 110512261243017)) (node (lf 26940786647049) (lf 102265520652346) (lf 1044926379994775590) (lf 26940786647049)) (node (lf 13758980235) (lf 9298086838244058185752) (lf 13758980235) (lf 13758980235)) (node (lf 16577798375) (lf 102266661503034) (lf 16577798375) (lf 16577798375))) (node (node (lf 10671480971) (lf 3539291) (lf 950367285460631602) (lf 10671480971)) (node (lf 16040583339) (lf 131955624009812) (lf 16040583339) (lf 16040583339)) (node (lf 53331750395921) (lf 113254932676636) (lf 53331750395921) (lf 53331750395921)) (node (lf 9298240007368016167084) (lf 9371954898024021098554) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 954846693886673028) (lf 89619861864464) (lf 87970057420808) (lf 954846693886673028)) (node (lf 4362543129) (lf 6862963493724590800912) (lf 4362543129) (lf 4362543129)) (node (lf 1777815) (lf 1080966175753977886) (lf 1777815) (lf 1777815)) (node (lf 8523800679) (lf 1144046260975550548) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 11074117765) (lf 3227913) (lf 122606285127700) (lf 11074117765)) (node (lf 1008894837821472912) (lf 1135014319085289502) (lf 1044926383753330726) (lf 1008894837821472912)) (node (lf 8412670172896167502018) (lf 7822176175558769311768) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 942187) (lf 1135039058768003112) (lf 942187) (lf 942187))) (node (node (lf 11476770955) (lf 3326259) (lf 950352991003951142) (lf 11476770955)) (node (lf 128105521160357) (lf 1135009371618508858) (lf 128105521160357) (lf 128105521160357)) (node (lf 12249124497688531386380) (lf 86865713807388) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 132506789404873) (lf 1135017069340753992) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10035244958226898321416) (lf 3228009) (lf 1062972119954849848) (lf 10035244958226898321416)) (node (lf 1369129474381414440) (lf 139654084452478) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 132505178579089) (lf 954876376337989660) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194319) (lf 954876376337989696) (lf 16175194319) (lf 16175194319))) (node (node (lf 10671546503) (lf 878304192119652376) (lf 7674728314962298044424) (lf 10671546503)) (node (lf 11585104751532957909034) (lf 837748699823554576) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510288921) (lf 1080976071358775326) (lf 6510288921) (lf 6510288921)) (node (lf 1908921) (lf 116009215262728) (lf 1908921) (lf 1908921)))) (node (node (node (lf 11208417415) (lf 3178773) (lf 1098994317488193556) (lf 11208417415)) (node (lf 88255274378863047984037892) (lf 1144006675268616232) (lf 127554087092272) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 954862087250280472) (lf 1646665) (lf 1646665)) (node (lf 1990851) (lf 9297996777246626889772) (lf 1990851) (lf 1990851))) (node (node (lf 80999653353768227677749252) (lf 3522881) (lf 1071972720931880998) (lf 80999653353768227677749252)) (node (lf 11611234443) (lf 16107462720) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898132676) (lf 1134999473395925020) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315742763) (lf 1144037462735044704) (lf 7315742763) (lf 7315742763))) (node (node (lf 7674566190327676371080) (lf 3195253) (lf 1099000917376532542) (lf 7674566190327676371080)) (node (lf 134702591025331) (lf 711647907975233552) (lf 134702591025331) (lf 134702591025331)) (node (lf 1990867) (lf 810740302506950686) (lf 1990867) (lf 1990867)) (node (lf 16175177937) (lf 1080976074177347656) (lf 16175177937) (lf 16175177937))) (node (node (lf 119307280490633) (lf 1144003925751349272) (lf 1044923083876270092) (lf 119307280490633)) (node (lf 12483723436) (lf 9298059812248247402512) (lf 12483723436) (lf 12483723436)) (node (lf 12765696389844098957338) (lf 810742502201327656) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 16846315707) (lf 1004417075240370184) (lf 16846315707) (lf 16846315707))))) (node (node (node (node (lf 1204357) (lf 14093884494345342271550) (lf 1004417075508805644) (lf 1204357)) (node (lf 10671579275) (lf 116561319460892) (lf 87970460073998) (lf 10671579275)) (node (lf 35738356228145) (lf 774702701744455704) (lf 35738356228145) (lf 35738356228145)) (node (lf 16980353237) (lf 1080966176425066536) (lf 16980353237) (lf 16980353237))) (node (node (lf 110510650499207) (lf 3195173) (lf 129756533358700) (lf 110510650499207)) (node (lf 1035920284480454790) (lf 113262785364046) (lf 6789149506826970382372) (lf 1035920284480454790)) (node (lf 7969930299079227113608) (lf 1143997876692058136) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676901) (lf 9298086849239174463532) (lf 15906676901) (lf 15906676901))) (node (node (lf 43431850270727) (lf 3424597) (lf 122608297689136) (lf 43431850270727)) (node (lf 11611234445) (lf 131955087138892) (lf 11611234445) (lf 11611234445)) (node (lf 8781650092566125297806) (lf 16107601948) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13429720636300764741676) (lf 9371864826031473524794) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10182728842672787832836) (lf 3473791) (lf 1099008065611399276) (lf 10182728842672787832836)) (node (lf 4228325399) (lf 6346436645261274316816) (lf 4228325399) (lf 4228325399)) (node (lf 680007) (lf 98966650224670) (lf 680007) (lf 680007)) (node (lf 134706483601589) (lf 1135039061183922252) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 1004403881503293454) (lf 4630585349)) (node (lf 105014166282395) (lf 837759151492251678) (lf 7674701299961603538964) (lf 105014166282395)) (node (lf 46734143692805) (lf 7526983234382605828120) (lf 46734143692805) (lf 46734143692805)) (node (lf 15101305041) (lf 9371864816135868874792) (lf 15101305041) (lf 15101305041))) (node (node (lf 7379454317793297612932) (lf 3391789) (lf 1004407181514620964) (lf 7379454317793297612932)) (node (lf 57727112224777) (lf 918836589504331834) (lf 8707691958588081111082) (lf 57727112224777)) (node (lf 8634004080183119200394) (lf 9298113859841822457880) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911015) (lf 1144016572014116922) (lf 16040911015) (lf 16040911015))) (node (node (lf 13892837519) (lf 3440993) (lf 1062965522482430002) (lf 13892837519)) (node (lf 16040386703) (lf 1144030866671910996) (lf 16040386703) (lf 16040386703)) (node (lf 123709085573325) (lf 138546787123228) (lf 123709085573325) (lf 123709085573325)) (node (lf 9298240007367613317292) (lf 918844280247222336) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 954862087250813060) (lf 1008913528579162128) (lf 1062937482117349384) (lf 954862087250813060)) (node (lf 101716973658265) (lf 1080958478232944656) (lf 101716973658265) (lf 101716973658265)) (node (lf 1827015) (lf 918821190502973470) (lf 1827015) (lf 1827015)) (node (lf 2089207) (lf 9372081019704308629600) (lf 2089207) (lf 2089207)))) (node (node (node (lf 13221798021) (lf 3195149) (lf 950352989795991572) (lf 13221798021)) (node (lf 123156108083344) (lf 837761900606865448) (lf 828755800662409258) (lf 123156108083344)) (node (lf 8412670172895966150788) (lf 9371702677753190219800) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892581) (lf 98967589748780) (lf 1892581) (lf 1892581))) (node (node (lf 13624270987) (lf 3178809) (lf 950360687585460262) (lf 13624270987)) (node (lf 1044936279962468516) (lf 1144021520219095098) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 130305886871749) (lf 1008893184392282140) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175145189) (lf 131955087016012) (lf 16175145189) (lf 16175145189))) (node (node (lf 10035389090457605734408) (lf 3195245) (lf 1004410481794383934) (lf 10035389090457605734408)) (node (lf 1466419) (lf 5829855753602429288464) (lf 1466419) (lf 1466419)) (node (lf 132506252353681) (lf 1144027563506122780) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114718439) (lf 1144027563506122816) (lf 17114718439) (lf 17114718439))) (node (node (lf 31337759285257) (lf 107212584779800) (lf 9002947931467330224136) (lf 31337759285257)) (node (lf 94905178124557991190806554) (lf 9297996761853464100880) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1777877) (lf 9298086841542593069086) (lf 1777877) (lf 1777877)) (node (lf 8523849851) (lf 950350789967396872) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 22541129293831) (lf 3326229) (lf 116009886548010) (lf 22541129293831)) (node (lf 95119098552453) (lf 94568939257900) (lf 855781796473192498) (lf 95119098552453)) (node (lf 57729796874309) (lf 1144013271600185368) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315726437) (lf 927836086473326636) (lf 7315726437) (lf 7315726437))) (node (node (lf 95117487743115) (lf 3227973) (lf 122606955397162) (lf 95117487743115)) (node (lf 8633913990596238000266) (lf 139646432968739) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8707854107422429315212) (lf 94562295316508) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040960235) (lf 900822184887844922) (lf 16040960235) (lf 16040960235))) (node (node (lf 936836693155217544) (lf 3342709) (lf 1062965523690389572) (lf 936836693155217544)) (node (lf 99517816152213) (lf 837748699420655632) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327135043605) (lf 7527028273677414498334) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679219) (lf 1080977173688991816) (lf 7852679219) (lf 7852679219))) (node (node (lf 6789122479188201341064) (lf 107213658325020) (lf 6272631652368769122316) (lf 6789122479188201341064)) (node (lf 1564735) (lf 9371864802941729341456) (lf 1564735) (lf 1564735)) (node (lf 2056413) (lf 7822194198753371848744) (lf 2056413) (lf 2056413)) (node (lf 68727732084845) (lf 1062972116733624328) (lf 68727732084845) (lf 68727732084845)))))) (node (node (node (node (node (lf 90117) (lf 208915598835820) (lf 122606285062156) (lf 90117)) (node (lf 7969822190145161560200) (lf 12080144412) (lf 765688905688498188) (lf 7969822190145161560200)) (node (lf 8523358271) (lf 1080980468465827856) (lf 8523358271) (lf 8523358271)) (node (lf 1728715) (lf 98967321313320) (lf 1728715) (lf 1728715))) (node (node (lf 22541666230281) (lf 3375389) (lf 116010826072120) (lf 22541666230281)) (node (lf 6641602578041397330052) (lf 1008913530458210348) (lf 1044936279357980728) (lf 6641602578041397330052)) (node (lf 99135754527527676485877828) (lf 8264979098121896673304) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315693637) (lf 1144008871808335916) (lf 7315693637) (lf 7315693637))) (node (node (lf 112711552868493) (lf 3244363) (lf 950367284923760682) (lf 112711552868493)) (node (lf 24741897609229) (lf 927851487487967304) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028197556239) (lf 1008900880973791260) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040943787) (lf 131953878106170) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013707411) (lf 3375485) (lf 1044951125986181200) (lf 12013707411)) (node (lf 134702591025317) (lf 131951059238928) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510330671253) (lf 9297915704756752678942) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846315699) (lf 9371954905720602493000) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 1597575) (lf 17114718399) (lf 87970460360718) (lf 1597575)) (node (lf 15944730714125) (lf 16106414108) (lf 1044923084010487822) (lf 15944730714125)) (node (lf 1441187619047669808) (lf 918817891967795224) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1040479) (lf 954855485616947240) (lf 1040479) (lf 1040479))) (node (node (lf 92918464454789) (lf 3162407) (lf 950350791846445092) (lf 92918464454789)) (node (lf 57727112241189) (lf 138550545711139) (lf 828752495148138532) (lf 57727112241189)) (node (lf 1663051) (lf 9371846792941266337816) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 9371900847131911159852) (lf 1892455) (lf 1892455))) (node (node (lf 87420906365067) (lf 3408215) (lf 127558314950704) (lf 87420906365067)) (node (lf 130303739076749) (lf 1008919579315667022) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412365) (lf 954865381221548060) (lf 53331750412365) (lf 53331750412365)) (node (lf 130307900154029) (lf 9371873833230728282170) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117108257235091) (lf 878285499884830736) (lf 8707493781512778776584) (lf 117108257235091)) (node (lf 3422871575) (lf 7527028265980833103888) (lf 3422871575) (lf 3422871575)) (node (lf 581655) (lf 131953476223006) (lf 581655) (lf 581655)) (node (lf 16443416757) (lf 1080987069696442446) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 4630683653) (lf 3285391) (lf 1004417075643023374) (lf 4630683653)) (node (lf 8191210140627843072142) (lf 918841536971112478) (lf 855774099891798052) (lf 8191210140627843072142)) (node (lf 125907840344261) (lf 9371657641756916432920) (lf 125907840344261) (lf 125907840344261)) (node (lf 843877) (lf 8265096200508301541416) (lf 843877) (lf 843877))) (node (node (lf 1812045835) (lf 3309873) (lf 1044957720103157796) (lf 1812045835)) (node (lf 101716168335525) (lf 1008908582051905594) (lf 7674701316454277955634) (lf 101716168335525)) (node (lf 59928551710733) (lf 1135039057694261272) (lf 59928551710733) (lf 59928551710733)) (node (lf 1621353597059760200) (lf 123157382692928) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 44531361898509) (lf 3162467) (lf 950363987328352312) (lf 44531361898509)) (node (lf 130854635782286) (lf 1144037461594194016) (lf 130854635782286) (lf 130854635782286)) (node (lf 123709085573265) (lf 131954817695772) (lf 123709085573265) (lf 123709085573265)) (node (lf 1648378493627318350) (lf 1135017065582231616) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 188435) (lf 1144021517400522768) (lf 7674611221371986198536) (lf 188435)) (node (lf 1531963) (lf 900818891184865296) (lf 1531963) (lf 1531963)) (node (lf 2023575) (lf 1134993975837982750) (lf 2023575) (lf 2023575)) (node (lf 2023657) (lf 116011228192830) (lf 2023657) (lf 2023657)))) (node (node (node (lf 1543626759) (lf 3293455) (lf 950363984912433172) (lf 1543626759)) (node (lf 1351843) (lf 1008898686447255592) (lf 1071950180540858410) (lf 1351843)) (node (lf 5302181895) (lf 8264916047727113371672) (lf 5302181895) (lf 5302181895)) (node (lf 1925351) (lf 131953476337708) (lf 1925351) (lf 1925351))) (node (node (lf 15944059559947) (lf 3473723) (lf 1004410480183771174) (lf 15944059559947)) (node (lf 1400875) (lf 113260637044800) (lf 1400875) (lf 1400875)) (node (lf 130306960662733) (lf 98967321116700) (lf 130306960662733) (lf 130306960662733)) (node (lf 16175145129) (lf 1144027567130394702) (lf 16175145129) (lf 16175145129))) (node (node (lf 114908697059465) (lf 3211631) (lf 1044951124778221630) (lf 114908697059465)) (node (lf 837768498751226002) (lf 684626312492679184) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 8855446076609772716176) (lf 131956428505116) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175194349) (lf 131956428505152) (lf 16175194349) (lf 16175194349))) (node (node (lf 10330573028832560971784) (lf 1008913529116033048) (lf 765699906978791436) (lf 10330573028832560971784)) (node (lf 12550758555) (lf 954842291477413904) (lf 12550758555) (lf 12550758555)) (node (lf 14564270233) (lf 9371900839435329765406) (lf 14564270233) (lf 14564270233)) (node (lf 8523833451) (lf 1004400582565707784) (lf 8523833451) (lf 8523833451))))) (node (node (node (node (lf 548871) (lf 2072813) (lf 122604942131212) (lf 548871)) (node (lf 1946378251) (lf 10939269148) (lf 1062926485121531916) (lf 1946378251)) (node (lf 69823216705567) (lf 9298167898639304491024) (lf 69823216705567) (lf 69823216705567)) (node (lf 1663131) (lf 1008905283852566568) (lf 1663131) (lf 1663131))) (node (node (lf 79790579942186610048679940) (lf 3490077) (lf 116011631378500) (lf 79790579942186610048679940)) (node (lf 8412526040113556504708) (lf 1135014320024813612) (lf 1071961175657136190) (lf 8412526040113556504708)) (node (lf 128107132035271) (lf 900803493190172696) (lf 128107132035271) (lf 128107132035271)) (node (lf 6778560549) (lf 9371846803936382615596) (lf 6778560549) (lf 6778560549))) (node (node (lf 7527046280383705464964) (lf 3359055) (lf 1062972119015325738) (lf 7527046280383705464964)) (node (lf 59926672416805) (lf 1135017070347386952) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644900102929465358) (lf 102266661453852) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941613) (lf 8265042167208377647162) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 3473789) (lf 1071979320820219984) (lf 1220629)) (node (lf 134702322458773) (lf 6346391609265000529936) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406036) (lf 774706001621647390) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727329300565) (lf 8265096220299510841420) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 1335443) (lf 2089201) (lf 1004392886386851854) (lf 1335443)) (node (lf 1279038238836817932) (lf 138549404860444) (lf 87970862727188) (lf 1279038238836817932)) (node (lf 614467) (lf 1134990677302804504) (lf 614467) (lf 614467)) (node (lf 2089183) (lf 1144006672785080360) (lf 2089183) (lf 2089183))) (node (node (lf 92919001391241) (lf 3326247) (lf 90165523906596) (lf 92919001391241)) (node (lf 57728185999399) (lf 139650057658494) (lf 8707691955289546227748) (lf 57728185999399)) (node (lf 99740291179273090748661770) (lf 9371864807339775852568) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449927719) (lf 1135039059036438572) (lf 7449927719) (lf 7449927719))) (node (node (lf 10671497359) (lf 3391835) (lf 950360688390766642) (lf 10671497359)) (node (lf 11476983951) (lf 1008922875703066708) (lf 11476983951) (lf 11476983951)) (node (lf 53331750412305) (lf 1144016568389681180) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104396091597) (lf 9371900854828492554298) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 117110136316053) (lf 98966986424336) (lf 7674512142180183867400) (lf 117110136316053)) (node (lf 11437512784544167936022) (lf 9297915697060171284496) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 1827033) (lf 7527109338470707314718) (lf 1827033) (lf 1827033)) (node (lf 9298262528114529304756) (lf 9298167936022699835476) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 1062972117136277518) (lf 11074084997)) (node (lf 123705863954577) (lf 131952335372318) (lf 765703206855852070) (lf 123705863954577)) (node (lf 125907571875973) (lf 756688304577249304) (lf 125907571875973) (lf 125907571875973)) (node (lf 876647) (lf 1080987067146305576) (lf 876647) (lf 876647))) (node (node (lf 5033517067) (lf 3227955) (lf 1071979317867429924) (lf 5033517067)) (node (lf 128105521160359) (lf 131953878130746) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928551661581) (lf 774706000279355420) (lf 59928551661581) (lf 59928551661581)) (node (lf 1621353597059530792) (lf 927851486481334344) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 26939175837705) (lf 3342691) (lf 1044951124375568440) (lf 26939175837705)) (node (lf 35737416605713) (lf 139654083887139) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912724066449) (lf 131955086163996) (lf 114912724066449) (lf 114912724066449)) (node (lf 16175194343) (lf 131955086164032) (lf 16175194343) (lf 16175194343))) (node (node (lf 10671562903) (lf 878296495538143256) (lf 7010591485112017682440) (lf 10671562903)) (node (lf 32439015923739) (lf 131953476108304) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973385289) (lf 9298059819944828796958) (lf 5973385289) (lf 5973385289)) (node (lf 2007225) (lf 950337595827666952) (lf 2007225) (lf 2007225)))) (node (node (node (lf 13355786375) (lf 3457297) (lf 1062965520469164052) (lf 13355786375)) (node (lf 1351717) (lf 1134999476013858856) (lf 104464342564912) (lf 1351717)) (node (lf 13490512007) (lf 837768496938434584) (lf 13490512007) (lf 13490512007)) (node (lf 1990891) (lf 7527109346167288709164) (lf 1990891) (lf 1990891))) (node (node (lf 42333143965709) (lf 3408193) (lf 1044957720237375526) (lf 42333143965709)) (node (lf 10994736873683535806474) (lf 123156241842240) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 121509793800333) (lf 954855485616750620) (lf 121509793800333) (lf 121509793800333)) (node (lf 1925227) (lf 1144030865665278036) (lf 1925227) (lf 1925227))) (node (node (lf 114909770817677) (lf 3482023) (lf 1071972722542493758) (lf 114909770817677)) (node (lf 1089973376418857106) (lf 1080947483116503056) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 942163) (lf 139654083887132) (lf 942163) (lf 942163)) (node (lf 16175194321) (lf 139654083887168) (lf 16175194321) (lf 16175194321))) (node (node (lf 88520954912905) (lf 131954482806808) (lf 855771899526365196) (lf 88520954912905)) (node (lf 16980074677) (lf 1143993478645547024) (lf 16980074677) (lf 16980074677)) (node (lf 1007691) (lf 1135039058096914462) (lf 1007691) (lf 1007691)) (node (lf 17114816755) (lf 1004407179635572744) (lf 17114816755) (lf 17114816755))))) (node (node (node (node (lf 77978150488493595035746308) (lf 14093884496544902529118) (lf 1004407179904008204) (lf 77978150488493595035746308)) (node (lf 3959676955) (lf 116553869975580) (lf 8707718963693170966540) (lf 3959676955)) (node (lf 140200551866527) (lf 9372080975723843518480) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101305037) (lf 837761893963087912) (lf 15101305037) (lf 15101305037))) (node (node (lf 79791760605869320014209028) (lf 3490079) (lf 122609506451536) (lf 79791760605869320014209028)) (node (lf 11342766215) (lf 12080930880) (lf 1071971071261786192) (lf 11342766215)) (node (lf 128107668971721) (lf 1008889885857677336) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638241445) (lf 9298077842039919706156) (lf 15638241445) (lf 15638241445))) (node (node (lf 1171471) (lf 3293521) (lf 122607492284464) (lf 1171471)) (node (lf 11611234469) (lf 954875282128011340) (lf 11611234469) (lf 11611234469)) (node (lf 131405532684431) (lf 113261777895452) (lf 131405532684431) (lf 131405532684431)) (node (lf 68726792233005) (lf 7822338323837052616762) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 15944596496389) (lf 3383707) (lf 1099005866588143720) (lf 15944596496389)) (node (lf 3825623063) (lf 1080950781651435536) (lf 3825623063) (lf 3825623063)) (node (lf 729159) (lf 1080958479172468766) (lf 729159) (lf 729159)) (node (lf 16443662549) (lf 1080987069562224716) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 872488965) (lf 1974497) (lf 950357387439915022) (lf 872488965)) (node (lf 10551960982613777399830) (lf 756694358199435294) (lf 1044923084413141012) (lf 10551960982613777399830)) (node (lf 1613893) (lf 810734804546076696) (lf 1613893) (lf 1613893)) (node (lf 1585320401457315920) (lf 8265060171711282511912) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 6198790635083801870468) (lf 3260715) (lf 950360687451242532) (lf 6198790635083801870468)) (node (lf 57727649128485) (lf 102259078201402) (lf 7010591501604692099110) (lf 57727649128485)) (node (lf 15772278987) (lf 9371873814539030609944) (lf 15772278987) (lf 15772278987)) (node (lf 15638257863) (lf 1008908583192756282) (lf 15638257863) (lf 15638257863))) (node (node (lf 13892706443) (lf 3318163) (lf 936846584598626354) (lf 13892706443)) (node (lf 16040419471) (lf 1135023665269669972) (lf 16040419471) (lf 16040419471)) (node (lf 53331750363153) (lf 116553870213148) (lf 53331750363153) (lf 53331750363153)) (node (lf 8855504637150434525356) (lf 1135039059975962682) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 954862087250813074) (lf 107212047908880) (lf 828750301493657608) (lf 954862087250813074)) (node (lf 3825541145) (lf 774698305040252944) (lf 3825541145) (lf 3825541145)) (node (lf 1728711) (lf 9297996769550045495326) (lf 1728711) (lf 1728711)) (node (lf 1040503) (lf 9372081013107238862932) (lf 1040503) (lf 1040503)))) (node (node (node (lf 13221601413) (lf 3293449) (lf 950349691261059092) (lf 13221601413)) (node (lf 123156108132504) (lf 1144003926154002462) (lf 1071947981517602854) (lf 123156108132504)) (node (lf 7822338331541218279556) (lf 8264898033328603856920) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 876611) (lf 1144046258022760488) (lf 876611) (lf 876611))) (node (node (lf 13624254603) (lf 3359031) (lf 116009617195046) (lf 13624254603)) (node (lf 128104447385737) (lf 1135009369000796218) (lf 128104447385737) (lf 128104447385737)) (node (lf 12249124496039062568972) (lf 900806791724777500) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132506789404841) (lf 1144024268595511368) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10035389073414974177288) (lf 3309929) (lf 1071972722139840568) (lf 10035389073414974177288)) (node (lf 1369121227708629008) (lf 1144052854756982908) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 132506252353737) (lf 1008919572671741980) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203773485263) (lf 1008919572671742016) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 711652314142883974) (lf 83567178965016) (lf 8560226073697495678984) (lf 711652314142883974)) (node (lf 11585104751532957909018) (lf 7822257235954015617040) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 5973286937) (lf 9298077834343338311710) (lf 5973286937) (lf 5973286937)) (node (lf 15638143161) (lf 122606285029384) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 13356032135) (lf 3227925) (lf 116009483894820) (lf 13356032135)) (node (lf 10773348921001831055364) (lf 1144006672785104936) (lf 129753110380592) (lf 10773348921001831055364)) (node (lf 57729259987013) (lf 1008905282778824728) (lf 57729259987013) (lf 57729259987013)) (node (lf 1597603) (lf 9371783753541599313964) (lf 1597603) (lf 1597603))) (node (node (lf 81000834017446539126980612) (lf 3547567) (lf 1098994318696153126) (lf 81000834017446539126980612)) (node (lf 15772000427) (lf 16107724864) (lf 15772000427) (lf 15772000427)) (node (lf 8117504253868195217548) (lf 1144006672784883740) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449960523) (lf 138554572701820) (lf 7449960523) (lf 7449960523))) (node (node (lf 936828446616682632) (lf 3228021) (lf 1004417079266902084) (lf 936828446616682632)) (node (lf 12148170917) (lf 756683904920027152) (lf 12148170917) (lf 12148170917)) (node (lf 1728659) (lf 6862945487022662680606) (lf 1728659) (lf 1728659)) (node (lf 16175145169) (lf 9371864833728054919240) (lf 16175145169) (lf 16175145169))) (node (node (lf 119309428007061) (lf 1144021517937393688) (lf 1062937482385784844) (lf 119309428007061)) (node (lf 16912957620) (lf 9371846788543219826704) (lf 16912957620) (lf 16912957620)) (node (lf 1827037) (lf 6862963506918730334248) (lf 1827037) (lf 1827037)) (node (lf 16846250171) (lf 1044951121154342920) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 1335429) (lf 115457101795695841518534718) (lf 1044957718492545036) (lf 1335429)) (node (lf 12550660251) (lf 123151745048604) (lf 828750301896310798) (lf 12550660251)) (node (lf 1441187619047669808) (lf 98966247276568) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16980353229) (lf 9297996775047603634216) (lf 16980353229) (lf 16980353229))) (node (node (lf 92919001325703) (lf 3227941) (lf 129757338665068) (lf 92919001325703)) (node (lf 1384489) (lf 123157382692899) (lf 8560036937906308562980) (lf 1384489)) (node (lf 8560226109437932765320) (lf 7822320290746845429784) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547845) (lf 9371873825534146887724) (lf 16443547845) (lf 16443547845))) (node (node (lf 43432789811215) (lf 3473749) (lf 116011630624816) (lf 43432789811215)) (node (lf 15906218155) (lf 1135019269370642508) (lf 15906218155) (lf 15906218155)) (node (lf 8781650092566125265038) (lf 138550545711132) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13429788191944442740780) (lf 7822347331036307374138) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 10182981044251920580612) (lf 3506559) (lf 1099008066416705644) (lf 10182981044251920580612)) (node (lf 7986470969) (lf 810740301567426576) (lf 7986470969) (lf 7986470969)) (node (lf 974931) (lf 900818892124389406) (lf 974931) (lf 974931)) (node (lf 16980549845) (lf 1144046260438679628) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1409392645) (lf 3195139) (lf 950363984509779982) (lf 1409392645)) (node (lf 105014166282383) (lf 878304192522305566) (lf 747687708834709540) (lf 105014166282383)) (node (lf 97926681079912863791333380) (lf 7822131139562495524888) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101304993) (lf 7822347321140702724136) (lf 15101304993) (lf 15101304993))) (node (node (lf 7379454317793767399558) (lf 3178801) (lf 950367284521107492) (lf 7379454317793767399558)) (node (lf 31339370061833) (lf 918841538850160698) (lf 936846584397054000) (lf 31339370061833)) (node (lf 1679437) (lf 9371900836136794882072) (lf 1679437) (lf 1679437)) (node (lf 16577781927) (lf 109963242963008) (lf 16577781927) (lf 16577781927))) (node (node (lf 7600770206283894702214) (lf 3473761) (lf 1062972119552196658) (lf 7600770206283894702214)) (node (lf 16040583311) (lf 131956429054048) (lf 16040583311) (lf 16040583311)) (node (lf 132505178595533) (lf 139646432968732) (lf 132505178595533) (lf 132505178595533)) (node (lf 1957999) (lf 927851479636181056) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 131952335257616) (lf 6789140484234552836104) (lf 1237015)) (node (lf 12416622761) (lf 9297933711458680799248) (lf 12416622761) (lf 12416622761)) (node (lf 2023647) (lf 927828389891932190) (lf 2023647) (lf 2023647)) (node (lf 2023655) (lf 1144052859924365436) (lf 2023655) (lf 2023655)))) (node (node (node (lf 7231862348606289805445) (lf 3244301) (lf 116008409235476) (lf 7231862348606289805445)) (node (lf 303139) (lf 107213658521640) (lf 882798996190953514) (lf 303139)) (node (lf 1630279) (lf 810742501127585816) (lf 1630279) (lf 1630279)) (node (lf 1925349) (lf 918833291573428268) (lf 1925349) (lf 1925349))) (node (node (lf 11476885643) (lf 3277113) (lf 1004403883113906214) (lf 11476885643)) (node (lf 1044928033423917192) (lf 109964249595968) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 112713566560397) (lf 131951998779420) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789388489) (lf 1144026467618766924) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 79724190736521) (lf 3244397) (lf 936853181668393022) (lf 79724190736521)) (node (lf 7718002739) (lf 6198790635077291409424) (lf 7718002739) (lf 7718002739)) (node (lf 8855446076609906966728) (lf 1008922871206674460) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16040911055) (lf 1008922871206674496) (lf 16040911055) (lf 16040911055))) (node (node (lf 10330428896601853558792) (lf 900827138058944536) (lf 8707502790911056789516) (lf 10330428896601853558792)) (node (lf 12819325107) (lf 9371783738148436525072) (lf 12819325107) (lf 12819325107)) (node (lf 14564368537) (lf 9371873817837565493278) (lf 14564368537) (lf 14564368537)) (node (lf 8389615731) (lf 950352988990685192) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 22541666164743) (lf 3375385) (lf 122606956314666) (lf 22541666164743)) (node (lf 99517145063557) (lf 94562496806956) (lf 1062947379332612146) (lf 99517145063557)) (node (lf 44535120437257) (lf 837753097870065688) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852597349) (lf 954857684640202796) (lf 7852597349) (lf 7852597349))) (node (node (lf 112709673787531) (lf 3260741) (lf 950357389318963242) (lf 112709673787531)) (node (lf 1417261) (lf 139648916504640) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 900814488306286620) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726091) (lf 918836583665762362) (lf 15906726091) (lf 15906726091))) (node (node (lf 1204243) (lf 3252619) (lf 1062972120760156228) (lf 1204243)) (node (lf 12416622757) (lf 79169132396560) (lf 12416622757) (lf 12416622757)) (node (lf 12544308436063486623812) (lf 7600815249972386922526) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 111830139851395719213236274) (lf 9371873840927309676616) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 7969714099905612644488) (lf 94568939094044) (lf 738667307924226060) (lf 7969714099905612644488)) (node (lf 4362592315) (lf 8265069165716397735952) (lf 4362592315) (lf 4362592315)) (node (lf 1810587) (lf 8264916056523206393896) (lf 1810587) (lf 1810587)) (node (lf 1711436586065756268) (lf 1071972718918615048) (lf 1711436586065756268) (lf 1711436586065756268)))))) (node (node (node (node (node (lf 155653) (lf 16980599021) (lf 1004392886252634124) (lf 155653)) (node (lf 1269787) (lf 13087703068) (lf 6789167508031340363788) (lf 1269787)) (node (lf 69823350956063) (lf 9298113855443775946768) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056403) (lf 918833291304992808) (lf 2056403) (lf 2056403))) (node (node (lf 40133852274697) (lf 3391773) (lf 122607895838776) (lf 40133852274697)) (node (lf 8412526040113757855906) (lf 131952939393068) (lf 882809991307231294) (lf 8412526040113757855906)) (node (lf 99135164195684672269221896) (lf 1080966175351324696) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315693605) (lf 7527172396562072010796) (lf 7315693605) (lf 7315693605))) (node (node (lf 112711552835717) (lf 3391821) (lf 950373881993625642) (lf 112711552835717)) (node (lf 59926403964965) (lf 954873085252239432) (lf 59926403964965) (lf 59926403964965)) (node (lf 61028197523471) (lf 131952938418204) (lf 61028197523471) (lf 61028197523471)) (node (lf 16846250155) (lf 1135009369000771642) (lf 16846250155) (lf 16846250155))) (node (node (lf 12013723795) (lf 3391869) (lf 1044957723055947856) (lf 12013723795)) (node (lf 12148056213) (lf 1134986279256293392) (lf 12148056213) (lf 12148056213)) (node (lf 134704470204565) (lf 9371702681051725103134) (lf 134704470204565) (lf 134704470204565)) (node (lf 9224480056519836713138) (lf 1144046260170244168) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1204363) (lf 9408965512754617893054) (lf 116009215311886) (lf 1204363)) (node (lf 1279038238836817932) (lf 16107462684) (lf 7231871352502177021966) (lf 1279038238836817932)) (node (lf 175926222979120) (lf 954846689523630104) (lf 175926222979120) (lf 175926222979120)) (node (lf 778271) (lf 1008898681950699560) (lf 778271) (lf 778271))) (node (node (lf 110510650499205) (lf 3211559) (lf 1004393987374891044) (lf 110510650499205)) (node (lf 31339370061863) (lf 138550546030716) (lf 1044925280483147812) (lf 31339370061863)) (node (lf 5302231115) (lf 7822338305145354944536) (lf 5302231115) (lf 5302231115)) (node (lf 7449944167) (lf 1080987067414741036) (lf 7449944167) (lf 7449944167))) (node (node (lf 9731956875) (lf 3424599) (lf 129756532932656) (lf 9731956875)) (node (lf 15906218125) (lf 131955221356622) (lf 15906218125) (lf 15906218125)) (node (lf 44535523155985) (lf 1008908577555300380) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104396091621) (lf 8265096210403906191418) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 117110136283283) (lf 107212047613968) (lf 720654014831771656) (lf 117110136283283)) (node (lf 11437512784544570687510) (lf 7822176171160722800656) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 974871) (lf 1135006072748081182) (lf 974871) (lf 974871)) (node (lf 139104664461525) (lf 9371954909019137376334) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 4630814725) (lf 3293443) (lf 1044951121556996110) (lf 4630814725)) (node (lf 8191210140077751713934) (lf 927848736225869854) (lf 936838893184614436) (lf 8191210140077751713934)) (node (lf 112713432342661) (lf 6346436649659320827928) (lf 112713432342661) (lf 112713432342661)) (node (lf 876645) (lf 1080980470076440616) (lf 876645) (lf 876645))) (node (node (lf 2885787659) (lf 3326257) (lf 1062965521542905892) (lf 2885787659)) (node (lf 92919941079177) (lf 1008913531397734458) (lf 8707746009480191049784) (lf 92919941079177)) (node (lf 59928820162629) (lf 1144046256949018648) (lf 59928820162629) (lf 59928820162629)) (node (lf 1621353597059760168) (lf 16107601984) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 26939175854089) (lf 3195235) (lf 1004407182856798264) (lf 26939175854089)) (node (lf 130854635749518) (lf 1144037463741677664) (lf 130854635749518) (lf 130854635749518)) (node (lf 132505178595473) (lf 1135017065582231580) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192090831) (lf 1144024264971190336) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 253975) (lf 107212584484888) (lf 828737101985349640) (lf 253975)) (node (lf 34638576115755) (lf 918833289694380048) (lf 34638576115755) (lf 34638576115755)) (node (lf 9076798002143725928598) (lf 1144001175226941470) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2023609) (lf 130856044576863) (lf 2023609) (lf 2023609)))) (node (node (node (lf 2617368583) (lf 3375377) (lf 1004407180440879124) (lf 2617368583)) (node (lf 1368227) (lf 1008898681950724136) (lf 1098971778305130538) (lf 1368227)) (node (lf 6912794631) (lf 1080958478769815576) (lf 6912794631) (lf 6912794631)) (node (lf 1990887) (lf 1135006073687605292) (lf 1990887) (lf 1990887))) (node (node (lf 42333143932939) (lf 3506491) (lf 950373881725190182) (lf 42333143932939)) (node (lf 58827831861259) (lf 113262784528448) (lf 58827831861259) (lf 58827831861259)) (node (lf 121510062301325) (lf 837761893560287260) (lf 121510062301325) (lf 121510062301325)) (node (lf 132506789159081) (lf 1008922876843917396) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 114909770817679) (lf 3244399) (lf 1044957721847988286) (lf 114909770817679)) (node (lf 1089973376486105250) (lf 7526956208386795044880) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 1728595) (lf 1135030259721961500) (lf 1728595) (lf 1728595)) (node (lf 132507192107217) (lf 1135030259721961536) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 88520954929301) (lf 131951596167192) (lf 87970325856268) (lf 88520954929301)) (node (lf 16845856939) (lf 1008885487811166224) (lf 16845856939) (lf 16845856939)) (node (lf 1777817) (lf 1080987066475216926) (lf 1777817) (lf 1777817)) (node (lf 8523833403) (lf 950360685572194312) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 155659) (lf 16980549869) (lf 950360685840629772) (lf 155659)) (node (lf 3959660571) (lf 13086752796) (lf 8707664920497642422284) (lf 3959660571)) (node (lf 8523341855) (lf 9371954874934276915216) (lf 8523341855) (lf 8523341855)) (node (lf 2056347) (lf 131953476304936) (lf 2056347) (lf 2056347))) (node (node (lf 79791760605864921497911300) (lf 3522845) (lf 122608701145156) (lf 79791760605864921497911300)) (node (lf 1368103) (lf 1144021519279570988) (lf 936856485370658884) (lf 1368103)) (node (lf 128107132035269) (lf 918817891968090136) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906709733) (lf 7600977387255553949740) (lf 15906709733) (lf 15906709733))) (node (node (lf 918828891648401546) (lf 3408207) (lf 1071972721200316458) (lf 918828891648401546)) (node (lf 59926672416781) (lf 1144024267454660680) (lf 59926672416781) (lf 59926672416781)) (node (lf 100949364644900102929432590) (lf 12080119836) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68726792478797) (lf 1080973874214535226) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 15944596496403) (lf 3506557) (lf 1062977069569114216) (lf 15944596496403)) (node (lf 9002839869819446395028) (lf 810734804009205776) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9002984002601856041108) (lf 7527046288075924013086) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1675407238955417700) (lf 1080980472492359756) (lf 1675407238955417700) (lf 1675407238955417700)))) (node (node (node (lf 1597587) (lf 2089185) (lf 950350790370050062) (lf 1597587)) (node (lf 156132597465100) (lf 138551552344092) (lf 828750302298963988) (lf 156132597465100)) (node (lf 1614019) (lf 1143997876691763224) (lf 1614019) (lf 1614019)) (node (lf 1826975) (lf 7822320299542938452008) (lf 1826975) (lf 1826975))) (node (node (lf 110511187435657) (lf 3162411) (lf 122606552743972) (lf 110511187435657)) (node (lf 57727112241161) (lf 139651064430718) (lf 8560226089090658467876) (lf 57727112241161)) (node (lf 13893214411) (lf 7822347312344609701912) (lf 13893214411) (lf 13893214411)) (node (lf 6912794663) (lf 1144046258291195948) (lf 6912794663) (lf 6912794663))) (node (node (lf 113810124972175) (lf 3440987) (lf 950363986925699122) (lf 113810124972175)) (node (lf 16040419495) (lf 1008922877850550356) (lf 16040419495) (lf 16040419495)) (node (lf 53331750395977) (lf 109955995140124) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057627309) (lf 1080987068354265146) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117110136283269) (lf 107214464483344) (lf 738678308946083848) (lf 117110136283269)) (node (lf 1515577) (lf 9371702673355143708688) (lf 1515577) (lf 1515577)) (node (lf 1777863) (lf 7822257243650597011486) (lf 1777863) (lf 1777863)) (node (lf 2023543) (lf 9371954912317672259668) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221568645) (lf 3178761) (lf 1071972719321268238) (lf 13221568645)) (node (lf 123705863905425) (lf 131954482855966) (lf 91270202916902) (lf 123705863905425)) (node (lf 125908377247941) (lf 7379454317788934766616) (lf 125908377247941) (lf 125908377247941)) (node (lf 942183) (lf 9298167911833444024360) (lf 942183) (lf 942183))) (node (node (lf 9597722763) (lf 3277107) (lf 1098994318561935396) (lf 9597722763)) (node (lf 128104447402121) (lf 131954483085370) (lf 128104447402121) (lf 128104447402121)) (node (lf 12249124497688531386436) (lf 98966649946140) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1621353596925313064) (lf 1008916279774150728) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 44533509398541) (lf 3178857) (lf 1044957721445335096) (lf 44533509398541)) (node (lf 35737416572945) (lf 139654084190334) (lf 35737416572945) (lf 35737416572945)) (node (lf 132506252353741) (lf 1135019264605519900) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203907735759) (lf 1135019264605519936) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10268893319) (lf 107214464548888) (lf 7674674271766769500168) (lf 10268893319)) (node (lf 67623924949035) (lf 1135006071808557072) (lf 67623924949035) (lf 67623924949035)) (node (lf 5973385241) (lf 9371846796239801221150) (lf 5973385241) (lf 5973385241)) (node (lf 16443580601) (lf 1004380791356112904) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 11208351879) (lf 3490065) (lf 1062972117538930708) (lf 11208351879)) (node (lf 10773096719422698307588) (lf 1135014319756378152) (lf 107762877497392) (lf 10773096719422698307588)) (node (lf 15503843527) (lf 98966247571480) (lf 15503843527) (lf 15503843527)) (node (lf 1925315) (lf 8264979109117012951084) (lf 1925315) (lf 1925315))) (node (node (lf 42334217707533) (lf 3440961) (lf 1062965521677123622) (lf 42334217707533)) (node (lf 90068884532266470469812234) (lf 123158389325888) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 130305886822541) (lf 1008898681950502940) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976939) (lf 131956429193312) (lf 7449976939) (lf 7449976939))) (node (node (lf 114909770817673) (lf 3424627) (lf 1071979319612260414) (lf 114909770817673)) (node (lf 12416622771) (lf 9297843639466133225488) (lf 12416622771) (lf 12416622771)) (node (lf 1745107) (lf 1144052852273938460) (lf 1745107) (lf 1745107)) (node (lf 16175177961) (lf 1144052852273938496) (lf 16175177961) (lf 16175177961))) (node (node (lf 101715631349909) (lf 1134996726496591896) (lf 882793497290637324) (lf 101715631349909)) (node (lf 16980074669) (lf 7822320286348798918672) (lf 16980074669) (lf 16980074669)) (node (lf 614427) (lf 1144046257351671838) (lf 614427) (lf 614427)) (node (lf 17114816747) (lf 950367282642059272) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 1106053) (lf 14093884496544902398014) (lf 1004410478438940684) (lf 1106053)) (node (lf 3959644171) (lf 116559171977244) (lf 8707800028486463782924) (lf 3959644171)) (node (lf 17114325151) (lf 711652306021744664) (lf 17114325151) (lf 17114325151)) (node (lf 16980386013) (lf 7527109343968265453608) (lf 16980386013) (lf 16980386013))) (node (node (lf 84122371432583) (lf 3522847) (lf 127557510103144) (lf 84122371432583)) (node (lf 15503532199) (lf 12080144448) (lf 1098992669026058320) (lf 15503532199)) (node (lf 128107132035209) (lf 131951596404760) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443613413) (lf 9371864818334892130348) (lf 16443613413) (lf 16443613413))) (node (node (lf 17043571204107) (lf 3375445) (lf 116010825220144) (lf 17043571204107)) (node (lf 95119232770189) (lf 954875284275494988) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125297862) (lf 116560312827932) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13429788191944845590604) (lf 1080976073237823546) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 46731190542357) (lf 3408255) (lf 1071986467847127148) (lf 46731190542357)) (node (lf 7986421811) (lf 9297870661063897497616) (lf 7986421811) (lf 7986421811)) (node (lf 974937) (lf 9297933719155262193694) (lf 974937) (lf 974937)) (node (lf 16443662517) (lf 9298167931624653324364) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1409359877) (lf 139654890127584) (lf 1004400582968360974) (lf 1409359877)) (node (lf 10551960982613777399822) (lf 878294296917508126) (lf 1062937482922655764) (lf 10551960982613777399822)) (node (lf 46734412161093) (lf 711652308303462424) (lf 46734412161093) (lf 46734412161093)) (node (lf 193520556818520) (lf 1080976072029863976) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 7379382255801213173892) (lf 3309867) (lf 1004403882979688484) (lf 7379382255801213173892)) (node (lf 31338833158153) (lf 107214866481210) (lf 8560118003799113007142) (lf 31338833158153)) (node (lf 13893197963) (lf 8265096191712208519192) (lf 13893197963) (lf 13893197963)) (node (lf 15638257831) (lf 131953879056442) (lf 15638257831) (lf 15638257831))) (node (node (lf 10671480967) (lf 3375457) (lf 950373882530496562) (lf 10671480967)) (node (lf 12819161231) (lf 1135023667417153620) (lf 12819161231) (lf 12819161231)) (node (lf 12396576851988690042896) (lf 123151745286172) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 9298240007368015970476) (lf 1144046259230720058) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7822230218758660702340) (lf 918841536031588368) (lf 882793497022201864) (lf 7822230218758660702340)) (node (lf 35737953443865) (lf 7527046280379342618640) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023635) (lf 9371783745845017919518) (lf 2023635) (lf 2023635)) (node (lf 974951) (lf 1135039062526099552) (lf 974951) (lf 974951)))) (node (node (node (lf 11074183301) (lf 3326217) (lf 1004392886789505044) (lf 11074183301)) (node (lf 123156108132496) (lf 1144021518340046878) (lf 93469226172458) (lf 123156108132496)) (node (lf 8412634141899923931268) (lf 1080956279746527256) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942147) (lf 9372080988917983051816) (lf 942147) (lf 942147))) (node (node (lf 10403045515) (lf 3424567) (lf 122606686961702) (lf 10403045515)) (node (lf 128105521160329) (lf 1135014320964337722) (lf 128105521160329) (lf 128105521160329)) (node (lf 130306155323595) (lf 918821190502694940) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638257865) (lf 927853685504589900) (lf 15638257865) (lf 15638257865))) (node (node (lf 10035389090457605750796) (lf 3342697) (lf 1098994319904112696) (lf 10035389090457605750796)) (node (lf 1369129474381414416) (lf 1144052856904466556) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 123709085524113) (lf 131955220398108) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114718443) (lf 131955220398144) (lf 17114718443) (lf 17114718443))) (node (node (lf 1253401) (lf 89620398735384) (lf 8707800026287440527368) (lf 1253401)) (node (lf 11585104751532957843482) (lf 8264979093723850162192) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101272277) (lf 9371864810638310735902) (lf 15101272277) (lf 15101272277)) (node (lf 1108019664322756792) (lf 950349690455752712) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 7305658333200028598407) (lf 3277077) (lf 122606553661476) (lf 7305658333200028598407)) (node (lf 10773348923200854310916) (lf 1144021519011135528) (lf 130852622024752) (lf 10773348923200854310916)) (node (lf 40136939708425) (lf 131953476173848) (lf 40136939708425) (lf 40136939708425)) (node (lf 8929278100447367282850) (lf 900814488306450476) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 81000834017453136196747268) (lf 3178821) (lf 93464058789930) (lf 81000834017453136196747268)) (node (lf 12550758539) (lf 138549404860480) (lf 12550758539) (lf 12550758539)) (node (lf 8707800064226900869260) (lf 98967589584924) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449960491) (lf 139654084329598) (lf 7449960491) (lf 7449960491))) (node (node (lf 936836693155233932) (lf 3277173) (lf 1044951125180874820) (lf 936836693155233932)) (node (lf 12148170901) (lf 774698303697944592) (lf 12148170901) (lf 12148170901)) (node (lf 1744981) (lf 756691603112132638) (lf 1744981) (lf 1744981)) (node (lf 1085498367919587536) (lf 7822347338732888768584) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 101715631349897) (lf 107212987154460) (lf 1071944681640542220) (lf 101715631349897)) (node (lf 16912957612) (lf 1080976070419251216) (lf 16912957612) (lf 16912957612)) (node (lf 1810643) (lf 774711499179786280) (lf 1810643) (lf 1810643)) (node (lf 9372081034555501134010) (lf 1044957718224109576) (lf 9372081034555501134010) (lf 9372081034555501134010))))) (node (node (node (node (lf 1597573) (lf 17114816759) (lf 1062972117002059788) (lf 1597573)) (node (lf 12550627475) (lf 123156241842204) (lf 855771899660582926) (lf 12550627475)) (node (lf 1441187619047669808) (lf 837753097467166744) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1135030266232471756) (lf 9371783751342576058408) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 110511187370119) (lf 3260709) (lf 130856044986478) (lf 110511187370119)) (node (lf 26940786663461) (lf 123157383241824) (lf 765702099828031524) (lf 26940786663461)) (node (lf 8560262138234951729288) (lf 8265042148516679974936) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547813) (lf 8265096202707324796972) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961376916589078724614) (lf 3490133) (lf 122608700391472) (lf 9961376916589078724614)) (node (lf 130303739125901) (lf 1144026468625399884) (lf 130303739125901) (lf 130303739125901)) (node (lf 8781650092016033906830) (lf 139650057355292) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091627) (lf 8265069188806141919290) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10182981046450943836164) (lf 3539327) (lf 1099009165123027054) (lf 10182981046450943836164)) (node (lf 4228276263) (lf 6862945479326081286160) (lf 4228276263) (lf 4228276263)) (node (lf 679959) (lf 918833290633904158) (lf 679959) (lf 679959)) (node (lf 16980549813) (lf 9372081008709192351820) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 1004407180038225934) (lf 2483134469)) (node (lf 8191075032088930599054) (lf 89620801388574) (lf 765702107344224292) (lf 8191075032088930599054)) (node (lf 97926681115941660810297348) (lf 8264852997332330070040) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101272225) (lf 8265069178910537269288) (lf 15101272225) (lf 15101272225))) (node (node (lf 7379454317793767399556) (lf 3211569) (lf 950373881590972452) (lf 7379454317793767399556)) (node (lf 57728186064937) (lf 927848738104918074) (lf 855785088431358000) (lf 57728186064937)) (node (lf 44535388921869) (lf 1080987066072563736) (lf 44535388921869) (lf 44535388921869)) (node (lf 15503777959) (lf 112162266251328) (lf 15503777959) (lf 15503777959))) (node (node (lf 1187857) (lf 3490145) (lf 1071972721737187378) (lf 1187857)) (node (lf 104465014505614) (lf 131956429316192) (lf 104465014505614) (lf 104465014505614)) (node (lf 114912858316945) (lf 918844280247222300) (lf 114912858316945) (lf 114912858316945)) (node (lf 69826438324303) (lf 954873077803057216) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 2080579607) (lf 131954482741264) (lf 7674584199774221926408) (lf 2080579607)) (node (lf 12416622745) (lf 9371720687753653223440) (lf 12416622745) (lf 12416622745)) (node (lf 1826967) (lf 954849988058808350) (lf 1826967) (lf 1826967)) (node (lf 17114783987) (lf 116009483362340) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1105927) (lf 3293453) (lf 122605479002132) (lf 1105927)) (node (lf 319523) (lf 918841537642201128) (lf 936842191719497770) (lf 319523)) (node (lf 5302198343) (lf 774702703086764056) (lf 5302198343) (lf 5302198343)) (node (lf 1990885) (lf 927840490828185644) (lf 1990885) (lf 1990885))) (node (node (lf 13624500363) (lf 3359035) (lf 950363986120392742) (lf 13624500363)) (node (lf 8560118005452542083208) (lf 112155286831139) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 130305886871693) (lf 1134993975837704220) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638241481) (lf 954876382780489806) (lf 15638241481) (lf 15638241481))) (node (node (lf 88520417992845) (lf 3309933) (lf 950373883335802942) (lf 88520417992845)) (node (lf 11289920815357025861650) (lf 6346364587667236257808) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8265082710607389065360) (lf 131955623100444) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17114718415) (lf 131955623100480) (lf 17114718415) (lf 17114718415))) (node (node (lf 10330573011789929414664) (lf 918841536568459288) (lf 720657313635139596) (lf 10330573011789929414664)) (node (lf 12819325099) (lf 900799095143661584) (lf 12819325099) (lf 12819325099)) (node (lf 1843417) (lf 8265096195010743402526) (lf 1843417) (lf 1843417)) (node (lf 8389615723) (lf 116007603929096) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 40133852209159) (lf 3408153) (lf 14966587440) (lf 40133852209159)) (node (lf 125906229469349) (lf 107213926957100) (lf 1071954578587369522) (lf 125906229469349)) (node (lf 48933166948361) (lf 7379535382582227583000) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047258181) (lf 1008900880973955116) (lf 7047258181) (lf 7047258181))) (node (node (lf 112711552835723) (lf 3293509) (lf 950360687853895722) (lf 112711552835723)) (node (lf 26941055131685) (lf 139646432993344) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 918828887084204060) (lf 1695823) (lf 1695823)) (node (lf 15906726059) (lf 927843783054721082) (lf 15906726059) (lf 15906726059))) (node (node (lf 3422724115) (lf 3449251) (lf 1071972722945146948) (lf 3422724115)) (node (lf 12416622741) (lf 900799095143366672) (lf 12416622741) (lf 12416622741)) (node (lf 12544182333624451366932) (lf 7822176178857304195102) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16846332147) (lf 1080980472223924296) (lf 16846332147) (lf 16846332147))) (node (node (lf 7969822190145161576596) (lf 107213926793244) (lf 6789140486433576091660) (lf 7969822190145161576596)) (node (lf 35738356244511) (lf 1080977169930895376) (lf 35738356244511) (lf 35738356244511)) (node (lf 1827019) (lf 1080958479843557416) (lf 1827019) (lf 1827019)) (node (lf 208915598884980) (lf 1098994316682887176) (lf 208915598884980) (lf 208915598884980)))))) (node (node (node (node (node (lf 90119) (lf 16980549869) (lf 950352989259120652) (lf 90119)) (node (lf 2080612379) (lf 102265520603164) (lf 8707628891700623392780) (lf 2080612379)) (node (lf 4228341791) (lf 9371900831738748370960) (lf 4228341791) (lf 4228341791)) (node (lf 1728667) (lf 927840490559750184) (lf 1728667) (lf 1728667))) (node (node (lf 40134926016521) (lf 3440925) (lf 116011228725310) (lf 40134926016521)) (node (lf 8412490009117514285188) (lf 131954482970668) (lf 936853186835775550) (lf 8412490009117514285188)) (node (lf 99135754527527676485877768) (lf 9297996766251510611992) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852564549) (lf 1080973873275011116) (lf 7852564549) (lf 7852564549))) (node (node (lf 774698310208405636) (lf 3457357) (lf 1044951123436044330) (lf 774698310208405636)) (node (lf 59926403964941) (lf 1008916280780783688) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644900102929465414) (lf 1135001672419213340) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15772246187) (lf 1144016568389730362) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013756563) (lf 3416479) (lf 1062965524495695952) (lf 12013756563)) (node (lf 16443154597) (lf 1143993478645252112) (lf 16443154597) (lf 16443154597)) (node (lf 9003002018649834406084) (lf 810742501530239006) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007157) (lf 1080977173957427276) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1335435) (lf 2089213) (lf 122606285078542) (lf 1335435)) (node (lf 156132597514260) (lf 16106676252) (lf 738678309751390228) (lf 156132597514260)) (node (lf 1597507) (lf 1008889885857382424) (lf 1597507) (lf 1597507)) (node (lf 1843423) (lf 131952670146600) (lf 1843423) (lf 1843423))) (node (node (lf 92919001325701) (lf 3227943) (lf 950352990869733412) (lf 92919001325701)) (node (lf 26940786663433) (lf 138550545711171) (lf 1062939679261065252) (lf 26940786663433)) (node (lf 7181295691) (lf 1080976070956122136) (lf 7181295691) (lf 7181295691)) (node (lf 7047274535) (lf 9298167914032467279916) (lf 7047274535) (lf 7047274535))) (node (node (lf 87420906365063) (lf 3539287) (lf 129757338239024) (lf 87420906365063)) (node (lf 1062944631225090188) (lf 1135020368882270286) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750412361) (lf 131953878056988) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057823949) (lf 1080980471284400186) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 99516071190661) (lf 878288798419763216) (lf 7674485120582419595272) (lf 99516071190661)) (node (lf 11437512781245633052694) (lf 8264898028930557345808) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 103367511432038938879508502) (lf 1144013272002838558) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 139104664330421) (lf 9372081009808703979598) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 1044957718626762766) (lf 9463472261)) (node (lf 88521357598865) (lf 954870333990141982) (lf 1044925284241702948) (lf 88521357598865)) (node (lf 125908377215173) (lf 810740302104297496) (lf 125908377215173) (lf 125908377215173)) (node (lf 942181) (lf 9298113868637915480104) (lf 942181) (lf 942181))) (node (node (lf 5033271307) (lf 3162419) (lf 1062972118612672548) (lf 5033271307)) (node (lf 128104447402149) (lf 131953878056995) (lf 8560226103384309628990) (lf 128104447402149)) (node (lf 44535388872717) (lf 9372080980121890029592) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282128667113555558440) (lf 138550545711168) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 44531361898505) (lf 3228003) (lf 950367285863284792) (lf 44531361898505)) (node (lf 35737416605737) (lf 138554572562556) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085556937) (lf 1144024264971190300) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194347) (lf 954875276826345536) (lf 16175194347) (lf 16175194347))) (node (node (lf 188423) (lf 878288798956634136) (lf 936823494652854280) (lf 188423)) (node (lf 34638576115739) (lf 954862086713409552) (lf 34638576115739) (lf 34638576115739)) (node (lf 1777753) (lf 7822320294045380313118) (lf 1777753) (lf 1777753)) (node (lf 16577798329) (lf 950336496316022792) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 9597689991) (lf 3408145) (lf 950367283447365652) (lf 9597689991)) (node (lf 1400995) (lf 1008913530189774888) (lf 97867272699952) (lf 1400995)) (node (lf 13893181639) (lf 9297933715856727310360) (lf 13893181639) (lf 13893181639)) (node (lf 1892547) (lf 1144013272942362668) (lf 1892547) (lf 1892547))) (node (node (lf 15944059559941) (lf 3350935) (lf 1004417077253636134) (lf 15944059559941)) (node (lf 10994520700901422022666) (lf 116559171977280) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 130306155323533) (lf 92363272028188) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638012073) (lf 131955623886932) (lf 15638012073) (lf 15638012073))) (node (node (lf 88520417976457) (lf 3285391) (lf 1062965523287736382) (lf 88520417976457)) (node (lf 1089970077883973778) (lf 7822104113566684741648) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 696403) (lf 1144037459110920220) (lf 696403) (lf 696403)) (node (lf 16175194345) (lf 1144037459110920256) (lf 16175194345) (lf 16175194345))) (node (node (lf 101715094462613) (lf 131952335323160) (lf 801728703997820940) (lf 101715094462613)) (node (lf 9224227823600260169882) (lf 131951059533840) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1007699) (lf 9298167906335885885470) (lf 1007699) (lf 1007699)) (node (lf 17114833147) (lf 1004403881100640264) (lf 17114833147) (lf 17114833147))))) (node (node (node (node (lf 548875) (lf 16980484317) (lf 1004403881369075724) (lf 548875)) (node (lf 2080595987) (lf 109964249595932) (lf 8707691942095406694412) (lf 2080595987)) (node (lf 12819325087) (lf 1135039057157390352) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956932425629850) (lf 1135006073419169832) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 79791760605869319544422404) (lf 3359007) (lf 114359947386960) (lf 79791760605869319544422404)) (node (lf 6912532487) (lf 102266662314042) (lf 1044949473497514064) (lf 6912532487)) (node (lf 114912455598217) (lf 927825091357048856) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443580645) (lf 7822338316140471222316) (lf 16443580645) (lf 16443580645))) (node (node (lf 918828891447050372) (lf 3457359) (lf 1098994318964588586) (lf 918828891447050372)) (node (lf 59926403915789) (lf 1144024269602144328) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405666967695) (lf 109963242962972) (lf 131405666967695) (lf 131405666967695)) (node (lf 68726792478765) (lf 9298059835337991585850) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 46730922074131) (lf 3539325) (lf 1062977070374420584) (lf 46730922074131)) (node (lf 4228325427) (lf 711647910256951312) (lf 4228325427) (lf 4228325427)) (node (lf 9003002017000365523092) (lf 7822194193255813709854) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1675403390463279188) (lf 9298113888429124780108) (lf 1675403390463279188) (lf 1675403390463279188)))) (node (node (node (lf 7158066364012550996100) (lf 2072817) (lf 950352989393338382) (lf 7158066364012550996100)) (node (lf 1302559) (lf 139648916504604) (lf 855771900063236116) (lf 1302559)) (node (lf 1630403) (lf 6198817661073102192664) (lf 1630403) (lf 1630403)) (node (lf 1843297) (lf 9298059825442386935848) (lf 1843297) (lf 1843297))) (node (node (lf 110512261177481) (lf 3195179) (lf 950357388916310052) (lf 110512261177481)) (node (lf 31339370061861) (lf 102258876825635) (lf 828753594659766310) (lf 31339370061861)) (node (lf 15772262603) (lf 1080977170467766296) (lf 15772262603) (lf 15772262603)) (node (lf 16040927463) (lf 9372080991117006307372) (lf 16040927463) (lf 16040927463))) (node (node (lf 13892722831) (lf 3490139) (lf 1004407182454145074) (lf 13892722831)) (node (lf 12819193999) (lf 131955623747668) (lf 12819193999) (lf 12819193999)) (node (lf 44535388905489) (lf 112155286831132) (lf 44535388905489) (lf 44535388905489)) (node (lf 9298240007368016167116) (lf 9298167921729048674362) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 810731505810817156) (lf 878304191582781456) (lf 765699906710355976) (lf 810731505810817156)) (node (lf 4362543145) (lf 810742500590714896) (lf 4362543145) (lf 4362543145)) (node (lf 2023641) (lf 8264979101420431556638) (lf 2023641) (lf 2023641)) (node (lf 8523800691) (lf 1135039061720793172) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 10000375941) (lf 3211529) (lf 1098994317085540366) (lf 10000375941)) (node (lf 88521290481808) (lf 1134996726899245086) (lf 828753601639153702) (lf 88521290481808)) (node (lf 117111747289221) (lf 7527028270378879615000) (lf 117111747289221) (lf 117111747289221)) (node (lf 843843) (lf 9371954888128416448552) (lf 843843) (lf 843843))) (node (node (lf 10403029131) (lf 3309875) (lf 1099000915631702052) (lf 10403029131)) (node (lf 101716168319113) (lf 1135009369000722467) (lf 101716168319113) (lf 101716168319113)) (node (lf 12248998395249496195084) (lf 837756396002066460) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16175145191) (lf 131954818580552) (lf 16175145191) (lf 16175145191))) (node (node (lf 44533509398537) (lf 3211625) (lf 1062965522885083192) (lf 44533509398537)) (node (lf 11215908654132547092496) (lf 139654083887171) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 123709085556881) (lf 1144026463994478620) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114734831) (lf 1144026463994478656) (lf 17114734831) (lf 17114734831))) (node (node (lf 10671546515) (lf 837759151089598488) (lf 7674701293364533772296) (lf 10671546515)) (node (lf 11584834533905444192282) (lf 1144013271063314448) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6510288969) (lf 7822338308443889827870) (lf 6510288969) (lf 6510288969)) (node (lf 1908953) (lf 950340894362599432) (lf 1908953) (lf 1908953)))) (node (node (node (lf 13355835527) (lf 3522833) (lf 1071972719723921428) (lf 13355835527)) (node (lf 10773348923201055662114) (lf 1144006672784883747) (lf 114359947362352) (lf 10773348923201055662114)) (node (lf 8486430125394151096454) (lf 900818891721736216) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925283) (lf 1080966176693501996) (lf 1925283) (lf 1925283))) (node (node (lf 42334217805837) (lf 3506497) (lf 1062972118746890278) (lf 42334217805837)) (node (lf 12550774955) (lf 16106651683) (lf 12550774955) (lf 12550774955)) (node (lf 130306960629901) (lf 131952669949980) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315742795) (lf 1135030263480287328) (lf 7315742795) (lf 7315742795))) (node (node (lf 720655664502898824) (lf 3178869) (lf 1098994320306765886) (lf 720655664502898824)) (node (lf 101716973740197) (lf 9371630615761105649680) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728707) (lf 6346436652957855711262) (lf 1728707) (lf 1728707)) (node (lf 132507057856721) (lf 7822338331533634011208) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 101715094446217) (lf 1135014318682636312) (lf 936836692819181580) (lf 101715094446217)) (node (lf 16980025517) (lf 1080973871395962896) (lf 16980025517) (lf 16980025517)) (node (lf 1007643) (lf 9372080983420424912926) (lf 1007643) (lf 1007643)) (node (lf 17114816699) (lf 950373879711924232) (lf 17114816699) (lf 17114816699))))) (node (node (node (node (lf 1138821) (lf 14093884496544365527102) (lf 950373879980359692) (lf 1138821)) (node (lf 10671579283) (lf 116553870237724) (lf 765699907113009166) (lf 10671579283)) (node (lf 139650796044446) (lf 756688302966538264) (lf 139650796044446) (lf 139650796044446)) (node (lf 14832804045) (lf 8264979106917989695528) (lf 14832804045) (lf 14832804045))) (node (node (lf 92918464454791) (lf 3178789) (lf 127558315409512) (lf 92918464454791)) (node (lf 15503515783) (lf 13087703104) (lf 747687701318516772) (lf 15503515783)) (node (lf 8560262142083443769540) (lf 1134990677303099416) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676933) (lf 1080977171809943596) (lf 15906676933) (lf 15906676933))) (node (node (lf 17043571204103) (lf 3391829) (lf 122607894986800) (lf 17043571204103)) (node (lf 130303739125925) (lf 1008918479804039244) (lf 130303739125925) (lf 130303739125925)) (node (lf 8191291231262545068174) (lf 123157382692892) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13429788191944845590572) (lf 9298077849736501100602) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 46731190509573) (lf 3441023) (lf 1071986468652433516) (lf 46731190509573)) (node (lf 4228325415) (lf 9371657637358869921808) (lf 4228325415) (lf 4228325415)) (node (lf 729111) (lf 9371720695450234617886) (lf 729111) (lf 729111)) (node (lf 139104664576213) (lf 9371954907919625748556) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 2483101701) (lf 3162371) (lf 950360685974847502) (lf 2483101701)) (node (lf 10551960982613777367054) (lf 878296495940796446) (lf 1098966279941685268) (lf 10551960982613777367054)) (node (lf 55531042054213) (lf 7379409281792660979736) (lf 55531042054213) (lf 55531042054213)) (node (lf 193520556818512) (lf 9298077839840896450600) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 7379454313395251101828) (lf 3326251) (lf 950363985986175012) (lf 7379454313395251101828)) (node (lf 57728185999397) (lf 900827140340645946) (lf 1062942977795948586) (lf 57728185999397)) (node (lf 15772246155) (lf 1080980469002698776) (lf 15772246155) (lf 15772246155)) (node (lf 16040911047) (lf 1135009372759359546) (lf 16040911047) (lf 16040911047))) (node (node (lf 13892706439) (lf 3408225) (lf 1044951123972915250) (lf 13892706439)) (node (lf 16040583335) (lf 1144030864524427348) (lf 16040583335) (lf 16040583335)) (node (lf 114912858317001) (lf 16106651676) (lf 114912858317001) (lf 114912858317001)) (node (lf 9298226494919463764140) (lf 9372080998813587701818) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 954862087049461892) (lf 1008895936393117712) (lf 936836692550746120) (lf 954862087049461892)) (node (lf 1405158271937216536) (lf 8264916043329066860560) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 1728663) (lf 900806791725056030) (lf 1728663) (lf 1728663)) (node (lf 2023667) (lf 1144046261780856928) (lf 2023667) (lf 2023667)))) (node (node (node (lf 13221666949) (lf 3178765) (lf 950350790772703252) (lf 13221666949)) (node (lf 1008894837821472912) (lf 98967321337896) (lf 801734202898137130) (lf 1008894837821472912)) (node (lf 8412670170696942895236) (lf 9297915701458217795608) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 106994141370981130044981282) (lf 837768498280611884) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476787339) (lf 3506487) (lf 950357389050527782) (lf 11476787339)) (node (lf 828755251310133384) (lf 1144016570873266234) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 114912724082829) (lf 954849988058529820) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638257833) (lf 954875283268862028) (lf 15638257833) (lf 15638257833))) (node (node (lf 10035389090457605750792) (lf 3178861) (lf 950367286265937982) (lf 10035389090457605750792)) (node (lf 11215908654132547092496) (lf 684626310076760080) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 132505178546321) (lf 1135020364117164060) (lf 132505178546321) (lf 132505178546321)) (node (lf 140203773452495) (lf 1135020364117164096) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 31337759301641) (lf 83567380529176) (lf 8781587002582412951560) (lf 31337759301641)) (node (lf 11585104749883086422042) (lf 1080966174814453776) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14564368585) (lf 1080977170870419486) (lf 14564368585) (lf 14564368585)) (node (lf 2056315) (lf 1004392885984198664) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1122313) (lf 3293461) (lf 122606687879206) (lf 1122313)) (node (lf 99517413531813) (lf 94562295316515) (lf 134151156957232) (lf 99517413531813)) (node (lf 57729259986953) (lf 1135006072345427992) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876069) (lf 918828887084367916) (lf 1876069) (lf 1876069))) (node (node (lf 81000834017453136398098436) (lf 3195205) (lf 116009885630506) (lf 81000834017453136398098436)) (node (lf 15772115115) (lf 138551552344128) (lf 15772115115) (lf 15772115115)) (node (lf 8707854109071898132620) (lf 837764092583575580) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7181262891) (lf 1144052855897833596) (lf 7181262891) (lf 7181262891))) (node (node (lf 936836693155233928) (lf 3309941) (lf 1044957722250641476) (lf 936836693155233928)) (node (lf 16443154611) (lf 98965710405648) (lf 16443154611) (lf 16443154611)) (node (lf 64327403610133) (lf 7379454321087469649950) (lf 64327403610133) (lf 64327403610133)) (node (lf 1990771) (lf 8265069196502723313736) (lf 1990771) (lf 1990771))) (node (node (lf 119307817394313) (lf 92369915805724) (lf 1098966279404814348) (lf 119307817394313)) (node (lf 16912908460) (lf 9298077826646756917264) (lf 16912908460) (lf 16912908460)) (node (lf 1810635) (lf 7527046293573482151976) (lf 1810635) (lf 1810635)) (node (lf 2072701) (lf 1062965519663857672) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1138823) (lf 17114816751) (lf 1099000914021089292) (lf 1138823)) (node (lf 12550627467) (lf 123151745310748) (lf 882793497424855054) (lf 12550627467)) (node (lf 175926223028280) (lf 83567178907672) (lf 175926223028280) (lf 175926223028280)) (node (lf 794719) (lf 900812289283194920) (lf 794719) (lf 794719))) (node (node (lf 110512261111943) (lf 3309861) (lf 130856850292846) (lf 110512261111943)) (node (lf 31338833174565) (lf 123157382692931) (lf 6789167521225479897124) (lf 31338833174565)) (node (lf 8560262142083443769480) (lf 1080973871932833816) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15369543845) (lf 1080980470344876076) (lf 15369543845) (lf 15369543845))) (node (node (lf 9961593089371192508422) (lf 3539285) (lf 114354779979824) (lf 9961593089371192508422)) (node (lf 11611185293) (lf 954876381639639118) (lf 11611185293) (lf 11611185293)) (node (lf 1712209) (lf 102258876825628) (lf 1712209) (lf 1712209)) (node (lf 132507057873101) (lf 1080977172749467706) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10182981046451145187332) (lf 13086752803) (lf 720652915320127496) (lf 10182981046451145187332)) (node (lf 4228276247) (lf 756683906530738192) (lf 4228276247) (lf 4228276247)) (node (lf 778263) (lf 954862087652933662) (lf 778263) (lf 778263)) (node (lf 16443547861) (lf 1080980472626577486) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 4630618117) (lf 3227907) (lf 950367283044712462) (lf 4630618117)) (node (lf 8191210140627843104918) (lf 107212987432990) (lf 90170691289124) (lf 8191210140627843104918)) (node (lf 97926681115943859833552900) (lf 1080950782188306456) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101206689) (lf 1080977171541508136) (lf 15101206689) (lf 15101206689))) (node (node (lf 1138699) (lf 3244337) (lf 1004417077119418404) (lf 1138699)) (node (lf 57727649128457) (lf 954865386523361338) (lf 1044936275599491120) (lf 57727649128457)) (node (lf 59928551710789) (lf 9298167903037351002136) (lf 59928551710789) (lf 59928551710789)) (node (lf 9076870068535266164902) (lf 113261777895488) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9346855575561) (lf 3514795) (lf 1098994319501459506) (lf 9346855575561)) (node (lf 130854635782310) (lf 1135030262339436640) (lf 130854635782310) (lf 130854635782310)) (node (lf 132505178595529) (lf 954873077803057180) (lf 132505178595529) (lf 132505178595529)) (node (lf 69826438291535) (lf 1008916274136809536) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 204823) (lf 1135014318145765392) (lf 6789149491433807593480) (lf 204823)) (node (lf 12416524441) (lf 837768496401563664) (lf 12416524441) (lf 12416524441)) (node (lf 2023623) (lf 1008893184392560670) (lf 2023623) (lf 2023623)) (node (lf 17114783975) (lf 116009617580070) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1006706695) (lf 3162383) (lf 950357387842568212) (lf 1006706695)) (node (lf 352291) (lf 954855490918711336) (lf 1044928582776586282) (lf 352291)) (node (lf 6912811079) (lf 7527046284777389129752) (lf 6912811079) (lf 6912811079)) (node (lf 1876163) (lf 954862088592457772) (lf 1876163) (lf 1876163))) (node (node (lf 7453250302387237781643) (lf 3391803) (lf 1004407181648838694) (lf 7453250302387237781643)) (node (lf 1044936279962468488) (lf 112161125400640) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 130306155323589) (lf 1144001175226662940) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638241449) (lf 1008919578309034062) (lf 15638241449) (lf 15638241449))) (node (node (lf 114908697059469) (lf 3342701) (lf 936853182473699390) (lf 114908697059469)) (node (lf 102816485367955) (lf 810731505474273296) (lf 102816485367955) (lf 102816485367955)) (node (lf 8855446076609906966672) (lf 1135023662652096540) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 9372026984762366017742) (lf 1135023662652096576) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10330573028832560988180) (lf 927848735823216664) (lf 8707529812508821061644) (lf 10330573028832560988180)) (node (lf 12550824107) (lf 918813493921579024) (lf 12550824107) (lf 12550824107)) (node (lf 15101272217) (lf 1080980469405351966) (lf 15101272217) (lf 15101272217)) (node (lf 8389615675) (lf 122604673695752) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 40134925950983) (lf 3424537) (lf 116010423418930) (lf 40134925950983)) (node (lf 99517413499013) (lf 918828892922937388) (lf 855785095008075832) (lf 99517413499013)) (node (lf 57729259970569) (lf 7527109335172172431384) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258149) (lf 131952938582060) (lf 7047258149) (lf 7047258149))) (node (node (lf 95117487743109) (lf 3342661) (lf 950363986388828202) (lf 95117487743109)) (node (lf 26941055131661) (lf 139651063988288) (lf 26941055131661) (lf 26941055131661)) (node (lf 61028331806791) (lf 927836086473162780) (lf 61028331806791) (lf 61028331806791)) (node (lf 16846282987) (lf 954865381221597242) (lf 16846282987) (lf 16846282987))) (node (node (lf 10134659219) (lf 3187075) (lf 1071979320014913604) (lf 10134659219)) (node (lf 16443187381) (lf 954842291477118992) (lf 16443187381) (lf 16443187381)) (node (lf 12544308436063486623764) (lf 8264898036627138740254) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16443662515) (lf 9298113886230101524552) (lf 16443662515) (lf 16443662515))) (node (node (lf 7969822186296669536392) (lf 12079882268) (lf 8707601870102859120652) (lf 7969822186296669536392)) (node (lf 69823350956091) (lf 9371873810140984098832) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056415) (lf 9297933724652820332584) (lf 2056415) (lf 2056415)) (node (lf 208915598884972) (lf 1004380791624548364) (lf 208915598884972) (lf 208915598884972)))))))
set_option maxRecDepth 524288 in
private def p41355 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47349a6829b12e220f44a78391263e470238ac4bb0ef2475434080d104c63fbc7f8938b273e474427584db25ce1bac382860f07c60fd43fb87910e2a4e964b9897b12b54d8641e89710f1d201617d939b2356098c9b091a100a20a2c1c3837323b247249d28739097613b48e8868727164e7a39cd39b23560144131828b070e47649d28fef1fe2043c39c880f100a033a39cc38723b20dcc8e4877906f64d3414d87390e6e1be48eb876d23a60b7c33d878f263e4e9e4b88981129d4e962ba857923a24e8e21684ed08b14e7e21486870af210fa9b0c2fb273646ac9b091d9101a4e7a9d0c39d23814e7e1c383f6a73b0e3c8e6539b84c601541c2828aa6c31e1c17d91c705fe470c13186fd01b63fbc7f8818b26c20a2c1b991c9272e47449ce939b09b14e7621684590e6e4d2430c84e98bae162a26cc4e909b2183a9cdc80507ca0fd29cbc17d0ef20bec21486870af24e2c21f84bb01de1cdc3fb9396a6c3471c17f91c305f6098c00b805926c20be48e891c9078610a4343857904c21de40be835d118e20e443888f5033a03bc21f534da38e098c9a682fb26664744214939d050e0a1400b803100a201548d091ab05fe0c348e191d526c21bf417c838723920fac8ec87370d0e15e49cd539da69a0bec99991d10852471c33b86990d3a47548ec830d060246848e18051270a03441c2837323564724087857900864e6e25d938b087d22064bf88c6909707844258880a7330cc48eb53978f2206749cac84712ed4e4e32b895712fe250a9c8c335234d4e3e2168458a71b01cc2e25387885210fc3c888fb2707259c4ba5355866e473a9a6d34d23b2471c1318fef27060e141bd91ab239a4d54028831f050e4ccc34991d123a615e415e88771bf14d569c1837323920e148d5934d23b2098c8d0803b270e4ccc8e884290d0e15e49c5843f09764d5426591d50d321bf41438737002e0fac17c5355a3424e1c99991d1269a47643439383070a46ac2bc837323921de48e19355107225bc3c75355818a4e0c1b991c904c20dec8e691c7115a4d6c17593550dea0e448e791d7066e47029c5c779271323ec421c84312ea1e3a9c3d38306e647249a691d90ef20984189832104fe0a048e191d50de2031434082eb115a20e44ab896f270e12ec26591d1085a11642ba878ea70f1c648ea5383a69a47649b991d10d0e4e0c34c91d5270a468427a84cb1cb60c4c9bf91c2a70b098c028831f05054dfe378825f26fd4e0e9a691d926e64744343842904c60a141448313063e0c840188055238646848ea91ab04be031437884cb0af20bac21f88ad12fe23d29a6c2630d3a4d341c3831305094e0642c937d930222f29a6c69d04c64d348e1832123aa1bc412f8387063e4dcc8d091d1018a132c341937ca6ff0314265937d8e32255c41c88ad05d54dee8eb93798676469a4afc84912bd4dde4bf88a2a6eb0c7c8d0537384c6016434f8288a637255c38c48a79082229a53fc26305161a7c8e8869923aa471c8d084f5099629fc98d5371a6d61bc445b894b8cae21244a5406f885e01bc28986b708dd4dbe180936d87be470a9b5c6f105d14da6378832123a94d9e456883911760d42191c2fb0646471a9b2c41906a14d8e451897f11754d8602891a1002e471c131830d23aa4d0e1ef9342a6bf22ec1a9535d929a1b12191d35b05d24684378832323a94d6e06282ff05cd4d664529357930222ba9a9c0130f1e4d4c41b5355878a4d3a9a9c97f12dd4d468e6838f269f0dcc8e4534d870e0a129a5c397239d233642188cc91b325fc46c4857a67e215a990c26306e64c829a4c42d00b21a7c22a53478aea15e48e89345885a016434f8456a6871bf417c534186e60a2a43bc5d90b19211e4238876a67f25fc456533d8722473299dc8a526732604464533780ba0a6227dc391239113d627d85f709e94cd64ae885d9266217247cc97b11f14cce13180590d3e0a1a998c57918c14cbe4ad932d92f6226a995c685008209d253fc6c114fe0a2c34c83330eea3a42994c6fd264f202c39b49479082251c32b53258d321dd2991c8ad12fe255a990c3db06c60d9400c865d05154c7e163838723a6476433d931d8d4a1b1298dd1a1234e05cc0a08bb4a63318442ea86408e6b1cd432d8738a62f097c0328290a62b264c4474bef97de4c545fa852117f92fbe5f78f710a4a3de298ac52f0a523e1a989c0610d4e0a4288ec62925e9446e88e911b0b89404680890130b894c463f987f10ce94c3e971824509430864017449b894216b424d4701885a161434d84588dff1c0437f860ea61b178c0ff530b8bc60802984c9370d9b261c48b46cb8d9a190c36553078afa089448c897d110d4c16112863326072214980c987126d4bfe25284cea5fb12d428e42dd84c6099416e52fb877206ac0ff459f8b4a167c40a52f98c52119c25685370a2d4bde1778342a5eb119c28d52f3895a13c2978c40f18f54bbe447899310f54bb640a92eb912624fc4cd52e9841a0f4a973c0db05f2080e1f2860e83f3080c2d881f881b70f8c06d82f8a5cb1a9437a8742a5c7073c10b8244a5c3189410392d8a5bf086c11f52dd8b7e16bc96dc0b109394b6620092d2a5af0ee40ff52d58c3e172431a52d3838a08ca968c531099d4b3e30f85310c63174431840cf819e034c30752cd83060d9a965c25b04e1) (ReplayFast.packedGroup 6 0x236612d82fd05cd216642c91d510160fca42cc6f10dda470c19991d69093473441cc7d123a51f4e2eb85c48e2b1e043e985c48e0b01cc14c44fb8672469a005d34d09f6002c16191cd0e2a470c12f87050536471c190831f23aa468437880c505d622b441c88bb06a20d4c20c81412722473a27dc00b0e2a470c13184fb0de21bd48ea91d70d322124145805106724e62424c00b0e2a470c27d86f523ae4d3416191cd06e647241c79354907b21244bc44fba69a002c16391d309f61a948eb82c3239a1c548e1825f0e0a0a6c8e383370672473c8d3841901924d9c175474391b222b227dc74306e613ec8e44743a69a002c16191cd238e1d0c8e784190e0a39623a1c00b264247249a682c70e0a098c27d8335066e4e64028828b264a398a27dd34d00160b1c8e987152386097c3828385070e46ac8ec87790cf613ec41c88ad1286003e175800f0cad13ee9a6800b058e474c33d829b129a25bc364878f08e24d1a1c1c97b12a10b9610f821d005d002e382800b05ca0dbc1c184fb1cb10e0e9a6829b0e0a1c548e191c100160b448e986a707060a3c41c8957129a0c8418f91d5234219e49bf86c70e32474423884bb269113ee172932100160b941b787150e0a473c19f84031cce1d3c73143838e2a470c37586f10dea47548eb86990706202c3b1873087071c549b491c285cb47049a6800b05a2474c353871523860a6c8e482e5115e20f44529317073a469c8e78859239247049a6829b0e2a470c12f800b05a2474c35382e5115e20f4452839d239e4c5c8d3829100ba258c456883911760e0c38291c70676475c1a98743027a13f4973813a85cb47049a6800b05a2474c353871523861c1414d82e509f60f0c1bd83f090b30cec53f44fb84be0ba41738651000e0034148933b06b9002e8e091cd001613ea172c71523864d049d4400ba39a47049a5800b26410a3e12f88a3115a0a4400382ea8017002c38a91c12386097c382934d05360a3c8eb86f505ca0a4498b8007234e0bac457883d12c646dc1ed823b0647105c408874085cb1c548e191d70dea097c38288a5107a22bc9a082ea851f1c548e1825f051e0c8c42c82e51cad216638a91c304be0a3c9b8484193022162147d34d00161c548e091c3053622bc41e88a5262e4de2005d1cd0e2a47048e1825f0c96193c35591d7267a0e4414783972392473c72b88af116220f442088a5107e0c7c00591a102f6060c0628013007646aa72bc7152386097c3828e56a68303149ba533da3821aac8eb934d239a4cf4028827b27320cec9a5533d84c64d3416f869305164d3c8e04e5785d603249bc4383a67a0e0c8e48e57004a005c131836f051619741b3533d8706472400b82631cae4d3416f869326810e0e72b80bf002e1c548e091c304be1c141318383114a20f445782eb0de2475434c828b06f64cf21c1c0bf2756395c00b87152382470c12f8705269a0a6c1318291262e0e441ce8009234e47348e781310676475c37a82eb115e22c441e884112c6232c3a08811082e0f0c1ae83830ef20a2c34e91d8a75747049d6934c9caf47049a68e5723924eac9d6c6a723a60b4499e53ab8e2a02fc72b91c9275222c442088cb115e20f44b188a5115a20e44a691c12386097c9a6829b05224c5c1c8839d0012469c8e691cf02620b4419d91d323ae1bd43a08811082e0f0c1ae86470d894ea638a91c304be4dc6382936905d54d4645888a7262d395e05f80250e2a470c12f87050642475437882eb115e20f4452800b864247549a682770e2a47048e187050536098c1b1836707860f6c3bb877f239e4764340800b0d4e474c1688e568017097c148800b26e129fe37a91d6919320dc0094715a6a2473c38a8a7f11924d3e8e68391269d4d4653f88c926a14dbe0a0834e94ff0c4c1318a7f0d260a2c0289399065e4dbc8e75399a3421c148e391a702e605045d7536fa69a29fc16391c11192395e1cb91cc94ff0c4c46491cd0e0a4d348e382df0652473c20c8e588e730e5c03291cf0e720a42464c3131cae1c0c1bd88c907864d3416891d30e0a098c17c801701a229fa72bc37b1cad20ee41d80129caf4d3416888c907861c1413183131cc61dd434c86fd0516005c17c4bbf82e605045e548c9a69a23248e4836f177e0b4472b831705de1dd475a4e57919247241b787051cad2efe46491c906de1c141998bbf1caf0f7c72b531f8d321cc25dfd1a7238e0c5417791a102e605045df52e7847646da464c8c907064d3416191c1073a473c18992e687074d3416191c104ba0e0c1c091d923561de40be835ca5cf1c141ee8e5691934d3414d82c323820b448e986a7119220f4452880584ba0a441ce8065239e0cbc8d34705a69a471c13182fb0e0a196c34c91d5061a0c048d091c301a20be49b783dd2392473c40291cd05864e82402d1c70e0a1a648ea83012386196c17d8263061a468406882f926de20148e447398d564e62382c2fb238e098c9cd91ab0e0a00c401d8043051646848e8873923aa0c0497391c28e7313b439c52e786e647241bd91cd100b0e3c1c891cf0e2b0ca48e0470585f64e6c8d591c704c620148ea830d060246848e1805101a20a2c087837323920e1c8ec91d501a2098c7f78ff10e2a15e48e884eb09b64b9c38287030c1e475c1f1931f0ef21a041fa87f70f194c7e1b991c906f6)) (q (ReplayFast.packedGroup 6 0x9bc139889712fe231c1ae877911fa4762137cff11fde471c00591bd001a0c2c8ea82fd23860bec13386fd01b60c248d0831d07ca079c33b8689051e1cda088c04f021d003638091c7001e472400591bd04b620e409e8805238221248e982b30cfe044444b897f115a231c4a1826f06ba0044006817d11b246ac8e1832d0656475c8d386a50282195c8d086ed01a2013c8ea831b020d09be8e3800b237a21248e982b3022222644c088bd112e25fc4b088ad100a4704380826f239e096c328864d05d2470c19691d70e82100c1a8484984de473c00791c90fa24e7241cc26f239e471c4248419239a226c4248839238e22fc1a9483984de473c8e38419239a002c41c91bc92af220444b4849909247344ab889b92f6226a4abc849239a471c00591bd117e20e41a7489ba38e002c8de889b022220e615988389093471c00591bd055e0d3c4ba81108e03002c8de91c70e02471c42491a1001646f41848111238e09bc8e7800f23920f148e189570656469c42491a10282002c8de8309259b22644c088bd06a529fe3468732909309bc8e7800f23920f148e182670786471c00591bd063a0c6442491d50dd61a141858a7f113625ec4ad91d18e2e395e3fb83f494ff471c00591bd04de473c00791c9078a470c13383c3063a4754185831904b629fc15791cd265646ac1be83f094ff471c00591bd04de473c00791c9078a470c13383c3063a4754185868507c1255e13791cf001e4e848e4484984ce034418c82f8906f096c1e2830526d5201613791cf001e0e748e4426f84de1ce600591bd238e1c0615782b3109109be00591bd04b609bc8e08329066e0cd48e391c323ae469c17e8781116225ec44d811084df1c0413791c3001646f40888777112e469c4bf833b12ad1c0613791c3001646f417e91c6851f20348ec426f801e472400591bd04ce0cc48e391d70d562014451897f112e0444184830b234247541ee831c8223002c8de825b04da09bc0188045008200f4342868923a246ac8d091d523b213b4380400f801646f412d800f239a471c1578a7f0222225c4bf88a3106e470472b91cf051e470c1978739234d0a3e72b91cf106e470453f8111112e25fc00791cd001646f48e382af051e1ddc9bd48379cae473c53f8111112e25fc456800b237a096c1948337066a20dc8e14e579cae29fe53f91c69caf471c00791cd0832002c8de82af08b2044218ec6fd01a20c7417c4975a6fa226247ec80d0d2a1cda088c00f239a002c8de91c7055e23f44ba410d821a005c0884bbf9cb20ebc6f84975801646f412d826f04da1a244ba91d892f3202c39848fd801646f412d837706ea47648d58689008209ca457c80b07e920de8eb91a70f031bd438a477780ca096c3bb82910c86192c13783650e291dde12d88a3114a25fc4c08897115e09bc322871581920baa332c6110b1513ee2f086e70fa913be21484cb087d137630780cf09b6043a1b2d33f112d0d8e40583f683e724cc47e41e789ba13bc30741858d4e1b220c1c46b005d01ce21485790879003e8e3800b237a003c14e91c1053609a415991d30d6a0a64038807300423fbc7f8871503e505ee12d82fd01920b9c458897b113609d2007d1c704d2002c8de825b03ce05ec1e1836523860bf40c2836305320b2c1b6897923a6060c3bb8665112e25fc456894311b2003c06484fb23ad199600591bd07c3096c1374183801646f417e826904b64b340c191ab23ae010419c8271234e225c064897f115a0b9a1b1c00b237a1ae435a91d723a619fc0c14185878601b41b191a70efe06148ec436587be05ea0c1c00b237a096c17e86f503060ba21b1c269004207ce1b68366830f032446c4185801646f4344825b05fa03241738183916225ec44d826e82f709a40c1817b004207ca0c1c2690cca0db41b2417ba38e079c134800b237a096c7f882990596474c33f83e123860bf41b6836506c61ddc0bd8187030a060c8d5804104da225c44c897f130220dc4568943117a003c8eb83370672473c12291a701920bac46c865300260fec1a781171b31003e37a86a5001d0f860f383e1065a0cac8e391a704d20db41b2866b05f20c6c18c8775177e468222cc89926fa0d421f0c269004a07ce1b6836283cf471c134800b237a096c7f78ff108b225fc44b836d14fe25e41388031008a010401e91d1235646842168183035e06dc0f981e70b06395c32e87830f02033c2e2802f08d6115426d860f07c20d8a72bc269259925e600591bd0d1225e48ec4a7f84d2002c8de82fb06120bf418591a123864754068934292f3002c8de867f0f9a474a4bac00b237a00c4022804123a246ac2c28183036d11661b6845892af475c147c6ab0dea0a3a4a8c6ed0e2d2166060814101e111668e091c704d2002c8de845906c6255c00591bd0786096c9b688ad11460ba4173864b000e0a4222cc8ad2382471c134800b237a096c0128019005a060c8d5804110b225441b2865d0cd61ddc3bf91d90d1209cc44d889d12f6259c4ad897512f229fc17c831b23aa11643c887f707e5116600591bd0d1215d42bc91d108b212ec38c4a7fa3860a3c353883892f3002c8de82fb05fa0be48e14951801646f44a8895785fa4db24a8c3c3001646f412d82e926d9216600591bd115a228c8e091c704b6192c148800700ca469c42c83c326da) (q (ReplayFast.packedGroup 6 0x513e969944d904e3a0a422c01312662112a25c3af0845512610393f78c4a4fda3d3c7a71c01511e3468674a88b06f40ef5443880a107aa20c0ad0aae05daa1fd3cd126950f630c943ca5a7189420692d2a87b089c0c5858aa87739dc086943981d614c48f7542d926e261c4428228a7a70384112493d906224f272ec97d2859247649f891c977f23cc437490b9326242a0f1c34d1771076e0f1859703b52ebe313824927a524f61f58d8707d60ba4a138e61104e399c49e8c5b076a4f6a49ec3eb081e086c31681cb0d7a09141748247175e0d3430f8bbf084a04e44778e5d127e14ac49e8636a86f17bc113543583be4fbc4764b998ada2e629e1c56d278550ce075852502a90a3e2b6828ea86339dc075822ca85f06fc9fa4587888e161aa16c8ed084913a62b686190f4e13a2a15c18b040a089a5ccc79b173150a62e693f89c0315b430c8e00a84b072c3168247047a08040fe81232849509e4178e7ea84b0684a055423927a24fc4778424a8430d34212541f82260ab415481570a5604e473c541d832a089a9efc62527bd506e2b68e00a8334764475541788164bb631192eca64b188c99247a98f321ea433a5415835a069401753d78c3e1f649eb5413910608a2a08c88b127e2632976d2ed046521264248420a81f062c11353bd82264ef2a06c0ad2615502e0508095005d237e4c388de91a7264c469540988ba24864c989210b4d226e200889b277d501e2f7934aa80b17bc9a148f191e623c2a01c999121f25ac48754018e56154427b53ffa5a24ff62f68228a7f702140f053f9832a077a449c625081a224a9f4c0eb23e54f9e2568514a7af20549b38634a7530fec20f533d8c5a104c96f4e018356162a6ffc5710c1d37ee2998085001537e6098802e9bef151428d4df58fb24d0a670c1bf03b9311604281dc91b31a4c1424701844e1c044c848ad842e00ba449c7d927d24b4a1f8c5cf0a6618ca174cce1115a38046fa83f11126236462283b1037e4f9c4568e010c464cf44188dfb27ea062c0ca8df90ada0ba25ccc6190b15224e4568e011bea224c67048d9973223626f8c99313224d2a5ccc2491bf617944568e010c464cf43ec934b1322264c6f8893517324b546fb8df903564f1a6fec139048937ce09582589adf23a44778993127e223c49e93a904650fc66fa8ce127ae22b4700840307e231141d893e324fe37cc20788a31add0fc66fa8ce1115a38041f888939ade4b84449893f13364d0c3ec88d99bfe20bc6fe43f18bca37d467093d7115a38040e581fd03160fc46ff87d9269626444c9888327664f546f943f199c24f546f9820d11b20fc2332c56d0cc94fde99d81bd128208cc44ac8f31129153e309854f0c8123564be88d4a7eb174499d93f383be4fc649c93ef92fa21fa9f6c7bb0f6e19d29f5c7e5277e4fa69759342a7cf37fc9f2c7d926414f8e3f29320a7c323bc49f893d0c694f7e44d8232a7af22b470093d71bf620c46ff87d91bea0eb4990c40326424d2a424c84913214f76474841ca7af4f5c6fa497392f625ca9ebd3d727ba31129ecc62d27b14f761d688ad1c024f6e20193b6a7b3103c96f53b78c464eda9ebc3bd1be14f5631693d3881e1af29bad375111d4f463f687eb0ce94f3e2b887eb0f0921de2b68876a79b264c44792e0a79718ac3f7841310494f260968516a78f15b430b858aa78b15b42c553c38882161a9e0c3fb08414efe0e291d6a77b03840b753bb8ada161a9dcc93f12794ede2e8936b0c694ed60df81dea767083411353b1844e4ebe463887c8e73081c0de873904654eb697781de817b074423585c4817702ec00a80bca757223c4c988e908414ea62cb8634a7431d74412539d8f261e7c9ccc7550eb219d29c8c7950f4219d28d5c1950ace46aa9bec7df0ff94cf699e88ad1c014dee30f92d5126a264c44792d2a6f317940fe51c18c4647029bac9931269470631a89351326223c4c891c0a613188c98453718432048c11e51c78b9a159c8e3536da5aa4dae20f9369927a24fc4775367926a4d564c98990a69f1f6496a8935132626449a1534d8fb24d2e31187b30806205299ed33d1bfe1e746f85347926a4b525ccc247173218da9a1c6230f66103440a534185ee19d299ec787260237d299dc5d10c694c9640a93219322264c474841ea63310143129309907247344c28595130e24dc31a53018f66100c8e652e788ce127a8ecc9871309475e31283fd042608ca8eac93725a9474e0758085233d24664be8918a39f159c2e4857f26124b528e6c6230fb220e440a91c9930a261c4ca51c78afe077c8e1c917130e21f28e0c2330b4a20528dec88f132624d431a51ab8afe24644be8887044d469e3fe863523434c044c24ff18ada1e7c37f8674973314c45cc4fef8bde1ff24bac7870ff923f649f889291b30ef42f281cb03fa062c0d58df9106237ec96a9303044d231e4c38884915b20ac6fe48a388024b8444dc41f111e21264c988e890731f643fe4805840e4b8439cc2270e0b223c380c99311051af60e592de8d77189c98c42e98c3217642c54271808a09c2147c61708821622137c08d114625fc42640db8d7a1aec2e2400d84ca1af4382400b801e472400591bd04b63fbc7f891c70e02003417d82fd06160c248e191d52342099c37e831d01a2036c1f281e7022246ac020817d0e72) (ReplayFast.packedGroup 6 0x259c43a465792fe195a464c97f119124be4bf896090bf25fc42f477b92da1dea32bc9430cad24b64a486569257251432b45f1926217c2494c92d0be1249e49785f0924b24a42f84923925617c22d3c9270b4d240e49285a6907f248c2d344ab920612aa009c83f0025505e3f28213282d523e0e282338c4a08caa40c5d10c67187c31953c38bae185c9e15467839608fa40cc62310314b6631292d88b0f18642c3454f8c4e153a9e7c5e328cd4bd629f92f4a73f010c9cf478184be1e0297ec62925f90a2e131828a8513098c1444451885a114222bc42d08ad1e162b88784831315cc0c4428584c60a12143c263050d0a0e13182828533099414c46418c4e19022c7c56d0b1d16262b685888b1b15b42c644b9886212e2229c42d08a5115621684548a2f18a428b446f885e11ba17cc26705f1146631485188a2b18a428a451b8c52146a28ec6290a392096315882486d309a41b4436b84d20daa1b3c26906cd090e3168242847b18b411e52df8c5a4b7a11fc62d047d090631682408f7b1ef49e7431d84ce0c72971c62d25c550be2f094138dc21f52122c62d04894e8611885ed0a1137f62338541093d37e60df89918ba218c630f81e127e218c2425c84b128118d628f85490a7e520473b45878ada1e942c3458b810e17642b68a7914fa1e7431a93711cb21e8c0d5858b0b1a17cc9998449071a0fd41ed835f13221f542e1930d03fa02b404e8df904a926463708e7e920320443ec88350ffa1b843c387d48c6b39f430f80870bb215b43ce8e811cea173c9b88635126a24e44c9897d1322240472c87a30356162c9e3858d0be617e42fd8e7708664ccc296838d07ea0f6c9d085c30f7207fc74180771bea12146c5845d1bf94e863ea86c10912120c03b845d03fe39e40e58d8b1bea4e8474153718f3a26161de83f6922f18b49b84087a91a021a479c8931d05223e44789932825021e73d82e91cfa021c62e886f832a1af630f83b3285d021e0438e7e8afb515473440879cfa1e747408e7b010e172430f85e10c6a24dc4c3898514f229f437086bd0afa062c72c83bd10563a0c3ec87fd0f0e1f542e185b50b761eb40ff93d7015a02a404e83f9081209549878e69043604c4017835f031115f637085c90c3e178431a894111e621bc49b8987122e24d44c989910ace29e453e857f0afa1e1c2198e59077a1f5441585c30b7616fc3d68e83093a125c9eb8df500ee02b4054809d0a3e15241fc8d8b17664c3c73b8885822603ac0a946bd810e1e747408e7b0bc21af40c58e59077a07f40e58d8b10ff4d3ca0f46bd8f3a3a0473d85c90c3e18d449b8987110a24d44c98991276639a435e941e810f39ec1748e75010e17942ee8c5d10fe39f2043ce7b010e52364198e7ea677081c4494909931a24fc48440879cea39f404382e910ff02240ca861f267624e44be887f0766076a043c0871cfd522e1038226810f1e741fa8087283f20ac74140879cfa0ba43ce8e7518ba172c740861f0c6a2504479886f127225f44808937130e261449a899313221f64a0f88390f0e1af4a4783ad0c3e18b40e5821b048e2ecc299808727ce1b0415e87d502ae1eb4089881507f2091235ec7d90c3e4d3c3d98d8b102a18b435e541f8f3a3a043ec8e7d1cea172c30f8635128223cc437893912fa240449a89931322522c3c38e59077a5234a0f948fa69e362aa0fc61f1cea29e4174862d0396091c10d8bb30a66021c9f386c10faa1eb43dd881507f20914089941f026a055c14c82b3253246fc02580b6a7cf172c243848908b6168422e8435102639e473b873b0a764f9aa46c3bd0fb2187c842934f0f66362c40a86bd87f21af2a45c79d1d021f6473e85cb234f187c8d354898c3e4ceaa43c123024e00baa42c74f27954cf60e5933ca907187c31a5481a5fe39e29d8d3b103b551fe4c389850ff951f61be83c0a8f718940de8232a8f306549d9547798ca065474f54758a4e318a3cec8270f39236613188d8a8e3062c9e2479da84e0ba41d794710f3a20c4754479da84e51c43ce93e3106239b2a39c18b03f951c6a1382e9075e51c26fccdf9261d51c6a13882f0f3a39bca308eaca8df25f4480546d930e062c44293b2a8c30ffc3f294610b2a4c92a35d1bd083551a64a093b3111b23cc44654678396091c05681faa8cb081c96952f58ea24bd2a31c9930c46264440a54618c3e1f9431a8df11269232e4bd88caa8bf187c99d945d926a516e4c9899128ab1f94311840928a951663f29457841a102c8e0d1c10b2e165497654558f662052a1dd43b17655146123943d839618b40958177047a0254050821709414f2631684670a824f223d3c5db0f4d4bd631692f4a7f3040401752f582724bd29eec5670af937f66fe8e789cbb397443f51c7832a471a9e6c401279a4f728dec8c711d5318e22e84868f3b20c43ce493d921621923cec93d040e0ba4a28879d237a318c1da81bd25c2223c4c9887b11064fe42e385cd287a3a729fcd3f903be3a74a29c18b173317645cc51bd8f3a46f42e8882f18c9380620094488f3b1e744178ea48f3b46f42e4879d0bca20bc7318e011d3d1e763ce879b1cbd46f649e9451040e18948de92d8a8a324f410386251cfa514462e933b28a624d2a28c93d1cfa081c2f2945128a7264c447944ea8a3220c49a92d51cf650f62b6879b2879)))) (q (q (ReplayFast.packedGroup 6 0x91474183f927ad4c4e9dd93c5035a1152964c6e705c217643ea85bf0f72127441a844727362e62899c1bf18b9264e48a81df03b631742e8948112724fbc2a9946f00ee176400586170a9614f473a8e7908ba39643d193c7277610cc22684830d824e6c17048f38faa10cc36084828aa731741d693b483b701dc2ec800b03164c3c72c86170f460eec2c68e7f0dc6155c0ed4379899a17ac3ff41df98ba0de473e85d103bd0de64798cf883bf31740df800b1cfe1b8c48a931318ba520449a890b126e24144c9893927de01dc0ef83ad05c2154c73a934906f211d423b92c886f30eb4a4089350c3e176472c87a327761f542c686190f5a1ee41bc9132a923176417087d526921ee49dd86191069264e03b85d90016062c72c87a30776163473f86e305c2264c9a45313922a01dc0058c5d274239d42e98cf9235a317403b81bf26253fc67f880f2a627002c48a8cf90c5e094c62e948112724fbca3789350c2e4c3c2ec81df075a39643d193bb08664c4a899ce831d0224849eb838f22654c4e9d08e75292a120c36086170bb2524498993bb02021e8c3cf949785160b82a4ac45b08ba39e40969493895a145aa48c44d089e187c9d08e750bb2120c360931301c2259c17085e9051624843d193f58f5a1f529d0c44124114c3e2ec818b261e4f1291cd1c327b9245667c8915235b39f4479c24b1b1620c4416820711e63a0248ac91519f2317473d81950b9a247ea40893927de338248accf918ba39ec2e68077247239dc48a891f0c6639f42acc5591cfd247e73b8c5d1cf606542e6800b126e24e436693ef27ba15fc8d684350f0e39d42f086e7093a16fc3ea81bf075a50a248accf918ba06542e6800b27424f7448a891f0d9a4c5444689370c6639f41258d8b040e06f41188225022603840b953a1886610d49048e74a47348e42a88e7ea6ff1eb49d98e690f663a0c9e5873b0a0e17b41135239a472523473e523980ee33e462e8e7b032a17342b3800b0c3e18bca408253126a24dc49c86cd27de4f7421992091cea11d49bf80e1020205744b3820d1cd206fca14892107361ecc741841325c606c491c537f80ee18bc1299313825605ca904c6e7093546b60058e59077646b417086e70d2211428d6c27d04f64e3a7f8c01310b5154e2ec899283b74d24170400b99f2021c2ec800b1766076c2a9851f0d7639f4299943b0a5639d42208e7f1cf21b846fbc467092d154e0ed82e918ba002c5d9808319f2021c8d68e7f0aa639d405d8df71cee0434075919e9bef174c30b854d0a7639f473c948108ba24e4a378485086637da2a9cbb30106154c7f851ad83b60ba462e800b1766020c67c80870d7646dc73e80bb262650ea0edc00b291a0962005c2e918ba482473a808926fe002c9048e7519f2021c35d8e7d274214b473b86171bee002c67c80870d7639f49048e752742149c73c852d1cee12b41748c5d01124ccc22791ad03b64f869f89488a35b02e4033806b0a2d076e8d681db055e46c20edc5d92366076c3e5818b278d4e860058cf9010e1aec73e82e918ba482473a9387811235ba005cc5d241239d4174808900164dfe28f8e7f0ab23fc673e8d6f876637e2005c00b1cfe31749048e75284e3a0441588331d0639f412987d92912149c29689351cf239dc9aa812d095a146439d8ff0801739fc62e92091cea0ba4005816102ce35ba6fbc5d9261e4eea6b7cc5d0ba60ba40448cf9284e3a0404385d9105620cc7418e7d0fb2520449a893712724d548ec946f27de4dfc2438485086635bc73b8df7057a076c0c5930f0b1935be30b84f51ade4eea9bfc45b0b4211744098e790e76146a005c08900154d6e024804d0b114cde03585c4a65711349dd5313a7864c3e3d18e58a4134824983c5571cfd4c160c5858ca5f701542c65209a84e3a0462e8e7f106620ac3708e7d1d0652243ec8935126e4d548ec8ff10e761dd488fc70b0ffd3fc63d988129bef522449b91d9126a187c7409209223e1ffc261892504461af26b7c7870e161fea4c9c49f093637f422d8433088239e473b84a50a461334283870b0e761dd2480c7f71201261e3c98ff0930318849d0497f8c3e4fd24bec61f27c11ce6312873892f7187c6b749718d0e4e1a4b6c265266d25ae316930e92d3159c98349678c3e4c124b0c30726fd078e1a381e292b318a46fb43f18c3e0fc2138c68b04e102f631680bc92a319e44a8471584ba1c52277c68309dd255615693129293097c9ad494584b64caa49fc5db25f508d6312823486bb09841ae429184ba0a42175c25f05d50b9e12f82e685db097c176443b885210ea21ec429087910fe214843e84eb096c13a45098c4214222bfc5670afd15ee2b3857a8c6f187c31b48158c462052118c625046108de3128236902f188c40b48138c46204a40dc62310351436310850c8a0f1884283450b8c42142a139c25b04e509b612d826c924f24fc493486d927e21b2445c93f1115004e4bd801290e725ec439485192f62142495c981125520ee4c0883a928726044b848f7930223da44cc981113124ce4c08958920f25ac483486b92d621aa3bdc97d0ef5240e4be89029247261c4914905930e241245cc987117124964c9892491bb264c46e48e791ce25a2498c8e712a923fe47388fe922724cc48948639266218a429c93310a5236e4b388da90eb) (q (ReplayFast.packedGroup 6 0x1152a70c51f001e2ecc29985310a5639d473b8e7908ce537e25694dd8ea21452a01c5072806204aa6dd35b05c1507e480941ea74315249d054d3a966002c3c386e3077620cc73e8633126a4d54a6988331cfa52ac3ea83f90b8608faa6cc53f2961535e419882b1cfa4d3c74154d5a8de1212a69c5b10afa08fa983c5e10b82170c24e93070fa953463cd93baa99f18fc12c54cd82260912a65c4d1120e2222a64c6e70dbe1152a63c7e91cd1531603380b4a9871f6440954c1a5c600baa5fc04d008e13d2a5ec4af0ce952ee2f58812a97317bc40a54b7a62a4d54a02d40525a552cea4694b28e8b12cc3a28514a96b086c12247a9881a1ea49a154b3801e0962a38c78728e1144637f8511097152b608994aca963119c28b54ad8afa0912a52c7ad0f725292a55c7d510561eb4a52d3d71d054c1e3c39306a94712c42794df998ba0eb46fc549d88ba1422a4ac6c51256253aa48c04d08a515f620a840f0afa3a0a9e4c6950e614c1e219857aa51f12bc307400f801e39fa3d4c99b11fa08da007c833001d12d60978518801f003c28f800b1cfa1ea473b852d0a4639d473c80af096a04bc0bb44b5801e39f43d48e770a5a39d428f800b015e39fc372849b0a4639e412993c9025a12d40b98053021d1ea673f8e7d001e147c62e93071cea149c73c84ad292233e4a4a80770f523a04395861b09ee056c9bf47a9895a174453c8a7d251e520c0c58195126a39ec72c9315293a145c28c85ad08da1d143d493c6a93b044c0968d8b293706f41038230a92b17440bb8113025a362c0de92eea923003c73e93071cea149c73c84ad1cfe147c129812d26ff1d4428c5307801639fc73e800f0a3e317405786e5093610cc2208e7b0ba24b5449b86cd29564f72977d483040e24d498a8230a51f17449478113025a362c0de820703ba4bbc118491b815e246a947c5190e761d3474187d9290624d449c935527de204c2d281dca11f4d9ca41491b8bc21b9c6fe48ad832a39ec30b930e8ab31b3449b94828aa710d49ee84cd120e246a23bd3dd0d9a05c649b8632801f05c42ac800e8103073c017407d8fb22052007cc5d1cfa17440b8800f001629e453e8477290224e49f7807d00ee025c051816303ba06ec0de8d8b122e22b411e407d98ba06fc73e8477211e39ec67c8c5d0ba205c4a40893927de154c49b91d9118e24d4485800f001607749478d8b26fe01f498380810f461e6c1fb40818bb2020474086192776015c22a882f0dbe5242a26c60b0a39020673a8e77276639a410d80810dc615143ea8e790b86117425294a30479020610d87f70ab604b41208413106901f673b85d902e2003c005829b18ba29ec53b8e590f4616349838e752692020403e922704da225c116822701ca0824464537fa6fe1e1c3cd8e81277b50dc3fe537f8c2e17649dd84e1025605ba947ccf918ba520449a93150ba2003c1038231277a259a847cc5d037e002c62e85d102e2520449c93ef0aa624dc3668cf90afe1e1c9ee8433131239d421a8e770a7a39e422e8567118e24d448593150c3e003c490908f1b1639e422e937ea11f081c84780e112cd423e4c0811302dd26262f086e7123f526c24e458381be00ba23bce7d031631742e88171001633e4a408195127239ec72c946f0bb24c3c1dd87a30c2e163473f84330dc6155c2a28e75269239e4170845d00ee121222fc9890ff905c6a46845f18ba39f42e8948112724fbc6708c5d1cfa003ca52891f1cf6117c67c9481127251bc49a93150ba2187c1d6800b00ee075c0b88d8b0b06186423b8e588b07003c73e8c5d0ba2117ca52891f1cf648c467c81d7290224d498a807702e2362c49c946f126e231c2ec908f0c3e0eb40058e590f46527473a84770b064a3423f8475251e248437194b088ef17643d1949d1cea423c9dd843308ee248424187ad09131b043ea44779cea1e8c2ec8477292a4a3c36f931288bf002c0078c5d294a07640c591b7015e39d4051891f1cf639f42e8829b0bb218cc49c946f261e185c72c87a30b1a10cc9a48455090a1224922867708be0f8445089310d89247e73e944d295a31742e8891ea89b52b473e856718ba174430f94a5001e002c03b81d70c6624d449b9315118e1b349ee8433241239d423a847f12424a3c3718cf902e2362ca5887b3289952c641a93b31cd2104c1cd928682e3081c4b3823101c2044c0b854af895a1452a56cc5d2957065467c54a98bda1422a52c00f2949529e0e78188a94b002c0ef9280a947044c28454a187f2091291cc195285210d491c549f908a24b2a4cc69108a946b62eb93c4a2670f0c1fa4993919221c248ac0590d3e0a2a0edc4a50a0d003e00789932932003c0b681db122a317431785d1290224e4a3793ef22661764005818b261e396430b87a30b1a10cc8d68e7526921224964c6c105c146b62ab92c8801f33e48d681db18ba1744a40893927de003c899d13303b9003e62e8915290224e4a3785d12932076c2ec800b03164c3c72c85f70c2e1e8c2c68433293a39d49a48485071a116c22e800f1cf2058428b549d815e1b9c24f949b8b7e1f52a4cc00b03bf0eec72c41db83be076c4c9c63f1cf9076e48a81df03b6059403b85d90016317431785d12902094c49c93ef0aa6264c73f86e30aae0b8472c87a304fa4c4c3ea85fb0c32170c3d687b91d02) (ReplayFast.packedGroup 6 0x48862e182449d031abc34786749cff101c1098935262a523a73ec8d711aa23f44cb94049cf3084c2058e778fca470273ac051051539a614982d69b171a5467cc6f90ce9338608d8ce10a1508c608d82309767020c6b7475791fe22823a9c7570ea619d253ec69708a929ee103823294f311bc2e24a77838a505a005d48d00151e5e385843309f1162e4419315121607b6a59823083bf1a6c2284087838a08c2005ce7f105e07b473f800b010e176c73e8e810b161e5c73a85cf19f2077ca418935262a4d5453d81fd12cf06ac1fb47a5a606520a3cbc58b03da39fc00580870bb61b9405881df03f24c2c2e085c3093a16143ea4725839a02da2c3c11b244107b673f80871cfa002c53c8a7d1cd21e9c30c8cf90f3a4e840d481eb03da161c73a87250f2e1e942c2828b12ce14cc2968bb31cee1cac6c54967a74233e473e85871cea173ca418937118e062c4b394ad1ced259e00580871cd21e9c9d081a90e4a1e9414585850f2e39f467c85871cea173ca41893526aa242c0f681eb03161e7430c8e7f0ada29e453e872b110a39e422e8d8b04aa29dc31684f901c2041c4b380cf041a531a6c5c55105c213c436994bc8e4b39f467c85871cea173ca418937118e002c04393a10352062c73486191cfe176c9dd87252592147c29985270a5a2ecc73c8e77048e12b46c584f7040e4f4a964c00b010e176c7348619277633e42c393a103da07ac0d4879d259211549a494978d220b82964ce7f1cd2002c04393a10352161c2ed8619277610cc67c879d1cfa39d42e79483127251bc0f681eb0f4e113414592c9292e1b04241845d1cf21d9c3b994aea92f002c0438e690f4e4e840d485db0c324eec226828b19f207b40f582e10f394b2673e8e750b9e116c96484828e4b1cac39284548b0f002c9d081ed03d6021c0d48e6919f21e743d38e7f0bb6161c3729496a74339a45cc80869d0703340834e69a7423a0253dc00b0376170c0e58a7b1b163a0c103823307f2101c734874f283f1fbc41253fd886603ac9fe84cea74339f49d08e750b9e520c49b91d9126a4d54485858b1cfe002c04385db0ada29e453e83bf0dc620ac74187d914f625d43ea94ab0b761eeca5283f91b1651541238e691766086c2998245022604e473c845d0a1229dc2528e770c2e4eec307844d262129ee00581cb14f54e862c5800b016239fc3728e7d010e176c1df93a119f2538473b94e7031652b4463888b126e263431b941f2987147c2df849ea95b002ca45822d1b1603ac1238bb2a8ff119c28a53bd918e47649de544f8bd61342a13c0ab05c14f9e9dc8636a6ff026c0e694e6a6e31294492535d8f6e1e1298dc05308a539ee2e181fc88e711740ed40879cfe39f42398087105e3a0272cc5c90a5a10d423b4087831639ec2e480870ab315642bf40878016179473d87871cb20ef467c80870dc64b543ea89370b86231c3668e7b031617242bf8787001629e453e8cf91cb2021c9d981a1034e1b8c73487d5295652941fc8d8b04364bce122887f826204d40174473a84e11cc73f887f1cf9317629d84ad26fd21fe73d8e810016179443f8d8b039607f467c83bf010d29ee6fa8d8a88e739fc417847294ef002c0e584a30c1652b428448858a764bca239c4731d011bbe32b931a8afb1bbc49244739cfa317473a8e7f289e2ecc2998e7b25aa25045df893928de24dc366893526aa17240058a7914fa4dc42c5829b0dc633e412a81cb29ce01dc04d80a710563a0c23994c30afa39dc442896a88e718b429992d5127251bc49a93550c3e1f649f387d9086e10e400581cb0bca14cc96a8941177e24d49aa89370b92159c30f8a7b14f229dc53e84730afa25ac089815301c651fc3c387d50f5a248440981c703861a94464935ca987002c2f2857b090a1e1c22d85a108ba1f5473c87b90a7612b428a8e830e76530a2c5c58b00154dc69b8800aa89f39ec96a8935262a002c1238cf91b1621fca278e8092b31d444ac54f7852601d22c5c58b19f153d69ba8632a9e70efca78c0ab03f14dc61df937119f153be1028244a89f081ca2754ed8b5a17040ff54eb8f6601f2a74c6df0ce9539e2f283bf03fd539634f938ea9c3178c2e081cb093e155c12a54a58f7252942068e82a83f002c2f1941ea9af170c100493b921e24eaa69c1cb040152ce2d18508a877148c0ed54318866127262ece7d1cf633e462e8086a61f09ec01753078a9612640b9844501f600ba62ec00b016217241df86e7290624dc3668c5d031615fc9ee8787086626226fcc4070426523a670c5ed04613176983930c915b01a416c400b9cfe20cca13800a8c6b4fc4a40400b80163a02007c94d125e1d02005cc5d001e2ecc73e8e7f0ba25384a40893927de18d473a808519c231740078bb319f239f473a80851bf2534c73d85d91cfe002c371948112822efca5988ad261e39dca1d8e590bee03ac2ae87a302a61f543b581130b7e147231acc5d19f2003c5d98e7d1cfe5384a408937120a231c31a94d7286118d6a698e7b0bb239fc67c8e7d2966003c5d98c5d031622b473b943b1cb203ac3d1863508661632a6bcc5d1cfa520449b94d31cf64f0c3c391d9118e33e462e88ad2779534ea138cf918ba065473e85d11d0239fca709481126e231c36693b30afe39a472c94d30436535c6c554d3a9ae534c6c554e380a6))) (q (ReplayFast.packedGroup 6 0x41ea0c3cfc9113222f444b933f030e41b47fc88371fc60db49b28fe6830f061c8258837206a0db49b290389f93096c138826d07c2010433f86891f91061e82e81870c8a1bc41e283e1227622641b688bd26ca4542aa2cfdf224e43e483686850de240c41f0836520b9161617d8585113222f4aa2900a800718a431680bf000604ec136813d2599417606482ea9eef570480595c112ca0bec01b826d112e4cfc9bb83250632449c87c95bf22321bc4342803704da22844af889f10a6225c99f86290c4e0bac0038719097620dc889837506da417488b81d9011e022c238813d1eee157489055c192ca0bec01b826d113222f444b93772b82551419295c32b8e0d4c31486270c5a04f40a28255204e033419d83350276427c83b805d14b9571e313862d06a6571609e82552111570e01b826d113222f444b933f06a618a4313862d027a051412a9027213641ec066813b106e01b4840907706da0e5c842554585f60d4c313862d2a89570617d86270c5a0c641a99545827a0954801506d8c5218b4066906c9f931a147e4501f8c52189c80f855ca31f1bd41754f778c52189c29885250a5e3dda836c15b232d407e09e8352a03719fc352954507c1405635286c6a003053c1a94fc9a0da463a2c2c26d07c21a2480f867f20361a2c80a803700823f242c29000ab7f56fc8948337067643543bb9030ab7f1bd43c082eb2062001c19a95bd94ba4352adcc06514b9252e1ae8011129545ee315862d1c2635cc2028e1ca0db3fe4836919b22f616162c2957e8523019414855a58d5e18a431586f90ec21d7a52ec6ab052125964b28a5d2b6d259652e86270c5a56e452e90052b4a075485482fb215a56f409e86f106a622fc45d8851267e0bac00180070192022c4b2902aab7b29748028325218d56ee20b90b8ab73095483a55b78c4e18b41299074ab4b297418c9004a03b0194353829092cb056c7eb492f8c5218b4355874112ca24bc45388bb05220d4c02e8065027a04ec8154a5d8626297280cc20704492976adb831f2b4a09dc140827f04c618042fe86270b7a18b42f985ab06420dcc1c3838504a6095480e8189278a02b404a816102da115c06f901909ee405401784c514b956dead286270b7a18b42d5837b070a56caadac3bd04a556ce0ff8252ab6324d4ad655af8dc2127aad6c5c90c6556aea168636ab531ecc2e493d6ab4f189c316825491571b1c49888aaa32f019c09d50efa32e0cdc8775357a6ae0d3aad2c31f2005568e37a82fb0c52189c2de862d0b56565c062813d0282052c1758255204e3f4c4588067265a04ec00b95a120ea0dec1c2827703fa02caad0c03d04d9567e1b282eaab3b189c316813d04aa427a8a6d59d229a445c15990b4ab3b567489182b72159567615782bd2185566e3429593265f4cbc38c55998d4a5652acbc0c52b19565633f95452b2700f49655591a692115402682e0ab1f123c9a4558d8dea562e1a99357a6ae0baa9b1c06526c556261a9938101e54d8e353835326c60a42321c6430c961c62ac3c0c505d556162ef824d0a9d560e22e85270a111dfe3bf8366aabb011c0ad955ca9a31be439747498bb21864a68446d8e9211b428a55818c2e12b429d8727089a13c2abfc4910d22013422b491f8bc2247aabec5cf0a4e18caabdc18101aa00baabcc5cf0c6555de2a28774aaeb26644cd890f2772141c2c986328dbf1b7c3ea55738faa07fcab8c04d0d22124422a4315862a0144087556f80520074087556d80961a64143556b977e2502ab4c5c929e905660758158aacf1a74142556590fa558e463822c82e3231c0b85561819e5524083555f80a655760668108aab7044c0dd823ca7ff24dc48288c727fd556602a858eaaaf015402c8588aaab505ca415553a676368aaa8d3bb278a015c0d752eb881a4baca32554f8aae1b9424f554d852a1afaaa5c51b0a3217043058244851f175c1475549809e014c2c45487aa72521c250d539048609040e884a082530494094802eaa8f028c04b802e8c6b18d4a1455458d8e550e49888a0a7a70714103840d27a608caaa0c90502e154fe10d8240aa7b16c42e0849caa771ecc9eb5539842e073c11f55378eae10eaa53c217294d54d649b9488aa67143c2af5531808e0422a97c5232a5b1294285408183a20202a95c0eb23b91ace0ca85cd040e1acaa94c12b048550263109408a38f06fc8e3552781d608a2a92c7df0ffd548e996885aa8f71c4c3ff53ad80aa4d9e34e828a8d6706f49d6947a892720649b386328917124c24585c48d631acc35885c4aa431d7c1a04c9d8b9217342e58c9caa3f1ecca31d4630c654fce9f992ceaa3b10d49ee5357a6ae22f2a8dc4012a3325f420f55178de21a04991c71926460baaa8ac20d0451544e99f82eaaa234fbca14550f91263ab2a31d4631269543644588e4aa17231c8ea41b98c361cac27841b3837200640d95509832a25faa83d31528c9541609c92f8aa0724ec28655018bc21b8424b54ff837e25faa7ec8c7276553ee2a88172a9f3224c75154e1a6fa476444854c7802e02d2a5ec9251105154e2e58552a967065420687388e031c04a2a54af82721472a56c32d10494c7e37e931ea9574c0ca4454a58a622ecaa46d2d5282f52dc49a54058862183a3a6c74d0a294f4e9ba92d4a5d74bac40c53a1a9ea37e2964d3151bf1) (q (ReplayFast.packedGroup 6 0x1ae414c4fe7853641d414e82b320ee42fc84b4fdfa232451415d8fea9faf3f9c7eb90ad056a3f7a7ebc2bb055e3f5a7f3d117216a0ac47f350e38bfe17f43a38708a1bf451415790b8a1b7105c84450d5877a3f32403c80704e9433e12a816703fd407e80f907ca197199c14b802e857342b47ef82b92245431e35a829880070fa400189658c5618b441b85858b0a25946e2400387d218ac3168417000542968529117215a0a7c86a50a5a18e429415790daa18f0a9414e90b492c31a0c4b04003800616e42dd85bd0be616ac86390b906260c841bd8387070a0c7c88c910122d245148b893c520220af415d868122ca3fac4b0957f22b1431e001829b22320acc14e82b122ca437c7f590bf8d6a42c60348298a11b1bc41755055857e3f5a821c03d04e9407e83b82a521093fe684b82bd21093f8e37687189f9b189c316825282f701040bd4fc99f923f3485282b321d53f36154829d21853f268569123054643527bbc05f011939de06b8e76827f04fc5b9c05f011527e64fc940b16e529de3d98a769cef18a4316832b05ae05848cb4e3d8c4e18b41dc82529aeb569c8444b89852a0b62497c5cf1e7920de201862b0c5a0fec2008db4900f548c07843198c56189c4038834830f173caaa400380060bec315862d07d20fbc18c827706260c8441b818722f60ff41ff8d84830f11540c39118909f05840ff418788aa44048b48187018a1bc4ac544558c5618b420b431988aa0c6400190ad109e42e419d832f2196568c854484f863242b4313862d109e106485a95b520e9213e1f483ef06321154856800301c220dc42790a9064e568c86595a506720b64852836d073a42c2427c2fb0c5a0c6c178832b0666431c85290cb0dda24bc2c2c40d081236a222ac0030632213c81580c107d20bec315862d215a115480f8001000a00cc01d8fd720aa16141c48375069e433c85888bf11761de4465885f06ba047420395ba909f0fbc1f4800301c218042fe826304ee0c4c1b9837b070e0e1406f88370c5618b45c4884f19923394679821307fa39da5c4c62b0c4e18b46bf8e4f27d6385a427c5f30b564f1441b862b0c5a213c6c18d851ae635f41ff95a8909f20dc2de86010312213c1fe917a909f081c41b944912f6108480f8841238251643ec8e1a908318ac2de85ab175a316453a940b03fd20de31586270c5a38a46ba8e2b1c4a384c67387818fbe515a22ac45506320fa400182fb0c4e18b481590ad1fae030480f8585069e22f4420907504a609540b680ad015642fc70f8e250a5a03ca2c2c62b0c4e18b420b90b9083241d485a81f504a5115618c800305f601dc2c280c1027e115442788531082230c079878106a642b23c0c4bb0006189c2de862d0be616ac13f828106420dec1c3838503fe4f14129938f2136132c84645858632189c2de862d0b5640ac1bd838503fe094c813445580ee0c641f783e90006038431586270c5a017c09f808b03aa094c0b7907504ee2dcc5cf8b8917562e9c5d68b9d040e0ff43ef91c08633000c07082fb04d600f4ad0889f10a611543c08319064e1c2c41b904320610c663c0845505f6000cad08899117a09ac07083271c7a0c642c24e3d80ee568444f885310ba225c99f9377007a18a431385bd0c5a16ac87c8fcd1f923f8c0628f7720fa094c12a81d503fe0ee40b28093224214b42908e3c8f03115417d80032b42227c429889710be4ddc01e83e90f023fe4894903521aa410c1959030a087189c316805f027e022c0ea825320f940d60308a5c9ff33fe419891189ff318ac19990310182017c09f811d081a10044b2c4071e0d1e0622a82fb000656840a5878088ab0bec00195a1113222f4314862d1ff2259422a80bf06a604f48cb901e92cb1e04313862d027a09547e944558006038413589650e160bec1938ff905e2115280fc6270c5a04f40a08255204d1156ad0889f10ba00f431486270c5a1154079813d028209548cb902688ab099cad08899117a17cc2d584bb0992132c80f9173085a55c40269185206a11c422984550d364f14a0a835300ce05048215035ab3256548c586a7065a439a80fc4cb0976407c2388495091e45dcacc959522fe1a9c19690e29ff3000c01e82fb2b42227c42e89651ff2225c9bb86290b7216ec31385bd0b563f7c87c90351eee12ec26484cb2242446c247855d02da41f27bbc6270c5a3ddc0795035800e03048188333065656f48944ff985f6568444b933f0de2561a4b2c837224e000c41b8965018a0becad0889f10ba00f42dc85bb0c4e16f431685ab1fbe3f2407984bb20fa094c12a80a1015a05b489084c714fa446a7f1c37d06ea445c1c791129f93189c3168f77827a095483e4965a24e0c6c87c483785f6000cad08899117a189c31683190b0a1e0409e825521351e0644c88bd05f60d4a2c2c2fb063620da18cc2fb0006568444c88bd04d60fbc070862b0c4e18b417183272b460d4c09e814d2b3a095484987651069061e313862d2b89000e17d89651eee161419283191f92225c9bb933f030e3f340018ff9221645a4836904b0eee1e048774fcda1f256fc88c400385f60c947e48899117a22844af8897267e0c6441b86f105d6032405f868506a61c6409e84bb0212005402380031f9920de313862d106d061e7e48899117a189c3169545030e20de1a9813d04aa) (ReplayFast.packedGroup 6 0x18042ff862d07ce13b41fc89fd139628dca248a828633210405c819907d6189c31585ab0b7645843ea8389063a0e1c16c82e100d2011c41a87710b721e843d193a3092e02d409e83191f9a0a6c0018737021e1bf405f84ed20fa427cac6907a89db16ac42080b90b761f541c4831d1f9a0e1c71e40b9877602e222ac25d12a90ae64ab835c8173210400185b90b5629ac1de82b90fa225944178455008e01a405c80b3053205a432c86630d72125c3ba84ed0e6d115615c83bd0fa22594535837b00060ba42dc85ab1f9a41f44278e3d212e3f4c1a587710656424c24f817709022e8215cc3bd08aa0ef4535837b10820ae402380690166059c7f342b98fa23fd415c4a6b94d61f441bd8fc894d70ef43e8837b06fa3f34adb905120ee425c33f80410d4e448a4b2c62b0c4e18b462a8e4b1b02394c41bc5d12aa911567e6907c863316ec2d58763063106664208199106e25940ea831d070a0e240d58455217235d46c48e8d027a42240b3815d1fd640f401b8a6a9c7b38f483a4e8d8cee1a2c34486852302466c02993a29c7b41f417e907a9b13437c88c49658c4e18b41298964946b1a4c028828692cb20dc315862d21b50c7631385bd0c5a16ac86781fc83332594315862d082e0c741bf836d06fa0dec00186270c5a42e4832912f22e201040be868904ea227443a90891c7a094c1fa81d50f3a066218ec37b1082115485c911906160bf48b4831d2201213e83a909b061641f2420c8411ff228d47ef884f20620c24186902b20960e1c7eb484f9fbe362451a8ff91082189c2de862d0b563a347ff910b1fae400c20c9127061e42b41c2884f1f99400e88b830d22a13f5e2dd862b0c4e16ac7eb4fff8b7618ac31385ab22320c2418690b922d20e1c7ebc80b106a1db43ea4e8d9d1a189c2de862d0b563f5a7efcd89146a3fe442086270b7a18b42d58fff201e402c20c90131d1a3f5e1c28253109f213c12a4d89946a3fe442090272006421483e841905fe4224197907a946b3fe44208d89146a409c80190891fae0cd480f4fd7a10a0cbc19d833520f6427c83b86f52b0e22c499695a120ea0e441b990809cef0d94ad04a359b123fe44208e77207a40c47eb90ef2072000c313862d04a628d488d90c320553f5e81890390006411c8b282bd05d139de00186270b7a18b42d58e772232094c12a816108aa07fc1f583851fae0ba48b082e09cef189c3168e7702c2095273bc0030c4e16f431685ab1cee094c0ff8385201139de2dc85bb0c4e16f431685ab202256cc7f5814b00063f7c17483851cee0b5c88083392b2e45b2804cfd705d20cd416b4d899ff2000c6c490091f9a0fe42dd862b0c4e18b42d583eb04aa442c41a87d50dc61dcc36c8767146a0ba489081611fad40267fc9085083241f26c4c62b0c5a36246cb83fd1ce5362620283ff1b113fe686a837b200641d47fc830920f940163bc835c9d1b3a34802902b215a0bfc19790a8a00b0c241819031065e43e2746cfff2016401417e832f20112ede159830905d1210642090d5176d29ae889827294c7429485f8fd6946b000c2de85ab070a44ec0ff48418b7616ac8948841229a28ce1c387d49083044c5db8e8d2252189c316825303aa095409e91650c0217f42dd85bd0b5645cc1ed83dd07d6037c3ea8787071207fc0c4884114c629ac98c8a351466502a535ca6d14d6502a531ca6714c6502a420c62b14e221028b9c0030b7616ac1fa88090fa945962dd85ab0faa0e1c170911b8c4e18b488d8254a2c318ac31391598dc620d2894cbb71d1a044c8779129000644ec22a83db228b1f241c6513b8d2644ea894c6270c5a44a2877c62b0c4e18b4ad381730ee643bc41a431986321f5289dc2d300960a1a85fc2cd217d44a60f58252a2471b14aa182729d1b3a34809900f0832402a746ce8d22460fac4b251239d1a442c08985bb0c56189c2d588350faa1dcc37187670db2448600186270c5a095412983f502e607ac0508287071a0f7c1a1510b8c0217fc31385bd0c5a16ac1bb8387071206243e48965229a0f9c12a825304ce04f40ea81ff01560bd420188409d1b000c313862d2232569c8858e8d070e1f2486f90b906120ba4170911b8156094a885d1190282569c00186270c5a202c129916903aa0c3488d8fdf1fd6442cad080372227017c889889ea23745a4313862d04a617f42f9816d0156458427b879d099233f2746c6290bfa16ec31586270be616ac41a87d50ee61db43b3916109ee45a48b6830d09921404746511390a6022a885c6270b7a18b42d583eb04a607fc1c28965217142862008cca9ff318ac316837b06fa0db41bf907520a24204850803d0d1209d40be8779112e22041ae83c307f6436a5dbd07d20062edc1d680030c5618b41bd837d06da0dfc83a90512102428401e83090d1209d40be8779112e227c440885d06ba216445193e31b2d2ede0898bb702ea41f409e9003000618ac3169085083242247fc90ef87d6105a7fcc62b0c4e0fd441a83dd0ed61dcc83d909f1ff243ae17f9596a1870abc1744bb7a00641f40018141176e0c2418682ff20ea426c83d837b210a1064844905587ba22ba5dbc0030c56189c3168b8b177a2dd45db8207080a51648e08bb10fb20fac5dd4e8589963a12821c68920853fd682a8ff50562430a82ac2b320a9439e178802ea16b))))) (q (q (q (ReplayFast.packedGroup 6 0x56de22e9579126a242ca1d55b591d6109210ec1a1043956ce177833cab4f07142008236a7d7178c0d493eaab4b503c9e255a391d6231ca1b559d92f6107aacdd43f25a9565e3c385d4ab2b0a9c81a558d868e3162ac5c823250d4be608992f892b304bc4ac558783164ecaab7c12502ed41d683a940caad301b414c5549809e06c28b2c5bf0b5e1b948b255458e2651fca08d4110ffd524e29e9492aa870bec1fa553da9565452a91cf7d0a4e3e7a83ac5c120e954862a5844109e55406033802ea9ef10848c2d1bd04512fde075843512d12fc678791851e2d0d7e6028bf1086a2fda10ec21d06bd53a61f482e8a9ab00bc07c812502dd532e05381a703f152c6270931aa933195c4b754979ca20d1c755547f81de08a2a2bc55109e94cd699a8718889b11342c747998f321e124b1c2ff2b11190633f82748a9b184c2a6864083c7078c4b18ba8a89f0d743238274a8630d2c210542d983209dc60b541981d208a29f9c0af02f14fae224935b2a92555c02d53e387d234129d5d3ab04654216444888d120e263c84244738a4211ca04cc4410bae060c04c8498a75b110424d50978fbe425c3fe53a38a72190235dc5550d754d8ea6a8938895f12bc17b8708a673130c3ff530b8e2603b4a27947aa5fb5044114458b823612942c58228a5b7116ca18523581d6532ca93517f894a45fa8e0cfad0f4e3bc28d5c69708a11c1e38384b8a337149497f5197a622183a8c5d31525b1134e48484d2a2ff14942844665a2fe134a2eac5d50cc9060e2178182a30b10d4794413788ce04da8c0c923112145fe21987871f9145ee3728774a2ef1f643ef8f06a2e707149ef5171894a024a8b6c347084945a61538422a23b229499c835c9153211445445418a8244728b2c0af093d1666252890b124a16640ed516181b60a62331c6590cc5420613290809c7b19c433684311c79454628e876b0a2d4536034833ca25f02c416f5129a6aa2062893c48f091a0b84891c05929c94486229845126920134a4b4929920624a21c0c38100aa0a221ecc25f04c20f6288dc0552195446637e82f8a22f1234a4c51138d320a22331c6630e5d442e3898eac8efb1df43fa51018fbe1f6470e50f9a46a07648dc50ef8d36014c9c750df837a08c286dc7df0fb23cd232ec65d0cd61cba86ad5751031433e2918632a1971a6414550c38d3a0a2225ac5450ea212d23e9c62908ce1f4a28dc2ef067d04de828851b026e00ba85cc69f1ce922b645682e0a15b46849be50a98bda4b42390c7210ce922b645680b4a0cb1c4c07684d08a7f14fc83250a5837e4fca84fc60f0dfe1d7425c509b88060fec6da5097a83210824b1c1e306960ba2495c92b12c542261a58424a10b513c3ff50818cd2099c3379520a0fb0be432d828a81ff10bc2b785c481f303e407f802e86bf0d7c83dc1c9031141de2d485b703f939ee2d78e7aa05740ac14c4075839a01d2235c46b29ed41d624f84990d224e3a836c067008e02da049c5671245024650a8a19005d00060488001012541963a8947ea0a304cc97e504b881e54fa823c541296140f62a186410b5a16c428b860b0479406e159901aa0730c3cacd503185524d8a3d4c1c50f5140ae13290ca9fd70bfcac3477b8ad61dea255c42b09550c563158fea81a3034418a427184b609c2277c03f09dd11de2e4847687a317541e8438b87164eb280fc3610f79404e1ac83d705c60dcc19350118fb210148e0500fa75608d23e9c56d0fa5402e293845d0a0d144698a86250fbe475c109859d1249036630780d90a214026058893ea007086c31687e90c36183a7ffc21b04793fe612381cb0402245ca054ff5894a560a7f5c56f085e17943dc85c49fcf170c3ea4fdf825e14727ebca8716913f4e05586e89f9b15442794a8796321c4c5434fc98baa18449dd4e8d886210bc2a1812f0a2d39a62a589569c7b1fd43074df78aae255a6c4c42d085e178c24e4d75aa7a4c2a5d0c40b102a2dce2d28232960715440dc4a6b8bc610b421786e525b5298e28f8955037225964b285230a5a2c0a4b2cb110a4e2c020dcc42d086206e24abc42d085e02b42f1849892ab10b42179500909f50b4ad648418bb216223a5d5690465180613b82e08bfb2b8421a8ae88be714fc6fb43d18c2216221e7c3d10bde0f3a2dec6d729d116ee2e691aa8b5744ec3ea40878236021a276c0b10dce0b8218ed4170c6d0c662f793f683330fe4a9d417b828a2dca05cc0530d2e4e8a04bc0971cd1009e3a587470ce9000e0cc83eb01722104001862b0c4e20d40bd80271fae1db41c38389229a0c741748fcd12ae38f2013c17b03320fac313862b106a02e442080030bfe17f42dd85f30b560c643ea8a350ee61d9c36c86e10d9e13b4174884f1f9a0c741ba804f03561e1422b84f12ade043c01380d10b731c2433a44ed8172298a18cc17b01722104001838707121f248a6831d05d23f34427417b908202e40cc83eb0b5616ec8b087d507120c747e6838707860b84836831912aa0f7483e907521364144813907b0d0a05ea18cc19907d6458405c86270c5616ac2dd87d5070e0b6417080691082011c1328389063a3f342de860106ee06243d087a3106a16e43b893a3092e02d418c80fb005e13b44abc3dd12ab421483e8419211113b642080b90332189c2d585bb0faa0e2418e83770006) (q (ReplayFast.packedGroup 6 0x520c5f6c93526aa4d325d2cc052d02301c3ec8b7f18021ecc990840327ae0eb41d785cf174a530c5f65689876210925e3d37d03160d643c3838c97230eec13b85bd05b12dfe4188c05105a301c5e38b9126762dfab42c7d92ced5a0e9478674ac6f0e141934bd38492177cb419636978f20b46038831180a1f645e38bd32cee2ebc5b34bc7978e20c4602567d8fca59da5e3c3fb178e301ca75899d11e259f2b41d57b047d2f1e4168bc6acfb2f1c1fd93a92cb20eb45b3882d180e29dca758b91132a072c12488c726f2561c5bf4bc787f63004b3f8b67178e59f4b4293a9075e2e94a618bed0b9e520cb418934ad0f0b8c19354c38bca1b9c0588c031056301ca75930113361e1c9dc84fb298618dab42c8e92d074d54a2a8c072d0320ac601567f8ba225f4b2c567d98020eb49d488ef2772520c2e883bd16cd59ee1df84faacf30ef49bc54b991d225f44bd93550b2a52e2b3bc3b1264148869108824aceb211445a5673918e51fa96bc5b70b524b5ab38c40f04894d8e2e7845d26c54d46291863326e224d26f9c23f1be6091238ad3510e290ae63228651057209d22dcc56f0ae2180c30285b8acdf577c412566d8d22115a82ec6f120b959ae2468450a71315e49c480728a6b140429a544f91624cb4465944eacd31cb427a4071907a1e3a006c00d053201c42e25667860a2512b32c01f002e02dab31c0ef033959860be819aacbf1a240208272acbb005c1788286acb719fc139565987624ea2b2bc4050e714ed61d893b4a7f7174c9fd56558bc6060c017809d0931058e0e582011ff2058c10b823c83db242c98a820703d940f62a1903c824f073412381270479594e05685e30c2e1104147854b27d612640d1818301f6528a392c1fd0e4a07e251ac31f14694e560be85790ef2066c9ca8790abd3066caf4843e92e315e43bc8970821700a400e810aa30312948c05651840e4dea80cd019118e24dc31b564f8a6203b4b26d63d2c9755ac0aa564592ea1752b21d6432c89573623095ccaaf708040fe8067009255ea144c04b0d260a22b24c5730ada06da0b8c0eb02e25452b23c52b0c6d565e2cb85a3090d506e2ed941aa1274244849860e9ef314ac7bc450b92164d54285507d918e476483e55939106260c83ed3b326fa062cacb436990821eaa00cc37306260f7c00c8369004a41f2954c2b32b254a8e95192a905524a62b22d23f24820af49235643ac860acc1579282ac8749c415b9268ac83036c53c563f8f660ea2b1ec5310c6d4dc63109370927b24f4a19563b830206bab1cc56d0ae21eaaaedc5332bb552ee095824502e64b8c0e880f88a17143428585a1297540f6096903d049617dc2fd85170b8208f228cc7510a314cae295932b2c3558de0e582490485006600c801707be0c4c17c866b06d158d60198679099658ce23f843aac63100c424934cac5f10040e2962d840e4eaab15c8f1275158a61de9425a84a085c7fc5627832a1ce211ac4050469577e36e86d527a108d69aa931504695476a8e840b07fa3d62a8ecefd080a3c8a995c90b262a577a235c79f0bb24caa04fc09f08d5426e200909aa07b092c81e457b8b9215ea8b2c55722c94e5e2e5951ca0db056c83649f9807e4e5a4fbc9f713f1252e130894aaac315b4ab052398b9a48e24c3c98727853de62998f78a15b42b4a4156258f364f0ab11c0770dce12725d0c21326aa4c543f28ba0ac430714b024ce1823614aca54863707f224d4412931512161cec670561f8db21f5211ac235046e17bc2cf54a98a5618dca5489349eeb173c2e48f7488d311a424b49818a56046c2e783f108ba24d4a7a890b1301507e208941e96e74c549aa8817103217bc5b9561d875a1f52b0dc9350c6d11369b3844d051558663ec87feac2f1e1c41c56158ae615c41b356138eba1462b08c9872c05583ea4c878caa3717441d8951aac1b0bd406f560b80ee2622ae5d5cb1e8158262de82e0abff020caff5607a7725222b02c7b325d924062f08900ac0717649e35601825205ca9f3d3e713354fd63c393f4abff0ecc0f0492d8f121e2c49654a992164c5408d8237046a168ca5455fd837a08daaeec3b92bb957ee86383448db702c40ff46d18db61b42afcc8c506a557de05782e0abeb37e45e846d18da219d2a02c56f280944a68948934abe732cc2938ca29e772f742958f3aabdf57bc7a055f18a66149c5f055ef8a662f9aaf6c09d26191466097853d095a1462af5d1a10ffd57a643a88faabcf15cc2b8836a80eb0a4c03a55e5868e2ef2af1c34b069a0ba2aeec0b12619537e03b81fea32f14eca6f446d8ada18a4256853b08da465a6ffc44f0b112216256853e8e3f18a4256853b08da2214393871f1bfd18c629980850c613386aee8ce0abc323dc4a74ce18a563382aefc11b19c257762d1850cabb702140ab55819ef60a3c7d05197ab02465a6ffc675262237fa0f6c4a5023607b23a6c4ad0a761d32a00c61b28014d8e29393632af9532e1dc94caa9af081ca4745af8b5e535aaecc1c9034207ea2bfc1950afd575e0ca948a821f0ce416f40cf819e043aaeac4071dfd574e4818938aba3179c48155cfa78a163c2eb9348ab9b118ca4f55cb8a4e3d52ae4c697271d571e01b868504e5571699295a3ab46107aae1c0f902dd57061879272ab7f25ec21055bd8d3e115aaddc3330ee9) (ReplayFast.packedGroup 6 0xbec025936724ca5bbcb76913b24be4ccc141925b06e60e1492b92290ef2010c2bc938b27124e7c23c84bb24ba05a4b7948fb86160c1492a480f8976043238ec17d200919ae047800100be04f474192168caf0bec34e8e752dde5bb2277c579271613ba2d6d37708a913f62658579194913a617d96f32dea0da42c7869909d24e6c0188059009613f417f922924b646bc0a585ad24ca15e443b8b668b5b1a641c3880d2ace1cd439b829b0cd61eac3718575235a497a27ed6f506d2163c274804b00b200c4b79869905f647b48cf84fd23ee0e1c40695670e6a1cdc14d866b0f561b8c2ba91ad23e113f6b7a83690b1e13a4025919f00b247b417d96f30d324e6c8ee91e30f0e15e427e85ad16ce0d2c0a791ef0ee23d722d6c7872ab2203c1fb458f8b1e478c17e91e08b1f0c2417f923c89d30becb798699050e0a6c86583692dea4d9c9cd83730cae47dc8f391e30ef213f49a494e508e215d427487350dca47c433d93610d9513f68fb837323ce1de4130869905f64e6c8ee91ed008615e4343938b273e01cc993847123ee47b434391dd0af210a417d86eb0df21bec8fa871d07a216342c785ad101e1cd427e851523de14bc290852d17f513f62ae876f09fa47c497286a512551c7617d8b67069614bc8f7871d0ee21cd238ec71d1eb9195eb7982fb21960dcc34c939b26ce0a1c1b482ff24ca48a492b88fb0df2498c32b85750af25bc247dd22905f6432c34c873713f2496c9a484e929c9195e1b482ff06e6495cb79869905f64e6c9149265101605f43bc826100761a6417d87350e6e1bac47d934924b610a4343938b273e03bc263819d24ba21c43b786570d4a497a47dc29b08e21b9492f867b0d4a4d843634369adea5bcc17d925523ca0c0c91f8699273648ac01d8369101e1cd439b86f924ea578493b88fb26924ccc02c94e508e21b9414d90cb0aea49c41b9867b0d4a499c363877926c34d844a748fb85f60c0c91f8699273648ac01d880f0e6a1cdcaf0927724da15e4b7b8b6701d203b49cf88fb10ea3b5c1b9819d02fa499ab7bc303247e0bec34c939b10ed578633583872ace4d9c3d5829b00b2012c371857524da46c493891ad8cfa11fc21e8581abc21b2a1b4d1e5060648fc34c82fb0b0220341b4866b0e6d160617d8699273648ac2c090cb06e6499cb7b938f235a4d22b7bd277245649b42c796f68b0349dcaac805924da15e45b380e901da35221b4d39b070e4d9c3d583690b02555ab7bc5790d0e4e2c5b380ed273d5bd617d810cade70becb77810d2dd94d9e1c39366ade3539492d56efadde0c341839254addf498417f9272addb47948f9830123c55bae05596dcadd30d34a2555bf883e23b49f793b4ab5721fc4b552ed8f460eec8ac47d3840e56fa3a2d3330b19119e37084670be61f4c3a2844727d92dce2028b728b3b083407495aa8b3716742cd92ec8b3f265444887e50b3e475ab73c68b087a1d5e3ab82708543493491f82a12361556602c9558adcb096412a81cb29691ace20083b10d655b8e042852902a55846316856d0fde185c30784b10bb21ee49e58dff2c221adcb70c0810b894eae10993aaadbb1794b6e56df88ba14a42865065894a4192b6ec3bf0401434e88a91110722434ab6dc401080e3c0ab25c0e90696592ab6cc19527b95b5e2029448a25344a4a44490992121ffa332c889111a241c4c787ff100617ac33256d586b25b4e13b838cada351fc2f7947aad9f1a442c656cd83165b2222fc9190bde117ab65c441092d5b263d19602ad57044cb5556c78b1a5b160c5822cad871b9cb5156c18f7213eab5fc5292939466e075919aad7b06ecb5554bd8c46159c10694790fca52f2b5dc1950ba251a431956b9a82a4f12b5bc6190c1d5ad61039010ad67220c4639355126e20542ca9482ad631c2cb0c56af8bca0ef40ff4fff8396091c7ff56ad83965aae20794b4ac531794b1456a9814e07fab53c7a328355a961b5838cac97592c31b563b884a055c1d694de8b17081c07585250b15120e2f584832a4315e43fe486d815607fa305c12b2095111643688ee8303165ca414099888a182c2fd854b051e5484b2981812c7603ec04c9414888b182c2fd854b088a040427940a5888a029424c56a38bc2127ab50c4e12abd2f4e0e58bd2ac6719f4b19493d894a24f4284569f8c2e1104278569d882a04e441286090c1a14742e08244a2b345643ea569b83920684b3c5699862a2bfab4ad36b2911361e2af93c30ac130c69e68403084623a4477935527724d34b4a8c311b1e4b544188d909863100c21188e926aa4d34b4a93cd1b0e23bc9dc87a7106230c4a448d90ad2f062c2ea56959b2a4f346834fef9fde08a2b49c26904ce0f9ab48ce2706922f9ab47c3fb1b614cde0e69336ad1b1bc4acf9666ad175a2c91f4807861e1a14403529d860e4a72b45d25506064792b40c26504ce0d0284fc62b103e427a9efc405040e1f6499285a527bd169e44685a6ac0b5194074888ea933086411e53a3838a081cb02533d848e4cf29aec67526221e541b0935c85970b2c86352e9806a19ec23f8579087a301eaf086c88b43242c9aa81db0b42204a602c5d127ad2f8e30993a296cf2d9c5f14c038fbe4ba25b3cc03105e2d9a600c3b1276d2e964be842096ff52643c74b67980a5a046038b7f18022e945b385d12987))) (q (ReplayFast.packedGroup 6 0x1b0a8d7c1ab2d9104de09b8d95235b072c12393d8826f17946838a8b1512081c200919f1d5e52dc970937b2aaa1ecc49a88951d42173c7328637133a06ac3d18e89043a5b2428f88190b1a3a4c39d84490a4604dc74c519f90563aaa865ce7104260ff453b8df926f63abc98a8ea111d224d49d494831cca0ebc2e787a305d21ee4b3d8e889cfb071473e963ea17320cc75550058f4617527bbcf770c5e07541294f778c5e07545458a890436002c6838df3291216c40dd85c3080624d4a84897f1d5e242c7328ea10316507c3d196110e761d7480f858d1d263a649cc8473088e3a22702c7b9283e1d3c7554d75a892341a67ac82d1b2d31360e5812b04793116424881697f720b468449779066341226ec4dd19e925362e98c449287099413182d8911f03ac103888f25b124ae9c6964091ff0ec48e34705840e522c382823291f74c0ca9346c9a8ca1b2444848f7a4a20adc91d48ab870e559a42ad3af03b9203e8e291bf053a46ea3c6c3b1037e1e0ea3c93af2851074e011802d03a603fa3bed2b505664aba364c8c72a4d06d602481b48d8717cc74c466b8ba2195e0df95fe88db185c2364581805200b4110940489bb065472f444d918e51e21b4c41b26d256b2160d3f127690ab634687610e6100e63be87f50f060e3200ac8fb002a0c0401c923e8223138488b407180a6137202cc69129c500e601c8015060249b40388015060e0c0417d869f00b24ccc9cd828b26ce0dcc8f2926924ee48ac93386810ef2044493782ad24e20b1c16042ad8d020a6c15691b1058a0b061c8924c855b1de424086cb129a253c440894303e31c743c683c31cad044602c82fb26660a6c270934929ca563c1b484710aea46c409e878f03b20004429897680e300e400a8307060223ec17d923f06f649b485c91e480730054183830111f60bec0388039247e0dec8f2919f24e100e600a830111f600e491f40c984be032402f88c8807301c400a830124e2044400a830706021c2cb7682fb0d264e6c01c868300a239d49b3837324d248ac93b926703b215e40be93950e2657a2088c071002a0c0408891b105f644ec938411191f60054180923e820f0f0c1b5407188660054183830111f60bec038847108fe11e4088923f00aa0e2c1c291e5236249bc0b4810d020e139400f8025016a06dc0f893ba82230054180922b002a0c0447d923f00e211e423f8683002a0c1c180870b0222195c93b91e5236249bc9c2816905360b14b79924d09761a9c9cf81f312a61b12088c01506020e1c93b837302210a169c5880f087d04462bc804300e211e423f8683002a0c1c180870b23ca46c4937926702d24e2cb7984bb087d01c600a8307060223ec17d8071247e4794028938526ce0e1493b8111245501c600a88fb00e200e414d8683060e0c0491f91b1058a0a1492686a711564c5a038c015060e0c0447d82fb055a1934353923f23ca493402882c3058a4d9c93491b100e249da156c29b0d060054183830111f60bec156923f23ca0a1402891b126ce49dc97486c92456253c1c288fe855b0a6c1568683002a4c5c160894f12a623dc429843b09760a6c00a830111f648fc9268369058a04f47bb91b085830a6c34186c8855b1a0c455428585f648fc8f2921900962fea088c0430d0601cc9c481f30c9a254c36140718d0600e4160858108761c4c3c693a70d95005608892590cd6496c341807111f648f438582fb06f6195c00a82cf05a246bcb77925f10aa5bb449590ca802b49941bd8283270a0a1400a80550096478c32c8693245246bc265925f0af2113415682992495113670293c31c110446335925b0d0601c423888fb247a0bec1d68111089a0a0c142805500961a4c91491af1aea497c16081d9188d24ae4a7922900a223fa088c8fb247a19ac92d868300e211c4226829b0e160becb7796ed00a24d9c9328e750d26497c365894f11ee01cc9148111235e02bc05896f3278606ca039c04300e511362268385008648a2335c8fb247a0bec34f805926660a2c62692590cd646bc162892b249519ae626866b24b1313647d923d00b20bec34f837b051519ae47d923d00b20bec34f9333053601c4238870b189a492c16396ef24be5bb4365939b12a648a4429803503b219aa626c8fb247a016417d869f051624ae1c8837324ad23fe47b8110889b0e141c3922924ca01cc1c392650af20dcc9c5925680e324ac8d788fb247a1c2c17d96ef24aa5bb40288071146a4ccc141925f24b60e141bd847f057e48a492c81f903b23132038c2fb11f648f438596ef2dda01449b392650d0224ac8d7829b00e24e6c1c286930d3e497c92d847f0b02044601c847f087a58cc2ba84bb036e0094088407185f623ec91e870b2dde5bb4028936724ca1a0449591af245200d442a925b269256f42758575089a0dcc1bd925724b205f43bc81d9033601c443c4855806a0a6c17d88fb247a1c2cb7796ed00a24d9c93286810af240140f988ff12a62154865925903b24e2c335925708fe0dcc92f919f8d2639d2865c29b05860b44925925f0d4e11fc3635005806a0bec47d923d0e165bbcb76805126ce49943408073273e11fc389925f0d260b44145925906e607649ca9256925723ec91e870b05f6012c89d925f0cf25bbcb76892b05360b1492586a70d8a25349bb8291242e2fee0ad8e829257) (q (ReplayFast.packedGroup 6 0x84c4e5918b1269272eabe91e30c6d171e2cf89df0b8e471c4e5882713dd272e3ef91c7078619c401683fb06d646f44e2820d2a32520c1d683af126a24dc4a089cd1392237446391d911e20f54a8a93b30ffa108417f818b0f0e5b4c4e551e393b6147c4aa89eaa37b27142e489e10b9e276c2c887df003a00b41068a9913ba0a3c0d793c29533148c9b8961a8b8f167c4ef842d153246f44f983ff138a4c243c394552a7626542e385c9118e27848e6d305276546f63ef83c30ce200b41b591bd126a24dc4a09355118e476447887ff0ffa51543c38aad077a28c41fd951527664ea4210830d03160ebc546838d04ee29d28dec7df085a4b548de8883111a4d544c787fd28aa1e1c59c919f155946f62f291bd2afa18b40e580ff0f5a1f7c21693b30c6e591c0c5851f23c60ffc8e651e39386255c58751cd83964c049928787075a16340fe824716cd46f62168a3114324c043c3919f14092a662cf8a9916aa27bca2a899b277246ee4ef957d161618dc28f852b14c6255c6074a99885a1d2454c882f16612a6696a893526aa51544178b5094c7277c293851f14c625545854a11885a2cc43a48b488b3f284454c459b87fe167c2cd89229653155c4aa4b23968a4dec59c4a9996462ca45168b11146251544cd883115312ca6591878d2cfa2c9e2168b390e922d52590c42d16412c8e59187df164e5a14b3f8b44964f07541e8967716712c8e3ef878d2cee28c2590cb410e922cb2588c42d003a00b4014802301221d245164ae584264dea54cd3b9111651e496a8a2094232a640df83b10f0620b45084a999532286410683b107f64ea447488eb11ba231c8ec8827166a1f7c601951526fa0f543ff835b018a0c1c55ec6f10d021e3ca89896e953310b42ec882d157a16343d18a98957b20b40c5967f076228849d991bd27512a66b3f8aa0942359fc51043d1885a007401683d11f9206be3d181ae93bf28444ef882d16512a063c3937c93bf28444ef91cc948b1fa48d849df9502277cb428ae494232a044ef8ae51646174454c8b291422530c5934a1195322ca454089df15ca2c8c2e88a1129125b5c49b8939148a231c9f78b11157a1fa48d8861916422c960ca93b496232a044ef842d28f246ea361c5d90d852a664158b249503284454c8a4516222ca45408b2315ca519444a899d269a47364188b2695332c445948ae508062a0459182490bbe072c3138831164e03fc3d6807d132a231c54c83bd142207f40c591cd27662af28e6ca81175e2c8a8e3c1cb06292c46540882d16452a062f28ae5142210c42b791c7148a18b40e5831501fe2ca43d68403239a2c842e492d52a7624d449b8b2726aa231c9a594550bde2af48018b1128fe0fb454051cd95ca100c2168749164e47343c3919f1531471e5728a11085a081c2008a9926f62c848e2c7a3233d46ee3a48b20a36318b410d9404a33f176c8dd428985a60a22861d45b110517fe30285ff0b8942e62e79474a03347f49028305241d3dde1148153040a5332757c3fd1e693aae0b5810c8e5359cc49b47218e521c82753c6950ce90a0e02a838505053a8633d847f00e507c63bc88cd270607c274cc6f11fd53a4e1c390c29d1324dc46395149ce3520c2ca807c9ccb072cb754e05826e36564178d049aeb092c3054d07805e21fca4c484990925152633c4031a11317660c824d16e931164188136977704e462e4a8b853e4afa544c57f2db22616343960e8e3f1f946224159a82a5b2209bd0b91d4e05646ca813718ce20dc757871f1c0a39c238fc1591b2a04dc63384071ae90566732813718ce056438f824b1d4e002c544813718ce056438f800b0762092c7539489128223c49d48e71130a3abc2098f7695130ec4b4a4985826e319c4b3c3b127b51c7e38f90b91d4d1c7e09b8c6700160ec40ac9489128223c49d4860b1ce11b0e3d1858c82b304dc63390b91d4e17445dd81bf1a0e522449b89390d9a4fbc33582e90776056475081952db215fc4a681dd08661e1cb058e8882b304dc63390b902b214de1d8800a82b31e8c09b8c671d4e2eec683948912724fbc33582e9077617440df86311d124f0c749810d01d609648f44137801604dc5dd815921723a9c96a894111e2467c75784032dd20ba449a9355269617aca2a8e71121614dc6ca81cb15162a2420794b5022604e474c8e652b060874744887f034e577229bcd0702b242e475391b125a9056685c8ea7026e2eec29b8e932c7a24dc46381592a4e341a0acc1591b2a081c68345379d42341c29b86c31ce114de0ac8d951d42259c7448d07040e42e4753828f034606a40c58617088204dc5dd8a8b15121c7c31b9019126a038498a91c50a6e021c74c471f826e2eec85c8ea715162a2428f852b2caa3aac74c821f0e3d23ee47d963c8d87259c744828f0882062ca3486c282b326140ac51c5a9465952361d0b91d4e04dc5dd89671d12176c31b852b0d863aaa8dfc0eb2c7a4c0c11641599d42002c1fb90b91d4e04dc5dd8d070396259c74481ab051e4c34aee8e9300ee578c298963d2ad605624b3c137177642e475383f11a0e42e47538137177614cc4b38e65026e2eec49b8905118e176cb6487a31d264ff42c651bb835616328d8c935262a4b840054137826e002a865cb73268d04de7328a8b151258a46ca90b91d4e04dc86546c38dc2) (ReplayFast.packedGroup 6 0x277c29581af13c256b449a9315138a271c103808684a326044ef81af14c609442e8852b0c6624e49f789350c4200740168029004606fc5548091141e28a42b3845d24be24843d98a30955306fc2e88aa9032a2c149fd83b115d12aa60df894d276a2b6a4c0c5d113be14ac216842f0bc225540d7863312724fbc5148981037e57fc0ee962314d1291e5a8934b15e526064aa8195166109464e589df035e09444aa8a4d0ba214ac3198935262a06f41188207145109462e8852b0c6624d498a801d005a06c43178251004602d452381bd046226041038a0e948f29044fa8a47010a2aa2531c093159a272c049895514c62ada4aac54912a9298e4d78a6315692aa60ca91a894c70fc449a9355105620bc56c934d15a927460498acc9397272c0498ab51396024c50489cb0126298c4e883b1037e06bca848ac094c7272c04989df1cd22adc2e7852714122ad43198935262a4d549708a3b238e2b649a68ad516062b324e6c5272125272e93489df1552272c4e68a31081a1ecc53187d928c6173c9334a63a91a2c424e5caa924d2277c53189cb040e2c9c9bd91bb88022bfa4e5c207081a5554a5b883726f6173c49a89cb1cd246ea531caa924d2277c103933b14c618dc49a931525b22bfa554d2691552295451f87b3080649bc7348a410b9e4f5c5288b03149949a6554882b24d22932937c9f5138e06bc0df83b12a12291a0d7c42d003a00b42ec8617277606bc420c617108149a64158a2913be20ac9348637126a4c549708af2a4af0bbc20887ef0ce200b41f49256a4d327342938af3040e2c2420093f71cd227aa554caa90c15499e50785d11cd22712554c9df048e2aa493387ef2362185c9348af2a4db0ec4a845269945249a449c93ef13d617445928b30a4cf2aa431784310ade400c41a52518ba20b02554d25f0aa210b412384310ade400c4ef8aa915fe28344ec8af70fb249a449b88c723b21ffc385945709e2038430b822d032a2ba2554d25f085a091c218856f2006277c554945724a21c2c9339269126e24e446391d927de49b4b0c87ff13e61b0ca1b526d93de2cd42e88b24a4d352244e55267945a2734518863724cb1f64af54aa9a4be091c218856f200603849318aa9145a5a14518526393de272c5f689f29553522449b88c7045a062c0ca86c315525b24b428b3495535a1455446c38d862ab292fc7b92909496e0ca9562a4b31fbc209821b0ce200b41f482ef24af0d9c1f35255831646fa8e4d1c90ffd494621684310c2e3f322c3c5250b0d493629589bca42f091c0e59216a497091c91ec1cb281948761fd94f6a43352aca3c4ae587f62b9290bc4152a5148161239528a3ef02149d851f18aa2040cb3451cd8a921cb4b4f4df78f464f0a361c42d031606543618b3894c7149c5878b2916a127362938a0f165228a2049ca6301262bfc6fb809313b2273457689df141a473456d85e1291224dc46391d923e2209c57b51f1885a4ecc9be818b032a1e1c2c68ae8a39b10b429391f12902176449b8a97118e1e8c8e64a639bee2734049842d15da27642e88409141a54ec5798af714c61d248f851f5926a433a8f8d6bb15d147a63b887308f8f179400e80230f8e1b8c37080b7040137de04989df139a37dc4d991e9147e072cb4c8aed0a5647b69f39454a3d32bb420394a89b1302c43738d88a3cf53d453d4df7939a277c0498df6a37710b45828749161539fe109820d13e937de6fb842d1cfe2bdc3a491bb262a4d548f38df9147d479e0e594552d3146ee57685272b622ba273fcaed1cfe2b847348adb0b9e149c8dd93a1147d46ee3ef91ba9cff2bb473f8aed0b9e37de56d8df715e539fe29187df1cfe28fc8ddc1cb2d321024a8f4e7f9cfe433a4e6c0930b351f16125854e8b3720cc57940938126166c2cfc831044320cc5a440938b36167c4e689df01260f0c0168029044220cc3e24e3d8fbe54549d987ff007603143fac0f310ae42323e2c7f70c4e0f0c2b78b190c2638f22c0c82b1639024e3ef82130c4212942c0809311224b622e3c82d237916063fb8627078619b4338882d10661fd459886110b01166e2cf89cd0b8e277c3e2859b14cf2d144158b3c8b371f9425282130c42166a3e2c5c7162e171c59e859f139a171c1fe83c313be00a401187c504aa04ec4dc811b243a20ac20b47c58aa206e45a08df9112a26749a6882b1689167e2e3859f078619c401683fb2376471c1b587c5167a2d143f291e7048e28844dc8aa1077a20bc5a0934d26024c844ca899d0f0e0ebc46388f114ce4ecca18818b2da62a0a8f3d1c70f8a2d1459e81cb14422a841de9379031620bc5a0934d29fa26523e2c7c523af20cc51447c5a38e09242f2862d039603fc8de883110662d243e2934d26f251b44ca51bd90662d428ddc9e31ccb20cc4f54e3d905a38f2591c2471cc927362e38a4912af20cc52645c793be171c4e68957164629444178a4c9647277c2e389cd12ae10b473c8b23062a06ec8eb9315126a4b548dd874910522cc2591c21307fa18bc2168b550e922c8a4abc957038a46f24abd1e712ae517452a51e7862a06ec8de91e3905629324abd57d0c6e591c520851f12ae269a8dec7df07fa084c8eb93ab11224c5446f91d9126a0f4c1ea87ff26fa4b5431b87790de20c04340852323171e3c9d28718939b171c2cf89df138e)))) (q (q (ReplayFast.packedGroup 6 0x2b644158acc84df277c076809304de16045668b29156e55f449a9355080653ac4178ad48b03024c55a426f810e03b409d81b913be148c25285870f6643543d985871022148c09e85a104de086c305840f0b0116862c385a10b9e117429186210c66518c49a89390bce242c7fa890302265af22d0d1ad13d62ca44ed426f8f6618842e881bf076218cca318991126a24e44a085e711a64fbc478892107524ed4211845d08c6565401a82a704dd161e291821b0c160fe440884030b0318bc21682470c6e28344ec8937127237cc36693ef0b62170c54b858115d21d2497687a314b616340c586bc8b0306fc2e881950afe50a472c86bd0f0e0eb456d84fb14b50946285961a837306e44b28b29163106e60498abb03722c7492f8b188373024c55d89df16322ca45808ae10b9e11743109579127246b44ee81bf0f66100cae8951e8277021c09d8b1901da04ec0dc89df149a024c5668af30a4618dc4a088f10f7218ac208941f0e7656dc58485e103a61784216842f0cce008c0568d89093a29a414c84010fa20ebc9599169239506e64ef8a4d03722d420f6c0ad261906e6291831c827703b404389df165204ec5218a410b9e433c49a93551056295451f934d105e294209dc9df010e03b45948621105604ec56d8ae115fe11742e781c5081a1ecc8678935262a24842f4948e8277021c0768b2912ca04ec58785cf0c6624d498a92e1146104ee04380ed1652259418e410b8b9e11cc48591f481db021c04989df0052008c0dc82510276161c3bd80ed10561cec4ef852b2656290c5288a550fb21682076c0ed14a22c6c2c58a2c81db03b43e385810a5652a431b893503da100450640ed93461f643d4866d0cbe290c51d89a1021628dc39b871301da476a4d1c52b0236290c51d8a51105629543ec85a10e76268451b9065120e262ca3d45a1894a55d42d08813126a165431949a185de0d0c1fc94eb13364ee4b23477b905e161a2fec941177e054a2c3c62f0abe008c014813b13be06e43178a4d163209542c344278c5e20d2128c0870ef609444ef81b90a5618bc216842f084e2b8457b874915d228342e480eb0c6624dc4a08905177e466c2fe8adb0bc22bcc370849d00ee054c089899f881e2106b72904a884f021c420877b13be06e4317801d0052109c084899f0abe2d4458c852b081e0fb44d080ed01d627f24d0c4032421267e4178427810e06e4420877b04a2277c295862f084e2d544d08b1b094a18dc49a893712824d5448288f1106a1ecc201934b10325ba43f087e30e7e29b420786e3133e4a24963855d14d609624cfd4950cfa19e426649818cfa5252420c77b04a2497c4138b488ef7024c1288ad5105e2742128c09304a22b343fb865f0cda0944397862f0abe277c0dc852b0ef64a44543925910691dee3bd862f04b11dee3fb82510c5e471c41a425193be024c0dc82510a5618dc49b89050ef62b84832800b07d22a5a3bdc7f713be024c0dc82510a56497c31b8935121624e49f78937120a4d54216842f108241943bd92630ba225540df83b1294a4fec0f08a75161e01dc37185e109392556295887797da18da3bdd25f13be14ac0e596ab1fea54b439d840f269a1dea420d34d16391dee3338023151a2c3c1778a6b05320cfa128cabb2c8e24dc463890523b2282421680eb2336549c11685ef03161ff43c3857910ee2b020dcc9b5137a277c4d981b9134e09444df89a52d6a20ac4e142518a4610b43a48b672b5a24d498a92e1134906e604989af13be497c4e189b30a4618dc49a893726aa231c9a689bf134a4d2c2f7947f07da26a2043c9cb010e06e44df882f137906e64e581b913be26cc4d382510802270c41589a5249a535c23bd3750c6d09466fa899b11fa51944d241b994c6272c4d984310ade400c0dc89a30ba210b4a41893927de06fc9da83b1031621045b39429134906e64df842d238e270c4d987b308064f5c4d685c9238a2d9a043c087139609440dc862f04a906e612889df0a561dec08d8955148211dc2e78a4d03722944319893526aa20ac52a934d147d25564ef877b023609444aa8a4c88ef277c3bd811b04a2272c317856108ee1f1e4158a5488ef28fc20184768ef7277c531877b0f8e1ee43f78ce08f8f1dec4ef94a9081a46ea3bdc023139600a4128813b204e10b490f85e5003a260418a80ff14aa29343bd89550f8e2904911847f234a02dc1df921b073211da4c0c2510376478c3bdc023139600a409d902313be188452a87b3149a2554520845d0b9e248449a83f088ef25544178a4114a2173ca9d425194c6272c4ef93d5238e10c42b790030a5618bc31b893512164d541288b5515ee4d2c2f58b4912aa2c2c207958302265b92128d1c70396086c1288a31155a11dc089967088ef072cb4c91c70a56592c1f48a8c84a3471c295862f0c6e24dc8ec893526aa18b42f281cb01fe1eb421687d9102a0fe4b728a4702262554128934b15d2185cb0b93ba84a314ac12844398d021c643c4939284a317242b387d90c6e24d49aa88130e7e1cf440a890b1272179431084272696267c56d845d2b062a5c49084a9077a0e7c0e181c704a211dc9b184378316537a128c43708722114a4f892d0ef5021e4ef852b04a206bc4f08087086215bc531900313de56b449a9355130227cc3ec934b13b1260692f89ea810f) (q (ReplayFast.packedGroup 6 0x40bc19c931d22190466238901b06724432088c9f321a20eb42da85a906c641640888fdb11b643dc1578a470faa0d8c82c804111b641e487b82af04d627cc86881111fb6291c883965b113e07cc44b867f056a07540348265075a096c301856f0ada15cc4e3910906161a6c02389e302ce00bc456902f09ba02fc23880fd023243bc21e9102823306540c78d1916ee536468981191406232234dc9c7064e1a6a523c56d059a38240ca8ce291b704447ed89f321a242fc1b190f7055e416402089f321a2441c33f965b113a228446d893121ee441c1db86c508321a9487f8337221927f630185b30c7e15748a88562856b0d8c82c804121ee0abc883965b112e27cc86881111fb601a4132826b04b6180c2b7856d0ae6295c7048a47138e442418582e91c1a0c9c07c804713c62e6c01780b7205e338c05f94d90322381c08c88c882230d8c82c89f321a209941d685710ade15b42db85a900ee0ad40ec81ff188e31c44fe910f2cbe15e444f910310a6291c35a869121ee014c33a8111200e052c184800118b611c43919120822343dc135910906160c9c62d40538ada014cb36811108e2053e882814f0001291e1d68a3b8b6a16a43ea49fd8b520d8c1d685b700ee07fc82c81d9056a311c02089f321a209ac4e391092b8e227c42989fd205e017c045814521ed27f603b82650c0a180c19c87090ae215bcb0443638ada15cc51b81b700ae0d8c881900704d6180c2fa910909f20c3c26583271cb50d8e2b681b303aa0eb42db85a90ae606dc02482011fb60ad402b91030d1628dc803803d04e6227c429885d06c600cc817856d05f643dc0a5808b0002001c23d80f3220a10d44fe469b938e442480386030bea2024b1c869b220613e42658e5a946f013cb2449c7901a271a4f9c9f3072243ec507c5710ae6277e1ed836a8aa715b42b9804913bd031e882856d01e203dc06080c70996154c81789fd82ca2d9a4f0c9e120f127ce1cb90fe93c7011c2b78573019a54024f0c56d0ae6277e0f581b093bb15b42b9954893b7418c0ec8fe893a3416c0ec8fdc86030c04184830d05fe4a82180c30123fe0bf4903430186020c2c8fc49cb86120c3486249c78d2a58e24dfc4c922f108d611a8934936b178c05892e6935f081c807452f9e8214bc5f349ad8dea40d49ac82ea8b1f163cb454807880a52e2318c03d100d05c6298817084e3174c318413f808a09c2019c033027d0f462e483d080eb026c03a49a9808a5b9a4d2c5cd2db1268e18492a88da31a2c36849a1860241724c8c317263d0ab637c82ac9317057cb50457f8b9a15fa039c68700e51c1e746808681bb0374383446b8c2e11aa2ccc6210b3125962e890a492af449c89040af815e553a368c045087d110e36885490eea13c42218026920f0b640fa82da915753846fc486d8a625932430c8610bda17aca08952690c303ac2689235120e17bc4c587fe903b081ca0c480f838a1c123e3c0471d051d16455874484e31a2ca9b8270828700f4264814301e51df6185830d23c10a8615087c70efa48ea3e3c2a7054a203a3e2c6171bfd1df6157924e8ef71a1c9c442b7856e1dec95182a505564a9215bc7c50efa0abc15b92b08f8b4a6494b82bd25351dee14e82a315151ca6316860f0b6e08fa361c27b071919b615e86c48ccf1d74b4e46158156539a2f4c4150eba04e4b4e881d2441179e3ae81cb082a04e4b4e82450b7e51322e3c5bf2d45089607381970449168613b83b905ad167e1dc886c8b0f1ca48674559803a008c05a8029021227645708a0d1366474c56d4463875a51ca1e8c1950ab109be0e592048443186452240ed8a56592a049c45d2ba5021e04980ed12ae021a076c26f010e20b404380ed25c222544ce859f269a46f2076d1d7010f021c533808715da021c510808701262924a328895133a4d345a0882f1679024e043809313be0074218856f005203b41378221158a26e41e889e3238e2d142018a2108c62d048018b1702121494075840f242220bc2af446388064d344ce8aa111e250c41f48a8287a3021c076822101262b1413781d504b20f44b428b4524be2cf21e8ca2103aa26e400e84310ade00b40148b21168215d40ca900303622c5c084952a844309bc04982210b8e092473291d707a20ec40df8833159a2cc4a14887b26aa4d342318b48827704ec2124581876239749da44638c2a2912110c26f0b8e024c1108833159908869ea8831044220ccb4289ea84df166c0438aec81db021c0768aed0126092c3058ab481db024c076826f1066182c566426f81da024c043846281db024c04380ed04de092c12389e314420ec40df85812d0a2c822c0d239160e2ca459e426f886215bc137824b048e2b1458b89e320065a145a0426f84de118e3058ac484df1774419854f163106e62ee87c48277544447640ed810e024c076813b105a2b1209dc08724be20b459e40ed810e024c5a28d7515b1021e4ef808701da04ec0dc852304de16042c384631652497c58785cf235a27cc51894810d860b02231c1b90b02086c4ef8523094a08bc09e862f0b421ee441393cb0fde495c39d91b11fae56dc30e86370aea24d449b890b120a4764a96943b099a134423180c1007e047443088f9087a1a1c4018a108b43161c2c091ad13e628c41d881bf0d8625fa2c3c58115e6497c57f45818126) (ReplayFast.packedGroup 6 0xa4481780b908ae11c40a740b98cc21a5c4f18326816700dc026800721fa0b2403480b90165053e33f82a30309023602282fb008205ac883867f04ea227c0f9889d10ea225c9bb8037000e43f42b8856d0ae615e49cf807316ce11c4046829b059243443538291205e053ca628047200e03ac0ce817d21f60db41b3414f800e43f401b82c902d609ac4839078811b12ec2b68b67017659940ea819f01d654c4803406d806e01244f04037a1ee3f6c01b804505f60ac40c78899117a01b4800910480db3f6c03681b502d6441a036cfdb006e0ac40c7889f10a6001c87e80c3205e01b4803814b011a0184868825b029d01b67ed82b1006e063c44f8853018640bc0bd815f056a441c0eb806d0ed254ca036d1071fb600dc158818f112e4ddc00390fd221a5654868806d0595075e02282fb03ad0ad61588037031e227c42980c3205e2284498889726ee19fc80a910d06721154868425b808a0bec80383392b3244320dac04504d605140da832682f705ec7ed41d78976138409f910282f743dc0bd81d683df1a343b786e883af00dc158818f114224c400390fd220a053c15884810d9506d62b6847108fe440c26f91aa831f011417d800721fa4b2c344867f221e1f3488340538d5e014a0bdc63f20f105162b6814482d7001c3e890fc82bb15e42658e8e823315b42b9837d03de06d2088c37f138d031e2d690d0817307d483c4045800e43f402287cb221d011687b80c706120c2c803910902320114344800721fa09cc44b889d11024e0c05c87f707ee0db41be90fb0222416205cc56d0172440c0ae836d06fa43ec82c87790af21e420aec56d0172440c51b90590af2202c77440c7800e43f4063814f8fa2441a063c68921ee04641f08899117a2284498895f113a4e0c0638137101644242b687170e36192c32884bb0d8e1e44238843522064c6ca4890071fb6052c1a940c78fee031a08cc2b3053a0ac488390d1217e3f6a088d1330e39031e00390fd0fa2441c15982e907760fda029c5710ade1a3467c40458ada011401e91030172401a003d07921ee0abc4f990d10ada001c02980690aa6011c0b390590082031c17d830b021a442425d84e701724414881868b04e6227c0f9843b08e211e405b82cd220d031e2a990590082059c4f990d1008e01a4157856d04da228449880c70222441c166957f05d202dc8818325092a04fc88484c52209044615786ca818f154c82c8041055e09b4450893112be27cc868826500d2011c0b389e308e202dc16691070cfe0d8c8818479220a031c4fe910909760ad2029c00721ee0abc2b68fdb0222014c8838119028b11c423f8481220652c48824119806e0abc136889f10a627cc868901b0186443419c902e822300dc2b682fb0616442405c80c722064414345847b04e6227c0f988530876030c25d902f02ba0432029cfdb006e0abc4f990d104ca15bc2b9826d113e07cc4298053018640bc03680cd005e013c82c811103b2053a088c56f0ae6099403680cd005e013c82c86b5018e4424342898b0672440c2dc843d0d1e15e488740c380be051404640539fb600dc157826d1142257c44f8853022227cc868856d08e2014c82c838913ba013c88781d52cda440c23d9105018e4424061910d067205ec81740c382d61a2437687190976042406689fc80a73f6c01b82af04da22844af889f10a627cc8688265075a15b42db85a9031607640ff805322061a2c23d9105018605148178339221a031c88486ed0e3210d43b98cb6818f0c942738eaa818711ec882816b0ade15b42b9808b16ce2d7402f8435205e2d94127810510fd001e87b82af13e643442b69007007a0c24136889f1132217442988bd0232063c7ed814b04b611c406191030d2259b422880570976416407981d9000e022a061c03d04da227c429885d113a4e0c43a81110d16030c0ec808b000e002407984350335030e23d8fc10aca4164063838906ea443c87d87790f1e11d423e843501e6001c061808b044e075c1ca85a684b7052c00083b1069d063e35a90f7200e0c24132826b0ae215bc2b682cd2afe0ba488183270d1a1c843748471092a04fc26391048233401c01e90f7055e0c24136889f10a607cc42e811113e6434413283ad04d6181c30286030bea441c0c7825b0aa6416408c9103092e13749cf813f221e11e41bb8809220a05b431f82550ac60c9c27c83f513fa08ec1f345638c7e181430185710ade16cc2da87710d2a158441a87530a3a08ec41244dd8976131c2659105221205b431f87710ac5125e8819107007a0c24136889f03e616cc2d48471092e406c09f8073221a12ec265910f0ed64424406869529a104664f990d100d219fc803803d055e0c2413688a11262257c13286070c0615bc2b9804d005e037c08c8363809a15b4a48845709761a5c88482b58c861b1212dd10721ee401c184803d04d615b47ed82e102962edc0458001064e001c238847f01e6440c25d91aa831f441c87b8111075a16d42d4818f1fb6076482c83890fa9063e0ea900713e6434413286070c0615bc2b6857300d2096c0c79103009a00bc06f8161298a2d9c247814d2209063e33f9007007a0abc184826d114224c44f990d10ada26a423c910502da2d9c0a0818e84b7154c82c867f007a0abc184826d114224c444f885d13e643440ca8859031f))) (q (ReplayFast.packedGroup 6 0x4cb445b86f505c601540029069057a1a94ad09053070e41c433d87791295001642888cb075a0d642b687c920e20e34022877920ce0d749a2957f075e0ec4002800908e2023c7e74055818a0bfc8c788b10706232c99683ad06b2097c01d817d0e3a0d741c883af0c8e19543268273002601743628055228a430202ac051070e464a028c051058e09dc13d936721e5014617490c704fe3a4c879403f808a00fc163837321a500fe0228051000e0314349825f028a0bec14380550b5216dc0ff8687007e10a42b68fdd222a416c0ec83730af23144888817d27165984039887100fe23220a2c04500a21a4c0a28321050e01542d485b703fe15b488a905b13a24cc20a2c051008a03842fa84330c0613e42b685b70b5205140ff905b222a44944e884fc828b0144022814501c258da0a2c6930b6e16a4143805503fe01b482d808b81c217d4219860309f215b42bc8c611d1e0764265914e80db03842fa84330c0613e42b68ff702ba3f3a022c0510866038434980070c0615b42fa82ff028a13e4045806d1fee132c02282871d1e01542bc8fce808b3fdc26580e12c6e0dcc7e780451fc101b6070800705fe15b42db85a90296057cb1b837303fe01b415d816920d615e40ec8c5082d30bfc01f80c509961fd2036d14f20c201b489540458af201120afc0e10bea10cc30184f90ada0a1c1748055057641840ae914e8117051400382ff00a200fc062869304ee057c0a5808b229e132c74c885701e5022e003869300a2051413b815f05fe15b42db85a90116062c2bc81d903fe3182045c0070d260b1c13b815f053600fc13185710ade05a435786750dd6022c9cd90568117052c17f80c500c23fac9ab88b110a20ec4045415f81c217d4219860309f20bfc2b68ff709963a3c2bc939b1f9d051600382ff00a20314131856d0b6e16a4029814505360b1c13b815f02d2062c2bc81ff0a6e31820b4c2c70536001c17f80c5070a41bc7e789ad20ad057e7f29153135a43620a2c26300a6001c17f8051028a053e1c2832120c23f3c15d82e8828b0bfc01f8429018a15b42db85a9031615e40ff8373064231841748145076a002a0a2c25f1fca44ac8a9807b02fa59d48c7411982824092088d33f21190146169913b08660384301856d0bea0e141b9832109f242fc028912b2272417c86b9111099615e41528e3080a342fc028857920c20e4482b4051800e0144022896120d5014626384cb230e453c24a8051018f0e44876405185a61a4c13185710ade1ad433a86e90e8e16e2022c68727164e7a003c56d000e429c028804522760a24abf831f06420e1c1c283732206401c884910f20b243ec036c68709dd011600390a700a2012c301856d0bea0114881806d200e031c887811102320dec1679059222615e488484f909963b5a088c007214e28ec063c5710ada1a741c388090f5502ce1bd87d480db441c02291030cfa001c853805100960c7c9b3910f01660e141b9806d20b243ec09e857900860a12059c007214e0144025831f26ce16d42d49385059e1f52036c007214e0144025831f26ce443c8838045220619f42b6838506e6416487d857900861de45b3938902d211e48824045800e429c028804b0d3e01b418f80451ce901b62b68007214e4d14028848f0d3e448c02586030bea13dc1908915008b0a1c1bd8373058a011487e4051800e429c03690fd06f6180c2b685f500a21a4c3e682d1221e4e1446c93730702401c190910309f2416488484cb0af23b5a028c007214e01b487e837b1fb643dc88382bf00a2401c0a580b305f60c848848679018e440c23f9635099607cc4ae89530c861b1a063c007214e180c2b685f522464d1427b85490a962f2a059d10700a2001c853806d21fa0dec7ed85b30b522454881849d08fe031c088911b221e02cc82c40c7a206401c87b86030bea442427c830d1d0902ce7ed8007214e01b487e837b122a440c23f90f7057e15b42bc8ea11c5a23d416180c680a343dc7ed82bf000e429c03690fd06f6014418f8145270a28dc1459367122a0b0c82c8677221e440c8688ea10d4e301a036cfdb000e429c2db85a9075a053c82c81ff03b202cc883815f02d6401c036814518dd05ae0598fdb000e429c1d6814f20b207642d485b703fe43dc2b685b3029605ac8919345093e15242a58b6a82d73f6c0af80b3220e001c85383ad029e41640ec85a90b6e07fc2d99103093a11fc637415f8166001c85380b9875a16a42da8a3281673f6c00390a7075a053c82c81d90b5216dc0ff90f70576098c30185710ade15b42fa8693016602e416386b518a219d40af8387221e15e48819123268a4ccc246872309ed057e8038007214e180c2fa88d926e60c8488184f92212132c627414f8ada15cc02a8385036d02e64f990d08167001c853869300a20c7c51a828b058e0dcc022c04521a1023625d912280db15b42d985a9093a127c2709122808b0e4487d40378d3a1f52003c00700da4162003c037221e001c3e590fc806f00dc046804502c241e2022c08d008a0bec020816b220e19fc13a889f03e600dc059910300e611e4882816d20f102ce01b80450c0e180c2b78573009a02e4868826500d203e42c1408d808a0bec020816b220e19fc13a808d220602cc86880b982d6441c35382a3006e01344508931112e4ddc022826b0ada) (q (ReplayFast.packedGroup 6 0xf417f80c52b42226445e88a11262225c99f817d04be1a240318e991fd6194c32588c900c205ac81d90871fd207d40b082ff299e45740c2c14d06a505ae19d90491f9605ac362904482d715b416a957f00a640fc2bc8a5e82d30a74031c06321b9023e01e82ff0ada023c15982b1053a43a47ec90d90f9a55fc87990e10ef21a242bc827510862272047c3cb079a0bfc06285652b421ddc44b88991f7e4cfc45e808f05d504860288011007a00141e283cb079a0bfc062856504ca05ac8a1916b1f860dfc8b7868904ea225c44c933f117a04844d082eb22ce014c0b4916282d701440088005066e05f401e83cb079a0bfc062825f0aca3f148a9837f233a1a2413a889711324cfc45e8335209a0bac32988c900ba0b2c8c8816985660bfc047c6f726de58ac2f84051802209ac00283c506b20bfc06285710ade0eb4157807f071a225c4508899267e24c445e918f00a2099484682eb0dd61914325808f066e465434a86750d6a1b148c8408f84ca45ac8b386b9011b15c42b78d8a80a3031417f918f072243c486e80510282018e19d902c80a30bfc1a9401180a2004403183912145018e0089053007601441d68359071a00141e290b705fe03142b683372192463c45888b510a221cc42e80631faa052c15d81d9000203ccb308471097610d40ef90ba80c700ec17f80c5231e22d442e907304ca1e1c1e290b71f7a0f2c1e682e301c2181c301856f0aca15b42b98069066a037c814802f0282216402680f3217612ec26584c1098e431449390bd101a26340b6880116ce0d7c2dd80a916d900460288063011a00141e2838702d205ac17f80c505c6097c070801100ba01a419b90631fd2276c01d817d057600cc426933f011e23220b5c14107860bfc062856d20de467401d877902d60bac45888b512e6217407984bb224645f4343817b8af21e3a0b5c6f1232a0c84457416980c6023400283c502d20ce419a916a82d30f1482683372075048681d833922d5023602883ad00c60e44046407580ea00ba046c2630b6a16a487880550f0e02340a790ec811b0bfc34080c5211a22dc4af86f10ada0232031c05105fe03142b686f5231e22c445b88b310e6257c031839120ae015401d812121da1a04046c9610e32023487041218642002c1d8880b03e259843c5813681730a0439d826305c616cc2da86bf0241018e39d8063050205a435a80b882d3098c1718121864216e2031c063018a0bfc8c788b511621bd41d682e305d24ccc15e82bb024244ec7f68387007e3ff2090c0c504be41a48ba803b02fa0e1c0b4919280c70b1c05c4051800a0f3417f80c504be014403181210dea463c45888b5116e257c1bd9061007605f41c3915502d60b1c13b914b00164c84039416b8ada05a48a39123266612ec190914f0d021c620b4c77908521a1c42289470d4625b2090c37b000a0f148a1833722a5023e32982ea80c7014400283c507960f341e1806320a501ce37a918f0d4a22dc473874080c742cc85b803b1f7a0a3417f80c50aca0cdc19a90c920521bd48c78141116a22dc42e886311ce21640398417045e0474090805d00c6140c16589272182235c352963f0e8101ce06282ff2192463c99f88bb116e239c45a886302821bd440890eb06aa1d0414d88a30d4625b408e4051800a0f141e182ff018a023c85190b320a642dc1bf90cd00e6432437a918f0d5622d445b886311ce41cc028832280e705f401d83c5216e3ef41e583cd05fe03142b28073116a217443183a3067640a40a08065023e2164079811d230229ea028c22f04760144814407380760bfc062825f211a3fac86286530c9605ac452816921821a343b086af067640a4032829111920a6c15388f50dd23f54238849100e642ea0b4c2a9203a05a20b5c03b018a097c41d806502d30cec814415f85524302047c005078a0f0c1bd826305fe03142da85a921b2450c1c3808f211a463c8a79153029f014c3ea408f818a22d445b886311ce420c04784171022208c8a986f50d561d02047c22f047640dc028c14100ca0472002c2ff018a0014047814f06f641841c3805122a9053e859905306fe0b9c86688b111961c72047c00505fe0314135803d029e05f40479060829f0ae4a2782ec811f0bfc062905306fe00f4838868904ea023c44b414586f63f92008c2650c0e180c2b785730d720ce414c80df261d001617f80c505c6097c07086070c0615bc2b98005011e225c03f8145007605f4008871d06ba19543288391071e0bb4458801300ba015413286b906720a6406f8337005e09ec85b4145800a0e441c79057066e418a047d33f05cd001600282ff018a41bc0be808f219201fc44b933f11020bb4328835c811f0bfc0628387233a014638e8011919a22cc1734005875a0bfc06282e301c2180c2b685f5231e22c499f932d11760014008805100fe414c1c39071008a0e44833905722464d14abf848d058e053c27b407f807a0abc136405191964cb417f80c504be00ec0be871d06ba0e441c786470caa09d4009805d00a20a6c8638055a1e60e1c8514051a6de014481490a3066a42da008c2ff018a463c99f88bb000a015445888cb265a1bd412f801120d2464c01d817d070e0d748608647055e4b2a02ac2bd06a100463bc871d06ba41a400882bd0d4a19eca4a4005818a0bfc8c788b11196) (ReplayFast.packedGroup 6 0x227c42f885d001604744518858824340a418483bb05d1023e1b6837f011e40a4819904f061209b444b888100161c741fd8107866240ea047c0450d4e0a444528899134642bc1ce8331216d01fe1bd8001000e00242b8807f22860064196912b073a436203fc0010662001a004c001000e0cc40008007001201fc186808f0ae20e441cb80192259023e19690ed0ec6004203fc0090002001c189832d066201fc86e808d8832002a03fc001000e1c0c00483130ae20e1c1d685b504ce15bc2d482a505d209f433a86af0fa900464058990801300441d685710ae60fa4b528001000e004419982fb075a1c0c13383770012023415b807f2052428c8608141206101fe00382670e060024199807f112e4ddc047810721ae407489b410787220e3c07ac33121b9023e819839120590236000832d000d00fe83584cb20cd00461d68001000e1c0c1338033071a0cb400483ad01e200444e5403387be579a008c5710ade203434a8027279100262b8856f1d01000600883ad000209a400482ff0ae215cc1b98033011e0234078805313be00fa078c2d9056e0ba2046c5710ae60232047c5710ae6023a031c3e9001500ce13482ff00c61064019814101e201fc157845881e30ce4814403388320bfc0628355117e22ec996933f00fe4234862805321820af40194063941e0bfc85b806300fe0abc05cc1412599018e19c8a0f207500fe17f80c5216e459c01f807e80230004008806186e60db4859403d8c8209d4344919280230044000826900120bfc2b88573007a0ddc1b69061229e1d94029914b011a15b474f8bb700a2137c4ab403d807a0bfc0628685007e09d2008c00100120bfc17180e10c0617d41b9837706da018427b83270192018c0788011000a02e2078c5f501c2180c27b90c5217a132405cc7671d21004617f807f055e225c44f933f10ba0bfc17485f501c2180c27b80c50ada16dc74c906b230e05343b380f301e20044a3b957f261a4482031c063231a43048a591830de21324157903880c70b8c070832704d20bfc06285710ade02e415e806305d21a8416c86b9141e19d437580f52b3e190207ac2bd05fe031485e90b7029a00ca064c03d0076414a05cc005229e42cc37882b32071018e13482ff05c6038430386030ade15cc15e82e905b20b84034804d005e0ce406f406180020db41bb8269001216d42d4814e808b19fc33d90cc806710649ab864b0c8a0d5c45f83830d89004626389be800b453c264914880030024002905f00760bfc06282e3000242bc022889f10ba004442c80f501e241fc81984bb027a053489a876b0c7e54ca008c2ff00760b8c0628001215e011444f885d0ada16cc2d48011006644d40a680f30976132489c95c92356006c0268053093d011602e807f225500ce00882e3018a0bfc000876b0066011437c869729a20fbc3994045a15e5a3489c403f8222225a019d0af05fe12ec26f91390d0a1bc49979666802341fc17180c505fe0004857803b22621a2c13a8897113e21740f98853002244fc1bf912b055e00cc09f80f308e204f40a68141226a40cc287876b0c7e1582019c4bb098e132c89c91350d2a20343b294d0802310a483f803b0ada15e49cf80eb098e2d9c89a816d02ca3f8481982b10192063401940018b6a16a41bd8387225644fc0009131007e1f52000c03b0ada448c9a284bb08e20044079885b070621440228fe105760764000404588e215b4abf9137057a1b2a008c14d029644d42478fe08013001417f80c50ada16dc008804506e60dec1c3913d20be435c895913f0dea463c01d86ab054a22c44d68715114e21cc7f09033072e2974896800920fe058411d824f03aa066c2bc9131268a55fcaee80b905d101468aa8579228d01160088005008a0bfc062913d21ae42bc8c7829d1ced01162b8857306da011485990a3072e277c85b404585fe00f4022889700fe09b414e90d8808b0bfc06285710ae64cfc08382e68023001417f80c50022417c837805106e6463c03090528023001401d804506da001401d804505fe0314008837306ee46748aa90cd231e01861b2807e8023001401d804506e60014030803b008a0bfc0628063231e22c49968121002242ca090ca0f05fe15c42b9807f216e023e20c800b011b0fa41b5406384ca0bfc06285710ade454c864919100fe1ad444b933f05d61bac37886750d1a4652030c7870b6a16a4244404585fe0314171913d231e22c4996838300ba44ac03f90af070e44fc02291370d4a19ec3364045870e44fc13286b5058e1a4c02285b922620c84999405d86f60dfc8578011227d014600282ff018a417c8379061231e0dbc1b888b120a641c4996904280231a2413a400585fe031400283c5002200f4028906300ba0dfc838868904ea225c99f918f20de0cdc82b829d0eee0cec810405d80a20044135835905fe0314830838d00fe225c99f918f20de0e4482b82650d720234846906a80a3004401e82ff018a097c0be805100c2463c45888b5265a09b413a829b05660a743248689108a017403190d9218e452a031c37f23260b2c879406180a205f4008803d000a0f1417f80c504be0484031915322d643c414e95a10eee225c826933f1fd6194c84e88c9047601847fd81f502c2093a031c3c5011e018c8a1833b206d018e0b4837f00c645bc19d904e80c7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x180c2b885b70bea16a4008810709f20c4c00c838706f644ec0ff8061061a0ba4163805120de3f3c833803f0dda0154079405180a244c48a3839121c101462b684cb1d1e317c2bc805103b23ff2030c5a90b6e07fc07081070ada41ac7fb9179227246648a7857903b2314416380c680ab052c029c95f2bf100463498001000e038430185f50dfa03d418b80110da61dbc999828709e6005e00b873707d64462008c0010022001a01ec001000e0a6c01e82a5054e01a4029831700a9014e0348061007a0a9c14e82a50002001c2b6905300a642cc7ea957f21760dfc18d90cd0af21db474f406980c200f4153829d054a00242b6806920a6014c85990c91faa4314abf90bb0d06132c02e895b11f24e7c1bf90cc80d300f415482a7054a0004003814506260dec89d914a80c300f4152830d00c2272c1bd914e80c30d2417d803d054e0a74152829b0002001c2b680550192414c02990b31faa0db41bf90af219a55fc34686fd01c2180c2b685f52176030c4b885790fee2d9c39b8fcd0e610156ab68144807b00f414d8001000e15c482b806104d601a417d830d2666015487690e100321bf434c89f921ad01a6030803d01c2180c2b685f500d201b48919345020e13dc874848f057e3f62036c03d00d243b4030826b20ae002487890e10d06132c02e895b11f24e7c02a406980c200f414d80090002001c2d985b50dfa0c5c34c80f5050e1afc00b876d05f20fac4c84061807a428c15782b321b21f44874405d8dda132c38c403d853600240008007017201b401e832b0d6a01fc4e5805d055e0ac485f8fcb1fee03040a089450c62225c44c885f117a25b408e88a306a9017635a807f13960cac01d856d219240a40a0806912ba227c46188cf218a1bb41aa811f217655fc7ea82bb216601841bf805d219a1c741fd83290115047e06180f38d061c6203fc2670ae215bc03f40698282030401d82670ae215bc42e81f300d242ec061939f01e643344e586950dfa19d2061c4bb098e132c85e90c50ede1bf418d8a7e80d3218c42e81410182099c2b8856f0ada55fc3488fd50cea017c37e811f1396140407990bd097659aa01ec06d017200240008007027e00f418489cb06920cac86082bd216601841bf90af219a01143bc85b30c0614748148fbd219201a414d86070c0a16d42db82990652196441290b7048a030c38e88cf11a2244c41e814302f642ea0a1c56d009a115cae48471091e12ec29a90bc81870e7c1d085650ada101c1e383c90812378c6ed85770a061414494403d80da02e401d80090002001c0a1803d0c0e18142da85b7065640a4194814110b2209485b824510ba030c46182ef21360d5201ec03b055e0acc8a5837f007a227c42e8859065641120a1c06d027e02e401d80090002001c30386050b6a16dc0a182af0566452c84a836d06fe07d489b803d23261de444b889d0d1222049c1871d07860cac194882522c609143c7909b0812065464c4143827e430483982bd216607d486486070c0a180c2b685b30b6a16dc195851d20520ca44128245216e093c129816d106642f4a3b850105de54746eb413f827e0acc1588ff2827f3f5415f90c0818734242068cca811742dc1588fe880db0a6c06190b10002001c06180f505360e1c0458ff71ffa0c4c186933300da3fb2045c3870002001c06180f501720a6c2db85a905760c4c1bd933322aa07fc8a79147061a022a083c6030ada17d48919345091a13da07ac2670ae215bc37e86990ce9030e35a80c305760afc1bd914a81871ad40618ff3057a0512061c6590536000400382670ade15cc025806921ce0a1a05cc001000e02e4004829b01863f3c15d837b20c1030e13380e10c0e1814301856f0ae616d42db85f5009601a4017832b06520bd4178965d104a091483193330d3241ac01f84f9061a39ac6c6840b1d2902e613385710ade15b4064905306120acc15890691f9e0cac35a957f2042419c06081410d1609d444f885d01e600fc03fc6fd288d0026000800700fe002482980b9053a03d205cc07f0192002482983090186408405c826c81eb0cb482b40c380020ccc00340098002001c199800880a70a740af400980fe03240048001000e15b402982fb0186097407a81072052018485780c10282019418d817d218a04fc15382a91faa4304abf90bb0852132c7f8413f828203049af806504ba4ddc464864f0521041e17d829d04da226445e812106da40cc1ce8106824305041a940f585f642cc81b829d01820504032831b04da453c44b88990c62217c45e811d11464dba061c05305f601fc06480090002001c18d812106da0dfc19690a321e6435c81690ed018205044a28897113e226442f888110ba214c45e871d01e6050c25d84cb21ca4384061804d1fb20cc4158805f26de43741fe811c818715b488b845321d211c424782b301863f62029c07f01920024000800700a604841b6837f065a43cc86b90a306121a2413a800b112e220438e83fb01e9048619690d880a701fc06480090002001c146805321660c24019808fa28a03c2029c26701c2180c2b685f5011e0a7415382a921823f541bf80532afe43344e5814f2189023e3818267011e038430185710ade15b42fa837f024204fc86690c10d5e014c33a89cb218a1a440a7c4f902ba42ea09fc06502820304184826d112e) (q (ReplayFast.packedGroup 6 0x1a6070870b064d019e00c953480cb20ac781405dabd618ca02dc82b1a6d0156293938680a720ac7b440518fce1fbc1f9400f8cf21bb400786c4808b4ecca868c02807f502c0fd4033818a562200cc7d70bf2231c8ec822728e21ff200bc6b108dd00264bb800905d20ebc00b8019114600cc9ea882d007e2ec45de83fb28aa2674478841d1066078a01fc00905d20ebc451803310661c1c54296291cc500ce4198d9280330754126824918ba228c5c5401780120ba41d795e3002e00641248ccb186233d200cc82d002e0024af182e9075e00649ea8d971862332a00cce571889005e00495e305d20ebc200962f084623a4a5b8bfa801325dc004882d106631146c982072a1d004612694f080130efc4168833039609249ea9379031639bc7569455132a231c9d98d04800f103c979400585b61f4416b4001807e0014022803d0022032400b801904da226445e88a112be00242b680010c7e001c1a9814b02823f2c824904d0d0a1bb402e9039207e12ec01940078476059412a40018012005c01e8011019200641368899117a000400388a112be01141a982670ade15cc0a581191fa2426484e80d700ce1a14017805d009a422a01fc001000e0014197803d0022032400b801904da226445e8353029a05048204005808a00f400880c9002e006413688a11262257c004856d000a459c8b580510d0a1bb481c84bb0992457401f931d22c5001602a80530012011401e80110192005c00c826d113222f4450893112be0004003936500b616d43028825000a0bcc0324005800a453c8a986ed20720d4c0758ce507fe33ca032c0e106fe16d4302882504ce181c30185710ade15cc2d985b70bea0ef43e8909b1be60914394813910fe04ac419832b0c7e1afc27b86750cee1a842258bef23064c748c4405b8b6a1814412805b1c561024709405b8776001202ac053001216d43028825008a00f400880c9002e006413688a112be0ba402a805b011a00162b6914f22a61a14376805d2072451c25d89570009016e30386050c0616dc2fa83b90016426c122872902560fd43fb8c4504b1015601e801700a6002402280110192006413688a112be459c8b586850dda4742029c009008a00f400880c9002e006413688a11262000400383e905d20eec1ef83e9001616d430288250c0e16dc1c6808f0f920cac12280530802100c6cb4053a2ce45ac8b18685263901468b3916b22ae1a1402e4045807a00440648017003209b444c88bd0002001c2da85a90dfa202c18d82e900a2014c1ef80550656016c022873100c30eec36f405b8ee20d4c0a6915d21ca0e7489a40558002001c18d801700a60f7c0708011007a014417486fd0012099c2b8856f0ae60bd41a28293052a00bc33a86950d2e0e34164805a80a70004003831b115d014618d9054808b20349e4403f8d2259aa00cc011001201148608017007a0004003801921921a942b6831b218a19e437686c5129e24c449988c500ba1c641a990bb097613240a590bd1faa00ce2479490803300f400b82e900220024022905301920004003856d003201444058033007e0fd485783b906fe0f0ca3b90cd0e3a1dc444090bd11760612028d07305d2432486090c500a20fd43fb8951188a257c02988c5024240a2029c6070b6e0cbc19589071be6094a028c00b07ba42dc20c83bb2165006630285b5003240a402883dd0016209463390b680a315c42b9832f06560dac85b90a3073a42ba00cc141003101160088017008a002486490c5007a01443e48773219a42f4340814d0992014c7f140518022414c02880170ada1f24866805507de1e7474f94770af24b5cabf90ba80ab00443e490cd00a200f400080070fa20e3403083df00aa0fd2030d0530ada16dc72281950af2315485d957f2d5d0156000800704ce15c42b782f30b7901460088017008a00248629053019200f42b6805119de35743e490cd0af242ec1dd957f21663f5496b81d91851014686486ed0f921dcc86690bd0d020534264933501ed011600b803d0002001c03f868d0dfa0c6c02882e8802f0044000800705f6272c022801680a31b4c4bc40458d1a1bf43b68978802f0004003801113961bf4004830920a60bec01e82670ae215bc2d985b5008a005c33a80510d7d005e18480110002001c004803d05f6272c02280172176414c2b68695219a15e472287271c6203bc6754051802e42ec86486fd04ce181430185710ade15b42d985b506560ca428e9029104a014433a8695219a15e47228e3b0a021dc485e40518b6e0cac3038329048a42dc81486fd0cb2014428090bd265247a41f5872b2136389a00bc6fd2192099c30386050c0615c42b7856d0b6616d42db86970cea1afc195851d20520ca441290b7048a014428090bd09be005c9c740519c8210346bd4045861200448608001000e272c37e9053019200f400482670ae215bc2d985b5006642bc01f837f219a011402886972a9a19d2028c17d04c20bec85d857900aa233c38e83c300a101560f988472cc610fa028d0bb0852432488c80bf01ae40a402890a32b7201944544051a17615b486086070c0a16cc2da85b70b520b241948fd5093a209485b824508fe426caea8dc6807f00cc37e82670ae215bc5c48ea70719006642c938106a500462d48011070e16d40594011807a0024000800701c2) (ReplayFast.packedGroup 6 0xb74108c2111f610b769708891118e0d9410e83bd040e25ec1f483632862107c1148b67075e038428c808706de1b8c055942729f60b7413d812886df391cb5a8e4886cb081c77588931dd10d4641783eb1dcd0cee103836506a20cea1b2c82f1eb90d8ea7c8136869f1b843ba433b9ec2224c7af432f8e76146a18dc51d010d0c5e2a4917a84234cec7d7419d876a45b201ac62f05fa0c5c197831b0ba200d47948d231dfe06fca4483b12d0a24dc49c894111465a5479588c723b24fbc4788dad07f207842128f2700ee348c0ce8df3040a08a4070814b16ce04aca7d419d8e9e2b0455f85c303a2073c412835f0bf21f5c30487ed0fd62d9c3ff93fb0e16110c784403585fa00d410d81bf0ba218bca44893927de06742078df30b62170c108833b0762078403b834f06c63ec43f7825f0bd24f2cb4983bb010e1d549c8901f0dbe4e621b1c21b081e0d5c6f9435f825653ec07d93f886af1b8c19883bb06a70e1c170434f843618bc2078df3039e07442e185c10b620d4c3f785e927961d3cb49808700ee3914335808916ce0d3c7be435380ee2cdc59c8e490cd602245b38f81069f04ac983433b9ec2497c7ae4211839e07442e085b1291224e49f7893723b224d49aa934d0422388c7ae96170663170c2d883bb0dc61f52108cae915ce06fc2e883b30cd607845b38077011204ac9838f3c833b00d47af89671f66497c7d74035837e17441988a13142e34cc66b9483076210049f08935288a07849fb9315006a083c10895a7033a017c4c94331a91224d498a935506620cec1a79489126a4c549708f6106a320ac7ae434f9bc620ac6ef433b906e4d346de43319bc24b847af431b8c5e32e464083310436103c6f985c30636324431784030fb24d34990953b132a0eb42e791d91202326a198cc25192218bc1298c3b25c2100410387d31146224498a83af118e24d46288229290618dc07085cf0a3e053464d93f316cd0cbe6388317291224d49aa8ee91d824d34775832390563b9a18dccbb24be32da18bc317064634cc4b3831a8607100c1d885d106050c8e18b882f0646209c7d84323837e52244a088f112724fbc49a935511a617443d98f5d07624ed4201934b22520784b1f818d074a108c18fc7e1054e447481a431b904e358218bc82f196d0c16074822c860725f421142fd9e8e0c0c7c582fd1a910c0e4198f8c85fb3b5c31783051e260fec10682fd1b9e2c5458983031f22517c8f694550fca32944ce96b32c5223c41148b670613053421043059dae0c247c8830507d63e3a182cf8b0f66100c182953b023e1f64b428b670b9e0d2c1a69325194a3dbc7478e31075a0c3e373827701620b82184c2fd0612373a182c30f060a3e42187ced71f160bf46e78b15162658a4652967f1e260c2692f8f8c860b3b5c17e8dcf162a2c4cb42962919490bf617e8d4886031b84056816a85fb3e3417e8f8b06063e44b5a8300860720ac7c64301905e3e3a17ec2fd105a3e4217ecd49040e224c4188f8e85f31f642e8930929064f5c49a89370f5e1ec49aa91d9102e586434086ed16fd0bce20f846327650bb68bf82e70b265502173d17f25b64bfa16dd55729b50b563ec91c9268507ee2ef8249039607ea169c7570da105de0bb804702e90b467088c471c06300470542cf881e0b3a0b3c167064d0b3e3a8954a859720bc1f940f581ea4ae480c830325550b2685a833c856710c415942bd8bee17ec06f42bb885e10c428a8086857310bc21880870a8a537215ac6e118dd0ace217829f010d0abe3a88087004d0aae3109170855314b48f342a58ada5ada14fc5450a2d0a6600d802b036d0a4643f84a085170054148828b24e50a4600a926085170bf4924428985121df4924830923e50a2691f95c123c904861808120850f102cb13412182420a1c187929c850f47ec182920284db09b4a4542858a523c72139d4b7110509b6a83888284d72e844414261804e1c2212fc7590f7e507a12ec25d11ee493a12ec25d25060a7c923425d85460aac920425b835607e2020c6890082527a119c98d111608b20fac1cd2bd907c61b0878483bf185c2ec93ba83af1a04377417b82f635fc6b98cc9036b06d46c2882b1b0106d6106861f0fbe1ecc204807d23da54ecb5989950b22173c2e493b32a2a248c6bb8d7d031612f41478d78833f1024a9d419b91be300a0c7c4c31c7906064498e4e82f71fdc1fa82fb030205ec71292e1112a26749a68e4f1056392a0bdc207112605ec103889302fa38ac4158e2682fb071420387051bf2224446f8c0302fa231ca8a803b0fbe081c1ea9315126a4764b3f863726f64df43ff84c903361a0437881858e32257c43c418199ca33b473c8cf3105633ba0bdce1d105638620b5c5e31bf905a6a1b87fe82bf5064a18964b040a057a0b2c7dd0afa1ffa0afc11329410576201951e828b0efc0a294e6829f17f4ad6414583f2072c12a4143926e58f209fc7ef07cd048618092a7256e0c0c905411f884223a4477811da6aa4ee47384119a30a106a083d46b283103de93e928b073a494a07ad019060e0c3c94f40f187725aa2064c21307fa5672063c5b50dfe4fb2061c249039659e2060c63f093502e600a91f324c20c0c92440b38bda17bc48484d0811f0c9c078408d830208ca045c20d25fa4df203fc26504ce0cfa036c0e12d0d))) (q (ReplayFast.packedGroup 6 0x477491689490fa20f044589233053609e4996867b2596489a052c7550eb21ee49c883e906c20dd41b6939924561b7c0f14033905a122409e8567058212742e49483126a24dc4a088dd118e476447880a5190a08341fd93b32a2a4ea42108197075e1ee44138667198632bc3ef83d50ffe2a641838032814b0b042e48827198631d43dc93cb0e76104c10d89eb13ca27a44f39483126e47644638935121624e430f85670cce37cc65781bb07d231941e68ca7014a03ec64f80810a4e117480580310a1a240c2f685eb094e12a43da82270ffa24b40c88579108a017c9b144a187f611e224ec2c11979126610d92df048216dc06c42c18b9a065424c82c10f1a3cb224dc78d1e5d12660ca85cd0582209c0ca85cd1f6a0ec49da81691dda21f49f788c711da08b4212830d07d23a9224bc12d292505a60ca85cd276a21f446391d902d1036630e80d8891320b42448495987e081c65e849188024dea244c82d09031acc6f2847f837e49b2160c2c1291111f61d895be88f709dc23ccc03178e4eca238c3b501061094222815088c709dc1dc824d002202ac04b94cb0342535222cc20707fa53da22ac20d2439114e209884088a30ec445140a58a96086c6f980fb0b621704052808088975a147d64443ad0a3eb4b3f8f2a887f14b47be42dd9bba0b747d5443d93364ee4b1e419b83362652135c26b2a2910ee2918fa88853044c98a949a884703ac0be441d81d621b21e6d1d9118e5b421e3c20d28fd0e067c0933b1efd0b7699d8fac859720cc7d8417da186545202ec7df00b901b6385806c8203053431b403582fa0b7401a810105963d741e3921716ce3a7c2f383810b390f1e1e6841b1dcd0b2e080803502fa0b740ea820d05fa0bec7ae83fb078e10745b388271f5e1f7c2f38381059618da20ec17d242e0b7220dcb2f166258a21e3c3c7079b2d9c7d883fb07971f9418443c78396040c1238917025605d411e816f0a7a085c04390812815040601a83c3105e04041fa43a381d20d2ca7b42cb926a24dc46e88c723b24ecc11487ff26fa00ec0c2c681030904064158100830b0f541e986f1030a5982080c2fd006a0b740be882f074620bc080841d041a0b2c1de83c716ce0c247d98bbb1f42591c49a89371282237446391d911e20f4c9d9937d2dd20d640c587872da63922184c20d269647b4b59899d045223c418443c78e5a072c2a891f10206091c1e342cb87860b2a1d1c101083a0bec1068f5f1ec251544ca88df23b2300c1ea88390ffe0d6c378868123150d96058814482fb00d416e83a307860d94aa18f5d1bbe05f47d74365904e0d921e3d40d07960f1a1d1c82b06cb0e8c1b2882f22650d961b283a2879705e40ba957f2b750d9617d820d078618bc20d8b6704aa179441783cb06ca220c49a898307e6089c1f8937d077a062c1e687871cf6504a20ec40907f63d8220dc2fb041a0f0c2f2882f07960b2c1de8365110624d44c1822729064df40c585cf0f0e0f340f686e11fcd0f3679e817d1b8d0d9698a93551bf251541b28dc487973ecca2c8de0879319bc01743c7a68a0c9a1d1c3a31bbd0f165998b352c510e8ea2c8fb0870702b47e942dd806a0b741c1967f1eb90e86809838c873b517cb3f8f6087070b7401a945f2cfe20ac7b042dd996e324401a82dd105632ea16ec3fb041a0bf43f2945928c24d2c8f696b318760ebc4ca899d276608a45dd88df11e200ec65683d5084214ac0c1c0c512c50496106941882031f943ef8fb2807b0d64601403585fa00d401e8d230202335c10d81cb235a103c699824516ce04e46a8852b1aba20ac6b0882f10ee357a080cd3302022d9c6ae840110563584a5b94a9126a35441f884ad0a7e34fa080cd5d01f6285450c882b0aa214646b08d51296e345449a821d105e502c6af87d92afa1ea469f81130dc253ecb518101030500f601e8f27007a00d409282fc843f1cfc0eb4125824a20ac795412595822afc10f8dad1dfe0b745b3812508064d34a9d899b0b9e4ee4784964725ea3c6a16ec55128a1087e1038893024b20bc79440fb81f612c410f81252c1900f601a82dd0c5e00f41c18ddf27aa46b420796e516ce044c09c83811eba592c1f48e9e870700f477343818a563e7a1b7c0a705ad00f6317882b105e00f41b2821b03964f548d6840f2dca2d9c0898139010e0dbc10e83810c6e520c2958f75163e001c0d380a92d5d0e0610e8087235a2d9c0e5821b105617944a088f1177e0e0459b8fa1000e14ac0d396af2c76029c1a68e4887032504478893526aa46b45b3934d08060dfea18837187d204da1b7c139235a2d9c4158edd0a5618dc775893526aa4d3477443658c5e37846cf8de3269a0ef420187d9264226544cd953b075e47649dc85cf1afa18dc6e386e30a3e240405885c6807b17943178ae715d236f47b0862d0436072c9ea91ad081e5b945b38113026a04e47a8852b0c6e24d44a0850b177e1cec760821d000e069cb578077014e055c0a98e23007a03a48b0851b00150d8e48588c7293a0d462f6941886773e7c37389b48647152405896c2806f1a4c01b42dd85fa00d419d835105ba097c41587b9283e1d543ae8323077a021c2f2820725c21004448931512f6231c49a962f0452089c31b841f029a062c28f9523075e2d9c0f680ad0b825b0cb51849914be1a449ae42dd8802) (q (ReplayFast.packedGroup 6 0x17d47dd87070f66100c12695850c0e081ca5b92eb11061cec5a38f991de651fc1de821d00120bbc2318e51075e4f3473e828d053a0a9c1a092412366012c09446218bea171c66186b30c0f35d46f546038b9a2c922ffc40302d231022fac5c70bea4cec2ff95851aea368c6e8934d132a0f341f480088bff4cec6ba9685187d17f6b428c328beb171c00085f50bfa004677a83bd100a228c0c583af0022394a2fecd751bd917d66ba80011bda1acc66245c7800220d22d6c7e31511169e7dc85c925aa24d449c931527de4b845928def235a331a2cec7b32b89164e1038593080a4dec4498eee8b2712447784583840e12442009627198115f661e8c43298631022b7c56318f231dc6398565880656a22b1c3b102d254242018ef08aa725d46634169832a173423e403382d200cc2e68cbe806705a47dc8cbf080600ca0b4c7d9198205a43fc88fe8a971724a9d936d0762331229fcfb72cee32f229ec21b081e37ca29bd3010ffa26349dc891d25aa15fc6604445888a50ca29ad2d5126e476448284f7237e466c2f795208a2b0ebc451450f884223ac8ec88e911ba1f7c84b83d50ffe1e2c37893228a0b09dc280c8910707231c46f838289fb0d1ca2544f98802081c1d144f78a6203ac42744f380ee053a277c5c91749139e1d7842481e3069c07844e18d9a4e5a26fd4292386269226ec41509ba54e4043829089bb105433381390b86090a24dd3cb0826170ca5a44818826086c1f3447b8042072453c4307875e4db2000c82b000106c624d8cbe832f0ec41d78c4880570ebc629401b84d2006c015826303620e320a6c5c90b9a30f2019c19508f90006416800080631d740439398800300c423d83070066000424a403388f600c418380010b9200cc0a68197290624d44a0931511e210841d0d2e12d1d065e1a6834b104e0ef4a418935126e4c5446e88c723b2060e9708deb1b2636c46c08277094105365c98ae517ad00ce41383bd0bca00ca000c001179617244139483128223c41f984150f720144412862b0436210419983e7095a05342418424829b0d3470640478316038400bc70b0741000602383bd238e17242f281830bce471c0e585c90c3e17943dc8567290624d44a088f10002108421283fb07360e641d78ac91e3e386449084dd08ba1d643aa8f0d272259ea000c937118e24d448588dd082a179c1de91c7039617943dc862b069a0d2c0cb820d276654541fd818b029a00040a081ff0b8a4cdc240882500fe005c3eb87ed27220f5406d82e3067d120622d873b0eb2143423795dd1c7d065e20a83bd238e17943dc8ac91c3212047374183882a179c0e5821b0fde210410e9693000e044c0d3948303fe25041f480a7015223c45df95e31ef258ea023c5c9104e303ca41894111e224dc463893511ba159c2f38bfd008e2f5c10693b32a2a0fec9d487df032e10841d783d526a2060a023c4151376209c1de91c7039617943dc821b0fde4f2c420821d04be001c3aa8333034e4e441f381ff0faa0fa41b98047055a04845dc44dd882a1ee441285ff08b61094210839b07322482183c47b00620c1c7764383a3b211e2183c827077a13146f283070705131660484c51e5a0fec20a8827077a2cec59e85e50f72131c95e83af07ea120472544c7882a0ef459d8b3d0bca1ee41a6834b1c963a94240c4c7104a1fb43f58480898f179c0e583bd0bca1ee431587590eaa4e44240967b0ae224ac2e285a1013611ba262c4150396209c1de8b3b167a17943dc821b0fde4f2c420821d04be001c3aa83332722069c1f387d52d5e0fa41b982ad008e048475244c1875e382a256c339039617941df96150b8a01bc373912e893b476425040178f7220942ff86050c561f540d98016890316f45c887d5052a4e4223dc03108f6120490b84958b921226a418935262a4b846d14483875e3832240c031242e120441385c90c3e04f4a418935126e250446391d911e2237498a856725c237ac6d887df2a2a08341fd8421124a0f543ff818f85fe063a240c827077a179499e80338b921ee4a0f825f0e761d743aa9483010e24d449b8939262a242c46391d928de4b845258deb1bae4e4480f87d527321b0436e8dc90a4e402c22e85ed006511ee0188eed242e37941838827077a485c6f283839f6a3cb41fe92e111460ebc44883f51c960d8646388df23b211ea183c7b9283e097c3aa8eed16762cf42f287b9077a4e4480f87d511460ebc2de8e4a84bb091c59181cb0bca0ef4a12967929a61984334826504c6062c1c1825d27662962160d69b01565b74a6581cd29a9078e0bd8d828067120c1134031905a00c4019849483671ee42f0966f0fa900ce0188033036632f42e4882729062504478893723b2231c49a88dd12721ee4333861f0ace27a44f28c85195e330c5b5820d07f64ea43ef817118064df40b294190ffe0d6c1c9839503ae118448141b3997a1ee4333841504b254fc0898caf16d631d4295964b027f0fa46324031806600c42404105837e0ec43c195091e5900c63c680310fde0412018c415104e09643dc862b0aea20940188499032a3cb478a8bd707622592018c259032a15d4018810588fe3cb2052c47f1e5d00c63dc8415104a199c0439539104e086c96f953f2d2616c4199887f027e00c405281b307ee1dfc917922b24520bec08292370832) (ReplayFast.packedGroup 6 0xc1495d8377066104ee212813b11de33049dc92d4860b0ec41d78c58854f17040dd85b10ace0a9c1d88419075e33046598c5922be1724a4180af066224e4651837708ba4b0c1ca8902854f0acc0dd82a7068e0c1437183310776250c3d08795004e0e1c1a182e105ea551a1ecc5b70aea15142a8876b0c3a0d0c101c0dd04050c1662c86351c9d0a9e63486351d5104b60968ffe820b062cb3c40ff804a0422004c0091062002400080ff020a3bd415383fd1dd90a9e1f68eed25aa250447884032862398a082c10507d60a9c96a893512824d54478840328aa50c41f78e6e854f0fac796820d07fe0e8c1f78ea4820b0fac7db8f3525aa24dc463812507de3ab207fc0090002041407f82a7092a3bb2153c0ff060a0f6415383fda5aa24d49aa94551d690a9e1538c0887b346b45e540ff860a0fac07f83d90b924b5449a935528aa55546d843d99bca29dc79640ff87b2172496a8935126e4d5446380ff28aa2f5a1eccc09167a2cecb14410580020c141ec810507fa31d40ca96571b450ff629e81bb0ac631d21ecc00100120c141f58105820a32f429f8c84860b3edc608830525aa24d498a8ef50bca2d345a883bd284a4b846f643059f6e4b5449c93ef0c063312179cd972b363aa2153c575039609bc123812b07f208f410b8eb3054e0eb420f88e926aa515477842a7848e072c2f2816303fa00740db425d95862b14b1441c1981a2d0c5a28ff91bd103fe00185e503960974137812b085e10c404380ff07f2145c28e87ad0a3e1cec2494169825e179405690470a8237f436e84b30eb64d7208ac1bf076205a43c1950908063cc2053c5831bd211fc62140098012029c60783050002171c7998fbb07fe59f466181151ca20d3442441159e663eec08a8a771bd504565a38b490c8e3bca053c001060a436c2e38009054e0f6410680a707fe04541d1811b269a58c49909553132a266c1a683ad118e237c8ec88fd0305046e1ff85dd039609249a68117932a267446388f105e504561ff8bcb0b7626f44dd864701862ea40c583af0b39029e1ec8c1116962d3c1068567093a029c6f6862507fa26bcb1684590842045c08d8115038203ac07388e911d6004c28891d902ca12aa053c49d0492029c72983fb2dd2192c77a449d869a0d2c7298ead077e2d345a88ef504ee191c6f692e1093a22421eccf35159a2b249a6933b1d6a26546d880c3118e072c124818b034e06841b0c22710fe081411e42a780020c1486d80090ace193410682a70c460ffc32783a306c20d3438f842129ee425c47488eb01d61e2446e9355124a47641ec807d08561bccb0c87b103ad0d860008009060a193415383ff0c9e08341d190db07fe5a149a6932118ea319462a8995075a0d82327d68516d5193679a96851909192e475946d0185191e0e5824929965b74b4d809b1a0d1916a4c802e814f072c1df96dd26f2029c04d818b0c8e1914b4d8eb88c8f4ecc46388eb2781191656c8ad71a0d0c162e3800900020c143228ef3181e3eec5d786471bd5192625b87088c8f081ca328891118e50641b84645860a171c00480010c8e19145d795528c8b000400485c7060a191c3228baf267658c41a583e91b25191e77a8645175e37b49708891118e20742bf464598222ebc2ddd33b17250c162e38009000216ec7dd8cc3181e065420187b30c0606fc35983b110f621f46f588d326aa231cb1f8305051a50dc40d873b081e146a2d6c6230ace06fc2e687b30c0621ec49084030762234cb1f86ad11fe0e943bc887d0d9a4d542d6934a8c0f23a42f78df08bff100c0b44305860a31122ddc009000216ecb42813f88064d345b58c75133a23c4a18813e8b77304477a8cc5032a180c43e88c7045a03a42bfc3e91d59117e2dd845f0afd0b0696a89370d9a17248e7898527b90a6609c96ac8363072c10e89b9136e4c84b56887f075e03c45d3414d880617fc10386b326f632fa008d685267605342be4009800200240d885c7002209343838299082e426c16086071e660fcc1de927f14ee18861d78d828c0f0efc05583f307ea0a7423142c1a136105c6f7880503163bdca7983bd1caa0ebc93f4299811e3bca0b1c1cb0bca4de414c81632879023e81e824d2b0a1c1cb14866904ca19bc047875f2d0100460088001001206c42e382c107fe181c1268707082e0fcc1fa83bd24fe4cec1d78a4b08c63602160c607049a1c1c20b909b07e60fd41de927f267628e41d782c11ae5004600080090362171c30380111bd9181e3838b230c0e1f649a69321132a188424146418fb22c8c70c8631875e4c82310c8c704b9181e3838b4d2c523bd22faca771bce14fea2e92d4836314fc0d880090bea330c00481b10a7e17d4303820d28f20ffc3f294bd0b76220c443842b11ba4d5448c83d507a60f6437b87790b9a20543d88a888c0f00240d8853f1e6617d62ee9685190a08343ec86230ace4cec9a68c3f132a40f41258923195e153c2528ca6893b231c46f849c8a973cdc3c68cc68a7f00240008f35054f1e3466241b180120a9c29f80a583624b5449a893726aa231c0529455190d0296a3c80a48a7f000429f418f831e2e9229fc7d90a7e100c2a542a7800200240828cc4853b099413182d6811f2c8c2f283bd2c52492ca6986610cd2098c133866f20da1cbc3748121011d00262e386210002)))) (q (q (ReplayFast.packedGroup 6 0x62c0d081eb06c100f601e83bd023251549f28995075e231c46f91d9174e04542504119a18603f201ec25d17a9003e01981b100120004007803d1e6e08345a985e5077a2d54a128c1309ee3e741fd85c917763e9c2958633109e24dc07080e9118e04dc9d9872d0316011472a83af069a0da2022c3bd0396179437180f104ee4dfc19382d905e20cac19494c0807b1724a418937118e00cc0008567008a03f401e85c929062504478893723b2231c49a88dd1272187c2b384651c3a29bc5399101041a04949d9951526fa4ea41fd8c030ffe0f540b282250322038c3c4878b072a041e84683a9116103f60e58247025608f4a159678808b172401983bd0396179400480010ace2c8c37180f1007a250c02281130272021c07e887e808b00cc0048567000217245918045007903f62e49483126a23740e5821703420624aee835901fa0fec60140fd8b92520c4a08bbf11e224dc8ec88c7126a242c7918f110a56052cb1d40458396179407885c9290624dc46380fd07f62b5c02240fd8dc61724a41894111e224dc46383bd039650c4083822701fa53ba083c5c9174a4db4a41893723b224144638935121623741de81cb0aea062cb5795dd00ee041ca8a937d0942300c0a08579268a0b141c89224820f3c440838f2317763c6407584f7086a42a2083c14b26c605042bc8fee81fb4ecc8df822d1ce63c6407082770e5a0b64045c329064d01160e583f907f64b8c1228ad92b560814a07937e807b520c49b91d9118e24d446e861f17b608343ef951507f60f54492818f0ffd003e0d880011f723cc40008033168a2d0cb148c0d041a0fec0078e4f075e0d34083811901d6038c287400f800200cc5a28b432c5230343ef81cb0bca002414d80f1007a044c09c887f1f4a085c0d081892d5e57741ac80771f06011460185cb08ba14a447088e311ba51bc4878983090a121cb6f85790d4a003c400403d8396179407886e3168a2d0cb148c0d041a0ef41d18ea904ee0b641708293052a02c44b58f83066e0ca42e580fd17763e5c075952717ee022c441818b0f0e237401e838c81fb0834b1483bd0396179431682c10f6e1c84193877501c2157411480fd110600bc46e8217034200f40c442c18faa24ac3d087950e4216e20d8c3070066002400081b1092a11342b28bcd00665ab414c811325aa2504478893526aa242c01981cb0bca1ecc201934b2dd220645538ee1154617ac3f187e11c1e1cfcac183bf05823b440c586da889b2f24777849d0806113224ed6ad0532044c1df86e30bca15d4980934d2c622a6c76f8a9f0f0e1e244ca899906961f548ec890f0b7e586410f8ecd01620c8c96e89572d45087e294845d293a5b7c8bf84a7043d12567788bcf1dee1724a41894111e212542328e10892b179437183bf0b92520c4a08bbf11e224dc8ec88c7126a242c0e596ad0532044c771852b0a6a057c76d8e670e5a043c769949d029617b4a07963a821f02c40878316829714aca4e85ed0bd6213c11387fd029607062bc936283630c1c01980090002070414c81b08927100ca7b8607084111fe03e93f5107106c604382a307d206c496a893512824d54478934d026e100ca1884fd175506c620783bd0362302c72695e3075e100c95e41b18bca1f640d895e32c61070614c81c081db044c1f480ec88cb0ebca1041c1810e08740e5862d045e5ab4089813502620fa40e085c9054603b6a41894111e203b41d78425069a5792076cbad05d203b472042a3843a0ef410d81cb0bca1b8c0788943000d07060898087077a17940e08b431f4a3aa401780e9069603c40d38e4f2d5e0ebc03b80a9009641b480681511f0647f48b088690b9614a4900946f0546318a226d3e52b521302183d1ad006502963ec863080670024419803281271b842f085f2806700cc4178008806700040198093089a0c1c052444d98f23bc42e49483126e113475c43d981c2515a049c0010066024a1d4c013128e071c23289028127024c05284030fb25a149a69321132a266c1d688c711be47649dc92d5190600ac1abc479022b09dc1fa40938a9604546448cc1041a1f7c1fd85c929064db45d28935126e0eb418288dd118e47641ea951508f20bfc13b8c68806700cc0008093060e2a9c55185ad18ed0c1e04984030f665a142b78c730b2e4f5a049c56f037e31e2019c001001214f40198093060d0cfe37187670db21b3c3e490c700fe4c4419f81f126810c1e1f484030bfe0c1c5b68137197e0d2c2774307ac624f9415383af0dc6578c5ad4093812600ca0b6c3d102da542209dc6e307f9024e095860b0a7a0744207821b0c5a100c09d82cf0bfe024c1fe82a718ae0c1c65f42a78b8616c498093e502db1e1cb0e40938f66188c2e081bb0b62159c0578331193a1e1c9808cbf1962328404992d48277100c3d985b7037615d428f85570a8a15443b5816d193a18741a28343051a037430787d72696518c4cb93ef11aa180c1d48357005500ce019840f108204e4089853d07d206ec153813b076233045b78cb301da31a2153c1bb08fe0cc43c388ff16de0d2c63440338a7a073c207821b0c5a169c09583d9059e0fa40dd82a700660c1423f813a806717042d880af06621e1c29b845f2be600ca23fc30508b25424ac68c6888b33aa41a38e4e87fb1d9cafd42a783760a9c960813b071e) (q (ReplayFast.packedGroup 6 0x14441784bb10560a141b48519060e46bc1f94307860e01fe778807f18f10c1eb6487a303164f0c1838323191232cc65193b3260655f2183c30719810da62ec835686c31b849d643578c2e04ac07d840f056652d497181d104f600bc9ad835e84f70994133833c80a30004028827b242e12ec14285e50fee2c9cb1282471732068c0c5826f189a0fe41028fb7044e231c4758937083e520c1d685cf06a72c347fc427ba42e20d2028c00100a209ec25d8827050a2e64b128cc503160c1c191d25129110c1e0c58f311f06174c179c3fb08f909ee30d84bb104e0a143cd8b9902ff17641f5955102fe14f20acd4892906173c651405184f60144662827b00a2000425d82851f6e1744a44893927de4ed40c596c900ff59fc75c405187ea0c1c028860d04320fcc3dc8415104a11acb0980872d920bcc133939906ea1e62028d613010e10543dc812b1be60744191882500fe0d0c02882f102b10c8e20a8df303a2185c2b6862d103e183c25883f32c26021cb6482f304ce5052183c4bb00020972179c5d90ada1054b0987b902565b243d181ad27860cf4162c0870c5a0994040892a84f7000413d88348583062cb6487c5155600ba142c0351f5909ee29e85c1092e021c0e781d1081e03ec095821b09761fbc24d9693005e045c12ec0351f51045e227939d03bd0026219800880eb10dc0a84011a3b25ac2007c18b1009002625184f0800300244198075000200240078011105e164c08b4165815a155cb514117822e20bc6d241178aca3682008c00910660044007800102ca426c03a8009022e20bc10385f526f63cba08bd33b00e90046007816500ea0024008882f0bea36ca008c00f02ca01d43fb827b0fee05940078001082e097484d825507ea0bec00880750bca002414d86e304ee4a24921867f07c2228449886cb0f664d3415385cb27ae045c6d7425d80ea1fdc00781650022002412e827b814a078a12ec14d07e90596004883302c90916b748e3682cb01d4004800f00220594417824526764f4c60584f906e1091699d93d3036f081c97088051122062c4638229105e2d0459f821d077a228c1d78e4d0dc602ac0a682e126fe04dc13d80ef005e03ec7ca414d877a1b8c0a6416582c64b544a088f1126e231c49a9355105e06dc201936d02ca1e1c984837f172906de0b192d5126e231c49a9355105e0ef4201936d02ca1e1c3e493090c4202ac1a94165905e4d349a58621286e0cc40c5816482c720bc2018de729d64c049f283af132a58c43c38d7f118e476419881652c32062c116830d07d2364203ac00f0012000403a8833105e058a03ac009105e0024419807483132fe4b748e3880eb0004004800f0022062403a909b2ca201d484d83bd1e623ee40dad2e11122476446f88c7113611e41d783f504ee05ea0c4c011077a0004004800f00ea37bc6f480011b6a1f7c96a893723b21ffc4639515126a23742e4909b26da2e9423c83af061a06d413b8d9680eb20bc03a83bd1066058e2c98da680eb01d40b188330b25058e4198075040e058c2488fb882c701d40b1959b0311063e08981bb25dd062628a8e4e82c7081c97088051122062c46391d90452059419887871006058cb1741658bca167c12a967880eb37bc6d3883300e90536055860080eb37a42e48567029a063c5d283af1b0a1b8ca41894111e224dc8ec88c7043a17940b2878706621f5407885bf031229545299431079a2e5c03a8dd4831f0ebc6c28de9290624dc49a861f07320e6c49081b7031d07f63dd87b70e4106de22d83231b9a11748cb8dda829b37a42e49483128223c4212814d1b0a06c61a38188829b37a42e49483128223c4212893723b2231c0b28787029a063e6ea83cd03130fa46cb41658ffa200c2f7822902c70fa418682f2829b1b8c6f485c929062504478821d14aa294c2f287d5066216fc07883e905e642245cb807581f604a403a414bad0a379a008c009105e00420a0c51518ad04561d78c2e814f081c200830522e500460008009001e029c004800f10660004008814c814f20cc053400f801220bc0074107855e10c4a5780868143091c0e585e503fa534c05081b7005a058a007c009106606c400783f2816326549a64033918e0502007c00f036200cc004810725aa24d49aa8115029651545698acf25aa2504478893928de24dc482893526aa00cc1de80090aea1ecc201934b10325ba4a1885eb0fc61f8470d81370dc609dc170807701623c3c0b28f2117762fc478b80eb25a1059685c873f13024d8a0a5c565020d045608392d5126a4d541de85e50aca51545ec8ad515a25092083c1071e5e2d0459f962918160ffc3f2820d074651549908137132a0ebc4638e4d27665454a93818b01c23e543968044820f00f408a814b21860ffc10683a32766545411280e303220ffc10687d90c46159c3d9945526024f944ca89970f121e2c2bb83af11be47644918a6114ca0f54b0c86f7020d052e1ff83bd0bca1b8c0a58883111a4d544c7847e82970ef40a0c3ff28aa265408cc8df23b20d5a08ac13d077a072c2f28ac515861ecc2019301269a4f94b188787132a265c1d7834b118e4764a3788d51c2e39b4b0c86e301e209dc38587d505c20b643db807701620a3478585cb022a0e34022835906d603841d58025045a168c0848579090a2eec14241158396) (ReplayFast.packedGroup 6 0x286ad180a0846703bc119947a86cf1ecc20183b12d0a57140c58b991ddd03f600080fd000905fe9e380fb282903f601f87b308060ec4b429677083e57142f788eb0316231cb648b9904523e54077837081434c9420f85a50b2a50d201fc17f06ce0dec20187b301fa31c42f281cb048e31340508917042e0eb4a3095c5157e2b040c5803e81fb00d42018353048e03f41de88c72d6648f449b87e51e12173ca414353990247b4a30852d0a460ebc1a9437b86ce2cb45958cb52c523b921b3c40307625a540bf967d1e4905fe1b3817f235a31c21b3c17f0762100c9db8ee482ff0fac0bf821b058e06cc15f8cb8836702947048b2318e105fe163817f078a32e20bfc40303660bf440887d902fe4d3405296b32a7626544cd85cf23b24ee43ff86370992148c116818b06a6072c123967886a732b4628891b19350b2e20d8cb6858f5a144b38faa857f091c62641b3897600d40d98fab056720bc7d441b3897600d44088ee502ff2cac596962900a3112c65a4005800a01444188d7507e501460288005105a05fc419824b0c221aec81e80870bba1e8c03493130baa19840c581ad290e0fe4662847d0ba63e120bfc001000a017e41682ca800b0004002805f0fee2c9c0bf81b30bb22e640c5829f0346091c626826f040a0fe411388c711d624dc20f9483075a173c91e8352825b072c12389170c5a086c3f4812d024e183c1e484b8853f2e640c58323105e33120d9c7f7164e2cdc0d996291dd506ce65d81b3073a3caa0d9c3eb1dd505fe7d691c11732062c66081111e624ecc463816791d65962088cb990f3618640bf40af8a5a4e1a02fc00500a2000402f80af07e60014000805100be02bc0d9811100d2076c3d18167053e187c6448cc7041a1f7c1fd830505634ea4a8c88eb11e2164446391d90be24ce4a8a429f8bb20c8c0c593c50bf60a7c6f983f9060a5a5214fd489128223c40dd83b12cfe109470e8347291224e49f785d102560accb3f83b115ae3874739969503c20fe403b80892976155c788416780d21e8c2ec86e307760cc43ea916502b224dc46382230316059a111c323276632220b3c12b278a16342fd9591269237cc11e869705b20b841fa832902cd0446028800500be000405781b300d2076c7dc8f31198208343ef954500020fec1d893a911d223ac46e88c723b20f4c1ea951526fa1ffc1ad80c50e221e3c088896e83b73e5c78c967f195506ce7d98b39166e58a42218cba815f06cc77591ad015d042e49d8636815f3bc476d8ef70bb204ac207853d056609ec2e085c303a2088c05783c103b61e4c3cf802706860bbc1fb40af815e05646518937079a31a497b873b0ea2042c6594223a91224dc1e68e6705de0d0c19e90b5015e399c76992f70e761d440858ee283b717641fe87d4836706cc3d1806903b6088c03487a30bb204ac207853d037617042e181d106620fa409d87d5075a0a7c6638c59060e31a214fd4890ba225fc49b89391282062c9f788f1278a16340f084250bee4ccc14f82b1079a0d1c72a42b185d23a6c15f82b10112148c95685571d15088e655948907622504478853d07d210941988e95068e38e20edcfb91f2e33041d8853d07d20cc47548459058d06ce1428fb316723eb459b96291976522449b83cd01bb0fa4751405f906a0016413882b000a014406e805f07e5034eb3f8eb480d3072c12381ab2cf1017e3dc8667010e105490b87a300be32f46538c85198632bc4f3820d07f61f7c2918a990c6e16448ad89352a32156c2cc83ad0e7606ca02fc7b90cce10543d185d900d252242e88935126e24e4485890527de034c1d881bf064659fc0f0818b032606345638acb1e663c7c9e2858d094a148c2fc8433099e209426680e504461cec38687112a5a076c2cc805f08c21f6ca4f40d3acfe3c52034cf931e5a3ed47d183b1041a0fec3ef841f2a8a23a44758ea511ba4dc446391d907aa4504a8a87ff05c60dec034400581ba01441c88367267a1ee420985d90ada18b4095853d04be034c002800d194e330cad9841686cf0d9ca4489370f72104c99e85d90ada18b4095853d04be034c002800d1db23bcc1e695b31cc50d9e2b685d91f261ee4209933d0c5a04ac29e825f01a6001400695b306fd00163f7821b08265a4c3dc93cb0cce021c9ce81d102564b8c002832d09020fdc1b380f90cba0af419382790101001609592e30bb20cf417782f52a8e0204002891525f50e461c887a3203e1ee49e5873b0fde086c2099693267a17641f48667006201841ca8ca71986105e6328c55079a0d1c47584e6872b1764a4489371282231c478839507c203bc1e6822d292e062c212858d075a1a443ea43e185d20ed474b94ff0216062c1618e86872b5a2474883471c690e4699e83698f46407c3dc93cb0fde086c20996930bb20fa40188f9300c20dfc65f802b06d10dfe1d88fb506d3392c7528307868e0b1e1e695b48587111c2c640dd80a2000416180dd242e32dcb3f8f26858700047d440dd860e1874069c7b927961fbc209933d043618b409585e90eb214f497185b10b6e183c84f80dd01a60fdc24083670efe0cf432e800d064e0b1c16187d4860f1ee49e5841304361fbcb49861d23624cf4316812b0bd21d6429e87550b6216dc0e893910c1e407c06e803109020db43ea86df218e0cf2028c1b90002))) (q (ReplayFast.packedGroup 6 0x3ac2ec963d237e24dc0c588c7120a4764a9385ed0bde4b44219858d0f0e1e8c3fe8ef6811f096492f8b6f0ba203745e7406f8032497c01f8fb924be01bcb568113039630345a18b450bb20a647d2808f1f06009c1b28e4f069a1114232408f894a1494075845d293a24f44868911069a231c5df8e4f045a054c1df843680df497c6068259209604e47d2852510c21c4c75483e91de1006601f806f011e031c00c925f163a0a647c49647128223c42328e3905463b6a013c1a3035221fa00cc03f00de031c04796ad24be4f5414c80190a3e14cc29580ec80334f54089925f0c6e592c4a088f108ca0064132826314e21b8c48340198532021c098840f0226185c235925f0bb215b410d862d0142006474d8e410e5a1b8c1df82db021e009c08540198bb215b431681cb0b8a116c31b893512160a64207861724be086c00c850d0a12395409b873b09461b8c1df82db239a042e162851a81db56047bd81eb06c1031e92f8259018e32ac76d85d101bb14f4825813906e203b2063c25924be412c29e85d90b82031c31b81590a3e1b84b6540c7926e031c09881cf03a206bc2ec808113e20b0419140c7a3b2231c2ec87c5089e062c0ef8323286e154a047d25f17f2023c8d78bce803318dc49a8019126d01be92f803f1f2e01bc92f91af1de102863dd93ed26224a3a00cc90b00321422013c5d90ece009c06387930fa901be4cf846b24be3ee46068b43168a176412c8cc1076206fc207853d026204d4a9c80810582113c0ef87870f264ef415788eb10fa119484493fb1c9e3aa47c1872d062d013e0008005007e1764037804f1f6e3044075963d237e24dc0c588c7120a4764a9385ed0bde4b44219858d0f0e1ff47dd404f8bb215b4002862d0f72114c3f793cb02261cec050804f0396171428983330902033406e80eb0a6221b4b25834d1d2e38fc1f484ac81bb2ff4066c523021654ba027c4bb08a61ee49e595330226096406680eb0a6221b4ac58419009d03365b58c0f291224dc5e583cd07d22ee2050c7b9000a114c08993cb0fde17642b6862d0142072c2e2845b0a260ccc2408c091f46149449e834d098e12b472540a189760da4776404f8bb247bc940955f019a04243e5804f0b1901be01f806f106900662b685ed09460064307408f981a2fe45b7832303165b245e7406f8bb215b410d862d0f72114c20987ef2796044cb49873b0142023c0e591c70b8a116c28986b700de03747c98f872c8e14aca81408f8142104c10d87ef2d261ee49e5825925be06ec0478f93024f09643dc85d90cce1374043939d194e0ec413883231ee2062c08bc4490b19023e20992df04361fbcb4987b9279606bc04740a18f724f2c209821b0fde5a4c22985d90ada18b405081cb238e171435b806f17ea037630b89868143114c12c841304361fbcb4987b92796199c26e8333010e045c2748bb507d22f12047c6170e5212c408b8080807f00fc413882f1f6100fe0478b67007e497c1428fad197603ac29891bf2c7a072c0c589371282231c4788bbf08ca3924207814500ee3dda01fcb67007e0bf4075808f043618b47d48fb1196e14c48df963d0f72114c3f793cb03162504a9980d911e2405c232955d028a3912047cb67011e497c1428fad1f6614c477588610e260372047c1d504b200fc7d8862d0f72104c3f78499279500fe25d825c800b0004002803f1aea028404788311066049c66180691de5049e419934d132a41f43208c84811f000401f8831000a02844198811024e32e40478ee8824f00fc0008005014220cc16581b2814335d441880b90762100c1f980a101fb1e8cb4b40b9ad0a59f4794403f800a000401f80fd0172049a006c297001902e617f8b990e9210b40c580b90bb21ecc20183a5063e31ac54781a31ff20eb4ae243a585fe2e6420187b3031631cc59184c12b890dee1ff831e85ff02e40cb8b990316100c17f831f8fca5acc9d942ff8f4e0b464178c84832f1e9c4178cbc824f00fc05c83f3007e02e4034802b024e04b46438c5702ff0ebca30412d8806188c3ec963127ca4c049a6953b2d66065c4ca85912766545410691ed11be4764491803b07aa586425e82ff0309049e01584030f460eec0938c87041a1f94a2a96b3132a4ecc46f818b07a65b541fa412790220dfc015840300fa54ec2e78c7d22ca3212015c403190632fc9f2807d005502e60bf82d107d62e643a480570c5a15b410d87e90c32183c11081cb1646091c09381a326e6245c096802f09b2136c13380b907da1e72168c17f0f36176430c812b081e4b8c1f5955082ff05fc18f91ad0a7a0dec63b840310220294168437b98ee100ca9d82a70b9e1b9c637417f80d21e8c2ec8811081e14f42e181d106e205fc1d683af0faa27241bd417f88061ecc29e81d1083e4c949f288eb0bde27b44f788c7045205fc1f48ca901de04da18fc31f235a31ca18fc81100d232fc9f2802b06e214f207ec001000a03f41e24303a91224e49f7893526aa234c2e887b308060ec40df8303064658fc9a59129074a07840c6831e878b259c1e243c98bf60814ad243c5807e04645cc83c183160e5620183918762028208cd6852cfa3cba03ec81107760dfc3d6807d132a231c08c437f87761e8c2ec915881fb00144b380fc86f70cfc41a43718f460cc441a40fd8002001407e8367007d) (q (ReplayFast.packedGroup 6 0x20b44198c10805720b47d84019800a000400c803f005600f402280510f4e2e640c5837b105e3ad2028c03d16ce00d4b1e893526aa501c47d4045807a01145cc818b06f60c8c1684045807a2d9c01a80eb2c7a24dc46395150606320201ec03d105e3bb201ec03d0f4e0aca01ec403007a2e640cb818b072100f6792967d196900ae01f8019000a000401583f300a2176440887a3007a072c0d591c5235e042c3db87c3106a0114066840301da0374a2a8f171c3658f49b496e881db100c3ec8135014a0c2470a40cd880603345ec817f1755033631187d92a764d3405296b30b2226545ce8ba32a2a08348f684bd124500f6028803d0f4617642018967019a0f2c64340cd92ce100c3ec81352a760c2463f85cf278631f201ec40312ce2d845b6807d025900ae01f8001000a006402883f30056072c40887a3035647148d7810b0f6e1f0c41a803d008a03340758493069a05f470b40cd9f2a0294719404583965abc026842d077a0d944a1934914fa0e341fa836b01fe011201ec03d1815015e2ec87a32d7100ae02b8119005501465b38033006a58f447d8935041a4d549a68f2880673eac792945527ca02944ca83ad1c8600cc772403f80320014000803f00a2072c3f480cd04422e640d181a900fd03360288b6707da0facb568113056600d4298964b1cbd0146088840304b20f0c5b38051006a58f44a088f128620c0c63883ef18c10146201840f07da3a741a5926a807f00640028001007e014406680ec826b58f40a291bf126e10cc0c591d92c2e163206ec99b133a4ee4478963d0489033606682992d5a03745e68113010e100c5528ee1004e14ac31b89351282242c9aa88f126965ba42f58e0f293a0d9476840cd88061ecc9a680a526024f5c4cd87870b9e4ee414c96ad010e033409a963d2c8e3b549e18eca826b2e6c4d58bc3004e0d92066c299010e072c0d591c5043a506c06696ae81db0014000801900a203b412c83c3209604e4089830316da32c4295964b026e0fa463b40ed8002001400c8051080654ec2e7968504b22044207853d209604e409a85c3054e021c41a833f0569014601f80ed00a1049e026800681db03745e48eef0532021cb5685d9269a58c49f29301132a0d2c2608787153a39848ec802705de5864b01858d06ca1c2caaf9349064d03760e587a30356471410e941b2d5e10b4066c5f9009a01fe10d840f0199014601f805100af0d9c639405184b20144408853d20960dc408983e92bc658c465f81371c9a03a4238405198165a145b4403f96ce00fc0e58051006a14c4b1e89371282231c478815f006a58f449a9355269a04dc1f48ee880a300fc7d58b2d014a390c77282a31f5100fe5b383c3102200fc01a963d126a4d549a68303197100fe0288faa803300140008019007e015c413807f01ba1e9c3a484331732062c5e7814501da4ecc4638edb126e58941f88ed281db20bc79a40dd80ae209c8e0807f80fe209c14f407f904e3cc46608c0d041a2e640c582f32cb2174c4758f83118e5894a938f9680af2d9c41380ec807f001400c803f00ae049c03f81cb01ba000400281cb07e607540d591c5077a46bc21981451f3a3c643ef820d07f60e8c74a81af1c7206241a688e911d6115484b88dd118e476407393b3030a1ffa0d7c2772bba0e0c7b9893707e1051607593ff2c7903766098bdb1382270c3ef820d07f62f3c3d183bd235e506c0858bf90bee17e43dd87b718220374aa28937177a0e0c3908281062609849f6407f800a006401f8057024e051403f87a3018e076cb6493c3031605649818222828b2f6cb3f8b6e824f006401f8057000a049c6068f3107f63ee41068ef107461e8c0d583bd235e3aa47cb80eb2a4e1154441834d11ba393cb6a8c02824f006401f8057000a30346608f31041a3bc4b2c88eb118e549c9d980d3ad9a3e5a02bc00500ae034c3dc81cb02160fca069c2590f7220ac20a8667028a034c1fd83f30f46361c94385310a563de49e18f8681a720ac0a2812701a63212093c7b90cce105441582590bb21e8c6c381af2d924f142c685f90bf620946f982410376557ca1c8ab9024d06be0c581ad0646273c26e414590560514b3f8b6a828b20ac5eb410f8f7a00c202bc82b000a043c02b410b8bb21e8c0d591c5077a042a098d5710fa9043e2628eec80af1ee43338415000a096408780570976157c7968fa307f614949434057800a09641f987a31f262cecb6481df00ae1372087c00510563022085d1af2ae500fe00c800500022d9c01f80ed850a3eb479580eb0a623a2431b403f800200145b3803f1056023a06dd36b2c79023e01a80eb2c7a24dc46395151e4d00fe000882b1f5100660028001007e023c00c40cdad264bca047c82f0222072c5cc81a30e92015c110882704362d34003406f8ada11ac30b804fa6225a0a00cc001000a00fc027801900de033429880eb011e12ec92f85d92c7a46fc49b89410316231c48291d911e2549c23285ed0bde1344267870b086616343c387930f3e1ff45a98e5505320abc37183650aba1dd2066c08f0396497c60980dd126e0f345de96ad0226497c0e580dd126a242c4e189c10bb215b4316840f0532009c5ff8523094a0334a4e873b17e6146c1b280db2ad103764e189c10bb2520c31b85cf0a3e148c5f9846717fd023e92f808f018f) (ReplayFast.packedGroup 6 0x52a019c82b1bc5006600c881110690066002802b04aa0004019805916ce0064447825c80b30ef42f287a3035646bc8e281f91cf604c200ccb671bc6377400c808e80670004019883500b20534066405988a232da019c0050002377c019812d023620d2015c05902c6001403e80a702fa00ac0b5818702fd05ae2e1861503161014407402b82c605f402c8005005601f405383f302d606040c3d6b5035106060b5817f89824f7c777417d82fe001402c882b00fa058c053817d0b86003c30a417f800a00ac02c807d014e058c41583f302d605f628a8e1082d717642b680ab077e1b8c170829d05be05ac3ea8293052a1e4c157817d262219d417b83f704f21c8487187752aee1c242ab84b708f600ba0bec0870a8a0aea0b5c5d90f3e587a0b1c00500fa00ac02c80a7105636840b181971b49058e2ec83bf1b4e100c6d286e326121e1c3ea87ad22ca4f5c2e78d9a814f20ac05341118a425272053c0a701ff05fc08840a7829602966d385fd030501f6015800500b220ac05381ab077a46bc07f807d028202940b185151caa061c7174163ad6a4b8428a889102f638e41e694e8814b0ef40a080a51bde18846e584030b9e54620a0c0ad0dc253b40b241158e2603bcaa2947b0bda134a052c115269a1ecc052840313364f5c6bc93b90b9e18dc6bb8523015a1b840b58d7a822b36146ea83af060e365c08a817d07d236d208ac3e9213501f641580ff00fa04547dc81b714ee3cba08ac2070a2a060207fc1ab0bb20dc42cf407d9bce37a40b18403014a36bc03e8d7e814f00ac0028059105603fc08a8167035e029c7008140814f5ad405341afa2ca0dfa0b3c1591c02331c0c38ca082b35ad4a1f8158822b20ac08a81668307259c6204115830620ac0d881af076204520d8c183105606c420c9631060906c6415909b0306100c6218d852912250447881b10849060e415837f22ca06cca448941030623c46f796590605060e415837f22ca06cc0c183b1035d06ce61b85cf0af906beb4a93e51885060e415837f22ca426c1f4840303060ec462141838806310c0ac8d9729fe24dc1e6813f83165b246ea40ff800a0164415814b017303fc10388a30762224c6604059800a00ac02c813f0306368c2ec92e109124c542e78935114620147678637075a120c0c580ad0dce147c05c41a98a2a383a0cbcda7014a35c20c4c1a90f89061699d8ef083070164776417f82fe31dcb6b8ef682ff5ad4a8d8c7882cf31044b38dee829730f40a58de8827f016400281191b46546c63a41199bca04462288c7280b300ac0028119027e20d43d1941b0bf247148d783bd035617643dc810b0faa0724348816702fe044402c85151ca105fe0b391c50bb20ef43d187b90faa1a4408581c9283617e48d781ab0222016428a817a82cf37ac8d791c50bb20ef43d187b90faa042c0e4941b0bf206ac0b38db11ba20fec0be83af00b2078a0bec7df041a187c15841678d221ee4088413f827e20d20afd6851bd904fe0028119005604fc0a6c7a32a364b844519315075a0ebc49a8c5529065b042e78c9e827f046c096c12d075a30fca449695126a4c541d0412d827e30fca44812d126a0ed498a83a12d2904fe620967f1b6504b6a448935126e4c5446e88c723b204b41e68182825b1e8c2ec83232cfe062c9e38daa82371ee43d185d9283e1cec3ae811b188237645279489064602c449a818b08d6242c2c68dd308e6111c6e5411b8f72507c3ae873b0bb21e8c08d83bb187e292ca4480b1126e11ac6e883e9079a0f8208dc7b90bb21e8c3ea8c3f14960c8c058818b2d9d046601580050066033441a87a3283617e48d791c5077a06ac2ec87b902161f540e486910222016408c85151c9904667968401036901663dc83bd2cf6532402c93490d860dbc1b583f50cba0c9c19494ac822317ec2fc84112d2602c207fc451197d03b603080b0819b114465e40b1a03e017e018941e806700146f2402b800a000401580331dca367c77496b510563baa019c0011dce00ae0028001005603340198035105602c402f839d06a632ea019c0cd005600cc06ec82b1f5903360158faf1bbe100445183ad036a3c9a015c02b10560f0c16e805f80be02c61de85e5006a02c440292e103164c5449a94830c6e173c28f8381015a1b8405cd4ed093d02c66f08de3269a02944ca8d7d079a05346c7405f80be546c65d96b51971017e61d83031bc500f601a828526763772015c83500331ee4a0f875d1bbe3ea47cf92e1006a148c23b4005803220c400c8005000200ac058803d00be0fca058c0b110663eba058c03d106620b47d8811b1e4d00ae0008005003200f401580b1106620b47dd80b92cfa330a05ccc87072a03f475b40b1803200ac0008005106620b401e80b9198a321483e80b0817320b401e96851e6a41f40b3402b8002001400c803d005632e405c882d1f6500ae00c8833005501463dc8666805700040288019000200aa01ecbaf0079017e0d580c2807b017c01e80cd10663bcc4198cc30f460f042ea40cd906600f409f96850079017e5d788331f5e00f4028d685196d00f65d7805f007a20cc022c82d1de900f6419803d105a33147dd87a30baa062c0228f9b01d608b433283e9221501163d185d503164f0c7c285d30b020d2c2bf403f8bba151c22093c30f261f24234806e807b))))) (q (q (q (ReplayFast.packedGroup 6 0x4012138c831050a20b47b681fb1b8609c41f48a771e0909c669c820704e10af63ec86231b5203046de4279a6762faa060c20d032a4ecc13c83250335002641982851a6e20b47b58009011f4cec6e04009850a20cc4168f6b0fb2188c69b80c1037207ec5f38c950012002c07481bf05563d746fb808f1e8221f49fd42ab832a5594a1440098c260fa4781820d05563d740ca82272762221c446819b010a24641928f410a8e0022155d6c91bee062c8fb8f4084f309e4a0e40c181820a144198d3704d70a14419882d0bba3d2c7b582ab192a0ef41358be7049a01640fc8f5d0316069c6fa81b3132a13847a0426b8fb2081c075954504d60ad600582b387d23c0a155cf6b0fb2081c117954500160fa478181db0547058cb138f5c81830a144198d371b8203040d4c285106620b47b58d75001f1f6481e8f551e961fdc1fa8f03041a51544ca82ab0352184480281b50316003a060c833050a34dc3fb8285106620b47a58be71ed603ac3ec84231e060fa40058735021a5514389811527d202cc90784330a5e1f44060429f9bee334a142c285000220cc41682a3053e35ac3ec958500020aa2121c3e904863412158ca771a4d0aa6b3b8c28854720b41428833053e0a8c153c0011a310a8e2ee80011ad6352c3ec82a3185207ec1de824d19b601640fc8d5d0316069c9a181b3132a13846a142a380020a8a14fc29f105a0a1400088331ad602e41538c2903f6336c53b96311a4e0d2c9f142a7850a20b4000883305475a146b5429f800220cc68c4297920a47641bc4285906200044198d68850706541038227110e223448c898f223e00220fdc24903f509e6443888d12320022139c6c917d106c610387d92a8a06c2138d605001509b669d8f6d07ea3c1c0819593085205ca130d4b31b85097664c8c97048b4cec61a4243869658c20fdc5df03f60df4a694241943a0004575401f803e531a05dc5cf055102e605c8b8280d701ac05d4233800230a2115cf6303ef00046b141e983ee07a42e240bb8c5a5b8205bc0b70176179499b422399fa148c67f42118a5a350a0f8c401081a3d9a0f3c1e707f6100c69541e79a3e102469d41e385e20af20b0c16116c5076e0f181db1d5e3daa0f1cdc11bda0ffc6d841db880a102c78141cf8816101478241b79a0a352c3898d68836b0e1c1c295ce83670934056855520e906c64498f4c835f10cc03b83b3073638ac41f920908ea3d12007c20d28aa10244ca88c711be4764007822a835300047ae40098ace269400485f08337159c4418887111a249448c898f094626943cb87fe832f5154204819a82375154204811a831308cc7a4418783ce1cd20c2c20704e651fa0c1c58b1ea1060699d8ec682ff3da43898f4a817300045f3406d817201b20bed57b048505ae17882c9068505a60c5826c82cf1034b1041639742564a0b0c161173e02245ee4161810a020c70f415f8002002a0adc15900023b0a0acc833029505364198c9482970004762413f839e085c6f941358862021c0188fde826300c41a1412d82c20d1208dc383132901d607480750459046608686172ac103fe2a280fe822310cc4d2409f813e56aa021c0430ef5041e01e945080c31e8403041018fe612ba07fc139059d03761418744807b10bc01e40d38fde1202066c7f103e1031e0ad87c68173176c0c440a7853a5822052c7b92cdd02660d687c4811f231c8ec96c52c8901b62a4969f09620a3c220854903465952022c4a5022100f632f8671020d00ce1d8942280334f44412400f87aa01b43ff4005885e10c418d4001803220cc00c80010c22001400796a7006600f44188ef2807b4b8444a899d0c225a9c9a6804480671844b538da2801f0064019800f106220b401e845118ed01f604c803e807b4cec2288c78801f00cc00080190f46003c2ea4033803220c400c8005105a37ac0af8c3e800300644188019000a00046ef882d0421006600c882f000a00640008033007a023c6d1403d9dce00ce019803d00fa023e0078b9880fb2e640c587a7064630fa01ec82700661fdc01a807d1bbe081c200897b007a28447d88e45165e29dc18e96e91e4e10ec21f8b6702d23e7a03ec033104e00d46ef8401289232dc7d8831d0a3e10ec19d843e807b512465b4033904e3ea401987a7019900ce3d38b99031637a41ca8c3c8057031c5b3401980560014000801900fa023c019882b007a2f3cb5a8bcc811f00cc777882b030900ce0198da11b3e2e346d2882b0bca369c2018135261254ec6ce87870b9e4f0c6cd407d800a00ac00c8da300fa00f45e5407d80323bb2019c03300fa20ac07f407d806601f441580a48067368c08c8033007b081c9708891118e08a498a8935020258ba019c40128922d7a00cc005005609540008019011e01645b38033102200f405382dc807b20446f08ddd007a10f49a6403380660374053c207018d023e047881101a6029c3d180b92d6a5b5c18e8b6d02ce14c49e18ca88173204405c40d3811e20440a580d30f46060c06985d92d0a20440a581b316b24f0c09a8c3881a70b1c61d408f811e029c069882b0236304c402888f03165b247ce411b8f46081c0ac93c308a22dbc47d8caa81a720ac6608401181a223c0698738814f081c5b380a7018f23ec01a40a788a232d2047c03300fa20ac5cb8c43018e04fc191407d9056) (q (ReplayFast.packedGroup 6 0x249425383a911620bac1eb83d5073e5734481413184f60a041898130835f4cfc44e88c105d609d41aa90f5062642aa0d6c085038225320d4d63d234258f42988937120a4c2a0d2c34b1749050e1e6814283370e141704185835a045e2eb811683070a7c66a4179880e4dea0b7c3cd126d05ae98183c682c7175c161415b9bf23bf2081c001020505363ef820d1249040e0c18b6681af01ac103800104e5032e000826081870ecc71440c18fb21f9469440adad0a04da04ecd5700023d5a047cf69000235a2035cdc300023372024d4551e9d007e3f283d4801f0e1c2d540099066003c000882d1ad620c46b487d90552003c0008009106235a2004c00f0002002406b8d188013003c0008d5d105a007c5d781cb0492003c0008d6b0fb2188c2b387f71452288c5128a2700120fcc1fa8d2701865a6c17d83ff031601249a6930110fe26543c4878b047a237c36691d9040a08641ea9619124600bc37880cb05d6027445888b71a86251c4af93970c85007e00780011aba1fdc004808f1a96007c0358b83015602b46778d43292210d468c8001077a0fa40db8735020501ae0078001105a01ac6b5408f801e00044168d6b2b0a02e400f806b9a320004121401f801e000466d882d056235aa007c00f10660b1a007c2d11066058c0a6862f105a056c7b582710fb2007c7a5800f1eba18448028fc9036a0df4219811502360ad2007cf4b001201dc2e68195001e0fa400581bf01de00fa007c5671e961f64311808f1e06003c10693b317ce220c44680eb124a263c4b484bf2c31007e5798af1011e00240dc806b1eba401400f837d070a046c781406b811e06e45f3800900ee03041f4806b001503060ca85670c261f6431187f7001201dc1fa8f03041a030417e93b30336151c29c85a5110622240708f411eaa4d54492886b2dc6140c4094163906620b40b1862f02b6023c5788af31ed63d2cb1483bd01862f9c5e9818b01d60fe4116888326aa53aa0b1c08f0492177c317815b0a9a0ef40618f6b070a046c5d78f02811f023c1684159984237dc6114147ad0a3052035c0e9037e00fe2e6819510aa08b200fc6110bba4d6c2b6821b0c4e11ac01f80a1003e01ac05a410d87663882081c3af258903f613d816b005d035e30896a6814f36f40008cd680fb2f440008b7880af2e3c0008b70809f36dc0008cd280130a141688831105a013c086824b0c7618fc0538009050a20cc317815b01fa0fa4005805700fa370c7b681851e9901f6142883301ae370202bc62f02b608c46e0862f02b61c1c1d68207037a4cec57d81031ec2401403e818b070a3d1411385d3110e4fbc0ee808901f638ac04b8056820706f410386250ace17340ca9627044e221c46393ef123207740d789a481fb18bc0ad8833009e0434125863b0c7a18fc05382850206370406b80fc82070fd4383862f02b6040c0a38dc315ea3db4782828702b23d7a0a3c3f502061c1c317815b028e28f46e281590579051e8bb83f50e0e18bc0ad86250506051c1368f60828f040c0a38ab11dfe05668028099034a58020a3c1631eb90436053804f00120a14419862f106217740ad854f021a0fa4005873502fe43e41ba8d750bba153c005873502fe43e40c58dc10e720e3c93d410d90620a144198f69009e029c08685dd0a9e18bc0d4815a821b20c4317882d02b60a144198dc1021a03f67b68f05039e0a1c07e8738821b17742a780d78c5e09ac0ad40a7809e00241d682851066029c12582f71929029e027882d10620a14053824d04b9029e142883301ae3254027862f02b600241d6825b0bba153c0fc81a7036616bc1c487d5040207342db83852bb220c4142883307d2002c39a87070c4e029c01782e52ade18e42a182030515035e0278831050a20cc1fa8c950bba153c41987070c5e056c4188009075a07e42d7820104b657641c28389034e07343ea81b303f2069c053846301f200bc0bc816f01ae0c9c33181ee814f1984334829d0dd1013e14288331a6e0a144198be70c5e056c418815900120a1441981db07d2002c074824f009e043439a817f23e6468c31f81d9242a477c0a3837523b6483411d82f2809f093c142862f02b6076c1f4800b01d2056410d81fb0bba20c400483ad1066189c3098af315e23da41d98e27014e09c427d804f010a3d02138c7870f46117c7ae40a7843616d43db80a10cb609f4053404f95e22bcc03087d5019a1b5c037804f1eba15cc7e381952a923f3a127c2850c5e056c0ac81fb0299076e418815907ea18bc416815b106200241d682851066076c7b48f031ed60ecc08d82771c4d076e317815b03f632520acc28505a2056414288331a6e076c1388285105a20c4118cf6d1b8652cc16041db850a09e414288331b8209c40ea824f050a20cc10381bd03b60fa4005881d11064c5411885dd04d62f8c7aa41db84e20a14419882d1e06076c1518f6a85fb17340ca8855276509e65c7882d04f1023e419882d011d09c6418828505fa2fa41388c9685fb20b41428833011f023c7b542f78bbe534a179c38f24250b7e2048c7a839f073c7b642dd881a370a0e7c1cf1b8501f6313807c80130a1400482d1906634da004c00902b10b3e6fc8dc2859732346fb8c8a85930264148d53905210026142883300120b1e4188f68858b065438040fd81fa3d7a160cf5f02d2) (ReplayFast.packedGroup 6 0x5aba00cc00900321ee400b85e500c22bac02f8019001234d400b80531b7e3d941dc80a280f7101c03d401995e200643dc80170bca018402f83f4817b4dec57440b18bca0e1400781f8812f34e40358f5f040e1d2a02fc7b900be1e5405840198566014c1e180190f72005c2f283b9053618ac00483f504ee13b404b82552bde0164b4d94cb01b2208c05f87d507124de457980bc817f57bc57986d70bca0a6c05e96dd01360b3401782f1068204cc2b0846f2122171205ec2fb03aa17040e6802f017e0bc4828856125264a0492e918f0e860eda04bc053078600641fa827707f21ee400b85e500c20ee431580ab012e509c16b829d0dae0cdc1948335000a4f443e480bd01e218540c5837503421ef407c802f0b7a58dc0b986fb0e16147c06f8637040a24dc46391d9044e549469c40bd877202ac14e8277078616dc0e495c301f207940b98327071a147c385836b0cba12ec8d784e309aa02f43078cd11a6608149bd40198012014c00b83b907860fd413b810f04aa016406c87b90bca018406a87d505b21e5414a803115e6006206ac10f002e0ee41e183f504ee13b4af7800900a6095402c80d90f72179403086d715e64f4406a88250f924de401883750f0903560e685b70dae0ee413b84ed29965a6c02c87b90bca018414d800927a220943e480310f0a0dd40fc82cd01a9036657a8a3d14162b9c20381d881ab115c17d87b90c5600bc9e882f1104a1f2419e875d01aa158406c9245251a48c494a84bb0af20b4a087c7b9002e179403083c30772014c05583f504ee0b8416b829d09da1b5c08b83150c2a4f441c48375021e209208bc5c1022e19c409a4117839a07242db87b90c564f4407c882506720cb4018875d02e60c9c32e95cb0e16138c26a84bb235e183c10280bd19a205e469940bd806a18dc2e4893500ba4c54167407b8a0237e2029c415002e17943dc83bd017a1f543d0879500a601ec02f8f02817b005c8e3805300f6072c1de85e5017a07fc0d381a125e6086c78140bd802e014c0e587b9077a179478183e9279652d40058333055a003c063812080f709a413380d31561019e37386d7077a5abc9bc937f217e11bc0f4915d21ca0e5c8a440638bca1f543c390ac80a700240298f6280b7485c2f38415238e1ee41de85e5039600242b0805b0faa0e241bb96af294e07d405495aa80b71ee4315848b014a1b742b8803080a7005c8e381cb0f72042c02983c307ea3da469b820d0fbe17248e383bd25aa42b449a89370f0e237446391d904524ecc3ff80e103161c2c0ed84152026529c3de838d04fe21fc098405380123d6c6998ae7041a58a401540179056002400b8f62803717842b687a3017a061407e401780b6014c00b8d3900d65224a248937080e231c782801b00c5005e4158d370012014c2e89483126e476446382530f72005c31580671e0607bc1f487a30bb20374005901f03a60f2403d87ff02fe2bc412f806e80f7002c2f794370452062c07096c90e6a0a22033c5d1290624d498a8df91b81014e03381fb10563da403380531e0634dc3dc83e90016005ca4481ef126e1e8c2ec83cd0faa51f4b648f4a80cf016c1e183f500a61ee400b807b1056019a03dc5d107860fd457b8af5018638a469c86bd037e0834a44818b032a24dc49c8f5f118e4fbc2b687a30bb24f14114866b03c21f540708be901120db47a194a7022e02f4017812303c5019e17d87b9030e1e8c2ec87d5075a51f41b696c9294e34dc2ba87df0c3e5224a9e8935126e24e40db88c723b24fbc9d9937d0ffe064c0c6868100ce132407284c31c4e2bbc6b7814d00f615ac9a940678b1a10b42b685d115be388456e866b037e078403d80891e7202f408b802f017e3fc2029c05300ce07ee63d925f1929019e4158f6900a6005c0338d3703df522449b81ef07d2002c1e68035032a1af471341ef9c2621bc77f40679a6e1ee43338087082a17643d180530c56522449b88c707920acc00583f5079a1fbc80f825f2d2601bc7a54053905632543e883c307ea005c029882b00ce061e69b9489126e231ca3c8f5c80cf34dc3dc8667010e10542ec87a300120834a448067126e209446386af07924ecc0c596c90b1a1a44ab886e9091a045c0c381db84d2098c1c64187a976096414840eda9120f4449b8f5f079a00d205cd4790069028e78083f51bf2101c2824017802e20ac032c0091ec5006e103948b283a51fc0c58f5f2d923d3200bc05b002e1ee41fa801b0f0e1e543d087a300be2b9c1e88a0a8037005c1fa800900ca094c2e8882b0f720eec27d941f0eba572c3198937118e021c3f7800b0c5603b42d485d90f9e006c058827d014634dc05c881d1b81028e04b82d905c20cb4051828b0b1e0b940c340ed8f7220ac0308af10161019620887ef0f72086c29e96930b6203b202dc82b1929005e00b805a808f176447981de802f014c032820d04ee1f7c1dd804703b632442e480172905076e3ef820d2912005e49a893711ba231c8ec93b32a2a4df43ff818b01c21e1c00b40478f720eec13b87a309f6011a032c3e900c9076696a8383126d011e10687df03b224d449b88dd118e4764a8a93b3008e1ffa0ecd4892906173c64541cfa79e0df492541c198320fa460e41b98356176c8cf93c70866051477d41b7885615a40a641b59eca00046b241b391ba))) (q (ReplayFast.packedGroup 6 0x1c2c0318d4700ee16fc3d6853300b635643a89051177604e4a98808b12d5016e48588dd08ba318ca04839307a60f3c2f6821500e6141a029c03b0bca0ef4027800d1a762bec57f820d284a2fac0298f61235e23ec7a74053801a013c01b803b020634ec10683bd0bca2bfc57d942517d613dc7a785c90ace2be457e861f17763d642958633109e24d449b80e301ce053446384a7044e06442e48633127224d42b387df0c3e42b402e878b0f12075c3da81b2809f014c027803b011e39e4004825500b601642e480a6811f014c01d83bd009e39e4000803728aa266c9dc92d5014e06ac8d7814119aa47b42968cd280f714b40ae40538076072c02783ff00021f7c1e18037077a0fd4a3080f9261258643c3870b00a6016c2ca85c90b9e20544cd93b900f618dc0d591af0216147c0ed87b70f861dd40478163055d023e5be963d1a7901ee1de80011a7e0ebc1878cea80b70ffca9d4053877a072c01b813d048e5a6cb3c81a7070a1794a6981cb00022c8c48b807b012a40ac15b87670ee604acb408106809f013c0298e7919a1014e01d804f141a282c1e1800d2c522dec0f391ed2a7614cc29885c91a5a34bc6fb8d32809f014c3c0803b0012013c12a80590a7e029a027c03b077a014c3c083c3006e00342c2811b2a760e142e78141009d014e01d81cb041a040c0058037077a1794029805b0dc214fc01581ab021647143d181ff03b6058c3db842d091e07f4157877480b70ef402d91af238a4d2408d405b841a14fc0154053877a072c12381cf00b24de405f805a8077003404780df011e003464c85d11a7600ec5f581711e9e174490c80532d9a3d8201dc08f001a00ec06fc0012cfe30b201dc00d011e32648998d3b0ba204f408187df0c3e4864a44953d00a642b47b08935126e00ec0c591d92d921ffc7a786810e1a0394261814d0ad61e3c4b79383035d023e3ef80df011e59dc1ff800116ae54ec8f685c90b9e14c40ac8c2481bf040c3ef8037011e0ffca309677075a0004a9d83af0b9e305ca168c210dc657da047c0df0fbe0f0c60f820d05be5acc07c953b23da08a4b0c85c90b9e1324047410f9ec216149bd410385f644ca07ec5c916cd03e64c1811d1319037e2e8819e81b3522400a926481ab00046b340d3801236fc0008cd8819329dc66c40178012005c000800b07d23c0205ec0091a6a5a1461340b79eda00046b640a592ce30aa051c2331929023e1658c90811b0fa4783407b83962c8c48b89f680cb081ca448937118e5074032948a80cf0fa468f406583160186b64803480b7062c029d469290500de0068009106900c620693a2803346b45f54017801234941f48d02801b20ac00b800d001207da00bc82b0062005c006803700320fd2019d1af1a9900661de85e50f72000412f941f0eba1d540438033144a017c9c8840100c21f5400c86dd174a173c6a14037801a00c400b808f07d2000469383e9077a0004004803301922b949df83af1aba4c540bd91af126a09dc2768d4b042218da019c00119b500c6415800d002e0004614951b19b500be0008ccf2a36307200bc7b9001a000400b85e5077a072c415802f07ea104c9e594b50666034c1ba837706e65abc3ea80c7055a0484682402f802e0034415808f07d2000469383fb0f72072c0858001005e2e942e48d5c805f10543dc8667242e072c08583bd0bca00043158b83144a35546ae834d00b614ac2e48cef22ba4a1c031827709da24ac03381eb0b41005e006801707ea1ee410d87ef08265a4c92f8001001214f402f85b100c2006461480218ba200cca414019800234141a38cee802f0fa400680011056349c006882b000259fc614400d90560194578800d07d21ee400b83bd0bca014ca0f805f0eba1e8401b87d5055a1b74ae58dc11a6e18dc49b88c707d2002c1038229044e03840c5838d07be0482006c017077a014c006826315ea28f4558807b141500367b4801700a600c400683f50032002412a817b0f720ef42f280210faa0e1cb2140218f92002412a80590f72008440f875d1b8200bc98a893525aa34cc0818034805f056c67095f48043002412a969b0f720ef42f2862b011a00841c2827f06260c840fc90770e4a4cdc36a95df005e19240514021877a0082046c00904aa5a6c3dc83bd0bca18ac1fc80a5104a18143f5836b011a0e1413f8724811b00240bd8255077a17941c681a7016e08040e690c7054100c62168ab51cfe28fc8e284070179003600b8053001a3da42f287b9077a1f543d08795006217943dc83bd0faa1e8c3c3808d1b8203542e488ab1dfd03562f287d50f0e018c8d38eff0bde4dea05fc5c9125d02361fc88250fae469c2e495d5014d003600686af07ea005c02987552722028c7b483bd0d5e1d549c8808d0041028e14083730f7a19d2046d6db1b81003600b801907ea00341fc83bd0bca014c31587c910423da4010838505020dcc13f831306421ef404686e90d6a0d04094857303921ac2046c6d503da07d433a81c90c9200ba010c0210316023468f880f1b5102366e08213011900861c68359004102360c581ab101e4dec69940219e061f7c6e0821307a623949dc88fd011900363dc85e50c5620943e486050c1a1fac006802106e609fc098907b025100360d381a1025203f4006834480430ef41c6836b00420724b4d90c7025a) (q (ReplayFast.packedGroup 6 0x231c5df822d03165abc03b8299081e3d642958f768043013c1f4800f001a01040238001185a2e1c684834b0041011e006800f193201045f5804f07d2002c006800f1a7603a4a448143008e24dc92d8034808300dc007800d009e010400083e91a1230b42e89483128223c40ce8cf312724fbc00486e307760ec40df81e100ee0b8429e838706610106006800f193201047b080478f4615b4027800d001e34ec2e883e900162bfc57d821b0c5a00dca44893712720f34a378f4f08da5b2430b8df708d63d641be80a1008e3d12020c00d001e013c64c8d3b07d2002c01b8195291224dc46386cd23b20f34a1b8f4f00821ffa027c03b001a003c00d803b001a3c1a00dc0011a55003e007801b00c6013c10e821b07d2000414c840f010e013403984032a761724680404d877a072c3d181ab238a5abc0ed804d25e501ce20196312a760d2c07e4063803646b4027c01b07d2003c3ec803b006e0024025853d2cee000498096310f0e0d1c1988c168097000405681c08037006c0e5804b001e000401d800d16f200040f396312a760d342e485cf19ca348c8048d208097006c0078001007628245039628803700ec3ec800f000259dc60e400f801e17643d1801b0436012c0e583bd043a06ac8e281ff03b610b4093404b8036003c3d1803b006e00240258259009e2dec60f87b30ba23014a4183f912724b7c9f783310cae339a027c00904b20fa400587a30bb218b4027948901b224dc1ee83e523b24b7c08c961906621c2c06e8288809f0fa40058b6313aa27640a18c8d25e20b22025c01b07d2002c00785d9006e012c60f85d1290624dc8ec83572c321c4c697404b80360fa4005800f0f46176401b800900961744a44893712720f349f7853d06ae06ec2e08331021a38840f0807701123ce42ab95ae808f149c22e804680970fa400587d901fe0d5c6478c8d01de1c4caa285230165006e00787a30bb200ec01b80091a3e006c5e881b918f61744a4489371272231c9f783c92a76195c1fc8e13066237ca00dc00f006e00ec1fa8d1f156a1e8c2ec87d9001201a463d85d1291224d449b9355118e0f243d9953b10260fe439d812b027e37cc1a183450b86074419882f12056006c70980991df202bc77d40418e16014a007c037009e010403183e90016003c0398d32801f0fa4005821d043617940e580090b924b544a08bbf0096003c5058a0d2a760fe44208299000e044c69881a701e214acb578ce700ee0d240ab400f80964b5449b91d92c321c2c4a08bbf118e24d49aa87d90b92469c3c383e9001617941de81cb01d208b40c596af00ea0fe41ed93d7071a1eb4007407583960fa400580e9045a062cb5780770bca0ef400488411eee044c28f853300ea0d243d988130e761dd437186e11c3d012e96a893723b2586438587d90b92469c3c389350ace0fa4005821d04360ef40e58009136226cc3d9953b07f2210414c800717c2069cb5780c70152012c5ee838d28120f7c1cc80f480c700dc02787d900763bfc68f83f517a2172417d9483234e24d449b878926aa4764b0c87b31026018c77d91bf0af20512031c6ed155e2acc25d8bbb03ae1cfc77e4041809e1f6401d8037001209640318041183e34cc5bd85d125aa54ec8d3893907f21e1c9f792df0cd60cc4673404187d2002c020807396ce050c01a404187d2002c3ec80090ace172496a91a7126a24dc49c89410f0e1e2446388b923b24fbc5df96190e1e005417183dd07be4b7ca9f81bb0b860cc4089832b066601040ca9509045a07741d680e912020582020c7d9234e187c5b189d313ae312c074941906921ecc07b822d06220824105815112421aa403c804080c7002412c8c7b15662abc77f8d1f07ea2f441e8819529120bec3c491bf126a24dc49c8efb1216231c36691d927de1cb4a0e822d134a586410280e1086613d429d85491dfa3be40d6955b043d013e01d804f00b746b45588ab52c51013e3ec803b0c3e00dc004804f1a3e307c5058a0d00ce34cc2e8800b0ace1ecc0df92d5234e54ec49a89370f0e0fe49aa892123b214f409f80ff102658640e883311a621c4c67384ff1a5e35bc03b835e809f00dc01d804f07d2002c02d8c91006a05bca44405b87d2002c3ec80090b924b548d389370f0e0f34031819900b5018e64681950d7a388402ec3310a79016e96a893723b25864385893526aa1f6400485510f66204c39d853d0256074409d877480a706544d2822d08660f62027cc7b1dfe0fd40ca9489126e231c36691d9045a2694b0c84cb086647c477d403b809e00ec01b800d0012014c02d800119be0174572825500b2358202ec001077a337c5728d61035646bc0a08d4f277e351c296847680b7014c01d804f078600340048dc50426016c12a8059021d016e006804f1a76014c6e2803b077a0f0c01b805b035646bc2c281411e9e071405d8f4480b7014c027800d1b8a084c1e1810e80a700ec2f283bd009e040c1e18037001a072c1fa8053000228bc5189425170e0fec02d8d61035646bc8e287a302165abc6a784330f5a1f0c03b853101b658f41d78935127233cc469946f04ee13b416c838d1a8e0a341ac85cf090a168c1d5405b8002072c1de85e5146228bca128b8707f61f7c2b385c925aa4db449a893712720ebc8ec946f19e61ffc13b86e301e213b4170809b05b2) (ReplayFast.packedGroup 6 0x170464b81bf0ba238a406180551e861b842ab96a300ee005e4259488802b000ca2f8c96801f423ca2a40079e86149c04e4003801a0024001800701aa001c006800900063d9a003c00d0006002400a800701a607c400b87d926862674478800f267634d4a188b80801f00240018015000e034c3ec9343133a23c400681f1002e003c1de803700360004980878709fa012c676401b80124cec69a4007801e000c00a801705f60fd41de85e5001209040089425000e0004b18834b1701001e1de85e50012090400894250396086c10e8d3517ca03a4b568299000e044c7a981a701e207fc712807701520d2479f81510a5221941b18866802b002400180150786003c2f283bd0fb2000c01b800d001218b40e583f50022090417d94250f66102400d801f1436287c5c08d35269a26544cb899d11be4764a3788d511e25ba467686e301e209dc27682d905260b846a0828d066e0cd41948077004208e40f5802f0b6a1f043db81fd071a0dac3ba832706b2009428f810909ca135c1e983ab097646bc5dd860f0bda168cacb8d5b1aa600e498087ff28061a943758438805f17941de8a810fa900860e5969b0c89007e001800f07860fd4004801104820ef42f2942505f600045f2820d08121f64a2a8995118e237c8ec95272a2a007c41c87ff01c6545a00dc0090022090420487b3077a1794a1281cb0fb2006c010811b28aa2e0469a899513324c9446f890f075e33b437180f109da0b6414982e12b5625ac6a081eb042e41ec089813906b2354c1e985ed2d7d00860e5838506e609fc18981ff294e56ac43f914c8037072c0be9466802b03240048001041a224c6df401194420004576400f801e000c05e400f801e000c0088017041a1024a2a8197132a0d6c46388df23b2545400f88392c32031455e40118006003c00b820d001200041628c92801f00043ec8003006e002417d8c9307ea003c5f2801501d200240008aed15d606fc00d8f5b0f46004200dc0010012117c0ca803f05561e1c1168077010602141d688871c4a3cfc48c81111311003e17d83f500061f6401b800f002b00c4069400f80120004649800f0f0e1e8c22f8f5a801f00240008aed15d61f640078f5b0023176400a8f492c060df4008401581de51ec08a898d0866222cb6340118bb215b410d862d0c2e11ac05080cd0faa1b3c037400f8012000464987d9032a06240048001192606fc00783b300ba3892007c2ab09be50a4070843310fa0044a2b4003805e0004006800f0006006c0108009002a0fa46848401007609545c38059034a17246b0403b800600bc000800d002a0fa46848021077a00dc01d8d61035646bc8e281411a9e10cc6a387130b9e14b4a418297126d00ee006802f001e000c00d8001004210041de80370b924dec9b685ef075e469c6798787009500be006803b001e000c00d808d1e0e34ec0058021006e00240178beb04aa207402c88c723aa3d82017c5e5077a081c10e802f1ec206ac8d781411e9e3d1438980ef28fe14b4842402f840e2bfc57d85c925aa24dc46383cd291608a47a7818b01c20102010c003001e003400d80210002546c6164021801a0054001800f003634ec64c83e90016522449b83cd00ca3d3a00dccdf0002371200ac003001a00ec00d8f068007003c01b800300420fa400a800b0002332c20288072632107c3c3934f2aaa0ebc68085cf05d206ac0178cfa802b000c3ec800f006e00540238405100e047c07c9431068e51ec98c8787000200240278059235e095467480ab066224fa027c04f269e2d9a027c405100e107c1d693190f0e00049a78ceb009702ac371833103361852023c003002a4cec9a782d51a661c4c8d78d2e8083154407d940b03fe063c0b94015801e005400087d9080603e4a9d947b0b92173c0c18cd6802b0084001800f006e33441f487d900120ef402380a70b924b548d389370f0e231c8ec80412c3209545c7801501d20f7c116818b1cf602c41c64047a35e47146dc8433022901066688a3f147a1f6496a8935126e4d548ec83cd2c3236e438585510f66204c39d81010eea1b3c36c87c3019a19d2010c003001e00ec01b80210002333c20288072632107c3c3934f2a760ebc69185cf19ca06ac690802f86625772010c00f0076550c6d4933b0081000e007803b004200bc1f4804b0012094c1f480030fb2011c20290112632047c07c8205041e5864a3d830b061a00541ee83e507be421c8f5924324f20e14068877906ba48bc46781f3009e4e7c942404f89d601c2023c001028d00be01d800f005e0086007804f00420fa40058047001e0914a448937118e0f340298065103a2f7a029cb8f1b7203a4116818b032a0182023c00f008e013e6688837183d011e00780090042094c1f4800b0fb200dc12285d1291203648d3893704ce0f8c1f282b90f0e47641e696190e16011c0d88db8808f522449b88c70d9a011c01a83e90016580c0ef804f070a136c144404f8aa2019423686171bee36dc4e68dba808f575c0298db88083019c0054021801e00ec6d4883718f5003e006800f009e0fa40108041000234248d68b87000206a46a78a2f146208740e5821b0bca46bc6b085c925aa06944a083f911e2422497983af01e233ca020c021009e0fa4007800d1a7646b45f5800b01d2072c0a18f4f235e3d8496a89371282)))) (q (q (ReplayFast.packedGroup 6 0x242c4638bbf00361b841478ebd01d6054c03b82ec8037003414c80011d7e15b4b568113081e086c01085e5039618b475d9583008a17b475e94190c2e11ac005801b1256146a009c0011d8e0034b5681130532103c2f281cb0002004c7a880350a5658f40758935126e250448588c7120a2efc0228f771e7a01dc370801e80271f6400696ad02260a6400092d5126a2a545488ebf0a56142c39f873d0f66004c00092d5126e47645488a950b921f648d396190f161e244a3895b008e46fc0218144808f1c64020c2fb005d004e96a893723b21b344638935121617242b39583008a50242f684a9038e070c1129419002621144ad892d0ff603cc2bd403f800e000475840198006109c003800d000200fc00c8f06807f0034000803f235a2f0201fc007001a0004782807d0fb2091c095826f020e51041fc851f0f663be42e79462805757c479d4007800e0f0c4178024800f00ac003403d851e3d2a015c82707860092003c007041a00040018427008200ac5cc9625031600f4113402b841a000401585c9007d010600095ef0c6e24dc46380412b0e2e62020c001017e00fe0078ec8807b220c4639355126e00f4b1e8048807b51545f5403b80062a4a003c00d0002001c7624037904e0092006c0331056000c01b840f00060004317800d04b22f046369489126a3b2401b8ec512724fbc3358e030dc6086c3d981bf126e47649aa88d315262a5ca9c823f0b62170c0b68ec1105e3b1c3ec829110261cec01d85f92aa21f2c16d403b843608fc2e185b10f6600bc41c82ef0a361e1c1f3828d0faa0d641d683a680731e1c8d3400d80060034415814a801b00344178032801b000c01b80330c5e000454b8c6d1d922a4c76385d129121f643d9953b126a24dc1fc812b0a7a04fc9aa91d903a2204c39d834305de0bd4005808128f61ffc75e870b0aa252fc0064037800231b4764945f1d6100ce001814a80630efc276402f80060fda012c00307e50086339803c803f1494173401b8b6a0282006c03d06bd000e001882f001208ac001882f0006003400083eb1a4e006c00188270f4e0034000801f0a7e357200dc0310035007e0008d6a80370034000800307d6006c60e89671a55006e006800100060fac0f3801b11d24d54a2a8d6a8037107c1d88232802b072caee81a1034e21fc04f400d800600344178d36801b000c1f7800b07d6006c00a8da9040e003403e80e90452220c4639315126e007c63d87a725aa3bfa00fc3f11df2081c96790df29363bec97c8efc801b000c0128829002a000c1f5800d0f4e3bfc2e4801b1b52081c1f7800b003e3bec3d2947e803f000c1f58015006e3c1a006c003002a0fac63d85d1003600241298da9040e00941f7800b003e3bec2c3800d1df9007e0198015804a000c4148003003e1e9c00a820d00360fbc005802b25aa24dc463812500ae51645f540158036000c1f7800b007200543d3802128b2209c7b0802f1e9d00866dc802f014d005601c801b00060fbc005802128b200544158024804336e40108c3480730834012801b0006187c25d801f0f4e00d42b392d5126a24dc98a88c704520384a0084a3124a1f944148df91b89009600183eb004a3c0a01bc01b1b5200cc3d393d31dfd00ce25d801b00060fac6d4806518f500960128003003e1e9c1f7800b1e963d74017d50b078d009600f8003104e1e9c25d803500364b54012893525923712012c0030f4e12ec29f8034804305aca44401f8006006c1f7800b003e30d4a2c88271931007ea4493030041006e001801b07d6007c781401b804a083400d80030f4e0fbc005802b25aa24dc4638125005e00c64138002805f17240078bea804b000c00d87a7039e02fc123820d0396520c49b88c7020a089a010c20d078e089ca2980b8803f20bc001401b800620bc00183eb104e007c00183eb00363c0a00fc0151e0d006ea2f80a2802b083464c9489126e231ca3c822728a63d82006c6290a3225642a284b5025e16cc2fb860902ea05dc067400795e62bc4b1440038012000c0da80070006003405b4007802a000c01b80070002006c1f48137003e01ac202880708420d1c1a58cf1170a02ac1de86e3284e0e1c1c283312d5d007e001801b07d204dc0038001145a28ac00a9629170a100c1a5842111de4ee496a963d0066357a00dc0070002000c0608d29003601ac10981668037001c1fa8001000634a41ff80c1145a28ac00a83bd2c522e143d9934b264a266c1d793b919e20fc413b84ed1a89001e00a8003006e006c00f83e9026e34e46e18207077a0b740e292d30e0a22440c588c7045251fc0748f4d17d246bc28c8141000e025a00fc0031a72006c78294591b85006e00a800300360fa410d91ad043a0a64b56840f026e34e45f4809d022603a42958af703962bd497981a7009a5abc2798f5e8037000c69c801f17d23c1400d8014803f000c78287e515ea005401b826f039e01a408383f9017e147ca8f401b841a003c47d85c91e9a46bc7af4015802a000400180a4802b000c64b81bf1a72174401b801505ba370c065820725a61c147af931503161e8c2ec89352d924f147a685f701ae433c25a809c802b000c69c8c97006e002400a8f0507d2103c29e8137003e38a400d8be910822ecc09c852b0139006e004853d01fe006c04e401f86621e1c3d180ec8037) (q (ReplayFast.packedGroup 5 0x20c421687490022003c0178001147e2ba4413802a805f20c400780110fee27d4588948d146220a4514400f906200443fb8087238e001c5188b110b92003c14c8a08803f00740148023005a001c8e38a31080610b4a9d85c9003e4714048402ba91a2bfa013c05f1569007e55080071409006e043853b0ea20aea00cc8072885002e0af801900164284005801907f200bc20183fb1a1233dc3f7812b0436007c9104019803225dc68140198056365409b80271a1200c4a9d85c90ba2006400d8c188063009c6848d95026e3414a9d802f0ba2173c60c830119f500ae01580271a1100ae015800a805f25dc681802f16ea00c466580271a1252dc49a963d07e233f467d88851a0900c6017803100a23422018c02f027225dc018893526aa51544cf8cf6806325dc681802f16ea58f41f88cfd2a0a33ea017c977001633fc5ba8d030a56009c684802b8c6e24d49aa934d1c09009e4158d04803f1d3c682401b99fe27ec295852704462dd4b298cfa8033002c0008d00802f2a4c0008a00802b34740038ef0802717440de8016801b174401c4007801a0004003803324be2bec4178012800f003400380011e0e20ac00380011e050036006882f005d003600a800d0056178c00d821b0c5a006401387e9054a128c00f86192c7a14c40758937120a133c21992550b11007e006802b002a009c30c93eb003608843f481cb000201fc0d1803c802b003400d8299005e0064006802b0bc6006c00080151ea200d4295963d01d60fb4b568935126e25040058113121624145df841d02a63d741a480771c461b9400f4015805e20bc00c92d5126e241449a890b005e005409e800d0056178c00d800107da5ab4005811301d23d2c298964f029e5a447aa80770dce007a00ac01b001a0a6425d803500324b54017801b0c3629143f48941177e04f4015821b001a000401d83ed2d5a103c00581132d2603a40aa814f00ee002c0e5882f2d2200543738031077e539c48a838b123d00ee000852b105e3d52017c811000200ec009402b8036003414c8019000204f4015802f105e006409e8001005600bc31b8937118e24d4485801b001a0fb4b56800b02263d547a083512b0500be31b89350036204400680010026099457196ad081e044c285832f005d006601f882f003100fe00d8811001a000400991ad1361009e000881115e2004a00cc81100022bc400c401b800e00045588811002620bc78140198026000400c801b235a003200dc03f0026001c006800100b600664178be68027000c0008ec90032000c213803f0026003401096ad004e044c14c85e500023afc295863704a224d449b89410e76) (ReplayFast.packedGroup 4 0x342c29f8d14803700740038003001200842e4801f0036343468d802329860052011c0031056004200fc0070042007c2e48007000600240208827002a259c2018c1b034a46b45bb4021800e000c68a401f8006343200ec0031b320004666400b8e5a002a00dc3ed00150016002806c802700142364011854e3b12007cec30002345a002c00f000a0004514400f95e6001615c8005002220cc00f4005803e009c009800f1366001401089a6801f007c010801f0052006c56d8533004e0214317800f003a008c05a808704ae46dc29d85588037009c2e88013290600144a08bbf003e00a40078021010e10c42179151022618bc00e8023016a10b412b8a41010a14cc00d8dfb02a646d45218771099646e2009c02b003e00a40138087086210bc58789c315fe02142999579126a250498a8bbf22a2044caed802114aa004c20c95fc805720ac00f4029810e10b404940058ba21014b0383191336205c39d82bb000a147c08982350c65009e00789d90002271200fca2900022bca007c00f010e10b4217801f1366283454b8af7238a2ba42cd80110b92001c51f934f15fe009c570874d15e5009e339865f02e2009a00fc00f000228b450291d7005a0004011801d005210b48e280910ce6197c00892d5003e24d44fa94b715ca28c402f8a08801f))) (q (ReplayFast.packedGroup 3 0x64012925f002a007c4aa8b76800b000400180211a36002400c802524be00543ec822f0036086c02080170016004c01380052786003460d40278006000468980211a361f6468785cf0a4e0572010c003105e004200cc0030022000400c882f1a35006600180110002008c68e801d080a1f6407c87ff0e16006439d9417290618dc2e7851f069e343a00cc0010006008c68e801d26321e1c3ec801100320eb44038405084227fc5018b732196205c49a82f91336520c31b8c1b11fa165c2e782371a1e0524a1786e116ee16fc0b2401f8436000400182bf12ce306a00dc01d0036000c004801f006e005200fc003000e) (q (ReplayFast.packedGroup 2 0x8c0028007003a00040018ec9001600340b48b98801b00040018ec11d9200142e480072aaa0072005c00300023b24002800703020072002c0031a1a000600180110006000400c80211a360094004925f002a1f640028d110016343c2e7807a80170064001800100164bd4689400b800600040108d1b0012) (ReplayFast.packedGroup 0 0x20024001800e8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41355 : (runProg 6 (evenMask 217) (s41355,get4 s41355 0) p41355).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [17] [40, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [18] [40, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [30] [40, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [54] [40, 46] 1 0 (by decide))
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
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 15] [40] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [17, 23] [40] 0 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6509 := (m.poolC false [24, 39] [40] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6607 := (m.poolC false [30, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  intro h16 h26 h27 h30 h46 h56 h64 h78 h87 h88 h91 h94 h96 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s41355 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3183 u30 30) u46 46),Z6036,(R u1 Z3 1)⟩,⟨Z616,(R (R Z4138 u26 26) u78 78),Z6949,Z616⟩,⟨(R u27 Z1578 27),Z4889,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u109 Z2321 109),Z5326,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z156,Z3439,(R Z6252 u16 16),Z156⟩,⟨Z927,Z4344,(R Z7356 u16 16),Z927⟩,⟨Z1856,Z5006,Z1856,Z1856⟩,⟨(R u49 Z2527 49),(R Z5471 u96 96),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z286,Z3654,Z6420,Z286⟩,⟨Z1099,Z4592,Z1099,Z1099⟩,⟨Z2006,(R Z5096 u78 78),Z2006,Z2006⟩,⟨(R u113 Z2719 113),(R Z5712 u96 96),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3868,Z6648,(R u65 Z437 65)⟩,⟨Z1347,(R Z4763 u78 78),Z1347,Z1347⟩,⟨Z2195,(R Z5204 u56 56),Z2195,Z2195⟩,⟨(R u113 Z2934 113),Z5806,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u128 Z3241 128),Z6102,(R u65 Z25 65)⟩,⟨(R Z665 u78 78),(R Z4172 u78 78),(R Z7062 u16 16),(R Z665 u78 78)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z4912 u78 78),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5374 u96 96),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z178,Z3496,(R Z6288 u16 16),Z178⟩,⟨Z992,(R Z4452 u26 26),Z7419,Z992⟩,⟨Z1889,Z5027,Z1889,Z1889⟩,⟨Z2574,Z5497,Z2574,Z2574⟩⟩,⟨⟨(R Z324 u23 23),Z3716,(R Z6472 u88 88),(R Z324 u23 23)⟩,⟨(R u94 Z1139 94),Z4652,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2050,(R Z5139 u78 78),Z2050,Z2050⟩,⟨Z2764,Z5736,Z2764,Z2764⟩⟩,⟨⟨Z488,Z3966,Z6725,Z488⟩,⟨(R u27 Z1373 27),Z4790,(R u27 Z1373 27),(R u27 Z1373 27)⟩,⟨(R u43 Z2222 43),(R Z5242 u26 26),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z2987 124),Z5842,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3322,Z6146,(R u1 Z43 1)⟩,⟨Z774,Z4220,(R Z7297 u16 16),Z774⟩,⟨Z1768,Z4935,Z1768,Z1768⟩,⟨Z2483,Z5402,Z2483,Z2483⟩⟩,⟨⟨(R u1 Z195 1),Z3548,Z6330,(R u1 Z195 1)⟩,⟨Z1009,Z4532,(R Z7661 u88 88),Z1009⟩,⟨Z1950,Z5050,Z1950,Z1950⟩,⟨Z2628,(R (R Z5611 u26 26) u96 96),Z2628,Z2628⟩⟩,⟨⟨Z356,Z3764,Z6537,Z356⟩,⟨(R (R u87 Z1197 87) u88 88),Z4704,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2082,(R Z5160 u78 78),Z2082,Z2082⟩,⟨(R (R Z2809 u23 23) u56 56),(R (R Z5757 u56 56) u96 96),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨(R u43 Z525 43),Z4046,Z6800,(R u43 Z525 43)⟩,⟨(R (R Z1460 u91 91) u96 96),(R (R Z4828 u26 26) u96 96),(R (R Z1460 u91 91) u96 96),(R (R Z1460 u91 91) u96 96)⟩,⟨(R u107 Z2239 107),(R (R Z5273 u56 56) u96 96),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u128 (R u124 Z3079 124) 128),Z5903,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3385,Z6194,(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4293,(R Z7328 u16 16),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u43 Z1801 43),Z4960,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2510 113),(R Z5438 u26 26),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z247,Z3593,Z6374,Z247⟩,⟨(R Z1041 u88 88),(R Z4560 u96 96),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1982,(R Z5073 u78 78),Z1982,Z1982⟩,⟨(R u124 Z2671 124),(R Z5636 u26 26),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z384,Z3818,Z6608,Z384⟩,⟨Z1287,Z4740,Z1287,Z1287⟩,⟨Z2100,(R Z5182 u78 78),Z2100,Z2100⟩,⟨Z2867,(R Z5778 u96 96),Z2867,Z2867⟩⟩,⟨⟨(R Z590 u16 16),Z4100,(R Z6917 u16 16),(R Z590 u16 16)⟩,⟨(R u94 Z1498 94),(R Z4861 u96 96),(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z5301,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u45 Z3117 45),Z5986,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u128 (R u94 Z3197 94) 128),Z6052,(R u1 Z9 1)⟩,⟨(R u45 Z625 45),(R Z4148 u78 78),(R Z6976 u88 88),(R u45 Z625 45)⟩,⟨(R u27 Z1585 27),(R Z4894 u56 56),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u109 Z2325 109),(R Z5346 u26 26),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z161,Z3455,(R Z6264 u16 16),Z161⟩,⟨Z933,Z4362,(R Z7372 u16 16),Z933⟩,⟨Z1863,Z5011,Z1863,Z1863⟩,⟨(R u49 Z2531 49),Z5479,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3677,Z6434,(R Z295 u78 78)⟩,⟨Z1107,(R Z4608 u56 56),Z1107,Z1107⟩,⟨Z2018,(R Z5101 u78 78),Z2018,Z2018⟩,⟨Z2731,Z5719,Z2731,Z2731⟩⟩,⟨⟨Z455,Z3876,Z6662,Z455⟩,⟨(R u94 Z1352 94),Z4768,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2203,Z5211,Z2203,Z2203⟩,⟨Z2952,Z5822,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u128 Z3292 128),Z6110,(R u65 Z30 65)⟩,⟨(R (R (R Z695 u16 16) u30 30) u46 46),(R (R Z4176 u56 56) u78 78),(R Z7175 u16 16),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z4917 u56 56) u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5380 u96 96),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z182,Z3505,Z6300,Z182⟩,⟨Z996,(R Z4464 u26 26),Z7448,Z996⟩,⟨(R u45 Z1905 45),Z5034,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2587 49),Z5502,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u87 Z332 87),Z3733,(R Z6484 u88 88),(R u87 Z332 87)⟩,⟨(R u87 Z1185 87),Z4672,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2056,(R Z5146 u78 78),Z2056,Z2056⟩,⟨Z2773,Z5741,Z2773,Z2773⟩⟩,⟨⟨Z500,Z3992,(R Z6748 u16 16),Z500⟩,⟨(R u27 Z1385 27),(R Z4795 u56 56),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u107 Z2226 107),(R Z5258 u96 96),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2992,(R Z5853 u56 56),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3328,Z6154,(R u65 Z63 65)⟩,⟨Z810,Z4236,(R Z7303 u16 16),Z810⟩,⟨Z1772,Z4941,Z1772,Z1772⟩,⟨(R u49 Z2493 49),Z5407,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3555,Z6338,(R u1 Z206 1)⟩,⟨Z1023,(R Z4538 u56 56),Z7818,Z1023⟩,⟨Z1959,(R Z5057 u78 78),Z1959,Z1959⟩,⟨(R Z2652 u60 60),(R (R Z5616 u26 26) u96 96),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z363,Z3773,Z6546,Z363⟩,⟨Z1213,(R Z4716 u56 56),Z1213,Z1213⟩,⟨Z2087,(R Z5166 u78 78),Z2087,Z2087⟩,⟨Z2819,(R Z5763 u96 96),Z2819,Z2819⟩⟩,⟨⟨(R u107 Z542 107),Z4060,Z6833,(R u107 Z542 107)⟩,⟨Z1479,(R Z4833 u26 26),Z1479,Z1479⟩,⟨(R u43 Z2243 43),(R Z5281 u56 56),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z5956,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3394,Z6214,(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4300 u56 56),(R (R Z7333 u16 16) u88 88),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1818 107),Z4965,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2514 113),(R Z5454 u96 96),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z261,Z3614,Z6382,Z261⟩,⟨(R Z1064 u23 23),(R Z4568 u96 96),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1986,(R Z5080 u78 78),Z1986,Z1986⟩,⟨Z2677,(R Z5641 u26 26),Z2677,Z2677⟩⟩,⟨⟨Z392,Z3825,Z6616,Z392⟩,⟨Z1305,Z4746,Z1305,Z1305⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R Z5188 u56 56) u78 78),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2872,(R (R Z5784 u56 56) u96 96),Z2872,Z2872⟩⟩,⟨⟨Z596,(R Z4107 u56 56),(R Z6922 u16 16),Z596⟩,⟨(R u94 Z1550 94),(R Z4866 u96 96),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u45 Z2308 45),Z5306,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u109 Z3141 109),Z5998,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3211,Z6070,(R u1 Z16 1)⟩,⟨(R u45 Z633 45),(R Z4164 u78 78),Z7010,(R u45 Z633 45)⟩,⟨(R u87 Z1613 87),(R Z4900 u56 56),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2356 109),(R Z5351 u26 26),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z166,Z3462,(R Z6270 u16 16),Z166⟩,⟨(R Z959 u23 23),(R (R Z4429 u26 26) u96 96),(R Z7384 u16 16),(R Z959 u23 23)⟩,⟨Z1879,(R Z5015 u96 96),Z1879,Z1879⟩,⟨(R u113 Z2551 113),(R Z5484 u56 56),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3688,(R Z6450 u88 88),(R Z299 u78 78)⟩,⟨(R Z1116 u30 30),Z4624,(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨Z2038,(R (R Z5119 u26 26) u78 78),Z2038,Z2038⟩,⟨Z2751,Z5724,Z2751,Z2751⟩⟩,⟨⟨Z466,Z3880,Z6678,Z466⟩,⟨(R u27 Z1362 27),Z4778,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u43 Z2210 43),Z5217,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z2971 u26 26),Z5827,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩⟩,⟨⟨⟨Z35,(R u128 (R u124 Z3302 124) 128),(R Z6124 u88 88),Z35⟩,⟨(R Z746 u16 16),(R Z4188 u78 78),(R Z7182 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z4922,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2456 u46 46) u64 64),Z5391,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩⟩,⟨⟨Z187,Z3521,Z6308,Z187⟩,⟨Z1001,(R Z4514 u96 96),(R Z7507 u88 88),Z1001⟩,⟨(R u109 Z1925 109),Z5040,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2603 113),(R (R Z5598 u26 26) u96 96),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3741,Z6506,(R u87 Z340 87)⟩,⟨(R u87 Z1189 87),(R Z4680 u56 56),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2064,(R (R Z5150 u78 78) u96 96),Z2064,Z2064⟩,⟨Z2782,Z5746,Z2782,Z2782⟩⟩,⟨⟨(R Z507 u78 78),(R Z4010 u96 96),(R (R Z6767 u16 16) u88 88),(R Z507 u78 78)⟩,⟨(R u27 Z1419 27),Z4802,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u107 Z2230 107),(R Z5264 u56 56),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3016 43),(R Z5859 u56 56),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3353,(R Z6172 u16 16),(R u65 Z67 65)⟩,⟨(R Z825 u78 78),Z4248,(R Z7315 u16 16),(R Z825 u78 78)⟩,⟨Z1778,Z4946,Z1778,Z1778⟩,⟨(R u49 Z2499 49),(R Z5413 u56 56),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3561,Z6350,(R u65 Z226 65)⟩,⟨Z1030,Z4546,Z1030,Z1030⟩,⟨(R Z1967 u46 46),(R (R Z5063 u78 78) u96 96),(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨Z2660,(R Z5623 u26 26),Z2660,Z2660⟩⟩,⟨⟨(R Z374 u16 16),Z3795,Z6556,(R Z374 u16 16)⟩,⟨(R (R Z1223 u23 23) u56 56),(R Z4720 u56 56),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2091,(R Z5172 u78 78),Z2091,Z2091⟩,⟨(R u87 Z2823 87),(R Z5768 u96 96),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u107 Z556 107),Z4080,Z6863,(R u107 Z556 107)⟩,⟨(R Z1488 u30 30),(R Z4849 u96 96),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u43 Z2249 43),(R Z5288 u56 56),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u128 (R u124 Z3096 124) 128),(R Z5966 u16 16),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3412,Z6226,(R u65 Z128 65)⟩,⟨Z906,Z4310,(R (R Z7338 u16 16) u88 88),Z906⟩,⟨Z1837,(R Z4985 u26 26),Z1837,Z1837⟩,⟨(R u113 Z2518 113),Z5462,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z268,Z3619,Z6390,Z268⟩,⟨(R u87 Z1071 87),(R (R Z4574 u56 56) u96 96),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1990,(R Z5086 u78 78),Z1990,Z1990⟩,⟨(R u49 Z2688 49),(R Z5646 u26 26),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z401,Z3843,Z6624,Z401⟩,⟨Z1337,(R Z4751 u78 78),Z1337,Z1337⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5195 u26 26),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u128 Z2880 128),(R Z5792 u56 56),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z606,Z4118,(R Z6927 u16 16),Z606⟩,⟨(R (R u94 (R Z1566 u78 78) 94) u96 96),Z4874,(R (R u94 (R Z1566 u78 78) 94) u96 96),(R (R u94 (R Z1566 u78 78) 94) u96 96)⟩,⟨(R (R u45 Z2312 45) u46 46),(R Z5314 u26 26),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨(R u109 Z3150 109),Z6008,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3236 u64 64),Z6080,(R u65 Z21 65)⟩,⟨(R u109 Z659 109),(R Z4168 u78 78),(R (R Z7056 u16 16) u88 88),(R u109 Z659 109)⟩,⟨Z1630,(R Z4906 u78 78),Z1630,Z1630⟩,⟨(R u109 Z2361 109),(R Z5369 u56 56),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z174,Z3489,(R Z6278 u16 16),Z174⟩,⟨(R Z986 u91 91),(R Z4444 u26 26),Z7401,(R Z986 u91 91)⟩,⟨Z1885,(R Z5020 u96 96),Z1885,Z1885⟩,⟨(R u113 Z2555 113),Z5492,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z307,Z3710,(R Z6464 u88 88),Z307⟩,⟨(R u94 Z1129 94),(R Z4636 u56 56),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z2046,(R (R (R Z5123 u26 26) u56 56) u78 78),Z2046,Z2046⟩,⟨(R Z2757 u56 56),Z5731,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z480 u26 26),Z3884,Z6694,(R Z480 u26 26)⟩,⟨(R u27 Z1366 27),Z4784,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u43 Z2216 43),(R (R Z5237 u26 26) u96 96),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2982,(R Z5833 u56 56),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3318,Z6132,(R u1 Z39 1)⟩,⟨Z753,Z4210,Z7266,Z753⟩,⟨Z1746,Z4929,Z1746,Z1746⟩,⟨(R u128 Z2475 128),Z5396,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z191,Z3528,Z6320,Z191⟩,⟨Z1005,Z4522,Z7593,Z1005⟩,⟨Z1939,Z5045,Z1939,Z1939⟩,⟨(R u113 Z2614 113),(R Z5607 u26 26),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3760,Z6518,(R u87 Z346 87)⟩,⟨(R u87 Z1193 87),Z4692,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2077,(R (R Z5155 u78 78) u96 96),Z2077,Z2077⟩,⟨Z2786,(R Z5753 u96 96),Z2786,Z2786⟩⟩,⟨⟨(R Z511 u78 78),Z4032,(R Z6775 u16 16),(R Z511 u78 78)⟩,⟨Z1453,(R Z4809 u56 56),Z1453,Z1453⟩,⟨(R u107 Z2235 107),(R Z5269 u96 96),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z5868,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3373,Z6182,(R u65 Z71 65)⟩,⟨(R (R Z829 u78 78) u96 96),Z4270,(R Z7322 u16 16),(R (R Z829 u78 78) u96 96)⟩,⟨Z1782,Z4951,Z1782,Z1782⟩,⟨(R u113 Z2506 113),(R (R Z5433 u26 26) u96 96),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3581,Z6362,(R u65 Z233 65)⟩,⟨(R Z1037 u88 88),Z4552,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1975,(R Z5068 u78 78),Z1975,Z1975⟩,⟨(R u124 Z2665 124),(R (R Z5628 u26 26) u56 56),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R Z379 u16 16),Z3811,Z6604,(R Z379 u16 16)⟩,⟨Z1254,Z4734,Z1254,Z1254⟩,⟨Z2095,(R Z5177 u78 78),Z2095,Z2095⟩,⟨(R u87 Z2831 87),(R Z5773 u96 96),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z579,(R Z4084 u96 96),Z6872,Z579⟩,⟨Z1492,Z4857,Z1492,Z1492⟩,⟨(R u124 (R u107 Z2271 107) 124),Z5296,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u45 Z3108 45),Z5974,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨Z147,Z3420,(R Z6242 u16 16),Z147⟩,⟨Z921,(R Z4330 u96 96),(R Z7345 u16 16),Z921⟩,⟨Z1849,(R Z4990 u26 26),Z1849,Z1849⟩,⟨(R u49 Z2523 49),(R Z5466 u96 96),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z276,Z3635,(R Z6404 u88 88),Z276⟩,⟨Z1093,(R Z4585 u96 96),Z1093,Z1093⟩,⟨Z1994,(R (R Z5092 u78 78) u96 96),Z1994,Z1994⟩,⟨(R u113 Z2708 113),(R Z5708 u96 96),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z405 u88 88),Z3849,Z6638,(R Z405 u88 88)⟩,⟨Z1341,(R Z4757 u78 78),Z1341,Z1341⟩,⟨Z2175,Z5200,Z2175,Z2175⟩,⟨(R u49 Z2902 49),(R Z5798 u56 56),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z612,(R Z4128 u78 78),Z6933,Z612⟩,⟨Z1572,Z4882,Z1572,Z1572⟩,⟨(R u109 Z2316 109),Z5321,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3163,Z6016,Z3163,Z3163⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z6040 u16 16),(R u1 Z4 1)⟩,⟨Z617,(R (R Z4139 u26 26) u78 78),(R Z6959 u88 88),Z617⟩,⟨(R u27 Z1579 27),(R Z4890 u56 56),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u109 Z2322 109),(R (R Z5342 u26 26) u96 96),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z158,Z3451,(R Z6254 u16 16),Z158⟩,⟨Z930,Z4352,(R Z7357 u16 16),Z930⟩,⟨Z1858,Z5007,Z1858,Z1858⟩,⟨(R u49 Z2528 49),(R Z5472 u96 96),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z289,Z3665,Z6422,Z289⟩,⟨Z1101,Z4596,Z1101,Z1101⟩,⟨Z2012,(R Z5097 u78 78),Z2012,Z2012⟩,⟨(R u113 Z2720 113),(R (R Z5713 u56 56) u96 96),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3873,Z6654,(R u65 Z440 65)⟩,⟨Z1348,(R (R Z4764 u56 56) u78 78),Z1348,Z1348⟩,⟨Z2199,Z5206,Z2199,Z2199⟩,⟨(R u113 Z2937 113),Z5810,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u128 Z3246 128),(R Z6105 u16 16),(R u65 Z27 65)⟩,⟨Z676,(R (R Z4173 u56 56) u78 78),(R Z7063 u16 16),Z676⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z4913 u78 78),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5376 u96 96),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z179,Z3498,Z6294,Z179⟩,⟨Z993,(R Z4461 u26 26),(R Z7424 u88 88),Z993⟩,⟨Z1890,Z5028,Z1890,Z1890⟩,⟨Z2575,Z5498,Z2575,Z2575⟩⟩,⟨⟨Z328,Z3718,(R Z6476 u88 88),Z328⟩,⟨Z1140,Z4656,Z1140,Z1140⟩,⟨Z2051,(R Z5142 u78 78),Z2051,Z2051⟩,⟨Z2770,Z5737,Z2770,Z2770⟩⟩,⟨⟨Z489,Z3976,Z6727,Z489⟩,⟨(R u27 Z1374 27),Z4791,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u43 Z2223 43),(R (R Z5243 u26 26) u56 56),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 Z2988 124),(R Z5843 u56 56),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3324,Z6148,(R u1 Z44 1)⟩,⟨Z775,Z4224,(R Z7299 u16 16),Z775⟩,⟨Z1769,Z4936,Z1769,Z1769⟩,⟨(R u49 Z2490 49),Z5403,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3550,Z6332,(R u1 Z199 1)⟩,⟨Z1017,Z4534,Z7706,Z1017⟩,⟨Z1953,(R Z5052 u56 56),Z1953,Z1953⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z5612 u26 26) u96 96),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z357,Z3765,Z6538,Z357⟩,⟨(R (R u87 Z1198 87) u88 88),Z4706,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2084,(R (R Z5161 u56 56) u78 78),Z2084,Z2084⟩,⟨(R (R Z2810 u23 23) u56 56),(R Z5759 u96 96),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),Z4048,Z6812,(R u43 (R u27 Z528 27) 43)⟩,⟨Z1466,(R Z4829 u26 26),Z1466,Z1466⟩,⟨(R u107 Z2240 107),(R Z5275 u96 96),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z5923,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3388,Z6202,(R u1 Z99 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4294,(R Z7329 u16 16),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u43 Z1802 43),Z4961,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2511 113),(R (R Z5439 u26 26) u56 56),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z249,Z3594,Z6376,Z249⟩,⟨Z1042,(R Z4562 u96 96),Z1042,Z1042⟩,⟨Z1983,(R (R Z5075 u26 26) u78 78),Z1983,Z1983⟩,⟨(R u124 Z2672 124),(R Z5637 u26 26),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z386,Z3820,Z6610,Z386⟩,⟨(R Z1301 u91 91),(R Z4741 u96 96),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨Z2101,(R (R Z5183 u56 56) u78 78),Z2101,Z2101⟩,⟨(R u128 Z2868 128),(R (R Z5779 u56 56) u96 96),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R Z591 u16 16),Z4104,(R Z6919 u16 16),(R Z591 u16 16)⟩,⟨(R u94 Z1500 94),(R Z4862 u96 96),(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u107 Z2277 107),Z5302,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u45 Z3119 45),Z5988,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u128 (R u94 Z3199 94) 128),(R Z6056 u88 88),(R u1 Z11 1)⟩,⟨(R u45 Z627 45),(R (R Z4150 u78 78) u96 96),(R Z6978 u88 88),(R u45 Z627 45)⟩,⟨Z1588,Z4896,Z1588,Z1588⟩,⟨(R u109 Z2326 109),(R Z5347 u26 26),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z162,Z3456,(R Z6266 u16 16),Z162⟩,⟨Z934,Z4364,(R Z7374 u16 16),Z934⟩,⟨Z1869,(R Z5012 u96 96),Z1869,Z1869⟩,⟨(R u49 Z2532 49),Z5480,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z296,Z3680,Z6436,Z296⟩,⟨Z1108,Z4616,Z1108,Z1108⟩,⟨Z2020,(R (R Z5116 u26 26) u78 78),Z2020,Z2020⟩,⟨Z2734,Z5720,Z2734,Z2734⟩⟩,⟨⟨Z459,Z3877,Z6664,Z459⟩,⟨Z1353,Z4769,Z1353,Z1353⟩,⟨Z2204,(R Z5212 u96 96),Z2204,Z2204⟩,⟨Z2963,Z5823,Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u128 (R u124 Z3295 124) 128),Z6112,(R u65 Z31 65)⟩,⟨(R (R Z696 u30 30) u46 46),(R Z4182 u78 78),(R (R Z7176 u16 16) u88 88),(R (R Z696 u30 30) u46 46)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z4919 u78 78),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5381 u96 96),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z184,Z3506,(R Z6301 u88 88),Z184⟩,⟨Z998,(R Z4466 u26 26),Z7449,Z998⟩,⟨Z1913,Z5035,Z1913,Z1913⟩,⟨(R u49 Z2588 49),(R Z5504 u56 56),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u87 Z334 87),Z3735,Z6494,(R u87 Z334 87)⟩,⟨(R u87 Z1186 87),Z4674,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2058,(R Z5147 u78 78),Z2058,Z2058⟩,⟨Z2774,Z5742,Z2774,Z2774⟩⟩,⟨⟨Z501,(R Z3998 u26 26),Z6758,Z501⟩,⟨(R u27 Z1386 27),Z4797,(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u107 Z2227 107),Z5260,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2997,Z5855,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3339,Z6156,(R u65 Z64 65)⟩,⟨Z812,(R Z4238 u56 56),(R Z7307 u16 16),Z812⟩,⟨Z1773,(R Z4942 u96 96),Z1773,Z1773⟩,⟨(R u49 Z2495 49),(R Z5408 u56 56),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3557,Z6340,(R u1 Z213 1)⟩,⟨Z1024,(R Z4539 u56 56),Z1024,Z1024⟩,⟨Z1962,(R Z5058 u78 78),Z1962,Z1962⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z5618 u26 26),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z365,Z3774,Z6550,Z365⟩,⟨Z1215,(R Z4717 u56 56),Z1215,Z1215⟩,⟨Z2088,(R (R Z5168 u56 56) u78 78),Z2088,Z2088⟩,⟨(R u87 Z2820 87),(R (R Z5764 u56 56) u96 96),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u107 Z545 107),Z4064,Z6840,(R u107 Z545 107)⟩,⟨Z1483,(R (R Z4834 u26 26) u56 56),Z1483,Z1483⟩,⟨(R u43 Z2244 43),Z5283,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z5958,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3395,Z6218,(R u65 Z118 65)⟩,⟨Z883,Z4306,(R (R Z7335 u16 16) u88 88),Z883⟩,⟨(R u107 Z1819 107),(R Z4980 u26 26),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2515 113),Z5456,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z262,Z3615,Z6384,Z262⟩,⟨(R Z1065 u23 23),(R Z4570 u96 96),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1987,(R Z5082 u78 78),Z1987,Z1987⟩,⟨Z2681,(R Z5642 u26 26),Z2681,Z2681⟩⟩,⟨⟨Z394,Z3830,Z6618,Z394⟩,⟨(R Z1306 u91 91),(R Z4747 u56 56),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5189 u56 56) u78 78),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u128 Z2874 128),(R (R Z5785 u56 56) u96 96),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z602,(R Z4108 u56 56),(R Z6924 u16 16),Z602⟩,⟨(R u94 Z1552 94),(R Z4867 u96 96),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u45 Z2309 45),(R Z5308 u56 56),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 Z3143 109),Z6000,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3232 u64 64),Z6072,(R u1 Z18 1)⟩,⟨(R u45 Z634 45),(R Z4165 u78 78),Z7012,(R u45 Z634 45)⟩,⟨Z1614,Z4903,Z1614,Z1614⟩,⟨(R u109 Z2357 109),(R Z5363 u96 96),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z167,Z3465,(R Z6272 u16 16),Z167⟩,⟨(R u87 Z968 87),(R (R Z4430 u26 26) u96 96),(R Z7385 u16 16),(R u87 Z968 87)⟩,⟨Z1880,(R Z5016 u96 96),Z1880,Z1880⟩,⟨(R u113 Z2552 113),Z5486,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z300,Z3694,(R Z6452 u88 88),Z300⟩,⟨(R u94 Z1126 94),Z4626,(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z2041,(R (R Z5120 u26 26) u78 78),Z2041,Z2041⟩,⟨Z2754,Z5726,Z2754,Z2754⟩⟩,⟨⟨Z470,Z3881,Z6682,Z470⟩,⟨(R u27 Z1363 27),(R Z4780 u56 56),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u43 Z2212 43),(R Z5218 u56 56),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 Z2975 124),(R Z5828 u56 56),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u128 (R u124 Z3307 124) 128),Z6126,(R u1 Z36 1)⟩,⟨(R Z747 u16 16),Z4190,(R Z7183 u16 16),(R Z747 u16 16)⟩,⟨Z1731,(R Z4924 u26 26),Z1731,Z1731⟩,⟨(R (R Z2457 u16 16) u46 46),Z5392,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩⟩,⟨⟨Z188,Z3522,Z6310,Z188⟩,⟨Z1002,(R Z4515 u96 96),Z7523,Z1002⟩,⟨(R u109 Z1930 109),Z5041,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2604 113),(R Z5603 u26 26),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3756,Z6509,(R u87 Z342 87)⟩,⟨(R u87 Z1190 87),Z4686,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2067,(R (R Z5151 u78 78) u96 96),Z2067,Z2067⟩,⟨Z2783,(R Z5748 u56 56),Z2783,Z2783⟩⟩,⟨⟨(R Z508 u78 78),(R Z4012 u96 96),(R Z6769 u16 16),(R Z508 u78 78)⟩,⟨(R u27 Z1421 27),(R Z4803 u96 96),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u107 Z2232 107),Z5266,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 (R u27 Z3018 27) 43),Z5862,(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3357,Z6174,(R u65 Z68 65)⟩,⟨(R (R Z826 u78 78) u96 96),Z4250,(R Z7317 u16 16),(R (R Z826 u78 78) u96 96)⟩,⟨Z1779,Z4947,Z1779,Z1779⟩,⟨(R u49 Z2500 49),(R Z5414 u56 56),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3572,(R Z6354 u88 88),(R u65 Z227 65)⟩,⟨Z1031,Z4547,Z1031,Z1031⟩,⟨(R Z1968 u46 46),(R Z5064 u78 78),(R Z1968 u46 46),(R Z1968 u46 46)⟩,⟨Z2661,(R Z5624 u26 26),Z2661,Z2661⟩⟩,⟨⟨(R Z375 u16 16),Z3799,Z6558,(R Z375 u16 16)⟩,⟨(R (R Z1224 u23 23) u56 56),Z4730,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2092,(R Z5173 u78 78),Z2092,Z2092⟩,⟨Z2827,(R Z5769 u96 96),Z2827,Z2827⟩⟩,⟨⟨(R Z559 u91 91),(R Z4081 u96 96),Z6869,(R Z559 u91 91)⟩,⟨(R Z1489 u30 30),Z4853,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u43 Z2251 43),Z5290,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 Z3098 124),(R Z5968 u16 16),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3415,(R Z6234 u16 16),(R u65 Z130 65)⟩,⟨(R Z907 u26 26),Z4311,(R (R Z7339 u16 16) u88 88),(R Z907 u26 26)⟩,⟨Z1840,(R Z4986 u26 26),Z1840,Z1840⟩,⟨(R u113 Z2520 113),Z5463,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z270,Z3620,Z6394,Z270⟩,⟨(R u87 Z1072 87),(R (R Z4576 u56 56) u96 96),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1991,(R Z5087 u78 78),Z1991,Z1991⟩,⟨(R u49 Z2693 49),(R (R Z5648 u26 26) u56 56),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z402 u88 88),Z3845,Z6632,(R Z402 u88 88)⟩,⟨(R u94 Z1338 94),(R Z4752 u78 78),(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5197,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u128 Z2883 128),Z5795,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z607,Z4120,(R Z6928 u16 16),Z607⟩,⟨(R (R u94 (R Z1568 u78 78) 94) u96 96),Z4875,(R (R u94 (R Z1568 u78 78) 94) u96 96),(R (R u94 (R Z1568 u78 78) 94) u96 96)⟩,⟨(R u109 Z2313 109),Z5316,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 Z3151 109),Z6010,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3237,Z6084,(R u65 Z22 65)⟩,⟨(R u109 Z660 109),(R Z4169 u78 78),(R Z7058 u16 16),(R u109 Z660 109)⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z4908 u26 26) u78 78),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u109 Z2363 109),Z5371,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z175,Z3491,(R Z6280 u16 16),Z175⟩,⟨Z989,(R Z4449 u26 26),Z7406,Z989⟩,⟨Z1886,Z5023,Z1886,Z1886⟩,⟨(R u113 Z2556 113),Z5493,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z309,Z3712,(R Z6466 u88 88),Z309⟩,⟨(R u94 Z1130 94),Z4644,(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z2047,(R (R Z5125 u26 26) u78 78),Z2047,Z2047⟩,⟨(R Z2760 u56 56),Z5732,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R Z483 u26 26),Z3885,Z6696,(R Z483 u26 26)⟩,⟨(R u27 Z1367 27),(R Z4786 u26 26),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u43 Z2217 43),(R Z5238 u26 26),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u124 Z2984 124),(R Z5834 u56 56),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3319,Z6138,(R u1 Z40 1)⟩,⟨Z758,Z4212,(R Z7293 u16 16),Z758⟩,⟨Z1754,Z4931,Z1754,Z1754⟩,⟨(R u128 Z2477 128),Z5397,(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨Z192,Z3545,Z6322,Z192⟩,⟨Z1006,Z4524,(R Z7637 u88 88),Z1006⟩,⟨Z1943,Z5046,Z1943,Z1943⟩,⟨(R u113 Z2616 113),(R (R Z5608 u26 26) u96 96),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z348,Z3761,Z6520,Z348⟩,⟨(R u87 Z1194 87),(R Z4694 u56 56),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2078,(R (R Z5156 u78 78) u96 96),Z2078,Z2078⟩,⟨Z2787,(R Z5754 u96 96),Z2787,Z2787⟩⟩,⟨⟨Z512,(R Z4034 u56 56),Z6783,Z512⟩,⟨(R u124 Z1454 124),Z4811,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u107 Z2236 107),(R Z5270 u96 96),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z5871 u56 56),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩,⟨⟨⟨Z87,Z3375,(R Z6186 u88 88),Z87⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4276 u96 96),(R Z7325 u16 16),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1784,(R Z4953 u26 26),Z1784,Z1784⟩,⟨(R u113 Z2507 113),(R Z5435 u26 26),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3585,Z6364,(R u65 Z237 65)⟩,⟨(R Z1038 u88 88),(R Z4556 u96 96),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1976,(R (R Z5069 u56 56) u78 78),Z1976,Z1976⟩,⟨Z2666,(R Z5631 u26 26),Z2666,Z2666⟩⟩,⟨⟨Z380,Z3813,Z6605,Z380⟩,⟨(R u27 Z1267 27),Z4735,(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨Z2096,(R Z5178 u78 78),Z2096,Z2096⟩,⟨(R u87 Z2832 87),(R Z5774 u96 96),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R Z586 u16 16),Z4088,Z6897,(R Z586 u16 16)⟩,⟨(R u94 Z1493 94),Z4858,(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u107 Z2272 107),Z5297,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u45 Z3111 45),Z5978,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨Z149,Z3432,(R Z6244 u16 16),Z149⟩,⟨Z923,(R Z4331 u96 96),(R Z7349 u16 16),Z923⟩,⟨Z1850,(R Z5002 u96 96),Z1850,Z1850⟩,⟨(R u49 Z2524 49),(R Z5467 u96 96),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z277,Z3637,Z6406,Z277⟩,⟨Z1095,(R Z4586 u96 96),Z1095,Z1095⟩,⟨Z1995,(R Z5093 u78 78),Z1995,Z1995⟩,⟨(R u113 Z2713 113),(R Z5709 u96 96),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z406,Z3854,Z6640,Z406⟩,⟨(R u94 Z1344 94),(R (R Z4758 u78 78) u96 96),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R Z2176 u46 46),Z5201,(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨Z2916,Z5801,Z2916,Z2916⟩⟩,⟨⟨Z613,(R Z4130 u78 78),(R Z6934 u88 88),Z613⟩,⟨(R u27 Z1573 27),Z4884,(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u109 Z2317 109),Z5322,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6018,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u94 Z3193 94),Z6044,(R u1 Z5 1)⟩,⟨Z618,(R (R Z4140 u26 26) u78 78),Z6961,Z618⟩,⟨Z1582,Z4892,Z1582,Z1582⟩,⟨(R u109 Z2323 109),(R Z5344 u26 26),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z159,Z3452,(R Z6256 u16 16),Z159⟩,⟨Z931,(R Z4354 u56 56),(R Z7370 u16 16),Z931⟩,⟨Z1859,(R Z5008 u56 56),Z1859,Z1859⟩,⟨(R u49 Z2529 49),Z5473,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z292,Z3672,Z6426,Z292⟩,⟨Z1102,Z4600,Z1102,Z1102⟩,⟨Z2015,(R (R Z5098 u56 56) u78 78),Z2015,Z2015⟩,⟨(R u113 Z2725 113),(R Z5715 u96 96),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3874,Z6656,(R u65 Z446 65)⟩,⟨(R u94 Z1350 94),(R Z4766 u78 78),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨Z2201,Z5207,Z2201,Z2201⟩,⟨Z2942,(R Z5813 u56 56),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3263,(R Z6106 u16 16),(R u65 Z28 65)⟩,⟨(R (R Z693 u16 16) u46 46),(R (R Z4174 u56 56) u78 78),Z7088,(R (R Z693 u16 16) u46 46)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z4915 u78 78),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5377 u96 96),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z180,Z3500,Z6296,Z180⟩,⟨Z994,(R Z4462 u26 26),(R Z7429 u88 88),Z994⟩,⟨(R u45 Z1892 45),Z5030,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2576 49),(R Z5499 u56 56),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u87 Z329 87),Z3719,(R Z6478 u88 88),(R u87 Z329 87)⟩,⟨(R u94 Z1141 94),(R Z4660 u56 56),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2053,(R Z5143 u78 78),Z2053,Z2053⟩,⟨Z2771,Z5738,Z2771,Z2771⟩⟩,⟨⟨Z495,(R Z3980 u78 78),(R Z6732 u16 16),Z495⟩,⟨(R u27 Z1383 27),Z4793,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u43 Z2224 43),(R Z5245 u26 26),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2989,Z5846,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3325,Z6150,(R u1 Z45 1)⟩,⟨Z776,Z4228,(R Z7301 u16 16),Z776⟩,⟨Z1770,Z4937,Z1770,Z1770⟩,⟨(R u49 Z2491 49),(R Z5404 u56 56),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3551,Z6334,(R u1 Z200 1)⟩,⟨Z1018,Z4536,Z7750,Z1018⟩,⟨Z1955,(R Z5053 u56 56),Z1955,Z1955⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R (R Z5613 u26 26) u56 56) u96 96),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z359,Z3767,Z6540,Z359⟩,⟨(R (R u87 Z1199 87) u88 88),Z4708,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2085,(R Z5163 u78 78),Z2085,Z2085⟩,⟨Z2816,(R Z5760 u96 96),Z2816,Z2816⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z4052 u78 78),(R Z6819 u88 88),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1477,(R Z4830 u26 26),Z1477,Z1477⟩,⟨(R u107 Z2241 107),(R Z5276 u96 96),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z5943,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3392,Z6204,(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4295,(R Z7330 u16 16),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u43 Z1804 43),(R Z4962 u56 56),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u113 Z2512 113),(R Z5441 u26 26),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z256,Z3595,Z6378,Z256⟩,⟨Z1062,(R Z4564 u96 96),Z1062,Z1062⟩,⟨Z1984,(R Z5077 u78 78),Z1984,Z1984⟩,⟨Z2673,(R Z5638 u26 26),Z2673,Z2673⟩⟩,⟨⟨Z388,Z3821,Z6612,Z388⟩,⟨(R Z1302 u91 91),Z4743,(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2102,(R Z5185 u78 78),Z2102,Z2102⟩,⟨Z2869,(R Z5781 u96 96),Z2869,Z2869⟩⟩,⟨⟨Z592,(R Z4105 u56 56),(R (R Z6920 u16 16) u88 88),Z592⟩,⟨(R u94 Z1501 94),(R Z4863 u96 96),(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z5303 u56 56),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u45 Z3121 45),Z5990,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u94 Z3202 94),Z6062,(R u1 Z12 1)⟩,⟨(R u45 Z628 45),(R (R Z4152 u78 78) u96 96),Z6988,(R u45 Z628 45)⟩,⟨(R u27 Z1591 27),Z4897,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u109 Z2327 109),(R (R Z5348 u26 26) u56 56),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z164,Z3458,(R Z6268 u16 16),Z164⟩,⟨Z936,Z4368,(R Z7377 u16 16),Z936⟩,⟨Z1875,(R Z5013 u96 96),Z1875,Z1875⟩,⟨(R u113 Z2549 113),Z5481,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3682,Z6438,(R Z297 u78 78)⟩,⟨Z1111,Z4618,Z1111,Z1111⟩,⟨Z2021,(R (R (R Z5117 u26 26) u78 78) u96 96),Z2021,Z2021⟩,⟨Z2742,(R Z5721 u56 56),Z2742,Z2742⟩⟩,⟨⟨Z460,Z3878,Z6674,Z460⟩,⟨Z1357,(R Z4771 u26 26),Z1357,Z1357⟩,⟨Z2205,Z5214,Z2205,Z2205⟩,⟨(R (R Z2968 u26 26) u60 60),(R Z5824 u56 56),(R (R Z2968 u26 26) u60 60),(R (R Z2968 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 (R u124 Z3296 124) 128),Z6114,(R u65 Z32 65)⟩,⟨(R (R (R Z697 u16 16) u30 30) u46 46),(R Z4184 u78 78),(R Z7178 u16 16),(R (R (R Z697 u16 16) u30 30) u46 46)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z4920 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5384,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z185,Z3517,(R Z6304 u88 88),Z185⟩,⟨Z999,(R Z4468 u26 26),Z7474,Z999⟩,⟨(R u109 Z1918 109),Z5036,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2591 49),(R Z5505 u56 56),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z335,Z3737,Z6502,Z335⟩,⟨(R u87 Z1187 87),Z4676,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2060,(R (R Z5148 u78 78) u96 96),Z2060,Z2060⟩,⟨Z2776,(R Z5743 u56 56),Z2776,Z2776⟩⟩,⟨⟨Z505,(R Z4000 u26 26),(R Z6764 u16 16),Z505⟩,⟨Z1413,Z4798,Z1413,Z1413⟩,⟨(R u107 Z2228 107),Z5262,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2999,Z5856,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3351,Z6158,(R u65 Z65 65)⟩,⟨Z821,(R Z4240 u56 56),(R (R Z7308 u16 16) u88 88),Z821⟩,⟨Z1774,Z4943,Z1774,Z1774⟩,⟨(R u49 Z2496 49),Z5410,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3559,Z6342,(R u65 Z221 65)⟩,⟨Z1025,(R Z4540 u56 56),Z1025,Z1025⟩,⟨(R Z1964 u46 46),(R (R Z5060 u26 26) u78 78),(R Z1964 u46 46),(R Z1964 u46 46)⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z5620 u26 26),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z369,Z3793,Z6552,Z369⟩,⟨Z1218,(R Z4718 u56 56),Z1218,Z1218⟩,⟨Z2089,(R Z5170 u78 78),Z2089,Z2089⟩,⟨Z2821,(R Z5766 u96 96),Z2821,Z2821⟩⟩,⟨⟨(R u107 Z547 107),(R Z4072 u26 26),Z6842,(R u107 Z547 107)⟩,⟨Z1484,(R Z4836 u26 26),Z1484,Z1484⟩,⟨(R u43 Z2246 43),Z5284,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 Z3093 124),Z5960,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3397,Z6220,(R u65 Z126 65)⟩,⟨(R Z904 u26 26),Z4308,(R (R Z7336 u16 16) u88 88),(R Z904 u26 26)⟩,⟨(R u107 Z1827 107),(R (R Z4981 u26 26) u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2516 113),Z5459,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z263,Z3616,Z6386,Z263⟩,⟨Z1067,(R Z4572 u96 96),Z1067,Z1067⟩,⟨Z1988,(R Z5083 u78 78),Z1988,Z1988⟩,⟨(R u49 Z2682 49),(R (R Z5643 u26 26) u56 56),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z397,Z3837,Z6620,Z397⟩,⟨(R u94 Z1334 94),Z4749,(R u94 Z1334 94),(R u94 Z1334 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5192 u78 78),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u128 Z2877 128),(R Z5788 u96 96),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z603,Z4114,(R Z6925 u16 16),Z603⟩,⟨(R u94 Z1554 94),Z4870,(R u94 Z1554 94),(R u94 Z1554 94)⟩,⟨(R u45 Z2310 45),(R Z5309 u56 56),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 Z3145 109),Z6002,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3234 u64 64),Z6076,(R u65 Z19 65)⟩,⟨(R u45 Z638 45),(R Z4166 u78 78),Z7023,(R u45 Z638 45)⟩,⟨(R u87 Z1618 87),(R Z4904 u78 78),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2358 109),Z5365,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z172,Z3467,(R Z6274 u16 16),Z172⟩,⟨(R u87 Z969 87),(R (R Z4431 u26 26) u96 96),(R Z7386 u16 16),(R u87 Z969 87)⟩,⟨Z1882,(R (R Z5017 u56 56) u96 96),Z1882,Z1882⟩,⟨(R u113 Z2553 113),Z5487,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z302,Z3707,(R Z6454 u88 88),Z302⟩,⟨Z1127,Z4628,Z1127,Z1127⟩,⟨Z2043,(R (R Z5121 u26 26) u78 78),Z2043,Z2043⟩,⟨(R Z2755 u56 56),(R Z5728 u56 56),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z472,Z3882,Z6690,Z472⟩,⟨(R u27 Z1364 27),Z4782,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u43 Z2213 43),Z5220,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 Z2976 124),Z5830,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u128 (R Z3314 u96 96) 128),Z6128,(R u1 Z37 1)⟩,⟨(R Z748 u16 16),Z4192,(R Z7184 u16 16),(R Z748 u16 16)⟩,⟨Z1742,(R Z4927 u96 96),Z1742,Z1742⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z5393 u56 56),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z189,Z3524,Z6312,Z189⟩,⟨Z1003,(R Z4516 u96 96),Z7526,Z1003⟩,⟨(R u109 Z1931 109),Z5042,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2605 113),(R (R Z5604 u26 26) u56 56),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3758,Z6510,(R u87 Z343 87)⟩,⟨(R u87 Z1191 87),Z4688,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R Z2072 u56 56),(R (R Z5152 u78 78) u96 96),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z2784,(R Z5749 u56 56),Z2784,Z2784⟩⟩,⟨⟨Z509,Z4020,(R Z6772 u16 16),Z509⟩,⟨Z1430,Z4805,Z1430,Z1430⟩,⟨(R u107 Z2233 107),Z5267,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 (R u27 Z3019 27) 43),(R Z5864 u56 56),(R u43 (R u27 Z3019 27) 43),(R u43 (R u27 Z3019 27) 43)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3359,Z6176,(R u65 Z69 65)⟩,⟨(R (R Z827 u78 78) u96 96),Z4252,(R (R Z7320 u16 16) u88 88),(R (R Z827 u78 78) u96 96)⟩,⟨Z1780,(R Z4948 u56 56),Z1780,Z1780⟩,⟨(R u49 Z2502 49),Z5417,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3575,(R Z6356 u88 88),(R u65 Z231 65)⟩,⟨Z1035,Z4548,Z1035,Z1035⟩,⟨Z1972,(R Z5065 u78 78),Z1972,Z1972⟩,⟨(R u124 Z2662 124),(R Z5625 u26 26),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z377 u16 16),Z3800,Z6562,(R Z377 u16 16)⟩,⟨(R (R Z1225 u23 23) u56 56),Z4732,(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨Z2093,(R (R Z5174 u56 56) u78 78),Z2093,Z2093⟩,⟨(R u87 Z2828 87),(R (R Z5770 u56 56) u96 96),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z565,(R Z4082 u96 96),Z6870,Z565⟩,⟨(R Z1490 u30 30),Z4854,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2269 107),Z5291,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 Z3102 124),Z5970,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨Z139,Z3417,(R Z6236 u16 16),Z139⟩,⟨(R Z908 u26 26),Z4312,(R (R Z7340 u16 16) u88 88),(R Z908 u26 26)⟩,⟨Z1841,(R (R Z4987 u26 26) u56 56),Z1841,Z1841⟩,⟨(R u113 Z2521 113),(R Z5464 u96 96),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z272,Z3632,(R Z6401 u88 88),Z272⟩,⟨(R u87 Z1082 87),(R Z4582 u96 96),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1992,(R (R Z5089 u26 26) u78 78),Z1992,Z1992⟩,⟨(R u49 Z2694 49),(R (R Z5649 u26 26) u56 56),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z403 u88 88),Z3847,Z6634,(R Z403 u88 88)⟩,⟨(R u94 Z1339 94),(R Z4753 u78 78),(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨Z2155,(R Z5198 u96 96),Z2155,Z2155⟩,⟨(R Z2889 u88 88),Z5796,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z608,(R Z4124 u78 78),(R Z6929 u16 16),Z608⟩,⟨(R (R u94 (R Z1569 u78 78) 94) u96 96),(R Z4879 u56 56),(R (R u94 (R Z1569 u78 78) 94) u96 96),(R (R u94 (R Z1569 u78 78) 94) u96 96)⟩,⟨(R u109 Z2314 109),(R Z5317 u96 96),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3153,Z6012,Z3153,Z3153⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 Z3238 128),Z6088,(R u65 Z23 65)⟩,⟨(R u109 Z663 109),(R Z4170 u78 78),(R Z7060 u16 16),(R u109 Z663 109)⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z4910 u78 78),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R Z2381 u78 78),Z5372,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z176,Z3493,(R Z6282 u16 16),Z176⟩,⟨Z990,(R Z4450 u26 26),(R Z7411 u88 88),Z990⟩,⟨Z1887,Z5024,Z1887,Z1887⟩,⟨(R u113 Z2557 113),Z5494,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3713,(R Z6468 u88 88),(R Z321 u23 23)⟩,⟨Z1131,Z4648,Z1131,Z1131⟩,⟨Z2048,(R (R Z5126 u26 26) u78 78),Z2048,Z2048⟩,⟨Z2762,Z5733,Z2762,Z2762⟩⟩,⟨⟨(R Z484 u26 26),Z3886,Z6702,(R Z484 u26 26)⟩,⟨(R u27 Z1371 27),Z4788,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u43 Z2218 43),(R Z5239 u26 26),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u124 Z2985 124),Z5837,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3320,Z6140,(R u1 Z41 1)⟩,⟨Z772,(R Z4214 u96 96),(R Z7294 u16 16),Z772⟩,⟨Z1755,Z4932,Z1755,Z1755⟩,⟨(R u128 Z2480 128),Z5398,(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨Z193,Z3546,Z6326,Z193⟩,⟨Z1007,Z4528,(R Z7644 u88 88),Z1007⟩,⟨Z1947,(R Z5047 u56 56),Z1947,Z1947⟩,⟨(R u113 Z2617 113),(R (R Z5609 u26 26) u96 96),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z353,Z3762,Z6522,Z353⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z4696 u56 56),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2079,(R Z5157 u78 78),Z2079,Z2079⟩,⟨Z2801,(R Z5755 u96 96),Z2801,Z2801⟩⟩,⟨⟨(R u43 Z519 43),(R Z4036 u56 56),Z6787,(R u43 Z519 43)⟩,⟨(R u124 Z1455 124),Z4812,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u107 Z2237 107),(R Z5271 u96 96),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3037 107),Z5895,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨Z88,Z3378,(R Z6188 u88 88),Z88⟩,⟨(R u49 (R u1 Z846 1) 49),Z4284,(R Z7326 u16 16),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u43 Z1789 43),(R Z4956 u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2508 113),(R Z5436 u26 26),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3589,Z6370,(R u65 Z239 65)⟩,⟨Z1039,(R Z4557 u96 96),Z1039,Z1039⟩,⟨Z1979,(R Z5071 u78 78),Z1979,Z1979⟩,⟨(R u124 Z2668 124),(R Z5632 u26 26),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z381,Z3816,Z6606,Z381⟩,⟨(R Z1279 u26 26),Z4736,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2097,(R (R Z5179 u56 56) u78 78),Z2097,Z2097⟩,⟨(R u87 Z2833 87),(R (R Z5775 u56 56) u96 96),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z587 u16 16),Z4092,(R Z6901 u16 16),(R Z587 u16 16)⟩,⟨(R u94 Z1494 94),(R Z4859 u96 96),(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z5298,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u45 Z3113 45),(R Z5982 u88 88),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨Z150,Z3433,(R (R Z6248 u16 16) u88 88),Z150⟩,⟨Z924,(R Z4332 u96 96),(R Z7350 u16 16),Z924⟩,⟨Z1852,Z5003,Z1852,Z1852⟩,⟨(R u49 Z2525 49),(R Z5468 u96 96),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z283,Z3639,Z6410,Z283⟩,⟨Z1096,(R Z4587 u96 96),Z1096,Z1096⟩,⟨Z1996,(R Z5094 u78 78),Z1996,Z1996⟩,⟨(R u113 Z2714 113),(R Z5710 u96 96),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3861,Z6642,(R u1 Z414 1)⟩,⟨(R u94 Z1345 94),(R Z4759 u78 78),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R Z2177 u46 46),Z5202,(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨(R u113 Z2924 113),(R Z5803 u56 56),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z614,(R Z4132 u78 78),Z6936,Z614⟩,⟨Z1575,(R Z4885 u56 56),Z1575,Z1575⟩,⟨(R u109 Z2319 109),(R Z5323 u56 56),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),Z6022,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u128 Z3195 128),Z6050,(R u1 Z8 1)⟩,⟨(R u45 Z622 45),(R Z4146 u78 78),Z6967,(R u45 Z622 45)⟩,⟨(R u27 Z1584 27),Z4893,(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u109 Z2324 109),(R Z5345 u26 26),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z160,Z3454,(R Z6262 u16 16),Z160⟩,⟨Z932,(R Z4356 u56 56),(R Z7371 u16 16),Z932⟩,⟨Z1862,Z5010,Z1862,Z1862⟩,⟨(R u49 Z2530 49),(R Z5477 u56 56),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3675,Z6430,(R Z294 u78 78)⟩,⟨Z1105,Z4604,Z1105,Z1105⟩,⟨Z2017,(R Z5100 u78 78),Z2017,Z2017⟩,⟨(R u113 Z2726 113),(R Z5716 u96 96),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3875,Z6658,(R u65 Z449 65)⟩,⟨(R u94 Z1351 94),(R Z4767 u78 78),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2202,(R Z5209 u26 26),Z2202,Z2202⟩,⟨Z2946,(R Z5819 u56 56),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u128 (R u124 Z3291 124) 128),(R Z6108 u16 16),(R u65 Z29 65)⟩,⟨(R (R (R Z694 u16 16) u30 30) u46 46),(R (R Z4175 u56 56) u78 78),(R Z7173 u16 16),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,⟨Z1678,(R Z4916 u78 78),Z1678,Z1678⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5378 u56 56) u96 96),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z181,Z3501,Z6298,Z181⟩,⟨Z995,(R Z4463 u26 26),(R Z7430 u88 88),Z995⟩,⟨(R u45 Z1904 45),(R Z5032 u56 56),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2579 49),Z5501,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z331,Z3724,(R Z6480 u88 88),Z331⟩,⟨(R Z1144 u88 88),Z4668,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2054,(R (R Z5144 u56 56) u78 78),Z2054,Z2054⟩,⟨Z2772,(R Z5739 u56 56),Z2772,Z2772⟩⟩,⟨⟨Z499,Z3984,Z6742,Z499⟩,⟨(R u27 Z1384 27),Z4794,(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u43 Z2225 43),(R Z5246 u26 26),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2991,Z5852,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3326,Z6152,(R u65 Z62 65)⟩,⟨Z808,Z4232,(R Z7302 u16 16),Z808⟩,⟨Z1771,(R Z4939 u26 26),Z1771,Z1771⟩,⟨(R u49 Z2492 49),Z5406,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3553,Z6336,(R u1 Z201 1)⟩,⟨Z1019,(R Z4537 u56 56),Z7803,Z1019⟩,⟨Z1956,Z5056,Z1956,Z1956⟩,⟨(R Z2651 u56 56),(R (R Z5615 u26 26) u96 96),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z360,Z3769,Z6542,Z360⟩,⟨Z1212,(R Z4714 u56 56),Z1212,Z1212⟩,⟨Z2086,(R Z5164 u78 78),Z2086,Z2086⟩,⟨(R u87 Z2817 87),(R Z5762 u96 96),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z4056,(R Z6823 u88 88),(R u43 (R u27 Z532 27) 43)⟩,⟨Z1478,(R Z4832 u26 26),Z1478,Z1478⟩,⟨Z2242,Z5279,Z2242,Z2242⟩,⟨(R u124 Z3087 124),Z5954,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3393,Z6206,(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4296,(R (R Z7332 u16 16) u88 88),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1815 107),Z4964,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2513 113),(R Z5442 u26 26),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z258,Z3613,Z6380,Z258⟩,⟨(R Z1063 u23 23),(R Z4566 u96 96),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1985,(R (R Z5078 u78 78) u96 96),Z1985,Z1985⟩,⟨(R u124 Z2674 124),(R (R Z5639 u26 26) u56 56),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z390,Z3823,Z6614,Z390⟩,⟨(R Z1304 u91 91),Z4745,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5186 u78 78),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u128 Z2871 128),(R Z5782 u96 96),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z594,(R Z4106 u56 56),(R Z6921 u16 16),Z594⟩,⟨Z1518,(R (R Z4864 u56 56) u96 96),Z1518,Z1518⟩,⟨(R u45 Z2307 45),Z5305,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u109 Z3134 109),Z5992,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u94 Z3204 94),Z6064,(R u1 Z14 1)⟩,⟨(R u45 Z631 45),(R Z4156 u78 78),Z6997,(R u45 Z631 45)⟩,⟨(R u87 Z1612 87),(R Z4899 u56 56),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2328 109),(R Z5350 u26 26),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z165,Z3460,(R Z6269 u16 16),Z165⟩,⟨(R u27 Z956 27),(R Z4426 u26 26),(R Z7383 u16 16),(R u27 Z956 27)⟩,⟨Z1876,(R Z5014 u96 96),Z1876,Z1876⟩,⟨(R u113 Z2550 113),Z5482,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3684,Z6442,(R Z298 u78 78)⟩,⟨Z1114,Z4620,Z1114,Z1114⟩,⟨Z2032,(R (R Z5118 u26 26) u78 78),Z2032,Z2032⟩,⟨Z2743,Z5723,Z2743,Z2743⟩⟩,⟨⟨Z463,Z3879,Z6676,Z463⟩,⟨(R u27 Z1361 27),(R Z4774 u96 96),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨Z2206,Z5216,Z2206,Z2206⟩,⟨(R (R Z2970 u26 26) u60 60),Z5826,(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u128 (R u124 Z3301 124) 128),Z6118,(R u65 Z34 65)⟩,⟨Z724,(R Z4186 u78 78),(R Z7180 u16 16),Z724⟩,⟨(R u113 (R u65 Z1720 65) 113),Z4921,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2435,Z5388,Z2435,Z2435⟩⟩,⟨⟨Z186,Z3519,Z6306,Z186⟩,⟨Z1000,(R Z4513 u96 96),(R Z7502 u88 88),Z1000⟩,⟨(R u109 Z1924 109),(R Z5038 u56 56),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2602 113),Z5508,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3739,Z6504,(R u87 Z336 87)⟩,⟨(R u87 Z1188 87),(R Z4678 u56 56),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2062,(R (R Z5149 u78 78) u96 96),Z2062,Z2062⟩,⟨Z2781,Z5745,Z2781,Z2781⟩⟩,⟨⟨(R Z506 u78 78),Z4008,(R Z6766 u16 16),(R Z506 u78 78)⟩,⟨(R u27 Z1418 27),(R Z4800 u26 26),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u107 Z2229 107),Z5263,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3011 43),(R Z5858 u56 56),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3352,Z6162,(R u65 Z66 65)⟩,⟨(R (R Z824 u78 78) u96 96),Z4246,(R Z7310 u16 16),(R (R Z824 u78 78) u96 96)⟩,⟨Z1775,Z4944,Z1775,Z1775⟩,⟨(R u49 Z2497 49),Z5411,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3560,Z6344,(R u65 Z225 65)⟩,⟨Z1029,Z4545,Z1029,Z1029⟩,⟨(R Z1965 u46 46),(R Z5062 u78 78),(R Z1965 u46 46),(R Z1965 u46 46)⟩,⟨(R u124 Z2659 124),(R (R Z5621 u26 26) u56 56),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z372,Z3794,Z6554,Z372⟩,⟨(R Z1222 u23 23),(R Z4719 u56 56),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2090,(R Z5171 u78 78),Z2090,Z2090⟩,⟨(R u87 Z2822 87),(R Z5767 u96 96),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u107 Z551 107),Z4078,Z6857,(R u107 Z551 107)⟩,⟨(R Z1487 u30 30),(R Z4837 u26 26),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u43 Z2247 43),Z5286,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u128 (R u124 Z3095 124) 128),Z5962,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3399,Z6222,(R u65 Z127 65)⟩,⟨(R Z905 u26 26),Z4309,(R (R Z7337 u16 16) u88 88),(R Z905 u26 26)⟩,⟨Z1833,(R Z4982 u26 26),Z1833,Z1833⟩,⟨(R u113 Z2517 113),(R Z5460 u56 56),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z267,Z3618,Z6388,Z267⟩,⟨(R u87 Z1070 87),(R (R Z4573 u56 56) u96 96),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1989,(R (R Z5084 u56 56) u78 78),Z1989,Z1989⟩,⟨(R u49 Z2687 49),(R Z5645 u26 26),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z400 u88 88),Z3842,Z6622,(R Z400 u88 88)⟩,⟨Z1335,Z4750,Z1335,Z1335⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5193,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2878,Z5790,Z2878,Z2878⟩⟩,⟨⟨Z605,Z4116,(R Z6926 u16 16),Z605⟩,⟨(R u94 Z1563 94),(R Z4872 u56 56),(R u94 Z1563 94),(R u94 Z1563 94)⟩,⟨(R u45 Z2311 45),Z5312,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3147 109),Z6006,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3235 u64 64),Z6078,(R u65 Z20 65)⟩,⟨(R u109 Z657 109),(R Z4167 u78 78),(R Z7055 u16 16),(R u109 Z657 109)⟩,⟨(R (R Z1621 u91 91) u96 96),(R Z4905 u78 78),(R (R Z1621 u91 91) u96 96),(R (R Z1621 u91 91) u96 96)⟩,⟨(R u109 Z2360 109),Z5368,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z173,Z3488,(R Z6276 u16 16),Z173⟩,⟨(R u87 Z981 87),(R (R Z4432 u26 26) u96 96),(R Z7399 u88 88),(R u87 Z981 87)⟩,⟨Z1884,(R Z5019 u96 96),Z1884,Z1884⟩,⟨(R u113 Z2554 113),(R Z5490 u56 56),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z305,Z3708,(R Z6456 u88 88),Z305⟩,⟨Z1128,Z4632,Z1128,Z1128⟩,⟨Z2044,(R (R Z5122 u26 26) u78 78),Z2044,Z2044⟩,⟨(R Z2756 u56 56),Z5730,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z477,Z3883,Z6692,Z477⟩,⟨(R u27 Z1365 27),Z4783,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u43 Z2214 43),Z5221,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2978,Z5831,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3317,Z6130,(R u1 Z38 1)⟩,⟨(R Z749 u16 16),Z4196,(R Z7186 u16 16),(R Z749 u16 16)⟩,⟨Z1745,Z4928,Z1745,Z1745⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z5395,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z190,Z3525,Z6318,Z190⟩,⟨Z1004,Z4520,(R Z7574 u88 88),Z1004⟩,⟨(R u109 Z1936 109),(R Z5043 u56 56),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2613 113),(R Z5606 u26 26),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3759,Z6514,(R u87 Z345 87)⟩,⟨(R u87 Z1192 87),Z4690,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2076,(R (R (R Z5153 u56 56) u78 78) u96 96),Z2076,Z2076⟩,⟨Z2785,Z5752,Z2785,Z2785⟩⟩,⟨⟨(R Z510 u78 78),Z4030,(R Z6773 u16 16),(R Z510 u78 78)⟩,⟨(R (R Z1439 u26 26) u60 60),Z4808,(R (R Z1439 u26 26) u60 60),(R (R Z1439 u26 26) u60 60)⟩,⟨(R u107 Z2234 107),(R Z5268 u96 96),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z5865 u56 56),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3372,Z6178,(R u65 Z70 65)⟩,⟨(R Z828 u96 96),(R Z4263 u26 26),(R Z7321 u16 16),(R Z828 u96 96)⟩,⟨Z1781,Z4950,Z1781,Z1781⟩,⟨(R u49 Z2505 49),(R Z5432 u26 26),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3578,Z6358,(R u65 Z232 65)⟩,⟨(R Z1036 u88 88),Z4550,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1973,(R Z5067 u78 78),Z1973,Z1973⟩,⟨(R u124 Z2663 124),(R Z5626 u26 26),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R Z378 u16 16),Z3810,Z6602,(R Z378 u16 16)⟩,⟨(R Z1227 u56 56),(R Z4733 u78 78),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2094,(R Z5176 u78 78),Z2094,Z2094⟩,⟨Z2830,(R Z5772 u96 96),Z2830,Z2830⟩⟩,⟨⟨Z573,(R Z4083 u96 96),Z6871,Z573⟩,⟨(R Z1491 u30 30),(R Z4855 u56 56),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u107 Z2270 107),(R Z5294 u56 56),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3105,Z5972,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z141,Z3418,(R Z6240 u16 16),Z141⟩,⟨Z920,(R Z4329 u96 96),(R (R Z7341 u16 16) u88 88),Z920⟩,⟨Z1847,(R Z4989 u26 26),Z1847,Z1847⟩,⟨Z2522,(R Z5465 u96 96),Z2522,Z2522⟩⟩,⟨⟨Z273,Z3633,(R Z6402 u88 88),Z273⟩,⟨(R u87 Z1083 87),(R Z4584 u96 96),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1993,(R Z5091 u78 78),Z1993,Z1993⟩,⟨(R u49 Z2700 49),(R Z5652 u26 26),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z404 u88 88),Z3848,Z6636,(R Z404 u88 88)⟩,⟨(R u94 Z1340 94),(R (R Z4755 u26 26) u78 78),(R u94 Z1340 94),(R u94 Z1340 94)⟩,⟨Z2171,Z5199,Z2171,Z2171⟩,⟨Z2893,Z5797,Z2893,Z2893⟩⟩,⟨⟨Z609,(R Z4126 u78 78),(R Z6930 u16 16),Z609⟩,⟨(R (R u94 (R Z1571 u78 78) 94) u96 96),Z4881,(R (R u94 (R Z1571 u78 78) 94) u96 96),(R (R u94 (R Z1571 u78 78) 94) u96 96)⟩,⟨(R u109 Z2315 109),Z5319,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3158,Z6014,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u128 Z3239 128),Z6096,(R u65 Z24 65)⟩,⟨(R u109 Z664 109),(R Z4171 u78 78),(R Z7061 u16 16),(R u109 Z664 109)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z4911 u78 78) u96 96),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5373 u96 96),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z177,Z3495,(R Z6284 u16 16),Z177⟩,⟨Z991,(R Z4451 u26 26),Z7413,Z991⟩,⟨Z1888,(R Z5025 u56 56),Z1888,Z1888⟩,⟨(R u113 Z2558 113),(R Z5495 u56 56),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3715,(R Z6469 u88 88),(R Z323 u23 23)⟩,⟨(R u94 Z1138 94),Z4650,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2049,(R (R Z5138 u78 78) u96 96),Z2049,Z2049⟩,⟨Z2763,(R Z5734 u56 56),Z2763,Z2763⟩⟩,⟨⟨(R Z485 u26 26),(R Z3934 u96 96),(R Z6715 u16 16),(R Z485 u26 26)⟩,⟨(R u27 Z1372 27),(R Z4789 u96 96),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u43 Z2221 43),(R Z5241 u26 26),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u124 Z2986 124),(R Z5839 u56 56),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3321,Z6142,(R u1 Z42 1)⟩,⟨Z773,(R Z4216 u96 96),(R (R Z7295 u16 16) u88 88),Z773⟩,⟨Z1756,(R Z4933 u56 56),Z1756,Z1756⟩,⟨(R u128 Z2481 128),(R Z5399 u56 56),(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z194,Z3547,Z6328,Z194⟩,⟨Z1008,Z4530,(R Z7647 u88 88),Z1008⟩,⟨Z1949,Z5049,Z1949,Z1949⟩,⟨Z2626,(R (R Z5610 u26 26) u96 96),Z2626,Z2626⟩⟩,⟨⟨Z354,Z3763,Z6526,Z354⟩,⟨(R (R u87 Z1196 87) u88 88),Z4702,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2081,(R Z5159 u78 78),Z2081,Z2081⟩,⟨Z2804,(R Z5756 u96 96),Z2804,Z2804⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4044,Z6796,(R u43 (R u27 Z522 27) 43)⟩,⟨(R u124 Z1459 124),(R Z4827 u26 26),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u107 Z2238 107),(R Z5272 u96 96),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3042 107),Z5899,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3382,Z6190,(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4290,(R Z7327 u16 16),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u43 Z1792 43),Z4958,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2509 113),(R Z5437 u26 26),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z244,Z3591,Z6372,Z244⟩,⟨(R Z1040 u88 88),(R Z4558 u96 96),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1981,(R Z5072 u78 78),Z1981,Z1981⟩,⟨(R u124 Z2669 124),(R Z5633 u26 26),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z383,Z3817,Z6607,Z383⟩,⟨Z1286,(R Z4738 u26 26),Z1286,Z1286⟩,⟨Z2099,(R Z5181 u78 78),Z2099,Z2099⟩,⟨Z2834,(R Z5777 u96 96),Z2834,Z2834⟩⟩,⟨⟨(R Z588 u16 16),Z4096,Z6913,(R Z588 u16 16)⟩,⟨(R u94 Z1497 94),(R Z4860 u96 96),(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u107 Z2275 107),(R Z5299 u56 56),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u45 Z3115 45),(R Z5984 u88 88),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨Z151,Z3434,(R Z6250 u16 16),Z151⟩,⟨Z926,Z4338,(R Z7354 u16 16),Z926⟩,⟨Z1853,Z5004,Z1853,Z1853⟩,⟨(R u49 Z2526 49),(R (R Z5469 u56 56) u96 96),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z285,Z3641,Z6418,Z285⟩,⟨Z1098,(R Z4588 u96 96),Z1098,Z1098⟩,⟨Z2002,(R Z5095 u78 78),Z2002,Z2002⟩,⟨(R u113 Z2718 113),(R Z5711 u96 96),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3866,Z6644,(R u65 Z434 65)⟩,⟨(R u94 Z1346 94),(R Z4762 u78 78),(R u94 Z1346 94),(R u94 Z1346 94)⟩,⟨(R Z2178 u46 46),Z5203,(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨(R u113 Z2928 113),Z5805,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z615,(R (R Z4137 u26 26) u78 78),Z6942,Z615⟩,⟨Z1576,Z4888,Z1576,Z1576⟩,⟨(R u109 Z2320 109),Z5325,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),Z6032,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41355 ok41355)
