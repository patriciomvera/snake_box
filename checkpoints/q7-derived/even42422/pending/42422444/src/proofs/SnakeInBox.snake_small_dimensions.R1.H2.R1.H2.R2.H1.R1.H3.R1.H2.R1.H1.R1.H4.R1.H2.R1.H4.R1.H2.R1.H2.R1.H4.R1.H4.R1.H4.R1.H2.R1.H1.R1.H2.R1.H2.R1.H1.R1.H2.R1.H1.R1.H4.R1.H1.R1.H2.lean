import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s24766 : Store4 := (node (node (node (node (node (node (lf 17314136068) (lf 954870334929666092) (lf 17314136068) (lf 17314136068)) (node (lf 12684992653) (lf 837769596852682782) (lf 12684992653) (lf 12684992653)) (node (lf 48933972369429) (lf 76972793536524) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056315) (lf 1098955282677825548) (lf 2056315) (lf 2056315))) (node (node (lf 24740957888517) (lf 9297933711458680799248) (lf 24740957888517) (lf 24740957888517)) (node (lf 3825639449) (lf 7527082324569524437036) (lf 3825639449) (lf 3825639449)) (node (lf 14564384969) (lf 135250735710244) (lf 14564384969) (lf 14564384969)) (node (lf 3211529) (lf 9076680871163843870740) (lf 3211529) (lf 3211529))) (node (node (lf 29139004497941) (lf 9371756720948718764056) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564857) (lf 963872586918969396) (lf 1564857) (lf 1564857)) (node (lf 17114587355) (lf 630578719320277000) (lf 17114587355) (lf 17114587355)) (node (lf 3424565) (lf 134148203790372) (lf 3424565) (lf 3424565))) (node (node (lf 6241361933) (lf 6641611578635998052380) (lf 6241361933) (lf 6241361933)) (node (lf 981897982156300482) (lf 981902378993926230) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 17047617742) (lf 9224281838754483224584) (lf 17047617742) (lf 17047617742)) (node (lf 3449251) (lf 1108000964973576262) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9463472261) (lf 954873085252239432) (lf 9463472261) (lf 9463472261)) (node (lf 3288670225) (lf 7896125284738862252062) (lf 3288670225) (lf 3288670225)) (node (lf 121510330785941) (lf 88520216346638) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727732084797) (lf 78070023602190) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 112711552966797) (lf 6715317487938654404632) (lf 112711552966797) (lf 112711552966797)) (node (lf 137451705696443) (lf 7822320301741961707564) (lf 137451705696443) (lf 137451705696443)) (node (lf 6107586635) (lf 909834887673495620) (lf 6107586635) (lf 6107586635)) (node (lf 3211543) (lf 1098959680724336660) (lf 3211543) (lf 3211543))) (node (node (lf 954862087250813060) (lf 8043681219631762702360) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1613893) (lf 9298086853637220974644) (lf 1613893) (lf 1613893)) (node (lf 106390194915959185433296928) (lf 9076437670186895654920) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3293509) (lf 909834881834975282) (lf 3293509) (lf 3293509))) (node (node (lf 6375858207) (lf 7822239228152575868956) (lf 6375858207) (lf 6375858207)) (node (lf 121509793849485) (lf 9371900864724097204300) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007157) (lf 666609714020384780) (lf 2007157) (lf 2007157)) (node (lf 3383707) (lf 1126015363751673938) (lf 3383707) (lf 3383707)))) (node (node (node (lf 22541666164743) (lf 1144031966183538774) (lf 22541666164743) (lf 22541666164743)) (node (lf 20535754803) (lf 7527082322370501181480) (lf 20535754803) (lf 20535754803)) (node (lf 52232641470535) (lf 945837291111456788) (lf 52232641470535) (lf 52232641470535)) (node (lf 14093889002893308837950) (lf 945833994053369870) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 43433863667727) (lf 7895918115857467949080) (lf 43433863667727) (lf 43433863667727)) (node (lf 16980091061) (lf 837768498414780462) (lf 16980091061) (lf 16980091061)) (node (lf 6241869909) (lf 134151224066118) (lf 6241869909) (lf 6241869909)) (node (lf 3473693) (lf 1125982378402398230) (lf 3473693) (lf 3473693))) (node (node (lf 100615985504407) (lf 9298122867041077215256) (lf 100615985504407) (lf 100615985504407)) (node (lf 43435608825863) (lf 963872587053187126) (lf 43435608825863) (lf 43435608825863)) (node (lf 1990851) (lf 74770146426888) (lf 1990851) (lf 1990851)) (node (lf 3162451) (lf 115455700910130) (lf 3162451) (lf 3162451))) (node (node (lf 29140078370853) (lf 7896125283639350624284) (lf 29140078370853) (lf 29140078370853)) (node (lf 999913480378728590) (lf 9372081013107238862932) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 9298276040563618513108) (lf 909804095509135372) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 981891930814890000))) (node (node (node (lf 110511187435657) (lf 7822122127965194256400) (lf 110511187435657) (lf 110511187435657)) (node (lf 1499191) (lf 7822338313941447966760) (lf 1499191) (lf 1499191)) (node (lf 135804653068439) (lf 88520753217558) (lf 135804653068439) (lf 135804653068439)) (node (lf 3195139) (lf 945837291111481364) (lf 3195139) (lf 3195139))) (node (node (lf 44531361882121) (lf 8043555118842196099096) (lf 44531361882121) (lf 44531361882121)) (node (lf 12819292319) (lf 9298113871936450363438) (lf 12819292319) (lf 12819292319)) (node (lf 14832803997) (lf 1098993768604794962) (lf 14832803997) (lf 14832803997)) (node (lf 3244331) (lf 1098960780235964438) (lf 3244331) (lf 3244331))) (node (node (lf 101715094446217) (lf 6641584557038233780252) (lf 101715094446217) (lf 101715094446217)) (node (lf 99135164195684672269221896) (lf 9372080996614564446262) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16175112397) (lf 882780298453483528) (lf 16175112397) (lf 16175112397)) (node (lf 3440993) (lf 9076707919149887209540) (lf 3440993) (lf 3440993))) (node (node (lf 10920940896786848227336) (lf 7379472335485979164702) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 16174948553) (lf 1125988426656464904) (lf 16174948553) (lf 16174948553)) (node (lf 1144050661371822294) (lf 9076680866765797359628) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 878300893987373086)))) (node (node (node (node (lf 13020250244) (lf 900827139937992756) (lf 13020250244) (lf 13020250244)) (node (lf 4228243471) (lf 900822190659272734) (lf 4228243471) (lf 4228243471)) (node (lf 46734814781461) (lf 1107974028415385612) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204713140467) (lf 666610814874189838) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 9887797121270329483268) (lf 9371756716550672252944) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12416639145) (lf 9297969755648862617644) (lf 12416639145) (lf 12416639145)) (node (lf 16711885013) (lf 4698030113) (lf 16711885013) (lf 16711885013)) (node (lf 3293453) (lf 1098959680724058132) (lf 3293453) (lf 3293453))) (node (node (lf 29139004465157) (lf 7822239225953552613400) (lf 29139004465157) (lf 29139004465157)) (node (lf 1548473) (lf 7822320306140008218676) (lf 1548473) (lf 1548473)) (node (lf 14967038111) (lf 9076428662987640897544) (lf 14967038111) (lf 14967038111)) (node (lf 3522871) (lf 111057654333476) (lf 3522871) (lf 3522871))) (node (node (lf 121508719730837) (lf 6715425576528734748700) (lf 121508719730837) (lf 121508719730837)) (node (lf 1679437) (lf 1117012566838542426) (lf 1679437) (lf 1679437)) (node (lf 17047339182) (lf 1098953083654569992) (lf 17047339182) (lf 17047339182)) (node (lf 3219847) (lf 137447141605446) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221601413) (lf 1144024269602144328) (lf 13221601413) (lf 13221601413)) (node (lf 11879702697) (lf 8043744273325080887326) (lf 11879702697) (lf 11879702697)) (node (lf 119311307415701) (lf 1125988427059118094) (lf 119311307415701) (lf 119311307415701)) (node (lf 14020102025498824769596) (lf 1098956382189010958) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 7527046286980976582794) (lf 7600761203478323494936) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4094074925) (lf 7896125292435443646508) (lf 4094074925) (lf 4094074925)) (node (lf 138003542139091) (lf 141300398358596) (lf 138003542139091) (lf 138003542139091)) (node (lf 3424537) (lf 882787994900398102) (lf 3424537) (lf 3424537))) (node (node (lf 30238650343447) (lf 8043699234030272217112) (lf 30238650343447) (lf 30238650343447)) (node (lf 1459208065542299652) (lf 9150539922645040398388) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 2105567) (lf 666607514997129224) (lf 2105567) (lf 2105567)) (node (lf 3457353) (lf 1107993268392067122) (lf 3457353) (lf 3457353))) (node (node (lf 999903581619609750) (lf 927843788289327132) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 13758931085) (lf 9298140910026889052236) (lf 13758931085) (lf 13758931085)) (node (lf 1675405039931916340) (lf 7748299120674179547148) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3506559))) (node (node (node (lf 40133852274697) (lf 5756068777307456864272) (lf 40133852274697) (lf 40133852274697)) (node (lf 64324987412517) (lf 9371756729744811786280) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426781003799) (lf 1098959680723755028) (lf 65426781003799) (lf 65426781003799)) (node (lf 17114783967) (lf 675621310382129172) (lf 17114783967) (lf 17114783967))) (node (node (lf 96216999387275) (lf 6715371531134182948888) (lf 96216999387275) (lf 96216999387275)) (node (lf 9298010295745849426076) (lf 7896017207143898185774) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6241820749) (lf 141303753916486) (lf 6241820749) (lf 6241820749)) (node (lf 3440927) (lf 9002893895968383074326) (lf 3440927) (lf 3440927))) (node (node (lf 117658348617879) (lf 9372080980121890029592) (lf 117658348617879) (lf 117658348617879)) (node (lf 47834057990151) (lf 9298059833138968330294) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443547845) (lf 945830694041714696) (lf 16443547845) (lf 16443547845)) (node (lf 3293523) (lf 135247849914418) (lf 3293523) (lf 3293523))) (node (node (lf 1315075283132653572) (lf 7896161312436369653788) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 5436448841) (lf 88520619204628) (lf 5436448841) (lf 5436448841)) (node (lf 8523817079) (lf 882782497342373900) (lf 8523817079) (lf 8523817079)) (lf 954870333587488792))) (node (node (node (lf 900803498022609028) (lf 6346391609265000529936) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11437512784544570728470) (lf 7896161319033439420456) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 1108004270019068054) (lf 10804936740) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3260675) (lf 1125981278890655764) (lf 3260675) (lf 3260675))) (node (node (lf 82209907429036952849072136) (lf 7527055291976643887128) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 516157) (lf 837769598329077812) (lf 516157) (lf 516157)) (node (lf 6376087639) (lf 141303619682408) (lf 6376087639) (lf 6376087639)) (node (lf 3391789) (lf 6979731492) (lf 3391789) (lf 3391789))) (node (node (lf 7969822190145161576584) (lf 7822176177757792567324) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 118761216090308) (lf 1135017069743407176) (lf 118761216090308) (lf 118761216090308)) (node (lf 16174915757) (lf 9002893888271801679880) (lf 16174915757) (lf 16174915757)) (node (lf 3539297) (lf 9076743947946906239044) (lf 3539297) (lf 3539297))) (node (node (lf 101166882300040) (lf 9297933719155262193694) (lf 101166882300040) (lf 101166882300040)) (node (lf 50033618231379) (lf 675616912134291468) (lf 50033618231379) (lf 50033618231379)) (node (lf 2039929) (lf 76972793839628) (lf 2039929) (lf 2039929)) (lf 927848736225869854)))) (node (node (node (node (lf 2483101701) (lf 1144021519816441908) (lf 2483101701) (lf 2483101701)) (node (lf 12819226767) (lf 963872585442574366) (lf 12819226767) (lf 12819226767)) (node (lf 64327135043605) (lf 88520215789582) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204578660539) (lf 9076464695083194810382) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 95118293049483) (lf 7896107262643771342864) (lf 95118293049483) (lf 95118293049483)) (node (lf 12416622745) (lf 7896026213243641315372) (lf 12416622745) (lf 12416622745)) (node (lf 16711884953) (lf 111061479538738) (lf 16711884953) (lf 16711884953)) (node (lf 3440913) (lf 909808495569223700) (lf 3440913) (lf 3440913))) (node (node (lf 10182981046451145187332) (lf 918836588766134296) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1515697) (lf 9371846808334429126708) (lf 1515697) (lf 1515697)) (node (lf 778273) (lf 639585916293333000) (lf 778273) (lf 778273)) (node (lf 3440961) (lf 1098993765584617508) (lf 3440961) (lf 3440961))) (node (node (lf 990895282853224588) (lf 7822230220953321111580) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12249052440094493458500) (lf 7896161336625625464904) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1974481) (lf 639588115316588556) (lf 1974481) (lf 1974481)) (node (lf 3342715) (lf 945866979402203210) (lf 3342715) (lf 3342715)))) (node (node (node (lf 4764803079) (lf 1135019269370642508) (lf 4764803079) (lf 4764803079)) (node (lf 11879686289) (lf 6715389554328785485864) (lf 11879686289) (lf 11879686289)) (node (lf 9003002018649834406084) (lf 88520618557460) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16980549853) (lf 9002893891570336563214) (lf 16980549853) (lf 16980549853))) (node (node (lf 17043571204103) (lf 8855139800492854706200) (lf 17043571204103) (lf 17043571204103)) (node (lf 8389107757) (lf 8043735273822407524396) (lf 8389107757) (lf 8389107757)) (node (lf 138003407855819) (lf 1126007669787672644) (lf 138003407855819) (lf 138003407855819)) (node (lf 3195163) (lf 1107967979624366102) (lf 3195163) (lf 3195163))) (node (node (lf 30238650327047) (lf 7896134288639582126104) (lf 30238650327047) (lf 30238650327047)) (node (lf 125908377247941) (lf 9298122882434240004148) (lf 125908377247941) (lf 125908377247941)) (node (lf 1810593) (lf 7748299118475156291592) (lf 1810593) (lf 1810593)) (node (lf 3293515) (lf 134148203790386) (lf 3293515) (lf 3293515))) (node (node (lf 270367) (lf 1116994972639232028) (lf 270367) (lf 270367)) (node (lf 44535523139599) (lf 9371900865823608832078) (lf 44535523139599) (lf 44535523139599)) (node (lf 139104664576213) (lf 675616913275142156) (lf 139104664576213) (lf 139104664576213)) (lf 878288798419763216))) (node (node (node (lf 79791760605864921497911300) (lf 7379382255796850196496) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 93091568025198314593222676) (lf 7822239234749645635624) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103367511432038939215151126) (lf 82465788272662) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1056893) (lf 7453160227091591118868) (lf 1056893) (lf 1056893))) (node (node (lf 96217938911371) (lf 9371702677753190219800) (lf 96217938911371) (lf 96217938911371)) (node (lf 4228243487) (lf 954865387261558830) (lf 4228243487) (lf 4228243487)) (node (lf 6241755165) (lf 141304022384710) (lf 6241755165) (lf 6241755165)) (node (lf 3260709) (lf 1098960780235685910) (lf 3260709) (lf 3260709))) (node (node (lf 1253401) (lf 7379409283991684235292) (lf 1253401) (lf 1253401)) (node (lf 44535120453701) (lf 9298077847537477845046) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121098345) (lf 1125974681820889096) (lf 8121098345) (lf 8121098345)) (node (lf 3490133) (lf 945863679390826564) (lf 3490133) (lf 3490133))) (node (node (lf 12215238824) (lf 9298122869240100470812) (lf 12215238824) (lf 12215238824)) (node (lf 7583965201) (lf 725162012505718792) (lf 7583965201) (lf 7583965201)) (node (lf 7986667575) (lf 76972793675788) (lf 7986667575) (lf 7986667575)) (lf 900827138327379996))) (node (node (node (lf 9597722763) (lf 7526983229984559317008) (lf 9597722763) (lf 9597722763)) (node (lf 12819292311) (lf 9371909852132142661672) (lf 12819292311) (lf 12819292311)) (node (lf 5973401685) (lf 10805100580) (lf 5973401685) (lf 5973401685)) (node (lf 3326211) (lf 945837291111596052) (lf 3326211) (lf 3326211))) (node (node (lf 114908697059465) (lf 6715425574329711493144) (lf 114908697059465) (lf 114908697059465)) (node (lf 499761) (lf 7822239241346715402292) (lf 499761) (lf 499761)) (node (lf 6376054863) (lf 1108019656671526945) (lf 6376054863) (lf 6376054863)) (node (lf 3506479) (lf 909834881834975268) (lf 3506479) (lf 3506479))) (node (node (lf 155037179559964) (lf 6715389547731715719196) (lf 155037179559964) (lf 155037179559964)) (node (lf 1663051) (lf 981896881435787340) (lf 1663051) (lf 1663051)) (node (lf 138554573095084) (lf 74773770584072) (lf 138554573095084) (lf 138554573095084)) (node (lf 3482023) (lf 1126007667170279492) (lf 3482023) (lf 3482023))) (node (node (lf 2441262) (lf 9297942726354516951070) (lf 2441262) (lf 2441262)) (node (lf 185823505596499) (lf 88520081686540) (lf 185823505596499) (lf 185823505596499)) (node (lf 136905775554777) (lf 7748542315054057996300) (lf 136905775554777) (lf 136905775554777)) (lf 1135014319085289502)))) (node (node (node (node (lf 4630618117) (lf 119859855179866) (lf 4630618117) (lf 4630618117)) (node (lf 3288719401) (lf 1135009371282964510) (lf 3288719401) (lf 3288719401)) (node (lf 102762974726248130400518164) (lf 78070023462926) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1135045111048782010) (lf 882783596853886990) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 95118293082253) (lf 5829873772398985314328) (lf 95118293082253) (lf 95118293082253)) (node (lf 16711622809) (lf 963872586382098476) (lf 16711622809) (lf 16711622809)) (node (lf 6241869899) (lf 107756837699617) (lf 6241869899) (lf 6241869899)) (node (lf 3178773) (lf 945837292588253204) (lf 3178773) (lf 3178773))) (node (node (lf 117108525703317) (lf 1135009370880311320) (lf 117108525703317) (lf 117108525703317)) (node (lf 9445588753034933305504) (lf 9298077846437966217268) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 729169) (lf 7453124191697502322696) (lf 729169) (lf 729169)) (node (lf 3547567) (lf 135247849914404) (lf 3547567) (lf 3547567))) (node (node (lf 4228112407) (lf 9371756723147742019612) (lf 4228112407) (lf 4228112407)) (node (lf 121509793849541) (lf 9372081006510169096264) (lf 121509793849541) (lf 121509793849541)) (node (lf 16443662547) (lf 9002650696090946486284) (lf 16443662547) (lf 16443662547)) (node (lf 3441021) (lf 1126010965705162826) (lf 3441021) (lf 3441021)))) (node (node (node (lf 9666409158693288476679) (lf 981901280086278228) (lf 9666409158693288476679) (lf 9666409158693288476679)) (node (lf 16174686353) (lf 9371720700947792756776) (lf 16174686353) (lf 16174686353)) (node (lf 9003002017000365523092) (lf 81368558346260) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14093889002893577470046) (lf 1098956382189174798) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 43432789811215) (lf 6641539518842936737816) (lf 43432789811215) (lf 43432789811215)) (node (lf 12685107357) (lf 9298122878036193493036) (lf 12685107357) (lf 12685107357)) (node (lf 1126021967399051466) (lf 115459526115398) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3326235) (lf 909809593067388950) (lf 3326235) (lf 3326235))) (node (node (lf 10256632915856673923078) (lf 8043735262827291246616) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 8412670170696942895236) (lf 9372080995515052818484) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1712289) (lf 675614714251886600) (lf 1712289) (lf 1712289)) (node (lf 3359055) (lf 111057654333490) (lf 3359055) (lf 3359055))) (node (node (lf 1319071) (lf 7896107269240841109532) (lf 1319071) (lf 1319071)) (node (lf 14027448523) (lf 9298122900026426048596) (lf 14027448523) (lf 14027448523)) (node (lf 136905641205973) (lf 675616916899020812) (lf 136905641205973) (lf 136905641205973)) (lf 107214867136528))) (node (node (node (lf 110510650499205) (lf 6420169578360718196752) (lf 110510650499205) (lf 110510650499205)) (node (lf 1098981675520925844) (lf 7896107275837910876200) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 135804250415255) (lf 882794047717539862) (lf 135804250415255) (lf 135804250415255)) (node (lf 2105597) (lf 81367216193556) (lf 2105597) (lf 2105597))) (node (node (lf 927837190414786698) (lf 7379472332187444281368) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12819325103) (lf 7822338317239982850094) (lf 12819325103) (lf 12819325103)) (node (lf 16980353243) (lf 1126010968322555978) (lf 16980353243) (lf 16980353243)) (node (lf 3424553) (lf 909809595080851478) (lf 3424553) (lf 3424553))) (node (node (lf 84628054252200188107210760) (lf 8855148809891132719132) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 57729259986953) (lf 9298113876334496874550) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642313) (lf 945830694041829384) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473751) (lf 1126007667170000964) (lf 3473751) (lf 3473751))) (node (node (lf 1384489) (lf 6641584558137745408030) (lf 1384489) (lf 1384489)) (node (lf 14027448465) (lf 88519813414920) (lf 14027448465) (lf 14027448465)) (node (lf 140204444672215) (lf 882782497476739084) (lf 140204444672215) (lf 140204444672215)) (lf 981891931620196380))) (node (node (node (lf 1155085) (lf 9297870661063897497616) (lf 1155085) (lf 1155085)) (node (lf 1515577) (lf 9297942734051098345516) (lf 1515577) (lf 1515577)) (node (lf 5973385241) (lf 10805379108) (lf 5973385241) (lf 5973385241)) (node (lf 3514795) (lf 882786895523250196) (lf 3514795) (lf 3514795))) (node (node (lf 7674638256168252850316) (lf 7822230218754297856024) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1056825) (lf 900822192135667764) (lf 1056825) (lf 1056825)) (node (lf 6375989279) (lf 5534653800828964536328) (lf 6375989279) (lf 6375989279)) (node (lf 3227955) (lf 1126007667169984548) (lf 3227955) (lf 3227955))) (node (node (lf 1946329101) (lf 7822194192156302082076) (lf 1946329101) (lf 1946329101)) (node (lf 181425459003467) (lf 963886880972783700) (lf 181425459003467) (lf 181425459003467)) (node (lf 17114734799) (lf 7748542312855034740744) (lf 17114734799) (lf 17114734799)) (node (lf 3342709) (lf 1107996566926999622) (lf 3342709) (lf 3342709))) (node (node (lf 4094009381) (lf 7527082316872943042590) (lf 4094009381) (lf 4094009381)) (node (lf 1089988771796639938) (lf 88520081850380) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 1153058410315284664) (lf 9224281840953506480140) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 954870334661230632))))) (node (node (node (node (node (lf 1138821) (lf 981891932693938220) (lf 1138821) (lf 1138821)) (node (lf 103365905588364) (lf 7379517371482252951582) (lf 103365905588364) (lf 103365905588364)) (node (lf 51132995625029) (lf 88520082128908) (lf 51132995625029) (lf 51132995625029)) (node (lf 69827377979483) (lf 1107962482066784268) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 42334217674757) (lf 7379508356586416799760) (lf 42334217674757) (lf 42334217674757)) (node (lf 3825541145) (lf 7822230229749414133804) (lf 3825541145) (lf 3825541145)) (node (lf 16711885015) (lf 137449758998564) (lf 16711885015) (lf 16711885015)) (node (lf 3178765) (lf 909808493555925012) (lf 3178765) (lf 3178765))) (node (node (lf 46731190542357) (lf 837769596450029592) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564849) (lf 981886985428484148) (lf 1564849) (lf 1564849)) (node (lf 14967070879) (lf 7453115184498247565320) (lf 14967070879) (lf 14967070879)) (node (lf 3506485) (lf 135247849635876) (lf 3506485) (lf 3506485))) (node (node (lf 85837127663781805736230924) (lf 837765198671888412) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 927853687049044106) (lf 1135024766324801622) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 17047617710) (lf 9002956938666584981512) (lf 17047617710) (lf 17047617710)) (node (lf 3506553) (lf 1126015363751493702) (lf 3506553) (lf 3506553)))) (node (node (node (lf 10000343173) (lf 963880284506996808) (lf 10000343173) (lf 10000343173)) (node (lf 7583703081) (lf 7896161313535881281566) (lf 7583703081) (lf 7583703081)) (node (lf 134704470319301) (lf 141296774479886) (lf 134704470319301) (lf 134704470319301)) (node (lf 14020102025499227619420) (lf 909805195020877838) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 6346382602072256233604) (lf 837755302798655512) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16778756283) (lf 9298059827641410191404) (lf 16778756283) (lf 16778756283)) (node (lf 8255135827) (lf 945863679390810145) (lf 8255135827) (lf 8255135827)) (node (lf 3277079) (lf 1107966880113295380) (lf 3277079) (lf 3277079))) (node (node (lf 954862087519248516) (lf 9298059816646293913624) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 46734412161093) (lf 9371873829932193398836) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827037) (lf 9224011622776840503304) (lf 1827037) (lf 1827037)) (node (lf 3342661) (lf 945863679390810162) (lf 3342661) (lf 3342661))) (node (node (lf 86441664369572614550765582) (lf 9297978754052024352796) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 13758980237) (lf 8043744298613848326220) (lf 13758980237) (lf 13758980237)) (node (lf 68727597867061) (lf 7231790286609372577804) (lf 68727597867061) (lf 68727597867061)) (node (lf 3408255) (lf 9076897078030818508882) (lf 3408255) (lf 3408255)))) (node (node (node (lf 40133852209159) (lf 1135026965952036954) (lf 40133852209159) (lf 40133852209159)) (node (lf 1482805) (lf 7822230227550390878248) (lf 1482805) (lf 1482805)) (node (lf 65427317907539) (lf 945844442366623764) (lf 65427317907539) (lf 65427317907539)) (node (lf 17114816759) (lf 9002956941965119864846) (lf 17114816759) (lf 17114816759))) (node (node (lf 9961593097067841052678) (lf 9297870665461944008728) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 12684992669) (lf 7379508373079091216430) (lf 12684992669) (lf 12684992669)) (node (lf 6241869901) (lf 134149076582470) (lf 6241869901) (lf 6241869901)) (node (lf 3490077) (lf 882787995034877974) (lf 3490077) (lf 3490077))) (node (node (lf 118209782161559) (lf 9371909843336049639448) (lf 118209782161559) (lf 118209782161559)) (node (lf 5839069255) (lf 981886985562701878) (lf 5839069255) (lf 5839069255)) (node (lf 16242213058) (lf 882780298319003656) (lf 16242213058) (lf 16242213058)) (node (lf 3195219) (lf 1108000964973576242) (lf 3195219) (lf 3195219))) (node (node (lf 24741763391493) (lf 8043699236229295472668) (lf 24741763391493) (lf 24741763391493)) (node (lf 5436465229) (lf 9298140915524447191126) (lf 5436465229) (lf 5436465229)) (node (lf 9298276040563618513076) (lf 945832893064970252) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 878287699444989976))) (node (node (node (lf 110512261177481) (lf 7895909104260166680592) (lf 110512261177481) (lf 110512261177481)) (node (lf 31339772796951) (lf 7896125290236420390952) (lf 31339772796951) (lf 31339772796951)) (node (lf 1108007568621101266) (lf 141297311350806) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3219847) (lf 81370840072212) (lf 3219847) (lf 3219847))) (node (node (lf 44533509398537) (lf 9297933715856727310360) (lf 44533509398537) (lf 44533509398537)) (node (lf 17114325175) (lf 9371900848231422787630) (lf 17114325175) (lf 17114325175)) (node (lf 14832738461) (lf 1108000967859552338) (lf 14832738461) (lf 14832738461)) (node (lf 3260715) (lf 4698030116) (lf 3260715) (lf 3260715))) (node (node (lf 119307280490633) (lf 837761900136955932) (lf 119307280490633) (lf 119307280490633)) (node (lf 99135754527527676485877768) (lf 954873084648259656) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16175112365) (lf 7453367386077380771848) (lf 16175112365) (lf 16175112365)) (node (lf 3473761) (lf 9224281871739832057924) (lf 3473761) (lf 3473761))) (node (node (lf 89464347826477860678565896) (lf 7527046288075924013086) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14027399313) (lf 639588115115261964) (lf 14027399313) (lf 14027399313)) (node (lf 1144050661371822262) (lf 9224254819355742208012) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 107214867251230)))) (node (node (node (node (lf 1089541) (lf 918841538447507508) (lf 1089541) (lf 1089541)) (node (lf 1360121175547961358) (lf 918836589168787486) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 64327135158293) (lf 725160913396727822) (lf 64327135158293) (lf 64327135158293)) (node (lf 139105067229403) (lf 7748299121773691174926) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 9887797121271134789636) (lf 900822189719748624) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 12416639129) (lf 9371756731943835041836) (lf 12416639129) (lf 12416639129)) (node (lf 14564368537) (lf 10805100594) (lf 14564368537) (lf 14564368537)) (node (lf 3244303) (lf 1107966880113016852) (lf 3244303) (lf 3244303))) (node (node (lf 46731190509573) (lf 8043600154838469885976) (lf 46731190509573) (lf 46731190509573)) (node (lf 1548465) (lf 7896107282434980642868) (lf 1548465) (lf 1548465)) (node (lf 14966972575) (lf 9224002615577585745928) (lf 14966972575) (lf 14966972575)) (node (lf 3350935) (lf 1107996566926999588) (lf 3350935) (lf 3350935))) (node (node (lf 846764701413179532) (lf 837768497206820892) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 44535388921925) (lf 1135026965348057178) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657395039200477232) (lf 9076897037348888281096) (lf 1657395039200477232) (lf 1657395039200477232)) (node (lf 3244411) (lf 1108019656671526982) (lf 3244411) (lf 3244411)))) (node (node (node (lf 13221666949) (lf 954875284275494988) (lf 13221666949) (lf 13221666949)) (node (lf 11879702673) (lf 9298122870339612098590) (lf 11879702673) (lf 11879702673)) (node (lf 121510330671253) (lf 725162013311025172) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980599029) (lf 1107963581577969678) (lf 16980599029) (lf 16980599029))) (node (node (lf 7527046286980775231620) (lf 7822122132363240767512) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4094074909) (lf 8043699245025388494892) (lf 4094074909) (lf 4094074909)) (node (lf 122610245066955) (lf 1098986069003108385) (lf 122610245066955) (lf 122610245066955)) (node (lf 3473689) (lf 82468069998614) (lf 3473689) (lf 3473689))) (node (node (lf 47830836387863) (lf 9298077831044803428376) (lf 47830836387863) (lf 47830836387863)) (node (lf 1459212463588810756) (lf 9298113875234985246772) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1826977) (lf 7231790284410349322248) (lf 1826977) (lf 1826977)) (node (lf 3490121) (lf 111055641034802) (lf 3490121) (lf 3490121))) (node (node (lf 999903581619609742) (lf 954865386053599260) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 14832738445) (lf 9371927886321861476428) (lf 14832738445) (lf 14832738445)) (node (lf 1675407238955171892) (lf 666609717644263436) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3539327))) (node (node (node (lf 40134926016521) (lf 5829855753602429288464) (lf 40134926016521) (lf 40134926016521)) (node (lf 64324987412501) (lf 837769597523771432) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426780905495) (lf 1098966829697499156) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114783935) (lf 675621311321653268) (lf 17114783935) (lf 17114783935))) (node (node (lf 96217938927759) (lf 7379454317788934766616) (lf 96217938927759) (lf 96217938927759)) (node (lf 1564735) (lf 8043591159733843034158) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 137447141326881) (lf 8389369941) (lf 8389369941)) (node (lf 3522847) (lf 909809593067552790) (lf 3522847) (lf 3522847))) (node (node (lf 117659959230615) (lf 6198817663272125448220) (lf 117659959230615) (lf 117659959230615)) (node (lf 5839052807) (lf 9371846809433940754486) (lf 5839052807) (lf 5839052807)) (node (lf 974953) (lf 74773770305544) (lf 974953) (lf 974953)) (node (lf 3342675) (lf 137447141605426) (lf 3342675) (lf 3342675))) (node (node (lf 1315079681179164676) (lf 8043735265026314502172) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 5436448785) (lf 725156514947497992) (lf 5436448785) (lf 5436448785)) (node (lf 8523800663) (lf 76970511974412) (lf 8523800663) (lf 8523800663)) (lf 1144021517937393688))) (node (node (node (lf 900812294115631236) (lf 6641539514444890226704) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 12416639127) (lf 8043735271623384268840) (lf 12416639127) (lf 12416639127)) (node (lf 1108007568621101206) (lf 107756703219745) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3285391) (lf 882786895388885012) (lf 3285391) (lf 3285391))) (node (node (lf 82209907429036952849055752) (lf 7822203197156533583896) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 516153) (lf 7379517383576880857140) (lf 516153) (lf 516153)) (node (lf 6376087631) (lf 135250735710312) (lf 6376087631) (lf 6376087631)) (node (lf 3506477) (lf 135247849472036) (lf 3506477) (lf 3506477))) (node (node (lf 7969822190145161560200) (lf 7895963154052764991516) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 972891882211803272) (lf 1144024268998164552) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 15369609389) (lf 9076680864566774104072) (lf 15369609389) (lf 15369609389)) (node (lf 3285391) (lf 9224317900536851087428) (lf 3285391) (lf 3285391))) (node (node (lf 19998818348) (lf 837765198806106142) (lf 19998818348) (lf 19998818348)) (node (lf 1522266157846528083) (lf 725162012774154252) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 66528440393833) (lf 1098955282677547020) (lf 66528440393833) (lf 66528440393833)) (lf 954870333990141982)))) (node (node (node (node (lf 4630585349) (lf 109964250529864) (lf 4630585349) (lf 4630585349)) (node (lf 1564847) (lf 981886983952089118) (lf 1564847) (lf 1564847)) (node (lf 102762974726248130400632900) (lf 88520215904270) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1144052860663513306) (lf 9224038647673139658766) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 112710479093899) (lf 8043681215233716191248) (lf 112710479093899) (lf 112710479093899)) (node (lf 16711622837) (lf 8043600165833586163756) (lf 16711622837) (lf 16711622837)) (node (lf 1794139) (lf 10805379122) (lf 1794139) (lf 1794139)) (node (lf 3457297) (lf 9002920916466635718676) (lf 3457297) (lf 3457297))) (node (node (lf 10182981059645284720644) (lf 954865385785163800) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1515681) (lf 7822338320538517733428) (lf 1515681) (lf 1515681)) (node (lf 761945) (lf 639585917232857096) (lf 761945) (lf 761945)) (node (lf 3473729) (lf 1108000964973576228) (lf 3473729) (lf 3473729))) (node (node (lf 8117414157133615890572) (lf 7896017197248293535772) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12249052440094493409292) (lf 9371900862525073948744) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1974449) (lf 639588116256112652) (lf 1974449) (lf 1974449)) (node (lf 3375485) (lf 9076743951245441122378) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1543626759) (lf 1144026468625399884) (lf 1543626759) (lf 1543626759)) (node (lf 16174686381) (lf 7527046293573482151976) (lf 16174686381) (lf 16174686381)) (node (lf 8117540287063797563540) (lf 882786895388745748) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16980549821) (lf 909805195021041678) (lf 16980549821) (lf 16980549821))) (node (node (lf 25839664226311) (lf 9297861658262689251352) (lf 25839664226311) (lf 25839664226311)) (node (lf 8389107741) (lf 9298113870836938735660) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956933029675210) (lf 111055641034785) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244315) (lf 1125982378402283542) (lf 3244315) (lf 3244315))) (node (node (lf 47830836371463) (lf 9298086838244058185752) (lf 47830836371463) (lf 47830836371463)) (node (lf 8412670172896167502018) (lf 9371909858729212428340) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1777873) (lf 9002677715489687502856) (lf 1777873) (lf 1777873)) (node (lf 3342667) (lf 135247849635890) (lf 3342667) (lf 3342667))) (node (node (lf 270365) (lf 1135009371148746780) (lf 270365) (lf 270365)) (node (lf 43435743043599) (lf 9298122896727891165262) (lf 43435743043599) (lf 43435743043599)) (node (lf 134706483601589) (lf 7231799293808627335180) (lf 134706483601589) (lf 134706483601589)) (lf 878294295977984016))) (node (node (node (lf 79791760605869319544422404) (lf 7822104113566684741648) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 134702859460757) (lf 7896026211044618059816) (lf 134702859460757) (lf 134702859460757)) (node (lf 103367511432038939215052822) (lf 88520752660502) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1056889) (lf 7748308132271480815636) (lf 1056889) (lf 1056889))) (node (node (lf 113810124955787) (lf 6641602569237720039448) (lf 113810124955787) (lf 113810124955787)) (node (lf 8523341871) (lf 981886985025830958) (lf 8523341871) (lf 8523341871)) (node (lf 8389369885) (lf 111061479784522) (lf 8389369885) (lf 8389369885)) (node (lf 3309861) (lf 1107967979624644630) (lf 3309861) (lf 3309861))) (node (node (lf 13745439023113) (lf 7526983236581629083676) (lf 13745439023113) (lf 13745439023113)) (node (lf 57729259987013) (lf 7822347328837284118582) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584161865) (lf 882780298319118344) (lf 7584161865) (lf 7584161865)) (node (lf 3539285) (lf 107759119417412) (lf 3539285) (lf 3539285))) (node (node (lf 1425576) (lf 9371909845535072895004) (lf 1425576) (lf 1425576)) (node (lf 14027448525) (lf 88519813136392) (lf 14027448525) (lf 14027448525)) (node (lf 140204444672243) (lf 1098955282677383180) (lf 140204444672243) (lf 140204444672243)) (lf 918841536836894748))) (node (node (node (lf 13624254603) (lf 7822131135164449013776) (lf 13624254603) (lf 13624254603)) (node (lf 16577454263) (lf 9371927866530652176424) (lf 16577454263) (lf 16577454263)) (node (lf 5973401673) (lf 17247551524) (lf 5973401673) (lf 5973401673)) (node (lf 3350935) (lf 81370840186900) (lf 3350935) (lf 3350935))) (node (node (lf 97316510998665) (lf 837768496938385432) (lf 97316510998665) (lf 97316510998665)) (node (lf 499745) (lf 7896026217641687826484) (lf 499745) (lf 499745)) (node (lf 8523604055) (lf 1108019659557224564) (lf 8523604055) (lf 8523604055)) (node (lf 3522863) (lf 945863679390810148) (lf 3522863) (lf 3522863))) (node (node (lf 18925436956) (lf 837764099160244252) (lf 18925436956) (lf 18925436956)) (node (lf 50033081294923) (lf 1135019268766662732) (lf 50033081294923) (lf 50033081294923)) (node (lf 131956697825452) (lf 1098953083654291464) (lf 131956697825452) (lf 131956697825452)) (node (lf 3506545) (lf 945866977925742662) (lf 3506545) (lf 3506545))) (node (node (lf 1417261) (lf 6715425577628246376478) (lf 1417261) (lf 1417261)) (node (lf 120410953392339) (lf 882782497342234636) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775325369) (lf 909804097522712588) (lf 136905775325369) (lf 136905775325369)) (lf 878300894658461736)))) (node (node (node (node (lf 2483200005) (lf 138551552852092) (lf 2483200005) (lf 2483200005)) (node (lf 3288719377) (lf 1144016570537721886) (lf 3288719377) (lf 3288719377)) (node (lf 119311307530437) (lf 88520216068110) (lf 119311307530437) (lf 119311307530437)) (node (lf 1144052310303523002) (lf 78070023487502) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 112710479126669) (lf 6198808653873847435288) (lf 112710479126669) (lf 112710479126669)) (node (lf 12752224443) (lf 981886984891613228) (lf 12752224443) (lf 12752224443)) (node (lf 8255152219) (lf 107762944622660) (lf 8255152219) (lf 8255152219)) (node (lf 3277077) (lf 9002956945263654748180) (lf 3277077) (lf 3277077))) (node (node (lf 810733705035423876) (lf 1144016570135068696) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1614019) (lf 9371864822732938641460) (lf 1614019) (lf 1614019)) (node (lf 1056857) (lf 7748272096877392019464) (lf 1056857) (lf 1056857)) (node (lf 3178821) (lf 137447141605412) (lf 3178821) (lf 3178821))) (node (node (lf 6375596055) (lf 837769596718465052) (lf 6375596055) (lf 6375596055)) (node (lf 13758980293) (lf 7896161338824648720460) (lf 13758980293) (lf 13758980293)) (node (lf 16846348531) (lf 9076437672385918910476) (lf 16846348531) (lf 16846348531)) (node (lf 3506557) (lf 9224480033421971603530) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1122313) (lf 1135023667417153620) (lf 1122313) (lf 1122313)) (node (lf 168228903354419) (lf 7527055300772736909352) (lf 168228903354419) (lf 168228903354419)) (node (lf 9003002018649834291348) (lf 88520618721300) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 14093889002893577470014) (lf 1107963581578133518) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 25840603750407) (lf 837756402310299672) (lf 25840603750407) (lf 25840603750407)) (node (lf 16980091067) (lf 9371909854331165917228) (lf 16980091067) (lf 16980091067)) (node (lf 1126020867820241098) (lf 10805379142) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3375389) (lf 945838390623223830) (lf 3375389) (lf 3375389))) (node (node (lf 10256777031044749778950) (lf 9298113859841822457880) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 8412670172895966150788) (lf 900822192269885494) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9445732885817342951584) (lf 7231799291609604079624) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3408207) (lf 1098989367538040882) (lf 3408207) (lf 3408207))) (node (node (lf 1319069) (lf 9298059818845317169180) (lf 1319069) (lf 1319069)) (node (lf 14966972619) (lf 9371909876321398472788) (lf 14966972619) (lf 14966972619)) (node (lf 136905641074869) (lf 76969169682444) (lf 136905641074869) (lf 136905641074869)) (lf 900827137522073616))) (node (node (node (lf 92919001325701) (lf 837755302261784592) (lf 92919001325701) (lf 92919001325701)) (node (lf 134152768102548) (lf 9150485872852442087464) (lf 134152768102548) (lf 134152768102548)) (node (lf 135804653068499) (lf 882787998994300950) (lf 135804653068499) (lf 135804653068499)) (node (lf 2105593) (lf 882786895388770324) (lf 2105593) (lf 2105593))) (node (node (lf 927837191354318991) (lf 7527046284777389129752) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12819325087) (lf 9298077843139431333934) (lf 12819325087) (lf 12819325087)) (node (lf 14832853149) (lf 115455700910113) (lf 14832853149) (lf 14832853149)) (node (lf 3506473) (lf 9002920917566147346454) (lf 3506473) (lf 3506473))) (node (node (lf 84628054252200188107194376) (lf 9150296715071022415900) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 57729796874309) (lf 9371900852629469298742) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129453998121) (lf 74773770420232) (lf 62129453998121) (lf 62129453998121)) (node (lf 3318163) (lf 7748542345840383574084) (lf 3318163) (lf 3318163))) (node (node (lf 26940786647049) (lf 7379454321087469649950) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027432137) (lf 909815644542287880) (lf 14027432137) (lf 14027432137)) (node (lf 140204444672183) (lf 7453367388276404027404) (lf 140204444672183) (lf 140204444672183)) (lf 878294296917508126))) (node (node (node (lf 24740957921293) (lf 7379454313390888255504) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825655861) (lf 6715425585324827770924) (lf 3825655861) (lf 3825655861)) (node (lf 5973286937) (lf 17247830052) (lf 5973286937) (lf 5973286937)) (node (lf 3547567) (lf 7748515297854340235284) (lf 3547567) (lf 3547567))) (node (node (lf 7674638256168252850312) (lf 7896017195049270280216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 401441) (lf 918836590645182516) (lf 401441) (lf 401441)) (node (lf 8523603999) (lf 630578717038575624) (lf 8523603999) (lf 8523603999)) (node (lf 3277107) (lf 111055641034788) (lf 3277107) (lf 3277107))) (node (node (lf 4093878293) (lf 7895981168451274506268) (lf 4093878293) (lf 4093878293)) (node (lf 181425459019851) (lf 981901279482298452) (lf 181425459019851) (lf 181425459019851)) (node (lf 17114734767) (lf 909801898499457032) (lf 17114734767) (lf 17114734767)) (node (lf 3252619) (lf 1126010965704917062) (lf 3252619) (lf 3252619))) (node (node (lf 3020201997) (lf 7822230222052832739358) (lf 3020201997) (lf 3020201997)) (node (lf 1089990970819895490) (lf 141296639983628) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 9445854497302812229816) (lf 945832894541742092) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 981891932425502760))))) (node (node (node (node (node (lf 1597573) (lf 981891932828155950) (lf 1597573) (lf 1597573)) (node (lf 1433647) (lf 7822239229252087496734) (lf 1433647) (lf 1433647)) (node (lf 51132995624981) (lf 141296640262156) (lf 51132995624981) (lf 51132995624981)) (node (lf 207816020156506) (lf 1125976880844701708) (lf 207816020156506) (lf 207816020156506))) (node (node (lf 42334217805837) (lf 7822230214356251344912) (lf 42334217805837) (lf 42334217805837)) (node (lf 8120639513) (lf 7896017206044386557996) (lf 8120639513) (lf 8120639513)) (node (lf 14564384921) (lf 141304022384676) (lf 14564384921) (lf 14564384921)) (node (lf 3244301) (lf 945837291111759892) (lf 3244301) (lf 3244301))) (node (node (lf 29138736029701) (lf 7379517368183718068248) (lf 29138736029701) (lf 29138736029701)) (node (lf 1564833) (lf 1135009372759359540) (lf 1564833) (lf 1564833)) (node (lf 14967038159) (lf 7748263089678137262088) (lf 14967038159) (lf 14967038159)) (node (lf 3359031) (lf 137447141326884) (lf 3359031) (lf 3359031))) (node (node (lf 103914386137229) (lf 7379481341585722294300) (lf 103914386137229) (lf 103914386137229)) (node (lf 981896882577490058) (lf 1144031965579558998) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16107815086) (lf 9076743914961557405704) (lf 16107815086) (lf 16107815086)) (node (lf 3539321) (lf 134148204068934) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13221568645) (lf 1080973874818842696) (lf 13221568645) (lf 13221568645)) (node (lf 7583703057) (lf 9298113863140357341214) (lf 7583703057) (lf 7583703057)) (node (lf 117112149942421) (lf 1098966829294845966) (lf 117112149942421) (lf 117112149942421)) (node (lf 114852675792889672658288700) (lf 945833992576712718) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 7526974222789667537028) (lf 7379400274593406222360) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16778772667) (lf 9371846803936382615596) (lf 16778772667) (lf 16778772667)) (node (lf 8255135819) (lf 945863682545041476) (lf 8255135819) (lf 8255135819)) (node (lf 3375385) (lf 1125981278891212820) (lf 3375385) (lf 3375385))) (node (node (lf 1237015) (lf 9371846792941266337816) (lf 1237015) (lf 1237015)) (node (lf 46734143692805) (lf 7896161325630509187124) (lf 46734143692805) (lf 46734143692805)) (node (lf 1827033) (lf 5534689829625983565832) (lf 1827033) (lf 1827033)) (node (lf 3342663) (lf 107759119401010) (lf 3342663) (lf 3342663))) (node (node (lf 855771900802154638) (lf 900822190525055004) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 14027432133) (lf 9298122895628379537484) (lf 14027432133) (lf 14027432133)) (node (lf 66528305913909) (lf 666609715362562060) (lf 66528305913909) (lf 66528305913909)) (node (lf 3441023) (lf 9224480037820018114642) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13745036271621) (lf 1144034165206794330) (lf 13745036271621) (lf 13745036271621)) (node (lf 31339638579237) (lf 7896017203845363302440) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426781003847) (lf 945837294265974804) (lf 65426781003847) (lf 65426781003847)) (node (lf 17114816735) (lf 1098956382189453326) (lf 17114816735) (lf 17114816735))) (node (node (lf 9961593105864873598982) (lf 6346436649659320827928) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 16980091053) (lf 7527082325669036064814) (lf 16980091053) (lf 16980091053)) (node (lf 8389369947) (lf 141303619682374) (lf 8389369947) (lf 8389369947)) (node (lf 3359007) (lf 7453367393773962166294) (lf 3359007) (lf 3359007))) (node (node (lf 118209782210711) (lf 9298140881439586730008) (lf 118209782210711) (lf 118209782210711)) (node (lf 4899528711) (lf 7822320307239519846454) (lf 4899528711) (lf 4899528711)) (node (lf 2007269) (lf 74771488604168) (lf 2007269) (lf 2007269)) (node (lf 3227987) (lf 1126015363751493682) (lf 3227987) (lf 3227987))) (node (node (lf 29140078338053) (lf 9298077833243826683932) (lf 29140078338053) (lf 29140078338053)) (node (lf 5436465225) (lf 9372081014206750490710) (lf 5436465225) (lf 5436465225)) (node (lf 9298262528114529304756) (lf 76972793561100) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 107214867202072))) (node (node (node (lf 110512261243017) (lf 9150287701274697891856) (lf 110512261243017) (lf 110512261243017)) (node (lf 65424633258007) (lf 8043699242826365239336) (lf 65424633258007) (lf 65424633258007)) (node (lf 999917878962176150) (lf 1098966829831716886) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3227907) (lf 1098959680723779604) (lf 3227907) (lf 3227907))) (node (node (lf 82208726765350394861289480) (lf 6641611576436974796824) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12819226783) (lf 9298122879135705120814) (lf 12819226783) (lf 12819226783)) (node (lf 16980353181) (lf 1126015366369067090) (lf 16980353181) (lf 16980353181)) (node (lf 3309867) (lf 111055640870948) (lf 3309867) (lf 3309867))) (node (node (lf 6789122479188201341064) (lf 7379454319987958022172) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 114912455598217) (lf 963880283903017032) (lf 114912455598217) (lf 114912455598217)) (node (lf 16980517069) (lf 7748515291257270468616) (lf 16980517069) (lf 16980517069)) (node (lf 3490145) (lf 945863680867319876) (lf 3490145) (lf 3490145))) (node (node (lf 11879653513) (lf 7600833264370896437278) (lf 11879653513) (lf 11879653513)) (node (lf 16174948497) (lf 725157614727577612) (lf 16174948497) (lf 16174948497)) (node (lf 1117028513516011702) (lf 909804095509413900) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 900827138461597726)))) (node (node (node (node (lf 872488965) (lf 954870335466537012) (lf 872488965) (lf 872488965)) (node (lf 11879702671) (lf 927843788423544862) (lf 11879702671) (lf 11879702671)) (node (lf 64327403610181) (lf 725162012908371982) (lf 64327403610181) (lf 64327403610181)) (node (lf 139105067229371) (lf 666610817155891214) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 86321394720907) (lf 981886983012565008) (lf 86321394720907) (lf 86321394720907)) (node (lf 16711622839) (lf 7527091331768779194412) (lf 16711622839) (lf 16711622839)) (node (lf 16711885001) (lf 17247551538) (lf 16711885001) (lf 16711885001)) (node (lf 3293455) (lf 1125981278890934292) (lf 3293455) (lf 3293455))) (node (node (lf 46732801187861) (lf 9297978751853001097240) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548449) (lf 8043681235024925491252) (lf 1548449) (lf 1548449)) (node (lf 17114587295) (lf 5460875831733246869512) (lf 17114587295) (lf 17114587295)) (node (lf 3375425) (lf 1126010965704917028) (lf 3375425) (lf 3375425))) (node (node (lf 990879889489035404) (lf 7379508363183486566428) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 42336231399437) (lf 1144034164602814554) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577380161131920359472) (lf 9224470989938833129480) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3277179) (lf 1126034055449444422) (lf 3277179) (lf 3277179)))) (node (node (node (lf 1006706695) (lf 963882483530252364) (lf 1006706695) (lf 1006706695)) (node (lf 16174686383) (lf 9372080983420424912926) (lf 16174686383) (lf 16174686383)) (node (lf 134705007206549) (lf 88520618442772) (lf 134705007206549) (lf 134705007206549)) (node (lf 139105067245789) (lf 882783596988366862) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 7527046286980976582788) (lf 7895909108658213191704) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8389107765) (lf 9371864818334892130348) (lf 8389107765) (lf 8389107765)) (node (lf 138003676356819) (lf 1098986072023400516) (lf 138003676356819) (lf 138003676356819)) (node (lf 3490073) (lf 909809593067274262) (lf 3490073) (lf 3490073))) (node (node (lf 30238247673863) (lf 9371864807339775852568) (lf 30238247673863) (lf 30238247673863)) (node (lf 1459212463857246212) (lf 9371900851529957670964) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1810649) (lf 666607516339306504) (lf 1810649) (lf 1810649)) (node (lf 3244363) (lf 115454224416818) (lf 3244363) (lf 3244363))) (node (node (lf 8191210140627843072142) (lf 981886983817871388) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8117504253868195217548) (lf 9372081008709192351820) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104933028083) (lf 9224038646573628030988) (lf 139104933028083) (lf 139104933028083)) (lf 878285499884830736))) (node (node (node (lf 40134926082057) (lf 6346364587667236257808) (lf 40134926082057) (lf 40134926082057)) (node (lf 64324987297813) (lf 7379517376979811090472) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151174) (lf 1107974028952256532) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445881521099733975230) (lf 7231799298206673846292) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 113810124972175) (lf 7822176175558769311768) (lf 113810124972175) (lf 113810124972175)) (node (lf 4228309023) (lf 9297969756748374245422) (lf 4228309023) (lf 4228309023)) (node (lf 6241820701) (lf 137449758998598) (lf 6241820701) (lf 6241820701)) (node (lf 3178789) (lf 945838390623387670) (lf 3178789) (lf 3178789))) (node (node (lf 963870386419859607) (lf 6346391615862070296604) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12027664488512367419398) (lf 7822338321638029361206) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 860231) (lf 1098953083654012936) (lf 860231) (lf 860231)) (node (lf 3391829) (lf 1126035154961088562) (lf 3391829) (lf 3391829))) (node (node (lf 1315079681447600132) (lf 9298113862040845713436) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 7583965257) (lf 725157614459142152) (lf 7583965257) (lf 7583965257)) (node (lf 8523800631) (lf 909804095509250060) (lf 8523800631) (lf 8523800631)) (lf 878288799225069596))) (node (node (node (lf 900812294652502148) (lf 837756401773428752) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 16577405111) (lf 9371900844932887904296) (lf 16577405111) (lf 16577405111)) (node (lf 1108007568553951382) (lf 107762944606244) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3293443) (lf 81368558485524) (lf 3293443) (lf 3293443))) (node (node (lf 79724190736521) (lf 7895990173451506008088) (lf 79724190736521) (lf 79724190736521)) (node (lf 516129) (lf 7527091336166825705524) (lf 516129) (lf 516129)) (node (lf 8523604059) (lf 141303753916520) (lf 8523604059) (lf 8523604059)) (node (lf 3359023) (lf 137447141163044) (lf 3359023) (lf 3359023))) (node (node (lf 6107160605) (lf 8043537106642709839900) (lf 6107160605) (lf 6107160605)) (node (lf 118761216090248) (lf 954875283671515212) (lf 118761216090248) (lf 118761216090248)) (node (lf 16980222125) (lf 909801896486158344) (lf 16980222125) (lf 16980222125)) (node (lf 3441009) (lf 1098986069003403332) (lf 3441009) (lf 3441009))) (node (node (lf 19998818348) (lf 7379481342685233922078) (lf 19998818348) (lf 19998818348)) (node (lf 185823237144659) (lf 88520081571852) (lf 185823237144659) (lf 185823237144659)) (node (lf 113643749955258445950812216) (lf 1107962482066505740) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 963877533244899358)))) (node (node (node (node (lf 1409392645) (lf 112163273785420) (lf 1409392645) (lf 1409392645)) (node (lf 1433743) (lf 1080966175754420254) (lf 1433743) (lf 1433743)) (node (lf 102762089264516544363790356) (lf 882783596853862414) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1144052860663513274) (lf 675618014128947214) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 112711552835723) (lf 9371846788543219826704) (lf 112711552835723) (lf 112711552835723)) (node (lf 12416524441) (lf 900822191598796844) (lf 12416524441) (lf 12416524441)) (node (lf 51133398278219) (lf 17247830066) (lf 51133398278219) (lf 51133398278219)) (node (lf 3490065) (lf 9076707892761608142868) (lf 3490065) (lf 3490065))) (node (node (lf 10182981059645553156100) (lf 963872585039921176) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1450145) (lf 7896125296833490157620) (lf 1450145) (lf 1450145)) (node (lf 761937) (lf 7231763262812585050120) (lf 761937) (lf 761937)) (node (lf 3506497) (lf 1126015363751493668) (lf 3506497) (lf 3506497))) (node (node (lf 1302559) (lf 8043591149838238384156) (lf 1302559) (lf 1302559)) (node (lf 14027432139) (lf 9298122893429356281928) (lf 14027432139) (lf 14027432139)) (node (lf 16577896691) (lf 639588117598289932) (lf 16577896691) (lf 16577896691)) (node (lf 3391869) (lf 1098989367538286666) (lf 3391869) (lf 3391869)))) (node (node (node (lf 4764852231) (lf 954876383787122766) (lf 4764852231) (lf 4764852231)) (node (lf 11879653521) (lf 7822194198753371848744) (lf 11879653521) (lf 11879653521)) (node (lf 9003002018649834406036) (lf 882794047583322132) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9445872513900345000124) (lf 945833992576876558) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 43431850270727) (lf 9371648634557661675544) (lf 43431850270727) (lf 43431850270727)) (node (lf 12685107381) (lf 9371900847131911159852) (lf 12685107381) (lf 12685107381)) (node (lf 999920078253867210) (lf 111061479538758) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277083) (lf 882787994900512790) (lf 3277083) (lf 3277083))) (node (node (lf 47832447049751) (lf 9371873814539030609944) (lf 47832447049751) (lf 47832447049751)) (node (lf 7822338331541218279556) (lf 9298140896832749518900) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1777825) (lf 9224038644374604775432) (lf 1777825) (lf 1777825)) (node (lf 3391821) (lf 137447141326898) (lf 3391821) (lf 3391821))) (node (node (lf 270361) (lf 1144016570403504156) (lf 270361) (lf 270361)) (node (lf 12322848423588720623686) (lf 9372081009808703979598) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 139104933028053) (lf 675616914617319436) (lf 139104933028053) (lf 139104933028053)) (lf 878296495001272336))) (node (node (node (lf 84122371432581) (lf 5829873768000938803216) (lf 84122371432581) (lf 84122371432581)) (node (lf 103366442524820) (lf 900822191330361384) (lf 103366442524820) (lf 103366442524820)) (node (lf 135804250415315) (lf 88520752775190) (lf 135804250415315) (lf 135804250415315)) (node (lf 1056881) (lf 9076473705580984451092) (lf 1056881) (lf 1056881))) (node (node (lf 783713206245908618) (lf 6715389545532692463640) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8523341855) (lf 1135009372356706350) (lf 8523341855) (lf 8523341855)) (node (lf 14832853205) (lf 1098989370558283850) (lf 14832853205) (lf 14832853205)) (node (lf 3326245) (lf 1125982378402562070) (lf 3326245) (lf 3326245))) (node (node (lf 84628054144109948558278664) (lf 7600770212876601507868) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 40136939708425) (lf 9298086854736732602422) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121032777) (lf 74771488718856) (lf 8121032777) (lf 8121032777)) (node (lf 3359063) (lf 1098986069003124804) (lf 3359063) (lf 3359063))) (node (node (lf 1491112) (lf 9371927859933582409756) (lf 1491112) (lf 1491112)) (node (lf 14027448521) (lf 88519813251080) (lf 14027448521) (lf 14027448521)) (node (lf 136905775538391) (lf 1107962482066341900) (lf 136905775538391) (lf 136905775538391)) (lf 927848736091652124))) (node (node (node (lf 13624270987) (lf 7895918111459421437968) (lf 13624270987) (lf 13624270987)) (node (lf 16577388695) (lf 6641611587432091074604) (lf 16577388695) (lf 16577388695)) (node (lf 5973401625) (lf 111061479538724) (lf 5973401625) (lf 5973401625)) (node (lf 3449251) (lf 1107966880112853012) (lf 3449251) (lf 3449251))) (node (node (lf 114908697043081) (lf 7379508360984463310872) (lf 114908697043081) (lf 114908697043081)) (node (lf 466993) (lf 9297978767246163886132) (lf 466993) (lf 466993)) (node (lf 6376054815) (lf 5239505895649074839560) (lf 6376054815) (lf 6376054815)) (node (lf 3162419) (lf 107759119400996) (lf 3162419) (lf 3162419))) (node (node (lf 18925436958) (lf 7379472334386467536924) (lf 18925436958) (lf 18925436958)) (node (lf 1486237360290627659) (lf 1144026468021420108) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 138554572898476) (lf 1107960283043250184) (lf 138554572898476) (lf 138554572898476)) (node (lf 3539313) (lf 111057654333510) (lf 3539313) (lf 3539313))) (node (node (lf 3288703013) (lf 837768497341038622) (lf 3288703013) (lf 3288703013)) (node (lf 8929206034056162730178) (lf 882794047046451212) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 136905641107641) (lf 9002920912068589207564) (lf 136905641107641) (lf 136905641107641)) (lf 107214867333160)))) (node (node (node (node (lf 4630683653) (lf 918844288233209928) (lf 4630683653) (lf 4630683653)) (node (lf 3288703017) (lf 7896107270340352737310) (lf 3288703017) (lf 3288703017)) (node (lf 119311307530389) (lf 78073983189006) (lf 119311307530389) (lf 119311307530389)) (node (lf 2072701) (lf 78072305188878) (lf 2072701) (lf 2072701))) (node (node (lf 95118293049477) (lf 6346382606463792283672) (lf 95118293049477) (lf 95118293049477)) (node (lf 137451705696443) (lf 1135009372222488620) (lf 137451705696443) (lf 137451705696443)) (node (lf 52232909905995) (lf 107760797139012) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293461) (lf 9076743921558627172372) (lf 3293461) (lf 3293461))) (node (node (lf 954848893111279748) (lf 7822320290746845429784) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1663171) (lf 7822347327737772490804) (lf 1663171) (lf 1663171)) (node (lf 729121) (lf 639585920856735752) (lf 729121) (lf 729121)) (node (lf 3227973) (lf 1126035154961088548) (lf 3227973) (lf 3227973))) (node (node (lf 4228112399) (lf 7379517370382741323804) (lf 4228112399) (lf 4228112399)) (node (lf 112713566560397) (lf 8043735291414593568844) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577880275) (lf 9224011624975863758860) (lf 16577880275) (lf 16577880275)) (node (lf 3539325) (lf 1098993765584797778) (lf 3539325) (lf 3539325)))) (node (node (node (lf 13745036271623) (lf 1144030866671910996) (lf 13745036271623) (lf 13745036271623)) (node (lf 168228903354419) (lf 6715425583125804515368) (lf 168228903354419) (lf 168228903354419)) (node (lf 1761367) (lf 81372518072340) (lf 1761367) (lf 1761367)) (node (lf 115457138711704186634616894) (lf 1125977980356050958) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 43432789794823) (lf 7379409281792660979736) (lf 43432789794823) (lf 43432789794823)) (node (lf 12685058221) (lf 9298140892434703007788) (lf 12685058221) (lf 12685058221)) (node (lf 1126021967331868874) (lf 17247830086) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3391773) (lf 82470351814678) (lf 3391773) (lf 3391773))) (node (node (lf 10256777044238889312262) (lf 9371900836136794882072) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 47834058006599) (lf 918836590779400246) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990885) (lf 675614715594063880) (lf 1990885) (lf 1990885)) (node (lf 3457359) (lf 1107996566926999602) (lf 3457359) (lf 3457359))) (node (node (lf 1319065) (lf 9371846795140289593372) (lf 1319065) (lf 1319065)) (node (lf 13893197967) (lf 9298140914424935563348) (lf 13893197967) (lf 13893197967)) (node (lf 139104664461525) (lf 882782497342259212) (lf 139104664461525) (lf 139104664461525)) (lf 954870333050617872))) (node (node (node (lf 110511187370117) (lf 7379400270195359711248) (lf 110511187370117) (lf 110511187370117)) (node (lf 134153036538004) (lf 9371846801737359360040) (lf 134153036538004) (lf 134153036538004)) (node (lf 122609976631447) (lf 88520752939030) (lf 122609976631447) (lf 122609976631447)) (node (lf 2105585) (lf 81368558370836) (lf 2105585) (lf 2105585))) (node (node (lf 927837191354310794) (lf 7822194189957278826520) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 17114325179) (lf 7896161322331974303790) (lf 17114325179) (lf 17114325179)) (node (lf 14832804045) (lf 115459526295634) (lf 14832804045) (lf 14832804045)) (node (lf 3522857) (lf 9224281846451064619030) (lf 3522857) (lf 3522857))) (node (node (lf 84122774184073) (lf 9371657643955939688476) (lf 84122774184073) (lf 84122774184073)) (node (lf 44535120437257) (lf 9298122883533751631926) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500509225) (lf 1098953083654127624) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375457) (lf 909834883848290372) (lf 3375457) (lf 3375457))) (node (node (lf 57727649128485) (lf 6420241643651337650206) (lf 57727649128485) (lf 57727649128485)) (node (lf 16174948557) (lf 88519813693448) (lf 16174948557) (lf 16174948557)) (node (lf 136905775308983) (lf 7748515293456293724172) (lf 136905775308983) (lf 136905775308983)) (lf 878296495940796446))) (node (node (node (lf 42333143965709) (lf 837764098354937872) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825655833) (lf 837768498280562732) (lf 3825655833) (lf 3825655833)) (node (lf 8120901657) (lf 134151224066084) (lf 8120901657) (lf 8120901657)) (node (lf 3358983) (lf 882786897804951572) (lf 3358983) (lf 3358983))) (node (node (lf 7674638256168252833928) (lf 8043591147639215128600) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 96718788214909369626001440) (lf 927843789899939892) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070935) (lf 630578717978099720) (lf 14967070935) (lf 14967070935)) (node (lf 3309875) (lf 115454224416804) (lf 3309875) (lf 3309875))) (node (node (lf 6241361941) (lf 8043555121041219354652) (lf 6241361941) (lf 6241361941)) (node (lf 120410416455883) (lf 1135023666813173844) (lf 120410416455883) (lf 120410416455883)) (node (lf 16174932143) (lf 9002920909869565952008) (lf 16174932143) (lf 16174932143)) (node (lf 3408249) (lf 115455700910150) (lf 3408249) (lf 3408249))) (node (node (lf 11068316686594672459788) (lf 7896017198347805163550) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1089990970954113218) (lf 909815644810723340) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1153058410315055288) (lf 9076743917160580661260) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 107214867365932))))) (node (node (node (node (node (lf 1597579) (lf 107214867431476) (lf 1597579) (lf 1597579)) (node (lf 3288719375) (lf 9297978755151535980574) (lf 3288719375) (lf 3288719375)) (node (lf 64327135158341) (lf 1098966829160628236) (lf 64327135158341) (lf 64327135158341)) (node (lf 207816154374234) (lf 666610812592488462) (lf 207816154374234) (lf 207816154374234))) (node (node (lf 9887652997286160605188) (lf 8043591143241168617488) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 12416639157) (lf 8043591158634331406380) (lf 12416639157) (lf 12416639157)) (node (lf 14564368585) (lf 107762944606258) (lf 14564368585) (lf 14564368585)) (node (lf 3260685) (lf 81370840350740) (lf 3260685) (lf 3260685))) (node (node (lf 46732801155093) (lf 7600878297068635340824) (lf 46732801155093) (lf 46732801155093)) (node (lf 2105535) (lf 1144016572014116916) (lf 2105535) (lf 2105535)) (node (lf 17114587351) (lf 9002641686692668473352) (lf 17114587351) (lf 17114587351)) (node (lf 3424567) (lf 945866977925742628) (lf 3424567) (lf 3424567))) (node (node (lf 121506572181645) (lf 9297942725255005323292) (lf 121506572181645) (lf 121506572181645)) (node (lf 981897982089117834) (lf 1080983769819512922) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 139654084542638) (lf 9224317867551502254088) (lf 139654084542638) (lf 139654084542638)) (node (lf 3187075) (lf 135247849914438) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000375941) (lf 1135017070347386952) (lf 10000375941) (lf 10000375941)) (node (lf 11879702701) (lf 9371900839435329765406) (lf 11879702701) (lf 11879702701)) (node (lf 134704470319253) (lf 1107974028549603342) (lf 134704470319253) (lf 134704470319253)) (node (lf 14020102025499227422780) (lf 78072305303566) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 7527046280383705464964) (lf 7526974227183351070744) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1548349) (lf 7822338316140471222316) (lf 1548349) (lf 1548349)) (node (lf 121510733439179) (lf 107762944901188) (lf 121510733439179) (lf 121510733439179)) (node (lf 3408153) (lf 82466727821334) (lf 3408153) (lf 3408153))) (node (node (lf 17044108140551) (lf 7822338305145354944536) (lf 17044108140551) (lf 17044108140551)) (node (lf 46734412128261) (lf 8043735278220454035508) (lf 46734412128261) (lf 46734412128261)) (node (lf 1827025) (lf 666607514057605128) (lf 1827025) (lf 1827025)) (node (lf 3424585) (lf 1098986069003108402) (lf 3424585) (lf 3424585))) (node (node (lf 999887088878010510) (lf 918836589034569756) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 14027432077) (lf 9371909871923351961676) (lf 14027432077) (lf 14027432077)) (node (lf 68727329169461) (lf 7453151215494289850380) (lf 68727329169461) (lf 68727329169461)) (node (lf 3473791) (lf 1126035154961088616) (lf 3473791) (lf 3473791)))) (node (node (node (lf 22541666230281) (lf 1144052856904466556) (lf 22541666230281) (lf 22541666230281)) (node (lf 29140480991253) (lf 8043591156435308150824) (lf 29140480991253) (lf 29140480991253)) (node (lf 47834326425623) (lf 88520618999828) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114816703) (lf 1107963581578412046) (lf 17114816703) (lf 17114816703))) (node (node (lf 87420906365067) (lf 6641584554839210524696) (lf 87420906365067) (lf 87420906365067)) (node (lf 16980091037) (lf 7822230230848925761582) (lf 16980091037) (lf 16980091037)) (node (lf 6241869853) (lf 135250735710278) (lf 6241869853) (lf 6241869853)) (node (lf 3408159) (lf 882787997316579350) (lf 3408159) (lf 3408159))) (node (node (lf 100066162573463) (lf 9371927857734559154200) (lf 100066162573463) (lf 100066162573463)) (node (lf 5839118407) (lf 8043681236124437119030) (lf 5839118407) (lf 5839118407)) (node (lf 1876165) (lf 909801896485879816) (lf 1876165) (lf 1876165)) (node (lf 3277139) (lf 134148204068914) (lf 3277139) (lf 3277139))) (node (node (lf 10773132750418941878276) (lf 9371864809538799108124) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 5436465169) (lf 9372081016405773746266) (lf 5436465169) (lf 5436465169)) (node (lf 2023543) (lf 1107962482066227212) (lf 2023543) (lf 2023543)) (lf 900827138058944536))) (node (node (node (lf 756688309946753156) (lf 6198817656675055681552) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 11437260579666835947542) (lf 9371864816135868874792) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 9076798002144061571222) (lf 1107974029086474262) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3252619) (lf 1107966880112738324) (lf 3252619) (lf 3252619))) (node (node (lf 82209907429036952849072140) (lf 7379481339386699038744) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 17114325151) (lf 9298140893534214635566) (lf 17114325151) (lf 17114325151)) (node (lf 1826911) (lf 134151224066152) (lf 1826911) (lf 1826911)) (node (lf 3326251) (lf 115454224252964) (lf 3326251) (lf 3326251))) (node (node (lf 7969822190145161576596) (lf 7527028272577902870556) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 119310502109321) (lf 981894682412531784) (lf 119310502109321) (lf 119310502109321)) (node (lf 16980517037) (lf 882780300735184904) (lf 16980517037) (lf 16980517037)) (node (lf 3514795) (lf 9002956971651933814852) (lf 3514795) (lf 3514795))) (node (node (lf 12416524425) (lf 7822194193255813709854) (lf 12416524425) (lf 12416524425)) (node (lf 1728595) (lf 725160913262510092) (lf 1728595) (lf 1728595)) (node (lf 1144050111280234678) (lf 945832893065248780) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 918841536971112478)))) (node (node (node (node (lf 1409359877) (lf 981891933230809140) (lf 1409359877) (lf 1409359877)) (node (lf 1450159) (lf 954865386187816990) (lf 1450159) (lf 1450159)) (node (lf 64327672045637) (lf 78067741761550) (lf 64327672045637) (lf 64327672045637)) (node (lf 139105067032763) (lf 9002677718788222386190) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 112709673787531) (lf 7822320286348798918672) (lf 112709673787531) (lf 112709673787531)) (node (lf 12416622761) (lf 7822239236948668891180) (lf 12416622761) (lf 12416622761)) (node (lf 14564270233) (lf 111055640870945) (lf 14564270233) (lf 14564270233)) (node (lf 3375377) (lf 7748542319452104507412) (lf 3375377) (lf 3375377))) (node (node (lf 10182836931263069331460) (lf 900822190256619544) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 2105533) (lf 9298059832039456702516) (lf 2105533) (lf 2105533)) (node (lf 778321) (lf 5534662808028219293704) (lf 778321) (lf 778321)) (node (lf 3408193) (lf 115455700910116) (lf 3408193) (lf 3408193))) (node (node (lf 990895282853224596) (lf 7527082315773431414812) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 44535388872717) (lf 1117024661466447984) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577380161131920359472) (lf 5460875833932270125068) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3309947) (lf 1126035154961088582) (lf 3309947) (lf 3309947)))) (node (node (node (lf 1543577607) (lf 981896882039767116) (lf 1543577607) (lf 1543577607)) (node (lf 11879686313) (lf 6641602578033813061672) (lf 11879686313) (lf 11879686313)) (node (lf 134704470204565) (lf 141297176576020) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980598973) (lf 882783599270068238) (lf 16980598973) (lf 16980598973))) (node (node (lf 1171471) (lf 8043483061248158040088) (lf 1171471) (lf 1171471)) (node (lf 4094009373) (lf 7896161321232462676012) (lf 4094009373) (lf 4094009373)) (node (lf 138003676356811) (lf 1107993268392067105) (lf 138003676356811) (lf 138003676356811)) (node (lf 3522841) (lf 82470351699990) (lf 3522841) (lf 3522841))) (node (node (lf 47832447000599) (lf 7822347312344609701912) (lf 47832447000599) (lf 47832447000599)) (node (lf 117111747322053) (lf 8043744285419708792884) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810641) (lf 7453151213295266594824) (lf 1810641) (lf 1810641)) (node (lf 3260747) (lf 6979895346) (lf 3260747) (lf 3260747))) (node (node (lf 1318945) (lf 1080966175620202524) (lf 1318945) (lf 1318945)) (node (lf 1695823) (lf 7896161339924160348238) (lf 1695823) (lf 1695823)) (node (lf 136905641320661) (lf 675616912335618060) (lf 136905641320661) (lf 136905641320661)) (lf 878287698908119056))) (node (node (node (lf 79791760533807327459983364) (lf 837753103238496272) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 93091568025198314593337364) (lf 7527091329569755938856) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103366625961301253300994070) (lf 1125988427461771284) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1056895) (lf 675621312663830548) (lf 1056895) (lf 1056895))) (node (node (lf 113811198713999) (lf 7895963151853741735960) (lf 113811198713999) (lf 113811198713999)) (node (lf 8523341879) (lf 9371756733043346669614) (lf 8523341879) (lf 8523341879)) (node (lf 8389369933) (lf 137447611514950) (lf 8389369933) (lf 8389369933)) (node (lf 3227941) (lf 82470351978518) (lf 3227941) (lf 3227941))) (node (node (lf 117659959279767) (lf 837756402578735132) (lf 117659959279767) (lf 117659959279767)) (node (lf 1646665) (lf 8043699250522946633782) (lf 1646665) (lf 1646665)) (node (lf 974919) (lf 1107960283042971656) (lf 974919) (lf 974919)) (node (lf 3424597) (lf 909834881834991684) (lf 3424597) (lf 3424597))) (node (node (lf 12282355881) (lf 9371900838335818137628) (lf 12282355881) (lf 12282355881)) (node (lf 5436416017) (lf 725160912994074632) (lf 5436416017) (lf 5436416017)) (node (lf 69826975031351) (lf 945832893065084940) (lf 69826975031351) (lf 69826975031351)) (lf 107214867234844))) (node (node (node (lf 900812294652559497) (lf 7379409277394614468624) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 135802102669463) (lf 8043744278822639026216) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777753) (lf 4697915425) (lf 1777753) (lf 1777753)) (node (lf 3318163) (lf 909808493555761172) (lf 3318163) (lf 3318163))) (node (node (lf 97316511015049) (lf 9297942723055982067736) (lf 97316511015049) (lf 97316511015049)) (node (lf 499769) (lf 7600878312461798129716) (lf 499769) (lf 499769)) (node (lf 6376087583) (lf 141304022384744) (lf 6376087583) (lf 6376087583)) (node (lf 3457327) (lf 107756837699620) (lf 3457327) (lf 3457327))) (node (node (lf 18924945436) (lf 6641602571436743295004) (lf 18924945436) (lf 18924945436)) (node (lf 972891882211803272) (lf 963882482926272588) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 138554573095116) (lf 945830694041993224) (lf 138554573095116) (lf 138554573095116)) (node (lf 3457393) (lf 1107993268392362052) (lf 3457393) (lf 3457393))) (node (node (lf 2441260) (lf 7822203200455068467230) (lf 2441260) (lf 2441260)) (node (lf 185823505580115) (lf 141296639705100) (lf 185823505580115) (lf 185823505580115)) (node (lf 113643749955258445145505848) (lf 1125976880844423180) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 981891931754414110)))) (node (node (node (node (lf 2483134469) (lf 117660831924310) (lf 2483134469) (lf 2483134469)) (node (lf 3288719405) (lf 1116994972773449758) (lf 3288719405) (lf 3288719405)) (node (lf 102762974726248130400632852) (lf 882794047180668942) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144052860663316666) (lf 675618016410648590) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 112709673787525) (lf 7896161305839299887120) (lf 112709673787525) (lf 112709673787525)) (node (lf 16711622825) (lf 918836590108311596) (lf 16711622825) (lf 16711622825)) (node (lf 6241869907) (lf 135247849472033) (lf 6241869907) (lf 6241869907)) (node (lf 3522833) (lf 9224281845351552991252) (lf 3522833) (lf 3522833))) (node (node (lf 99516339658901) (lf 981886983549435928) (lf 99516339658901) (lf 99516339658901)) (node (lf 2105521) (lf 8043699249423435006004) (lf 2105521) (lf 2105521)) (node (lf 761889) (lf 639585918575034376) (lf 761889) (lf 761889)) (node (lf 3522881) (lf 134148204068900) (lf 3522881) (lf 3522881))) (node (node (lf 2080563215) (lf 9297969746852769595420) (lf 2080563215) (lf 2080563215)) (node (lf 114912724082829) (lf 9371927884122838220872) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846332147) (lf 639588119879991308) (lf 16846332147) (lf 16846332147)) (node (lf 3416479) (lf 1107996566927245386) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4764917767) (lf 963886881576763476) (lf 4764917767) (lf 4764917767)) (node (lf 16174686377) (lf 7895981175048344272936) (lf 16174686377) (lf 16174686377)) (node (lf 9002984002601856041108) (lf 882786899482673172) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2089087) (lf 78072305467406) (lf 2089087) (lf 2089087))) (node (node (lf 25840603766799) (lf 6346391613663047041048) (lf 25840603766799) (lf 25840603766799)) (node (lf 12685107373) (lf 8043744281021662281772) (lf 12685107373) (lf 12685107373)) (node (lf 1126021967399051474) (lf 115454224416801) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3293467) (lf 82468070113302) (lf 3293467) (lf 3293467))) (node (node (lf 47832446984199) (lf 7896161310237346398232) (lf 47832446984199) (lf 47832446984199)) (node (lf 8412634141899923931268) (lf 9371927873127721943092) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2105553) (lf 675614713312362504) (lf 2105553) (lf 2105553)) (node (lf 3457357) (lf 945866977925742642) (lf 3457357) (lf 3457357))) (node (node (lf 270353) (lf 7822320292945868685340) (lf 270353) (lf 270353)) (node (lf 12322848423588720590862) (lf 8043744303011894837332) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 139104933028021) (lf 7453160222693544607756) (lf 139104933028021) (lf 139104933028021)) (lf 878300893047848976))) (node (node (node (lf 92918464454789) (lf 6198808649475800924176) (lf 92918464454789) (lf 92918464454789)) (node (lf 134153036562613) (lf 981886984623177768) (lf 134153036562613) (lf 134153036562613)) (node (lf 119311441748119) (lf 882787994900373526) (lf 119311441748119) (lf 119311441748119)) (node (lf 2105599) (lf 9224047658170929299476) (lf 2105599) (lf 2105599))) (node (node (lf 927828394321764490) (lf 837764098891808792) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12819325111) (lf 7822320302841473335342) (lf 12819325111) (lf 12819325111)) (node (lf 14832853197) (lf 1107996569813041226) (lf 14832853197) (lf 14832853197)) (node (lf 3375401) (lf 7748542320551616135190) (lf 3375401) (lf 3375401))) (node (node (lf 84628054252200188107210772) (lf 7895918118056491204636) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 57729796874311) (lf 7896161326730020814902) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047028777) (lf 909801896485994504) (lf 7047028777) (lf 7047028777)) (node (lf 3424599) (lf 1107993268392083524) (lf 3424599) (lf 3424599))) (node (node (lf 1491118) (lf 9372080982320913285148) (lf 1491118) (lf 1491118)) (node (lf 16174948559) (lf 882794046778015752) (lf 16174948559) (lf 16174948559)) (node (lf 136905775538359) (lf 1125976880844259340) (lf 136905775538359) (lf 136905775538359)) (lf 954870333855924252))) (node (node (node (lf 111060205011083) (lf 8043492064049366286352) (lf 111060205011083) (lf 111060205011083)) (node (lf 1107989974287310998) (lf 7600842279266732589100) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 5973385289) (lf 115454224138273) (lf 5973385289) (lf 5973385289)) (node (lf 3482023) (lf 1125981278890770452) (lf 3482023) (lf 3482023))) (node (node (lf 7674566190327676371080) (lf 7527082313574408159256) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 466977) (lf 9371765743541136310324) (lf 466977) (lf 466977)) (node (lf 8523604047) (lf 5460866824533992112136) (lf 8523604047) (lf 8523604047)) (node (lf 3195187) (lf 1098986069003108388) (lf 3195187) (lf 3195187))) (node (node (lf 1286173) (lf 7527046286976412385308) (lf 1286173) (lf 1286173)) (node (lf 181424653697099) (lf 981897980947415118) (lf 181424653697099) (lf 181424653697099)) (node (lf 138553767592108) (lf 1125974681821167624) (lf 138553767592108) (lf 138553767592108)) (node (lf 3178869) (lf 1098989367538040902) (lf 3178869) (lf 3178869))) (node (node (lf 3288702989) (lf 7379508364282998194206) (lf 3288702989) (lf 3288702989)) (node (lf 981902380739748034) (lf 76970511835148) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1153058410315284696) (lf 9076707888363561631756) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 918841537642201128)))) (node (node (node (node (lf 4630814725) (lf 927851487487967304) (lf 4630814725) (lf 4630814725)) (node (lf 3288702993) (lf 7822338308443889827870) (lf 3288702993) (lf 3288702993)) (node (lf 121510330785989) (lf 945844441963970574) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727732084829) (lf 882783596854001678) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 112711552835717) (lf 6641530511643681980440) (lf 112711552835717) (lf 112711552835717)) (node (lf 137451705696443) (lf 1144016571477245996) (lf 137451705696443) (lf 137451705696443)) (node (lf 67626072694859) (lf 141300398080068) (lf 67626072694859) (lf 67626072694859)) (node (lf 3326229) (lf 9224317874148572020756) (lf 3326229) (lf 3326229))) (node (node (lf 954862087519273109) (lf 7896107267041817853976) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1728707) (lf 7896134304032744914996) (lf 1728707) (lf 1728707)) (node (lf 663585) (lf 9002650693891923230728) (lf 663585) (lf 663585)) (node (lf 3260741) (lf 107756837699634) (lf 3260741) (lf 3260741))) (node (node (lf 6375596047) (lf 7527091322972686172188) (lf 6375596047) (lf 6375596047)) (node (lf 14832738507) (lf 9298113888429124780108) (lf 14832738507) (lf 14832738507)) (node (lf 16846315731) (lf 666609713080860684) (lf 16846315731) (lf 16846315731)) (node (lf 3359103) (lf 1108000964973756498) (lf 3359103) (lf 3359103)))) (node (node (node (lf 22541129293831) (lf 1135024766928781398) (lf 22541129293831) (lf 22541129293831)) (node (lf 20535738419) (lf 7379508369780556333096) (lf 20535738419) (lf 20535738419)) (node (lf 48934106587159) (lf 909815645347594260) (lf 48934106587159) (lf 48934106587159)) (node (lf 14093889002893577273406) (lf 909805197034340366) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 43433863536647) (lf 7822131139562495524888) (lf 43433863536647) (lf 43433863536647)) (node (lf 12685058205) (lf 9372080991117006307372) (lf 12685058205) (lf 12685058205)) (node (lf 1810525) (lf 134148203790369) (lf 1810525) (lf 1810525)) (node (lf 3440925) (lf 1098960780235522070) (lf 3440925) (lf 3440925))) (node (node (lf 10256777044239291965446) (lf 8043744270026546003992) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 5302198343) (lf 954865387798429750) (lf 5302198343) (lf 5302198343)) (node (lf 1876163) (lf 9224047651573859532808) (lf 1876163) (lf 1876163)) (node (lf 3539279) (lf 1126010965704917042) (lf 3539279) (lf 3539279))) (node (node (lf 1319057) (lf 7822338307344378200092) (lf 1319057) (lf 1319057)) (node (lf 14966972559) (lf 9371927890719907987540) (lf 14966972559) (lf 14966972559)) (node (lf 139104664330421) (lf 76970511859724) (lf 139104664330421) (lf 139104664330421)) (lf 963877532305375248))) (node (node (node (lf 92919001391241) (lf 7600761199080276983824) (lf 92919001391241) (lf 92919001391241)) (node (lf 1098981675520925844) (lf 7600977385056530694184) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 135804116164759) (lf 909815645481811990) (lf 135804116164759) (lf 135804116164759)) (node (lf 3162371) (lf 909808493555646484) (lf 3162371) (lf 3162371))) (node (node (lf 9346855575561) (lf 7895981166252251250712) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819292335) (lf 8043735274921919152174) (lf 12819292335) (lf 12819292335)) (node (lf 16980353237) (lf 1098993765584617505) (lf 16980353237) (lf 16980353237)) (node (lf 3162411) (lf 9224317875248083648534) (lf 3162411) (lf 3162411))) (node (node (lf 101715094462613) (lf 6346436651858344083484) (lf 101715094462613) (lf 101715094462613)) (node (lf 57729259970569) (lf 9298140897932261146678) (lf 57729259970569) (lf 57729259970569)) (node (lf 16980517093) (lf 1107960283043086344) (lf 16980517093) (lf 16980517093)) (node (lf 3408225) (lf 9002920942854914785348) (lf 3408225) (lf 3408225))) (node (node (lf 57727112224777) (lf 837764099294461982) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027432081) (lf 1098966828892192776) (lf 14027432081) (lf 14027432081)) (node (lf 140204310192311) (lf 882782499758440460) (lf 140204310192311) (lf 140204310192311)) (lf 878297595452440606))) (node (node (node (lf 42334217707533) (lf 7895981161854204739600) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825639465) (lf 7379508371979579588652) (lf 3825639465) (lf 3825639465)) (node (lf 14564384981) (lf 135247849357345) (lf 14564384981) (lf 14564384981)) (node (lf 3178761) (lf 9002893894868871446548) (lf 3178761) (lf 3178761))) (node (node (lf 1220629) (lf 9297969744653746339864) (lf 1220629) (lf 1220629)) (node (lf 1564861) (lf 954865387664212020) (lf 1564861) (lf 1564861)) (node (lf 14967070927) (lf 7231754255613330292744) (lf 14967070927) (lf 14967070927)) (node (lf 3326259) (lf 6979895332) (lf 3326259) (lf 3326259))) (node (node (lf 4093878285) (lf 9371720694350722990108) (lf 4093878285) (lf 4093878285)) (node (lf 120410282221707) (lf 1144030866067931220) (lf 120410282221707) (lf 120410282221707)) (node (lf 17114456239) (lf 9076707886164538376200) (lf 17114456239) (lf 17114456239)) (node (lf 3424633) (lf 1098993765584617542) (lf 3424633) (lf 3424633))) (node (node (lf 11879686285) (lf 9371756724247253647390) (lf 11879686285) (lf 11879686285)) (node (lf 1744981) (lf 945844441829752844) (lf 1744981) (lf 1744981)) (node (lf 1153058410180837560) (lf 9224317869750525509644) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 918841537910636588))))))
set_option maxRecDepth 524288 in
private def p24766 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6fc07e40f7837e03da07dc1bf01f50cde18d833681f306fc07c418d837606320c5c1bb031506460dd819087070c741c141ad837206b20d4c1b903510cd618d833486770c6c19d43f9863e0fe21fbc31f07ed0fd618f83f484471954111433386360cca1fdc31f07f50ff618f83fc87030c741c04387863a0e1a0b5c1bd02d5059e0de8166870b0c741c245ff8cb617fa2fec65b0bf917ee32d85fa8bf3196c2fc45f78cb617da0d5c1b90355193632b864c8c6b196431a50a1837a4282050c2c301411b663c086d89f9b090437d81ee8e2f0bf42908fcd0e2d1c3638682fca18b0bf438c8716a01b09040f886fba01a1bea376c7a10dd9430e13082409fff00941b647318c0e3ffc39846698cd2000284fc6590cae427a346c75b0d191e363b5878c9fd312941bd4fbb8c0e3fa41f846e78dce181c385879090fb2a5c4b9807d10f91a2e0cb8033018a00047dd868aa18306cc081828302b516f6024821f00f6420a2d8c5b10b7a150a85fc23101f142f6283846282c3058409050bb8042008c0c650b987b6135c29d458d8caa163285bc3e301f1064e0dd8192a16b0acc31350a182860a2c85050b38a8e0cda858c547067542be19183c907250d8623b832306c142b623a812b02ad42ae0db807d09a2060a854c1b3055e01ec0c150a78ca2132c2d38628a14b09241268e6c9fc700047f1816ea147166418f842707f51a4e142847d0a421a4c0ab50a1890a059a84fc59b0c29427601580088673151c19c506ba0d60caa84dc39d00e6029284cc103099a41d284bc7730d2b1d9c34a5095844a0f44073509383660acc848c4d320fe18a43cd86c38ece1b0a83ec5950a85286e2a485428d97286c4da467b8cf61b2a50dcb8d02da286a18bc317061e080c83e508f80460022846c3f30865422e0da84d3020241fa83ac1b520e942262e38276a10f00ec0f4471185fa056438886a98f021aa2842c71105f9412632e9048a10706d40ad80eb0ea31aa43c086908cf3105c33c87508e1319ec38447058f421c12356c7670d59420603a8008a0ff0acc0c150658b46419283ec65d0cb241ee2a28570a0f31484349c6a90f021d8233bc6770d251b163d086c4a0c341843a74ce9863641e2662ccc50a9a33a283cc54720ef00ac19d507582b61af40c1507382ba052a838c49f1fa141be83181ca8d2f19ec34b501d83664072836c32920d7418c0e446bd8d7a1e5c353476f8cee1dba394c7710e511b7633d86dca0d3009c004506780e600222c7c22507a2163a832c2ad0c511e563cb8794a0c71b4c390c75b0e4141863c087988d5f19ec357505f87e21d1e00087470ed619a282ec65d0cae160282dc1f1079a1d1282cc15320af0004029865f0cff1e1c33f4fa9849a3ea282ac49f07dd414e2ab832aa0a30b6c0d5504f92e60ac44d9504da076060a824c6570b0540de2909037083118f629090490c79412e2908ff3209340b43ae479f8f3e1e843c9418f8376063a823c1bb05720b5c18c5041a08212d2821c31b07aa13fc82290430a760df4243833aa08b135426b833a985f30bc61683188e1f1c3c17e504387aa0f02820c3f707f240fe2cf84b8a07b08a40f4503186360ce2817d02f05f9069e0dc81a69f9b19ec3b4477f859e40c2350cfcd0d4119d633a877ea077148435e87970ebd40e626090388dd31e5c374503989d240e2050c1bb09c602840c8503988e20fa42908415206f1d7c3a6c7970e991d9633c87650a4140d62528feaa0673c0c2238f128d6314941e046638d42198c358816ea06309ec2e782fd1fe640be386902d8f421e7a815c37d096940a63c486a09e2b3c542508f0ca04f12342fe502587de408e0ba90218e8a1ace3bd86b297df2fbc5f68318a03f08bc15e8202990b320c6428318a03b060c12886bf0e031e04380501b8b36150a80cc0950011405e15e8256a00f0c6c80350158a8a150a0b2c1bd02c906960dc81a4a0270cbc1b750118a0612d2323c6470b05403e16b829a9fdb0c6c7f647438e861a82806c76b0dc5402e785854b1e1140260ba866b8d6a19ac37181f08917122c0b44fb79f6e07ba803c5470a8505a60de8168a00b002c004500387de0de4800c72d0e893ffe3ad878e9fe30acc7f84ffd8ef61a2a320c64f09e619027fdc6430bcd3fe632185809fef1cdc3b886c09feb193c27b86409fe7193c3204ff18ca2134c17e81830e1e3fbe3cb86bc9fdb10941fd4feb82ea1ad4335872f06f53fa63a2878b8ef61e2a3aac7a10ea91ce63d087388d471dac3514fe79f7a0dea7f2c66f03e1199633280009fc73eec3594fcb80e23f2a339c6730dcd19be372866d800219bc3364fe186f63edc0f84fdf804a00223a1c7890e851cb63bd872c8dc3007c0e646678dc2072433386ce8dab19cc36a4fdd8cba19647e94fdb8e361d027d6c0011f5a073234cc7870d313f660bc81729faf08fc7e783ee8e931d6c3a44fd58ed61d1a7e9c39b0add3f461f882411f9f1d243ad86fc9f9b1e2437b4fcb805200227e4c179002a04527e3c6f50d9b1e1c3664fc5849208fa341c7870d053f0e015842502453f063b586fa9f7f0de47dec0010e5a3eee3bd86649f73007c0e44fb78dca3ed63ad87308e371e1c38d4fb380e203b406c4fb183963ebe0008fad8d9a1e1c32f4fab80e200227d4c01b03990f363bd86e084470f34111855b0b19) (q (ReplayFast.packedGroup 6 0xadc151518788220caa8c1d183065946163a583eca3073f6c1f75181805604728bfc0230a8e109483b903107f20fec1b384fd208545f623f8505054945ee32185e0a2f312c41c2517785b645d628181a8a0d7007c83551738586063a8b8c28d0bfd17ee2ee85faa2df120c2fe516d88be16741fc516b852e17fa8b4c10108ea055a891c509028a0b840d4510b87360e0a85cc49102cd42be0c280270235427e35e8156a0df12442ff506d918e290c0818960a0bb12c42cf83faa0b30ea4891504789ae13741fd44ad8156029411880fa860f0c1c2565043860e42e229dc30720850c661839046854b0c1c29d42a3860e0c6212ec2a305fe0a9212dc25d0612096a824d0fd0655265e59588ff0206265a4d9c16d13653f7600f8fb7a0de0caa31ec4fb05aa18f2677c2d50c7d33b627d82d50e2d3346816863e99930fcc25a4cbd81da01a2654c205228d327e1d7872d06ed3256007802f20b132360a9891698f7109419d4c738e420caa294c01b0a51308e25083ee8ceb19d438a4c05880e0caa5fdcfc104792e3e7db837894230e24055468d8a7e002232ec4a31fa1031634680c48cb72844500812f11751966039839d0705195e01583368a6f007c1964529849a072a183c307209214dc294905d042a0f022a9c01f20d90c5e1ff90f6861f442c1bb4307862e0c3c1838657197a33bc2a7855319d9195e18783070a9615346648cd10aa70a6c84f4317862e327c32e865b0cb2195c2a985750ade07cc29e8b8f0a9615346648c730bc6007c13090af19192e3e32d8657197a31ec2a7801f19da178c13090af1929154e64f9049040a197432b83890746154c65e8c050b020ef400c8c23006a3f922a9c6010cba196c18783070a9a2fec00c829d03e21b9439083290aaa154c5c74c9f9fba327c2a68ca8998b07647dc4317862e3312373c6e703e10c5e32c865d0a8a15bc1d18316a2cf1e543895165893e0fc28b1c37d0965458603983a307053f762a38fdca2bf0a342fe40f7800603e407b823500d945760c68191057e04828adc4e10572064286cc2e50355318e10290d898c3318c6308318a2b31e543875157879a450a8aac26103a9454e33781eea2a30814130900ca1bf00bc86f46478426191a2d5c4070b55453e2318148a29b387c1aa8d12a29707cc0f7502fa05e18fa8a4c72d06f1442e8858732a28f430c0eb5145865a0ffc1fd5143802600bc332511b8062446a8a0c241227f3f0433440ad815a004c0078e5a815b350c00e8d26815302b400180a8a27b0814345513b804201b22fdc28d0bf544e61328240a26f152c7be51358d9e0f340f75133849244c60f786fb8df608fa897c49307f644b61ff912ba1fa0cb2894c42107f5449e2a48423067544961f0848706d112b625484ad0a75448e0148336a243152419b511f8b3e0ff288ed0fd0651446e0168e1aa0030dec80083eea2333f041205117848e44567e0823ea227128486b5111a0020dea346c68d0dc9443e13290fea21b1d1c1f6510b8ce607b2884c01121a9441e1d79105832a0372881c15d2203008c03650ff849208f287ec71b000143ee00a866ca0cb419431f50f983b2075287bc5eb0b5143d60168670a1e704f4878c6a30cd143be016866ca1db19b437e823ca1d719c4874c73306ed439e3948362a1cb124409050e38b521d7c37a50e18dfe08f286fc00f0cd9437669b80131d51436e0ef80110391436613081d6a1af0dec8008786a1ab00bc33650d3842a074a868c261219f075c0ea90cd840a076486050cb9f8e073413086cf03ae0f3410281eca19312843c387451fa20f3413090c783e208140eb50c18cce07b2316c5970c5a186280ec409203942d601680df001a19943428088a15f09247e3c23d1f8e0732856c1ed21330764848c20503a5286e18d8597143541fe0ae811ca0cb1d943d4504d84161bbc32f501d803a3fc61f68fdb06591e862d3823e8f2f12841bd82410f131bfc399478789420fc23c0c76f0eb91dee217854920ed1dde0d9904c8b7b0f3c2de433986360ce2349c1b50d251dc60d990908ed70aac80e476988f242623b3c1b31fe11d8e23c90c082c3008c0b0436187920d823b0c1b521591d6e26490ae8e57194485a47198ca6419232ac1b320fd17be32985ee830706cc0c1463f8c9e18fa31cc64f0c7118ee327863a81cb06dc07245ed8ca617b2075c1b701d5039e0db80e682b706d40ad4155836a05520abc1b502ad05660da81588c4b194431246298ca218a2311c6510c45189e32886268b1719542c546f38e321bca385c7670e5519c638586708dff1c2c37f46b98e161ae234fc70b0d3d1ade3ad86b68d3b1d6c34e46898eb61a2239ec7710e791cde3b887368ddf1dc437747578f021d5a3a7c7810e9d1c9e3c087268e0f1e0438347358f2e1cd201cc7a100711ad63b586b48d371dac34d46858ef61a12340c7890d011d7e3c387768a431da4290475d8ec6148238ac7610a411c4e3af85208cfb1d7429042fd8e2a0bf232fc71305f900e633e80388003197c00046718ce20002330c66100013f2e18d8fca81d306dc07441a38362068a85dc1bb2175409e32d9026a17f06fc85f50b7837e42da84dc029213542ce18d90b2a14f0ab485350b1863642c284ac1b72129163e32a858ea0ef0c6c83b504586364112828c1b920a1405e147901681fb) (ReplayFast.packedGroup 6 0x3940ec81d3040a06fc0dc886f037a2144093866512ca0f340e081ea81cb06fc0dc886f037a2144093830d06260c5418280b3185d014e0df81b910de06f44288149112204ac615403f8082009c010803f179e014c023803d061a0c4c18a8305185e220c61a800b016706fc0dd8001223a1b341c480e50391014e0208027110600fc0108bcf001606e40dd81bd114a22f40b689210166133402940b3986a06e40de891d0656423439181490ce200bc61540538082009c01f8883186a06f40dc88bd037622940b6890f0166248409686250c1e014c491879b0d861952312c1bd121e18461868305054104b6189830d0a6206f42d0840704be310c47a84b10b4e18d449140b3837a24840dc88bd03762294295853109721804308860f124a248c27d82d50caa334435d40538c02183c49182b30c4900fe02088830166002c0138021037a06e445e81bb114a472402981bd037222f40dd88a50d1e04b4086891d211a247c4c288cb209204cc01f8bd0930b0c4c18a81e8825b0c4c18681bd0259259600086cd037e06ec88e81cd071203960f980a880a72f5c63680e50d1e316486f802f0dfa000433f805303b207541308c870e3f091c11d468f837a06ec452831303720c340a4908d123a0434096c25511e903960de81b9117a06ec8e488a48167010401080271106000c00580b301ca2f5c01e815318b204b41238c86825b06f40dc814704c243b464340e58006010401380210166002c38f812d0202276c4b281b90082009c189830d01ca02c44c240e5808e088414180e50d1e1a4436c80390a9a07824edc0410006009c01080b3025a0404005831303720c344b28127130b09544fb412d8016000c020802700421c7c02380b3062606ec186812d17a925960df81bb0ce2000488e87230d9a0e2419580a9020e07cc0e6471f81660c4c0dc81bb061a06f47db895112ca1c7c0e78147133a04a412a81bb131a091c62a471f837606e44a880b3062606fc18680d5130a02dc609812d84aa091c4c640b3837e06e40dd81bd17a6054c0238c53028e02cc4a88965039e03540968984816706f40dc8bd302a6314c0a38047037e04040598a3f13ee073c06a8ac3025b02dc60840b386260c3412a40419106002c18981bf037206ec1868315060a2fd438f804110de25445ff91c5037e06e4020886f037625440968a030e3e2ffc4ed81cf13da000c06a8be50166220c5fa800b06260c3418a830517ce2fbc0dd81bd0ce2000439191cc80831c7c00181bf037206f4639812717d6051c879911917ce008c5e5802d00822f9443d81cf01a9446638f8c73024e2fac0dd81bf21e621745f881bd0372051c13082410dfa1c844418bf50016040c19550f3837a06e438f8c73024e2fac0a38003037e02c401e8be5179603540e7806e98e7471c38f888317ea002c0df81bb22322174096810317e243cc63986fca2331c7c5ff91c711062fd40058313037e0c3418a8305037a44645e5806f17de3edc8e05119a38e1c7c00591c3025a44fc88c51c780162f9c0118bcb238604b48a08bf0a23343cc5f850f98e361b341958107039543ce080823a97ff06fc0de81d9008e01bc5e5471f91062fd40df81b9037606f442888a5117a04b48e38bf1120a239c0e7806f11962f2c01f90f904ea2fac879843d17f2111c5ff859d07f20ffc88c800b0e3e0caa8e5c3af01ad43ce00590f2a1f330242a78bf8825b06e40de8261028e2fac09690f9239504b60dc81bd026204b445e51cb837a06e4130814717d6220c5fa800b06260c3418a830517de473c5e5802317ce3edc45e91cb026a247c846891d021a3ec27dbc10302023eda8e7c315062606f40dc8261028e2fac84381b9037a276c09488caa39b1b3419581cb07fe090c08f51c7800606fc0dc91c6a11b14d4298908ca39706f40dc88bd239305b449051c7840a02dc06a8be4a38b040c0808fb717dd470e0df81bb037a2174452804712ca47068e081cf037a06ec45281b912a2051c4ce812917d547060dd81b912a206fc42e80032381220e00181bf037206ec0de8025005200ac5f38bcb110621744a888a502a6011c5f58965028e073c8e0c0d5238a2612441c02500522f2c44181d92381220e0128029179600ac5f38003062606fc0dc830d037a470c0a9810117d6051c12a888313ee28fc0e780d51586471605b8be4a38700a401591c2a38300a4182831506260c345f7802b2382077c60151c397ce0c1418a8313061a2fbc0de825517e2091c47a51c197ce0c4c18681bd1196040412a8a3ea37f0d7c1a98bd8a37b0a3c14381d480871a74390866d0226010c1954cc989aa13f466451bb89460fc2875c035076643aa8dcc06d00ce12041f182a48ea3001c11a822901b111b6142847d02b21d44074446988da149423451b78a7214d41b445ed850a17b28dac4a307dd46ce26d84b69fb70fb47ed832aa3630ef41c151af84e2075a8d6c28b03a946ae173850d035546a61a98328a34f1404308864ca34b0b8c326504389fa410a8d1c50921b1400624f90008d731ae439951a181be01428cfc21503ad467679783551e4905ae02f816aa337178c2f384830bfd466614b81e8a1af127c86b5197888a444a8cac4b1223d410e2409042a3270a348af85ff0bae40528c8c26d0545463e17081450a1206b28c6c50b231714342c45189845e))) (q (q (ReplayFast.packedGroup 6 0x159c5c584d30eca1e6c31441818cbe1c5c33b818101cd06860de891705f22e2423e865305ea05ec0df888d0372284c0d7851b170e08941e8817d033a066416882cd08da2b4c0d08a008a3706e450981bb23860be45c4865305ea066c0bd81bf111a06bc0dd851b218a2fbc3ce8a9b00f6301c05485651716162e26986288a3706f448b82f9171211f4329819b02f606fc44681b9142606bc0dd821f04362a6c569858b0ad215ec5c58b710d96134c31483cb09f6459a17cc535062617fc2a2881922f90bd60cd817b037e22340de89170372284c0d781bb05f209f4142828114022e2458191190d9613ec17a85b70b762e2c5bd84d308f2040c31487710f3601ec03e876515362dc41e88569170d0bd60de8917050a2e2413e8a010a6a45c20cdc1bd122e14d42d0819b04fa0a1450091711711066e18685310b420bd45c58635037a245c40c8535033603fc0818b7b087610d42a385138b3e150a0cdc1bf111a066c54d821f02f606f448b81af0b46146c289847d21522e2436191c105f9168e0df888d03362a6c03d821f037a245c29a85390b7a2d9c2d1851509a213348418b7116f600ec80945a3837e22340de891703362a6c03d821f0b4205ec0dc8a130a6a06bc85490750d7e1b0c02386a914ae055c8b581991712194c17e42f5837e22340cd8a9b00f6087c0de89170372284c26982f5171211f414285a301fe1d9c0cc868e8b470bd45c485a3160616843b742f58b4214d418985fe833716840bd81bf111a06f448b81b9142614d4189830d0b162e2c32884d317de0bd41128b870bfe15a45c48b710b4611f41e5807d1606097c07f81830eee1afc0cd86a902ad2fbe2c58b8b037e22340dc8a1317de2e1c2b48b71079601f4732867701ce02dc05c90949ccb06fc446858b17162fbc5c3856916e201f40bd81bd122e0c4c18686c12156422c07f825916052fbe32881bf111a06f448b81b9142614d418981af1cca17fc5c4458b82f606fc44681bd122e159c2b68b8716e201f4268858b0d82060c07f876f02022c0a3b7c313061a09622c5c1bf111a0f44112817f8ede162a0bdc2ef05e20abc0bf82ab02f60acc54d8b031716159c5c391e5037e22341e881bd122e14d4841847908fa2dec5f78b88a3cb06fc44681bd122e0c4c18a803b008e07a452b51e38e9e10628f0c6290796459a8efc52b060a41f43264cd18aca28623c0c3d10f02163a070cef712ca16840df81b9035e06ec0de87cf10b6253c8ef84ef0d96193c66885b50b6e047c4d5898b098211e41408107189e12942518c3f082e473c3a9874d17ce1abc38980e102b533460dc81bb129e0b5427789b3143213143118cd10f2545f683e917ca3bf14ac18289ed0c99477629a8313061a14c407f81030202096421a8afea3b73f2434c8000940306e40dd8b43140205b44cd51d980e60e128ebc36900d14756094827d04d1474e112858aa3a320642a151cf80e60e8c1c246c980ea0ef406b466f8cde07b2141c2830d9147361408768a39301c406b51c7840a035286fc6af0d2e437a8e2c6430bf9470e16a82d10d9615ec569509596ee15f45694cef89f633ba0d0c047039e295a0bec1a107a2089438b82fd02fa060434a86ad212a065c0ab41a1844a0682732c22508fa0a1415991c3034306840cf819b05fa1a543568e64a3870acc26983d1044a11f414287170a4206740cc8697212a05e434951c18372284c0dd82d5059a1b2c88c8b42a34f1ab434a847b21e545f629a83130bf9446629a83130bb617f2879c049079e437e0ad817901d5427e843815a8d93011c11086c902b5423601d836ca0931c54823c75708a1408e0df81b910da089450a49b1837206ec50b816d136126ce0dc81bb13653ede0df81b910da0f441e38a150af2283277bc1b9037606f4451816d1175399684a817902ad19d6329828508fa19d42f74a19837206ec30189b393662862316c4d70c59396e64b8e6508123bda64bc4070816396a2bac36f07c20f6c2ba4c7f83f607224a8c1b3036e06c442a806112a131ce27e8464985f06cc0db808697ff325c1248c7e97df0a4c2dd85fe97930e6c1c24a0384ea467a4fbc2bd04a927b62ca901493b7166c30d40c5818a07c24c2d1bb0946408a4b2c5970c561862487d1150cd1232e399837a917b1434326489587a6167c823859f223e45f41fd489388120fba448c1fb1f92073434d86d0911700847d54883a21613fc1c248518a9a300a363c1bf037a0084034460f88923f4206bc1bf0372035a0edc535037e14e40de806700de00941b4412d877a036a072c247219502ce01380a480a70d5401f4041848e08fa01fc1bf037206ec0de800b110601040138021007e2174428886f00a6040c44780b3211a04b2059c1bf037221bc0de885103762174189830d062a0c140a488910256314c5e88c591f6e077c6304053837e06e401f81bd10a206ec42e80410042009c441800b06260c3418a8305179e2f2461a8c2f00a6183c84680e5111e30ac2668479028e1a3c36381bf037221bc0de8851037621740d783051116224c44a84fb034600b405989650506076c15581570d931aa484246c78d8e1b247f786a903060bbc0ab48938bbe469a347c2e905d6189684f81828c1f06fc0dc886f03762174096c16d112503961898041004e0c341828315185e002c01f8883186a) (ReplayFast.packedGroup 6 0x101c2048e0e8ab3124c2ac456d806e111c886455987120e122a8c74707dd146e3278cec89df193c3bf4283836e0a0a275c015112113660d8863c87a706d433a4225803e43e20c0c3d30301039e11280e6859b0b348ea44bd802e31fa25dc39b1105126e14091688933008465e41058b6e041223ec29701c111b62cd8ffa88cf166c8bd43d189a61caa1e3c4d30ca90e4e17388bc865f12348b542f9853241ba178c4830bf50a162a3905884cf0a6485c422180260d7c19541a187b203e20cfc54d1c390606297853307aa0cdc19a85490869039e1e880e7212e474a0bfc4bd0a4612ea0bec20f03ad05ee13a81d6820b0b0414980eb8c6a14b42ff40e389b218d2070c4890bfd011e15d860d0c6900f6070865302f606fc0dc81af03763bdc23e828501d616842a28965008e05b4263886d0fc6477c36584ed007a01241e784eb020a1d94178821f0f3618a44ef8567136500f60bd81b9037603ac2a28965008e05b43f191df0d9613b40df886d098e16840708ef708fa194c0d7803d07961d943c180e2807b05ec023816d037206ec075854512ca1f8c8ef86cb09da06fc43684c70b42038477b828508fa194c505803d020a15a44ef82af00f641d408089f50ed2150c2d98a0e820b06e40df886d035e285481183d108d901163a686a6807b06e45058a09037e21b423e85350a7200ec022803d223a05f41b7877d065e1d3450781030831011e075896502f63bdc0df81bb10b604140248045007a269402384c30982126c4d3911d030226aa023c17b037206ec4a781bf10b63bdc075854512ca1f3c8ef86cb05aa13bc2d080e1050a11f432981af008e05f43c187850eca43141e583d1134e26bc2b48565209d05f623e80e38b9217b2023c1bb037e216c0bd8ef7020a011c4b181b9129e03ac2a289650f9e477c36582d509de038423e8653035e089410f821b01c626bc4b989830cfa1d942b387050f3626cc38c817c820b06e40dd80eb0a8a25943e791df0d9605ec4a784ef037e216c2d080e11dee0a1423e8653035e04140bf89af033e0bc410f89730ad2159c4d391e11365067e0dd81af1dee06fc42d81b9129e13bc0bf89af05aa067c1e5846719a2269a0bfc22507a2067a082c1b90376253c075854512ca1f3c8ef86cb05aa05ec0df885b1dee038432981af098a130c26084990936125c2dd89b3134e26ac66c8ce5135e15b42df839b214608944b9898b1962313c1548105065a068439181270ce103ae0dd817b05f205b477b8221098613044d5826702f6088417c816d0376130c4d384c1135606fc42d80eb135e0f4411280e11dee0a1423e8393032e05640bf86aa84cf06ec13389a6872706fc0dd885b07a20894142847d0a6a14c407486910d2a1aa43b9815b0b1e03fc2ac843b065e2692133c1bf0376216c29a85390076012480989a4844306fc0dd817b05f205b442d80eb135e13bc0708ef708fa194c0d785510f0105f60dd817b02da06fc42d80e11dee0a14022803d039e19b450086fd025208fc13340eb837e06ec0bd82f902da216c27780e11dee0a1423e8653037206bc2dd817d12c60884290875d0eca1a5c35787370f360e4c4b9821f01d6269c2b283c71366413c30187170d960b442bd8982872716ec0dd8ef7050a11f4189830d062a159c4d987191316097c07f909e81d706fc0dd885b0a6a14e410f807f01d60e4c01d804906420dbc4d243c78b7606ec2b48565209e189c4d9422182f60be40b681bb037e216c0708ef7050a194c0dc83cb078e269c4d4856912e615e410f86cb05aa146c233417d82f605b42dd81bf0376216c27780e11dee0a1423e8653037206bc2d183cb078e269c4d4856513660884301817c844305b40dd81bf10b606bc77b84ef0b76168c1e589a70aca26cc2b4904f008e0884233862703321e6435481588b7706ec26284c3136615944d345a3808e08840cfc19f0a421a5c0744467837e06ec42d81af0a2a0f2c4d385690aca413c4d990c50f3a189a17cc1b9037e21b417c9023043e086c4ef89eb0ad2282c1e5857b08cd0be60bd81b90376253c26381bf10da038477b82850ca606bc17c86cb0a36119c1e583d1078e282c50a8a0d0ad215942be89df136627ac157862705a64562233c17b037206ec365851b09da253c26380e11dee11f432985350a560c4c0d7830d0a620c140de87650f361cac4d9863513b6186c2cf91dd0d26049413b84670cb5146e18685310c0218d450c44eb80920f3c236d0df0a410be60bd81b90376253c26380e11dee0a1423e865308da06e40dd894f037e21b429a81af0a723edc29086970d5e437c87982f888db06e40bd8ef701c2143c2758a0d0af228540dc81bb129e06fc436828508fa14d429c91d30ee61dd48d390df05f3423450440e182f614d418981b901c205b450b85ff01c205ec0b681b9142e15140dc87e322f903860bd8535062626c407085fe82f706ec0bd89ac833f065c0cf82f5a0f205620d0c47d050a1c420cdc55f0a8506061978cb082fb15e4365417b837e06e40d781bb037a20645098917111a05ec17a82f91712194c23e81a10a8a25948ef86cb05aa05f45c3818116ee15f4569821b016e41320c0c1af0372284c0df888d037a245c17c8b890ca611f417a817b037606842a2881912ca477c36582d502fa2e1c27d819b078e02e40c0821f1536)) (q (ReplayFast.packedGroup 6 0x732072c01703f60392732c01b1cc943ce2a28f46a1c3005c0fd8fac9c03151470050df8a1606a285cc6cd1f9d3db62a38f6ca15b15147ce4ee98a9a3ba2855c54d1ba142a60fd8fa8a13f09d48674e1d88120d1470e4fdb849a476a34cc6990de90d161a583451fb5425e2a68dc4a12b08d40d0508d80ce42dc036508b8812101c75050758a9a151c6ef4dab8a9a36aa837c24903f6432a82cd0ad0979414e36e87748e0b1024382504f82ea1adc37e503d849608fa81dc54d1ce5408e2a68f40a03b41e40ad5013871244b27fdc44b027d3f7612381cc9fa3153477a4fcf8036091c0e54d1d80623472654cca903e13efe2a68f0e9f6f42b47dc4f91806a19b27b6c5451ed93bde00d82470d2539961268fac9c8f075c14481d29c8700d43384e4183aa45440e94e2f84c2054409e4e2b84da075a70ec6710e09276e01889da9a970d4c6a54e0f888e3f42705c1d303ae0a240f44d1d806e34e2676c06900ce0d3c0ec855299cb04c47e84cd9806e417a668c27503a9183613a860c997b15347b24c7f8a9a3c925fdc40720d52fbe37f87908d1f44243474b87801e0d548c34b718a9a359a5b3c54d1eb92bf601b84470ced295e2a68f908aa312842a84a198a9a3a4250bc4a11fcd28562a68eae941f15347314a0d888e444a505c54d1a95282622491ba9403004400d8d2a93eb076486949f3880e102474448b9844200bc87e4747a2921c721f5c4a10e8e0faa348c54d1c5d155e291852d08c9103e7e2840d8dea1be436683cd039642640f8411382ba41cc8d181468157044c348825b01fe02ac29e89f307fe0fec2498557117a10342078719003e22e460e8c191c6646f412b89a9054e3f1437e86b71f6a05cc0ba837906f6060c27c838b207522e68b6854d1c2e00dc89f88b88d231a4412d4291852212140b449f3848627cc70d8e391c6e1c6c37a8fc51c4127ce2a68e1d003e22e437e87210cda0d1419549eb86be077c7ee49b3837606fc051478182ee05ca055c9b30155067e01b866c8157090c055819f1c3638e471a8e331c6e1c6c3a08c228e37007c38d419f81560cfc121854d1c7e1df44d440ab8d22473c24983a3048602ac70d8e391c6a38dc704801f0f0102ae0cf833f0aae01cc055451b8362146a3b8c53d0ee117b67e783ec822717b408940a7874e03d4053465f8dfe19c4323c137048117b62f683ff0a7a27ac01381230cbe061c0c282f913e626cc1fc83fb09fa057c24284b9054a191c23549f38d2227aa4d9c9b3067e101c2ab49eb8aae10443b349db86aa44724d9ce39080e38d24d8c273135f084c0eb49ada19e09847e645df8a7a177c30d86130576403a2d1c2d70545163e2c785a285b30b5c16c494f93162c0c0b689f482bf05740af814303aa40f40eb48b99c8a3f1471346478a7a164432186470b06178c107919091232bf419e8af885b30b640eb48838c86184a395c1e703a91b3e29e85810abe184a363caf313e604ac478469d8d3a27f409488fa82cf0a2c0b3469d826a04bc45c4421837a06ec08d4163845603ea08ac7230659044e08a81130aae1c644d48249003e058c0ea81d703b20814100c1cb0d9e0f340f841638aae1c644d4824904c2253c45e801f0a6e0cac1c4834f112209b413986c702c6074c0f282a3030a0804857805f0151058e29f8027001214f40e7806b00da023407a82f902c6048c21082a50c92116c2f041d184c20742089c5570e321d9c4d4824d047e093400f86fd0dea1a7439086cd0e56044c19581cb1c6e05441a781d92276220a4d4ce21134f153471349738396258e5fd86d0929f438439148bd917a38ec2a58e36917b153c2a68e46912b08040ff82a29123220c68b82211c6d220e2a683551a39216e613854f18351e0e36a86ff07a51e0644987410e371b3438d875f03960cac2ae85a8822b045471a833f8a9a390208ac719022a1a442ab833f1c6638843bfc2490efb12847eb433f803e1534713833f0dfa3f123b8c6430bc51dbe25083788d271b4c37e83d387a6072a21bc037088e417a19fc7210e921a4a08ac719064210dc3b787670aae093408a833f1c4238dc39586f5047d0456126801f022a385471b872b0dea1d0400083ed026e08f4710472b803e1b3438d90530a510456126801f0a9a1c1470b86d5088e3ea40f9811487a707648aa823c867f09342a787050daa1bfc29481d903aa098413a872a822b1c1434f811502ee044c2a7901d07da0e24268874101521c6c3af832b0b520cfc1e483d3163a139c1ec83c08edf1c6403983a3239e124c2ab80ab81561d9e704854d1c1902ae00f88930e821a64366871b01560caa2abce390a9a3912055c24d0a523ea408a81130aae07cc0bb804d0156008468e472b847a38aa38cc19f1c35116629e82750c8611b40ea85e308b245aa382c01d0d2f1d2c391869387da0d0c195469180e614fc834468f8da6072a33bc6710e961e1a33ac4a106f517b61ff8c25082217b232fc02702410e5e03983b9072e0e0a22bc45707f1196e2589179112a0e1a32ac2490396194e36686f51f8918f62508fbe88731d1c8da4437887214b421b460d887a11b22fdd13f1f8917b60de81bb023e302a2f4c43d04c217a42f245c9880e09248e784931fad16fe1c485368b7b12dc01e45bb849216ce2518fd68b47382c2088e428917046c24581228b1f) (ReplayFast.packedGroup 6 0x3e1e11c80f89c6f0b7c11682a299cb12342fb48b98ae615bc16284df0c69183e3079030831f0b1c0c74787871a0de2351c3e10add186e24882990bf9183e19d904307f515b62038558815701e405544ef89e613ba26cc64f09b1144e18e851283330c7480d40a78042029a098c6512125010e00e80428187030c2a685e30186111c098801f21923c22098c5e301862bf47848afd24923e5c01b84470ada17ec0cf813107fe3e548a486d30dfa3e642ca81988bc7030c2a6831d0bc6002c00c801f20ce37122f1d2150187178c0618013003e006477d8dbf1a8a43243078195032e04d470d879701da01c48e5460f89421ae419390248bc7030c00f801900160c747f8413b8a4a12d209bc2b70535030e09b813b0186086e7ba854b1ef104ee09b813a833318ac0cc413b827600cc3348fc1241e030c09283e71ef6166c8f0824109260984321861b0c26179c2f182bb09060a6c23282130a0a162209dc1370275066690183d28277030c719813b1df6030c7ba83e723e63ddc2a2862b0b36084465a821521a6467c3218e2b04c2162430a86131f9a0efc8c481fb096a15dc1d58de48277030c1f3923902fe09747bd9223103204c46b692131116224c86981991bca076436984bd1df504de25081370cee19949108668826f128409d81750d661be43a28241026e1e1a09dc13319c9030e061821b006648c4781821b006648c406186691f8202bc11f82471d1604ec71b421b8186086c2f6ceff0b53152c781421b818616a418e85ed00ea086a2f6c60f0c8e38f210dc31d0012086c20485ed0c8f165c80a45ed818617b491886650cd23e3c3598fc10946479409845ed805e17b474680231aed17b60cc81310dfa191a10dc21b23bd16a606185ed23e638e4922908100ea16a410a83bd00ae03622f6cf870bda3e1210dc21b0ce104e61af81df2341012e02580888187030c35188b9063a38dc20484070272386a71bc6691f8209041308665079a19c43a5912b07de0fb41c48493026a47641c08fe3075e075c102868b03d602146ca48b98066386a32fce5d0046351210dc65f07120e1424983ef204a484c67240c38d4638dc8f9831d24a2030c2048139827627b474440c38066198481480010d9a19947fe91dd0e461d2c0cb88b922560e241f783ed0656124c21f83c907020ebc34580c3040a086c0e981d703b209847e78fb9039604e403f8245210549464f68e389c6f0c7471b80330bf627b47c246a38422049406ec075042a0ef48c680dc827700cc3348fc10d460ffc0cb813a9c7718ac309413189461974098905e8c1f0494251860f1c7549169228f8a941b0ecc506524f8a9e3c2a2f4c151024104ee8f08fe3027608fa2d4d0d31c7108f620382490b520fb42f4823c8ab31d2c3918558a49b16fc2bb4ff1a0ce36fa32fc32d1fe2197c39151df8e961c8c8ef4bef97de1812840c31d2101492e3158576a30b11148c24e038a9e153470146938d26224a924c0372461491e2a78eeaa48b35cc0179230a487152c7c54111836606d4088421184e608440eb5241836206d409c523f888a3c7291ec44507d948ee2a78f4ca42b00dc913434b869646ea887c0190ce1100e799854b1e5d0666251874907de100c8dd86b702ea05cc90a8197033204d4905900d1f9a085c157820b0ddf1bbc0c145d18ba2172c88782409c773b4c8f08e3a8c1f099430752138e8a1d2c35992130ce148e625184a11ef548de2518f7aa46b36d41a98db8a46708d407d510f97de181a2f6c449080e17b488752318cd23f0489c413182622612917d1b5245b1d246545021a0423f620a9c62b0b8904f601781530279435600990d4a4571adc8f852298dfe4812913c66d1951400e2509002a44b4424654c6fd0dca32a2911c02f228619a482f92218d663f048f2521f871a07ec5c7521d893e3f8290dc61d0aed48663aa84528b7b0c14298830d053e16f290bc24b0b65258e4b18fcea42b128c8dd9213826605d2908c033032e04fe09f8668a41f128c8f0c033032e4782906c6af0f55482e00c866c827f1a8c09f514b879a452a904c29f007919ee7f981a30cf61eaa903c4a506f148160ba81310481480e12185c48e57092c780426b84d61caa900c7370d5547fe009835f005e44728fec07d132103160cb80c4a3f7152c7c0440f803e092420750b9840a07c2720c247047e390437a81d9217139162a28e44a3f315147444ef78cda3bda8fbc5451f0947ce203801f04921c6c37a874123e60002861d0c3233d47d610285848d730de435c8174a3c3478433451f387da04dc11e504fa09e09023a3c747065944462509111112547c60cb8174a3df05dc08f413b848605dc1f4811f02a204ea8f6c1bd061a06ec1898257023d47ae6f591e983f626b22aac5550b51479e2a58f328ddf1bbc36051e582ea04d412051e18d6a05d22acc5590659477e29b85598ab20fba8eec0330ce146368c681a8a3ab12d430d51d3803a104489548cb8766390c46551c380362bf28e0c54d1e71469e2a68f08a323153473e51878e6e1d728bec787068e0dea883c205220d3c5e2a28f169dc31514770517b94063a8a8b4c3490f0d1a4e3a48692a2b31d3c20b51518a8a3a828a4c5451f29308e2038c22a277007c00c8dc0a25b15346f94345880e0d127fdc1971ff544662498fd8a1f3104438d41cd8ca6)))) (q (q (ReplayFast.packedGroup 6 0x78202cc03901de016417081410a1606b202cc03900c206cc0db81b110aa1f344a8805f129601642ae895b0922464a02cc1b300c206c401c81b710aa017c4a88059007606cc0d8894b0a3e147417d82f703c21b6c385834306c50166077803900c206cc0d781b70362044407a805912ae050c2428505054a0f0423284a707424762077c03900c201644a880ef036606c40308039036e044402c89570286017c4a5828b05f60bdc1768511007606240e9814503c106262ae895b0bba45ba0a2c2df0dae1b64816876d044625642bd895d21123fca088c855231e218a077c03900c206cc0d8808d12a2255419e8039036e01840d881b310aa017c8488261201a3222046c03900b30b840a081a4807306d40d980610362226401c81b7109202341f1805907ca03e411588a320a214340f14059836606d40db80611092023403187c30362226401c918f115a016400482e104c2023c03981ab114e140c28588af11520dcc848900d191d02360da81b300c21f0c0d888990072463c4568059001206dc42488a500da08d445190510a4e140c28580f9115e22a40478073067a229c1b98cb280b306cc0da81b71092147c28e803b0042015c02c83e511362294458855b011a22740e281fb180102361f288b10ab608c40d088a904460cf43b9870b06c500e60d981b500c206dc42481b111321f0c01d80af01da033406388a9011a04940a2908f001222b40058059114a0cf45fb8c3918de07ec44e8c2f03121a1c34282c5057a1a6c33288b3113e044401c8793214d02360d981b500c206c444c82e1035206cc0da81b1113206dc42480cd0196462a030c08d00c20b840d78251050e0afc151818d01de06ac2918190831b06340da81b721be213a128c18d036a06dc12882b9109e0c9419c816700c10c9619c82510572063403081b5036e213c063805706490ce60c6808d00c20b840da81b704a20c2c15c884f066b03e429381aa84a30634046818b8316008c363422783c21b743c2418d80c2023411382e1028206dc89181a50352148c281850d217606340c8811702320b0c15c82c707ee185c128908101a2073c00487b30f821edc84987b484a3018417081412319089e0a082e100be06940b3c0cb03a5023603082e1011a05040b380ed0349059e030808d02820b840d48061011a050414582e1035e06dc29285030a1614240b38117023206140d283f70546222c7d987bd0ea21efc3e087b7044e0fa43d9915b0f69023601081b5036e023407680710f5a0022046c25121be023401081b5064b1f1400442518042018417081b5036e019c14481cf109e0c648d581ab046e078e2858586838b0bec17b855b0446414c0f141c387be0eb20c4c231040503c61918ca280c306dc0d881c3038a01840788189004203b406a8869040a089c16187de8313071403080f1031206dc0d8818b058621a43ee91e4831306c401191df04a20b0c1188099040503c603081c3036a06dc0d8884b116e0264077833880c307140e18061004203b41284061838a070c84181892176063408c825101e2018419a9081064909460db81b10f6200220c4d083038a1384271866303120cd4128466389c6138484181c5036e06c48508c41066a1ec443988750012009402e887710dd0cd60d8805500c20cd433187db0fc20c8c3f380088fc31fac00447db8fca00220e2c1c3036a06bc0db81b100e2071442580ef11760ae42d18f86838b070c0e280c90e03017c0e9466397e607ec63541c5836206dc0e181c500e221b4128c51d0a2e0bdc17981b70362062c0c880ff022e046427184e510d621cc43888790b4e429c3cc87010e9e094420c81c10646219c032886e838b06dc0d881c510d20b0c87841c5838601c407781c506730b0c10141c5838603bc0da81b1116e0a2c18c81c4864b138c0c683ad02320ce20e2c1b113bd070e0d8826121063f3c8d0805500be01848e5815d022e0464192808d038627844f381c5066a278c1918bf3182a315c6358017195507161ef8cdf061603e20e1c1b10cc607ec5f18be9038a27640e18caa838b07146554663836606c46078c510066198c92043259f9e420c8d0805f00aa472c08b811902ba01840d8826123be47cc18d87eb0fb61f943f081c1181e31446358325195547ce84191a123cb015400451cba106468402a91cb011a03cc145831903621f8e3f18008a3bf1f7400447df851606bc0d882a305be1f7c00451cb83160634185852f01f121b615c886ca34306dc0d890df10d9456e0e08c769f9f0b0c7e790f1836e06c4807886c9f9f0b0c04c8fcf0a5e0642841c1b1036a437c45d4fcf813242fa7c3c18b22b6008c0904cdf81363f3a655c033210531261918f1487cb0f947c34877836e06c427184db10e221dc19183e919453106850818d09b60fda619cc33194631042088cde98673124619840b1955312620384091891424e0e08f06845f0b0c151822f2125437e15c900ea12708c40335083a1e24902821c073211d40ce0da81b3036e06c444c805510a9168e14385a29ffb18ac4b286150a02135425a4f6b8816485a7b1c213235d3d6e1ff81208d8f046c09084e103211a7634e86c69e2b3c5425084a31ec53c567b584a51eb53c1e78a84a509463c1a758d0331d613fc606a90df01b13f8e27281908e131c243d54fcf89c606427cac6f30f55) (q (ReplayFast.packedGroup 6 0x9340218fa8836f0e241b78c59037e06ec62f80e7871a2fac0db80a881630dbc04a8c0d0d02027c62c80b10bde2fac00c8421065a008c39190f517a102c6340836f013e3164615801d065a1c8c1b78c2b0d02168429a8531013e10ec30b8c59003a025460681b90ce202c42ee8c52812b0dbc04f8c590d02025400c86d7065a1c8c34f80e7185619847e446d786de027c62c809507120e3462f869b80ea46c2073c1bf0372108400180e68d030dbc04f8c59037606f41ff8411023e30aa04ac36f013e31640df81bb17d601c462e86110129198e0f089b28c230dbc5f58c590042014c5e8409f86de06fc0dd86d7181a18445f5802900e2029404f89b28c230dbc331861118561a041ff8fc90d361b448548c528daf0dbc3088c2b0cc21a1c34083ff06de184461586d90dae2faa36dd0a903f644d236cc36f0c2230ac629801b037606fc3438fad03e60ea405446d7802a476a343c36f006a3172340c68106de184461581bd18aa092c0d38687020623ca343c1bb13151a0633181a715fd198e1b78611185619861258c548c2f06fc0dd81bd110a218408088528c2300ac21045ef804e10822eec24d13f516f61b78c1723c231622d2c36f06260c3418a830517a231841af8c588b1b09244b9455b802a156a028c25100a1161e5fc801718e115ae0df81bb004202922aecc3b02f22fe22adc6690d6a3f6228ec01f039514462a3857680a714d429c80528a1706fc0dd809593660254052446583f631a21b5c96f113a041c4bc405386d6014a0c4c30d060a12c40c4436f86de06e40de814704ea097a1b7c36f037206f40a4845f08c914260ef887a8903064c05444658a9a153c6754463848e258a225c1bb037a10948c04435873642ca214cfc5002244fa145c32503320a2a1d0c54f19c50dbe1b781b9037a09d40a3436f8a6a14ac0dc81bd229d0d8e61a824718d90d0e50d83248673124c0c443258a5616f2187ccd5187e474c65042fb888e112c67142878a9e319a12fccc70a9632ea128c6810cc1088e1c48b8e832706dc18d8547032506de04f8315061a080c0df81bb036e088c05280070327064c2a142318a5614c42cf828684470c541868203004208c403c803f8a6a14e41b78167007d010e02186d2836f08c404f8315061a080c03c8535062606fc0dd85390a6206f42a285ff036e0294010802703d20dbc21d825f007e088c63c8ce717ba311c126841111f20134836422386260c3412f81bb037a0d7c5e98bdf179e0c3c1268b290aba41b20dbc1f3062a0c34101853d0a8a000c03881b704a2088c67391331925088e0f98315061a080c118853d0a8a000c03881b704a214d40df81bb0a7206f411183ff023a0bec192836f00ce076489a8fb8864b0c4c186825f0a6a17fc0df8315037a01a40f4830f17be0c860168faf21b50c3e2088bcf03be0d7c51f85a514b50bee61284111815088e00181f304620c5418682030a7a151403881b704a214d40df8539037a0da4034816720d6077c111428b8a5614c414342518a5614c463a8c1104a20a1e25a818c84a309441fd8493119631c2128c53506260c34298843b04ae10820dbc0030a8a08c40df81bd0026007c00e8bd3036e30b2118c09f062a0c341018231000601c460b818d1942124c6368535037e14e40de828700220942143c8cb193508c60df81bb014a00140108027032608c42a141a18a5614c425c81a0846330d45eb8c6d0a6a0c4c0dd830d0a620c540de8545195a10ec12f81e9194e09340ef906c813f078418a830d04060ea404f8535037e14e40de823104a3475c5eb42318462078418a830d04060ea4636801103c207cc186831504060ea462c802f22a508c61868315040608c429a852b037206f418f8147029209d42314231813e4062037c01f037e06f488e8001069e1b34662806e844f166c44142238a9a2f62106d15703dd078e8f08bea83c302540e2c315061a080a0dbc421202e019a0d3c30d060a0a6a0d0c6110079059e8df8bdd06aa32ea05cc013003a2f3a04ac09f012a0e241d18166812b0c840f983890a5614e42988371075a15ac2b4809f012a02e4638814518220f041d991f5061d05160df81b901cd02e603c81bf037206840a280b901cf085406a40b98a720c8429a836b06e214ac0df81b90782161410281a70fca1eec412881f0172039a0d3d1bf061e30841d98cba8343150c1b881938a5614c40c6903f0a5614c425a418d861a0c140c4416783e631d40a2816718e9062614d803c82cf2f6c65a83550aa6077c6694145837e06f46764143885210ac152414189ca064a088c48921c9031e24483f8811b079410681d280cb0aec150406186d20db401290b080bb12041b4405b85c2052c0d340598866448421a405580aa48dc7b94055894212947c14039807202340a0828b036e06cc17b82fb0a3a018417082770b8e015402c8111001200e40468059015e018428f82fb05da14440d981b701a2034c063885903a6217c891886300ca217419e83b704161bcc39f40558076008c02d805d00aa099c42b885d10ca157411385ee82231ebc02f8166811b016403081b3036e06c442a90330f9a0234064800881df0cf41db408d836206cc0308039036e1c0442a4059807201840d981b7036200ec02c808d10aa254402f83e5129625642ad851f05f60bdc2c687750dba) (ReplayFast.packedGroup 6 0x5bc0de81bb202604720c4c389225505be143804281670de466a40818a6214e401f83ad0a6a06fc01081bd23ad01ee0b7804301662fd40c48c1700e200fc03d8193136600845eb802f23920ebc650818d071202020c6c18d0312305a0c6c00b01662fd403889b32102064a0c4c03f0712010c0cb807b0d72328203dc07b0167069c2988539007e01e41d686c90b7902067de837480f72fd41d1803f808606fc0dd803f016601ec0f98189182e00cc0c68bf500e602942b5800b18da2f5c33686d3010106361868305067200fc0c681a7802e31b20c6c03f0b7a062634d80b280f700fc059804300f6065c34d8c1680f700fc0df81bb015201ec5fa40b3832602ca06dc043006619a435a80da816700fc04a8bf5037e06ec186830501660a6c43e40b3807e07ec6364081a1b6329a01fc03f003e00640408bed012b06fc0dd8480810302040c4803f0032007c00e818d01662fb201fc043061a0c5401f8079012a065c101807a831b010c61885e3188505be249818c812b020404a804302de01d40c48c1f0bc6304a0b7c081012a45e40b7869b183d05be04a804302de111c34d8c1a82df02541c28493007e010c0df81b919b2306c1f88745079a035410281ed18e100fe04a803f04c60dbc0c6849303c500fe04a80730a1615ac01f407b80f6083206dc19702dd027e0f9814480f706fc0dc81bb013e254c03d8870813f06fc0dc81bb010a01fc42a40958102064c0a2819301b6027c0d383130a6a14c421d81bf037630fc66a830f02f2104404a88608627443c399830d060a0ce43c341a7834e47b214ec4930f0d069e04f80db221e1c8c1ff81a70a6e0e3466a85fb1921069e895838d18e9036e04f81bf0376064c05480db17f905162a2924a81b706fc0dd80a9061a0c140a28be50672036a0a2c043061a0c1419c91e0813f027c0df81bb032602a402181bd17fa31d40fd820d024e069a04fc29d028a06fc0dd81930152010c017831317962f4c1c681fb013d0c4e00181bf037a46dc034429d808600cc01b8c1a850f00bc0198bcc84c71a6c5f24259894a47820d3c1a71099036e0df81b90ce23f94399820506f60ebc06d420d837e06e40dd89e3129a01f443441f781823f9204fc043037206f40f788db13c6027c37241c583f644d425e41a7837606f444e807d11b504b6011811c816319c42b6409f824e19b2040c53506260c342988305053a02c419281a7013e096421d812d038a06ec0de8081189605e44d588a3020e262a040c1bb0102313c0bc8411135507160dd8cad186a092c0bc898a825b069c05881bf037604b46568bf5015207cc8998c6c825b02c429a8531013e10ec186831304b2069c1928305053a07140968287180d04b60df81bb025907160df81bb17ce04b605481f30389027e0d38325063e02c41868305053a068404f80b3180e00f410681f1040a04b437e8fc517d902ce0df81bb00e602ca04fc1a70162027c6568c6d035f07ec899409f864a0c34182829d013e07140fd8c7c813f0684192830d060a0a7400c8043063e00f42498313061a0c5418291e1010230a403a908f199a2f8401b84291909020600c8043007a124c0de809f038a02048f086510c4207dc30381af0d6e482c0b98175024e021448841af808606bc37286fd03e2090416982632099069e1868305053a00f42498043037e06e464381a1034e00648f08c1300ea322c01b920b0dca471c0f842878822092c57f40b1864a0c34182829d034202c40d381bf03760a1c5fa8073015202940f99131004e0d8a143c31f007a06fc0dd81c503e602a410681f1040a04b437e9146825b124c02181bf03721adc8f8812d17c90836021803d09261b9437186b71f8247c49028be50cda01d480241c5808600f424981bd03de3f3437286e30d6e3f040ba9205025204d43368911122a0c9c1f98912834f068402181bf0376321c5f880730152069c0f9820d17a902c61868305053a010c0588c870032322c01b866d0dca11940f740b1807a124c0218545016232c40e2808124361812040c78f0f221adc33986ff02e607bc90280810cd9071603c81c481cf1adc7ec40b18a8a01e41868315040600f42498043037e06ec2bb861d013e320c0fd887c813f18143c787910d6e48a4905406f863e150a021c09f06de010c632806f0712039c2a480b081cf0dbc04f8c5f00de0e240df81bb01ce3162058c1932496068204fc36f063a010c6328c5d13da0a1a037c36f0a122fac2ba8c0d016231641a190b517a2027c343806e86870dbc629836f0a1207ec5f540b186de010c63285490162317c18e85430b320d0a0f6c1fb03d915d61b780b10d92317a284c36f0162317c0df81bb00f2426c0398c590a16184462e41a78042198c2b540b186de010c6328371032602c40d384218c8e06de00380051365069e0db81a7007a124c5c741b786de2fac0fd8c5281630dc40d0409f86de314a021c0430b420c4c1868256812b01fc4bc4043813e02c40db836f00862fac1c48095181a168429a8313037e06ec1868531062a0c140de8c530bba047c21885ef0842000c011917917a218d406f8c6103d215d42d285088bdf010c0e245dd86de010c5f580b10d02027c2d08535037614c4615843b049a47f430b4043813e02c40db838906de1a0462c81bf037617bc03980a9185615ac0f98c5317a2))) (q (q (ReplayFast.packedGroup 6 0x42c4243904501ad1846124801703f63f1a307c7570f4917be2b985770c66162a138d1af04e20b940a3445d80460574147415f82be048408e91bd0bdd0a3e036806707c60da20b7c15d00460fec1fc8121023a117415f84db04ae0a3c0b745ef857e095a196c32b065a0e3491a45e5892645122f1c30b0622095a2dec3530b79177677e82491efd16f61af8d6e8b733e242a58f8e8b4b153c2a6917b1c1901ee29e845f00f645b228cd15d02390a46148811c8a2b146428a86248b471af40c1458b846e0a2404a45878c86160a2c0c2e122e903be1e280ee8aeb13ec060867a8ad73fcc7ca820a821f092c11f8699021d14be20f852f0a5a151c2aec33b1ffe0cca2a9c2d7024d102e126840b101914ee18f831d1e0e206229cc07d020233da213c599084e0fe229ac2b30b1514c627b852b878a1d921e8c1b309a6459c1e8450b88ee0c8c81b4509858a0b0415d8a7c83ef00ec0fb450789da4192263c48111a6040c5414481821a040446e446b88d612044df84c11385120626184c9139511ae26684d1098e2e72232c12904fa0562225c3e909d24122077c4f101dd10ee19e812f08a5108e85381070996169c8f1879884df0a0413744218c06189a1fac6a70f2a429a1f9c59d08b60ff21f5c4c50c510f6e7e08fd50f1a08fc1f785a70c090e861218f5a81b7442c2a38bc901b610d21bfc013003233ea1bec60703e218dc102858886eb13140da81070b4e08ba1b7c5070b010d8e76d8ead04923ae21a1c3db0d450ce66a983531aa90cde6a28d4b1a850c9e1928d531aaa0d4c6ad4325a33a0c561ac835f1e3d0c4e73c8e851c9e030c736430f94d21324531430d87520cea183c1fb002e19ba182c3e9194a40e217dc7390769016e02d81aa854b396c7798f1108223982151ce93048e3cea145c1ef050f1b9435b817284c7098c123824d1e8d098e1318ea084df041c0ad4263849239ca12fc4e30aed08c66d384a51b5908be27483e908e2456438a420d88ea1c4a0fbc0fb03ee033406789dc83ef27940658a7683db00ac212803c831707ec82c40918006057408d80910586062a0f1c15d029107860f281e70129063e272818e83b7076c6a08d4d0496349a0edc1db1aba093469441db8492091c69941bf8b32108c01e41bd8cce07ba0ddc309051e1b1a0dcc3b321ad00f601e83f8836f20742a1403d807a183a0a1c03d0285069e01e8e36834300f42d14193807a08ba0c6c03d0cb5062601e889482df00f48dc4167807a45fa093c03d2311038601e830681b700f429d40d7807a0a9204ac03d0545022e2dc848905f217fc137814a80f709d40ea85e5052e16e407040538c9e0b3c84240438636152483e403f8ce21ccc0fb837a807b14ac1868531060a025401e84b9241100f604a808b00a600fc02181bf03760c34182909b00f6331c60480370cca1acc06b844b189a0a8488c803c81af0254192407b807e06ec0df909b012a014c021836f060a153c666807b0ce21d2c06e80d70896282465c407b807e06ec0df909b17f2014c02181b9006601ec60d81db00ea31c406a81fb219902e62a3839b2216000c19b4095812a1b2405c816f008602e40cb803f037606fc04a909b011614d41b7852b08d6014c0dc8cc71812036c093844b05f621d403e839b144102e6045885a812b022c05c80950712059c42d80430116014c8ee873302de335c66383b306ed05be0298043006619b437e854f2272322a0b3c03f005201c40c989b2824f014c6048c27189a05e406d40b9807e049c225804302de00dc04580b908460ffc2a78c0919e6014c6268fdb1901049e05c83ff011614d41b7852b08d6014c02181b90a6206f425a8167198e32e465a844907d6128449f81271451059e045804305f600dc02986691faa0fb41d040b98086022c29a836f0a5611ac05c816700a605bc0c48cd715fa338a0c4c54f02df022c12f41678b3e0fd206bc0530aba036c60d40b9811614d41b7852b08d614c401f831b208102ce3218771039e160a045c03f0a8e00fc18d828b010316742a1407b808600dc0178bd880a706fc029803f0376426c1d4809480a701ec00b8053180501ee63c80538a9a161a025c68b18c6484201fc08118e2010c029803f0746022c0ec807b17f200641c481fb03b62f640179143223a1a14025408b80f62fe400c8043007e0e240df81bd097a07ec36985530d1243541a7808b17b201a4011855c8103014c01f83a300f6020400c88508103010c01b803f00f60e2433887232352447403d866d0dfa1994359803f071206ec0de816722560ffc0408cdd081204b462340818a6a014c01f804306de14ac040846b0b3a0fec249837f06fa035c8f88c208103010c1fc8c930b3a44e4675405380f6014c040818d017214c429c803f075a0e2402180b30822474c196802f02de1c745ed8c9f239102ce01f818d00f602041c48043179e47fc6234053834208c429c8531007e0eb40d0807b03c206dc05986470a6214e401f83ad010201ec03c8bdf00a63302059c5310a7200fc1d681a1031a020403d80b90712142c038816f0cca1cb40c483ff034e3354059863d09260fec67041a78a7214c401f807b03c210841d64189831a020403d80b90a6214e401f83ad0a1601c40b78188831b01ec040818d003e004c5e9418d810214c429c803f075a01ec013850b00e2) (ReplayFast.packedGroup 6 0x229c4cf81070281095e26483c9136a087632784f320960b3c4cd406598660b1c15d82a70a12095c032821d1636240457b8b11010a07dc900875a84af2c544c988fb1616132404281030eb63fdc0c140eb84ae03ac592425793562de44898101053e040412b8ba102822d3212bc1010502134404281830d7e1aa424d863d0ec2467c09281ad140901964cc898f131a193c27986f300c90876266864f09e61bcc7f987a30f4a3fbc354821d020607dc0c1808515d9087647b88f5010a16da0fbc1030c7903ae47c8b1313222bc45968b09036a134416780538c9e13cc02940658992014e1e4904a809b01342b3856505f204142e3863501c612fc29684df09ca45ac2ff811f060209e40298065043a03ac44e88d311be237447084c7055d03ae0da80eb157625ec5428aaf156e2a4432782cf0556131c23c84ed1fe6412c14187a50f560f0c43f86a9218a05b43b1821903ed03ae23a8257151625bc53d81fd098e03aa12bc11f04ae25e44be836b055f0fa40ee425788ea131c0ee8257053f2a3c0a08ab4853348340fe425784ae0fa4549425788ea18f4352902d053e07f454f421d945e28e45188a3712be231451a848108e205060fe80eba41a18f2032c5650ace038c31a84bf0a5a137c272805304f2047c2e3806501d629244b08a45147a290c83688c70c9e0abc04284f308e204bc0a040eb81d625b44b5896911360fa408381dd9cc23a6c1248e7081d70aa404280eb021a060c35d86bf0d8240b435487370eb6077446488cf11a207f6167864083bb11e40308a590c7a2932075c1b314d629445348a6d119a13b4167812f08ea193c0808515209501962b2856701c618d425f84df09ca014c13c811f043a03ac3278065055207040ee81b3010a07f437586e90d861c3c0c182cf021a040448441dd83820aa410e81dd054a268445586d913910776296855c80cb171c03289951326264444f898909da11c41f482cf025e3fcc307845080cb193c13c83010b8e06cc157808500ca060c14f86f311e6431408187ab164e13b47f940658c9e09e418086c305fa019437940eb823e03ac59b8b2d166626644808af708e20fa427482af010a040c0978c45028314543bb40eb843a070407589d5139e274c45a83e9020e3982075c2a9010a07f437586c303060434080893c80a7047c0298ba714ce271c58d8aad17562e840e0825680a709e40758053070215f471540eb823e2a044bb8aa7155628cc2408aa9151a06cc15583e909de39840ee8e9880a7047c075814100a6263c4e088a7133e0aa436c405383660abc14c8b1515da2c4c47b805308e2040c354863c85330abc0e082991e0e2e8a14cc1b309de2d3c5a68257821a0fa4730414194c629045278967055206cc27740eb823e08745318a4114ca29844b3810d07d23a3c2528e9e809b0c2c18880ea808f157c02385f90b5a150a023c55f061209e414c8293052e0a342b285670a8616b467285f70a5a11bc24184890c6a011c19986010c12167c3058141009a095c583830f14ce29cc5368a5d14e22344182c3c90646041c182430f83822dfc5b58b8d170a2dd41f483231de5095e0da891a809b095c187804d0a0e147c2e78bff19e1147e0da88c91212242c0e083e918ed141e15484f30c9e141c10e84ef16862cf459f890307920c8c08390388a0f193c283863f0f521eac86282170a3e1b7426184c914d51b7653284c114c1147e32787650a620f2452f857d1475141e1678a4a809b13cc32786f30c7e1ea4283804d148e2904261851787921d92283c1b50a2e147c47888f711f20c8c36e404d8de623cc02685068de70b3c574450789e618fc3d286a902b204bc574430f861e1bcc580430f8c9e294c531830f119e29bc16783c9036a141a379c2a9043a2d0432782cf17022dbc48a84ed09860f240da871684af2d9457c8a55055208740e086f304ae2d1436c891c8de72d1c49086d9836a13ba12bc3e91e26173c59d4141953e05042358257152a131c0d98a990c9e13cc54b83c90de61c5446e8a350d5201340ad4141952a193c0a088df155e28dc5548ab7150a06d402684c9079213b483c826e8283193c2798a970792050407f86d90de70f24327832309921b7446a8a93036a40e236ec4f30c9e0b3c2e78caf209505060a0807909e6193c1e485b70db32a3c46e8ab1059e173c0da84c3209516de1e48c330eb613248c3425792e225dc4ba811f12fe11ac4bd8979059e0f24619864f09e6173c8254153852616dc12b40fb8b2e15140a940c7863e119c4f68543018e11b2067c0fb019e08d40e942f18b2e38ea063c53f0a7a0bc406391928daf164407046c98c3a3f547e0822709261e841f746bd8b3e07b2359c355002600c41a6837b087a124c19583ff07ed1ac6818853d07f1033e1ec80ce8d47192c139919a8d3f12847da874922f91a660cb90348d1742bc04a4687803e004c5058d448d0b153c6bf46818a9a356a054c0a9031e15da33dc31d20cd01be2cf806e8cdf14cc35846678a064362331c1950cc310f40a7465b869a0fa41bd463d84fa04bc0ab420d836a08320d0c2b50341113e2788475036a0f1419e867d0eaa113a312c0730319188612383d28c2f0c7482144578b3a0fec1fc84a708aa035a20ec41d08ad058e0cb84471309033e06781628303473c8b084ff074600a421a85470302)) (q (ReplayFast.packedGroup 6 0x2874024853880fb0c8c1c84059852e011c18e853f0a820c7c08c856900b2171417c85f90bfe0cbc0db852d0a4a11bc2418111096a001409091730b8e0014090853f0a82171418f831b08d6032c03e8c3302d621044148847102220cc42287cb0ca20f241ba416b800a001c0b6816b1fe609e43d18795031e429c41383c91061063e40483c9101505ae16582d5024e1f8a03ec005000e2084415883b107a20e43f083c90c06136202cc23702320c6c14b804707fe1224892847d0bfa0164291842d09aa01f413a82970bfa26c40b5416d89da13ec3f7416b84ce0a5c2fe822703e60c7c18d8005063a07640c4812703d201a440c853b03823c5402a801b1f7241ac369830f0e42067c18e832d1db1032e1708275035101f608c8297091217f40db847d00b210b4291831f0a82179c2ab807d02d6051c0b6858905ca032c0c490be82db0c7406683c080fb016414b84890bfa08dc08c804709aa089c23e842d0a4615a418d9125031e01f44d88569000a001c05283ff03e60c7c18d831d03b2049c0eb919f035615f429d881510323c5402a8fb920d60d4c36981c30faa05b43f441c3863a0dcc1a090fb1be506de2ed857b03ad01f614b84890bfa063c2d081b7000a001c052822704ba20540e188430fb201f43e041c3863e0c6c18e82311e2a0c3c1c68e9083830a5c2fe831d03d2017c0e0849903120f0432582130b11070614b85fd044e07cc18f831b063a076407c82111406049c189853b10323c5483583531d3212847484059852e08dc08c856909120c6c89285fd031e11f42d0831f000a011c06b805901fe046c0e0805f03d107062b4829703820adc40a81c31035070611b8095042607020e1c7b90f9e01f603e8130838319242a085890a0a09cc2f341b78a8214fc0db87d102a601f43dd418f858626c404a4119863e0c6c2a080050a7e0c7411b8297008e15dc0f481c10386171426e8489224a10cc0c783ad0232026c03441c3852e00140f4831b0a820c7417c85f90bfe0cbc03486a30a5a070c04a809b0591070614b80050a7e07a401d83890636150418e82d9012a0a9c15c818f0b8a0be42ff832f00d214b423781c300f2126433781c10f8e20243e891cd1041070600281230a7e15042e2831f06360c740e08219054a006c0ee822d1eaa3d7c8758e30845b0c7c2048f7f06a63e720eec41103b9086640687d702021f220eec31f063607742a68ef508163d920eec31f06363bbc2058f5083830c6c0e08e7d0a9a39e20e0c1c1063e0c740ee8e871d323a44706908b076620d20eec31f063a0d4c1ad8e5d187a3a0c742801f080e1d1c3eb883b093a127c1e841c1863639fc74483531d41063e18f831b000a001c18e84dd091210cc1d6811b00be028a0a9c7d10262209a088c541233617e2023c0470576044414b823705b20252088c0470576075414681a703a5011e0888479008e18c406b4047808e0c6c2b2831f022211d41b5818f0ace054c0ee8ef50ffa201c0e087f483bb11e4088818f008e001418d8369045a01ac11c862b053e17f43248257063e11d40ee85650ace054c0ea82df05c2162427f830f100a203c3fd882f100620e43f7884504320aa413f83c9099211dc28d422d822211e42d080470636159418f847506d6063c0ee8153045a11441308481097e0c9c19b44bf89ce0c6c25f854d1ac112fe18d81df06b21fe43f987f71932327412381048903359c77a8f53002200c48a0429f8222063c14f44798222063c14f85fe88eb16d426f843086d704440c7829f0bfe044431880d70c5618cc023815303ba063c2b3836b063e0c742fe864908a2069c2c484ff1e0e20bc191883888a304440ea818f852e08dc8b585fd04ae084c0c781d686d70dac22881c1101a0c8c405445190020c8c3ff436b8ff20c8c3fb432786360d641af8eee862305fc40c430f863e0c6c18e8f1506a60152116c31b064d0776023831b02220da4409418f851a08dc13982568223011c246881303ba04440ea85f5045904460ee85f502a6011c002811109121494296831f000e0c7411b82570aca18ac259821303ae0b840c7830f0fae1f840b68838861f205418f831b063a0c8c157cf15103108b60e9822d05be095a0eec1dd0bf20a5c14fc28d03a907760a98047000a044424884830a5a17c42f9829f0bb6077416382ae83bb052c14f852d0a4a0774157c6430c69077618f831d05fe18bc25981dc853f14b42928541063e0c748cd829f0c6a12cc17f82c704ea07760d4853b129e098c0ee831f06360abc184c54d06250abe123824d1d7d07760ee8247049a153479841dd863e0c6c18981dd088e205a14fc31f0a5a0c74292854123a90a0e2c9809484f3193c82541538582054a137c2d10ae9095e319809483ef193c27b8520833711e413741058792132428540eb8c9e0b4c84240658c9e40ba026c4c908ee1d7439b875a808f0134023855f2035013602385c7020a066c29e85950b3a17542e985d705f215942b3804d05fe0a9c18482bb058e17fc292846f0912123408f833301d601940fb8257021a041c456425796ca09e45b741f798660504086825703ee09e61918e6b1cfe39ec1248c9683ef13340fb8aa5124a2d2c04285a30c7907de59d84cd03fa1e8c3d28fef0d52060c0fb808511b1095e5ba8b3d03fa1e9435481f7122105064d28257138e) (ReplayFast.packedGroup 6 0x244c2b4818f13562dfc5b68b7916fa2d8c155864f09e618a41e48795041905062bd91a503ad049e08180fb04b9040e2d7854281972cac58989fb16122cb426784fb079209e202dc0530b4208dc2b48563052e011c1ff85c5066603ec2ca85990c3617f48b7852d0a4a016c04c825d0195026616180990321032e1ff8237023e063c0658103024e244408183ff023e063c09380f116e5049e09380f1170604340d98b6907920502093c10d0366049c08c8923128205061918c37206e110c73d4127821a06cc328853502621e6425b874f08320c8c1c7891f045e2482081c1b307fe063c08188f711fe23d447d86510a6a0f2419187990f361d943a784430825040e1ff818f0206049c57d8b0107fe047c0a085350f321d3c25b8419082e253c19183e907262e5a0a0cb39161e0e4c8d28323029a1a747264127820606cc1ff818f0c9e049c58c8b0f166213cc08241278c9e040c29a81310f321e543a784b70832105c0938b01071e13cc1064127962e0fa458a40cb846e08b406591a5043213cc4c5864f114606d408380f1138a04144dd40f1a10e05aa065c22d07fe047c06585cf043215e41c98159029a12cc13388a3025e041c72784451ca5032e4cf899d1142268c0ee898880b70a5c0298047046e158c1ff85c50b2a17f4292852d22de186c2cc80fb0ad20ccc02d82cb012a0b0c06581d70afa0564259814b02d9032e1ff823705960254161811f0a4a19340938569039e0504065810d02062394169890081970864169898280b70a5c0298047046e158c1ff85c50b2a17f4292852d0c36166407d856901e212dc8d2805b058606448ec81c30195016e02382370ac6014c1ff85c50b2a0a5c8b780f101f617f4292852d0b32186c25b856900b6032c0578189038505b60b6821c838707a424c820283130ffc08f82ff04ee07a404e85a51d15032e33781cf0b11016e1ff811f05320dc434d838523b203dc118814100b6062410c80cb1fe61e8c3ca87350386041c85388b28387263c03e898c831306cc0c4409d87fe063c01d8039013a06260868103047223ea04ec3ff031e086411684f303823fcc3d286a903120f244c78107114d026604c809d00d207a2078c29700a6011c2b183ff0b8a16542fe85250a5a45bc30d859901f615a419980f10c9a15e41c982ff029a0564259816d052e17f429685250966186c10e81c3032108761ff811f043a099c08388af114e31244524267931e2654624898c82db0ffc0bb811f043a0434081816c843b3a0474e8e75018639520b6c8f711fa312447a4159896e0e02078c5250a5a08dc2b4856307fe0ccc25b80f082833a2c2a68ea281e307a401d829902b205040788267043a0a32078c16d01e213b4853879f1fe505b6146816b166605b4588428d928624940b6c3e906463da20a0c29902b205040b68947166e07745cb416d81e2429c3c98799205a1aa47f9819b0519050614c8267178d014e11b85690ac6016414b804705f217e42ff847d0b8e14b429284830666150c2cd859d0ba6175c25b81e90076014c1618095059605040b682998982132c2648ba882db05640b6826701e2429c3c98799205a1aa431d8ff30336180c146c4f3127d03c614688fb11fa23d41f480f104710a360da827f0a1e0f247f98b0b15d62c343d283e9025e411a13fc64f0382412c2768b2e84cf095c7f987a50d52099c0da819b04f20f245874267928204644a2892307d203c40e0425789da13cc5e1416d82da2f1c4a4821d96722e645e281b5060905b6328816d12022cdc5998b1115ee06d41e4812f089505b685385a70f321aa40cd8943128e24941f483231ecd05660ac8b1b125a05ac5d6415982b22c645d2892b16a20a640cd415982b22c5c494816b87ea066a0acc4ed0c063fcc3d187a50f2a1aa431390a705de2c5447b8aed025e05620a0c2c3012a0b2c0a08b9d17422e7c58984c509da180c7f982ad0f3e189a0a0c2c3012a0b2c01d814102da05ac04c819082db05b45dc8bb7177624dc32884ed036a412a0b6c16d177e2f0449e8b5b165a13a432881b504f604bc17a416d89e607047f981b505e61e8c49c893b0f2a10820a0c4c3099e2ef2088c1b1036a22fa029c2370ad214b429284b703d200ec2b1833308d6047c0b68141024e0b6c1658111043a26fc4e489cf00a626da10ec219045a13cc0e08ff30f4a1aa40c483c9133e229c2328952831322940cd898c8283047c0c48c33043208b40a0821d131e0f244c6418984ce22ac4df89c9139e26dc0da805282db047c11b856903d2158c199816d05960624093919f01f2095c133cb7f059e2cfa12bc0690016075c10281f303b24304152416d8a5a149425b816d0386467c85f423991ee23d40298900838726bc0c4416d8366047c2b4846b046e07a42b183330a4a08e403480210406467c15b805b0d962de40e184f303823fcc384816c847308dc0f4852500d200840a582a50406467c15b805b129e043418482628463000c034422d932627044e888ad03ba26e210cc9c7116a26f44cc89d703bb0c8c21141c3927a214c48e83cf038101f61e4807c838313cc13c418f831e070426584cd138907060c789bf09a62e7a0c7c4c9099e13444e6416d82d6287c1668b4c82d70f241e5888e823324ac1e48922822306c40da8c33117d032e27984fb118227f4510887512ae))))) (q (q (q (ReplayFast.packedGroup 6 0xb3c169809a811f2ae4094808f145504a614082a9020e06d432784fb1fe61e943d586a9218a055c10b812901372b940e78b5c811f0a04083864f046e023c572857d05ca2ecc7fa87a50d52055c09281a8811f0a0455c82a9036a085c17e86ad210e066a032c05b0a5a1494237848309121244246811f036a193c31b85c7046e050404d820502b205ac5578b2500ca085c140870d205a3fcc31d84fb0c02288c0478b7882b308dc02d8483091205040da85c708de14942968297099603c454282b1042e056428784fb04fe27f40c786270f3e18ea0c7c601011e2c020acc05b091a120c58581b50c9e171c2378ff320961eac1e490c5162a09f42b08af30bae150a04dc1b50c9e08dc14b809b099603c45858ac90afa2c7c27b83c52095026e0da864f02d62abc5928b9115ba0a042be8baf09ee0f147fa82790f56133c26990c51736272410f8897013608541f24141852e0b3c169814101e22d5c0e78adc82832bcc0e78ac8823f193c49b88fb123e250485384cb0f261e6c816811f05da0b4c29888ed0afa24c208fc5c71fe618ec27d84ed0c02230449f8915011f45dc8b684b6808b08dc02c805b091a1244244848308de14940298297008e15142f885c501f615dc2cc8141011e0114069818f11f6247c4a090a709961e4c3cd902d038615f40ac88ed023e24fa0e1c64f0b1224c410a853103624364460418f846e168406985450aee11bc292852d031e2ae45988b950552041c0e185891766073c5ae81dd098212dc5e141dd859e0f1427b8281036a193c29881f720961c0c357824f04ca055a0e1c281020e0aa40da864f08de15f40ac8ae51786095c16982170982431417e87170ea61ab420c835d0335063e0da864f08de08dc26580f1150a2c2c15881c30f261e6c8168531163e15f40ac8ac9165e047e16984ed0c0618fa069cbc5166603c44a14045808e0a5c02c8053046e016c2418489092212342f88545011e149407d85c5028216642d0846f0a5a034c2be81cf0426085404a82a7008a06240c781dd023e2e645e38b39176a12cc08384f106e207f431e411f836a194426581c301e2047c3cd8b2309e214aa0eecaf701e22d820c7c095054e13cc097818f03ba2bd40b68b5516be041c14084b302ae0dc40fec6a50e72049a0eec64f036a132c0e180f10f3614c4577418f969203c4575412f8b9e0b3c13e812f021a1c2413441898312063c4828923021a1e7c0e1418f89e6063c3c981c3121a251408684b30f4e0dc439e81271265070e2658628831f13cc8168739021a241c485833d078a12cc1b883b48313251c4a4811f126a12cc265862909e20cf41e2837105f61e4a086c5cf03f9011604a82a709820fa4075810d0c9e0114491890d1266173c19e8f80808b05b40228b0f089e2c820b6c125025604bc0d68a06821b2d8459c8949025e0112075c4e907d2130432883eb0f261e643cd8795205a1d3c209810d023e05b43b2820d196e0cf449a40d38aee11bc292858903ae056406984c107d213a407c80eb0ca20fac3c987990f3640b43a78413021a047c0b68765007216f466d416d86a20d6c7be411f962203c4492410d89d2180c2e5863881d70fa426080eb161e2ce447f864f036a2c1418c811f132e063a075c0f907d213040b6810d04ee0b5c1708919036a041c1408045082e04ac3a78a2d13e2085c075410d81f20fa42608125008a2524491864f03120bdc0868319123104361f484c1023e22cc086818f845e3a641ab8e8483131304092804511de085c169864f12320c6445981b3021a19e417e4045820e0a0420b804502ad05b61f484c111c62afc55181b5020e0a04327822f082e0f3c3a988810d5e1d840ab89e9024a0b8406681ac81f30a9c04a82d701f205b41548a9c82db2c1407cc2b1055a29f2069c0d301f20ac41568a8681f32af41548b3481a7034c5738945178e2af459a82d3042e06d4140864f09e61c3481685cb1fe5034e2378651099618a43c987950dda034c58688fd15962cdc54381b505a6085c279871304160f3c05788870cde0e8c07c40d381e2097448b408f846e14942a280fb0b8a05042cc85770b4214b404781cf0b120564032816b01a62ac449c8bbd164e2efc56f81b50ca20a041698217218a1e745bd85350632272a0b5c16b15660aa4595416b85620ab454140d382d606d4069416b927a05ac49d40d38b4205b455a8bc1165a2b8c32883eb0502085c3ce90c505a2034c513416d846e193c0b58ab316562b8414082d3042e0bf43568b7d05ae0c6413b89cd024a126a0b5c4e90b42180c1f58793205a33bc31f82d301a627ba032cbb9155e2c945dd893715ba2edc15881b505020b4c10b84ed0c0601920acc5250a5a458a069c2370a8a16242bb81e905c214b40ac83bd0932034c7ef83ac82b314940d541038c9e2acc49d8ae105020b4c10b8710811f08dc2bb919f03ae15f40f4810301f2025c0478008820708c40348021004a040a093c33d078a0ed2081c3ad096e0e1a04cc12b025e281202dc29722d627b42fe405380b20a5c2b1805b00a611bc8b5907d0bf9016e14b902720fa0cba029c2370ad2158c02c8297008e014c2d0805b0206171407d85950bfa45bc29685250c360264093818f02b22cac58988f916122c944c88651056618a40da83c90f361d9427984f1165a15e458e41598282) (q (ReplayFast.packedGroup 6 0x80c178807901de02841d3811d01f2179c30d40ef81fe0c7c08180ef0362120c6398147022e054c078883b108e20c432784fb020903c609887d701e21f4a081c7eb0fe21f9c3f280f188ee0c8c07840ef8fda20b441f8837104621040d884fb0ca20412075c5970c560514323831d063e03bc081850d01d6186431684b481d703bc0a28647063a0c7c08182e70a8a18ac2b885970b8203ec14980ea82070bc426b901081df165c2a2862b0b8205142b883dd0c8e0c7c07c80fb0526040c07781070c2a0b8c2ed8276820f0ad416b81a70b16074a081c62b0b2e053c0a48491020618542c981a08207176c8af40f9890603e417885d9217903e626b84fd01ad03be2cb85450c56170432380ef063e11a42418c730bb20bc2077c0f901dd0406246836881df191c18f831d028a03bc26b84b481df151431585710b2e170407d829301dd03e62a2862b0b2e170407d82930a4a19142f385fc81e3132c20c90610c4503be178896505ba03ae15a828281d3135c27f902a81a719c439287330cb61a5a066c27304da0252065c29107f10276258838081370e6c2a38435090e0cea041c5470736442c25d8082813316741fe408f894640848da4083a0ee195c1ea8142810301c40768ff080ff2e1c831852880fb18ac83d4065863e020202dc5450bdd016600180538a9206fa026c4592035011e00890ee808b077c1314039808e0a5c11b805900a6016c296852508de120c2448491091a01142fc85c7036e019403f84f300fa00e42be81cf042608548cd846d0b3a020c0d6804d0222023c484892f123a22fc086833d026a1e943ab8452811f04bc04c8b53140a2d1416a83c5067a0704768861f1da9013604a82a7009a03c42d380eb0311013604181ad09e601347f987a50eae1a74229825d1121020e0d5814c809b0974379403980fa0a5c2fc806500fe13cc32781b70b8e016c24684910912120c2378525046e075c0bd85d701f209cc2a180950ac2466401d80390106132c047809b013a0b4c53a8ac3158a2b041e4804d057202144c0409d899600e401d84f31fe609e43d187a50f2a3fbc35486270c06032c57d8b17057245dc04e89f902560552065c3c915f229fc15c898d013a02141e3409b91ca0b4c11c408f8996193c07890a70f261e6c81687651fe60b4c47383c911d1020e279864f010623ac56b8ac715b20a0426783c90a4208340e086af0f2a0b540ad862713de2b44080860322ee0ae44e540838c9e0b4c7f987a90f56023c10b90c50ad602bc0d680830502032a041c92701062472047caa71542020e267851680fb016c24682970bf2019403f84f3036e171c248848908de149411b808f0b12075c0bd85d701f209cc2a18561233200ec01c807d015e03340418ab301362b82066ca89159a026e16982170ad5020e02d846f0912124424682970bf2171c032807f0a4a023c11b81d70bae150c2b091990072026c01d81070106066a03ec46f013613cc292866f035a0dc4066807d1fe60b5416989f0819b2cac081812b144901f63d286a90f461cd40cd8b0f1632132403e409b927624ac477811909920b4c0e0408f89e615f40e78213042a023c167810d025e1e9447f870704f609a40928135035a230a047cb59121a2bd45aa8b4902da0a04083833d02ae114c3aa86a481070a5c11b85f90b8e01fc03284f30d4a40b47f982cb012a0b4c17486a71fde075c53c8ad50bae0ae42a189870ac213340c1808515b501fe14b85f900ca06dc2e3805b091a1244244846f0a4a08dc03f894917322ce45e081b5020e020c0eb85d70a86151c2b09199175a00ec0bd83c90646066c35386ab0d521d34394836109921054223844118b61c52041c57d176a13c419e80830d4a1ce43aa80ef0876114c0578b61024a04ac16f81ad1459020e083863d039e2d8203fc2970bf201940db805b091a1244244846f0ca201fc49e89251202132c2d390a70f321e6c393874f010615f449a84f1067a0f1465f876481070a5c2fc81b700b612442468925091224f4237823703ae175c2a185470ac24664496803b02f60c8c1b08413088e3b2203fc651052e17e403281b700b61234244846f046e01fc0b58b93165a020c0eb85d70a8615848cc8ba1007605ec13984cf0792025404784e909ea2efc2c08a26811f0a040da85210d5e056c5bf81010572273a041c05b091a12240db8b930b8e11bc292852d0afa2ec42788083177e023c2678ba10ac2150c80d81cf0b3a2d6c259843b06e21d6439e8126811f0f1419e84f1036a1944106867d0f2a1ce43aa8627024e1134300837107ce12ca041c3c5067a13c40da8651098a083433e87950e721d543138127093e113203fc1b50ca20a5c2fc81b70b8e016c246846f0a4a14b411b84cb01e22a2c58882b100fe15f459184f1067a0f14106867d0f2a1ce43aa8627024e1134300837107ce0fa42598b3680ff0a5c2fc81b7046e03c454582b100b61234588852503b21624567821703ae09842eb85430a8e15848cc8b1b007605ec13983c9012a020c4ff81ad011e03341758889160e01fc15c87691331020e19183c9036a194427a812b009a3aa475a808312e5023e0d680af019a082c44486f10d2a03a2032c1b700b612442448483046e0a5c03280d3177501962e3805b091a1244244848308de14942968297023e01945dc8b31011e) (ReplayFast.packedGroup 6 0x147bb42b39dde030c75542b1863a406c78142ad83fa33ec0078d9e855700346e342a79b7e005472e42a5911634aa14fc01f14010a762a78f28853310ac0a184af02190a5e00f80171bbd0a4e0618e148523009c33d428d8daa1562144c33103c3107c08640f983c2158407c42879f6a0dea141c15b03d108660ec8218850300c4222905e84ff01c4834427d8e661e1a13bc02d0022489a139c02f244d09b621e8493013109a625491288477103411d4267805a10a2131c73106f5080e18f820284af006c0cf42178b3a401a06bc3a919d1032e2ce802b084a3fb48b683f90196116c10b403d804a151c106803d083e106c06b845b07e61404115424f8492101c7eb41b5880e06d20c1c2050b0d03862af83d701c2184a0a5c59b0305027e1c4809e828f051c8d1814a8357423c0ae907300e209c40a384610355024e2a4802506360574847842f067641fc09082bf012501ee2ce831f00f6150a10ed0fd04410796012816f043a03f40f1853d208a140c0f2423986aa041a0b7c42502dd085e26d84b883cb0d9c10b40f38c86119c244822a8127138c049819080cf03cc0f28066846f07ec00b9152846707ec7e6422fa4763cd2116ccc909aa40440a7422b8bc245c42f34223858e3f8a0b6c7810959043e2ce845709560fea086c381077205b205cc3d707c202e2071c547021a2f242b982c501c5036e014807301b503f601584250d61025e0bc810e80af08d41ef809700ae03f210fc1790515087621283f6843307ec0de421786ca035a109ceb7032e3882106c3a506ca009485942038b3240520ffc59d03d904f61f88743027907f600a8017001a349a0fbc4a323763eec3a28637079a42e42c44141895605020f0c39f072a035a0eec1fb1bfa152c6fd41db83b6005c0068d4283b736f40088cfe839700b482b41c383f61b543398fb6837f127c2e8849f20e217347dd41b5868a19c434b404988f606d41e78049203906c601981b0825b057409641b38a9637da0d8c407089244320d4c1a91bbd066e2a68dde8317062c6e8854d1b95062e0cd818b003e06c20cdc19b0317062c2a3854d1bb106a62a58de08337066c0c585450a9a37aa0cdc1b10316151c12481b3037e07640ef81c321fe1bdc37a90290e3643e41ff84071bce369429e83f9087a14fc680819b03a6423c6da81a9006608546ca41c3837e07648aa41bf8caa06c20d9c54d031506c60c5854d1b7d06a60e981d51c5e01b20d1c2f90bfe0a5c14740c98a9a0462036c00300da019c064822b216d066e20e845c8317062c08c8fc51b89062e6e285471bbe046412486f50d9a14740ec818b21a6365a0c5cdc50a8e377c00f81190492062c334866d1f821b4c1e9418b806a37a20c1c0c70c863fe422a86d70d9d05c60d881b302e1046608c8e4523ee00d478b8f6d003e3e4437e8fe5040a075c130824121e5046678b81190da61b940c1818b1c01060e29f80710012009c8a881190dfa1b4c78b8f6d003e060a08cc11903463c5c7b6801f033619b208cc11922923c5c7b6801f0a7e222c700838d23ee06dc3908fb503520ca41a08376836f1b4c372818a835b0a741fd41a99e2e3db400f866c8307188487941198232068c0c18e01034b008433d418383060694722803523ed06968798f170232068c29f8075211e06a48a891170da1060e78b81fb1eda007c0c141199e2e3db400f819b023201cc70081a183f6060e00086650d9a0f3482c411983363c5c7b6801f1f5e47dc0cd81a10e461c9478b8f6d003e14f41aa811906560e241ff8383075e0d3421e83f9215a10248a8868d0306009c70041a1a1e6069472280750daa06a40d081a283533c5c7b6801f0a7e222c8478e0122a207ec7ee41a58dfe1b5478b8f6d003e02bc0d2802d0066068c77090f307a6090c12391510046057430b86c71c020c2c25e81a783b242320d2cf171eda007c33841a38a8a36220d0cf171eda007c338819b806247da0c7c2b5201d017e02f8146831315142e2857707fe16fa0b5c30302d504ee329813a814b07840e940a3814602940f9822283070c1c84c84bc82cb056c0b2416d8776035a0b5c2351fe1056e14a91ac82b3055c7a284a51e6d055e25084a31e7d05563509138818b00cc062415380363bda0a6c66b23e1052637d81f08253004469d41238252011c36940cb8196048a0a0c4a701ad04ee12481288273170c2e2848922bd04be17f830b066904ae13a814e8253077c00881ca824f3ff4002411f806e3fea08ec02d0271046600989da822f0c5419c40fb85aa03ea088c01f06fd04362a38fd2820f007c195405d87aa0172082c2890aa5018e1f18063246503de18d909c80d3420418e800900d201cc07b410383ae0b940d24101850e07c207dc4fb034503e6282836e81e303bc79890a51dc5011602281da81df03bc12382491d1103be3958e5c81d7091c87640a1a43219f2002c597202a03ec07582bd0b2e151431585c105260c7418d831f01de03c4002843d01f208cc0ff856f0142040411385fc820314b429983ac81f30a4c2cb809503420b7417885e70bfa14b409d40f18c32185428084b50a5a4712077c34302010016075800505b604da002c5970c5603ec2a285c101d6001414989f68143135c25a8527075900162cb862b01f615142e080eb063e001415e85a10c020a6c807830305ba))) (q (q (ReplayFast.packedGroup 6 0x5600a80411dfa3a147968247029208fc89882050dea07ec0e986cd1bce076428e8fcb1ea103ae123801b0d25010602b801501f604cc2e3817f00aa09740b280411d1a39b461e8c391952432435b8fb50e9205cc0ba8fe9240e415426884f9078611c405080c3026a08cc16640419032006c12a821f0082372c1728fcb1e3e1024075855104ea00bc75b42559e6a091c3be9131081207ec7ac8fcb1bdd05967bd8e8300823caa0a4c247029104ce7828efb1dc6467c24f826101cd03ee00a80fb226e3e0207dc01500ae467c13085ed01f639b474182e31f9a01c40fd8da481f7005412e805700aa05fc10a85ed01f6087c0208dcb1e5601c47e58f1f222210241d79105204903ee86981d9233e098400a85ed08c63cd2076c54b1d9d03ae4498745079a431a020c01b015e091c6548f6b00822c0c35b87490cda1be48de8255058205cc0ba83f10f162e2c29a81330c0e1e4c36280fa81cf090437e86f91f6a0f343c580ad86f6028e1d7837c802b015c00a80e70b8e05fc056919f21a6280c13081d901da0cac25280eb1ce2394c9128fcd1a6207ec0518da881d7129412e80eb043e373c75d80a302ca32346ac40ed9d3e3d140768ede827b3ed465440eb894a006c9138041195200dc37c86b71f6a0f343c581751fd207c4137860680eb3ed43a4866d22d23fa200ac0e700ae09740bf8015233e280c130813d0946206403a828101d6392c57e801f002e0b2a075c4a30036087c57e8db111163f2c0754075894601d47378e0f1ca101d6251801b043e10dc03a8fcb1b6d04f609e82811cee470c760413d9e7e3a5c76e80ed84ae1c7a00ac21102fe3c1c10a919f14060984150813d10320ab4005800900e203b400a8a0e81db36ec0768dae855b2bf41438ea685433bb47868eb301db111c86440e780ae0ab40bf80ad066203b419784a50146153c07340ed8a9e36140188011244e3d0a073ce9d043e37f2051c88b00e203b4010881901460b6415040ad80ae05fc7838e61233e0984056825d1dce2064120888b0dfa039c6e140ad9cc23524056803100e2156c6e142ad80ae0ab418042f9802e2bf216dc6d309790ab60bf825d233e434c13081d9055a0b6c25082810a9e0cda16dc2bf04821bf43a482f9088a46ec2318e96855b467c13082db09420a04156854f1cea357c10f80311baa15447e584091e510b6e16d815704821bf433680310d090cde73a821f1032222c6ea42818d3e32a20abc1571e7a0a046ab430180ae467c1308300827b397c756813d006e351c2ad80811b810c0619a924705c601c43cb90c90692111418043359dca3c3478584450cb90cce123851c86573a3c2318f3681d703ac143832a81d70c9c72b80eb1d810cc62a78f92865f153c7d2407580ea3ae2196c54f0a9a3e5a195ceb51c3a392a143c49f0482489c83886fd06920a1a03acec500ea3942194d2271f9a00c40fd8cf8864f00c401b8d3e815b02b46a48031244e3b9a09ec44702790c8e2a68f1a815b002c004831b0159015e02b908086330c744f6431587fe16ca10fc1fb043d01d612387830e09015e03a83bd042a015c34d40d983a6382c11a80d880af036402b81d2854f0b140d282a6862702642d442f3804a014a162ce5d001e35120c0c1811aa109b61798d3684cb09b47f3412b832a04aa08fc265023d0a0e13a817b19a205f414181468557002c7d581108133117c0bd80990cce04aa150c2b90541074610281d08133117c04c416f8556353a02cc2c500b20094212815d02de04b428c853d09c641da187c2610cc504263718109222906060078e68810701cc041818086130ffc8da43078a9216640f643058a9e3c72181c031006e34da0c8c1911f850c067338f1d1b8e128c2ad4271805219ea12fd0d10c21088e8009055017e416a05ac7830ef1022605a8088832709ac011815d025a09c428c81930446097a047c409011d0bfe871823e817702ec0f842fd84e2019c04a42fb82ba42ba05dc0bb02e905a60ad816885f3118c74a42f79ec2152c7ae406d83b201b40e942f5a276376c00b8ef085e7003c72442e79ee2007c78d42ad855a34a40088e58855b006c17341fd855a07f4008801b19ed04a609490dc815b0a7c05642f185e2344400f8d1485e300440098e18852b0a54688801b1a190a56008800f1c0d0a261448011002e33d2144cd11001a36420a6c4a50299083e12086fd0d6e12948f840a5812a083c05240f38b3a03cc1fc41e5884e0792070c59f01c1093620d8288835709d40d540f38b3603ca071c39b01c508a612690f882d708a40b540cf87b2033a0ddc2950375047600c811c85df0e6c28840678042019a0edc3990a5d044608881da85db0c0435140c78b3a031a0dec1bd05d707ec0c542e9808e1bf2173c00f1a810a961528da28297052c03242e59b96222c6aa42e3894240343cb9107209d0b860fd913085bf37cc4458d7a85bb07ec0f7425784ae1bf216dc01b002234ba16bc7492479027e33686e5000a0ffc0f7809f22550b563388733071a44bc3c341cd84920732169cf4f1f963792166ce791f963692165ce6b1f963682164c01f002e3772163c24302a247ba162c31b1fbd022e18f901b08be45b40458466822b0e3408a42c38616178c36342698b3e09a215fc54f1e790af625088ca8577166c80341278b2e049a15bc3ff080e) (ReplayFast.packedGroup 6 0xdc403d8fcb019607f49138037006233e40728d24833f014c50180150b3a0c7c0cf888b200e01940c58a15006e489c00c8fd0833f014c5018015063e0c0c06481918556489a064c053015b085c00a405380a6100c0428053819202b400a831f233e01bc1308053111606442f64053802a02b403790d303b2467c13080c900a617b4231897304920c7c0c8827f23f1032600a80ad063e467c13080c9111601bc0b0819185d63f320b0c54f0a9a3c62064c015015a01bc86981d9233e0984029816112e609240644053802a085418f800b0556014c7e58e0b03fa0c2c2f1826903210586654854f0cda00c46a740ad815a100c04280ada1a607648cf826102c2067c00a81b3195209047e68fb50df207ec1e6878b08c602b40d441b3833e467c1308ca904823ed437c83cd0f1602b42a7854d1f4d06a618f8def04fe3a320b0c19f233e098412086fd0df23ed41e6878b02c202b625280ac833f015c0c7c32d0435062600b80111a05059600f818e8273005c0088d0081d3005c0088d04811b006c0088d3080b70014798401580b60234796801502b5023600a805700b603a409c90d303b2467c13081891ea2007c04685dd12e503a60b2801580ae005404680e8831f00446b241658272434c0ec919f04c2016c02b8165011a007c2c6854f1f4505960b28189a33e09847e581dd1f9904e602d81e6822b070c1c690e8820b007c0e1811480b7015c00a805b011a03a4042840281d3434c8cf82150b36084450185870c86162c2c4862f077e184c25a852d0aae08aa046c21521a6467c0468014810b153c2a68f4880b7015c00a805b042a467c8698261010a023407484a1233e098410a879705c632a47e683af000601c47da874903f616243b783ef1bd6062c321838907fe101c19d81a881d31e5c1d785890c8617b2046c597024e15143158139031e161c2e185910071021686981d9233e098400a8efb04821bf437a87210d9a02147bb82490c22147416940859436165c093862b1e9e063c08281888103128400283ff20060fbc1c487452296051202dc281002a021402b8215233e434c723826103b202342cd82111406161c32190070b26162c2c481e90c5e0204113861505ea124c0748105086e016c1b18972811b00548cf813921a607648cf8261042a391c12086fd0dea037436684bd033e02340d982f701861474121824905460d8c6fa8f6302ba1a2a0d9c31b1f9606cc16f419f9afe152c6bd41398b2e049c2a2862b031e04e20b7c0310cee0d1c50b40dd80220372057c01f0022358a042c057002a467c13090d3042a02142cd82111406161c32190070b16164c2c4862f1c160ebc113849301021e5c0574085a33e09840b78085000e0b8c927408584821bf47da86b71116402c25090c906f205cc22280851f9905be8cf8261042a391c86981e90b2605ba042c0851b8d05be2c283af0f2e493a0b5c24708120a34370413381e227cc3c1855881a309243c1856c819b0ea43bd40758a9e3d2200ac07500ae033400a817f04ba034412a827f003e04cc40c84a500aa0564654854f033e3e4c5018ed682673e0c2a68fa081a3434c0ec919f01a209840e28df11b9e129407340d1838a37fa066c07503cd02be17a84371d5901d602b817f01a2005407f8215233e097413081f700ea015440c8ad304fe07e410580af1b9501d606881f700ae434c0ec919f04c2097410a817f002a03fc06684a300ea280c0b584a3003e10dc09980af15a501d6251807502d7206413f4075803e05ac2a7828700ea37520b5c54f038a37da066c0d103ee007c02b90d303b2467c13082151c8e00540b78211140608bc0388027010205ac19380cd030a122c1218fb0845f08bc147801f15fa04ca0b7d19f04c2095c038816f05c648ea12bc28f247508be1478f3e83ef015c8cf82611e0e07dc782826f1df507de02b8f07233e098412e817f045e095c50181f684af095c13e82a18d3e1bf213ec24104fa3baa117ceed1e1a0a848648a03247d082e00f91e9243e3caa0fccf7b243e09fc6f741f599520376018866c81a308bc00a80dd00ae05fc12a80570946434c0ec919f04c2085412e80ff15a602bc06881f5038a372a0fac07521550346251825d1e56373479080d1002e07ec07b843702ae2a6c75c901f012102be25180af1952413c7e682330d6e1d2416881f903ea05cc8da820b099a1bba068c4a31e563734790801705ba03dc21b86e51d721d240bd8275237603443304075802e0b7403a86e4845f005406e805704aa467c130822f14060a3c79a8f3f1bae0be4760422f845e0a3e12086f9079a0b746fc82811bdd095612e817f00e23f2c01382af001105be2a78f9a81bb005412e80dd00e23f2c013908100123c5418840dd802a097412a816f0422467c50180dd04c205fc78381f7851e09bc0fb83af0f2e444c2238ea683ef2ddc1a381f6851f3bec7728e0f1d5905be00a825500ae3c1c8cf826104ae09bc13e8eeb2192413c143843d032a05bc0f18eb084fb465c22283af03ed09be0738ee284af0cd477d42559dda3c1477c802b233e420478690c90542111413a8f1c83cf3efc77e41658a9e3da20b0c3051e09056e2a78f4282933f8478641358a9a06846e841339d8236c475c8133093e09f2099c1c31b6103ee00b91e88083008c0ad91bd03ce44040b08487051d)) (q (ReplayFast.packedGroup 6 0xac71080971e5e017c0d281ba80bf00ac71080971e3e0c74797801f1b9607ec0dd86471e62101c02f8eb7006606c48ee8e651e661d2c736859b0c860bb41f7804109260294317861280bf00ac04b8f1f1e62101c7108dcb03f606ec18e8f6304d6029418580490046423c0ae908d03b22fec1a78231212a0f94097805f039e161204bc02b1e5e0c6c2a3901b23cd02062a381f303f615dc1d48dca809339b407884ea80730fbc2158493021900ae0158039009202041018efc8103020477d40498072386c0248efd00de17b4063845f0296190c22a8eab075e03840c180c4809300e40158f011df60124777922d1845012618d8547009100e60158039012e02741018e34813b020471940978072025c71a859f063e38e40d78d95200e150c0558e2c812f00e471c802b1c6601f612481af09421df46ca824f07fe01a67168029009b151c1864039805600e402685a100d23df408c806e80d3286c10180050c563d4400f809f0a9600cc7c08ecd044e09d4116404d80d201347c2840f1ea5013602682491f8a152c37a86f90d9a0f340f8820503a6076428e8f511eae01bc0a586430b0e19bc070404d9efe3d5418f806f003e490c0a58643009a0ebc33780e10b0644f4768406980d206b47be40698636151c037901b23f500e6034802b007201f404e801f01021284654922b012d02760158069007201f404e40a78492101c3c187230ef21554083409d810212848f08097049e3e14768854b1f16183486440979ea63d54761813b0a9635847ab826b0b36190c13a919a811305d405e837a80fb00ac034803900520ea485883ff094248b41f740399eea02247a7801f056e02b46b680971eee191c003862b000a15142cb8f4f07ce030c0938ecb05b20a6c09b82b5028a01f405385c3075644942448039220610ca04bc01f04921c6c3c186f50ef20f4c87b85ab0da21b247bc40898636151c80d821a80d3025c0348de7031601ba034c1fb00d205dc04b802b013a06bc058859f04063d540db838d01120b52058cf511efe00141ff8104813b07ec7b98203039a3dda04bc02b00d2025c04e80811bc9022608a8689011102760fd81771359025e04b8deb1bb209240bb8de90266152c37a87411bda166c05a823c812f05dc0d0803303f605dc0d790cf1f0a3b442a582751f1501a650d802b063601dc7ef81e6805700ac70d8069027e38e2034c1af1b2a189403981a51c6a345c00880db01a238b2024d01b0bd900ae024813f1e0200ac3128073034a3bf46a2802d00d23bbc34380b080d309c4015c0ef1dfa144c82e919508fe0ffc0c68003096236fc0158eef00323c0477f80ad1a8a03e404e810d0772017413480691cba054404b40ef9dfe3c040158eef080e36fc00c80ad1a8a3c04777840707ce0c74159804d1e0617ac17f8243049603bc32f815d0242046c27084310a66121c03440ad805a0872015cf011dfe00ac0128f010a8e0e6c106809b21620ac41ff85eb05fe0a64077402b9b7e3514016800d0cda1bf481e82411cba09840158112809304fc02480ad023a07442cf818d0962144c82e9195000611fc07c809d021a0ee402e826909be01a430990a10afe075a0e8c11d034a05dc7bf906f1bcd04760f386250bba04746b740ad809207a40d281d11efe379c00b80ac83a301bc258824d20b90126024813f863a191a028c0df00a1012609f81d1009105de00f80171bb101260d2804904923f1437a81af026737a46ec84070e3501260d2831d1eaa330c6f5801f018607ec0e58ed10d121c843a4826b009a3d8c7c580a50266000c8658243048a091c077815d0122048408d83ff02ee0ae41f683ef020e021c46b8443092e0122099c01f063a423c09941d1827e0694012831d03a209247e286f50ebe02b400b8de90316406c1cd8ded062e0cea056c5fb039a00cc0f981fb1b6a0bbc1358f630159074618e8f851bd6005c0e5866d00663b440269242839707ec36986e50dfa12f40f5824103b2074209fc1e902fa079c0ee802d21ea17ec3918f551f0a04fc11081df06be090c0e580ee83bb35cc2e48d60824700b40ee8249024643846f441e984e2079e09c81dd039a17ec0fd802d1a0107767c28d731bd6077c02382da8397009c1ff85e90395070e77a80191b8906ee78f801f1aaa045c01681df03960144000822501be39b40d9c2911b9506b62a3806e83233c946ad8f47005a02c20bec01f0022358209fcd7302463e1208ec1231ef9044e0ea817d037607a2072c253215d03660ae826b05f903560168251023903260bd8275022502b631780a480ff16740d64071802a014c03d80ad063e039406481b3042a467c869826103b2070c03c8071111609fc0c88d1d00fe036470583af046a03540ca813e80ff3ad47258d3900fe080c75f41c38386062c03241c38b3a31fc0d6c10503860ffc39981ac836702b477440e5815a015c8e040ad80a6005407280ac833f007c00b8db28323007c00d80110549039618f82152036161c3218589018e115407040ad80a6067c0728015063e222c8cf826100f608cc056854d1b720a5c90a40e580a6067c86981d9233e098402b8015063e039401b80ad0321039612086f50d9a08cc00a807b063e0394155832904fe45040188d3b06663492072c01500f63f2c0728db68353007c00b8de2827f099409f40e5802a) (ReplayFast.packedGroup 6 0x1b7c019802d0d9a3adc6aa8f63004605741358059014a3c7c18581a71f71010e0108e21007639b400d804d0086000406d82031e3e3cc41148f2e808700b4021404d804200ec6e58e6d0db6080c79840479d6e01ec201403b800e008401d80471e6a38847968f2b009a355424f817f04ba206402a801f002e3c7c6e58f2f00b609ac04981ab1e6217e479985eb1711016e24f8e2119123adc109814d0d7226148128feb1426082421f844909920ec48d581c11719015679a8f2b093e388401f82591d6e423c0ae8f6304d601dc0338095030a04b41ff80552001013624f80110145011e01d80211e5a001c023831d000e008479a8e21009a3c7c00f920f034a423c75b8dcb02ba01b40e2404d800e008479a804d002e06ca026c0231c42483c75b829102ba024c6e582c304324232023ce2101fe3cb46aa8011005a011c3c7804d1e3e19a435a8f35094610e411b81730c0a101c098404d9c4200b404182371b9500ee0108e6d000e3cb479a84a304ba00ec0bf8819009a27b42014055817a4092026c25b01e22c0a01dc4a3043e372c710803b008706946aa403b8946006c01680470872454c3c784090c0a3c7c30e80808043010c01d80071c7a00840268e3301fe03ec2528ca90d6e3ed40ba8173240e3fa427c83c3076e1cec1018fef1c720f1c02d404d81f60a446ca4043807639047044021800e00ec71e8e350042010c719849f009a382460c8c1d00fa48bc65486b71f6a1d240ba817306f20dec8b2819509ea13341e1843d08e2078c1499036808703ec0d28d94804300ec0038e3d008638d4719849f009a382403e805500f2017c71680c31c2a32a435b874902e600840988bee80bf01f40668e3880ab38cc6ca8077243e03dc716404d848e0b847eb8d9507fe10240344043800e00ec71a80431c1203ec6ca8073004e0e5c8e79161074613fc2568187096d010e12382e11b2a473c06d849301d638b201dc03b063e0134021805500be022484780ff00ee01e4048c4a519521adc7da817302ea3fa40ce80c103e2403437386e30b9a3fd43c687a30c0a3fbc1e34089894a022400d8e871952152c35b8e8b23e201ec727405f800e3904746803b000e013402f801f1eb20c1c2dc859d0079017e04885fb006616e404c8ed480ab32a40c786b70b3a0264765803323e219b4249801f00360fec7a784251d05013600380430076025c02a805f0112002c09c817d084a013201fc6690d6a00fc0ba4089894a022202ace411a5a099c1018e88807700ec04e8043000e027c7b980fb1bce3df4720854b1d0a3e04054801f1ea20c6c0d5805500c63b32054c09f013a3df42a58f811c823a14913803301923b32053c17b04ea051a04fc03b013a010c0038e41013e06fc24f922f1952432435b8fb508e205d40b9817106f603040ce84cd076207043734063800e05fc12e80628113489c65486b71f6a022204fc0fb1d0637940c7809f003e3d3c18d81ab00aa3b2c050d22b1951027e0c78f7501f6379404f831b13623d3c02080a5014e3ddc072815d241e3b2a04fc1ab00aa47847654063824a083c0cb82610206284a01dc09d0086001c01d8e8d00c6007c00b8f591bde0c6c02a8ca90b721adc0d591f11da9018e04e8007008600ec74680231ef6018c7ac922700663b540ae809f1bde3e240ae8f8301b203940538f8c813f07ec86583a10209018e00380430636489c0198ed5211e01dc0d585b88077091c00d8f7b1f06333c665803b02a600cc0318f5908121e0c075874b0e46125424e83ed0a6e041c1c5847301421d742a590e680c7054c0198ed501fe091c00d8547219616e40f981fb19a237bc1d4828500c602a204ec09d04ee35ba04ec09d0086017c04f801100be06fc6ba849f1952432435b843d23e205d40958d3c813f127c04f80a3805a43bc7f386e50f1e028a04fc1bf1aea489c01982831a790276003809784ee35da02fc2771ad9010e02f8203008606940218083012e0a4413b8d2c812f05f412391cf0926025c0758d6f005a243a04bc2471ac20ba411f405f8086036c0d2817d239e124c02f8fc50dfa1be435b866d079a02ea02fc2771ae5016e5f78fc48087010c07d8de88087001c02d831d00be03ec2a58ded0086379c2ce818b0a85010e07d854b1bda0c7402181771bb2029c4f691ea808700940218deb1f8a1bf41cd8749061242c202fc05b1bde005c0fd805f1f060734048c2031f19017e6f781fb002e0c7402f8f59012e072c86581cd01861c8412182471f1a3b5474685450122064c1ff85b12499025e18e908f02d63a3202fc1fb002e432c0e682471f1a0144746405b80b637a46b8802d046d016e09c854b23d234046f68319024501461cd877a8093005c06a4021894646ec0108240805700b40284021861e05d2003c02b1dc600ac04b8e211e5e012400380211e59012e21e804a8043080c0378f1f003e38842a58f330296190c22c83af0cde038475b913d0b0d001e7958f2f1e3e016c0828dcb00be027432380211e3e007c003805b07ce3cac09384a105b20a6c09b82b91422460a04ecf2f1e3e016c02f8f31013a007c61185510e8200cc38d8eb704860bec06c409d9e623c7c73682290e82308a02fcf1f003e02b46aa405b87fe101c02d40498056017c79684b1239e372c037820320ba46541ff847f009203e4134810c80bf)))) (q (q (ReplayFast.packedGroup 6 0x38fa015c00300221a440034003800600fc0038203005a00d43388733005615340428f39011603cc1d9804b1d79000e01f8002805b00fc000802d000d010e2a68f70807309d48394011800e00444d38011000e010c00880038002001c001802d834a00d409a4011802200fc2a380651179009621a809b073601840a081e08023001c01f833f00220a040034011807e00040038011002706940164011807e001c19f803f000e00b40008025073642c41ff809b041a0c6c003922f0022004c01c842b02861d2408681cb095e3672009cd8f00260b5c0e54011a45e091c2758783230a004201cc39b21620ffc01c404598fe001a021c54700ca0212018c1fb213d008e22390d68027384c15d8e10802336746cd818b203500162a3901b06590006009800100221a0400340018026001c00080050046388c01882031c4900de2cc9006806305bc689402b8a9a00aa002c00504060002002c0070002004c0118e430e4600c401b80430a8a01142ca823907fe001412e817f02b24742022cf21057a3c8a021c04d057d00de0238d5680630c6c50d815911963cdc4f681568047001c0098001063a27b404240018026001c4d380010026001c01880231c861a048e083b30a9a1c8c3998725008500c601180010026001c7218733035a153c10b8f4d00423cf2015cf4b00423ce2011c0010026001c001c54d1e720af47a040018026001c01180011a26000c01886710cca0f340f780370055000e0188665079a036c16e8d928003008c009800700061a047218001006f1c8c8b083b90a9a3c94042823907fe043a000cf910da6390c391803500560c847d681c9064a3c940228dd1020e0ffc000402b83f637440c5854b00ca3752011c013000e00ac0118d131c5238948a68e1f006200da011c0130056001c011902280030004341867f01be07ec8708087058e013a011c051004601cc2a68190804700d41928049006e37240118f2480933d1c79380491ba501466ae81b51aa500ae00980070006344c06e86d301b6364c0fd90db1c4d000e009800700a20c74015800300e6153c02a8547073610d4858809b203622e405c836c80ab37540118f488057001c2a3854d0056066403a4051800e00d433686e501b60b7467e404d876600d414e835501a6056a023c2bd1ab1010e3598f24806f43f4602402ba216038c2c9857d1c15008e1ac802a8027001c009801100460a2414a82f1006e346402180cd1a3d010e7e286fd01ae1a7c2128d1a806f0bc406d82888047004c008801b003e002c0038023008600dc023829f015e428c1d984931fc23fac2a78205032e35ac0bd8128808f0c1c8938d2f07120ecc09e8376806f00dc0b28281015d00de01b80110036033469782810119010e008801f16e2010c008801b002e002c2a380471f8a1bf47da804d075242c42128d2f004201bc69a404d8022005c0fe81890d7a008468540479a0e009c69940438022007c0058037008605940578d6905423f12021c31b0a8e0ea485883ff0086406c0238d831af2361c7e287890041011e02383b30efa40041248d8c808f36042dd8d7c8087010c2a78d848087153c6bf877f1b1500de07482810311008e011804301b601440fe40238022006c00b801f0016008c01b8fc50dfa1adc023811100e60e8c8e78397092605b2023c00b01b6151c1cd8c7b03f900de6b48d071a6601cc07b4023804600dc021c11105220a7a01bc011002e002c01b824901b6151c1cd80e91a160c5419d403781b6341a011c31d0022005c00f800b00460444039854f1ad61a3480d4023863a036c2a7854720363422009c03f000e004c01192270062346c1408d18802700fc0038023006e00fc003813f244e00c40098d1b19521d241a54037807e001c0218023a44e00dc0188d0f0132008a021c043008e00c468f8d1b039a093c0fd8493239e33d2023c0430bf619c43368d1f0e4608e40e5858f05223662021c1f51a2a347c0e681fb01b633d2015c1df005500fe003803b9f2232a2016c54d1c7d008e2a78d2080430ecc7f44013806a00c469140078026008477180071e0a386c0118eff007600fc0168eaa807f3bfc0198efb0142124c2518efd0a963c0c0d2859d1b7e3fb400c8eee807739741538efb094a039c13081d7040a07c4084810080670534631820e8047008470d8ee3000e3c140098c6f244e00cc77f8eab0076397401183131dfa128c01f8efb2192039c1118261080210140eb8205243a1b9c27883b1059e173c13c403f834a004a01dc0211c363b8c009922700663aac77f802d82ba029c2d440239b7e386c0198eab1dfe39740bc8f6304d602941898efd0946008c7ec81011df61ad405f872f1fd1008e6df817909463dac047828b1e023bbc0f9863305dd004e0108ee31a8a446c9138013001a0b147778dbf00463bf4013c42501ad008e0108ee3000e3c1470d83e70946036c77d80e700c643241308eab087a075c0a78205032a4022010c02100863cac71080071e6a12940118d55002200b401f40238042001c71080431e563cd401d80231e3e007c02340238042001c0218f2b1e6a1294011804d004e00ec212805504261ae41c48ce880ab1094183815f03c9013601080431c4200ec0038e6d00363cac79a804784b2011a011c0230099010e02182910086008e010803b1b9607ec71081ef046e) (q (ReplayFast.packedGroup 5 0x3c0658e5e80370c6c00d802920cd006e00d80050132007e0008161000d006e00280070076002c0fe842503b614640b48485091e03f2006c1ad000b0014001803f001a01e40038001003605fc12e8f07003e0ecc33a8feb16ee1cbc06786b51f823f544468173048208fc1f780b70216133413d814907b61daa00fc01b0002001c00f854f05063c2a00fc0010006006c003801f076628347598c5121ae127c90e837b04c6081c39787331f8219cc120823f03de0aa4277401f8002001c78681631d59006e001800d00520e7403983970cb2476425683bb2365004e7858ead02aa047a001c0070002000a008c2052439003601f80070002004400690968023001c0008a0a800b001c0008fbe80070c6c2a3901b02c100060038001000a269a000c0050006001c000801f0d21000600080050006006c00888bd0ece16740b34011802200140038281067d004600280030002001c00980170a9a365a002c003003e00140228011000a000c00d8007004a009c81d4011800e004400280250056408c003831b00020014506854d010a06ac75e402b800e000c00d80052075009600380050006005c8554011800200140018017000e42ac0d291c0800b001c000800300220014012802b0036005c016854d01220b9a016c3b3003e167c01c806f19523ed41bd802d0082124c32190a3223e177c8cd40398036007c8c84025800e00940028003007206b4013801b002e15340488ea4807300140018017000e00e4701818b03fd00e600d80171b55009600280110006006c0038025004e2862012c003002e44b400340058022000c00f8001000e00140128cbd003e00ac02181b9087a111c00d801f0a9a00b473e80391d8d009600280110006006c00b8007004a295c2a680911f41009600382810002001400880030036005c003912d004a153418d8f991d2206ac0b18ed88063111c8dd4005800e000c00880050056007c1408cbc8057007c5b340058022001c18d8547203600ac18d80048057153c2a682811f3d009619680068023000c0008007002200940d28017003e066a012c00b041a0092008c0030002001c01580110062011c00d801f0a9a185c73e40478036005c00f81a91b460b240b180c9033d00c600081a5000e0004001802b002e002c106843501360e6c03083ff0a9a37ec9178e04805b153c2a68f6e80570c740018017003e000400380112036069483a40118006005c0008007034a380a001c003135200ac0018011000e1a44016859d063e27b42a180ab01f6062a016c003117900ae0018007134e00ac0018001000e0cfc01681a50186153470b8d97006222f2016c54d0502) (ReplayFast.packedGroup 4 0x194769400d8e423ed400c838d0bca1e1a004c0710001001e0298000800b0054000400385e600f2000c00700023ba400180010e31000e0008003000e001400991a6800b001c00080050645000e0038001000600fc005867b0a9a070a002c003000a001c000806f001a003c01f8687063e002c004807702c2190c10180c70296115422d805d01c2068c1e080b301ea01aa007c00700023f42006c007000a01bc312800f007600640c54005800a00340018007000200447e8801d00363c3c73180c30a9e3abc0648f188037153400340119f7e0af48d3400f800e00040018fd0801b00140018007000200ec2a681a5038500160018007000215340b08ef51e1e030c1418eae800700040018005001a001c191854d02c23c2403d80331d5d00360028003000e0004006854d02c23c247878f1b02f60ecc008400d8a9a3c247878eaf1e360ecc0114005800e0004002800d01320582006c0070002001400681a5006a003c654854d02c2109435b8eaf0b3a0fec24991f0800b001c000801f000600140d2803500360324007401b8a9a48b47578f1b00623c3a007c54d1952371487d8e62801b006c00680050002001c0078099249e153c78e8013827a0082007c03f0002003400d8005000e003c1d9801301960582009c1810d3209b2007cd470026))) (q (q (ReplayFast.packedGroup 3 0x764102801d002a0aac100401d82ee080200bc0030002005c00a81770475005e0018001063e0aac4fa89728007000c0ec801c800700047e58037000e1674001824901e237ac0f680170379000e0008fcb006e003c00181390d1e0082001c003000d008668081fb038e1b4c884825f1ae50076869800080071674001400f801e00240098eca801f0024007831f003a000400380211b6a3f2c00a827f1d8634f472782471d9e27ac20885451da1003e076800e8043005c0fd807f1d8600dc12f8ed0803f372c03f8006803b0024755401b842e001a00cc0091cd90056445831f0009004e02b80008023092c00e90ec801f) (ReplayFast.packedGroup 2 0xc7c0008dbf1f96005413f8eef1a8a3974017919f04c2080c0088f008017004c0058003003600040038eef0b3a003437e90c280173bec001c0010006002c8f48017049200741018dea803b005c12380010006002c007831f002a09fc1398d2c80170c7c0058fab02ed005e0018001063e005c13081d503ae)) (q (ReplayFast.packedGroup 1 0x1ec0018ee300363adc000831f001601e400a827f05ca045c00c81df1929002e004800700f6000c771801b1e3e007c0098f2a800700240058003001e) (ReplayFast.packedGroup 0 0x14004800700f6000c7978009000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24766 : (runProg 6 (evenMask 217) (s24766,get4 s24766 0) p24766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h9 h13 h21 h29 h50 h51 h57 h67 h73 h77 h82 h83 h85 h89 h99 h116 h118 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u21 (R u13 (R u1 Z211 1) 13) 21)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s24766 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z4344,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u118 Z1141 118),(R Z5247 u29 29),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2140,(R Z6077 u116 116),Z2140,Z2140⟩,⟨Z3105,(R Z7024 u116 116),Z3105,Z3105⟩⟩,⟨⟨Z264,Z4811,Z264,Z264⟩,⟨(R u32 Z1425 32),Z5434,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2273 112),(R Z6394 u82 82),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3352,Z7255,Z3352,Z3352⟩⟩,⟨⟨Z471,Z4990,Z471,Z471⟩,⟨(R u96 Z1644 96),(R Z5602 u29 29),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2430 112),(R Z6722 u99 99),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3566,(R (R Z7536 u82 82) u99 99),Z3566,Z3566⟩⟩,⟨⟨(R u13 Z680 13),Z5102,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨(R Z1918 u117 117),(R Z5738 u29 29),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),Z6862,(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩,⟨Z3861,(R Z7780 u99 99),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4564,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u32 Z1218 32),Z5279,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2169,(R Z6146 u116 116),Z2169,Z2169⟩,⟨Z3165,(R (R Z7119 u89 89) u99 99),Z3165,Z3165⟩⟩,⟨⟨Z293,Z4909,Z293,Z293⟩,⟨(R (R Z1516 u77 77) u85 85),Z5466,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u13 Z2313 13),Z6538,(R u13 Z2313 13),(R u13 Z2313 13)⟩,⟨Z3424,(R Z7280 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R Z509 u73 73),Z5016,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨Z1712,Z5630,Z1712,Z1712⟩,⟨(R u48 Z2471 48),Z6746,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3639,(R Z7689 u89 89),Z3639,Z3639⟩⟩,⟨⟨(R u13 Z740 13),Z5131,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨Z1959,Z5801,Z1959,Z1959⟩,⟨Z2946,(R Z6906 u89 89),Z2946,Z2946⟩,⟨Z3881,(R Z7822 u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z149,Z4692,Z149,Z149⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57),Z5343,(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57),(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57)⟩,⟨Z2200,Z6205,Z2200,Z2200⟩,⟨(R Z3236 u55 55),(R Z7152 u116 116),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z320,Z4931,Z320,Z320⟩,⟨(R u96 Z1558 96),(R Z5510 u29 29),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2349 48),(R Z6590 u99 99),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3455,(R Z7352 u89 89),Z3455,Z3455⟩⟩,⟨⟨Z544,Z5045,Z544,Z544⟩,⟨Z1772,(R Z5657 u29 29),Z1772,Z1772⟩,⟨(R u113 Z2518 113),(R (R Z6795 u82 82) u89 89),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3697,(R (R Z7712 u89 89) u116 116),Z3697,Z3697⟩⟩,⟨⟨Z894,Z5159,Z894,Z894⟩,⟨(R Z2025 u99 99),Z5852,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z2993,(R Z6951 u82 82),Z2993,Z2993⟩,Z4032⟩⟩,⟨⟨⟨Z185,Z4761,Z185,Z185⟩,⟨Z1360,Z5383,Z1360,Z1360⟩,⟨Z2234,(R Z6270 u116 116),Z2234,Z2234⟩,⟨Z3319,(R Z7208 u82 82),Z3319,Z3319⟩⟩,⟨⟨Z366,Z4961,Z366,Z366⟩,⟨(R u96 Z1604 96),Z5570,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2387 112),Z6642,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3521,(R Z7385 u116 116),Z3521,Z3521⟩⟩,⟨⟨Z605,Z5075,Z605,Z605⟩,⟨Z1840,Z5707,Z1840,Z1840⟩,⟨(R u118 Z2772 118),(R Z6839 u99 99),(R u118 Z2772 118),(R u118 Z2772 118)⟩,⟨Z3760,Z7746,Z3760,Z3760⟩⟩,⟨⟨(R Z1014 u19 19),Z5212,(R Z1014 u19 19),(R Z1014 u19 19)⟩,⟨(R u112 Z2073 112),Z6026,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3046 u115 115),Z6999,(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4204⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z4432,(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨(R u21 Z1162 21),(R Z5258 u29 29),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2145,Z6094,Z2145,Z2145⟩,⟨Z3132,(R Z7044 u99 99),Z3132,Z3132⟩⟩,⟨⟨(R Z270 u5 5),Z4837,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u96 Z1444 96),Z5441,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2280 112),(R (R Z6497 u89 89) u99 99),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3378,(R Z7262 u99 99),Z3378,Z3378⟩⟩,⟨⟨Z476,Z4995,Z476,Z476⟩,⟨(R u96 Z1648 96),Z5610,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2434 112),Z6729,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3579,(R (R Z7540 u82 82) u116 116),Z3579,Z3579⟩⟩,⟨⟨Z716,Z5115,Z716,Z716⟩,⟨Z1924,(R Z5744 u29 29),Z1924,Z1924⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),(R Z6871 u116 116),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩,⟨Z3868,(R (R Z7786 u99 99) u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4588,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1232 96),Z5298,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2177,Z6166,Z2177,Z2177⟩,⟨(R Z3184 u54 54),(R Z7125 u89 89),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z297,Z4913,Z297,Z297⟩,⟨(R u32 Z1530 32),Z5475,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2327,(R Z6548 u116 116),Z2327,Z2327⟩,⟨Z3434,(R Z7310 u82 82),Z3434,Z3434⟩⟩,⟨⟨Z518,Z5024,Z518,Z518⟩,⟨(R (R Z1735 u33 33) u50 50),Z5635,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2475 112),(R Z6753 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3656,(R Z7695 u89 89),Z3656,Z3656⟩⟩,⟨⟨(R Z773 u77 77),(R Z5140 u29 29),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u118 Z1969 118),Z5809,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6910,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3885⟩⟩,⟨⟨⟨Z159,Z4733,Z159,Z159⟩,⟨Z1316,Z5351,Z1316,Z1316⟩,⟨Z2205,Z6221,Z2205,Z2205⟩,⟨(R u119 Z3254 119),(R Z7174 u82 82),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z329,Z4940,Z329,Z329⟩,⟨Z1570,Z5515,Z1570,Z1570⟩,⟨(R u48 Z2359 48),(R Z6596 u99 99),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3463,Z7359,Z3463,Z3463⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5056,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1783,Z5670,Z1783,Z1783⟩,⟨(R u113 Z2556 113),(R Z6799 u82 82),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3704,(R (R Z7721 u89 89) u116 116),Z3704,Z3704⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5172,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u48 Z2041 48),Z5887,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u51 Z3004 51),(R Z6982 u89 89),(R u51 Z3004 51),(R u51 Z3004 51)⟩,Z4096⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4769,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R Z1385 u19 19),Z5397,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨(R Z2239 u99 99),(R (R Z6358 u82 82) u89 89),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3323,(R Z7214 u82 82),Z3323,Z3323⟩⟩,⟨⟨Z378,Z4970,Z378,Z378⟩,⟨(R u32 Z1627 32),(R Z5587 u29 29),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2402 48),(R Z6664 u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3528,(R (R (R Z7516 u82 82) u89 89) u116 116),Z3528,Z3528⟩⟩,⟨⟨Z616,Z5081,Z616,Z616⟩,⟨(R (R Z1865 u99 99) u116 116),(R Z5715 u29 29),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R u118 Z2776 118),Z6845,(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3764,Z7752,Z3764,Z3764⟩⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z5220,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z2084,Z6037,Z2084,Z2084⟩,⟨Z3052,(R (R Z7003 u99 99) u116 116),Z3052,Z3052⟩,Z4224⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4468,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u83 Z1191 83),(R Z5262 u29 29),(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z2156,(R Z6114 u82 82),Z2156,Z2156⟩,⟨Z3147,Z7051,Z3147,Z3147⟩⟩,⟨⟨Z281,Z4862,Z281,Z281⟩,⟨(R u96 Z1451 96),Z5448,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2287 112),(R Z6502 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3394,(R Z7266 u116 116),Z3394,Z3394⟩⟩,⟨⟨(R Z481 u9 9),(R Z5003 u29 29),(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u96 Z1652 96),Z5616,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2460 48),(R Z6734 u82 82),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3616,(R Z7549 u82 82),Z3616,Z3616⟩⟩,⟨⟨(R Z721 u77 77),Z5120,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R Z1945 u54 54),Z5768,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u119 (R u118 Z2869 118) 119),(R Z6887 u82 82),(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩,⟨Z3872,(R Z7797 u116 116),Z3872,Z3872⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4616,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u96 Z1241 96),Z5315,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2183,(R Z6190 u89 89),Z2183,Z2183⟩,⟨(R u118 Z3201 118),Z7134,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z305,Z4917,Z305,Z305⟩,⟨(R u32 Z1534 32),Z5489,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2338,Z6566,Z2338,Z2338⟩,⟨Z3443,(R Z7318 u82 82),Z3443,Z3443⟩⟩,⟨⟨Z529,Z5030,Z529,Z529⟩,⟨Z1755,Z5641,Z1755,Z1755⟩,⟨(R u112 Z2480 112),Z6757,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3668,(R (R Z7702 u89 89) u99 99),Z3668,Z3668⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z5145 u29 29),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1981,Z5822,Z1981,Z1981⟩,⟨Z2978,(R Z6921 u89 89),Z2978,Z2978⟩,Z3984⟩⟩,⟨⟨⟨Z164,Z4741,Z164,Z164⟩,⟨Z1333,Z5356,Z1333,Z1333⟩,⟨Z2212,(R Z6237 u82 82),Z2212,Z2212⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7180,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z340,Z4951,Z340,Z340⟩,⟨(R u32 Z1580 32),(R Z5535 u29 29),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2363 48),(R Z6600 u99 99),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3493,(R Z7367 u99 99),Z3493,Z3493⟩⟩,⟨⟨Z565,Z5063,Z565,Z565⟩,⟨Z1819,Z5678,Z1819,Z1819⟩,⟨(R u51 Z2633 51),(R Z6805 u82 82),(R u51 Z2633 51),(R u51 Z2633 51)⟩,⟨Z3713,(R Z7734 u99 99),Z3713,Z3713⟩⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z5181,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨(R u48 Z2050 48),Z5966,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u51 Z3019 51),(R (R Z6986 u89 89) u116 116),(R u51 Z3019 51),(R u51 Z3019 51)⟩,Z4152⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4775,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u83 Z1403 83),Z5407,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨(R u48 Z2243 48),(R (R Z6366 u82 82) u99 99),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3327,(R Z7241 u89 89),Z3327,Z3327⟩⟩,⟨⟨Z386,Z4979,Z386,Z386⟩,⟨(R u32 Z1633 32),Z5591,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2406 48),Z6701,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3542,(R Z7523 u82 82),Z3542,Z3542⟩⟩,⟨⟨(R u13 (R (R Z640 u5 5) u9 9) 13),Z5090,(R u13 (R (R Z640 u5 5) u9 9) 13),(R u13 (R (R Z640 u5 5) u9 9) 13)⟩,⟨Z1871,(R Z5720 u29 29),Z1871,Z1871⟩,⟨(R u118 (R Z2782 u117 117) 118),(R (R Z6850 u99 99) u116 116),(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩,⟨Z3830,(R Z7758 u116 116),Z3830,Z3830⟩⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u29 29) u53 53),Z5233,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u29 29) u53 53),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u29 29) u53 53)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6058 u89 89),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3081,Z7009,Z3081,Z3081⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4536 u29 29),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u32 Z1206 32),(R Z5266 u29 29),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2162,(R Z6133 u99 99),Z2162,Z2162⟩,⟨(R Z3156 u117 117),(R Z7085 u82 82),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z287,Z4904,Z287,Z287⟩,⟨(R u96 Z1458 96),(R Z5458 u29 29),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u13 Z2304 13),(R Z6533 u99 99),(R u13 Z2304 13),(R u13 Z2304 13)⟩,⟨Z3412,(R Z7272 u116 116),Z3412,Z3412⟩⟩,⟨⟨Z498,(R Z5010 u29 29),Z498,Z498⟩,⟨(R u96 Z1658 96),Z5623,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2465 48),Z6740,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3620,(R (R Z7555 u82 82) u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u13 Z736 13),Z5126,(R u13 Z736 13),(R u13 Z736 13)⟩,⟨Z1955,Z5788,Z1955,Z1955⟩,⟨(R u113 Z2927 113),Z6898,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3876,(R Z7807 u116 116),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R Z113 u19 19),Z4656,(R Z113 u19 19),(R Z113 u19 19)⟩,⟨(R u96 Z1247 96),Z5326,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2187,(R Z6197 u99 99),Z2187,Z2187⟩,⟨(R Z3232 u55 55),(R Z7142 u99 99),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨Z309,Z4924,Z309,Z309⟩,⟨(R u96 Z1548 96),Z5497,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2345 u77 77),(R Z6574 u99 99),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3449,(R Z7345 u89 89),Z3449,Z3449⟩⟩,⟨⟨(R Z533 u9 9),Z5037,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1762,Z5652,Z1762,Z1762⟩,⟨(R u112 Z2485 112),(R Z6768 u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3680,(R (R Z7706 u89 89) u116 116),Z3680,Z3680⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5151,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u119 Z2006 119),Z5841,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2986,(R Z6926 u116 116),Z2986,Z2986⟩,(R Z4008 u29 29)⟩⟩,⟨⟨⟨Z180,Z4754,Z180,Z180⟩,⟨(R Z1356 u89 89),Z5376,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2225,Z6254,Z2225,Z2225⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7204 u82 82) u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z349 u67 67),Z4956,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1600 96),Z5552,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2377 112),Z6626,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3510,(R Z7371 u116 116),Z3510,Z3510⟩⟩,⟨⟨Z590,Z5069,Z590,Z590⟩,⟨Z1828,Z5691,Z1828,Z1828⟩,⟨Z2645,(R Z6832 u89 89),Z2645,Z2645⟩,⟨Z3721,(R Z7740 u99 99),Z3721,Z3721⟩⟩,⟨⟨Z989,Z5195,Z989,Z989⟩,⟨(R u112 Z2065 112),(R Z5994 u99 99),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3031,(R Z6992 u99 99),Z3031,Z3031⟩,Z4172⟩⟩,⟨⟨⟨Z247,Z4782,Z247,Z247⟩,⟨Z1413,Z5429,Z1413,Z1413⟩,⟨(R u48 Z2255 48),(R (R Z6378 u82 82) u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3337,(R Z7248 u99 99),Z3337,Z3337⟩⟩,⟨⟨Z403,Z4984,Z403,Z403⟩,⟨(R u32 Z1638 32),(R Z5598 u29 29),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2410 48),Z6715,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3557,(R Z7530 u82 82),Z3557,Z3557⟩⟩,⟨⟨(R u13 Z676 13),Z5095,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z5732 u29 29),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u119 Z2821 119),Z6856,(R u119 Z2821 119),(R u119 Z2821 119)⟩,⟨Z3849,(R Z7774 u99 99),Z3849,Z3849⟩⟩,⟨⟨(R u21 Z1100 21),Z5238,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z2133 u73 73),(R Z6066 u99 99),(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R Z3100 u116 116),Z7015,(R Z3100 u116 116),(R Z3100 u116 116)⟩,Z4288⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4352,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1142 u82 82) u85 85),Z5248,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2141,(R Z6078 u116 116),Z2141,Z2141⟩,⟨Z3108,(R Z7025 u116 116),Z3108,Z3108⟩⟩,⟨⟨Z266,Z4828,Z266,Z266⟩,⟨(R u32 Z1430 32),Z5436,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2274 112),(R Z6398 u82 82),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3372,(R Z7257 u99 99),Z3372,Z3372⟩⟩,⟨⟨Z472,(R Z4991 u29 29),Z472,Z472⟩,⟨(R u96 Z1645 96),(R Z5603 u29 29),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2431 112),Z6723,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3569,(R (R Z7537 u82 82) u99 99),Z3569,Z3569⟩⟩,⟨⟨Z697,(R Z5104 u29 29),Z697,Z697⟩,⟨(R Z1920 u117 117),(R Z5741 u29 29),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),Z6866,(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩,⟨Z3863,(R Z7781 u99 99),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4568,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u32 Z1219 32),Z5292,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2170,(R Z6148 u116 116),Z2170,Z2170⟩,⟨(R Z3179 u54 54),(R Z7120 u89 89),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z294,(R Z4910 u29 29),Z294,Z294⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5471,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u13 Z2314 13),Z6541,(R u13 Z2314 13),(R u13 Z2314 13)⟩,⟨Z3427,(R Z7281 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R Z510 u73 73),Z5019,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨Z1723,Z5631,Z1723,Z1723⟩,⟨(R u112 Z2472 112),Z6747,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3641,(R Z7690 u89 89),Z3641,Z3641⟩⟩,⟨⟨Z749,Z5136,Z749,Z749⟩,⟨(R u118 Z1960 118),Z5802,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2959,Z6907,Z2959,Z2959⟩,⟨Z3882,Z7830,Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z150,Z4704,Z150,Z150⟩,⟨Z1307,Z5345,Z1307,Z1307⟩,⟨Z2201,Z6206,Z2201,Z2201⟩,⟨(R u119 Z3248 119),Z7155,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R Z322 u5 5),Z4935,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R u96 Z1559 96),Z5511,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2350 48),(R Z6591 u99 99),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3456,(R Z7353 u99 99),Z3456,Z3456⟩⟩,⟨⟨Z548,Z5046,Z548,Z548⟩,⟨(R u51 Z1773 51),(R Z5658 u29 29),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R Z6796 u82 82),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117)⟩,⟨Z3699,(R Z7716 u89 89),Z3699,Z3699⟩⟩,⟨⟨Z895,Z5160,Z895,Z895⟩,⟨(R u48 Z2032 48),Z5855,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2994,(R Z6952 u82 82),Z2994,Z2994⟩,Z4052⟩⟩,⟨⟨⟨Z186,Z4762,Z186,Z186⟩,⟨Z1363,Z5384,Z1363,Z1363⟩,⟨(R Z2236 u99 99),(R Z6272 u116 116),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3320,(R (R Z7209 u82 82) u116 116),Z3320,Z3320⟩⟩,⟨⟨Z372,Z4964,Z372,Z372⟩,⟨(R u96 Z1605 96),Z5571,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2389 112),Z6646,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3522,(R (R (R Z7513 u82 82) u89 89) u99 99),Z3522,Z3522⟩⟩,⟨⟨Z606,(R Z5077 u29 29),Z606,Z606⟩,⟨Z1843,(R Z5710 u29 29),Z1843,Z1843⟩,⟨(R u118 Z2773 118),Z6840,(R u118 Z2773 118),(R u118 Z2773 118)⟩,⟨Z3761,Z7747,Z3761,Z3761⟩⟩,⟨⟨Z1015,Z5213,Z1015,Z1015⟩,⟨(R u112 Z2074 112),Z6029,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3047 u115 115),Z7000,(R Z3047 u115 115),(R Z3047 u115 115)⟩,(R Z4212 u29 29)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4436,Z35,Z35⟩,⟨(R (R Z1173 u19 19) u55 55),(R Z5259 u29 29),(R (R Z1173 u19 19) u55 55),(R (R Z1173 u19 19) u55 55)⟩,⟨Z2146,Z6102,Z2146,Z2146⟩,⟨Z3137,Z7046,Z3137,Z3137⟩⟩,⟨⟨(R Z272 u5 5),(R Z4849 u29 29),(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u96 Z1445 96),Z5442,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2281 112),(R (R Z6498 u89 89) u99 99),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3385,(R Z7263 u99 99),Z3385,Z3385⟩⟩,⟨⟨Z477,Z4997,Z477,Z477⟩,⟨(R u96 Z1649 96),Z5611,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2436 112),Z6730,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3613,(R Z7544 u82 82),Z3613,Z3613⟩⟩,⟨⟨(R Z718 u77 77),(R Z5116 u29 29),(R Z718 u77 77),(R Z718 u77 77)⟩,⟨Z1925,(R Z5745 u29 29),Z1925,Z1925⟩,⟨(R (R Z2864 u54 54) u55 55),Z6881,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩,⟨Z3869,(R Z7794 u99 99),Z3869,Z3869⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4596,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u96 Z1235 96),Z5301,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2180,Z6170,Z2180,Z2180⟩,⟨(R u118 Z3189 118),(R Z7126 u89 89),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z298,Z4914,Z298,Z298⟩,⟨(R u32 Z1531 32),Z5476,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2332,Z6557,Z2332,Z2332⟩,⟨Z3436,(R (R Z7311 u82 82) u99 99),Z3436,Z3436⟩⟩,⟨⟨Z519,Z5027,Z519,Z519⟩,⟨(R (R Z1736 u33 33) u50 50),Z5636,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2476 112),Z6754,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3658,(R (R Z7697 u89 89) u99 99),Z3658,Z3658⟩⟩,⟨⟨(R Z774 u77 77),(R Z5141 u29 29),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u118 Z1970 118),Z5810,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6911 u116 116),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3886⟩⟩,⟨⟨⟨Z160,Z4734,Z160,Z160⟩,⟨Z1317,(R Z5352 u29 29),Z1317,Z1317⟩,⟨Z2209,Z6222,Z2209,Z2209⟩,⟨(R u119 Z3255 119),(R Z7177 u89 89),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z334,Z4942,Z334,Z334⟩,⟨Z1572,Z5516,Z1572,Z1572⟩,⟨(R u48 Z2360 48),(R Z6597 u99 99),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3467,(R Z7362 u99 99),Z3467,Z3467⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5057,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u51 Z1785 51),Z5671,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u51 (R u49 Z2577 49) 51),(R (R Z6800 u82 82) u116 116),(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,⟨Z3706,(R (R Z7722 u89 89) u116 116),Z3706,Z3706⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5173,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u48 Z2045 48),Z5954,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u51 Z3016 51),(R (R Z6983 u89 89) u99 99),(R u51 Z3016 51),(R u51 Z3016 51)⟩,Z4120⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4771,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u83 Z1394 83),Z5398,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨(R Z2240 u99 99),(R Z6361 u82 82),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3324,(R Z7238 u89 89),Z3324,Z3324⟩⟩,⟨⟨Z379,Z4972,Z379,Z379⟩,⟨(R u32 Z1628 32),Z5588,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2403 48),(R Z6666 u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3533,(R (R Z7520 u82 82) u89 89),Z3533,Z3533⟩⟩,⟨⟨Z617,Z5082,Z617,Z617⟩,⟨(R Z1866 u99 99),(R Z5716 u29 29),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u118 Z2779 118),Z6846,(R u118 Z2779 118),(R u118 Z2779 118)⟩,⟨Z3823,Z7753,Z3823,Z3823⟩⟩,⟨⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u29 29),(R Z5224 u29 29),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u29 29),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u29 29)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6038,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3054,(R Z7006 u99 99),Z3054,Z3054⟩,Z4228⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4516 u29 29),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u119 (R u83 Z1192 83) 119),(R Z5263 u29 29),(R u119 (R u83 Z1192 83) 119),(R u119 (R u83 Z1192 83) 119)⟩,⟨Z2157,(R Z6126 u89 89),Z2157,Z2157⟩,⟨(R Z3152 u117 117),Z7052,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z282,Z4863,Z282,Z282⟩,⟨(R u96 Z1452 96),Z5449,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2295,(R (R Z6510 u89 89) u116 116),Z2295,Z2295⟩,⟨Z3395,Z7269,Z3395,Z3395⟩⟩,⟨⟨(R Z483 u9 9),(R Z5005 u29 29),(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u96 Z1653 96),Z5618,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2461 48),(R Z6737 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3617,(R Z7550 u82 82),Z3617,Z3617⟩⟩,⟨⟨Z723,Z5121,Z723,Z723⟩,⟨(R Z1950 u54 54),Z5773,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u119 (R u118 Z2870 118) 119),(R Z6890 u89 89),(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩,⟨Z3873,Z7801,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4620,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u96 Z1242 96),Z5318,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2184,Z6193,Z2184,Z2184⟩,⟨(R u118 Z3202 118),(R Z7137 u99 99),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z306,Z4919,Z306,Z306⟩,⟨(R u32 Z1535 32),Z5492,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2342,(R Z6569 u99 99),Z2342,Z2342⟩,⟨Z3445,(R Z7319 u82 82),Z3445,Z3445⟩⟩,⟨⟨Z530,Z5034,Z530,Z530⟩,⟨Z1759,Z5642,Z1759,Z1759⟩,⟨(R u112 Z2481 112),Z6761,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3670,(R (R Z7703 u89 89) u99 99),Z3670,Z3670⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z5146 u29 29),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1990,Z5826,Z1990,Z1990⟩,⟨Z2982,Z6922,Z2982,Z2982⟩,Z3988⟩⟩,⟨⟨⟨Z165,Z4744,Z165,Z165⟩,⟨Z1352,Z5357,Z1352,Z1352⟩,⟨Z2214,(R Z6238 u82 82),Z2214,Z2214⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7181,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z341,Z4953,Z341,Z341⟩,⟨(R u32 Z1581 32),(R Z5537 u29 29),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2364 48),(R Z6606 u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3495,(R Z7368 u99 99),Z3495,Z3495⟩⟩,⟨⟨Z567,Z5064,Z567,Z567⟩,⟨Z1821,Z5680,Z1821,Z1821⟩,⟨(R u51 Z2634 51),(R Z6829 u89 89),(R u51 Z2634 51),(R u51 Z2634 51)⟩,⟨Z3715,(R (R Z7735 u99 99) u116 116),Z3715,Z3715⟩⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z5182,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨(R u112 Z2058 112),(R Z5974 u82 82),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3026,(R Z6989 u89 89),Z3026,Z3026⟩,Z4156⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4777,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u83 Z1404 83),Z5411,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R u48 Z2247 48),(R (R Z6368 u82 82) u99 99),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3328,(R (R Z7242 u89 89) u116 116),Z3328,Z3328⟩⟩,⟨⟨Z391,(R Z4980 u29 29),Z391,Z391⟩,⟨(R u32 Z1634 32),Z5592,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2407 48),Z6702,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3543,(R Z7524 u82 82),Z3543,Z3543⟩⟩,⟨⟨(R (R u13 (R (R Z643 u5 5) u9 9) 13) u29 29),(R Z5091 u29 29),(R (R u13 (R (R Z643 u5 5) u9 9) 13) u29 29),(R (R u13 (R (R Z643 u5 5) u9 9) 13) u29 29)⟩,⟨Z1873,(R Z5723 u29 29),Z1873,Z1873⟩,⟨(R u118 (R Z2783 u117 117) 118),(R Z6853 u99 99),(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩,⟨Z3831,(R Z7769 u99 99),Z3831,Z3831⟩⟩,⟨⟨Z1095,Z5235,Z1095,Z1095⟩,⟨Z2110,Z6061,Z2110,Z2110⟩,⟨Z3088,(R Z7010 u116 116),Z3088,Z3088⟩,Z4264⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4548 u29 29),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u32 Z1209 32),(R Z5267 u29 29),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2164,(R Z6134 u99 99),Z2164,Z2164⟩,⟨(R Z3157 u117 117),(R (R Z7086 u82 82) u99 99),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z288,Z4905,Z288,Z288⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R Z5459 u29 29),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u13 Z2305 13),(R Z6534 u99 99),(R u13 Z2305 13),(R u13 Z2305 13)⟩,⟨Z3417,Z7275,Z3417,Z3417⟩⟩,⟨⟨(R Z506 u73 73),(R Z5011 u29 29),(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5624,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2466 48),Z6741,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3632,(R (R Z7556 u82 82) u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u13 Z737 13),(R Z5127 u29 29),(R u13 Z737 13),(R u13 Z737 13)⟩,⟨(R u118 Z1956 118),Z5796,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u113 Z2930 113),Z6899,(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3878,Z7817,Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z141,Z4668,Z141,Z141⟩,⟨(R (R (R Z1275 u9 9) u17 17) u29 29),Z5331,(R (R (R Z1275 u9 9) u17 17) u29 29),(R (R (R Z1275 u9 9) u17 17) u29 29)⟩,⟨Z2188,(R Z6198 u99 99),Z2188,Z2188⟩,⟨(R Z3233 u55 55),(R Z7143 u99 99),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z317,(R Z4926 u29 29),Z317,Z317⟩,⟨(R u96 Z1549 96),Z5498,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2346 u77 77),(R (R Z6578 u99 99) u116 116),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3451,(R Z7346 u89 89),Z3451,Z3451⟩⟩,⟨⟨(R Z534 u9 9),Z5040,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨Z1763,(R Z5653 u29 29),Z1763,Z1763⟩,⟨(R u112 Z2487 112),Z6769,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3682,(R Z7709 u89 89),Z3682,Z3682⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5155,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u119 Z2017 119),Z5842,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2988,(R (R Z6948 u82 82) u89 89),Z2988,Z2988⟩,Z4012⟩⟩,⟨⟨⟨Z181,(R Z4757 u29 29),Z181,Z181⟩,⟨(R (R Z1357 u82 82) u89 89),Z5379,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨Z2227,Z6255,Z2227,Z2227⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7205 u82 82),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z351 u67 67),Z4957,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1601 96),Z5557,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2378 112),(R Z6629 u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3514,Z7374,Z3514,Z3514⟩⟩,⟨⟨Z591,Z5070,Z591,Z591⟩,⟨Z1830,Z5692,Z1830,Z1830⟩,⟨Z2647,(R (R Z6833 u89 89) u116 116),Z2647,Z2647⟩,⟨Z3756,Z7741,Z3756,Z3756⟩⟩,⟨⟨Z1001,Z5198,Z1001,Z1001⟩,⟨(R u112 Z2067 112),Z5998,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3032,Z6993,Z3032,Z3032⟩,Z4192⟩⟩,⟨⟨⟨Z261,Z4789,Z261,Z261⟩,⟨(R u32 Z1414 32),Z5431,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2260 48),(R (R Z6380 u82 82) u116 116),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3339,Z7250,Z3339,Z3339⟩⟩,⟨⟨Z404,Z4985,Z404,Z404⟩,⟨(R u32 Z1639 32),(R Z5599 u29 29),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2411 48),(R Z6717 u82 82),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3559,(R (R Z7531 u82 82) u99 99),Z3559,Z3559⟩⟩,⟨⟨(R u13 Z677 13),Z5096,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z5733 u29 29),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u119 Z2822 119),(R Z6857 u116 116),(R u119 Z2822 119),(R u119 Z2822 119)⟩,⟨Z3854,(R Z7775 u99 99),Z3854,Z3854⟩⟩,⟨⟨(R u21 Z1101 21),Z5240,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R Z2134 u73 73),(R Z6068 u99 99),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z3101,(R Z7016 u116 116),Z3101,Z3101⟩,Z4296⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4404,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1148,Z5251,Z1148,Z1148⟩,⟨Z2143,(R Z6080 u116 116),Z2143,Z2143⟩,⟨(R (R (R Z3130 u29 29) u53 53) u57 57),(R Z7026 u116 116),(R (R (R Z3130 u29 29) u53 53) u57 57),(R (R (R Z3130 u29 29) u53 53) u57 57)⟩⟩,⟨⟨Z267,Z4831,Z267,Z267⟩,⟨(R u32 Z1432 32),Z5437,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2275 112),(R Z6400 u82 82),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3375,(R Z7258 u99 99),Z3375,Z3375⟩⟩,⟨⟨Z473,Z4992,Z473,Z473⟩,⟨(R u96 Z1646 96),(R Z5606 u29 29),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2432 112),Z6724,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3572,(R (R Z7538 u82 82) u99 99),Z3572,Z3572⟩⟩,⟨⟨Z714,Z5105,Z714,Z714⟩,⟨(R Z1922 u117 117),(R Z5742 u29 29),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),Z6867,(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩,⟨Z3864,(R (R Z7784 u99 99) u116 116),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4576,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u32 Z1221 32),Z5296,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2171,Z6158,Z2171,Z2171⟩,⟨Z3181,(R Z7121 u89 89),Z3181,Z3181⟩⟩,⟨⟨Z295,Z4911,Z295,Z295⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5472,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u13 Z2315 13),Z6543,(R u13 Z2315 13),(R u13 Z2315 13)⟩,⟨Z3432,(R Z7282 u116 116),Z3432,Z3432⟩⟩,⟨⟨Z512,Z5020,Z512,Z512⟩,⟨Z1727,Z5632,Z1727,Z1727⟩,⟨(R u112 Z2473 112),Z6748,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3651,(R (R Z7691 u89 89) u116 116),Z3651,Z3651⟩⟩,⟨⟨(R Z771 u77 77),(R Z5138 u29 29),(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u118 Z1962 118),Z5805,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2962,(R Z6908 u99 99),Z2962,Z2962⟩,⟨Z3883,Z7832,Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z152,Z4708,Z152,Z152⟩,⟨Z1309,Z5346,Z1309,Z1309⟩,⟨Z2203,Z6207,Z2203,Z2203⟩,⟨(R u119 Z3251 119),(R Z7160 u116 116),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R Z326 u5 5),Z4937,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u96 Z1560 96),Z5512,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2351 48),(R Z6592 u99 99),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3460,Z7354,Z3460,Z3460⟩⟩,⟨⟨Z557,Z5049,Z557,Z557⟩,⟨(R u51 Z1775 51),Z5665,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R (R Z6797 u82 82) u99 99),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3701,(R Z7717 u89 89),Z3701,Z3701⟩⟩,⟨⟨Z900,Z5163,Z900,Z900⟩,⟨(R u48 Z2035 48),Z5862,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2997,(R (R Z6953 u82 82) u116 116),Z2997,Z2997⟩,(R Z4080 u29 29)⟩⟩,⟨⟨⟨Z187,Z4765,Z187,Z187⟩,⟨Z1376,Z5385,Z1376,Z1376⟩,⟨(R Z2237 u99 99),Z6282,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3321,(R Z7212 u82 82),Z3321,Z3321⟩⟩,⟨⟨Z374,Z4966,Z374,Z374⟩,⟨(R u96 Z1606 96),Z5575,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2390 112),Z6650,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3524,(R (R Z7514 u82 82) u89 89),Z3524,Z3524⟩⟩,⟨⟨Z612,Z5078,Z612,Z612⟩,⟨Z1857,(R Z5711 u29 29),Z1857,Z1857⟩,⟨(R u118 Z2774 118),Z6841,(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3762,(R Z7748 u116 116),Z3762,Z3762⟩⟩,⟨⟨(R u83 Z1021 83),Z5214,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨(R u112 Z2076 112),Z6030,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3049 u115 115),(R Z7001 u99 99),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4216⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4444,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u83 Z1180 83),(R Z5260 u29 29),(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z2150,Z6106,Z2150,Z2150⟩,⟨Z3138,(R Z7047 u116 116),Z3138,Z3138⟩⟩,⟨⟨Z275,(R Z4854 u29 29),Z275,Z275⟩,⟨(R u96 Z1446 96),Z5445,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2285 112),(R (R Z6500 u89 89) u99 99),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3388,(R Z7264 u99 99),Z3388,Z3388⟩⟩,⟨⟨Z478,Z5000,Z478,Z478⟩,⟨(R u96 Z1650 96),Z5612,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2437 112),Z6731,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3614,(R Z7545 u82 82),Z3614,Z3614⟩⟩,⟨⟨(R Z719 u77 77),Z5117,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨Z1931,(R Z5746 u29 29),Z1931,Z1931⟩,⟨(R Z2865 u55 55),Z6882,(R Z2865 u55 55),(R Z2865 u55 55)⟩,⟨Z3870,(R Z7795 u99 99),Z3870,Z3870⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4600,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u96 Z1236 96),Z5312,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2181,(R Z6178 u82 82),Z2181,Z2181⟩,⟨Z3190,(R Z7128 u99 99),Z3190,Z3190⟩⟩,⟨⟨Z299,Z4915,Z299,Z299⟩,⟨(R u32 Z1532 32),Z5480,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2333,Z6558,Z2333,Z2333⟩,⟨Z3437,(R Z7312 u82 82),Z3437,Z3437⟩⟩,⟨⟨Z520,Z5028,Z520,Z520⟩,⟨(R (R Z1737 u33 33) u50 50),Z5637,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2477 112),(R Z6755 u99 99),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3665,(R (R Z7698 u89 89) u99 99),Z3665,Z3665⟩⟩,⟨⟨Z775,(R Z5143 u29 29),Z775,Z775⟩,⟨Z1972,Z5816,Z1972,Z1972⟩,⟨Z2973,Z6916,Z2973,Z2973⟩,Z3976⟩⟩,⟨⟨⟨Z161,Z4736,Z161,Z161⟩,⟨Z1327,Z5353,Z1327,Z1327⟩,⟨Z2210,Z6226,Z2210,Z2210⟩,⟨Z3260,Z7178,Z3260,Z3260⟩⟩,⟨⟨Z335,Z4945,Z335,Z335⟩,⟨(R u32 Z1578 32),Z5519,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2361 48),(R Z6598 u99 99),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3488,(R Z7363 u99 99),Z3488,Z3488⟩⟩,⟨⟨(R Z563 u67 67),Z5058,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R Z1787 u33 33),Z5673,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u51 (R u49 Z2578 49) 51),(R Z6803 u82 82),(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩,⟨Z3708,(R Z7732 u89 89),Z3708,Z3708⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5176,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u48 Z2047 48),Z5958,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u51 Z3017 51),(R Z6984 u89 89),(R u51 Z3017 51),(R u51 Z3017 51)⟩,Z4124⟩⟩,⟨⟨⟨(R Z191 u67 67),(R Z4773 u29 29),(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u83 Z1395 83),Z5402,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨(R Z2241 u99 99),(R Z6362 u82 82),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3325,(R (R Z7239 u89 89) u99 99),Z3325,Z3325⟩⟩,⟨⟨Z380,Z4973,Z380,Z380⟩,⟨(R u32 Z1630 32),Z5589,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2404 48),(R Z6668 u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3536,(R (R Z7521 u82 82) u89 89),Z3536,Z3536⟩⟩,⟨⟨(R u13 Z622 13),Z5083,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R (R Z1869 u99 99) u116 116),(R Z5718 u29 29),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R u118 Z2780 118),(R Z6848 u99 99),(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3828,(R Z7756 u116 116),Z3828,Z3828⟩⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5225,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6046 u82 82),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3075,(R Z7007 u99 99),Z3075,Z3075⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4520 u29 29),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u119 (R u83 Z1193 83) 119),(R Z5264 u29 29),(R u119 (R u83 Z1193 83) 119),(R u119 (R u83 Z1193 83) 119)⟩,⟨Z2158,Z6129,Z2158,Z2158⟩,⟨(R Z3153 u117 117),(R Z7059 u99 99),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z283,Z4867,Z283,Z283⟩,⟨(R u96 Z1456 96),(R Z5454 u29 29),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2300,(R (R Z6512 u89 89) u116 116),Z2300,Z2300⟩,⟨Z3397,Z7270,Z3397,Z3397⟩⟩,⟨⟨(R Z484 u9 9),(R Z5006 u29 29),(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u96 Z1655 96),Z5619,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2462 48),Z6738,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3618,(R Z7551 u82 82),Z3618,Z3618⟩⟩,⟨⟨Z724,Z5122,Z724,Z724⟩,⟨(R u118 Z1953 118),Z5777,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u113 Z2921 113),(R Z6892 u99 99),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3874,(R Z7805 u116 116),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4624,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u96 Z1244 96),Z5320,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2185,Z6194,Z2185,Z2185⟩,⟨Z3207,(R Z7138 u99 99),Z3207,Z3207⟩⟩,⟨⟨Z307,Z4920,Z307,Z307⟩,⟨(R u96 Z1546 96),Z5493,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2343 u77 77),(R Z6570 u99 99),(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3446,(R Z7343 u89 89),Z3446,Z3446⟩⟩,⟨⟨Z531,Z5035,Z531,Z531⟩,⟨Z1760,Z5645,Z1760,Z1760⟩,⟨(R u112 Z2483 112),Z6763,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3672,(R (R Z7704 u89 89) u99 99),Z3672,Z3672⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z5147 u29 29),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1998 u55 55),Z5837,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨Z2984,(R Z6923 u99 99),Z2984,Z2984⟩,Z3992⟩⟩,⟨⟨⟨Z178,Z4751,Z178,Z178⟩,⟨(R (R Z1354 u82 82) u89 89),(R Z5363 u29 29),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2218,(R Z6250 u89 89),Z2218,Z2218⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7186,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z347 u67 67),Z4954,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1582 32),(R Z5540 u29 29),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2375 112),Z6618,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3496,(R Z7369 u99 99),Z3496,Z3496⟩⟩,⟨⟨Z587,Z5065,Z587,Z587⟩,⟨Z1822,Z5685,Z1822,Z1822⟩,⟨(R u51 Z2636 51),(R (R Z6830 u89 89) u99 99),(R u51 Z2636 51),(R u51 Z2636 51)⟩,⟨Z3716,(R Z7738 u99 99),Z3716,Z3716⟩⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5186,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨(R u112 Z2061 112),(R Z5986 u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3028,(R Z6990 u89 89),Z3028,Z3028⟩,Z4160⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4778,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u83 Z1406 83),Z5418,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨(R u48 Z2249 48),(R Z6370 u82 82),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3333,(R Z7246 u89 89),Z3333,Z3333⟩⟩,⟨⟨Z392,Z4981,Z392,Z392⟩,⟨(R u32 Z1636 32),Z5596,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2408 48),Z6713,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3553,(R (R Z7525 u82 82) u116 116),Z3553,Z3553⟩⟩,⟨⟨(R (R u13 (R (R Z644 u5 5) u9 9) 13) u29 29),Z5092,(R (R u13 (R (R Z644 u5 5) u9 9) 13) u29 29),(R (R u13 (R (R Z644 u5 5) u9 9) 13) u29 29)⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z5724 u29 29),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R Z6854 u99 99),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,⟨Z3832,(R (R Z7770 u99 99) u116 116),Z3832,Z3832⟩⟩,⟨⟨(R u21 Z1096 21),(R Z5236 u29 29),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z2130,Z6062,Z2130,Z2130⟩,⟨Z3094,Z7013,Z3094,Z3094⟩,(R Z4272 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4556,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u32 Z1212 32),Z5271,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2166,(R Z6135 u99 99),Z2166,Z2166⟩,⟨Z3158,(R (R Z7089 u82 82) u116 116),Z3158,Z3158⟩⟩,⟨⟨Z290,Z4906,Z290,Z290⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z5462 u29 29),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2306,(R Z6535 u99 99),Z2306,Z2306⟩,⟨Z3418,Z7276,Z3418,Z3418⟩⟩,⟨⟨(R Z507 u73 73),Z5014,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5625,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2467 48),(R Z6742 u116 116),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3635,(R Z7566 u82 82),Z3635,Z3635⟩⟩,⟨⟨(R u13 Z738 13),Z5128,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨Z1957,Z5797,Z1957,Z1957⟩,⟨(R u113 Z2933 113),Z6900,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3879,(R Z7820 u116 116),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z146,Z4672,Z146,Z146⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5340,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2189,(R Z6199 u99 99),Z2189,Z2189⟩,⟨Z3234,(R Z7144 u99 99),Z3234,Z3234⟩⟩,⟨⟨Z318,Z4927,Z318,Z318⟩,⟨(R u96 Z1556 96),Z5501,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2347 u77 77),(R (R Z6580 u99 99) u116 116),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3452,(R (R Z7347 u89 89) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R Z536 u9 9),Z5041,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1770,(R Z5654 u29 29),Z1770,Z1770⟩,⟨(R u113 Z2508 113),(R Z6770 u99 99),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3684,(R Z7710 u89 89),Z3684,Z3684⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5156,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u119 Z2019 119),Z5845,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2989,(R Z6949 u82 82),Z2989,Z2989⟩,Z4024⟩⟩,⟨⟨⟨Z182,Z4758,Z182,Z182⟩,⟨(R (R Z1358 u82 82) u89 89),Z5381,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨Z2228,(R Z6258 u99 99),Z2228,Z2228⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7206 u82 82) u99 99),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z352 u67 67),Z4959,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1602 96),Z5566,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2385 112),(R Z6630 u116 116),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3515,Z7376,Z3515,Z3515⟩⟩,⟨⟨Z593,Z5072,Z593,Z593⟩,⟨Z1831,Z5696,Z1831,Z1831⟩,⟨Z2648,(R Z6836 u89 89),Z2648,Z2648⟩,⟨Z3758,(R Z7742 u116 116),Z3758,Z3758⟩⟩,⟨⟨Z1002,Z5208,Z1002,Z1002⟩,⟨(R u112 Z2070 112),(R Z6006 u116 116),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3035,Z6994,Z3035,Z3035⟩,Z4196⟩⟩,⟨⟨⟨Z262,(R Z4802 u29 29),Z262,Z262⟩,⟨(R u32 Z1419 32),(R Z5432 u29 29),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2261 48),(R Z6390 u82 82),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3340,(R Z7251 u116 116),Z3340,Z3340⟩⟩,⟨⟨Z405,Z4986,Z405,Z405⟩,⟨(R u32 Z1642 32),(R Z5600 u29 29),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2428 112),(R Z6720 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3560,(R (R Z7532 u82 82) u99 99),Z3560,Z3560⟩⟩,⟨⟨(R u13 Z678 13),Z5097,(R u13 Z678 13),(R u13 Z678 13)⟩,⟨Z1899,(R Z5736 u29 29),Z1899,Z1899⟩,⟨(R u119 Z2823 119),Z6860,(R u119 Z2823 119),(R u119 Z2823 119)⟩,⟨Z3859,(R (R Z7776 u99 99) u116 116),Z3859,Z3859⟩⟩,⟨⟨(R Z1121 u54 54),Z5241,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R Z2135 u73 73),Z6070,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R Z3103 u116 116),Z7020,(R Z3103 u116 116),(R Z3103 u116 116)⟩,(R Z4328 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),(R Z4428 u29 29),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 Z1151 21),Z5256,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2144,Z6090,Z2144,Z2144⟩,⟨(R (R (R Z3131 u29 29) u53 53) u57 57),(R Z7039 u82 82),(R (R (R Z3131 u29 29) u53 53) u57 57),(R (R (R Z3131 u29 29) u53 53) u57 57)⟩⟩,⟨⟨(R Z268 u5 5),Z4833,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u96 Z1440 96),Z5438,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2279 112),(R Z6494 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3376,(R (R Z7259 u99 99) u116 116),Z3376,Z3376⟩⟩,⟨⟨Z475,Z4994,Z475,Z475⟩,⟨(R u96 Z1647 96),(R Z5607 u29 29),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2433 112),Z6728,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3575,(R Z7539 u82 82),Z3575,Z3575⟩⟩,⟨⟨Z715,Z5113,Z715,Z715⟩,⟨(R Z1923 u117 117),(R Z5743 u29 29),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u119 (R Z2838 u115 115) 119),Z6868,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩,⟨Z3866,(R (R Z7785 u99 99) u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4584,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u96 Z1229 96),Z5297,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2172,Z6162,Z2172,Z2172⟩,⟨(R Z3182 u54 54),(R (R Z7122 u89 89) u116 116),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z296,Z4912,Z296,Z296⟩,⟨Z1519,Z5474,Z1519,Z1519⟩,⟨Z2326,(R Z6546 u116 116),Z2326,Z2326⟩,⟨Z3433,(R (R Z7309 u82 82) u89 89),Z3433,Z3433⟩⟩,⟨⟨Z517,Z5022,Z517,Z517⟩,⟨Z1730,Z5633,Z1730,Z1730⟩,⟨(R u112 Z2474 112),(R Z6750 u82 82),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3654,(R Z7694 u89 89),Z3654,Z3654⟩⟩,⟨⟨(R Z772 u77 77),(R Z5139 u29 29),(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u118 Z1966 118),Z5806,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2965,Z6909,Z2965,Z2965⟩,⟨Z3884,(R Z7842 u116 116),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z158,Z4732,Z158,Z158⟩,⟨Z1315,Z5347,Z1315,Z1315⟩,⟨Z2204,(R Z6210 u116 116),Z2204,Z2204⟩,⟨(R u119 Z3252 119),(R Z7161 u116 116),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z328,Z4939,Z328,Z328⟩,⟨(R u96 Z1561 96),Z5514,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2352 48),(R Z6594 u99 99),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3462,(R Z7356 u116 116),Z3462,Z3462⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5050,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u51 Z1782 51),Z5667,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z6798 u82 82),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨Z3703,(R (R Z7720 u89 89) u116 116),Z3703,Z3703⟩⟩,⟨⟨(R Z904 u17 17),Z5164,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u48 Z2039 48),Z5868,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2999,(R Z6957 u82 82),Z2999,Z2999⟩,Z4084⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4768,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R Z1381 u19 19),Z5389,(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨Z2238,Z6286,Z2238,Z2238⟩,⟨Z3322,(R Z7213 u82 82),Z3322,Z3322⟩⟩,⟨⟨Z377,Z4969,Z377,Z377⟩,⟨(R u96 Z1608 96),Z5579,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2401,(R Z6662 u116 116),Z2401,Z2401⟩,⟨Z3525,(R (R Z7515 u82 82) u89 89),Z3525,Z3525⟩⟩,⟨⟨Z614,Z5079,Z614,Z614⟩,⟨Z1859,(R Z5712 u29 29),Z1859,Z1859⟩,⟨(R u118 Z2775 118),(R Z6842 u116 116),(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3763,Z7751,Z3763,Z3763⟩⟩,⟨⟨(R u83 Z1023 83),Z5215,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z2083,Z6034,Z2083,Z2083⟩,⟨(R Z3051 u115 115),(R Z7002 u99 99),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4220⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4452,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u119 (R u83 Z1181 83) 119),(R Z5261 u29 29),(R u119 (R u83 Z1181 83) 119),(R u119 (R u83 Z1181 83) 119)⟩,⟨Z2153,(R Z6113 u82 82),Z2153,Z2153⟩,⟨Z3141,Z7050,Z3141,Z3141⟩⟩,⟨⟨Z277,Z4861,Z277,Z277⟩,⟨(R u96 Z1450 96),Z5447,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2286 112),(R Z6501 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3392,Z7265,Z3392,Z3392⟩⟩,⟨⟨(R Z480 u9 9),(R Z5002 u29 29),(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u96 Z1651 96),Z5615,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2458 48),Z6732,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3615,(R (R Z7546 u82 82) u116 116),Z3615,Z3615⟩⟩,⟨⟨(R Z720 u77 77),Z5118,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨Z1937,(R Z5747 u29 29),Z1937,Z1937⟩,⟨(R Z2866 u54 54),Z6884,(R Z2866 u54 54),(R Z2866 u54 54)⟩,⟨Z3871,(R Z7796 u99 99),Z3871,Z3871⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4604,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u96 Z1238 96),Z5314,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2182,(R Z6180 u82 82),Z2182,Z2182⟩,⟨(R u118 Z3193 118),(R Z7131 u116 116),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z300,Z4916,Z300,Z300⟩,⟨(R u32 Z1533 32),Z5488,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2335,Z6561,Z2335,Z2335⟩,⟨Z3439,(R (R Z7314 u82 82) u116 116),Z3439,Z3439⟩⟩,⟨⟨Z522,Z5029,Z522,Z522⟩,⟨Z1749,Z5638,Z1749,Z1749⟩,⟨(R u112 Z2478 112),Z6756,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3666,(R (R (R Z7699 u89 89) u99 99) u116 116),Z3666,Z3666⟩⟩,⟨⟨Z777,(R Z5144 u29 29),Z777,Z777⟩,⟨Z1977,Z5817,Z1977,Z1977⟩,⟨Z2975,(R Z6918 u82 82),Z2975,Z2975⟩,Z3980⟩⟩,⟨⟨⟨Z163,(R Z4740 u29 29),Z163,Z163⟩,⟨Z1330,Z5354,Z1330,Z1330⟩,⟨Z2211,Z6230,Z2211,Z2211⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7179 u99 99),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z336,Z4946,Z336,Z336⟩,⟨(R u32 Z1579 32),Z5520,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2362 48),(R Z6599 u99 99),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3491,(R (R Z7364 u99 99) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R Z5062 u29 29),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨Z1818,Z5675,Z1818,Z1818⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z6804 u82 82),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,⟨Z3710,(R Z7733 u99 99),Z3710,Z3710⟩⟩,⟨⟨(R u83 Z967 83),Z5177,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R u48 Z2048 48),Z5962,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3018,(R Z6985 u89 89),Z3018,Z3018⟩,(R Z4148 u29 29)⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4774,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1396,Z5403,Z1396,Z1396⟩,⟨Z2242,(R (R Z6365 u82 82) u99 99),Z2242,Z2242⟩,⟨Z3326,(R Z7240 u89 89),Z3326,Z3326⟩⟩,⟨⟨Z385,Z4977,Z385,Z385⟩,⟨(R u32 Z1632 32),Z5590,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2405 48),(R Z6672 u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3540,(R (R Z7522 u82 82) u99 99),Z3540,Z3540⟩⟩,⟨⟨(R (R u13 (R (R Z639 u5 5) u9 9) 13) u29 29),Z5089,(R (R u13 (R (R Z639 u5 5) u9 9) 13) u29 29),(R (R u13 (R (R Z639 u5 5) u9 9) 13) u29 29)⟩,⟨(R Z1870 u116 116),(R Z5719 u29 29),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u118 (R Z2781 u117 117) 118),(R Z6849 u99 99),(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩,⟨Z3829,(R Z7757 u116 116),Z3829,Z3829⟩⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u29 29) u53 53),Z5228,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u29 29) u53 53),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u29 29) u53 53)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6048 u82 82),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3077,(R Z7008 u99 99),Z3077,Z3077⟩,Z4236⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4532 u29 29),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 Z1203 32),(R Z5265 u29 29),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2159,Z6130,Z2159,Z2159⟩,⟨(R Z3155 u117 117),(R Z7062 u116 116),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z286,Z4883,Z286,Z286⟩,⟨(R u96 Z1457 96),(R Z5455 u29 29),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u13 Z2302 13),(R Z6525 u89 89),(R u13 Z2302 13),(R u13 Z2302 13)⟩,⟨Z3399,Z7271,Z3399,Z3399⟩⟩,⟨⟨Z497,(R Z5007 u29 29),Z497,Z497⟩,⟨(R u96 Z1656 96),Z5620,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2464 48),(R Z6739 u99 99),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3619,(R (R Z7554 u82 82) u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u13 Z735 13),Z5125,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨Z1954,Z5782,Z1954,Z1954⟩,⟨(R u113 Z2924 113),(R Z6895 u116 116),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3875,(R Z7806 u116 116),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4652,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u96 Z1245 96),Z5321,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2186,Z6195,Z2186,Z2186⟩,⟨Z3211,(R (R Z7139 u99 99) u116 116),Z3211,Z3211⟩⟩,⟨⟨Z308,Z4922,Z308,Z308⟩,⟨(R u96 Z1547 96),Z5494,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2344 u77 77),(R Z6573 u99 99),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3447,(R (R Z7344 u89 89) u99 99),Z3447,Z3447⟩⟩,⟨⟨Z532,Z5036,Z532,Z532⟩,⟨Z1761,Z5646,Z1761,Z1761⟩,⟨(R u112 Z2484 112),(R Z6765 u82 82),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3675,(R Z7705 u89 89),Z3675,Z3675⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5150,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z2002 u55 55),Z5838,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2985,Z6924,Z2985,Z2985⟩,Z4000⟩⟩,⟨⟨⟨Z179,Z4752,Z179,Z179⟩,⟨(R (R Z1355 u82 82) u89 89),(R Z5368 u29 29),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2219,Z6253,Z2219,Z2219⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7187,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z348 u67 67),(R Z4955 u29 29),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1599 96),Z5544,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2376 112),Z6622,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3508,Z7370,Z3508,Z3508⟩⟩,⟨⟨Z588,Z5067,Z588,Z588⟩,⟨Z1824,Z5687,Z1824,Z1824⟩,⟨(R u51 Z2638 51),(R Z6831 u89 89),(R u51 Z2638 51),(R u51 Z2638 51)⟩,⟨Z3719,(R Z7739 u99 99),Z3719,Z3719⟩⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5192,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨(R u112 Z2064 112),Z5990,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3029,(R Z6991 u89 89),Z3029,Z3029⟩,Z4164⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z4779,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R Z1409 u89 89),Z5423,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u48 Z2253 48),(R Z6373 u82 82),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3335,(R Z7247 u89 89),Z3335,Z3335⟩⟩,⟨⟨Z401,Z4982,Z401,Z401⟩,⟨(R u32 Z1637 32),Z5597,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2409 48),Z6714,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3555,(R Z7528 u82 82),Z3555,Z3555⟩⟩,⟨⟨Z671,Z5093,Z671,Z671⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z5727 u29 29),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u118 (R Z2785 u117 117) 118),(R Z6855 u99 99),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩,⟨Z3842,(R Z7773 u99 99),Z3842,Z3842⟩⟩,⟨⟨(R u21 Z1098 21),Z5237,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R Z2131 u73 73),(R Z6065 u99 99),(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R Z3099 u116 116),Z7014,(R Z3099 u116 116),(R Z3099 u116 116)⟩,Z4280⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4560,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u32 Z1215 32),Z5278,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2167,Z6142,Z2167,Z2167⟩,⟨Z3164,(R Z7118 u89 89),Z3164,Z3164⟩⟩,⟨⟨Z292,Z4908,Z292,Z292⟩,⟨(R (R Z1515 u77 77) u89 89),(R Z5463 u29 29),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2312,(R Z6536 u99 99),Z2312,Z2312⟩,⟨Z3420,Z7277,Z3420,Z3420⟩⟩,⟨⟨(R Z508 u73 73),Z5015,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5626,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2469 48),Z6745,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3637,(R (R Z7688 u89 89) u99 99),Z3637,Z3637⟩⟩,⟨⟨(R u13 Z739 13),Z5129,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R u118 Z1958 118),Z5800,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u113 Z2936 113),(R Z6903 u82 82),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3880,(R Z7821 u116 116),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z147,Z4688,Z147,Z147⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57),Z5342,(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57),(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57)⟩,⟨Z2193,Z6202,Z2193,Z2193⟩,⟨(R Z3235 u55 55),(R Z7146 u116 116),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z319,Z4930,Z319,Z319⟩,⟨(R u96 Z1557 96),Z5508,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2348,(R Z6589 u99 99),Z2348,Z2348⟩,⟨Z3454,(R Z7350 u89 89),Z3454,Z3454⟩⟩,⟨⟨(R Z538 u9 9),Z5042,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u51 Z1771 51),(R Z5656 u29 29),(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u113 Z2509 113),Z6778,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3688,(R Z7711 u89 89),Z3688,Z3688⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5158,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u119 Z2023 119),Z5846,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2991,(R (R Z6950 u82 82) u99 99),Z2991,Z2991⟩,Z4028⟩⟩,⟨⟨⟨Z184,Z4760,Z184,Z184⟩,⟨(R Z1359 u82 82),Z5382,(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨Z2231,Z6262,Z2231,Z2231⟩,⟨Z3317,(R Z7207 u82 82),Z3317,Z3317⟩⟩,⟨⟨Z354,Z4960,Z354,Z354⟩,⟨(R u96 Z1603 96),Z5567,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2386 112),Z6641,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3517,Z7382,Z3517,Z3517⟩⟩,⟨⟨Z594,Z5073,Z594,Z594⟩,⟨Z1834,Z5700,Z1834,Z1834⟩,⟨(R u118 Z2771 118),(R Z6837 u89 89),(R u118 Z2771 118),(R u118 Z2771 118)⟩,⟨Z3759,Z7745,Z3759,Z3759⟩⟩,⟨⟨Z1005,(R Z5211 u29 29),Z1005,Z1005⟩,⟨(R u112 Z2071 112),Z6018,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3044,(R Z6995 u116 116),Z3044,Z3044⟩,Z4200⟩⟩,⟨⟨⟨Z263,Z4807,Z263,Z263⟩,⟨(R u32 Z1424 32),Z5433,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2269 112),(R Z6393 u82 82),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3351,Z7254,Z3351,Z3351⟩⟩,⟨⟨Z459,Z4989,Z459,Z459⟩,⟨(R u96 Z1643 96),(R Z5601 u29 29),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2429 112),Z6721,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3561,(R (R (R Z7533 u82 82) u99 99) u116 116),Z3561,Z3561⟩⟩,⟨⟨(R u13 Z679 13),Z5101,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨Z1906,(R Z5737 u29 29),Z1906,Z1906⟩,⟨(R u119 Z2833 119),Z6861,(R u119 Z2833 119),(R u119 Z2833 119)⟩,⟨Z3860,(R Z7779 u99 99),Z3860,Z3860⟩⟩,⟨⟨(R u118 Z1137 118),Z5246,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2136,Z6074,Z2136,Z2136⟩,⟨(R Z3104 u116 116),Z7021,(R Z3104 u116 116),(R Z3104 u116 116)⟩,Z4336⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24766 ok24766)
