import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s26488 : Store4 := (node (node (node (node (node (node (lf 1597579) (lf 981868290106933272) (lf 1597579) (lf 1597579)) (node (lf 3288702993) (lf 9076473698983914684424) (lf 3288702993) (lf 3288702993)) (node (lf 1728595) (lf 1044942872669356058) (lf 1728595) (lf 1728595)) (lf 136905775554793)) (node (node (lf 927828394321764490) (lf 7600896314765679738910) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16711622839) (lf 9076437672385918910476) (lf 16711622839) (lf 16711622839)) (node (lf 5973401673) (lf 9076897052742051069988) (lf 5973401673) (lf 5973401673)) (lf 3522841)) (node (node (lf 12684861581) (lf 882780298318979080) (lf 12684861581) (lf 12684861581)) (node (lf 96718788214909369626001440) (lf 9224479999337111142412) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070879) (lf 9224480031222948347974) (lf 14967070879) (lf 14967070879)) (lf 3416479)) (node (node (lf 97318121824393) (lf 882795695575695396) (lf 97318121824393) (lf 97318121824393)) (node (lf 7969930299079227113608) (lf 738672804676976662) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 8456626254) (lf 6346364587667236257808))) (node (node (node (lf 92919001391241) (lf 6862963500321660567580) (lf 92919001391241) (lf 92919001391241)) (node (lf 133053390700724) (lf 8560027915313891016712) (lf 133053390700724) (lf 133053390700724)) (node (lf 64327135158341) (lf 1108000964973576218) (lf 64327135158341) (lf 64327135158341)) (lf 1135045111048782010)) (node (node (lf 114908697043081) (lf 1134993975972691998) (lf 114908697043081) (lf 114908697043081)) (node (lf 16845889723) (lf 1107962482066145292) (lf 16845889723) (lf 16845889723)) (node (lf 1794139) (lf 9076689888258703278118) (lf 1794139) (lf 1794139)) (lf 3359023)) (node (node (lf 999903581619609750) (lf 891789696731193356) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 46734412161093) (lf 1062927584632979470) (lf 46734412161093) (lf 46734412161093)) (lf 106390194915959185433296928) (lf 878300893047848976)) (node (node (lf 8560118009301034107016) (lf 891803990382395425) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 100344827939109294114897932) (lf 8781388851895389683734) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 130857454665904) (lf 8043483056850111528976))) (node (node (node (lf 95117487743115) (lf 837755301054070812) (lf 95117487743115) (lf 95117487743115)) (node (lf 2007221) (lf 8560172030501967134728) (lf 2007221) (lf 2007221)) (node (lf 1761367) (lf 8560036937906308562980) (lf 1761367) (lf 1761367)) (lf 139105067180221)) (node (node (lf 47830836387863) (lf 9298140893534214635566) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685058205) (lf 9002758782482003574796) (lf 12685058205) (lf 12685058205)) (node (lf 137453719216338) (lf 9224443984833743274022) (lf 137453719216338) (lf 137453719216338)) (lf 3506497)) (node (node (lf 3557138469) (lf 1044913185855119374) (lf 3557138469) (lf 3557138469)) (node (lf 5772001351) (lf 8707610878401625505806) (lf 5772001351) (lf 5772001351)) (lf 1908841) (lf 927848736091652124)) (node (node (lf 130303739076749) (lf 5239505895649074839560) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449862223) (lf 9224254824853300346902) (lf 7449862223) (lf 7449862223)) (lf 68177774944308) (lf 7527046280379342618640))) (node (node (node (lf 43433863553039) (lf 7527046288075924013086) (lf 43433863553039) (lf 43433863553039)) (node (lf 16577454263) (lf 9076743914961557405704) (lf 16577454263) (lf 16577454263)) (node (lf 135804653068499) (lf 8707755005684329529380) (lf 135804653068499) (lf 135804653068499)) (lf 1056889)) (node (node (lf 1253401) (lf 1135009369135480890) (lf 1253401) (lf 1253401)) (node (lf 12819325103) (lf 9076689873965052117004) (lf 12819325103) (lf 12819325103)) (node (lf 14832804045) (lf 9076861041537218084932) (lf 14832804045) (lf 14832804045)) (lf 3539285)) (node (node (lf 1384489) (lf 108856349040666) (lf 1384489) (lf 1384489)) (node (lf 114912455614661) (lf 9076689875064563744782) (lf 114912455614661) (lf 114912455614661)) (lf 68726792233005) (lf 927848737836482614)) (node (node (lf 131403519221927) (lf 7305550239107557474312) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436465229) (lf 1062939679260966938) (lf 5436465229) (lf 5436465229)) (lf 69277286588502) (lf 7600761203478323494936)))) (node (node (node (node (lf 565257) (lf 6420178592157042720796) (lf 565257) (lf 565257)) (node (lf 11879702673) (lf 891787497707880456) (lf 11879702673) (lf 11879702673)) (node (lf 6040485971) (lf 1107993268392067098) (lf 6040485971) (lf 6040485971)) (lf 1121530463204868280)) (node (node (lf 26939175854089) (lf 9297996769550045495326) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416524441) (lf 7231799293808627335180) (lf 12416524441) (lf 12416524441)) (node (lf 5973286937) (lf 7748515307749944885286) (lf 5973286937) (lf 5973286937)) (lf 3473693)) (node (node (lf 1302559) (lf 1107974028146950152) (lf 1302559) (lf 1302559)) (node (lf 1564833) (lf 7305586271203111387150) (lf 1564833) (lf 1564833)) (node (lf 1004422578034032798) (lf 9224416987425234813010) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3359103)) (node (node (lf 128104447402121) (lf 945846087204503585) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443753096) (lf 945838390623027222) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16040943823) (lf 7526956208386795044880))) (node (node (node (lf 92369178460297) (lf 6862972507520915324956) (lf 92369178460297) (lf 92369178460297)) (node (lf 1482805) (lf 9224110701968642834440) (lf 1482805) (lf 1482805)) (node (lf 119311307530437) (lf 1108013059601661978) (lf 119311307530437) (lf 119311307530437)) (lf 2072701)) (node (node (lf 7674638256168252833928) (lf 9150566937645734903848) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4094124061) (lf 7305649320498383061004) (lf 4094124061) (lf 4094124061)) (node (lf 67626206978075) (lf 8781596026274342125606) (lf 67626206978075) (lf 67626206978075)) (lf 3391797)) (node (node (lf 270367) (lf 1098966829160628236) (lf 270367) (lf 270367)) (node (lf 46184589230149) (lf 7231862345302922264590) (lf 46184589230149) (lf 46184589230149)) (lf 1826977) (lf 878287699444989976)) (node (node (lf 475182) (lf 1098969576328445985) (lf 475182) (lf 475182)) (node (lf 121509793800333) (lf 7305658333195195957270) (lf 121509793800333) (lf 121509793800333)) (lf 16443662547) (lf 6420178585559972954128))) (node (node (node (lf 112711552835723) (lf 8043735265026314502172) (lf 112711552835723) (lf 112711552835723)) (node (lf 1499191) (lf 9224254817156718952456) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 9076545771971115532324) (lf 48934106488855) (lf 48934106488855)) (lf 1139548160517701820)) (node (node (lf 47282624069655) (lf 8043618185729653817398) (lf 47282624069655) (lf 47282624069655)) (node (lf 16980091037) (lf 7748515293456293724172) (lf 16980091037) (lf 16980091037)) (node (lf 8389369947) (lf 8560181070686570725444) (lf 8389369947) (lf 8389369947)) (lf 3457353)) (node (node (lf 11544101029) (lf 88520752578582) (lf 11544101029) (lf 11544101029)) (node (lf 117661167575234) (lf 7305793436785970806798) (lf 117661167575234) (lf 117661167575234)) (lf 7047020584) (lf 878296495940796446)) (node (node (lf 1062952877965025420) (lf 7231754255613330292744) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 131405666967751) (lf 9002902903167637831702) (lf 131405666967751) (lf 131405666967751)) (lf 136905641074869) (lf 6715398548333900709904))) (node (node (node (lf 42884040622095) (lf 6715398556030482104350) (lf 42884040622095) (lf 42884040622095)) (node (lf 105015642742935) (lf 9224416946743304585224) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116164759) (lf 9224263839749136498724) (lf 135804116164759) (lf 135804116164759)) (lf 3514795)) (node (node (lf 10268893321) (lf 1117012562812010586) (lf 10268893321) (lf 10268893321)) (node (lf 12819226783) (lf 8781596011980690964492) (lf 12819226783) (lf 12819226783)) (node (lf 14832738461) (lf 8560235114981610897478) (lf 14832738461) (lf 14832738461)) (lf 3473761)) (node (node (lf 31338833174537) (lf 129753177489434) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107132035271) (lf 8781596013080202592270) (lf 128107132035271) (lf 128107132035271)) (lf 68177036410924) (lf 963880284506996808)) (node (node (lf 131403384938639) (lf 9002650693891923230728) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436448785) (lf 1125990074983677978) (lf 5436448785) (lf 5436448785)) (lf 136905775538391) (lf 6420178589958019465240)))) (node (node (node (node (lf 1170973288927690760) (lf 7600770212876601507868) (lf 1170973288927690760) (lf 1170973288927690760)) (node (lf 1450157) (lf 1071931485487054856) (lf 1450157) (lf 1450157)) (node (lf 981902380739748034) (lf 1062958370958917658) (lf 981902380739748034) (lf 981902380739748034)) (lf 68727731871803)) (node (node (lf 82209907429036952849072136) (lf 7896134291938117009438) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094124059) (lf 9076473701182937939980) (lf 4094124059) (lf 4094124059)) (node (lf 16711885015) (lf 9002893904764476096550) (lf 16711885015) (lf 16711885015)) (lf 3440927)) (node (node (lf 52228882915343) (lf 725162012774154252) (lf 52228882915343) (lf 52228882915343)) (node (lf 1515697) (lf 9076473702282449567758) (lf 1515697) (lf 1515697)) (node (lf 778273) (lf 9224444009022999085138) (lf 778273) (lf 778273)) (lf 3473791)) (node (node (lf 128105521160357) (lf 1062939680670842916) (lf 128105521160357) (lf 128105521160357)) (node (lf 737358) (lf 1098960780235325462) (lf 737358) (lf 737358)) (lf 16040960233) (lf 6346382602065745772560))) (node (node (node (lf 900812294652559497) (lf 6863008536317934354460) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12416622757) (lf 8560036922513145774088) (lf 12416622757) (lf 12416622757)) (node (lf 14832804051) (lf 1108015258624950298) (lf 14832804051) (lf 14832804051)) (lf 68727329366109)) (node (node (lf 14295670941) (lf 8043699245025388494892) (lf 14295670941) (lf 14295670941)) (node (lf 4094009373) (lf 8781388846397831544844) (lf 4094009373) (lf 4094009373)) (node (lf 6107586587) (lf 8781695105466144456742) (lf 6107586587) (lf 6107586587)) (lf 3424567)) (node (node (lf 1319071) (lf 738668406630522894) (lf 1319071) (lf 1319071)) (node (lf 116561655931074) (lf 8707601871202370748430) (lf 116561655931074) (lf 116561655931074)) (lf 1777873) (lf 878304192119652376)) (node (node (lf 7315234853) (lf 1062957271447273505) (lf 7315234853) (lf 7315234853)) (node (lf 1062970472298815628) (lf 8781397859094644441110) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 2023667) (lf 7526983229984559317008))) (node (node (node (lf 112711552966797) (lf 981870489130188828) (lf 112711552966797) (lf 112711552966797)) (node (lf 11437512784544570728486) (lf 8781541966586139164680) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 65426781003799) (lf 8560172045895129923620) (lf 65426781003799) (lf 65426781003799)) (lf 69827243663423)) (node (node (lf 118208171548823) (lf 8043708259921224646714) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228341791) (lf 9002893890470824935436) (lf 4228341791) (lf 4228341791)) (node (lf 6241820701) (lf 9076689904751377694788) (lf 6241820701) (lf 6241820701)) (lf 3359055)) (node (node (lf 3087335463) (lf 882787998994300950) (lf 3087335463) (lf 3087335463)) (node (lf 57729259987013) (lf 8781532962685419290638) (lf 57729259987013) (lf 57729259987013)) (lf 15638012073) (lf 918841536971112478)) (node (node (lf 4228243495) (lf 8707493781512778776584) (lf 4228243495) (lf 4228243495)) (node (lf 131405532684431) (lf 8707809041183276679190) (lf 131405532684431) (lf 131405532684431)) (lf 1117027414004367540) (lf 837748703984304144))) (node (node (node (lf 113809185431691) (lf 8043564129339985739806) (lf 113809185431691) (lf 113809185431691)) (node (lf 3825655861) (lf 9076897037348888281096) (lf 3825655861) (lf 3825655861)) (node (lf 135804116066455) (lf 9002956954059747770404) (lf 135804116066455) (lf 135804116066455)) (lf 3440913)) (node (node (lf 50029859676187) (lf 10805583898) (lf 50029859676187) (lf 50029859676187)) (node (lf 516129) (lf 8707908114877520871436) (lf 516129) (lf 516129)) (node (lf 8523604059) (lf 9076743949046417866822) (lf 8523604059) (lf 8523604059)) (lf 3482023)) (node (node (lf 57727112224777) (lf 134151224066074) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035269) (lf 8707908115977032499214) (lf 128107132035269) (lf 128107132035269)) (lf 130307900154029) (lf 113262784921678)) (node (node (lf 1071953480082833550) (lf 6051207670890045292552) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1712335) (lf 1044926379994693658) (lf 1712335) (lf 1712335)) (lf 136356019716278) (lf 7600770210677578252312)))) (node (node (node (node (lf 2751668233) (lf 9297870667660967264284) (lf 2751668233) (lf 2751668233)) (node (lf 12550856885) (lf 6125057697579801018376) (lf 12550856885) (lf 12550856885)) (node (lf 1744981) (lf 1044950569250865178) (lf 1744981) (lf 1744981)) (lf 139105067163835)) (node (node (lf 114908697059469) (lf 8043744273325080887326) (lf 114908697059469) (lf 114908697059469)) (node (lf 8254906427) (lf 891789696731136012) (lf 8254906427) (lf 8254906427)) (node (lf 14564368537) (lf 8560181054193896308774) (lf 14564368537) (lf 14564368537)) (lf 3424553)) (node (node (lf 122606218043535) (lf 738667313360044044) (lf 122606218043535) (lf 122606218043535)) (node (lf 1614019) (lf 882783596853805070) (lf 1614019) (lf 1614019)) (lf 1056857) (lf 878287698908119056)) (node (node (lf 8560118009301034123428) (lf 1098968476816801825) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5167947789) (lf 7231862349700968775702) (lf 5167947789) (lf 5167947789)) (lf 16040927409) (lf 7526974222785304559632))) (node (node (node (lf 24740957921293) (lf 7600896313666168111132) (lf 24740957921293) (lf 24740957921293)) (node (lf 1548469) (lf 9076545756577952743432) (lf 1548469) (lf 1548469)) (node (lf 14564368581) (lf 1126035154961088538) (lf 14564368581) (lf 14564368581)) (lf 114852675792889672658288700)) (node (node (lf 14228553884) (lf 8043618181331607306286) (lf 14228553884) (lf 14228553884)) (node (lf 12685107373) (lf 7305658327697637818380) (lf 12685107373) (lf 12685107373)) (node (lf 138003676356819) (lf 9003074048749571244070) (lf 138003676356819) (lf 138003676356819)) (lf 3375425)) (node (node (lf 1351717) (lf 882783600947789838) (lf 1351717) (lf 1351717)) (node (lf 47284235075655) (lf 9224110705267177717774) (lf 47284235075655) (lf 47284235075655)) (lf 1990891) (lf 981891931351760920)) (node (node (lf 130304007577765) (lf 1071965573770756166) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465167) (lf 8560172038198548529174) (lf 5436465167) (lf 5436465167)) (lf 2007157) (lf 9297870661063897497616))) (node (node (node (lf 918828892453732493) (lf 7895963155152276619294) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16577405111) (lf 8560235080896750436360) (lf 16577405111) (lf 16577405111)) (node (lf 119311441748119) (lf 9076680879959936892964) (lf 119311441748119) (lf 119311441748119)) (lf 115457138711704186097745982)) (node (node (lf 117658348617879) (lf 9298140900131284402234) (lf 117658348617879) (lf 117658348617879)) (node (lf 4228243487) (lf 8560181039900245147660) (lf 4228243487) (lf 4228243487)) (node (lf 14832853205) (lf 8781596042767016542276) (lf 14832853205) (lf 14832853205)) (lf 3539279)) (node (node (lf 100067236446375) (lf 90162369667098) (lf 100067236446375) (lf 100067236446375)) (node (lf 57729796874309) (lf 7748524301755060109326) (lf 57729796874309) (lf 57729796874309)) (lf 16846266603) (lf 900827139132686376)) (node (node (lf 7449468943) (lf 5534662808028219293704) (lf 7449468943) (lf 7449468943)) (node (lf 1071971074416623758) (lf 882795691481792538) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 69827109511255) (lf 1134986279391297552))) (node (node (node (lf 96217938911371) (lf 6863008537417445982238) (lf 96217938911371) (lf 96217938911371)) (node (lf 8120639513) (lf 7305550241306580729868) (lf 8120639513) (lf 8120639513)) (node (lf 9076770979996205891734) (lf 9003056033251550101540) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3375385)) (node (node (lf 49481915809819) (lf 725157614459142152) (lf 49481915809819) (lf 49481915809819)) (node (lf 466977) (lf 9076861010750892507148) (lf 466977) (lf 466977)) (node (lf 6375989279) (lf 9076861042636729712710) (lf 6375989279) (lf 6375989279)) (lf 3473785)) (node (node (lf 97318121824421) (lf 747687708901818404) (lf 97318121824421) (lf 97318121824421)) (node (lf 128106595131529) (lf 9076861011850404134926) (lf 128106595131529) (lf 128106595131529)) (lf 139104127393965) (lf 119859854688346)) (node (node (lf 3288719405) (lf 7748308125674411048968) (lf 3288719405) (lf 3288719405)) (node (lf 14027432081) (lf 1107976775717404698) (lf 14027432081) (lf 14027432081)) (lf 66528440295513) (lf 7600842268271616311320))))) (node (node (node (node (node (lf 1589386) (lf 1134990677437808664) (lf 1589386) (lf 1589386)) (node (lf 3288670225) (lf 738665108095582216) (lf 3288670225) (lf 3288670225)) (node (lf 50033618231379) (lf 1062957271447273498) (lf 50033618231379) (lf 50033618231379)) (lf 1121531563521933528)) (node (node (lf 927837190414786698) (lf 7896044219945569435678) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12416622761) (lf 9224011624975863758860) (lf 12416622761) (lf 12416622761)) (node (lf 5973385289) (lf 9224471005331995918372) (lf 5973385289) (lf 5973385289)) (lf 3375389)) (node (node (lf 14832345229) (lf 882780302412906504) (lf 14832345229) (lf 14832345229)) (node (lf 1564861) (lf 6051207674188580175886) (lf 1564861) (lf 1564861)) (node (lf 14967038159) (lf 8707908153360427843666) (lf 14967038159) (lf 14967038159)) (lf 3441021)) (node (node (lf 128104984289447) (lf 891802890870751265) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560226109437932765320) (lf 747680004065935382) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 8456626222) (lf 6420151563962208682000))) (node (node (node (lf 110511187435657) (lf 7527046286976412385308) (lf 110511187435657) (lf 110511187435657)) (node (lf 16241836212) (lf 8707601867903835865096) (lf 16241836212) (lf 16241836212)) (node (lf 12544200349672429731908) (lf 1126015363751493658) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 1135045110511911098)) (node (node (lf 114910844559497) (lf 7600842277067709333544) (lf 114910844559497) (lf 114910844559497)) (node (lf 137451705696443) (lf 1125976880844062732) (lf 137451705696443) (lf 137451705696443)) (node (lf 6241869907) (lf 9224263840848648126502) (lf 6241869907) (lf 6241869907)) (lf 3457327)) (node (node (lf 999903581619609742) (lf 891801246301208588) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 5167980613) (lf 1107963581577773070) (lf 5167980613) (lf 5167980613)) (lf 1827037) (lf 954870333050617872)) (node (node (lf 3959808045) (lf 891803996489564198) (lf 3959808045) (lf 3959808045)) (node (lf 130306155323589) (lf 9076536757075279380502) (lf 130306155323589) (lf 130306155323589)) (lf 129757943038128) (lf 702640715162943504))) (node (node (node (lf 112709673787531) (lf 8043681221830785957916) (lf 112709673787531) (lf 112709673787531)) (node (lf 12416622757) (lf 8707745983091911983112) (lf 12416622757) (lf 12416622757)) (node (lf 48934106587207) (lf 8707610890496253411364) (lf 48934106587207) (lf 48934106587207)) (lf 139104664527069)) (node (node (lf 47832447000599) (lf 981880384734838830) (lf 47832447000599) (lf 47832447000599)) (node (lf 16980091061) (lf 9076545758776975998988) (lf 16980091061) (lf 16980091061)) (node (lf 137453853434066) (lf 9076897053841562697766) (lf 137453853434066) (lf 137453853434066)) (lf 3522881)) (node (node (lf 28590255439909) (lf 1062927584633036814) (lf 28590255439909) (lf 28590255439909)) (node (lf 118211393167559) (lf 8781397854696597929998) (lf 118211393167559) (lf 118211393167559)) (lf 66527500509225) (lf 963877533110681628)) (node (node (lf 130304812884109) (lf 630578716367486984) (lf 130304812884109) (lf 130304812884109)) (node (lf 7449731087) (lf 7748524306153106620438) (lf 7449731087) (lf 7449731087)) (lf 65978550091828) (lf 7822194185559232315408))) (node (node (node (lf 43433863667727) (lf 7822194193255813709854) (lf 43433863667727) (lf 43433863667727)) (node (lf 12282290327) (lf 9224317867551502254088) (lf 12282290327) (lf 12282290327)) (node (lf 122609976631447) (lf 8781541981979301953572) (lf 122609976631447) (lf 122609976631447)) (lf 3449251)) (node (node (lf 10330573028833030774806) (lf 9150548944137946316878) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12819325087) (lf 9224263826554996965388) (lf 12819325087) (lf 12819325087)) (node (lf 16980353237) (lf 9076870048736472842308) (lf 16980353237) (lf 16980353237)) (lf 3375457)) (node (node (lf 22542605918217) (lf 108860308766746) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502125765) (lf 9224263827654508593166) (lf 119310502125765) (lf 119310502125765)) (lf 8322392140) (lf 963877534855512118)) (node (node (lf 131403519221903) (lf 7748272096877392019464) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436465225) (lf 1071946878649925658) (lf 5436465225) (lf 5436465225)) (lf 69277286588470) (lf 8043483061248158040088)))) (node (node (node (node (lf 303117) (lf 6862900449926877265948) (lf 303117) (lf 303117)) (node (lf 1450159) (lf 945830694041632776) (lf 1450159) (lf 1450159)) (node (lf 6040502355) (lf 1126007667169984538) (lf 6040502355) (lf 6040502355)) (lf 2056315)) (node (node (lf 26939175837705) (lf 837756400565698590) (lf 26939175837705) (lf 26939175837705)) (node (lf 16711622825) (lf 7305586270103599759372) (lf 16711622825) (lf 16711622825)) (node (lf 8120901657) (lf 8560172046994641551398) (lf 8120901657) (lf 8120901657)) (lf 3490077)) (node (node (lf 17044242358287) (lf 1125988426656464904) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548473) (lf 7748308128972945932302) (lf 1548473) (lf 1548473)) (node (lf 778333) (lf 9076861049233799479378) (lf 778333) (lf 778333)) (lf 3383707)) (node (node (lf 97318121808009) (lf 945846092506480676) (lf 97318121808009) (lf 97318121808009)) (node (lf 6107553869) (lf 1044917583901573142) (lf 6107553869) (lf 6107553869)) (lf 16040943791) (lf 7600743184681767469072))) (node (node (node (lf 109961364504713) (lf 8043564128240474112028) (lf 109961364504713) (lf 109961364504713)) (node (lf 1387141674337476644) (lf 7231871349203642138632) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 14564368595) (lf 1126027458379579418) (lf 14564368595) (lf 14564368595)) (lf 68727732084845)) (node (node (lf 12147990681) (lf 1134999473530830888) (lf 12147990681) (lf 12147990681)) (node (lf 8389107771) (lf 7748371178268217606156) (lf 8389107771) (lf 8389107771)) (node (lf 6376087635) (lf 9002956955159259398182) (lf 6376087635) (lf 6376087635)) (lf 3424565)) (node (node (lf 270365) (lf 1125988426924900364) (lf 270365) (lf 270365)) (node (lf 117111747322053) (lf 7305649321597894688782) (lf 117111747322053) (lf 117111747322053)) (lf 1810649) (lf 878288798956634136)) (node (node (lf 1417261) (lf 1098969577201500198) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 7748380190965030502422) (lf 130305886822541) (lf 130305886822541)) (lf 2007283) (lf 6641539514444890226704))) (node (node (node (lf 95118293082253) (lf 8043744272225569259548) (lf 95118293082253) (lf 95118293082253)) (node (lf 65424767508519) (lf 7748524298456525225992) (lf 65424767508519) (lf 65424767508519)) (node (lf 65427317907539) (lf 9224119724561060380708) (lf 65427317907539) (lf 65427317907539)) (lf 1139544861982818492)) (node (node (lf 387339256781275159) (lf 9298140897932261146678) (lf 387339256781275159) (lf 387339256781275159)) (node (lf 1564735) (lf 8560172032700990390284) (lf 1564735) (lf 1564735)) (node (lf 6241869853) (lf 8707755023276515573828) (lf 6241869853) (lf 6241869853)) (lf 3490121)) (node (node (lf 12080971941) (lf 738672804677034006) (lf 12080971941) (lf 12080971941)) (node (lf 117661570228418) (lf 7748515294555805351950) (lf 117661570228418) (lf 117661570228418)) (lf 65977744687144) (lf 878300893987373086)) (node (node (lf 1433647) (lf 7305541231908302716936) (lf 1433647) (lf 1433647)) (node (lf 114912858267791) (lf 9076689879462610255894) (lf 114912858267791) (lf 114912858267791)) (lf 139104664330421) (lf 7600842263873569800208))) (node (node (node (lf 42884040736783) (lf 6862972508620426952734) (lf 42884040736783) (lf 42884040736783)) (node (lf 135802505322663) (lf 8781713103371979554824) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068487) (lf 8560235096289913225252) (lf 135804653068487) (lf 135804653068487)) (lf 3547567)) (node (node (lf 14563877001) (lf 1135026961321525338) (lf 14563877001) (lf 14563877001)) (node (lf 516157) (lf 9002956940865608237068) (lf 516157) (lf 516157)) (node (lf 16980353181) (lf 8707809067571555745862) (lf 16980353181) (lf 16980353181)) (lf 3490145)) (node (node (lf 57727112241161) (lf 130849265950746) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455614601) (lf 9002956941965119864846) (lf 114912455614601) (lf 114912455614601)) (lf 15906726093) (lf 963882483530252364)) (node (node (lf 131404458745999) (lf 9076437670186895654920) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436416017) (lf 882796790993436698) (lf 5436416017) (lf 5436416017)) (lf 136905775538359) (lf 6641539518842936737816)))) (node (node (node (node (lf 1122313) (lf 7895918118056491204636) (lf 1122313) (lf 1122313)) (node (lf 11879653521) (lf 1098953083653931016) (lf 11879653521) (lf 11879653521)) (node (lf 1089988771796639938) (lf 1071965570347876378) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 69827243499579)) (node (node (lf 82209907429036952849055752) (lf 8043708244528061857822) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8254890043) (lf 738667307118837772) (lf 8254890043) (lf 8254890043)) (node (lf 14564384921) (lf 9076680881059448520742) (lf 14564384921) (lf 14564384921)) (lf 3490079)) (node (node (lf 86441664369572614550798350) (lf 88520081489932) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1515681) (lf 9224047654872394416142) (lf 1515681) (lf 1515681)) (node (lf 761945) (lf 9224435013918372233320) (lf 761945) (lf 761945)) (lf 3506559)) (node (node (lf 128104447385737) (lf 1071946878649925665) (lf 128104447385737) (lf 128104447385737)) (node (lf 1679437) (lf 1107967979624284182) (lf 1679437) (lf 1679437)) (lf 16040960209) (lf 6420169578360718196752))) (node (node (node (lf 9597722763) (lf 8043600157037493141532) (lf 9597722763) (lf 9597722763)) (node (lf 1515701) (lf 8707610875103090622472) (lf 1515701) (lf 1515701)) (node (lf 134704470319301) (lf 1126029657402867738) (lf 134704470319301) (lf 134704470319301)) (lf 68727329366077)) (node (node (lf 12080873624) (lf 8043744281021662281772) (lf 12080873624) (lf 12080873624)) (node (lf 8389107757) (lf 9076536751577721241612) (lf 8389107757) (lf 8389107757)) (node (lf 67626072694811) (lf 9076843010646034153510) (lf 67626072694811) (lf 67626072694811)) (lf 3359035)) (node (node (lf 1319069) (lf 738678859104550926) (lf 1319069) (lf 1319069)) (node (lf 116561924366530) (lf 8781388847497343172622) (lf 116561924366530) (lf 116561924366530)) (lf 1777825) (lf 918841536568459288)) (node (node (lf 7315365933) (lf 945864778902454305) (lf 7315365933) (lf 7315365933)) (node (lf 1695823) (lf 9076545764274534137878) (lf 1695823) (lf 1695823)) (lf 16846315731) (lf 7822131135164449013776))) (node (node (node (lf 774704907479523466) (lf 6641584558137745408030) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 93696104730989123407757334) (lf 9002902895471056437256) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426780905495) (lf 8707745998485074772004) (lf 65426780905495) (lf 65426780905495)) (lf 69826975227999)) (node (node (lf 118209782161559) (lf 8043735281518988918842) (lf 118209782161559) (lf 118209782161559)) (node (lf 8523341883) (lf 9076680866765797359628) (lf 8523341883) (lf 8523341883)) (node (lf 8389369933) (lf 9224263857341322543172) (lf 8389369933) (lf 8389369933)) (lf 3440975)) (node (node (lf 3624206375) (lf 945838390623084566) (lf 3624206375) (lf 3624206375)) (node (lf 40136939708425) (lf 9002893891570336563214) (lf 40136939708425) (lf 40136939708425)) (lf 136904835670185) (lf 954870333990141982)) (node (node (lf 3154436111) (lf 8781280757807751200776) (lf 3154436111) (lf 3154436111)) (node (lf 131406606491791) (lf 8781596017478249103382) (lf 131406606491791) (lf 131406606491791)) (lf 1135041812513849524) (lf 8043681215233716191248))) (node (node (node (lf 96217938927759) (lf 7379508364282998194206) (lf 96217938927759) (lf 96217938927759)) (node (lf 3825655833) (lf 9224479997138087886856) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061571270) (lf 9076743930354720194596) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3457297)) (node (node (lf 50031738724379) (lf 137449759055994) (lf 50031738724379) (lf 50031738724379)) (node (lf 499761) (lf 8781695091172493295628) (lf 499761) (lf 499761)) (node (lf 6376087583) (lf 9224317901636362715206) (lf 6376087583) (lf 6376087583)) (lf 3408249)) (node (node (lf 57728185999369) (lf 135250735710234) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912455598217) (lf 8781695092272004923406) (lf 114912455598217) (lf 114912455598217)) (lf 16980484301) (lf 963886881576763476)) (node (node (lf 1071961176731410574) (lf 6124994647185017716744) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027448465) (lf 1062940778772611098) (lf 14027448465) (lf 14027448465)) (lf 135805928128694) (lf 8043492068447412797464)))) (node (node (node (node (lf 22541666230281) (lf 711654511487467548) (lf 22541666230281) (lf 22541666230281)) (node (lf 16308953269) (lf 7231862342004387381256) (lf 16308953269) (lf 16308953269)) (node (lf 48933972369477) (lf 1062964968028782618) (lf 48933972369477) (lf 48933972369477)) (lf 139105067032763)) (node (node (lf 97316511015049) (lf 9150566932148176764958) (lf 97316511015049) (lf 97316511015049)) (node (lf 8254873627) (lf 945832893064888332) (lf 8254873627) (lf 8254873627)) (node (lf 16711885001) (lf 8707755006783841157158) (lf 16711885001) (lf 16711885001)) (lf 3457321)) (node (node (lf 122608365592719) (lf 882782497342234636) (lf 122608365592719) (lf 122608365592719)) (node (lf 1630403) (lf 891790796242763790) (lf 1630403) (lf 1630403)) (lf 729121) (lf 878288798419763216)) (node (node (lf 8560081976655523119240) (lf 1098968477689872420) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7315628109) (lf 7305649325995941199894) (lf 7315628109) (lf 7315628109)) (lf 16040730801) (lf 7600761199080276983824))) (node (node (node (lf 42333143965709) (lf 8043618171436002656284) (lf 42333143965709) (lf 42333143965709)) (node (lf 16443220149) (lf 9224119709167897591816) (lf 16443220149) (lf 16443220149)) (node (lf 14832804037) (lf 7231871364596804927524) (lf 14832804037) (lf 14832804037)) (lf 114852675792889672121417788)) (node (node (lf 116560313417880) (lf 9297996778346138517550) (lf 116560313417880) (lf 116560313417880)) (node (lf 12685107357) (lf 7748380185467472363532) (lf 12685107357) (lf 12685107357)) (node (lf 1126021967399051474) (lf 9076861025044543668262) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3408193)) (node (node (lf 29140078370853) (lf 891790796242821134) (lf 29140078370853) (lf 29140078370853)) (node (lf 47284235075655) (lf 7231871352502177021966) (lf 47284235075655) (lf 47284235075655)) (lf 1925315) (lf 878288799225069596)) (node (node (lf 130304007577741) (lf 1126015366369067090) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989319) (lf 8707745990788493377558) (lf 6375989319) (lf 6375989319)) (lf 68727597867061) (lf 6715371526736136437776))) (node (node (node (lf 1171471) (lf 8043537107742221467678) (lf 1171471) (lf 1171471)) (node (lf 101717107859607) (lf 8707809033486695284744) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415303) (lf 9224254832549881741348) (lf 135804250415303) (lf 135804250415303)) (lf 115457138711701987074490430)) (node (node (lf 117659959230615) (lf 981886981804605498) (lf 117659959230615) (lf 117659959230615)) (node (lf 8523341871) (lf 8707754992490189996044) (lf 8523341871) (lf 8523341871)) (node (lf 14832853197) (lf 9076743947946906239044) (lf 14832853197) (lf 14832853197)) (lf 3375445)) (node (node (lf 11678318759) (lf 90170758299674) (lf 11678318759) (lf 11678318759)) (node (lf 99135164195684672269221896) (lf 8560181040999756775438) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16846282987) (lf 927848737299611694)) (node (node (lf 61026049777679) (lf 639585915622244360) (lf 61026049777679) (lf 61026049777679)) (node (lf 1071978771065200782) (lf 891802890870751258) (lf 1071978771065200782) (lf 1071978771065200782)) (lf 69827109511223) (lf 5829873772398985314328))) (node (node (node (lf 113810124955787) (lf 8043600158137004769310) (lf 113810124955787) (lf 113810124955787)) (node (lf 12416639157) (lf 7748272099076415275020) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061472918) (lf 9224416962136467374116) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3408153)) (node (node (lf 10478164998020239958042) (lf 725162012505718792) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1056825) (lf 9224434963340837355532) (lf 1056825) (lf 1056825)) (node (lf 8523603999) (lf 9224434995226674561094) (lf 8523603999) (lf 8523603999)) (lf 3539321)) (node (node (lf 101716168335525) (lf 747687706754334756) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107132035209) (lf 9224434964440348983310) (lf 128107132035209) (lf 128107132035209)) (lf 1135037413930401964) (lf 138551552360572)) (node (node (lf 3288719401) (lf 8559964864919107715080) (lf 3288719401) (lf 3288719401)) (node (lf 1712329) (lf 1125991174495322138) (lf 1712329) (lf 1712329)) (lf 66528440295481) (lf 8043618169236979400728))))) (node (node (node (node (node (lf 106505) (lf 6198817663272125448220) (lf 106505) (lf 106505)) (node (lf 11879702701) (lf 747672307484540936) (lf 11879702701) (lf 11879702701)) (node (lf 49483795300435) (lf 1071964470836232218) (lf 49483795300435) (lf 49483795300435)) (lf 1121531563521802424)) (node (node (lf 927837191354318991) (lf 8043618172535514284062) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416622745) (lf 6051207673089068548108) (lf 12416622745) (lf 12416622745)) (node (lf 5973385241) (lf 9224480012531250675748) (lf 5973385241) (lf 5973385241)) (lf 3391773)) (node (node (lf 14832607389) (lf 1071945231127920648) (lf 14832607389) (lf 14832607389)) (node (lf 1564857) (lf 6124994650483552600078) (lf 1564857) (lf 1564857)) (node (lf 14967038111) (lf 8781695129655400267858) (lf 14967038111) (lf 14967038111)) (lf 3506557)) (node (node (lf 101716168335497) (lf 891802896977936420) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560262138234951729288) (lf 882787994900316182) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7449722926) (lf 6715299469142098378768))) (node (node (node (lf 110512261177481) (lf 8043555121041219354652) (lf 110512261177481) (lf 110512261177481)) (node (lf 16241868980) (lf 8781388844198808289288) (lf 16241868980) (lf 16241868980)) (node (lf 12544308438262711230546) (lf 1062977062656868378) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 9298289549712696230074)) (node (node (lf 7674638256168252850316) (lf 8043618178033072422952) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4094124085) (lf 6125057699778824273932) (lf 4094124085) (lf 4094124085)) (node (lf 51133398278171) (lf 8560235097389424853030) (lf 51133398278171) (lf 51133398278171)) (lf 3506479)) (node (node (lf 8191210140627843072142) (lf 945844441829752844) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5704851525) (lf 1125977980355690510) (lf 5704851525) (lf 5704851525)) (lf 1827033) (lf 963877532305375248)) (node (node (lf 376876) (lf 1062940778772611105) (lf 376876) (lf 376876)) (node (lf 114912724033677) (lf 9224110709665224228886) (lf 114912724033677) (lf 114912724033677)) (lf 16577896691) (lf 6198817656675055681552))) (node (node (node (lf 95118293049483) (lf 8043699236229295472668) (lf 95118293049483) (lf 95118293049483)) (node (lf 12685058213) (lf 8781532959386884407304) (lf 12685058213) (lf 12685058213)) (node (lf 65426915254355) (lf 8781397866791225835556) (lf 65426915254355) (lf 65426915254355)) (lf 1139548161054703804)) (node (node (lf 29688827412503) (lf 1135002772065714222) (lf 29688827412503) (lf 29688827412503)) (node (lf 12684992669) (lf 9224119711366920847372) (lf 12684992669) (lf 12684992669)) (node (lf 6241869909) (lf 9224471006431507546150) (lf 6241869909) (lf 6241869909)) (lf 3547567)) (node (node (lf 99517413531813) (lf 1062938032275816462) (lf 99517413531813) (lf 99517413531813)) (node (lf 963883583378350274) (lf 9002758783581515202574) (lf 963883583378350274) (lf 963883583378350274)) (lf 8053923912) (lf 981891931620196380)) (node (node (lf 846773498580074636) (lf 6051162634893771505672) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 61028197523471) (lf 8707754997987748134934) (lf 61028197523471) (lf 61028197523471)) (lf 139104933028053) (lf 8043555114444149587984))) (node (node (node (lf 25290780835855) (lf 7895981169550786134046) (lf 25290780835855) (lf 25290780835855)) (node (lf 16577388711) (lf 8781695088973470040072) (lf 16577388711) (lf 16577388711)) (node (lf 135804116164807) (lf 9002902910864219226148) (lf 135804116164807) (lf 135804116164807)) (lf 3457285)) (node (node (lf 84628054252200188107210760) (lf 9298140911126400680014) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819292335) (lf 8560235083095773691916) (lf 12819292335) (lf 12819292335)) (node (lf 14832803997) (lf 9224444001326417690692) (lf 14832803997) (lf 14832803997)) (lf 3408225)) (node (node (lf 57727112241189) (lf 115459526115354) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147973) (lf 8560235084195285319694) (lf 128106595147973) (lf 128106595147973)) (lf 8322392108) (lf 981891933633462330)) (node (node (lf 105015105872015) (lf 8559928836122088685576) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436465169) (lf 1098968476816801818) (lf 5436465169) (lf 5436465169)) (lf 65978684325942) (lf 6198817661073102192664)))) (node (node (node (node (lf 565261) (lf 7379409283991684235292) (lf 565261) (lf 565261)) (node (lf 11879686313) (lf 1044909887320178696) (lf 11879686313) (lf 11879686313)) (node (lf 120410953392339) (lf 945864778902454298) (lf 120410953392339) (lf 120410953392339)) (lf 69827377979483)) (node (node (lf 82208726765350394861289480) (lf 8043681222930297585694) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16711622809) (lf 7748308127873434304524) (lf 16711622809) (lf 16711622809)) (node (lf 14564384981) (lf 8707745999584586399782) (lf 14564384981) (lf 14564384981)) (lf 3359007)) (node (node (lf 34636696870935) (lf 725157614727577612) (lf 34636696870935) (lf 34636696870935)) (node (lf 1548465) (lf 8707538820807587446798) (lf 1548465) (lf 1548465)) (node (lf 778329) (lf 9224435001823744327762) (lf 778329) (lf 778329)) (lf 3408255)) (node (node (lf 128104984289445) (lf 945846090358997028) (lf 128104984289445) (lf 128104984289445)) (node (lf 639052) (lf 1062931982679490582) (lf 639052) (lf 639052)) (lf 16040714415) (lf 8043465042451602014224))) (node (node (node (lf 109962438246537) (lf 6862999529118679597084) (lf 109962438246537) (lf 109962438246537)) (node (lf 1387172460931514421) (lf 7305658325498614562824) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 121510330785989) (lf 1071986461069115418) (lf 121510330785989) (lf 121510330785989)) (lf 68727732084829)) (node (node (lf 14295474329) (lf 7527109346167288709164) (lf 14295474329) (lf 14295474329)) (node (lf 4094074909) (lf 8560027917512914272268) (lf 4094074909) (lf 4094074909)) (node (lf 6376087579) (lf 9076743931454231822374) (lf 6376087579) (lf 6376087579)) (lf 3473717)) (node (node (lf 270361) (lf 675618011645919246) (lf 270361) (lf 270361)) (node (lf 954875284611965122) (lf 7748371179367729233934) (lf 954875284611965122) (lf 954875284611965122)) (lf 1810641) (lf 878296495538143256)) (node (node (lf 7315267629) (lf 891820483057057825) (lf 7315267629) (lf 7315267629)) (node (lf 1062970472298815684) (lf 8560036930209727168534) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 16846348531) (lf 6862900443329807499280))) (node (node (node (lf 112710479126669) (lf 9150566931048665137180) (lf 112710479126669) (lf 112710479126669)) (node (lf 65425170161703) (lf 8560181037701221892104) (lf 65425170161703) (lf 65425170161703)) (node (lf 65426781003847) (lf 7305793448880598712356) (lf 65426781003847) (lf 65426781003847)) (lf 69827243729007)) (node (node (lf 47282624118807) (lf 8043681238323460374586) (lf 47282624118807) (lf 47282624118807)) (node (lf 4228341815) (lf 8707745985290935238668) (lf 4228341815) (lf 4228341815)) (node (lf 6241820749) (lf 8781541999571487998020) (lf 6241820749) (lf 6241820749)) (lf 3539273)) (node (node (lf 12081004709) (lf 738678859641421846) (lf 12081004709) (lf 12081004709)) (node (lf 1646665) (lf 8560172033800502018062) (lf 1646665) (lf 1646665)) (lf 16712016073) (lf 878304192522305566)) (node (node (lf 3288719399) (lf 7748263089678137262088) (lf 3288719399) (lf 3288719399)) (node (lf 131406606491847) (lf 9224263832052555104278) (lf 131406606491847) (lf 131406606491847)) (lf 1135043461982863572) (lf 8043618164838932889616))) (node (node (node (lf 87420906365067) (lf 7600842271570151194654) (lf 87420906365067) (lf 87420906365067)) (node (lf 135802505322647) (lf 9224434961141814099976) (lf 135802505322647) (lf 135802505322647)) (node (lf 122609976533143) (lf 8707809048879858073636) (lf 122609976533143) (lf 122609976533143)) (lf 3375377)) (node (node (lf 7969822190145161576584) (lf 1135043453995942008) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 516153) (lf 9076743917160580661260) (lf 516153) (lf 516153)) (node (lf 6376087639) (lf 8781596043866528170054) (lf 6376087639) (lf 6376087639)) (lf 3514795)) (node (node (lf 57727649128485) (lf 130852689133594) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107668906183) (lf 9076743918260092289038) (lf 128107668906183) (lf 128107668906183)) (lf 15906726061) (lf 963883583041880142)) (node (node (lf 855780697969049742) (lf 9224011622776840503304) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448525) (lf 891803990382395418) (lf 14027448525) (lf 14027448525)) (lf 136905775308983) (lf 6862900447727854010392)))) (node (node (node (node (lf 1677860873) (lf 8043492070646436053020) (lf 1677860873) (lf 1677860873)) (node (lf 1450153) (lf 1107960283042889736) (lf 1450153) (lf 1450153)) (node (lf 1089990970819895490) (lf 1107994367903711258) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 68177976049722)) (node (node (lf 79724190736521) (lf 927828393113272350) (lf 79724190736521) (lf 79724190736521)) (node (lf 67624059232283) (lf 747674506507796492) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564368585) (lf 9224254833649393369126) (lf 14564368585) (lf 14564368585)) (lf 3522847)) (node (node (lf 86441664369572614550765582) (lf 738667307118895116) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1450145) (lf 738668406630465550) (lf 1450145) (lf 1450145)) (node (lf 761937) (lf 9224480052113669275756) (lf 761937) (lf 761937)) (lf 3539327)) (node (node (lf 128104984289417) (lf 1071946882073083940) (lf 128104984289417) (lf 128104984289417)) (node (lf 7315529805) (lf 1125982378402201622) (lf 7315529805) (lf 7315529805)) (lf 16040960177) (lf 6862891436130552741904))) (node (node (node (lf 9530605707) (lf 7379535384781250838556) (lf 9530605707) (lf 9530605707)) (node (lf 16443187381) (lf 8781397851398063046664) (lf 16443187381) (lf 16443187381)) (node (lf 14295916741) (lf 1099009158747635738) (lf 14295916741) (lf 14295916741)) (lf 114852675792889672658419804)) (node (node (lf 14228357272) (lf 9298140892434703007788) (lf 14228357272) (lf 14228357272)) (node (lf 8389107741) (lf 9224110704167666089996) (lf 8389107741) (lf 8389107741)) (node (lf 8255135771) (lf 9224416963235979001894) (lf 8255135771) (lf 8255135771)) (lf 3391803)) (node (node (lf 1319065) (lf 738668412871671822) (lf 1319065) (lf 1319065)) (node (lf 1630279) (lf 9002749776382260445198) (lf 1630279) (lf 1630279)) (lf 1712289) (lf 927848735823216664)) (node (node (lf 7315234829) (lf 1062958370958917665) (lf 7315234829) (lf 7315234829)) (node (lf 5436465223) (lf 7305793441184017317910) (lf 5436465223) (lf 5436465223)) (lf 2056435) (lf 7895918111459421437968))) (node (node (node (lf 918820095555379338) (lf 6862945487022662680606) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12416639143) (lf 9076689871766028861448) (lf 12416639143) (lf 12416639143)) (node (lf 119311441748167) (lf 8781532974780047196196) (lf 119311441748167) (lf 119311441748167)) (lf 69826975227967)) (node (node (lf 118209782210711) (lf 8043744288718243676218) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228309039) (lf 9224254819355742208012) (lf 4228309039) (lf 4228309039)) (node (lf 6241755165) (lf 8560235113882099269700) (lf 6241755165) (lf 6241755165)) (lf 3457359)) (node (node (lf 3624255527) (lf 945844442500841494) (lf 3624255527) (lf 3624255527)) (node (lf 57729796874311) (lf 9076680867865308987406) (lf 57729796874311) (lf 57729796874311)) (lf 136355079848104) (lf 963877533244899358)) (node (node (lf 7449468967) (lf 9076428662987640897544) (lf 7449468967) (lf 7449468967)) (node (lf 1071978771065200838) (lf 9076870023447705403414) (lf 1071978771065200838) (lf 1071978771065200838)) (lf 1135043461982617780) (lf 9298140877041540218896))) (node (node (node (lf 113810124972175) (lf 7896017198347805163550) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825639449) (lf 5534662810227242549260) (lf 3825639449) (lf 3825639449)) (node (lf 8191327264458147414166) (lf 9224317882944665042980) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3490065)) (node (node (lf 50031738740763) (lf 630578716837249032) (lf 50031738740763) (lf 50031738740763)) (node (lf 499745) (lf 9076842996352382992396) (lf 499745) (lf 499745)) (node (lf 8523604055) (lf 8707908146763358076998) (lf 8523604055) (lf 8523604055)) (lf 3424633)) (node (node (lf 89462576903014139050622984) (lf 137449758998554) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 128107668906181) (lf 9003056021156922195982) (lf 128107668906181) (lf 128107668906181)) (lf 16980484269) (lf 981902379597906006)) (node (node (lf 8781505959783715618958) (lf 7231799291609604079624) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027432137) (lf 1071947978161569818) (lf 14027432137) (lf 14027432137)) (lf 2039929) (lf 711652312464211992)))) (node (node (node (node (lf 40133852274697) (lf 6862945485923151052828) (lf 40133852274697) (lf 40133852274697)) (node (lf 16308986039) (lf 7305649318299359805448) (lf 16308986039) (lf 16308986039)) (node (lf 64327403610195) (lf 1071972167417741338) (lf 64327403610195) (lf 64327403610195)) (lf 1135045111048913114)) (node (node (lf 114908697059465) (lf 9298140884738121613342) (lf 114908697059465) (lf 114908697059465)) (node (lf 11585104751533025091610) (lf 1044912086343434252) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564270233) (lf 8781541983078813581350) (lf 14564270233) (lf 14564270233)) (lf 3506473)) (node (node (lf 855771900802154638) (lf 882794047046451212) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1728707) (lf 945833992576516110) (lf 1728707) (lf 1728707)) (lf 1056849) (lf 878294295977984016)) (node (node (lf 8560118005452542083208) (lf 882796790993436705) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7315496973) (lf 7748371183765775745046) (lf 7315496973) (lf 7315496973)) (lf 15638077617) (lf 7822122127965194256400))) (node (node (node (lf 42334217707533) (lf 9150422815860589019164) (lf 42334217707533) (lf 42334217707533)) (node (lf 1482917) (lf 7305793433487435923464) (lf 1482917) (lf 1482917)) (node (lf 16443416773) (lf 7305658340891777351716) (lf 16443416773) (lf 16443416773)) (lf 114852675792886373586534460)) (node (node (lf 1237015) (lf 837765196658720814) (lf 1237015) (lf 1237015)) (node (lf 16980091067) (lf 8707610877302113878028) (lf 16980091067) (lf 16980091067)) (node (lf 122060556427474) (lf 9224434977634488516646) (lf 122060556427474) (lf 122060556427474)) (lf 3440961)) (node (node (lf 3020234789) (lf 891801246435426318) (lf 3020234789) (lf 3020234789)) (node (lf 5235081287) (lf 7305658328797149446158) (lf 5235081287) (lf 5235081287)) (lf 1990851) (lf 878304192388087836)) (node (node (lf 103915460010125) (lf 1062977062656868385) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731143) (lf 8781532967083465801750) (lf 7449731143) (lf 7449731143)) (lf 68727329169461) (lf 6641602564839673528336))) (node (node (node (lf 25840603766799) (lf 6862963501421172195358) (lf 25840603766799) (lf 25840603766799)) (node (lf 12819292327) (lf 8781596009781667708936) (lf 12819292327) (lf 12819292327)) (node (lf 135804250415255) (lf 7748524313849688014884) (lf 135804250415255) (lf 135804250415255)) (lf 1056895)) (node (node (lf 963870386419859607) (lf 9298276008120105762874) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8523341855) (lf 8781541968785162420236) (lf 8523341855) (lf 8523341855)) (node (lf 16980353243) (lf 9224317900536851087428) (lf 16980353243) (lf 16980353243)) (lf 3391829)) (node (node (lf 12215189671) (lf 90168610816026) (lf 12215189671) (lf 12215189671)) (node (lf 99135754527527676485877768) (lf 8707754993589701623822) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 137454927315179) (lf 963877534318641198)) (node (node (lf 91277957943850287122137102) (lf 6051171642093026263048) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8781650092566125265038) (lf 945846087204503578) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 66528440148023) (lf 6862891440528599253016))) (node (node (node (lf 113811198828687) (lf 7379535385880762466334) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416639145) (lf 8559928838321111941132) (lf 12416639145) (lf 12416639145)) (node (lf 9076798001593970114710) (lf 9003074047650059616292) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3424537)) (node (node (lf 85837127663781805736280076) (lf 738678858701897736) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 401441) (lf 9003083041655174840332) (lf 401441) (lf 401441)) (node (lf 14967070935) (lf 9076870049835984470086) (lf 14967070935) (lf 14967070935)) (lf 3375485)) (node (node (lf 92919941079177) (lf 882795691481792545) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107668906121) (lf 9076870019049658892302) (lf 128107668906121) (lf 128107668906121)) (lf 1957999) (lf 5756068777307456864272)) (node (node (lf 3288719377) (lf 8707538817509052563464) (lf 3288719377) (lf 3288719377)) (node (lf 14027399313) (lf 891820483057057818) (lf 14027399313) (lf 14027399313)) (lf 113643749955258445145505848) (lf 837753102030815256))))) (node (node (node (node (node (lf 303113) (lf 6346391615862070296604) (lf 303113) (lf 303113)) (node (lf 11879702697) (lf 882780298318921736) (lf 11879702697) (lf 11879702697)) (node (lf 5772050515) (lf 1098986069003108378) (lf 5772050515) (lf 5772050515)) (lf 1121531562716496056)) (node (node (lf 927837191354310794) (lf 9150422816960100646942) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 16711622837) (lf 6124994649384040972300) (lf 16711622837) (lf 16711622837)) (node (lf 8120901705) (lf 7305793449980110340134) (lf 8120901705) (lf 8120901705)) (lf 3440925)) (node (node (lf 990895282853224588) (lf 1098966828892192776) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1564849) (lf 7231799294908138962958) (lf 1564849) (lf 1564849)) (node (lf 14966972575) (lf 9003056058540317540434) (lf 14966972575) (lf 14966972575)) (lf 3539325)) (node (node (lf 128105521160359) (lf 891802894830452772) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560262142083443769480) (lf 891795194289274902) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 69276682272814) (lf 6862873421732043227152))) (node (node (node (lf 110512261243017) (lf 9297933718055750565916) (lf 110512261243017) (lf 110512261243017)) (node (lf 16241868982) (lf 9076536749378697986056) (lf 16241868982) (lf 16241868982)) (node (lf 12544308438262711230532) (lf 1071984262045827098) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 1130536563082215610)) (node (node (lf 7674638256168252850312) (lf 8043744278822639026216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4094124077) (lf 7231862344203410636812) (lf 4094124077) (lf 4094124077)) (node (lf 6241869851) (lf 8707809049979369701414) (lf 6241869851) (lf 6241869851)) (lf 3522863)) (node (node (lf 1318945) (lf 1062926485121409036) (lf 1318945) (lf 1318945)) (node (lf 5704884293) (lf 6125057700878335901710) (lf 5704884293) (lf 5704884293)) (lf 1827025) (lf 981891930814890000)) (node (node (lf 475180) (lf 1071947981584711718) (lf 475180) (lf 475180)) (node (lf 130306960629957) (lf 7231871356900223533078) (lf 130306960629957) (lf 130306960629957)) (lf 16846332147) (lf 6346391609265000529936))) (node (node (node (lf 112710479093899) (lf 8043708243428550230044) (lf 112710479093899) (lf 112710479093899)) (node (lf 16443154597) (lf 9076680864566774104072) (lf 16443154597) (lf 16443154597)) (node (lf 65426915254343) (lf 9002758795676143108132) (lf 65426915254343) (lf 65426915254343)) (lf 1139548161054572732)) (node (node (lf 47281013456919) (lf 8043618184630142189620) (lf 47281013456919) (lf 47281013456919)) (node (lf 16980091053) (lf 7305793435686459179020) (lf 16980091053) (lf 16980091053)) (node (lf 6241869901) (lf 7748524331441874059332) (lf 6241869901) (lf 6241869901)) (lf 3424585)) (node (node (lf 98967590600869) (lf 1071934784021995534) (lf 98967590600869) (lf 98967590600869)) (node (lf 113263121064130) (lf 9224119712466432475150) (lf 113263121064130) (lf 113263121064130)) (lf 8053923880) (lf 878294296917508126)) (node (node (lf 1062952877965025444) (lf 6124949611188743929864) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 100949364644900102929432590) (lf 8781541974282720559126) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 139104933028021) (lf 9297933711458680799248))) (node (node (node (lf 42882966880271) (lf 8043555122140730982430) (lf 42882966880271) (lf 42882966880271)) (node (lf 16577388695) (lf 9003056017858387312648) (lf 16577388695) (lf 16577388695)) (node (lf 118211661586583) (lf 9076689887159191650340) (lf 118211661586583) (lf 118211661586583)) (lf 3482023)) (node (node (lf 10330573028833030774792) (lf 9298276025712291807322) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819292319) (lf 8707809035685718540300) (lf 12819292319) (lf 12819292319)) (node (lf 16980353229) (lf 9224480030123436720196) (lf 16980353229) (lf 16980353229)) (lf 3440993)) (node (node (lf 26940786663433) (lf 127554154201114) (lf 26940786663433) (lf 26940786663433)) (node (lf 110514274869385) (lf 8707809036785230168078) (lf 110514274869385) (lf 110514274869385)) (lf 7315488812) (lf 918844288233209928)) (node (node (lf 131404458746023) (lf 8707502788712033533960) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436448841) (lf 1107975676205760538) (lf 5436448841) (lf 5436448841)) (lf 69277219209270) (lf 6346391613663047041048)))) (node (node (node (node (lf 565285) (lf 7526983236581629083676) (lf 565285) (lf 565285)) (node (lf 11879686289) (lf 1062924286098096136) (lf 11879686289) (lf 11879686289)) (node (lf 8929206034056162730178) (lf 1044943972181000218) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 69827377979451)) (node (node (lf 82209907429036952849072140) (lf 8043699237328807100446) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1531963) (lf 8781325796003048243212) (lf 1531963) (lf 1531963)) (node (lf 14564384969) (lf 8781532975879558823974) (lf 14564384969) (lf 14564384969)) (lf 3408159)) (node (node (lf 52228882915351) (lf 675616912134291468) (lf 52228882915351) (lf 52228882915351)) (node (lf 1548449) (lf 8781325797102559870990) (lf 1548449) (lf 1548449)) (node (lf 778321) (lf 9076870056433054236754) (lf 778321) (lf 778321)) (lf 3441023)) (node (node (lf 101716168319113) (lf 1062939679260966945) (lf 101716168319113) (lf 101716168319113)) (node (lf 737356) (lf 1071939182068449302) (lf 737356) (lf 737356)) (lf 131407344681134) (lf 5829873768000938803216))) (node (node (node (lf 109962438312073) (lf 8043591149838238384156) (lf 109962438312073) (lf 109962438312073)) (node (lf 11363716799950966136868) (lf 7748380183268449107976) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 134705007206611) (lf 1099008059235991578) (lf 134705007206611) (lf 134705007206611)) (lf 68727732084797)) (node (node (lf 14295670937) (lf 8043618180232095678508) (lf 14295670937) (lf 14295670937)) (node (lf 8389107765) (lf 8707601870102859120652) (lf 8389107765) (lf 8389107765)) (node (lf 8255135827) (lf 9224317884044176670758) (lf 8255135827) (lf 8255135827)) (lf 3359031)) (node (node (lf 270353) (lf 88520215707662) (lf 270353) (lf 270353)) (node (lf 112163609419970) (lf 8560027918612425900046) (lf 112163609419970) (lf 112163609419970)) (lf 1810593) (lf 878297595049787416)) (node (node (lf 3020201997) (lf 945863679390810145) (lf 3020201997) (lf 3020201997)) (node (lf 990906280989720716) (lf 8707610882799672016918) (lf 990906280989720716) (lf 990906280989720716)) (lf 16577880275) (lf 7379409277394614468624))) (node (node (node (lf 112711552868493) (lf 9298140883638609985564) (lf 112711552868493) (lf 112711552868493)) (node (lf 65424633159703) (lf 8707754990291166740488) (lf 65424633159703) (lf 65424633159703)) (node (lf 47834326425623) (lf 7748515306650433257508) (lf 47834326425623) (lf 47834326425623)) (lf 69827243663455)) (node (node (lf 100615985504407) (lf 8043699252721969889338) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228341807) (lf 8781532961585907662860) (lf 4228341807) (lf 4228341807)) (node (lf 8389369941) (lf 9002902928456405270596) (lf 8389369941) (lf 8389369941)) (lf 3457357)) (node (node (lf 1368103) (lf 882787994900373526) (lf 1368103) (lf 1368103)) (node (lf 48933166964805) (lf 8707745986390446866446) (lf 48933166964805) (lf 48933166964805)) (lf 16712016041) (lf 900827138461597726)) (node (node (lf 7449485359) (lf 8559919828922833928200) (lf 7449485359) (lf 7449485359)) (node (lf 122609439662223) (lf 8560235088593331830806) (lf 122609439662223) (lf 122609439662223)) (lf 1135043461982863540) (lf 9297996761853464100880))) (node (node (node (lf 96216999387275) (lf 7895990176750040891422) (lf 96216999387275) (lf 96216999387275)) (node (lf 9076653869361651826838) (lf 9076870015751124008968) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068439) (lf 8781596025174830497828) (lf 135804653068439) (lf 135804653068439)) (lf 3408145)) (node (node (lf 32437673631771) (lf 88520082333708) (lf 32437673631771) (lf 32437673631771)) (node (lf 516145) (lf 9224317869750525509644) (lf 516145) (lf 516145)) (node (lf 6376087631) (lf 9002956972751445442630) (lf 6376087631) (lf 6376087631)) (lf 3539297)) (node (node (lf 57728185999397) (lf 130850541649946) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595147913) (lf 9224317870850037137422) (lf 128106595147913) (lf 128106595147913)) (lf 139104127639725) (lf 1117005970372755534)) (node (node (lf 1071961176731410598) (lf 675614712641273864) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14027448521) (lf 945847186716147738) (lf 14027448521) (lf 14027448521)) (lf 136356019716310) (lf 7526983234382605828120)))) (node (node (node (node (lf 2751602697) (lf 9150296715071022415900) (lf 2751602697) (lf 2751602697)) (node (lf 1450129) (lf 1125974681820807176) (lf 1450129) (lf 1450129)) (node (lf 1089990970954113218) (lf 1126008766681628698) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 69277487677498)) (node (node (lf 97316511015053) (lf 8043735266125826129950) (lf 97316511015053) (lf 97316511015053)) (node (lf 4228341787) (lf 882782497342177292) (lf 4228341787) (lf 4228341787)) (node (lf 16711885013) (lf 7748524314949199642662) (lf 16711885013) (lf 16711885013)) (lf 3375401)) (node (node (lf 105014031999119) (lf 738678858970333196) (lf 105014031999119) (lf 105014031999119)) (node (lf 855787295642878112) (lf 747675606019424270) (lf 855787295642878112) (lf 855787295642878112)) (lf 761889) (lf 878285499884830736)) (node (node (lf 6789194545579406164104) (lf 1071946879925600292) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7315497029) (lf 6125057705276382412822) (lf 7315497029) (lf 7315497029)) (lf 16040927441) (lf 7379400270195359711248))) (node (node (node (lf 1155085) (lf 7527109337371195686940) (lf 1155085) (lf 1155085)) (node (lf 12685058213) (lf 9002758780282980319240) (lf 12685058213) (lf 12685058213)) (node (lf 16443416787) (lf 1108016358136594458) (lf 16443416787) (lf 16443416787)) (lf 114852675792889672658419772)) (node (node (lf 14228553880) (lf 7600878309163263246382) (lf 14228553880) (lf 14228553880)) (node (lf 12685107381) (lf 7231871351402665394188) (lf 12685107381) (lf 12685107381)) (node (lf 138003542139091) (lf 8781713119864653971494) (lf 138003542139091) (lf 138003542139091)) (lf 3440955)) (node (node (lf 1319057) (lf 882783596853862414) (lf 1319057) (lf 1319057)) (node (lf 47834058006599) (lf 9076536752677232869390) (lf 47834058006599) (lf 47834058006599)) (lf 999920078052524192) (lf 963877532842246168)) (node (node (lf 97318390243469) (lf 1062958374515998790) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449747535) (lf 7748515298953851863062) (lf 7449747535) (lf 7449747535)) (lf 1990867) (lf 8043492064049366286352))) (node (node (node (lf 918828891648401546) (lf 7379454321087469649950) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12416639127) (lf 9224263824355973709832) (lf 12416639127) (lf 12416639127)) (node (lf 135804250415315) (lf 9002893903664964468772) (lf 135804250415315) (lf 135804250415315)) (lf 115457138711704186634616894)) (node (node (lf 100066162573463) (lf 9150566947541339553850) (lf 100066162573463) (lf 100066162573463)) (node (lf 8523341879) (lf 7748524300655548481548) (lf 8523341879) (lf 8523341879)) (node (lf 8389369885) (lf 8707809066472044118084) (lf 8389369885) (lf 8389369885)) (lf 3490127)) (node (node (lf 100617059377319) (lf 1125988427595989014) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259986953) (lf 9224254820455253835790) (lf 57729259986953) (lf 57729259986953)) (lf 16040960235) (lf 981891931754414110)) (node (node (lf 7449600047) (lf 9224002615577585745928) (lf 7449600047) (lf 7449600047)) (node (lf 999913480378695822) (lf 747687700647411738) (lf 999913480378695822) (lf 999913480378695822)) (lf 2023543) (lf 981863892060422160))) (node (node (node (lf 113811198713999) (lf 8043591150937750011934) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825541145) (lf 7231763265011608305676) (lf 3825541145) (lf 3825541145)) (node (lf 9076798002144061571222) (lf 8781695104366632828964) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3522833)) (node (node (lf 49480036745243) (lf 725156514947497992) (lf 49480036745243) (lf 49480036745243)) (node (lf 466993) (lf 9224416948942327840780) (lf 466993) (lf 466993)) (node (lf 8523604047) (lf 8781695123058330501190) (lf 8523604047) (lf 8523604047)) (lf 3449251)) (node (node (lf 89464347826477860678582280) (lf 747687700647411745) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 119310502109321) (lf 9224416950041839468558) (lf 119310502109321) (lf 119310502109321)) (lf 15906480301) (lf 1135026965952036954)) (node (node (lf 1071961176664227982) (lf 7305586267904576503816) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1712333) (lf 1098969576328445978) (lf 1712333) (lf 1712333)) (lf 66528440393833) (lf 6715371531134182948888)))) (node (node (node (node (lf 40134926082057) (lf 8043537106642709839900) (lf 40134926082057) (lf 40134926082057)) (node (lf 12483739828) (lf 7748371176069194350600) (lf 12483739828) (lf 12483739828)) (node (lf 64327672045651) (lf 1098993765584617498) (lf 64327672045651) (lf 64327672045651)) (lf 1135045111048913082)) (node (node (lf 97316510998665) (lf 981871588641816606) (lf 97316510998665) (lf 97316510998665)) (node (lf 16845873339) (lf 1062926485121351692) (lf 16845873339) (lf 16845873339)) (node (lf 16711884953) (lf 9002902911963730853926) (lf 16711884953) (lf 16711884953)) (lf 3522857)) (node (node (lf 999887088878010510) (lf 882782501436162060) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1613893) (lf 1044913185855062030) (lf 1613893) (lf 1613893)) (lf 663585) (lf 878296495001272336)) (node (node (lf 8560118009301034123400) (lf 882796797234806822) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 59928551661581) (lf 8707601875600417259542) (lf 59928551661581) (lf 59928551661581)) (lf 130857723101360) (lf 7895909104260166680592))) (node (node (node (lf 86321394720907) (lf 9297996768450533867548) (lf 86321394720907) (lf 86321394720907)) (node (lf 16443154597) (lf 7748515291257270468616) (lf 16443154597) (lf 16443154597)) (node (lf 9003002018649834406084) (lf 7748380198661611896868) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 139105067245805)) (node (node (lf 30238650343447) (lf 8043744282121173909550) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685058221) (lf 8781397853597086302220) (lf 12685058221) (lf 12685058221)) (node (lf 137453853442267) (lf 9003083055948826001446) (lf 137453853442267) (lf 137453853442267)) (lf 3473729)) (node (node (lf 3557105701) (lf 945844441963970574) (lf 3557105701) (lf 3557105701)) (node (lf 5771952199) (lf 7748380186566983991310) (lf 5771952199) (lf 5771952199)) (lf 16242262210) (lf 900827138327379996)) (node (node (lf 130304812884133) (lf 1126029660020228204) (lf 130304812884133) (lf 130304812884133)) (node (lf 5302181903) (lf 9076680872263355498518) (lf 5302181903) (lf 5302181903)) (lf 68177774944340) (lf 6862963493724590800912))) (node (node (node (lf 43432789811215) (lf 7379472335485979164702) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819292311) (lf 9002956938666584981512) (lf 12819292311) (lf 12819292311)) (node (lf 122609976631495) (lf 8560181053094384680996) (lf 122609976631495) (lf 122609976631495)) (lf 1056893)) (node (node (lf 117659959279767) (lf 1116994970625966138) (lf 117659959279767) (lf 117659959279767)) (node (lf 12819325111) (lf 9002902897670079692812) (lf 12819325111) (lf 12819325111)) (node (lf 14832853149) (lf 8781695121958818873412) (lf 14832853149) (lf 14832853149)) (lf 3424597)) (node (node (lf 12215238823) (lf 91270269943834) (lf 12215238823) (lf 12215238823)) (node (lf 99135754527527676485861384) (lf 8781541969884674048014) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1941613) (lf 981891932828155950)) (node (node (lf 97318524477583) (lf 7231763262812585050120) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071978770998018190) (lf 1044925280483049498) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 69826975031351) (lf 7526974227183351070744))) (node (node (node (lf 783713206245908618) (lf 7527109338470707314718) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12416639129) (lf 9002650696090946486284) (lf 12416639129) (lf 12416639129)) (node (lf 1777753) (lf 9076870031144286797860) (lf 1777753) (lf 1777753)) (lf 3490073)) (node (node (lf 10478164998020239958028) (lf 747686057956655112) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1056817) (lf 9076870017950147264524) (lf 1056817) (lf 1056817)) (node (lf 14967070927) (lf 9076897071433748742214) (lf 14967070927) (lf 14967070927)) (lf 3391869)) (node (node (lf 128104447402149) (lf 882795697723179044) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262142083443769540) (lf 9224480000436622770190) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 69826438094895) (lf 5829855753602429288464)) (node (node (lf 3288703017) (lf 8781325793804024987656) (lf 3288703017) (lf 3288703017)) (node (lf 1712273) (lf 945863679390810138) (lf 1712273) (lf 1712273)) (lf 113643749955257345633878072) (lf 9298140881439586730008))))))
set_option maxRecDepth 524288 in
private def p26488 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x366c15585649c3b0a3c1148e1b8b6a08925d6c4b1072128c665885b51c3211342288c99175a28c46ffc229044937c6258840a9bdb102c6ebc4b117e537161df83409b67102c6d1c4a10c4d28c60a18161001e001c6458a3110a303a44284d9b9ab217dc2fc8d9b0acd3666220831b068a0ecc70d4d7382563662331c3eb0cc535760958dd68de7197c379470184fa36ca37bc31d1b451bc60958d5c8ddf12146ff433386320cca376c4cd1bd91ba632f8df08dcf19846e246c5850635ca2ffc6610bfd17f633085fc81fb04ac07e40fb825603ea32bc65d0cad196632e8658811b04bc04646378cbe18da049c12f0125023e097808e81cf04b407340e3825a038a072c12d01c918e632f86388c7b197c31e46358cbe18d231dc65f0c751a9e36286a68daf1bb436b46cb8dda1b2a349c6ed0d25004637880108dab1bc436a46cf8de21b3a351c6f10d451b7e37b86de8d8f1bdc36346b18dee1ac235ac7010d69148637785208dcb1ba429046e38dce1482360c6e50a411afe371852086031b0418046658d7e0c02008c665002137f618c8d24822704a40894091825e024208ac129022937e609b8dfc899f04dc6fc42af855e133a6dfc1331b7d36f60988dbc9b4f0fd46d340a9826e02a2053c137014d0cbe18c832e814b04dc05241078266041a092c13102490486098812088270c742094411863a1042207c31d081d0cb618c832c86930c6c1a4434786360d1a20ac31d0829105e18e8416824704c40914dc78632371a028c2c500a1386e1c8838d0806170c6cd434586360d141a685448d7b05dc18086bd0d331bdc34c4dc98c5218926cdc39b07260e541cb8dc90d870c042908d9b0d8537264ce8dc913513866205870b8942384a384c4a10956189c32c828f0e12069c38581b30d731ae41804e1786021b143614e158066025402b4e138ab6188c1efc6290ac90f665ed834b86360f441a541f787be149c1ec41f183e20c1c0fb46a18e161a82708c16102a5383e32686169c1b114c1a04e0b821601aa3dac06100c61ed2704c28f1a99381e31586149c0b12d41c84e03889a102a700c64d0b0d22d6457860f116937fe095827701cd198e00e82010072198a6fec20f01490e1612f822705c6035a1c1c3830a620e126fdc3f509b614da6fcc3fd014937de2e584e30c8d37d614385c70c0937ce10781c89be30ad431d4def8aae163a6f6c32107ce0e826e9c12907c2018c2908dd302290cce2bc833281ff04bc01d84d501fd37ae09582b1007203fa267c65f099e16f431e4de78b520c7421b84148ceb1bb433a4dd789ae375c6f3863c9bd30c6c1b3832e9bcf1c14345c6ed0d15236e2d2853e90a30d9c017484191b6214442080f51035236e6f3888b01e2236a34ac5ab04820892335c66b0d29379e07980ef113d379614d81a69bc70d9c0154de1825603fa34dc6f10d35373e0968dce9bbf0c0407286bd0cfb1bdc33e4ddd8d7a0c02331c12d0cc5376e33e86f70ce11abe38586ae8cff1bb433f4dd981a6359a6ebc2b501fd37162dd8dc48cd319a4096867f01cd375629081131ba71a3437146738a4219f437b86e68ccf199c339468d8e161a326e8c3190665373e073868501fd373607480da9b970c646e4c43d0665371e1bc832e8cef19ac33b46858d0a1c0433d46c98de21b2234fc66b0d3d198e04986710cc619f407340498092000a6e2c2af0c791bce15a84d70bfe18f437986ff8e021bfa340c66b0d01370e38186ab8cc61aac1164d2b838234aa6e0c4671b7536fe26f81069b7b0b8c09148278a9e1822159c2b305560a9c41342b390420acc41f4dbb86360d2a6cccd9901fd36562908d95084d36e6172820702ae07b26dbc133057636d616f83169b670b940ab8d9e9b630a8c6d7c5b5044536b62d3853e9b5708f40a54da987f6168a6d3c32b09c20eba35dc6bb060136961e685369b47104420985b3097d0cc618c83309b1f363c180411f8262047a6d0c31b0005367e1378d9d8b6208926cdc66b0ddd1bd633186f49b33148434287010dc9365e395800280a304cc2748051020d365637286dd8e021b72375c6690dd614826c9c4b501f1364602380029b1f1ae46c6c70b0e11362e0af81969b1312c463a46a98e021aa26c3c14b038936162ac857a9b070a8412e8d818b6a089a6bfc5530c1135f648b83169af70cac21f4d798dee1aaa6bbc5ad0a7d35d62b7853e9ae70afc1068316823b04c408e4d718ab214fa6b7c24302f6052a24cc0b3093202e26abc3191aad35b611e8224893312646b34d6b847a02ca6b4c319000512762ad8d4281db04d424e80ec9acf04d40764d6582620b8c08e4d5d856a35726b1c23d04451ace38586b29ac3156c29f4d5f86360d1232dc65d0cb5357632f84d7060203fc35d8d5b8e021a126acc65f0ac9355e21a84149aab0c641b283449aa716c429f46d18e161b426a8c2470299353e18e80029a9b074c0d44d4b87660e426a4c3bf0721351e22683409a8b10842044d438b6a14fa6a0c1d5034934fe2d98d369a7b05940a94d39863a34e269dc033010534e621a83329a6f0c7429f4d35872e0e3a699c0331a6302540414d2f8492089a696c3bd0b0934ae11e814c9a5309042e74d278a76349601980029a4706d40d34d21851e06a268fc28f1a3534761de83409a3707540d44d198882101268bc34306fd) (q (ReplayFast.packedGroup 6 0x30ec754c407064a0cfa72dc16d1cfe39d461e8e5b1d5939d60d88e751d7a3a4e75f8341190d39d675481b11cea159c1c9838b1d260cb275ec5671d6f0e2c2054ea99be20d3419f8bec82db39fc0b68eb71d520d1c1d98ebf1d7a30ea75fc39707193af67548ebb868e3ae61d98e749d530dbc1b28ea89d6f37c4007840708323adc1988bea9d6f0dbc1b2816e9d6b12443024e75871a0e4c73a832c9cff05b42ad844d1d6a30f40078e7f190d3ad6220834906de0d94759c16f1d5328640048c3a82df003c0038a2a82db15f42af816d02dd39c61a684190661392e0b1815082db182c2da8e7112c6392c7548df11cd205b474c8bd89d630c6c29f4ea9888211347548c4d072e3abe1c78eab89622f6a754cdbb07660e441c684b11d430e5c5ec4e4b8b6a258c2ad8ea71c9637c42da86b317ca2a4c2fb85e5049237f41138e091629392e2da89630ab63a9c2268e4b155237f45958e9f83a635340aa8d2f851e34ba4b1c165036234f40a181a7049208a4147822082db2f6c4b1896102ca06c469e8143034a05b40d34e4b8882156c1a48dbb0d660d341d983910962375c5f280071c9539c674f8ea11d5611347384ea19d3e156c75485b51be23a9c7504ead9cea0cc2754c5b5089a317c0d881a51d4e074c56c8dfd16b53a7e74f8ea91b761104755cdf11802003c5ef4ea987660f441c6839718a23a745a64e9f8ab616d47538e9f1be23a82753c1b5073a3a966e48ea389420e3a750cbdf153a06c40d281d31bfa2c7a74fc4411b760ecc1e8839109622f7c58f8e9d83623a6e0e981a49d330d4419f4e97812a00b274ac0e9005d3a4e20c84049b93069c2b4828f1b913a462588e8f871e3a362048e8b872610646e84e8987263a1e73a8dd09d0b09240b0815c9d070e4c724832e9ac7098c6b14e818ab639fe18c8d429cfb098c1114e7b82fa051a73cc5f70b8539de1df838c9ceb10642034e73853e0892738ccc9181e39be1cb8e6d89620e3a735c55b0c4d39a62ad8e678636350a732c49f016d398e122814c9cc30a3c0d34e5f83c239660bc815a9c330ea46e846db8876374219dc33b1c321b6c72c8e5d98c611347264e5b869a0cfa72cc6db1cab39342208dbb07660e44728c4b117c539366f88be28db7182c0d881a7034a072c1678e4d1ca2057c12485e70bca17dc2fc800f080e1b6c2054e51839611342288e33178d39360af815b049205840078e4d0bce1794203840b0bee17e436dc4ab0946109c32c8d8d0db5393622083491c930d342a44e1998ee386467b844d1be2309a70cc00f000e337c5328c271b670d9c7204da393e200245cc4359889a11445cd433b9c9239342ad8e511be2368c70c81ad0366394c0e581e9035236cc12482cd02ba05842a385f70bf217ec5f28b1517b61acc6a486610956128c19d854906a20d644c186c2867731344be8b290d860efc1aa833a9b670a3c2f385e505a617dc20584ab1b65394e0ad858f07e2394a70cce511c31368e7248e511be239342ad8e55039606a41478e570bee2f942d386b317b20e5c6d1838e9caf1794124815d02c2151a6d9c60b0bce17946d9865d0cb217ec2d387151332385a72ac15b0b1e0f24729c2150b453946726844d08a239445cd8e53039638b671681a89ca739342268e5108a238cc5cd4e5188820d246dd834d0a9205842c6815a9c9b3934727c1b11c3139360d881a50396110422684511c9a156c0af815b02c2003c2a385f71c9e1acc1318bb49c9f098c5e44e4d8692056c1a681610a91392e3598367142539262f18bdf096237c41c88441089a0ecc6dd8c5e9c33069c1478e189c8f09240af45e38362069c0d2828f0396178a722cdf11c870e44710c4411c4139062588e3f9a960d1a71ec367065938ee0b0815a9c7307a40ad4e378396069271ac419065938ce131815e9c5b0a3c711c5b504c6089a6f6c1a5196f05840e5815a8d670c646d6416f8d6605bc65b8dec9c3b17dc2f24cb7996e156c220844d19360c6c6d6834919720d346eb416f8d6605bc70e8bf509620e3c2048393072e10646e88c8e9c3b156c70e85b51c5a388c2034e3185720722711cdf10832388c5fb85f70bca09246b14e23847e174c3148e230ad138be21084069c5b37c41cb8beb1c530c6429f4e1d889a38a45f684b11c3938ae16c8dd29c5311042ad831b1b5a0d246dd834d07660e442588dd717ed389e07480b49c4b1bac3894e2383560532710c3b31b75387e0da839d0ad138761c7840907260e5c20c8dd1190d375e2fb854482df05bc5eb84b11be20e44220844d076636ec61e4d9b873a36666dd8a3187660e32359c6b31be22fc24d1c38d10a30d3435bc393065d1ace220844d193236ec1d98bad17e11aae1ce838c82df05bc6f68441089a326c6dd83b31bae0e420b7c1b102de21440d3416d85aa09c415286ab053a17dc35986b902da151a355c2a5053a1aac35b4851851e1c261248d8082df06c40d3828f146205bc6f88e1917e9178e2ad8e130b1e0d162508d4a82df06c40d3828f089a11440fd816f176216d411282290286003c0038161191e214451a41fb93462ea42da8227044a097c12b82290286002c0038161157228b411c80e9062e027c014416f8ab6112c2228441036206940d382cf1ab2182c18d8e1d028607ec0b785b51b360d142f18d9907660bd438483909b37) (ReplayFast.packedGroup 6 0x6c40d3828f1c2512ae1b6836f1ca2069c0d2828f0ab60f341e884a30b6612ac4cf8537096e103c27186248957074c73a44a39912074c5a5441b991e258c66f433b88663742148c5b30a7d073e07b8ca912c634120b3c5b3082d03de0e7833b196e37c407b816705223afc1d983bd17b60d1c1a68c7900122f7c1b78a028523073c19d8cb71be203dc3058ebf071e12ac2518407083610845f1895912ba2f942ad8dad06362f6c1da86c10dfe0a426ccc55b1b59073e0e780f7067637c45ec4187830e096c0ae4cb7867637c40e7839701ee2f6219dc33b089a03dc757833b135b11046cc433b81ee073c2268397189a11046dd83b3175a2f620e7c9ad0676073c222c3bd0719073e65b8df101ee11140e78bda996f26b407b8445039e113475749ad9d120e4c07b8445039e11346e88bdb083205b2311c3f10b3d111607b831f0676188c22289ad02ce0e34726857f0396391c2f349ad81ee0c7c19d8623088a059c6f88bdf0726101c2058419071616140e5815b02c21524225c34d0659111622684450896317c4c1898706b63aba311c623135a37c40b380f7071a0ecc1a3834d17be31e67268cb70a9126b63118e88933717dc72b4999834a069c0e5828f02be09242f3857f1c9e0e42311c44106920d346dd83b3067603dc1c88581096217642a28bde8c4331e44cc899b06b50cee19d80f71be23a045f1433b82ce03dc2af833b039e11347408c62839f0d9472d834708823ae20b9c55b0d6503de0b381b102e6069c147856701ee0e5c0e78e5d051e110422684510c46388c5da41cf836203dc0d3828f1cba06c40d28567072e072c6ac8ec3088211342228621135a073c6644621872e36ec1a4815b07660d340b083910a9212c460040f7836206942b3839d0726076407b8dc71d0e11042268e5b000e27840ebcdfd139503de0d8856707263a1c0d885670362069c0d281cb02b605840a182a508a21114226800b051e188418f81d71ab23b0c1cd83951ae63a9425880f71ba60e42752cc0f12c20d6a310c1cb02b6058431084411cbb102c727c4a107be0eda310c0071b760d241d9834d06ce0e442588549141905ce0d881670abe0cec0b98621034a072c727815b0312003c728c007148938de0f086558306056a310c1b10882113400786210c4736ec1a483b306de0e442588ebc8c43001c51e81891c6e056a0b9c1b102e6159a0ffc1cb1c6505ce0b3855f06760e4c74383930882113472d8e811ba21064609816d896210220b3c16702e607fc310816d0caa075472642cf851e188a0b3c1ff02da05cc3108655059e0e5c4be898103aa11042268445089631341ad8c5106920dbc0b38a1a8cab31541cb8e51071d18860d881a7051e19541c785690942188232ac1b103fe06940ea81d30396001c0b9816d073a0e5c5678b51148a00cc04a808307660e442588c0483ff05cc0ff8c3b072e1952148c5670ac606cc31c41ff82e605b40d881ff0ace0e5c1488c87077a1134749429183620e5c6ac82911be22faa148c335072e26747618441088a0d6c645834906de3aca0ffc00f191d05ce0b68173052207fa726c38f0352158c0b4c4a1051e18820b3c15102ce06940d981689b370d9c1984cf786c20d1a148c29103aa06a414782cf132f0e3c250862293270d941a346238ac6188631483b78c4614e431042cf83aa3adc2c2429183aa160c2ef815483ff0b3c72e81ff059e39320ffc2cf1326265c22084450896366c5588dfd17c62ccc25881d31a9a0e3c0a88155034a0a441cd839503fe1b42167c1b1034a0754167800719ee37c41db8ea5067e0d3435b85669d4b29441bc8eac99ef06c400382cf034a07542268cf714a2371c1c9838f0962304a67bc1b1034a075467b8ea18b6a258a167c2cf1be20edc4bdc36512ef0d1c1d986b707190ede0d881a503aa16d44b18c26859f06c40d281d503a6110472d85b512c62dcc6fe800b15e507ee0ec81a482e707ec0b98c3d089a37c45eb417382da07ec6228ea1066a0c7c0b98ea5188105ce0b68c451d8625ec4bb82cf1d76073c1ad81ad03660e341c783b7094605ca761c4ab07820e4275dc5f90a8a120c2034ea1866a25ec4bb831f088211142258e5b188219541adc1cf059e06b40d9835a8cab0e3c2588bd686b70e6c1ad42cf83ae19542c141cf834e06942b28567059e073c26982ab06b70e540b9c6c30dca17ec36485450a8e05cc1ad41fb83f63a82752c3651d753a860d88e890acd34c60d88ea483f711442268d310362069c14781fa9a6311046dd834907660d9c1c884b10e13001c50241d1849e05520b6c16d1d0207440d4828f0e1205521ecc693060107462f183d9036a07440e981cb1a620cfc1a08df107662f6458a8a9306a634ec04a8a029a63178c1ec81b503a237c47348bda83a3074c0e58441089a3b0c5548c4d165600cc75f81d1076634c450e43d98bc63a841ec4ec589420e42750c44d1d410f662f183d91d4337c4750856687b31104222844b07b23a6c761cdbb07660f4475f8b289d83074c0aa41d1889a260c4c3844b088a11041ec81ad03663abc0b4c39b072a1b440aa815303a205a436146d1849a092c36143d99306261c2be81a50ace074c1cd839516561afc36883c7072212c41ec4ebd800e281a73fc1cb0b1d39d600389de9cb70d941a4416d9cfe05b473a8c3d1cb6))) (q (ReplayFast.packedGroup 6 0x73c0d9893518c606b44c3816918a9261e18e8ebf077e2ccc4b1c00d000600cc558495d86f20cc20b4c1cf036624d46318169035924d60d981cf035a16cc4b18c55132a10d42d984150db212841b08e3e8dc3119c6e0834907de1b8248cc1cb03511b861a4816706da3a1a36cc5b3082a104c22a8e868da30f2467b45fb9d0e14dc22f8166839f06c40d685b3039e178e0d381a5051e072c0ad81611bfe050a262c2c30c951096140860487c70f241b48346836731dc0d6c1cf01ee0f8c6378e81189e3afc1d98c41155606b427781b2835b03dc7408c4f18822aac75f83b3035a06ce62e83bf165a00240f48d33143d06b607b8c6b1d02313c2ad83970ace06cc0d6838f1d7e0ecc4c4898d0abe0d1c6dd834d08820ca42a2899b1ca613142fc85fb039610940d48bdd0dc20a5c70b44ef868e0dbc65b43e38bc60f8c255c00f19b10f8e2f181b1034a001c0e58a5d1c8e0f8c6764447877e092a1f1c00b04962ba41d983bf1a662da21dcc00f19a90d3e2ad8e28849b0d9c1a4424b93460cf20e7c4ab039e267c1cb8ebf071e0ecc25084470b660ee41df824b12ba2ccc1a68353144a003455880951a6600b40e5816102a1092e255899f1d7e0ee41df83b5088e16cc1cb838f094213bc1d981cf0ab631046e481ad036628d4125824d069e0c741cb83e3000600cc48a89191526129c36843e3926a24c436184c90ac50ee622385b30956267c1cb838f09423afc27783b30772073c631855b1b9206b40d98a35130e260c124824d0496385c36c8227082a0a3c20c8d4d06520f8c1e34a358ab628d2223c99f09560ee40e780f718ba3104555834f1d7e0ed44c4898d072e0e3c27785671b4a06b40d986d1094e2f721a7c34f088e0cfa6d2c3bf165a0ecc0aa81cb1a6632de0048a1e933f0ee40e7899f196e31346208aa7063a0d7c698cd25165132de0e783b91d02318c0b4c35f166637f455881b5073a387c0d38169071d31de2ad8d3e933f073c07b899f189d31060da839d0acd267e0e780f71d0231ba385c0f500d512ae1dc81cf01ee30fc6228c3d0b66156c2558c3b072e3afc1df8b27071e3a9c2508aa5082a3724019841903560ca4004834d1432025401580ad00a512ae2ad80f7187e16cc71443b9839e12ac1cb8567036a3afc1c784ef09420ecc07b8347069a0ca40048419098a1c2c1d98347069a0c6c4c689891556287c1b78c6b0a8a17dc2fc8003084a00cc36e8b2d07721b02255c4ab039e267a4d7c43306610d161a28166933f267c65b8c5518820d1c6e0836506ce2e8463b89af144931064ca83b3071a0e4c35b4a359cfe05524d7c24f02d6054a4cfc0f7189e03dc637855b133e0e341d98347069a0d9463585450bee1acc638499f872627fc07b839d15560e4c637855b18d61acc63885f7133e15842a285bf069a38d24cfc1a503a637f459644ab839e03dc61f8c450b6612ac61d8963872e3afc1d98347071e0d34250895d8652106420a46c988621052255c0f7187e25e42d9855b095631047538aa50d920e341d983471b760d8c1b0845f0a6e10b470c46c992f20e4c364834d0a8a17dc19d8c468d930d1c1e6832d068e10b421483c90a6d1ade2d9843508261054196845506c23a1a255c36506620d1c2168429079236920e7c00f039d0f7e2508d5686bf0efc6a4895d0681073e07b84ab039e0d7c0d886b7034a072c0e9800b0d920f7c7288acf16a2333469983b306820e444aec4410942059a1efc1b1034e0a3c2d983de8e1716cc20a46c9836234e41c985668d6f03dc25581cf06be16cc0d884a3191e321c2ad81a7034a3a9c14781cb0e1513b60d881a50396128472e816e894716cc240c43508371054250839b871e0e4c6e8435f8a8206c40d28d590396106c25189af198e001c2b38a3f00160e6c1ca8ac91a660ecc1c88341067a1204276835f0d921b9220dc1b1034a072c7408ca9000e074c52e8b6900160de457486b7146234ca0e7c4ab039e16cc51a800712ba106c4b184a1096e12e41c78393086a0cb4209834d0882123c19f89b914a20dcc29b49638b66355a4aec1b1034a074c0e581a7051e16cc2ad8d311d4e0e4c4cf895d09420e441d98e4f12c62d346998aca9c9f001c4b18a4087bf156c1ef861e933f157c73a899f0b6636a41fd83151c9e3a1a73ac55b1ce928d60e785b3095606c40d281cb0bc6327420d8007146a10d420a84a1071e0e446a4839d07662d0c6998abe9d0f12dc25c85369ceb16cc313470b956e001c515870b1cbb0e446a483b31a662cea72bc315061e04cc09b81c700b1393e214848f0825073e25580f7039e33547508c88839f06c407b81a5039e156c18c8e4f03a616d44b18b651d4e34945724e4f992e06c40d2855f0ace0e4c1ce8abb065e072c1a6833d07660efc59f8da9012e34ea255c1b101ee12ac2f18e4f0b6625ec6478e5106de0d1c1d981a7034a0e441c6828f03a612841ce8b51159e349c3134e4f92f6336265bc5b30ab63ac24ffc365065d12ae25585e3039e119c2d9841b196e27fc723c367068e0ecc1c68e13872637a24ffc00713fe29946e9c24f1a7932de0038a3506ce0d1c1d98cb69a0b001c5174cb7871a0e4c4cfc435065912ae0d880f71b760d241f7899f1cb612aa4cfcdbb07660e44250899f039e16cc20d8435081d073e2da81ce933f0ecc1c884a112bb) (q (ReplayFast.packedGroup 6 0x37ee21a8dd10662104c20a837709fa37ea783c505023d177619f85dd02a53c1621285eb1ae13c0e24886069e030afc15c82249dff11a42d784129aff0a2c6bf4271859a09c435d4efd89ae1bfc6ad863b053603f277dc0851df3141406a82e702410b1e16385790c91162e2b6858b0b3d3bde2cf8dad8c92156c6d6864a8d0b1a140714dbd8a0a36f277ac0eb06ee00aa779c3ab065d3bc626d84e10829359e2958103086202e405a82851acd3bbe0358e21019922f676e889c907f03c441f48bb917622f430688b89ddb16dc20b4eeb878639ca433c3b31d7d2176422888f01de233a403c80710ce03cc42e4ee9812a00aa773c05f07193b960af82271d0b072c69045e58bee152c74285e49dc705ac0a84ee1834e158430a4edf853606a276ec8d901de213a76dc467082d3b6625a838e9daf0e641c645bb8b76159276ac10b01f1220e228840a8187220c43c80c30fd93b4e306888a9da3071c0294ecf877e0cf2766c3b306793b2e22684068673176419c4ec980e2000a763c5d70cad3b16730861e8cd719ac2904ec382ca054275dc3b31ce53ae60198da09d6f0c64753c5591a85194e0b086529d4b155c29f4ea191ce183c46b45e18bee1782749c35106791b0637f86c09d1307540aa4e83895e102a73ac8b90c1e2302739c393071939763388e5b8cfa039a334c6690601395e2ac8dac9c9f0a043034e4d825e1b9437186670cfa024417b80e69c7f139415d81069c6b136425f4dff858a07226e4c1f103e6081c0ae4dc185d2048a6d2c3630661363e2fb85469a3f347c1124d8b8bea179269dca9d1a4a2c7a698c1d502a1341637f86ba98f30f0c628c1d90b092ab60bf815c946b154c2e849a3849e054a4cfc4410832104a4cdc3b3068126660be815a932f156c1484995857e081418b498d82fa05222e0c6290b8126061df8ebe898b189c30f84dd09892496492831692cb259418b49798bee152a2e0c5f70b81092e1258215065e24d61fb85a291ff0e741cb8ab6846f16d411b8e728dc308442cf46538452052a310c23d0326052a30cc0990bf716d41adc23d06b517e612481528bc706ac0d3458381d200aa2a2c44d067d13be1f88346890f05fc0ad43c19b1e19621adc14d044a06ac73042cf847e088a125cda9042a08440a441ad8c32174a0b4c34d08820d2207bc4410681026604c81ad02d2092c07b81a9051e265c1cb8d2d189903de1258169013206b40e581d901ee0e342b383b3077a06d45958aa9189a34cc0048a1c81ef05a4125809901ee06b41cb89951899092e0b48099035a092c0d281b5059e1612125c169013206b40ec835b071a159c1de81b504950d6e1ce816903b2026407b81ad06b637f44ca8aa886b7265459542cf877a0f0c125cb2b1bfa2aa204cc099049603dc0d6816903520a3c4cb81a5036a0c741cb8aa70b0a0f0c69840998132072c0af824902d20d6c0b481d9049603dc18e81ad073a0e5c6988aa684970b3c726816904960b3e0b480990396057c12482cf06b70e341d9857f1b760d1622085e6859f03dc04c81690396056c0b081d9063e0cd42d981ad0afa157c1ce82cf0a8215242a3834d090e17dc1a383b3072216042508653082a10cc31042cf859e264c16781830c450b3e5978dfd155902660d6816901320d141c784a106b60b3c0d4435b871a0f0c1d981cb03aa159c5938c3b036a2a94699800914310d1604c816901ee06b41cb8c3b12fe07542c283b307820d1462886e103a22e621a2c39712fa260419a85448133026472681690132092e0d281b50b0a160c1d983c10cba264c1c980f7035a157c1a28aad035a157c07b8393068a245448b831f02d20cd41ad847f19ee092a1a2c3471cae0d8c1b0824b8db210b42fd409982d203dc2d981ad039607540ec8b2712f2092c1c6838f0ace0ecc25081b5082a2a9421684291a7602642fd424b873a06ce6fe8aa481ef06b40b480f7036631741de8ebf0496313a0d9c1ad01ee06cc61f8345189e0e5c75f83b3068e13bc1a68c7918d50d160b481ad01ee0cd44c4898d063e0d144bd8c6b1c9a16141d983c10a8b0d1c1ad834d0bf215121a2c31f02d206b407b81b3187e0cd44c4898d0396056c0af816104920d1422085e50bce15fc329838d12f631ac2fc835a868b396c1a48e4918d506ce0b481d5035a03dc0d98c4f072e39320d9c1ad01ee05a40ea897b18d63934741839302d637a450f41ad82d206b40d9834489db362c0ac4345868a16cc0d885e2868b0d140d881a50ace0e5c1ce81d5156e321c27683bd02ce11047494345836206942b38397073a07640ea81cb034e0a3c1a285b316762adc0d880070aca28ac31488fe836706b40b481b30362069449a85b31332110421a8412926b06c42b3839d03b2075449a8995877a0e442508167130f110468e4935967a37f455c48ff9a66349c1d98ec50c4906ce0d68169036206942b3839303aa06cc1a2c99908820d146dd41b3800e10d42d984150826366c19684b708aa23fc1b085fa835b05a40d881a50ace0e5c1ce81d903aa069c14780f7035a32245a58ac90066368466383bd1c1a388c5db41ad82d206c40d28567073a076407b81ad0366073e1de824a83672d646fe8ad6835b05a40d881a50ace0e4c0ea81cb01ee06b44cc815b088205840038e5b06920d341b3854914b106b66f48d0482d3) (ReplayFast.packedGroup 6 0x1f7419c8535062a04d42cf85a30afa15043188659107e0edc38787130e2a13244df86f50c6639347ce854d1f362072319c13702661e540938279091617fc375863307ca385c41c81fd0b1a20a22c5c1330262213a156c1310266162c442884f0266162c41d8131110a1d9429a83150b3e18c476e82b509ae15f409a87fb055a235c24582790cfe04dc3e68339024e210427d86590e261c543758e1707ca07f4468858d117118c6187852f1b590ab633f858b026a1fec15682770c6119fe09881330cd3197442042ad8b1636641568669026a1fec099883b026e1f340988885067214cc189812706021aec33f889b0dfe23347ce88a500361bbc46988930a9a18226ccc131110a04cc427c2dd10810ab6099858b107604c4442830f0a5e0ab415a88c7109e3b7244dc67f09123e8a449c5b90b8a3b7426b86388cd304dc3e682030c633e74452458b867204dc098812702660d0c31880ef05521edc2c5850d0a32144c24284890916225c446889b0cd2210443885c91c2e080c7d2885a8b9314cc098827704ea216c43b85c91afd21c6299831302621c5438386570bae18142dc85c51f4d19a6098813305a621022c5c1310c6203bc099858b10b621041a18277026e04c407787b70552049c32e82d30cd1162e098863101de0d0c2c582791b31213e2e3864a8b170a5c31880ef1f3e04dc09887b70672049c099830f0a6a14bc18a884f040207f440388710b16167c7d2857d0b1a223444988411e720fac27b86490cb222d47124fa78c722272427c1270c6203bc7cf82a91bba19f41a1884f01cd3e9629a83150aa2168a7d1c01d01cd3e7e09886611b333e7444d484f8c6204c40778343026e00543db484d8b8e171405d46698036080c3344631826618c442781330a5e0c3c324864b0e8a14d418a8d990b3d18c60988133102a0b441a1862905563e7c426827909160edc0998131067214d418a89bf108218c42a085a28c6304c4099881509f6197c09b87a1024e14d418a859f0afa196438787130e2a1bd470b85ff03fa18c441586eb0b1a0f944234f9f8c520d0c29a8315076e3e7c2d14fa18b9221227cfc339026604dc3d08f9f1216007400d88430aa6207a7cfc137026a3dec2a980289f3700c400d890a9c9b04c4099888701e220f241fc131026620fa3eec131026604d43ee80f10fd926de42680ef113522d607784d711390d0e0988133026a1fcc07787e2867314bc187860b0c9204dc09881330a6a0c5409a88410cba3e647cb88850f9a236441d87fb09f6135c7cd83390402080c0fe88b5114a22ec37085a30a9e15442c688d7119a2344245801d07d6017c7264339826620ec297830f0c16192446c84d7056a04c444284fb05ba04d43fd81370f9a19740938535062a3e7c1808e170e2a1bec32d85a30a820ce446b854d119a0fac24486c2867304cc41d852f061e182c32488d909ae04c444284fb026a1fec09b87cd0cba049c2ec848b11aa1bac2ff83eb07ca18ac466833911a20d0c4db4f9f826a1fec13b8279114a235c7cec535062a153c2d14f9b8a6a0c542be859e822b02fc13983d902293e6609881330c26183c45e4f97826204cc306883f907e22227cac913073a25a2110c2650b62088c2d882650ab608842f885f3050e3e547c9861d054213f429f831d097a057c29781e1062d3e5613285b10be2171c0ae82650b6217c42f98491104d3e4e1328f918b62089a110c29f1ede0b0c1104ed1862a0c3c09981371da13d067c58f409f1f04ac09781290f1e008c4064f8d850e17243044f8b86920fbc6dd4f89821603127c3c5ad1f0b156431346258ab2169c31f86249e1707047b583ab1e1615ea7c1c41901713c7616f814d1e3a052a7c0c2a104c2089a7bfc137026601527bec23f02953dee09b813500553de62d5853e9eef0d340b085549eeb04dc09880808d0b18ac2b442eb85d60bb43428de09ee702fc47d4f718b56088a7b7c5b5053e187a03bc3f300ed3db6141827b02b93dae0e0814c9ed312cc2054f6786de0d1a7b2c27b0295376e0008213040e020a23ec279091603946ed809088f311f429284789ec70c7418d850307ae14c42394f61891e11ca6b2c5b71ec6089c6b282e30246118c7b04f638b6e0b9c06a81231ec3140420b4f5f896610227aec5391eb7057c0ae8223044e0b84103828304760c5a7acc495091a0d227abc4c1097e13fc22f8dba9eab17cc2f8845b0c113d4e291852d07b506f60df81b9062d06de0db81bd062d3d461618df69e9f3cbc27785a09e9b36a427785a29e97082c7848f2f068d0cce19985d49e931244301426984d2057a7a3c44f080d3d160ae82e504f626527a1c27f02b93d061c483489e7f13743244f3d88a6033279dc17f0502057203bc20900ee029279cc3b70c4e169c3254f378b1e082c2d14dc18a0a370279ac4af08113cce0a682830291063e121818f02953cc6246847a9e5f0fec2d04f2d82fa0afa795c1e902bd0afe0a482bf02953ca61f683da9e4f17c42f984910c113c9614480d69e4712bc1c84f218312056a78fce4f0bd614fa78ec27d1e31035617380d50a0a049278dc3c307213c6610682b9062d3c5e0bf85549e2b0d0c1eb4f13826e04d40be80289ad704cc09a8d6a9e2304cc09a80b49e1f04dc09a80289e1b16dc2094f0b858615cc6fb8dd09e130fc42c6820b0b41)))) (q (q (ReplayFast.packedGroup 6 0x15f4303854f0a9a0f6440243b1826a04cc426422d826204cc0308841102a0b441a185b9024e0a547cc85c7105e09d435d86a90459007e098813300c2210429983130c0e0d0c07e8137026a16442a7854d0062179c1d8801b003e1f4a2f3c1310266207c077885a8b170d1429983130c0e04dc3e681350ff603f42c8854f0a9a22941ecc03100360ec648589090c9a24121a2c535062a16943008ea50b410a4e030829311ad0a660308131026622f2149c131026626da0e4c061026204cc464887901e220c208ac5ad1ae103ee2fb81710a95018603085b51f0a03f2030c69501f60454149806112ea03f42998313061e14bc3238971039225cc302859112ce17dc75088e8852704dc09880010eae1d7c393807f05250726030825101f90456187852f0762191c0e4806101f604544ba429380ba24ba08ac57d022a25c407e88f10a660c4c1a282930b221822149c1fd0262049c09a858b05320a4c3088803114223b4279805d07b2044a2c5c1fd0262049c09a888b0ffa238446f84f300ba0b64089862f07b309e41ec4115826225c429983130c2613c430688bb11120b6c02e81130d261c4c32d85d70c0a179a030c0fb12ea0c3c29781c90d2a191c03081150b1622ec30983448b1725b42948313026e04c41878535062a0c240ec892f010a0f5425789650b5e119420b411592da25cc3268115068b22ec30888c4822b25b44b9864d06260c3c18a830903aa257c0af84af049225942db8345082d01864b6811512e619344618061072104564b8896d0b62045446181d5044e09944af411592da04540ec8e74822b04c44b6864f0ca223c409381350b1622ec44287fb11b207f40ea862f022a257c13288c88b1725b430788c103aa3e4c4af40fb92ea0c3c29783150612072434a86471232162c309862d12da07cc326805b01f518b6187852f0d2a191c48c89750392162c309860f0eee03f429983130aae18b44738d530c0918b6098830f0a5e1a54323891912ea07242c586130c1e22744b880fd0b1a1644472896700be17dc07dc0fb12e5162e1498299026225c407e8533062604d433f89730c0a162c308862d0a1e200447485f70916259c2c881cb11e2049c18a830912da07cc700805b09f20f946ea458b92e603f4189830f062a0c2409a88eb100623b42fb82790d0616dc2c546838ef60c541848633026a200c4788127029e089c0ab88ab0036080c35e467f81fa16c433f8f930ef60c5418486328cff16c407e8315061218443bc822704ca18ce75281ee8bcf25b407e88dd0bee16444b342518b623a9207dc5d7026225d4187852f062a0c2409a86950c8e03ec14c860f0ffe227427d81130d221a4c35887130cb615f40f7814f04ca232c139825081f704c40998971110a20ec46c82dd09f6135c31780fa876325d4189830f062a0c241d843c18c9a179a0e4c975026e0c3c29783c10392191c2d58225061e14bc4ba8137078207241208646878325d409b830f0a5e1f343eb860f0faa1a5432343b1895e379c4b242ad844a37dc20a40fd855a25a407e81b11ad6256a0e4c1c90c2218343e841c98f9e184c3ec40fd81fa0c3c18a8d6b038d03f60e480370cfe0ab409983c1026e01643df87c50f220e4c16884f30d1e132c15480fd0d061a3408986310c6625b20e4c67f055a25a409b830f0a6a14bc18a8913039206d41d88f950f811a3e09b830f0a5e19244ba86110f8d19fe15683c10cfe0e4c09b81331f2a01640d58055006624bc02e81a48cff04cc1568969078204dc33f81ab036a244c37180528cff0ab41e085350a5e1a3c1d88ee70cfe24ba377c19302911a3e156813307820c3c18a86ef0392208c45888ad099613cc16882a91dce03ee08980fb0d1d1bbe7bf86e380663b9c497467f806628c47ba463187860e32287c50f0c61162e257896480c3072c09b8131076601821e0c2ad02620c3c29783c10c9225d42c5889d1112184c450458b82620f0415689750b1618c676988848b1704c4287c6110c1e227a1e0c535062a18cc2cf4061810a018207dcd5b01f50186030892e8673396c37142ad855a04c409989bf055a162c07a80f30a1e0f0409881330e7614d418a859f0c622064264865f026e1e3c09a87db0672049c29086810cfe203400e86ef102e3e7401883b712151bbe098813502661f6c13c80e68cff143c0988133026e1e3c09a87db0e7a3e9440b880504f2006c073450f826204d409987db0912122c406873d102d0f062c58131055a03d407981330e7614d418a859f0c622064155865f0afa04dc3c781350fb60ce4093850f07ca0fac408880d0b1a1cf44208809102e0b4c0fe82790781162e1568339026e04c40938133061e14d429783150fba162c3a6880b0f5a19fc3778e4d04f220a428783e51102167c2c68ef70afa2104435883f05b607f415a83c0905319fc15687dd0dde393424581310266162c40584cb024e20a42908279026e1eb400a868101cd20a625682ac8ddf19fc098858b055a04cc41488930dde26fe2788840912704c42c582ad0fba122443e873d8a6a0c5439e4829826204dc3d68535062a0fac43e873d8a9a168a377c2ad026204cc2c5880b099604dc3d687dd024e14d418a85210d02168c7ce854d10aa21f413b8fa28c670c3c297855b1e71162e0988133108219742c58137055a03c43ca873d09e6) (q (ReplayFast.packedGroup 6 0x18142e28848852b122c13c8dde852304cc00f81370f4204d400a87e2845b04cc09b801f0f4204c440a80e300c2042c047883b05a204d43f18127061e14bc30582950c8e210432e822d0526122c13c8ddd0cfa03be00a80e481c7023c0718133003e20ec0308131102a0b4409a87e3026e1e84093830f0a5e03bc30582950c8e210432e822d052609e43328667002a0242077c1350266007c3f181370f42005404780e30266007c41d8131102a0b4409b87a101fa14cc1898127012219d407782910526181413a8df50c4a20bc47982a506010a460998137003e1e8407180910cea023c41d8131102a0b4409a87e301fa14cc29481270cc209e423e8301017a02fc06082a7054a20cc4258825105e11dc2b7821b1a6d03be0998137003e1e8407180910cda363433a883b0262205416881350fc601842eb80ef052611f40878657108103be0478133003e20ec098881505a2049c13a829106020a94077429182660184098866884eb04d4099801f0fc609d4077c291105d023e0718133003e20ec0308131102a0b4409b87a1011e142c0778841052e0bac048866d0552363476342eb826a04cc3f18137002a1e82154c0ef0266007c41d82990556197c098881505a204d43f180fd0abe14cc18981270cde19d437f83010c6e09e42dc860505250a5e0988133003e205409b87a1062a0c2402d805d105607cc00f81330262205409b87a100be211c02e858d105503be099801f10760a6c030408f8266007c41d82990262018404780ee81ff04c409980610532007c047883a81df04cc00f883b0556197c0718131102a0b4409a87e300c203f42af85330626049c31d86fd0e0a1c1c6c68e1704f209d4149882f108213ec32b86eb0bae12147d0860481c704cc00f883b0262205416881350fc604dc3d0874500c203f42af8533024e147428a83e910ba15dc2b5857305320acc071863b0e0e385c13b827304f2207c41982930a9e3c7a071c061026204cc047c60f1081007e030808f01c603bc14b801e81df04dc0988061011e03bc3db80fd0266197c44e85730aea223c02c803b11dd038e09b813100c2023c07787b701fa04cc10088070aee223c2ba88b505320aa42af850f0dd21c1434580fe803f04c4030808f01de0aa41a1812702660c3c297801f0a1a144c242848b0912225c149888d0b92210470b88710c163e642e28646803f04c4030808f01de0d0c07e855f0266038c139827904ea21ec149887710820a4414c88b5076e3e6437486fd1b1a0bac27a88990bda007a175c08f0cae175c00f429181fa14cc187852f1bea171c7c3864681c704c4030808f055203f409381331c2e1aec3838d5b01c60a4436188b509aa15cc42e429180c2023c0778131055203f42af850b052204dc0988061011e03bc3db80fd026615d46f5880685230a64287863a81c704dc0988061011e03bc3db82a901fa157c09983e910ba15cc2bb8299100e00e477e408f80c203f409b8131024e04cc29a8315026a1d9444287fb0f9a1944071829105d60a4c245808f10820b7417d85410b420cae2ab8f78811f04c444280610266213c17582930cc20a440718651026e1f3407e855f024e04cc1958e17011e1c1c4578039125201642b9829909ae18f2195c1350ff60bac149848b0cc2038c32881370f9a04c4442806101fa157c0938133040222bc33f85770532233c42084d70c7a0fa427d86c085f719842af86f30bfe236437d85751c2e080445742eb81c604dc3e681350ff614cc18982eb0c12209c2a688a50062006c48342eb826204cc03080fd0eca18942c588408523038c32881370f9a04d43fd813100c203f42af813305f609e413a8293118e0a442e382991aba00e401d88af0aee2172148c1350ff609e41498277114a14cc189882681c704d43fd876501fa14cc187852f0b720bac46c864701c609cc13c81c91e0a0a4a071c1370f9a1a0c45782010ca2018409380e30a32144c6f5868b1b320c02071c0fd061e14bc2dc82eb11b2191c2ac81370f9a1a0c45781350ff61d940308533026204cc33188cd01c61354268885d11a60cac148843e81c704dc3e681350ff61a0c4578663119a00e410085b90ca204c444280610a66049c6f58dcf0d0e1a2c00d867d114a038c6bf810d0526198418042eb826e1f3434188af0072080409a87fb0262221403084d70d120a4c24582790de2043417546898b7204dc3e68683115e080432f8651026a1fec03085330626049c3048d99104e153445288cd04ee226c18046838b72194409b87cd026a1fec098888500c203f429983130cfe0a6432f84d7011e0bdc10188a5104e15dc14988cf09160fa401d8de11ae61a1c087867d01c5023e09b87cd0262221407e85290a6a15dc46783e900761a0c333808f00b6017402f88b911a216341ed4683826e1f3407e8577119e194434480fe8cff15d407e465181fa0ac415a88af0aea2362327c63d07d21b02317c133026e1e8407e82010c5b15d441246018ae63e5a1ecc0610bce03f431285b90abe04c4099813510822134098813310160b7427981370f2a1f742998313026a20fc7cb84c90c6a1bf46c686570cb2175c2be86070a9e15341ec881c8bcf03f431285b900c2157c2998313026e04c4099813501e603d43c787db1082184c27882d30762206415586370dfa363432b86590bae) (ReplayFast.packedGroup 6 0x206426482ab0c761c1438386eb1c2e0fa4100880f0aee201a01cc01d003e01840798131026603d407e8039098e00ea01cc0fd00c2007c00e80f301ea00f416984f10c260224098813502661f6c13c848b0cc2049c18786bf0a42363434086570bae17644098039026204d409987db026e1e3c299852908ee02f4077403d826604dc098878f07d200ee2b9880e807316dc7c282ac803b007c098813300c203f400e8625007a03c43a6884109e204dc3d684cb0b7202243ee848b0cc2157c093803907260fa401d86eb096a12c4382892b137618d402c85a91aea20fa01cc01f00c200f40788131026603f409b87ad099602243ee8279091621fc01c8131026e00543d6403d803e018409981370f2a1f7400a81310266018407e801d1082007c40584f3026e1e542dc80890fba09e424586610abe049c01e808b05e6080441085770aea20dc327883e811704cc09387dd026e1e54098880b09e60b7404583e901c6180441b403d80c203f400e8625003e12a42528de713750076099801f00c2023c07884f301121f74245866101fa157c098812701fe024440e80c30a421b9437586770d021b3c382801d104200f441b8573021a043c41f401d81fe04dc09987950fba09e4245855f06260c542ba883f0dce20b40a280e7002600740d08551106900f609b81330f2a14cc29a8201007a024c1d08013003a0c7c41a85510711043607f855f026615dc2b982b30c7620fa061c01f00c2023c0788133026e1e5404487dd04f2198407e813107d220dc2bb88210402210416e80c301c5024607e8061003e03c407f813702661e5427980890fba09e424586610262049c04883e9106e15cc41f810d021f1834420410d81e204cc09b8795024e1f7427980ff01220fa441b8573107e15dc159801b0406157c071863b021a1c0c33e80e481ff04cc26484c7107e15cc41b40918036080c045c08b0a4219dc04840e3826e04cc3ca855f024e14541f488370aee15cc159883f1c2e1c1c31d408f8112018400f87dd04f2122c07e8137026204cc3d6880b0996023c42a801b01c60fa443f80398aee201c15880391b9d023e09881370f5a018407e8133011e0804403857710fe0fa4071408f803e04c4099880b099604dc3d6808900c21f7413c848b0cc203f42af8127108213c4047887d0aa2030c07183e907ca21fc44085770ae63c24403883f10d60ac431d82db1a09038e030801f026204cc42080c309e2202c26580890fba122c33080fd0abe049c187852f0dd61c14374883f0c8e15642da862681870c3c297860b0c8e3e5a047c01d07d60ce2044c01f00c214cc1898131011203c40798887011e209c047801f00c20224078813101e6221c26580fd0abe04cc29a83150b720ec4420883f09e23e5c15a863d0dfa363406182ef0cb2153c2be85a0818716e40448061003e03cc0788131110e0ec441f82b5099603f42af863d0dfa363409988411f2e13c404785330626030c17686570bae153c30340c38b720224030801f01e603c40988887076220fc15a84cb01fa157c31e87070e0a04cc420865d011e049c70b80c305ae0722061c65d02621d3409a87ed026e1eb42998313024e0c54184889b1c2e21f416d855310d6181c0ab85a50c65023e00f8061011203c409880f3110e04d43f681370f5a03f409988550036023c31283b110823e5c787890a811f018400f808901e604d409880f10fda04dc3d6801b0406221c3a680fd0a660c4c09986050c12023c0718093007200ec403887f0af215c429f883f0bd617a42d6850f018603744ab40e3826204dc3d683130a66182409a87ed003609dc338867d0a9a043c43e408f87d6153443e4089803e018407e8533062604dc09980e307b2023c304808901fe1f743ca81f502220fac2a68834822304dc0998795103a006c1018111012107d609b81330f2a207400d813110160c4c299860900b6042c02f88390a5204dc29a81350a9a164401883dd11f611c41a44111826e04cc3ca881d003609dc18985330c1219c433e854d106a043e24480e681ff0c4c299801f07b218242a0806101fa04dc0988133026a03d43c787db100a09dc101801b0a9a1644018880d120a12241f580ff0d3a05dc0878e5d0121043e0a7813102660c54184805b03b607d440440ff826604dc098878f07d604d43ed84890a5214d433a86cb01220d7402d8335078a0f7440840e3826204cc72680f5102d023e00f853306260f643024089803e14cc1898133011220f41ec88268113007c0308533062604c409980f5102e179c413401f81fa14cc18981370266007c3a287a1011e080c40f80890526209c2a783450c0d022607e801f011e018409981370f4202243178299040220942bb884509a60fa42b682f705fe04c440a81350fc61d142af81270916038c07280bf021e20cc37587050dce20bc10d853e81c7007c047862f053204cc09b87a10402209407e8577108a134c179855f0cf61bfc07f863a8117042c088867301c9022609981370f42080c40f81fd1056080441281350fc60c4c29a8315002600740458089108615440d0819f0b4207040f4890c811f03f4099801f011e20ec07182a70c59038e098813300c2007c04780e3102a210432e822d0222042c41d82d1026a1f8c2998313024e0a4414a829304ea1ae46ee8d8d0cfa195c07285d7090a))) (q (q (ReplayFast.packedGroup 6 0x1e9c0ba827f049203a405580ad0d1a36e43d481a30f5a0aec6db8107045613a43d8468d825204bc3d587a7025a1e940a3813b12b224c47c4894a802304bc094871b002236443d8463382762622008c129025e1a343d682bb043205d413f8db70cb200dc00980ad0f6618cc3d48011045704bc09487b30726009c0c087af065a0c8449b81d313390046094812f0f561e9c17c82f50f4a04ec11586ad064e0042319c1270c651a3632c812f02521e9c0ba827f024e068c3d481010c6519660ba82c50cb218e4022868b825e04a438d80028d1326940e989428c73145c17c82f5025e04a46df8107015602b43db84eb0f561ecc3dc85bd0d0e1eb416f82a30c1618e2343c5bd0a2e0be417a86110c73370c31c4175825a04bc094877f02ea1966162804b0d0e14b40834175825e04a4096877f05fa0be41788511024e004c3f386890fda068c3f48db905ca08240f981ed0fca15f40a78255062e0b043f5813b02ea1a6473d89590e1e0a6c32c87f48d1304a4096812f0efe1cac10c8683007e000a343c04b1bf11a0e71f80b68ca30134328468190e6217c42b867f111918f61ff863c8cff04ec337418b8316052231bc5ab047e18da217c2c5062e0834107802886f710bc31a42d984fe0dea089c2d9022519f613d8db48cf716ac7ad467983be396233bc63f0ab2187a33ac2590466088a134c1e704d1139605980b709ca041a339c5ab04490dee2498dd88147028c0ca837b006119c633884b1096a3372338cc0b095e2ffa337c66f17d212bc5ee466f896a3622334c239043d199e3338caf096a2fba333c4af09622fea20ac5b70829199613385f281bb3bfc234826700c202bc06e466384661972330cba118fe114c631448584ae08cc10f408380fe1214041465f88a231ba32ec5b70445195e27581068ca313a4083464f8d4e1c52323c0e901b118f610b80a48c77048404246379e3a089231ac5a9082918ce172820b062d18be2d48433082518b62ad861c89df0e641c7428184f60a042e7436986d213ba312c1d303b232a2307c4f91c550ace24682b28c1b16bc1484609877e0bb21c4ce39071208547a646018c7e18722ffc36f0aa917ae1fd86e08bd33d9c0fa836f0312140c2aa849108ed131e7b3836f0312131a2f3c3bd0679177631f8d848bb3113471745cd8c5206ac2bd454d8b4e15322e4c1b1034d17160a5814d02f606da135c26b03ca057a062c129025a03121fbc3f70b89171e2aa85c5842a167a2dcc17f0295164e2598d448b17064c01c45798aae15ea2bac44f1a39133e25884cf081115ce1de8bac8ae30ef46a344c782b601dc01640a78426029a1c4c3d10696131c1a3848f0b260e222b7c23f1ed515b60048a268abf00bc01582130331153e22883c0876316441d8454d8c7e174a2a5c10b1ddd14861cc8abc8a3b35145f24515895e145228cc16302a514567218e828a2712bc6a2450f85363532286c3d11c720ec42a8834689f73c4c27d450b8842116a27dcf2d133205f44c6815d029608141728f6d062d13d61e88f66890f121c0bf814b1e8a0522279cf6d132913c62e985cd050e3c0a26bc4b11c8913560068aaa89a706c40d243cf879e0f2c29b446b88d60f3c6dd44d1878633b2267c327071d132e1e68dba89930f0c2c243b186960f440f48f2b1c72131c1d88efa898f0d2c1e881e91e5638e477d8025068d130e4d68406895b0dbc72044a785ca07b222dc451080d041608280ba8893116c1a4439585021822049c2e3024101ae6a4838d094e12b41ca8dc500ce01ac22481fd012619dc29044c187263852254c44f1be112960c48e3883930e5c1c78ea908060722245c6a103b905b6210816c89133b3469944858a0e048207bc3b301ed11f601484cf005d112e14d8ee0887f114c74c43eb84923caa1f4c28f01f10f960ec81a885df0ecc17743dd839607421ecc44f08150ec6109834287430254014436d812a014a1a9c44f1d510d167178be48687056c0af827d03410ce620c840886030e4c22542ff86a60cf217dc5230a5a0f5217bc16502e228ba179c209062d0bbe0e58d3285db113c1a042eb83d234ca16ec44f067d0b5e12a815e85a7148c295847485a313fc71a42c781d237346e080d685273d9c0c4829302b50ad60b2816313c90846108821700ad0ace249848f016a00fc01542b1850e1822156c133026e014a155c18902b90aa616f8298854f0e5c222425b84b63c940ae429985c2057a14bc18502b9040e218810301710a5609a813301650a4e10583f10b1a167a0e1c45506da0d220ddc1c303760c5a148c265044509e60ea81d084ef0dac1a3427583aa3b0a138c29b1a35094e22a8348845b1164215841284070d442a2420189423bb20fac36f069107261cb83291d7e0cdc754419d876639fa0cdc44f1c5d05161528270822309f47b2410f8ab635da086c43d066103fe0ce8311033503f62d685f281eb16dc6b640f3892e3e32078c49b1afd03be27382c681cf16dc11340e58b6e0892071c5dd0a95030e2508441082d024626185230981023e0f0815e811703a46e68dbd01ad0226229833e80c316c41338222807b16ac2e8403b840a07b201cc1c10291007e07282530d5e19e200ec13102660184420808900c2007c00e80f3026204d409980f50fb609e424581370f1e198407e855f024e184c27882d30072) (ReplayFast.packedGroup 6 0x84039815a80cf0134008812b025e04a43c7873b00ce01bc001406782560044094803f025e1e3c0108805009a027404d8f8f0e76016c28f851b05fa0be428880131012032c3698067018a175c092815b00e20352092c73b00b60d74366869f02ee07541e380d480cf09fc2a0812d00ce168440988110afa0cdc1e340c5825204ac008804d025e1e3c39d80c501ab3b2440840c581961c3c008812b0252202401f812f0f1e00844028f8f0a3e146c17e82f905e21444009815b024a1be42fe8817018a1b3434f80d4818b0d7406283370bda204a092c69b01ab05dc0ea865b1035032e094812b0022013406a88110196206a06ac12b02521cec0978ec90f1d019e39d806681971b1c37a8011025604a4404803f025e1e3c0108805009a3e3c02d827f0a3e146c17c82f10a22004c0ad857f018a175c32d87110daa0f1c19b8813025a17b42fe8816818b01c41ae85410a86205c24f8e4e80e309fc19a83371026034c249847b08f209bc27e82df082a02bc072406587323b62026c011025604bc094804d00e218f43c7404d807e013403282e7019e141c0924065809a00fc008812b025e04a43c7873b1f1e0084050809f100a0194033c5410a86205c2d0849f0b123c7a032c12b002204a401f812f0f1e008404f8f8f009a0ecc0098065029e129c40481d303aa250403389371ce6371a033c94712820ecc2c88ebf0d1101960958129100a147c28d82fd05f205dc34b869d0d421b2c1ae833503ee04ac09483b305fa0bc4097857d0b1a202403381dc809b00fc008812b025e04a406280d500460d1c0628065025604a4008803f009a204440980d3019504b62a08543102e17b478140cb825204b412483bf019624b2032c03f009a019206ac78f01aa1e7a062c4411b7600fc008812b025201c47c78811066e019649d803f025e0044094812b0f1e008403281cb03a6056c4d04071807e013617380cf023900fe096812b002200fc097877d0c7a04ac096812f00221df439481290fb600fc00182e70086048c3ef85010a0e1f8c1c587e0807f0044095812d02521f6c097877d00da1ca4001401180220b9c01f80710582049c13d8317009a026c0918523020d01360268011058204b4097821905ce049c13d8317028210bc09d4071809a0044096812f00e2051c15d8175034605d40a382bb018905d60a382bb061a01c4026803f00220b9c096812f041e36e40ba420f809a00fc23e41a38e2e04ec03c8002818b01c402680c5002105d609d80a50a4e048a0a3c04d007e13920a0c20700510316039806d025a031209dc7830f02068c3c34071809a00fc00882e7024e0b14217831102220712026c127002200fc02682e704fe033c0978ef9023a04842918501020e02ac05682c505760b2420883b71b3e01c473d80790e02000c38e87270e4219fc38f407180220b9c13f80cf007e048429180ab020e0aec6cf82c9058a0c3405685070a02149c093804d045e06240be813b00e237bc2d0413b825e1ef43e287c30f7e1a1c3e3407182ea263c0d78926809b033c13f82e70042047404d8073062e36dc160822e807f0044173803f019e013404a811c809b004401f80cf05ce0484008803f019e09fc1738127025e14042838505015602b4080811d08220c5c6928d330e46376c39287270e4208140a684030e3a18cc38f403f825a04bc01f809500661c5c001403f80220b9c038803f009a048c2808507000604b4399873907161cd2062c0c500061cb40d1872e818b1cc4001407180220b9c096812f0e2e048c00185010a0e011c3c6878b07161e22025c2e505e500460388011018a04a4055822b0d160b14107804b0042361a008c071025a04a400880ab1b2d0046038801102760254345413b80e2004406280ad0d1602740118141035604a40108023028e0cb417a813b055e0c843a88002855f1d4c001413b8e9e000a062c071025204b46cb4071802204b4093812f025200cc06280710efe026c03787e903461fb415d867d0d0501c60628011027601bc13f809b1b6e00cc04e80230282008403881ab01d203ac05580ad028e0cb40ba822f060636fc083852309d60aba17ac91b035e25f2157c3b70252098433980e5044a11dc30286810a72357c2aa857b136a26f41a889b0845f36740ad826e82eb06c40da8914827703140d58011006604bc094817505760b2416087ad0f72068c3d480e902761c040d881b5028e245209dc129025e1eb40d187a90f560be417a80e9015a1c043d987a50b7a0abc09d87031af208ba0bac51b0a2e0be417a812f0252041c05580ad09d213ac3d587b30f621ee42b085bd055e1c0c6bc86df045e109c09d83210f4a009c3d740c5802200cc096812f025203143bf87a7058a18e2062c011006604b4094809b00e203141628051038a36fc0ba87f10fde0e2c3f94175804202ac0a540c580220274019812d02521f9c01180c5028313a41d780ad06610316094812d0fce0044019824910c20314074890f07320cbc4a74011825209240ba86590022008401180e9015602b40a38325007e050442f88630ca20cb443083211236002c4be465187f2194418680a4828304a43468141027a214a346c0c512950c9632c8175002200840558147015a008c094822b00060c643a987470e9e1d2c09d832512f908ae3a480028023004409781290cb2)) (q (ReplayFast.packedGroup 6 0x18e405c421b8432086c30f459b8ab63cdc2cd89348ca30d1c6dd836308da0a52327c289033d0dfe074802f00520ff41bf46458882179206ecd6501b918f61ce86848c730af432b4637842a09f409b40ed804603b20eec65b0c9e07720f9c303061a07ca104c209014918ce27f83da8c5b0b7c1844015802a05da303c5a9086e104a2a8c2150aa23cba294c483064236521bac3750661127e2948a93036a2f821fac4e107ea0a52146c49f051a18122d2c5a518c206d455445a5836206bc56d40f18aa603c430385a50ba518963128b3e8c230adc1708136879f098c1e74299829a052c10f8299061117f60ad815d029605241d7c2e5075d0f8e7b682630472050406b41c387c6070c14a845f0995175e0da8e1f0b8b18440d345bd801200344e2458d8352072c6f745898c4e199a206c40d0ba515de28284728ac32ea45d9844d1755150e28280d708f10f261e482948a6f0eac6e8453587da015a038c071024514ce0d78abc8a5f06c46174529835e06c454f452389fe36ea28fc0e90166011416284e48a3700046b045018a02141477641858302061409b44f38b5a39aa276c3ed06e20cba168c41305a2105a20dc5a90866106a262caa300662c92243c31d0a3510ee1b7802c884f0c2c14184e48847123423944118ce20e42194c3510651100e3b3853e802b005431b43cf802a19ea1d7c01509e5012e00a804a845f005411742af802a0aba0a0c01502810cde00a85c4864b00542434317802a0f3a0ddc015037506de00a81b6837b00540de4315802a3c72189c0151eb90c3e00a8dfa8613005478c42f9802a265217ac0150d6d0bc600a86d8859f005474342ad802a1b1214ac0150a6d04de00a8316826b13146ce4133895e0e3a098c2671f2103660a48577065d01560dc82150291007618c810e80370ef470240158036007421383251ad60ab409b841105e20b3c00a8319026a36bc2018f1104820cdc01582f5084614fa00dc2ad0a5214bc20184bc802b0ab420185290a5e04cc09b8325062a10446b584bd003a0c2402a805b03da03641898535026a0a5405a824104320cdc0158197061e0f6c09881d3002a006c1a382f8861f0ab474082f080ab35ac19282ad026e10441d5805501b214cc294830f0a5e0c5409a83af12662514003840311f224fc6f1893d08ea113c0e381b1125e12f425888b2875f35ac19282ad08220eac0198ed082630154098895f134e0f0c08581d910d90c966b582ad00aa0c4c09b830f062a0c2409a83250016001c47b84031bc63dec49282fd08750c961568313026e0c3c18a8309026a35f400288fd1bc610ec1568403131601547bd82fd869a0b72156c5350a5e13b41d783ad064a0ab417e451b8b6635c2288c5b7086e09042e944ed8a2204dc099832500b213b448e4511801a1444208c1370266104228bc4a109dd1446007851089db002c27645119ad6245a276cd6b12fd13ae0d781a488470c9418a83090ab6108c0f942ad80020ab225dc5590d65015606c84bb12220154178813702660c9402c85350a5e25241c98e6d12aa100c1d68559059e000429f44bb81b235ac005894c894f0d3419843378a6614bc6bd4015802a0cdc0ed890488fb05940a1443b9246002c4c2442f87862eb206cc0d9003a04c409a80d7084f086414a4337826e04c419b40d98a5214bc06c84bc884700cc15642c984920a3c0734055826e04cc15682c900a903660988133026a0362208c32500b1100e0998135086a02d21e3c55911b50d760e98150803307647004015826e04d400c87bb002a1fda00cc137026a006400b878485f30efc17c89b8803704c409a87f910da006c7b94337916e1f2402f8868864b35ac192401b826e04d43fc87cb0036228a192c2c9062a0c3c0e281c7026e04cc02a800105fb0bc42ac82cf0a7d0be61de83c31279036606c840d01690bc6294852f097e0bc217ac313062a13b2179c5ad0c590bc600e830f06120a8a167c529061e14bc18485b50b6e12ec151801c859306ac1c981a7051e3a8c00e42af845e38646d28536845f10e421d8536845716c4111420f8516068e106819e82ef16ac16741758a0611da0a3c4971cc900f621e803c828304ac0af82e9062d01de03b803082773bb420a848d0a0611ea097c265025504b6322864b096e138c20a412b82ba081c0af41298302049e0ef815a824b078410a815a81ab0af415140cb86d600b2062c491056102a62d88290813b123c68b407b842602a203cc5590ab6188a038c2e701b6047a033c29f1c35013601f8cf3096a303201fc4b1095e305a008c12f0256004401f827f009a019c17380cf018a1c64038802700061e5c03c807b1df61e6c6dd81210f3e0cdc28089611dda1e8425889b280e3019c173803f04fe033c0268071025e004409580c50e32349413785d70a36145c1788511000600b403c807b013a1e4c77d879b024207543cf85230a4e14043d087a30cb61c3436e838b0f32369c1d7879d063e100c21140c58256049c0108023012a026c03a806d062e000c18d831d0e7e1d0415f80c5066e1d0c282849308e90316490800b130501c6097812b002200fc026806700e2053c0678003013b0b9c02d851f05fa0bc4288812b025e01e403d806d0f263be4090879f0f36140477687a30afe077435286a30dae1c441e3865b089a114c4a940718e32) (ReplayFast.packedGroup 6 0x1bc60078cb68ddb05ac2a4417b836a06c4553417982f205ec09b46eb8632349432b416992f205a470e41dd8afe0772374cc95095e3222067c0cf00fd1b9e0d88142892f125c78640c5818a17c2371c6e3005d0d760b2835c820b08e4218810487bb0f742c746418c823dba091c01111e901b60748583005e084c0368199060a048a372c1d31dc51b8e0758174825b08d43674067825a0b0c03346df89e60bcc14f812c8caf090432b465b889a3da20c0c1810cb51b761df8d468db3113c066437f845a0dfa36bc3a50659170611485c104351b565bd83bf19f5055e13e81568da70b8415c862d055a36c2362c3070d89178e0c2815a80a7178c02946cf80ce36bc12a81368d9b0ef470646cb8d2e04dc11982571b5d1b1e14d83e486c70a6c76a425386c6094a362c213010511261b18448823f3c1c08f85071b751b0e1448f42875307cc1a1422f845e0a541d4832c8d83001c4fa46bf85c601fa05dc3931cd9014602880ba87ef0fdc2aa46ad8d7e1ab459d46bf83a6076464746459b760d3432245cf8b9e174c24b8e4e8993076c26440e386ae05ac07142db8a063c520cbca7b035e2cb20abc20702ae065a139c3510652267c19f41dd85b6077200fc273003d029629880a48d0309f4340465986c619622bdc57b029919962d886648cff0c1433f4657887a195a03ac50700e916f600785bc8d7b091c18a409d87de027201ec241007918b613e862c8d770f441a3448d89b612321fac49507e9029e7798551007100961fe8025014d1ae67a5815a8af705246e8832f1ea215ec2ab85508d37098c06d42d38be617c4169869b0a0a124414a46b78776120a35ac1cb1dbd1ac6281858e8d5f0fc42c746ad83aa2d42354c3510d4f05944bc46a596e62ccc5a18b0f1ba62df231ac2e30c4d0b360d88aaa828b0b340a245618ac218d4650844f195918d62288453192d18360e981d91961051e0a3860482cf0b3c0b3454d85c20be2295c2410a9900661e2801888d3099c234847a89871834132863488f716dc2f9429d89fa11ec29584be84770c6c13385b1053a14fa11ac235047604da1e4c1db03a101261e1870b1e35010e3518d25160a01145d38e4717520124767834d065e010c19840498d46000a021c04900860534059c0af005501160068a87001e2e5c0228d2b175d01160078b97047a003c5cb800d150e00244f986a3029a052c2618bab0206349458283971cee31e45d48bb11b42011405c80b31eb2009c1a4834708be0f22261c00f172e05340068a870d46349458283971cee2ea46d084c3008a3e0a12cc23504b236ba351c31d17560c645d384cf17051a860198095010503660c9837901b11a7e2578d488c27184c2c34529863a16bc75240a586ee3bd407580a5030200ba03ac31b00ea0f5a1f3c3e7099a14a2241c4cd09061b9436786ec8d3b16dc131863504451a6e293853108e903ce24b80f31c9e088a300c5a70ab2180234cc65d0c6b186c07345d1886618d2107c2471aa23df410785d08c370adc154812b0c351a5e11c80668d270c4475a82150aa910b622f842d0529186e7b68136881b16a430d840c8d231174237829482eb0d240ba83468d1316dc240467981d2035a339cdcd01d214e42a18f610661198e1e683c88b730a8c10f44e189c20a52292c24100c1116e1208f70833708f42d8819b047a367219bc2411c1219ca054c0a9066e35bc11e85fd029a0a640bc825d04c606f46ff8498866f02a4148cd6f047a0cdc12e829884d7040424c42458b6e0d6a0cdc315044502a600780091406066c12280a9001e16f40198009143a27741df826b14050916122800f001202a42de8a03006627741488dbb076609ae75f826a8523119c6b381c318f22892135ce051446121c5144245801e002405485bd140600cc4ee831f1442091450e826b0882119c4f8810b019a09240ae812b0cc60682135cf410a56149421586f6848b003c00480a90b7a00cc34489dc83cf042c6c940a98012003c0548a0300060c740cdc4cf143d02a600481e70b7210846d08245033602a422d8a54833716e4122819b03cd02a611e80a8848b1a442dc8da103ce1084148800913ee002419289fb06a23b2c7678a0113b209ac33c82448d23000c29e8d62848b35bc12245b9801216e46a7868f93f21a366b7823d04c60a62345c31d1a4916e66a785b88d0f13f425f45b99b420024525823d015216e4530843f14b1079e34582470b720a446a881c103560cdc3438da10012000c29d81e70d1a07ec4c08a6a8d1b31e452841e783ce394a345c0090d0e0c940018a670636294c344c3bf1d251a1e6a78291001200544f48a5f064a3ae45338a530cf235bc1a8854514e209ac122c337048a04da341c3bf18a10a4600680091b42272c19289cf06a2000c29e831d139a15144ea823d0521063609b81b7031a0522340c26f02f204da33fc30704ba067a33ecc210c32306a33dc3bf1ce63742037c18900dd14e62d886750152099409782270c22057a276c46509b3105c152c4131b763e2c27f84d91eb20a5214ec5390be5051615281450d6a0a72246c4ff07da0a521fcc1f512ba37a47b3848d09c2140c276829484130d94232834880df056c18c83791b8e00b41fc800300de010c104465b83be0562181c3ab1b8d07b6181830d03d919667ac83308caf16ac2e986730c73))))) (q (q (q (ReplayFast.packedGroup 6 0x34741de81d50f06177c2c3436186c20bc21a4c2a517ce3adc3a242538d02094a195c3191ae10a96238832b1812302c5ec8beb054a0e2c600834902ca39243ca438b981630240038a070f120d263bc8bfc854b0cac6048beb08e22f645ff82a517fa2fac5ff8bd9063a302460585b70692300c2d484a11dda11041a0838b0b8b06c42e285688b53352458c838f0a330e7439043499d4a173c60242a58a3230040b289a3170a0a9423383490b520d344bc8c068a33302c2db8315170a093c3a584a11dda110422a845f0a320f045038c050d9209da3a5c315170a093c28c8a071a963d9a195c32b0e951e6620c8f348f2f072c0aa432b801e0caa3cac51706911e4e50689c31d720d744ed478f8bb6177c4548f49114d1e260fa851788823a0a195c4710a2e10045f4866f06562f6c3bcc44d1d050cae18d8d4517ca34d45f084ef15263ae458a8f1b06562f8a28bc5170e951d7e1de81d50352184c1c84751882a0a7478647439a7a28322ebc0091405145e23885170f12003c2eb824917ba0c747608b151a4a003454945d78ea2003c5ee8be917c20c7469a85d715261d0c5ed89810ef11d0e3a18eb91d822c523a8c00f17ba2f7c3af8bdb06a23a6407180890ea1145e23885170f1e1e223c5c31d0f151e3e3c7876704920c740078be917c23b0469a87918bae1de4549478f84921e3c744859118391e3e007831d04923a243c6c78b17c5145e28b87888f1716dc7524789801e2f5a28bc5170ece0c7407385b7051e3a7c0d3849f001e1de23c3cd2516411de66928b148a2f145c3b3c00f17b9145e00785b7063a145a3afc5b70636145e75285168e87093c18a8b808b9f07541de8e008a2f2f8c0ea8d2101cd129e250876688e311c4253851717d62f643548c008a2f129c23887430b9e129c238800f04922f7c3bc831b17ae026476085b517c22c542ac8e5717ca10842fb8eb90b7e2a4c31485170c39173e25384710b9e1d0e5f38c2917f21aa61248d3c8b9f129c238875f0b9e1d7c12486a90e861d3a354c5590d5234fc5f746a98ab21aa46a147859636349454c46a986360c7460c8c0d0d52307a2e7c5cf0e9e09243a1c0991a7a30922e7c5a70c7e173c10c8676894f11c43a184a718121cec5f58c09049215642da8eb117fa11346c5833a894f1d2c007809917c21d045ed844d094e0d023a1c7430e911e0e7448c2c862f0c5c1a4447188e21d223a5c00f17cd11c63a584710f032f5c0078bea8eff026461244718e8611c43bc85b5001e30045fe844d044e0a3c0d4835d0016001c0e58b19152e281c4cd8d328ef32f645ef820317b511c63a184710ef211c43bec00f0e751de600785b5044e0a3c0d481d50b223012238cbd917b60d163a2844d068a11c429547438ef21d0a3bdc34d1d2d1de6007875e8eef026460d476788823bb23afcbdd0eaf121c3a247538e422c623a8ca03170211046e6474f81322fca3a6cd2515391d2e3a4831b0e9616d46b8873a8e971d0400787448e932f9c3a3c00f18111d1604c8be08e872ffc243873a8e830c6c753473f813230b239ec1b11a811cee04c8c028e73035c6e080da8e67029c2ab8f0a80a301440a64333848e354421e833284cb113c16e834d1d5904be13285b102ba04bc72381a1051617c237ec44d0df904b66c1812c8e63056c0ae81cb0492380471083c088e310647654027848e3544086802700a108ee238823a8e5f03a421e8241016d014621e80511ba1011e18c82410d2a10f405c82bb1ba2011c001472d813e065401441998b06066474a46ed847a1bb2246c5831d2a12340ccc21304fa0662246cda11b9a19e4236806c881f03a4137433b867e3ddc0a940a388b2105c36580e90145094e207833b04a612346dd468188ca117c22a843309e20d8414a4237846e04da18bc317068d0c562db82a588ce0a9476d423f8cba0c540724177847e16ac0bb85cf0cfe098c34082bd04491cae32e80e505be09bc13e827f005d0a36017828d0aa91ca62d784ec8ddb147c0a644a78b220ef45f143778dda3a0c717840717d22f6420c84a706ed1bb6220844f17021ca43768dcd14051bb6227872906ae0cf42f383bf17c62c5479586ed17ad1ca61338b808e4f113470e437786ee2f6418c85e70a8a2f8c0878be686ef1084204832986520e2c7494277852a198c13b437386ee0dca391c39308891c866928a9689d3186c11144e187da1382089c0630225011e2748047020d060e09b818304dd051e182872105be08ac7b881468e430c146ce8695028d1c7e0058adc862f115418b471d835e350238dc3bf164517be1b58294872b17bc1ca85f28e3306841828dc88e2f28bc52c8165143d1c0e2db84d8892b12542478f0c885b10b40b382d11abd192607787030c911c565b7862b16d5103e21985a9081d0b361668ae7035e31b2166c1b505991c4e1068e308e230424042470f862e33dc14a44f18b5213c4273833a86c30d84198470d8b5a38a21b9c37305291c2e1b289ae8e0f16cc25b86c88e0b072c7904703858605321d1c3a306e60cba380c5a91d491bfe7468e6c8dfb101c7388544882f16cc14a82cf08c6105a37bc29b0ded1bee2d784808abf0d9c6cd80af0abd1be6007800913e11bde2598616856316c411182b10be11bd611382b70445135600784d48de71bcc005800514351bce55380071391) (q (ReplayFast.packedGroup 6 0x5cc60c816502a6092433a80070456157c50541738b62119478684290729045608a809f01c60d2424f8173063216c44bd820904a20b8c18c80071d3e0bf422c89ef0a0a282217ec00b08410b8e030813104ce0adc14782a3000e0b8c33c8a13142e283c2578e06841305cc4bd85b1041201840988267056e0a3c15182e30cf2001c68d8a1082e710045f4866f17ca05cc5ed83190bc22f8c1288be11c0e0e3c147839302622e0417e832e893f011c04f4349893e011c4bd85b10632043c1a482098632082474f800b04ca1e121a4c5b106560c6408780610262099c114828f0be217d400383490b8606a420c81d512ba284224fc319021e2f8c0ea85850bc20ecc4c98bda822b038c04f8327022a16c44bd86fb1846073424f8c1a839b16a40e6442188422c9224fc5c5000e0e4c6e38a0a864f1bec5ee4115863216b4087832b022a1bec2e74209970e17845c741158632043c5ee8be3041217845ed409f893e027c08a80e3064e2f646058c010b6234f47418249088217ca24fc09f022a038c1938bd91816127c5fe8007140e13242828b84899316c4030813101d20adc253c3850545127e0038789140d0c9e08a809f001e2fa4152c133064e3cd208ac11501c6027c5ec82a5093e2ff4600816517fe0c740a9824908f611046e28b1900161c8224fc72917fd0a965ff8bd9054a0c745ec8c0b180606c42e28e9b073a1d4a152c31d0b5e3a9460281d50bc22ff423281f51c96281a08ac767013e0454071800f17d21ca415244219a4a2a8a201c3bf1b8a0f1e253839086532a7c74f8786854b0c745ed8be11d7e34d41df879084b330ac613875f181d0456071809f001e04520e6cc23183a1d7c606411597d22f743948bdb0ebe14a45f1409f81c60454201809e828b1aa422d413582ca06c40a88153039a11f40a281a6813f027c6018329036216b412c82a50ab6069c147813484b306c40058007152e281c120833708b6018458c8261034a082e0e586a0813f0ca42108c0102ca10042d68665013e001c005835d02a605445038a97163209240e58033012a01fc06282d2813f16b419483c70cee09642928001053e0a8409b800b000e2a5c5038337013e2c641058082884315642d68eb117fa16442f08c048807038c08a800f06510d262978d4118690ca62d68bd906922f7c1948be1072e00240068a03152610845ed835113020e342228b1507662f8c6938d3303c6166c6d4840288430c6c0878be303aa13240d28b151d72127a194c34908422f7c204866506522f6a332c5590b5a3ac21a4c3490cca2f6a348c6911b99108620c84210a562f92332c66517c23afc69a800907660efc1de84a1001a280c58a8be3152634cc74284f28ccb1644276c5e117c50d262d6831b1ae22f840048a0310ce3d9a08ac1150ba103160308267018a199208ac0e30692045418e8997001e300413a8c04822b2f6408a8be1072e13b45ed831d132e11145f144ed8b5a13b208ac31d02290d261a485d08bc30754696434981c6178418e89970e9e121c1a4474f801e0a92384c1631a6117865ec848717c20e5c18e899717c617842228bda8bc311940fa85d68ba31d9c5ff45cf98361cf460e4349801e300a152c73d1809038e15280e306922fbc2e78bfb17f217443bc8bec8ba32f5c31787088b9f038c1528bf91d6e1d3a202ce47140905ce1b2879481c705cc0718c3917ce0a9418c840518520e1c6108007142a18bc60a8d3d04921d2c5c98505889e3a0a202c6891842001c22c8a14871737441c9813281c705cc071840101220e2c1528319080a011c28280070b9e12bc2e885e1134610040a982490e962e2c6c78b908e97000c33c8dcd00da123c2bb45e182ca1de460745d181fe28245098743141a11340b2878f0bc1173e18c8a17182e30ac2a28dd3069a2e540ccc00300db0664036450587161014152817301c614142e785d10c5f0d9c3ca45d180161e4a2e7ca1718560d9c2468dd317291416003838a886704cc7458f34880b038c1c58173054a25ec0038433095e11642028a0888b31e644ae44338dfa305a071c38b054a05cc21980e306320e1c60c8c1f02ca25e44d1834d171225dc606815306ae0924505800300db19e46e6850500d90e1e27885b7086a355c786829d08b2118c25f852d1de2137c1968e27070d13c62db8d39086a355c7788f0d08be12fa071c2a502e60e2c21985cf09e23064606816502a6038c1278a0b0e5e2e222e7c2531c8e158e0038a0a8867173c2198689183e174460d862b000e282c6e383930ac517460038a0b060615ae0058a9a886725ec2e783191ef210cc0038a0b1b8e0e4c2b58c1b0b8b17141c744338b5610cc2e8862f12ba13f422084bf1de20cb41a68007067e28222e7c68918450e2e0b982a517d20e2c257851517b6101622685451ce210122d4c3191d4913c6219862f0ba213c4343438b97ba0d2634482a482e70a9418c83490b9e05cc614800b154234941ae8b2282e7173c1a482a5071605cc2c3877f02ca25e44d1834d0b5202645c6835d001603a45908ee9153d0e2e75b82a482e70c640b98e570b52391c1c54681800e2832238cc1902ca11c22e7c349054a173c4bd8c15088e2c8c00585df9bfa2a822e7c2a51d6e25ec18c849d071702641c545a9800e02645074587813230ba238c1731a6230721c5cc11185a) (ReplayFast.packedGroup 6 0x113436e8e8305f900fe01f8883170d094e131815f03960c646b482530352002c14786dd043e13141f180af0715094e131815f007e094c6098f2b0e7203a40038a0884a73c6c005878482e7098c772413588022f6c3378e0281f700f415380e3013e04d407d8c20826b00f415380e3013e04d407d8c0d02e62e242298dc5163a37f42b5417384c6057c22381cb163a13ac6fe8a9a826b00f415380e3013e2f7407dc43502e500f615380e3007a30e42788c210c5e2f9c0038a14807b027c07180fb007a25ec15381351c8e25dc1a682530d02001c50989ef08a21792129c26302ba04ac0d0830506160a8c242403d854e00f209ac327007b038c2d5803c81f703ec15380e3026a0bac278897b1846306c60f8c19036218ac2fb8569072616fc00384191c7a282a09ac2531c8e158c5ee40fb81c60a9c09a831312f6038c1938e4712ee0d3417180fb095e3c8c1cd83b3083234646dd40fb942e03ec6154327813e038c5f48be512f62f7c79183b30c8a25da189c22b01c50bfe2288e82826b0a9c0718e4705d6027c09a82ff0d1225ec4bb8a0b18320d3407d42ff89e2307a175c0e309e22f7209ace47026a158c129c70b04a504d65ee813517d10abe157846d09950b8e0038a12854f0a9c0718319013e070c17182eb17ce30545c9800b1542349438d82ec85d7038c04f81c305c616d4195809905fe3042171c0e3013e0a9c200831305c62f9c0e186971b06001c50a8367030a1b8a171c5b50656070c17584510b6a0cac4bd82e304923b92189c0e3035b16d40d686b2854f038c2da832b09460a9a17fc319093a16d4195873f0d9a0bae04c8b8c85c71dfc70e858680f31a4c03c42a78eee3082071c0e3041314e404f40e381c6100410482a7001e302422682e30ce2102a171c09f01c60824153800f03862e1417683b3077a0efc0058007180a2c6454b82eb140d0b660ef8654854f08240718bd917ce0d143bc8be884130824153800f17f90a9e071800f18120a9c28a8c0a854f1d0439d4273895e3c6a12cc669026d08260718bd917b62f9c1048be1072e18640998be884130c6c200809f1d4e19bc28e831b1d4e2fa42d58eb1079e3a941898b8117c609242a740e38ba2038c261809e81c7038c2e841c38b6a098c2748e2281c7038c3a441738d3a1d42082c1d907ca3c6c1e1861281c70414071809f038608245ec8c0b180605cc5fe831d0d3a2e142298dc5163214642e24173813e300438186990882092470e8173180d082608281c301c6027c0078be117d20e5c0048a0317be16dc104827317b5082634c824917be1c0c220845f08aa0f0470e8be317ca09dc751837a83870414071809f0386302c600820917fa096434e8b8484b30c7422986cd1b8a301458c87011e56301c1248e1c84130c743818699088209241e08e1d180a1c0460341c3813e0414071800f0385073611c8101020609dc24c41c397b22fa45ef869d1702070c21f8bda838716dc18e87030d32110412483c11d4a2f8a082c749090e1df43a240e381c6073408280e3013e08245fe81c31806134c0e58f211d79070e604831d0b6e1a747528b850d9a3012082c0e3020a07320b5c229043d041607181050e8d04560c485fe820b027c0b58209022a0a4c60587030d32110416c824904aa09741e08c051c6e04140e141159816027c18d85b70e063a9434c8441022a3012082c105026d082600780e282e7379c28884dd1ead05ae0b580e302e607360078bfe82e7121c63b8173181230c460a82a7186d05ce243877c82d7038c04f816b0e8219f20b5c747090e1cec24382930132002450740e3813e2f645f38bdd01c62fa40b58bdb02e62f8c3c58be1072e002473b8a03094a2c520b9c3bd1c020bfc0e58f21140505ae04f8bd902d60a4c054416b863a1e3404f8bd917ce038c5f487310312175a09ac31d0e022f8c38186990882045612483c081c71d5c5f3409f813e038c08a813508662fea0a3c3bd1e45038e04f80e30b5a04541958bf3026a2f5c0d8814717da001c26981a7140a072c14781311706113c176800b1b8a0ecc54a8d33162d051e04f8bd7022a001c2024135813e038c08a86fb17dd045604f878081ef0c6446d40d58ab6054c0a88249039603f407b858e813f05cc08a809f01c605ac24f80d50b6204d40a381650b620b8a0a3cbdb06ee2f9209ac319181e30ac257825907220e3c2d483bf184a2c7c1ce874c81ab16c41958319021e0734104816502a2002c0ea8135065100f621e803d04821a540a380d50ba508ae21e85370cad06b621e8241035a1a52104c4ed17b507365ef8c250e7a309a0b5c09f1c8e038c2d88173022a027c0b581cd008e001c1158742839b2f7c5ed8377008e2f920b5c16b008e16c433a80070e8609247aa416b8b622f7c501816b008e054c12486751ea905ce08a809f01c616c41938173039a082460c816505c7054c115c2490cea3c9a104c11501c616c404f8209045605942fc847b08ae0ac2115cc0f086a355c209844108c20cfc25f834d1de20cb2104c0e30b62045404f8319065608ac10482e300ce16c40d881350ab63b1209ac60b12d625bc09a42e380ce16c46138c0f0dbe156c250861f051e348c6a48d3a845716c4195873d04ea3092104c10f185907362d8841b08e2073460d8e9d0dd62c720b9c0e3013e045419385b1008e))) (q (q (ReplayFast.packedGroup 6 0x31452342eb889a02642038d470d6e0e3a171c03d00da002c15880710796003c0b2857305c600a604a8d25006616d4074838500521b2c1068ddb1d76015a171c91f12362b3c34b80e909ca08a41c7839108120f841dd80d50dce120c2a28ad2856316d40eb8071001e001c1758bb9148203a404a838500520854365406d86760ac418c80070016075c03882e31bfa2b644e581651a622b74397810f00d90b8e6928a8a80db053c6fe8d6915c22b644e58adf00da05941bf42b18016003c03882e3056208ec75c8a88856301c40078007075a0b8c0eb8bb504ce03a406d845b08ba0ac2171c071001e002c00383ad03ae053c1ba8eb905d62a241718ad302ca12341bf8ad0879f10241e5c4b100790dd60eb807119922ed46688a3d02ca0264074800b19962b1c0798ee906fe333a19dc4d70079031613380c4850311446f840799ece0dbc03c41d783ae01c414085b30902003c005807103ae0a0418e8d25000e0cec2d980c318ee2b3a19dc31d075a3494563836f0e0e0c5a140c00700160a0418c897b054e0c6424e833b039e297219dc3191b8e34941c9844515d10a06003800b001e2b2451f83751a4a14f475c8cc7079e1a5c140867506920fa409b86a119b20814260844485032edc75c8cc71a4a336c23c824f08a61d8c140842506750dee69289d281870ef468e80c307210bc60b0877a80f30f2c2d9831708ca0bc425b837b09c601e430e43ad8de63ae451e41d7807a01c4005800703ae0eb418c849d0ae610146fe89d2875b075c003800b001e00f403884b10ae610341d6841707b227d2041c1e30105105e2c88a430c32291c1a485990d950eb601e84b1066a1a5c2008361082e34942c883e908f210b422787750b32165c0e38e1509b60eb2216cbbb0c322efa1f4c6970b6a0fa2214c44d089e2efa20bc6970b6a1644566861915a619d41a4840f8b3204da206ca4506c20f645de41d7801e00f403881d712f63ae425686f283af001c005840d080a075a206c697000e002c00785b5158e28f41b083730b22332c30c8cd107d319d41a486a103c604da1b9c00f199a0c9e1938d3086c316d407483850d960654194c09b00510a0622d869504920b7c3cb86a084df0a0413742fd83a60bf2159c48119d908b604c8acc80e301c401e4145849e3b0209ac3bd072103066748cd51c8e2962051c44d1be101c6003800f014601c40a285b309022c1c1b083291aca0cd40a7857d077a04d40ea8d1f03ee07c41b980af1a3a03043fc40a3828a1c1c2d9822d082e0d840388d65074a11a4007800b01460acc4f589e9056a27944ef89c1086a1b5c1bfc34d12f1028e2d984810146277a1b0c00700e20514007800b06c227844ef82f513810d860078071028a0c740a7836107d2000c1bf8369169a1ab476143e9801e16cc1f44361801e16cc0a783e906c207d42438b4f08be1154383827703621ab40d243e989022d221d2cde70c0e1a54120840c80e301c40a2800f000e16cc24084871d3a290a17ac43505ea0e941784361890e16cc71483650ab60d84214842d0b3a188c4c943e78ab61aba1bfc5b30a350d7e18e810e80e301c41af814486e707dc0f886ad10d90ace18e814f0c8e0acc0cc846306e50ace19a867906fe09247084071856605140388369886a0d82038ce6900e20da4007814f0d5a0d7466f8bb907c70f0c705436983ea115422f870706d20a52159c00f028a16cc159830f07c50ace6b285b3029e028c2408bb503a6042c63b81f703e233341e1886c80e316cc76d846701d205d425c807082eb119c32340a38e0e16cc07483850146191a0a2c00706fa05144f1800b14f6003c5a5817516b20acc5b281650b6a0c641bb815316d20924207810f1616093c5b642b38632371c1c9849d088a2da20bac14f06ce0fe46d0848d16ca09d45b4801d02e905161be8007001e051474889de828b0df4005800f05663a440a243cd871e0e4420483e1077613341f3833f088636520a2ca77127212c42da83cd169a05940a28b53071e0e44204815102a6107c20e82490952183c1f48226828b05145a643cd89620f3c1ec8b0685670df400784b105660f346d98b5b02ca09d45af819d8ab606721e6c4d716910ace20284ad169108be12683cd056608ba17ec2fd02a1103e2ad83190006373433c803505661c342bb40fd84da03f2062c45b018906761c8819d02a1101605d8dc687c70d746644175849a0acc0ba40f38b6a03ca1edcf6703ea10ec28180a107b50f3e2da80e9070a1cb43654163829e058c38b439b8b5a0caa1cac00b15ad0e2e62c800d15650dde0ea837686fb16d474f43779d1234bc0d4437586ee28fc21c837486ef0df40758ee886af003c36043498b6a3e021a2c5b3061d0cb67618aca865331dc5a84327827a3502189c00b14f5022e133808b02610bf609e8e9a85d7003c0058aca85c71a5c120869508b61394150827f081d00c67b08030854f349456b40f38c7e14ac0798d288413082458e425986ae179a129c5111bce1a5412982bd1e7d094e2888de70c0e190c34342099a4a2a6a09ac9871e1904be1a381750a0614c41ed40fb87863802071c3ab1c2900fe4bd812e807b082415380e3007a03ec01f8be7182a30e4791800b0bbe1c6a04fc26304d2057c0958f2b03961ce40d486c3051e096201fc0e3013e04d41298319007e) (ReplayFast.packedGroup 6 0x3b9422a845f04ba09540e68125026d012612280490046105c75985b70e5202cc2338edb1e1a12841758e351e3601b422c40b39d6602cc007800700da03ec52383c9148902ce6d1845907920f02025c3a504a5012601185b70e063b941ad80a902e611041248417007a10b4022c10b0199008e723802280570a6c7034023848a012c6b281750b6e00f4015802309b2115422f82770d9210c426f80b501c2012402280b31606003c58340b38166003c2878ba48167143c5e040498b6e1364220872900921094056824f019102b659b800f16a901262db84d908820122011c02b1aca05d439485b709b2115422f8023082a1b240598294804716dc26c845f088200ac025803d1aca05d43948e35097e3bc426f8f53016a3d9c1a380e1004601640d580ad0092011407d800f05862e8a056c4251a821a92024c10b018d00ae6b281750b6e1c0c772845508be097412a802b070a0e0a015c5b71dca095412e870308be1154025831b01961054364829506d602841a383ad0056138402480ad00b1032e2db8ee504ba1c0c22f8f571c6a3bc426f81031ea602d411c83470046178c1d78058809735940ba87290d2e1c1c025816708aa117c14a836b0e5608f46b281750e521a5c383804b02ce117c22a829506d61cac050802b015e032c20a41678e523c34215816701670dac05080b30e55032e25c86970e0e012c63b8d6502ea1ca42db84d908aa0b3c1b580a10e560d1c015802d01563ca402c820d090e071a025c5b70e063b946c1845508be09542f18185052a012c065445998aa002451244578c960eda221c3c3087f0764705443b806a368221ccc3b00162ada216c6c11b45109e62d800714911096593800f1675105e20b89dd001e277a20bc00700122ca2022c045174d103625a8362880f28ec0028ac487c328140028a9487b3324c0068ac2878315b462c43bb80162b4a0d1c14b034605321dcc24302950b0e5d082c317490eb62ae853e83b716dc74f40fb81f6076c5de42c38786076c700421b84aa097419481370586086a1d4c1b103f50c3618683a8846f397c11b43859b42073401a4383826e07842f14225844a1704113416982be056c124816102d10dd647f838c86e72cdc04c8b30854f0ecc2c64201854e11041008f1a86d30ecc702417782fe05da14ccd6f0531058e09c8162830709f40c141dd89ee07721aac2070d890a26144842686a3139c32443299b061b3a175c4fd0a45009e0138f7c822713e408942e38b7a1bca16dc3ef05b501d61f98074851716c433a406d827201b2078c28b01e10b26131867281f72efc5de80fb17810a9e1e082c907c90a4e25a81c58536383a024cf010376071410285e280531644149401d80da00a4637801d165a076c01e80491a3500762da806d005231bc00e8541029e3ae455584d51a3e00146278355143d075e50f8005155500a6734801d80da317400e8c4f06a200a42f38c6e805301b462e801d189e0d4426a86f100da00a47678b2c805301b40148b9d07d2022463941998b2a04da00ec06d18ba00740e78c6e803b01b400e8c7318ba0a9c5ce806d18ba053c0eb8c73063215046fe8aab000a287c34b81ad03321d2c0748c71069a095c12f8979026e058419442a7849e114c0368e1d035a31c20ebc44716590356748803c80e334944e6406d854e0b8c036800f00160354251806d063a01c4692831d1ba609d4569810f159d035618e80710b6a075c175406d80e201b40eb800f0016001c193816506d2374c530827501aa29721b4c07106d200cc6b4806d001e002c0eb8327017a374c66d83e904ea33621b4c07100da003c00581d7064e2b2418c8dd315da043c13a8ae8864f2b946fe8cd4854f0a9c1b9836900e23ae4007800b1cd20c9c567437380e2003c005831d0b6a34942408ac6854f01b4038800f0016001c1538eb9159227341b386bb064e2ba21aac2330abd0a9e1538319198d0b8e17185b300e20d540058481001e0c746928a8886ab0b8c2d9800b09020d54007816508d20c740eb8071029e0e946928ad115a625e4003834d033227221aac5b3063a075c038800f00160bae692848115950b8e036807105c6002c5468033001e35a45db42e380da075c038814f05c60bac0b2800b06aa003c00383731bfa00a451f43739592273418c81990dd6043c1a68aeb12f22bb21aacae91bfa12aa175c07100da075c0058ae50052001c52c42e384ea01b40eb807100162b946fe83b88563272c6fe8a3c818b002c56c406d818a01b40ce831900e2349415881650676002c18c832702a62b74127810f15c10ac60eb8071033a0c64692800700162b644e783670d760c9c57940c580da03140cec44f01ff37c401e40c580e2003c00383ad017a00f40628eb905020dcc1f48cd0818b002c00784d7158d01b603680c501fe059418c8071007a12c413a82b11a4a002c0ce8a8e856300f413a84b1000e002c18c80711bfa1bf415889d5021e274a158c03d02ca075c158813104ce0a3c33c810901f10ac618c83350802053c2fc874a81ff00f400581d700e215cc25883191bfa2bcc0878e0315e90316036807100160ac400380c5001e27d44a78a8912a200f42588573177a0fa45df854506aa0baa062c06d00160ac403883cb001e001c0b285b5066a075c0a782e301fe0e0c3798901120634943ac835505d6)) (q (ReplayFast.packedGroup 6 0xac40c08df108a203ec17a42b19b0616d47118e7d053e003c0038031056106065e58099178905661d28172823305cc1e58e391e56360c039835881b71a5c1c140738ab6190431b403184c614e40c08185026e0564142825b01b604640398030879705cc29c83af038600f4254857317a90d6629c812d02e60ebc007800b06b20ec60d885c9051e069470d81cb045238ec37343af889a03fa1d2cd830b6a0b6477282550d2e04da1accaf91bfa338210dc5b505b2086c772412d82e60e9429c8c67013231840798c650b6a070c19583591c5e3132079c539025a0b6407943a5839e05cc795825d1c721a5c31b42a9836215a20fcc007147d07160b6803c81f733e40d880fa82e707140b98eb90a1a07e401e83b1075d07e60e2803d02e614341d88c7482e7071401e81f902e607a479582631c720b5c12e826b072a071401e81f90a7205cc0f48f2b04c638e416b825d04d60ebc14d84790122016c25a800b15da2a34229800f11aa2b2410e82a3057216a408a88b282e70e9404883cb1a4a14f40b98ee504aa0974692829b096a0aa43b2821905460aec24c43cb85360f2c0b48ad687970a6c0b4801b15d10e961d78dfd001e33721b4c01b14b907e60e2803d0122317463a83c70cde07a47958e3905ae0a6c29c826304ba31cc23c8b9d04d6114c555877511aa348c10e8ea518d907761b4858c838b0cec0ee8539038a07a47958e3904c6003c0fc426b80661a841aa8137047209aa0fcc479007a024433783a50796319c1ac81f887970f2c32d8d2508562e8a1e5c31f0ef20e2a1d2cc6906a62e920e2c1dd0a72003c0e78c6717b6318c0e28c6883bb0cec0ee4343990a220c5d241dd8a7202441d2803d079607a47958e3904c611e40ee867106860f746688bb508a207e63ba8d2503f10f76131853908521dd4692800b0cb62b4a1a1ccd319ce351c1d9800b084e34cc56a41dd9c723cac13181e90a72053c6fe83dd03ba12cc6fe8e391e5607a414d800b068607e422882f483f30a6c2598f2311aa0ecc3168def0b4a22ca0eec05b09660a6c005865b1522113c79186f7117e23540ee862d03f222ca1eec3dd00162b8a1eec0a300162c021e5c0910a723a443388423079633341498cd0879714e41e58d2507b90f2e29e817308f20f2c215c44f0ee9108e669857319c9102e1498adc87bb14e4005865b028e2bfa1d2c0910a7219bc1ee803d08163cac1318479074a31342548b98874b00f429c8dfd1e56098c14d83a518ce2aa41ac8d2311aa318410e85a8874b3cac13185050749102e01e8539039e318c1498c6687bb32147018c6887b715d456743cb977a15c45df43c98a162b7a1e3c1cf18b90f060e78c6287630a6c70281a90766072c1a3855102b50ebe0058aee868738e40f48a8b00660aa41aa83430b9216445e242f595c237f466842a99a4a00cc04a876500a60aa417a43ad828e29ba1d2cba50cb62e8a1c4cbd3179e09644fc4385813231ca1b7c5b51dc90dae5d18619173d071625981c48683098c0248e32842b1ae410a8f4e862f0c14188825704690b0e337888284a70bb45d141cf862e094c2db81cf16660d0429c82c286830c5c12981cf166616dc1618317039e2ccc12983bf066a1a743308340839f094c18b81cf063a258c62a43239a4a0b8a18bc2ab04a50c5620a8f311dd90bd615d82a284a7094c63781cf18aa133c5f14253839e094c62783bd088a0c8c19e42eb899e00f2167c0e9094d08d611a8f7085930a3c34a42c39d3e31120e7c689039e31bc7488be285570ef41e38d1c84f3098c29c80e9059237342a1842284ef10d43918dd084a70ef411bc3cb0721085e315856483eb349455441d1990a0a6c5f341cd888235520e3c51509ae285a0c1c60f01f104560d882cd1bfa2d9a014c115005105d60d781fa82d306bc0d3414580162b5208ac1f5055617b408a41298cce3512069c66f0815007600e806d18d501de28f80028053008c0fa836f1ece00a42f482ab03123c8406983db00ed008e18a802280f323fc29040238e521a2412280790252008c75c800f071504a603c8c5900463ae41dd4127836a18f203cc24500f1040e14d8d2280f301e40118eb905c503d677282550306049c09b407980463ae403c80f509ea3d9c1d98129028a040c76b8a8482073b5c081414598aa09e45cc4129804613d475c800f00162a2413c8ace820709e455840f581ea003407a80790046002c5cc82790206315207ac07900463ae407a800f150a09e40818ab081eb2a245658dd3154d01e60118eb901ea13d40fa8f6700f20ecc09481451dae05a20a2cabf158a19342c0412980463ae426340f581ea04a40a2800d02d3002c61d41679bca32520a2c02301ea04a475c8aa5001e2ada094c023076204a47a740f580463ae407a8125887200340078aa481eb16dc0118eb1071203d4383855c8207093c1a5844107a20f742ab80cd03a204240e58085042e3d3207dc3970acd03d626c845f08aa008c2f7831681c312d430b40cb83b206a414780f4818f35bc11b40b598b6003455a40b3923205a2024c12b0e320572011c43b00460bd427840238e52091402480b3062a008c7598417018e003c05a86f8818f008c02480b3082e031c75984270193074c76f803c818f3acc18a806d1b4602d605a8009028a289a05ac14518b102ce18a85b70e06) (ReplayFast.packedGroup 6 0x10bc6314019800600f44bd814100920c3408f8249003204546dd8f8b1ea618cc022804700ce04b432f8c7e825b0f94147812d0cde3c6a096c32b08ad04562208045808a019e5d0842f173900662da821d003219bc048810b110a0a6c1a18c748033135c5ce40038006019c00c803d025a04bc08a800f16ae0a6c2e481dd169d04be0338019025e02cc20b412f800600640968067022b16dc08a412d8006008c00c8067001e2d2208ac00f01862d42033c6890005006600c84030005006600184c300ce000c34e80230032003c5da40198006006434e802300ce2f2c2db85a9178a06c404c8bcd01bb379401e4067801e000c00c8c770b6e008c06e8067081a00f206ec0030362172414784d301ca072c1148e3b0285019e66985a919f5006600780030046019c00c8115025a04145e380dd19f904b60118d0101ba2f3208ac003004604543448ccc822b019c0018689025900660018067022a00f401180190a7233f200cc6c700460062096c0230402334a08ac00300ce008c0fb85b70802359401e81150566333208ac10b00460f0c44a864d19a60f7c78d40678006008c0338ccd0b6e008c003830f14a1019e2db81d91e3606a4250828f082a03941db86270b9615640334003801e000a06dc2c71c65006629c8d008007000c08a812d169600641df80710166104200cc003022a04b45a5853901b6337466d801919b1036e66c80db014a336a06dc0db176d04b608a8003025a04bc29c8b54825f15c45a88417016604745ab412d846e000a08ec65b007904560018335022a01bc08e812d16ca14e413c803d008e2db45858b6b08a6347470e8b69049202cc0af86b516dd04b62238002823b045411b8539023a02cc19a82790dfa2dfc2828b10823b00f437e857316f904560038115088e278a08cc45313f1045600381150dfa14e44f541158a7204540038e810dba1a7c5394115822a001c36e83ad14e5045618c8ea7022a001c0e18a01013227f208ac44f000e1bf468e8a6e81b7076471640a588a6371201fc263023100a67658b7f1ebe2c8a001c02900060514663853919a200fc0598cd305fe3a0c5da844101d21a6a01fcb49199a10bc5fe4003800e000c0378a4b00de00fc18c849d014901062288f68807f01bc528853900de278418c803f04e6295a01fcea7007d000e29c800700062d645258279181a2f0c02080b319e601341b1404196b233b4096843e8007000c0038041009a3a3a052c43314ad01062da832b016600fe10a8a5480070c64005803f000601045b08b5f16c60a4c3c2404184f200f416b8114800700fc18c800b00062d8413c87850962220c5844003814a00fc0fb831904f2000c34b8d8308f200f408e8185022a042c1588859112204f409f886510ea010411982f90f6a21ba052c03f03ee002c53c8add15c2060432b80a504f205cc1e1860308f22a2c2fb845111c500fe0038a5513c2293452881f9044206b4105828f0b6a294c2ac8224805300fc0148b4b015b135c58c4029807e00a4056833b17fe02cc66e867105360e440d4806301f102ce2da8d831dca095406d40ad800e28fc26b8a06805300fc00380ad00520cec51f40ad8a72050401f80b316962c645838281015902ce19d8cd9176e07641f1803c807f001c723803f0676278a01fc03f1c8e25ec003812f1cd2071c5308a5914c6282c023829b0166297a0aece3304c607840ae81a10d863db412d869b1b7a087a0e3c007038d04be4bd803f000e0cec0a0812f009227e452e824903b2152c01e40cd88a20334085803c825f0d9c097824c82830d047198263052e07cc0a0867885af37c4158c42f08a233f214fcf23190908de1df823684d710d429b4221809a3c6a0c0c00b030201bc56c421b8cc6194210ac099149d046608c815c841729441d48a4e83f30f945284181801e05d60058ac682e705d456f40498092057a0a2c00f000e28f2096c4d116b104660958289034104562178bc681ff003c07dc00b151103d6007814481e7003c1dd402f8a7205cc017850d0b6a070c1b7869704ba03d410a4073800e296a038c00f03f100c60058007139500be01780ff00e605ca017c0fb078e05cc07f85590b6a360c29c80f3043600bc6748cf119de002c0c08ad71bfa0894663828f001206a41058a4a805f14e407d83c7005e00c408a800f0d9a3362018c02f02e603fc07d83c700e200c408c407182e6156410d81c3071100be07d83c702e614e46fe812d00e200bc1a6808900162bb2017cd8306621a5c0c2802f005a02bc04d832882b3002c00389cc825b37f407d83c702e601c4018800b151900c66c185b51c4639f414f803080e30c64005800700e103fe07f80fb02e638e4795825d038607a416b812d02b2003c005826b159105667408172825b08841c28c6c81ff03ec07f8ceb01f605cc29c809919e103fe29c80fb078e03fc6878d0b077a1aac5768dfd022b003c66d40ff81f60f1c0b9815901fe0454229809919ae3a6468141159bfa05cc1d8800b15cd03fe07d83c701fe045408cc00f176d04560e1817281ff016c6fe811501fe2f445e98a8d077a1aaa07fc1731cc2388a039cd831e5601cc71c40fb823204b407d817301e614e40c082b101fe33fc00581c505e903fe22880fe85632f240058a8b1bfa07145da418180160ac207dc1190a7204b40b9803d0016)))) (q (q (ReplayFast.packedGroup 6 0x3640338733013e08f40a68499037e041a07bc249013e0e8c348407781ee1ccc18c823d029a04ac11e8076825708f4077c14f0255006621e8d51021a3df46e58247066603bc00c40f780ce08f40a681ab037a097c07b40f596ce04f45ae40d381a608f40a58161029a0c64692871301e904ee6868d1519f6028c61940d3847a034c09d413d8a0a2c3209dc0f103362d9c5ae8b79089a37c4590412f9626268c5bf412d8da2196410d4115825a0454015812f027610cc1e38c5d173a19bc18c838f07260cbc1a6808904a231ca09dc115002e19bc28a838f1d720e4c6f480c8825f31b45cf85050a2a3182096c115002e00ac18c8d250cde195c01e80bd025a027c0978e8f078e155c14d8ed9072637942e68614825f005c01e812f0a2a09c4637412f87a21b44328412d932231b463e829b1e6a3b6479181a9083e10740c1402b823a00aa095c14b0512068a08fce911649047611e814d035636ac0b085f901ef398410f40f58bf2087a078c14f12f603c2015c0170dd603d407b802b18ea31a437e8c84822b31d43378e8e81ef03d407b802b807a19bc37f802b18e103de00b8c7518d209945d281311bfa0a3c6918ab481eb00f433780f508960e3a07ac4d718e903c672380f080a335447be8051041a193a078c23d0296068c13e8305061616e206dc43d021a3df46e582470aa60d442ea40d3829a06ac74d4079863e01e2066c17d02ed03260ac81d68173008c18a40b581ea02d2059c00308490296011813a80a3091c028408f805e30fa033c191077100be01780028033126c0784017811e005c00c8b2d063a019c2d9802316563a940e7408f802e019c00c8b2d00462cac0e7831d166202640878b3680cf005c59c8019165a008c59581cf0f16005c598806716520e5c76c8b1480cf005c00c8b2d0b6e008c59584350826355c22084a1067e0c041c74019802e006459484cf162901061538f228033005c7488b14802f0064020801718ba000c61f8067003a1d046368697011e313c1cb863118de026463983490516103a047c01d0b6a0d3c4ff8eeb18dd019e00c801718ea005c00c800300ce30fa034ce6d0079005e00b800300820cec61e4017866e0df400b80c91906071462d4017811e02947238a2903a60544372801718f601a41b283b3039a3ab2052c515011d027e1d386da811f01042198c68809316946a040418032000c0208049066e30fa024c003013e0104047804918760efc75f8c430a56180420c84a1081101260e7855b01ee0122047c09f00061a7c6254041839e00640018041011e029461f8c4f077e007475f859118d902960478003013e30ec623816d17ad027e1be8040811f0104022c319093a073a020c019000601040228c3f18ea019e0e98066808b16c41df8f231d3e312a020c4470032011402086dd011d010636e81cf189e0efc2c88e930081023e627898118d9012636e8c48808b31cc34f8c8480831b7463540198806008c0018018807f1bec633401983b630f2001c003003214e401f40198d12000e001804100322cb40118b2b039e011463b8b38808b000c00c853900822cb40118b2b162a2cdc34e8b0308a62ca414d8e99165e00240d4870513b9006629c8041000601240478045013e317400c8e331cd2072c0338c74813f000c0208049011e1a74022408f8006010404f8c4f0a7200640478bdd18ea19bc1b1409f8092000c011809f18c6076401183e317b5027e0118c4d013e023c634409f804610345ed40498a7201040018049189e1a745cc80a518b1012600181cf00820124201809f1739012600185390092073c01e810b01521a641248f3d016632140e881e68093000c29c8041014a31ca022cb9d00462e6a020c539000601045948b15008a2c0c02483530006100400c8e69165501260018041166e2ca458a8045160611447b48b38808b000c0e1826316723b942c985ab1669010620080190006010402480450c122e8a024cc67063600f40228ba3093a0122047c0b301510126258811e808b09a40e18263025608d40244041846e10040208003007a011404780a901b6135c5cd408f98b62e640ff8ede808b000c1618041803200fc00180b30ab6399c08a403f800600fc5968b3700822ce4022811d16550116001803f0089010600185b506560dca01fc003007e01042238c5c80cf06a414d8bdc8083000c01f804118ce0efc14f81c304a5010601f83190032000c033849d008219bc066826304d2023c0c38d69026e00d411c8101067202e2033c03f0032010474080d3000609e403340d38006006401f804102ba033636e8b9a80cf2e6c5c0865b1749010601f800300ce18245ed804118d1019e18c849d003100fe00c897b1c8e019c734800318ea00f4206803f1739019e0338e47003225ec00180cd174600fe069803e819b000c033803d0962033408fc1d11da90336734801880cf00640018d69006a019c06680d30a2a2e92069c6d1055d03362da832b03860daa033c45101a616d47728249019901160228b2c8033000c00c8b2d039e2cac022c00309ae2c5200cc003039e011400c800300ce31bc5ee80db08862e72033c00300ce395206dc26301b504560548c4c8033006400181150152313a08ac00300321164033c42f0079012662c8c8517ce164c64040198006012472380188093073c022cc5d17b6) (q (ReplayFast.packedGroup 6 0x314c09b8591014d026e08e8c4f173204742828c5b01070d242ad80330d2e0a2c09b81e30b1e3aec1084059823a00a409585b1189a012c6278107021a020c030826702620adc16785f1050e14941b080588107000408e8b990a0a316c1a48697051604dc04d8082821b04746278aa702560434098828f022a043c62d41159a460104629410d823a313c626819d1731041e08e82e28097012c2db8107063a047401481151a4a047c0968ea5007a01b4005810c823f01b40978174822b16dc18e811d18b204ac08a80991d4a314a08ac11d02560c74692811f022a00f2083c11d020e01b40148c4d023a01b418e810f039d04be38e875f15a9041e0838029063a04740958d25025a00f4005827115a904b60058ace8257073c626411f823a315c6298c5b154e05ec31e41078d1616bc18e8ea5020d045608e80eb18b5041e0258029023a00f4083810d823a2b3456a817b1bc9041e08e80b50016047462b812718a503de0db818b03dd03d61de81d501e9038e0e080e300a903d619e82f102a103c6019836c81df0a8412f8d8081d70a6c0ee4067835615ea02ac06700a9037617080b081b32d5c5a78b1901a70a6c25a8ee11db1030611f8231031902c609b81b70315029e1308f26805b03640c986ef06f20afc6f9802c813f0efc1e18ccc8117090c144814a80ef37945ff4073836e052202cc5ad1e4d01160f5811700fd00a601484a3008a016401480d500390116014806d00b201144bd80d518b901560e080391e6601540cf40678b22029a022c02900da011402cc5fb005100c62d38031087a009c107404d80da17ec00b40258162009402c4031887a04347be8247146900a63448028805721443424029805200ac0788066805300c4015811500520134039831900ee016c005820915de09c4574407380e608ac04581650016027c13a80d315fa0dfc57f409f8016027c18c85b1000e0374060826506ee34f41bd80f7151d03060608add04e200f206ec46b08921c3a060c9d71c8e2b8a045c00b15ee2bcc38481470266273c7098ad880e701cc005835d08662a0a039c2fd001629f2026c029006200ac08a8319029e09440268073066a022c0058d3d15da09241278007151a1d2c4e6408b9a122b940d78de5183101ce03b807302ca002c0458ad680e701cc674407781de06bc0cb835d15c90136015802900620454026831904a2053c03b833504ca03040058d3d0492034c1a6854515221d2c00389d481a70c6419783930266016c7368420818303041a6854500162bd2060c32f072604cc7368c2a80ef08ac18c825100ee0594005808b15c62b8456f813310a225e2045ce490d7501de0628073863209442ab809f06961aec096848f08ee1ac40e5803d034a3b7c0d78af6809b0c64128809f05fa013403b807307260cbc1a6854500162a02039c00b02662a0a026c12d1c8e0ad400581531502093c53a4029806204540148dfd009a01cc5b48b6f04e22c72039c35d1a9a342414d8c18809b01340154029805614dc20c8ef3069a00c411581150632094469280730052111c5b28b6b0d4e2db2014c447005101ce018802b022a0c647798d25063e0134039801306ce03041ae8b5880e70d340b18549007a34242878b64806301cc01581150062164404580d31b8e0e4c01e84450255034e069800b03aa392c4e640d3800e2972045c08b0193101401e408b800e022c005814713ad022e00589d280e700ac08a80310b220134181803d000e0da4531404d8a6e10641e74031822a00ac018804d06060fe41ca404d822a25ec0038a4a806300c44ae841907f20132018c02b022a01cc01889ff072604cc00380ea80e714dc20c8ef306ca01360268408805701cc09c802b01a501de0058a7880e701dc08a831901ba01cc681800b06ba2b9c6928b6680e70454064807700e6037418c814f023e002c1ae8d3d0492022c6928afb020e2a7a045c31916f603d4045874a823f0c646898cf51e460efc5b88d2500162bc206ec04701ba06c4023831f1d3a047c0b28d091a0e2d9431e832681bb3a7408f816503620c6406e8de502660e743a6821716e9037618c8b771a4a002c57b407380ee032408a80dd00e6058c08fc1530b920924373828f02d5037602380dd023e0c640978f23077e001c4f3800b1a4a2742097c00714d9047e0038a4e81bb06c400385c9051e0374533821714d1037669e847d049205aa03bc04701ba371c03b8393022a00f4202811f1db2343208fc5c900160a6c57740dd80ee045408f800713a229b40d780dc823f001c0d880dd01d7002c4eb40778192045418c80771a4a371c1c980eb025e3a7438a82a881d7371c1c980eb02661b541c640eb9d3a04cc08f407780ee37f4075812f96ce111c67540779bfa03ac03b85b1007a04ec083c4b30dfd03ae0d88e9d000e27a410b89ec819303ac08a833b059a03241b380ef0d7635040058ae881df3a6c18940eb9d7225ec08a833b01d62d9c1ae8d0281d70cec75c811501de368407581b11d3a35045b440ef9d3a001c4f140eb86ce1b44117834680ef3a7c00389e680cf027c11e814d037e052c0b081b90356019c0cd807708f21ccc07783a3031e06f408380eb0b4104ae76c8d10820f041c74d8b0b13462db2075c09109ca03ac14a811b07a61422083ce9b086604ba077c23d00ce1ccc077406780ee) (ReplayFast.packedGroup 6 0x7c418d81f7009a0c64356809f0eb502b618e831b0002020406f850308e502ae18e853d0636000404a86a100fe02a4169409d803600f4056809d002e0c7404d804d015603bc1478319063612c40078c87077e351c07c8c930212099c33c40ab809a0c7418c80d906360c64351860901650276056803d01fe0c1c07d809d043202ac1d080cf040a02ec70a40ab86220c1c04a800106aa081c1848ddb01d201fc70a85071dd20fd405b409d815a03fc18383190a7a00041118101055a0d546ed81950156373404e8ee882030c4418383a10156153407486a081f70c7407d40f1872e329a055c0ab01e1033e04a8001019e1a8207fc53d01fe088c080827f04fa0e82080c2df1b6e04dc15c80f081ff025400082b701fe184435f813681ff0a1414183a0815b0c7405680fb81de023a07ac2c101e103be18e809b063203660078c88815b0c7404d83190636036405680b28153000405440ad863a026c056819d0d45036618e809b007a0c6406c40ad807a0c7404d8319015a03662678c3a815b0c7404d8319063602b4059c00f190d02b6098831d01360c6426780a3192502a617282e700fd029e18e831b03ee18943ad409b89f600ba038c5310c0a3c5a026c0a71676013459f809b00e202a42898b468153029c2fd80b28137026c053c04d167e3a4458b409b802a02ca04bceb5092e1812041c01b009a01de122800280e301dc5ba808300e101de03b809b012e04745a285fd014e01dc0128541049500967b580391de60eac0e080250a6d029e0538071023a13ec5a240a794fe00144f4409b8b6e0d6c0384097805e00a45a24091801e005a041c11d064a2d1203bcb5300e204745a284fb015101c6001801b168901661228016809b2c5c0268b47096a16dc0118b3d09022cec69a813516821e2c5a1405387e6160a026c04d0bf6000a026c04d00462cf42d98c7701862d0a028c69d005d012e562800d1929009e0138050803b003c025401b803a003c00e801b00a6016401482fd0159016600d8eb9003a0164005802905fa29da02cc01b003a014c0058059005201b456a8071159e07543c4832c80e3145c1a540598052001c00589c880a7006c00e80531d72047401e806d004600a466e850f1695014e011800b00522b2200ec01b003a047419d401d8036008c08e8029189e005c75c84d48037006c007811d0036007402c8c5d023a014c0388c6500ee020c0778525062e319c04c8c61037617741c98eae810704740388c6500a616d40a7845b04821a5401e82df1cde347c63083c10c7e01841374077823a00345544071823a3aac6a24053823a31a42898c6518d212bc2778aa9002e00cc004845b0d2a287416f828f012a014c08082a280b3047400d801d063a012e00b800d03e9007600d800f0039010634a82410a2210dc31c401d803601040258059023a0bac08e81cf0b220072030c69705160d240cc4059809604740e7803d099e03ac63a404b823a1e2c0e740418036010408e804b05d631b2025c11d039e005c0e48009143e012c620801d06c22aac1f48384809719bc69a4041803604740e7831d002e00340208d25155d010618f800d063a005c1cb803d1db2012c69280408097005c6928ab480830c7404c810f0715006e00d8029023a005c17e8b49023a005c0368b570ebe2d4458c80eb01b1006e025802900b2006c0368cd3008233341388bfc8083006c663804100da334c257839107660184665859119923b0c0e58d33028901860368cd301a62ff2020c1750037006c020814f00c201dc0418071006603d404a8ce31a8e0ecc699808101d20ba40f782070741020e03680710066349404a853d025e0434113407180da04740058ad3089a01c203bc01b008204740368007084e1de452340618036010423c842900da018403b8d2501221dd42578ce7023e2f0203bc06d023a02d400580ff05fe2b4a030c42900da04747418426808316c400d806d008201dc041806102620adc25380e902620a3c68d8e50810716c404182270492026c04b408380da0a3c041809701ea33940998f2305ba0e4c1d9834d1c2a34cc3698e96812f001c1ab8575148901de2d8806d023a01dc0308131056e129c07482e28107346c5de407780160f6c07f4041803601b408e80770082018409882b7051e025c2e48082812f00cc08a40418b6201046ce82270492098404d8227049209ec036811d06ae109c11c8f23026e1b641d9809703c61c42020c0a7051e172403680fb178201045dd40fb851e06a417782ec814f0a3c2e4806d023a020e00384270082290a03bc5b100da01dc0308131056e129c074810680ef01b408e80fb089e01c674180b4803701b466e807700e2336400d8bfe80e301b404180711a4a14f409580a7044e04be124809a814f349429e809500660a3c05385c919ae043412b82a303760aec078410d8dea0432095ccdb176e047e127809a810701b466e80830ebe336208ac0950219020e2d88083044e0924038809b82a605840aa8e9703960d34244408380da337404180eb17fd020e14785c919ad01de0368cdd159206bc03b40598052012c02c811d189e31341d78c5880b300a40258059023a04ac6278c4d0106026a086c2a3014f07ac35f4083823a04ac0418131051e018415b8033023a04ac2d88c5b094e12bc14285250156315c0298e07012e))) (q (q (ReplayFast.packedGroup 6 0xaac05640bd8b6e0c7475280ad0177091400781ce815b006c12280bb015a1a2c00140ad8176130c2db80ad01ca0a3c122803d09021e2c0118487017a02fc634800f19a502fe01184b50016319c70783c0817b2b8c2058ae0815b08e405d82450b6e3b94056825d0c6d02b6001815b1eda02b205dc401048a015401184871946002c55c80570106041464e80eb17d902de00d8ab881671004014805481630a6c0b440af886a19ea056c1df03ca04da048c027012102ae00f8a2a8153008c00d8c86814f006c61d40a180460a74052409f810a02762808120812b097414c409387f6167a038c0930bd601c437040939e7617ac78b408d991a0ef41ba40279d66007c09240198032009a035c10b077e01aa045c16d17d901fe00f8ac280eb2ae41cf8c9a80970f842588a2f000a2aea010c073009601d40408c4b00e632540108023194601fc02683bf1d263afc65a858b19790206039800f192901ce03a80210046328c223804d003e2b14039800b189501d60108023194628ec0048c95088e01346fe8406804301d46258073004101d601080751946111c0268dfd00162b1203ac07500433254657800f0042312a03fc01f001228ea010c02100fb005401c4021880204a200cc0190041010634a845b0d7a00bc18e80411a4a000a039cbfb048a01ca03acbfb004601ce7488cae80db00bc61e401989760062032c11d00da073a030cbeb09ae000664380010ae6323a000c065192a30ec0008c8d0146018464940659876019400080eb191901960a38c8e80c7018c00a806480c701945f58063191200e42fd8c9500cf0a6c2598e0680cb30ec0008bea80c709140928eb3003e01340118403190d00060d88139024a3acc0b3801f009a00043058063021e07ec64740639926026464a405d83563792029c05d17da12c40318053190d017602e856f1879017602e8bec80c709ac64b805f9d222fb2012c0e300490176007805b9d22321a02bc01f000e28b202ac08f004630f2029cd450071013e1c980668077111455f4039807632ac01c8c91099e2fda01ccbf7009e32e418c8039197e12740698cc4809f0c6401c8cbf093a013c655803b80760914623404f998a013c64f8319007232fc1288cc30cb62fda027ce47146e00ec6238055000a2b0201dc00f0016324456083190076327c2238d25009900ee0038e47146d00e601c8c470076001c51b403b809e327c01d8e47192100ee0218cab009e327c5fb84b11e3600ec026404f808632ac5fb84cf17ee010c65589ab135212c41e64045888e0132021c039188e010c0078c908087008c13b8c9e807317ec0218cab0046327c13b8c91007201346628009146e007c5fb80651581010e01c804d008608f40cd814d0296330c1068571193e391c4bd8eb90116067a021ccc5095e00e40268c910336330c2b88c9f00773ae42778ac08073331401c8cab0046327c1e28e0517ed00e61398cc4806306c429940218062036a00fcd25000302740c7809d023a0c7404d831b003e00ec03984790ac2014c026800105d20084283804480430c6c29d876d0b1e02ca000c09d023a0c7404d8053009a0c6c00f80730ac211e401d804306321d5408580010eda018c02f875d0e4a0b943b180bf0e6e03b4010876902960524057804f0ee61dac1908bea80030c7404d809d023a007c0218053009a0c6c03984790ac21d540858319000200e41eb80a107da015c0e08bf317d626045f640398636014c18e801f00e611e404d809d023a15843aa804d00760c1c021853d0a76149c27f87750b12033c16f875d0ec6017405f87250e6e03b401080391efa0a342d14053812a00ec054805b05c2014a02dc095007602a402d831b003e0c7404d809d023a01cc2b08479000200dc0098d3300fe1d7408d80750afa024c29883d480e7066c04e404587e20f5a01dc08d0139007e04e808d0076027408e831d0136004c165804500e60ba41738dcd009a02f418e831b0a763d8c06885770b1e11fc24880b30ede1dc43b087350bb6007a039c25f0cf1014e29e8226808b025408b80a901be02b424980d68077000402980950076011404e81b7016203d40a6403b80a6025404e8001007601fc08b808c8077014c0398095063a026c01d807d015219e203ec09d063a026c07b4073812a02740008d3301020ba40464053813a047418e809b06360134039805303ee07c405980a70eb602dc34f81d91981014e03e809d00a602360db8e630161014e29e853b04da17cc029858e80fb027418e809b03da02c4174807c80e714f429d8073019e0234313407380e6027418d853b01560f9c2c784f305e60f5c15e86b101fa02c2039c09d023a0c7404d804d0a7614f418d81f703e2027c05980bb0eb6128405b8e930c1a064c039826d0c6a19e2067c09d063a026c0f680dc811b128404e831d0136023405d80ab03da0ba405840bb823a013418d80ba811b128418e809b013a0474026831b011a02ac05dc0b3072102ae18d853b07ce163c27f83d6811b0c7404d809d03da02c403ec26d0cf1014e18d846f05b6014c1eb4075863a0c6c23c85610e4a1d8c0fe808d05aa122c336403b86360004174807500fa141c01d853507ad024e04a831d013614f418d80010a7634cc03f82fb0a0e11d40558093097a158431386670ee902de0ec8c9c81670efc1e18c9c813f) (ReplayFast.packedGroup 6 0x2b1c2fd8ae308662b5a01fc003001a010c08e8ab90a722b8456b868d00820f24545400d801a000c08e803f009e13ec0028a3c809f17ec27d80050006295c2198a4a8077047401d40438522000c08e803f992e2fb402d8003023a325c0b6807c807717ec0104033800601b2011c0030036008c0178033145a30f400f800b157100ce0018023005e006c01983af1892002c03f402d808e00e2011c02d0066006c011803b009e00fc0218a2a809f007c02783d91d222fe2027c44d040637c45f58d6904ca1bb45c1403b8036008c0198a2d003e017c0284023806600ec011868d14aa27dc2288df1141100ee01980230076285474884cf148d00ee019844d1be200cc0168023007600545098a1107d61c9a01dc5750d1a27ba016c03b004600ec027801f0066006c029802d1d222fc2029c01b009e00ec00f803300a20f6400a80390bb21884645405195720034643404f800600ec00f8033003600bc0278ab919320324643839900d1013e01d801b0066013c01e84b11c06000c01784051965013e00d8033007a000c0178001899e000201dc0030066006c01d802f009e0bac515404f800600bc021ce91140900ee019801b007628e4516844d1be2281201fca390bb201f201dc03300760c94526403b80760c945328e391e5619fc13180c713f61414534403b8ae600ec1318aad141900ee2b9857513dd00ce001801b006628bc525802f00760c9452c403b8006298401f803b14b900fe001802f14c238e479580cd0492098c52f81191c3900ee001802f0d9a1a3a019c003003e00cc0118abb001a3222019c003006616d40118cad0c320cac65340338006007c019802315762fbc01081031db237940278ca68067000c017808f007a2aec05880208063000c64b80530b92326a013c003190e022c64b40238006026a00ec55b1e6d003e001802f001313ec6b7868d047a052c0a68499058a02540bc40038012020c00e82fd0006014400e86890046003c64640238006015400ec0590013006c345800300a209140048abd0016310a004c003003a09143458023004e008404c80091891009e0018aa50836049c01c402380a2000c3458031048a00f40118de50041008e001824501321a2c0048c41158500760018245004d00261af800880071a6412e80090d3a130c028809d048a000c71c81e9004600ec0428213003a00cc79085a2807716dc050402398ee002200ec52d0a4e12fc05c40098046039c32e861b0d120914004801d00ae01940214009803a015c032802301ce0a842db86f5001200ec0608eb28077007402b8065007600fa02bc0510aba16dc69b40558d12012600780628047008c00d868900920074122816f039d012600d80230d12007412280438086323c01f801f015d010e05d801c807f007401f8051011900ee00e805100f2003401d403f991e003455f40238082010c2618255012e002401f800305b2097434e8051004601bc02b40438986095404b8009007e000c16c825d0d3a014402181890091007602a86990039015600e84c3001200740288255007e000c16c80550312010404b804280ab00740208009003a095401f800305b2097434e80510046025c02a80578086055c02b809d0066029427f83d480af0024028837107ee0cba02ac01d04aa0974004803f00060b6434e804880670214043803300f5012604b800900a2010c0ab80490b8e0fc41ff809e8093008c24a838107de0ff4293863a8087024c2aa403f801201440bf801500e2052200ec023003a006c64e401d803600740118ca1007e010c65180510046326c12280988087008c6508201009a015c1228c3c807f00fc02880231936310455c403f823a01440118048803b006c0118051193616bc200819b00aa003c2408062801316dc1ad801b0046029c004801d1932317c06880c4803b006c00480a7004600fc03a801d0036008c0538009083601dc02180b3036205c410b8a2d068a01ca03bc0510046029c00480d10b4a37b400e40758036014401180a700ea002200ec01b00a2008c0538009003a01d664d8c6101a2002c56d401d814e0074004403f993a0f04068871e803b006c20d8023003a00e463280d100162b7a00ec5470046363c01f81b10b761b9a004c01d00ee1a2c0538051004600246658c41158d002600e80a7001a008c0078aa909f600244e5401d8036029c02880230152326c00e8ab900ea06d42b3401d8046006c00e801f001228b200ec0230036327404180cb00460c7400e40a78156029c3418082815702ac05a80bd09860e1a05ec4a3016b16dc1ad80b501760c740e780bd003e0c8a05ec051017a06c40058de5152d02f60058acc816b02ac05d8245039e02f400f80b5017a007c02884c3001608b407940bd863a0c8a055c0a70176014400d80bd0d12322c646844504b202ac47f40bd8036029c341804c815f073c02681d900a2134c0578c8c815b018c64640a78d1202ec0538245039e000c0038a45003e04b2053c01b191d01fe03f8a3880a316dc24080bd00a2006c26180ad0b6e14a40618c8e80a3029c06984fb000602fc02881e901ae37ba05fc0d3019e029c27d80ad039e1a2405e800b017e2b3a053c0cf017a1a2400d8ab70016091405340d78b6e121c050c0a105a1034e34480cf048a0b8a068cdfd0005033e067868b0105033e20180ac817f)) (q (ReplayFast.packedGroup 5 0xcec0474009800e003c00c8007001e0014006811d007200241978dd113fe0d3420c80110bf6002a008c003023a003c6568ca51cf2194c4bc400b801e047401087991ba100260038d69072628c40038005001a0e4c0048003068e0d344bd8393023a003c01c838f001600842578cad1bae3292005c393001633dc4bd8035001e009400e400b8006003c08e838f1c8e002a004c003023a003c723838f00120134005ceb900950026001800f071a04741e18ca909ae2fd2002c00700120014009811d066a003c01180448013001c0148003007a003c04780a318910016003800f0036002400b8a19000a06ca004c0030036003c004823d0bf62fbc0a6805d0041002637e801b001e005401c8a39000a2b0c01285fb19762fe40338020800f002c00480068017001c0058011003e04742fd8c95000604741478c89047a066c0a6821f192606e40df811105fe04dc12f8ba6803f000c08e85fb192a1ba40018c89034e06a409983910c2e18540d583930afe18a42bc8c8e8023002c003811d0159002e003803b000e000c152860b023a2fbc3338ed90536038476f8de51c0a0e4c07886150afe06ac31485791951001e001802f0036024461d40018272009c003800b000200f2005c02702720352003c02b063e009c09c83cf0016106400f8011000e391c4e385371465009e0018011194e009c6448319006e3bcc1a6802d195a094465480310bce0032018c0030022329c75c839b009a0414040402d8006009c6448031175600dc0088ca707563bcc0168003069a022400689ff0066329201bc003006d00c60018031001a009c644800b157637f40224031800608ec6568027191200c401c897b000600446538ca500663bcc01bc00b157500ce001834d06ce0bdc4bc40318006009c0238c888057007c09c8090803f000c09c806119110046024801f0022003409c833a803f000c008800d000e391c5174011802206c400f8dfd009a069c147813102720efc01e8003036204e46f2808101322eb4656401f8022000c19a81b1034e0a3c003800b02622aec0118ac30dba0132008c0030362356426981a7051e011c01c8011003e089c003800b0492048c55d8a870db20bb47a384a9022613e41da841d083e19aa00fc1b10b6a085c0404011800606c40238039066a00442d885b50ac20204015833e8023000c0d881a7051e356409c8227000e00f40088a2f095227ca008c003006e007c008804d077e01ac5d68baa804f04e418f8090801b000c006801b006600bc013800b016d009e00d8003001a00bc019803f004e00c41648038807f003401e8003001a00bc7488c96801b000c0068043007e) (ReplayFast.packedGroup 1 0x6c00780010006066c0024003800e00a4001800701aa023a002c0070052000c0048005001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26488 : (runProg 6 (evenMask 217) (s26488,get4 s26488 0) p26488).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [63] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6439 := (m.poolC false [18, 57] [63] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6653 := (m.poolC false [51, 53] [15] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h37 h50 h51 h53 h57 h66 h67 h74 h77 h85 h89 h114 h115 h120 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u73 := (R u89 (R u74 (R u65 Z440 65) 74) 89)
  have u10 := (R u74 Z459 74)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u101 := (R u37 Z1871 37)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u120 (R u112 (R u96 Z3310 96) 112) 120)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u202 := (R u177 Z3773 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u201 := (R u202 Z3326 202)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have u129 := (R Z3325 u201 201)
  have u2 := (R (R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33) u129 129)
  have good : Claims4 f s26488 := ⟨⟨⟨⟨⟨⟨(R u65 Z30 65),(R Z5050 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u32 Z1215 32),Z6777,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2083,(R Z7447 u77 77),Z2083,Z2083⟩,Z3080⟩,⟨⟨(R Z348 u67 67),Z5260,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1446 96),Z6899,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2247 48),Z7564,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3439⟩,⟨⟨(R u74 Z714 74),Z5989,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1642 32),Z7036,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2431 112),Z7796,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3875⟩,⟨⟨Z1021,Z6363,Z1021,Z1021⟩,⟨Z1866,(R Z7293 u77 77),Z1866,Z1866⟩,(R (R (R (R Z2808 u51 51) u53 53) u56 56) u183 183),Z4736⟩⟩,⟨⟨⟨Z184,Z5091,Z184,Z184⟩,⟨(R u89 (R Z1302 u81 81) 89),Z6800,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2144,(R Z7472 u77 77),Z2144,Z2144⟩,(R Z3154 u127 127)⟩,⟨⟨Z392,(R Z5312 u127 127),Z392,Z392⟩,⟨(R u89 Z1505 89),(R Z6944 u77 77),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2295,Z7603,Z2295,Z2295⟩,Z3536⟩,⟨⟨(R Z773 u77 77),Z6065,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1723,(R Z7077 u77 77),Z1723,Z1723⟩,(R u48 Z2471 48),Z4000⟩,⟨⟨Z1041,Z6413,Z1041,Z1041⟩,⟨Z1950,Z7316,Z1950,Z1950⟩,(R (R u120 Z2891 120) u128 128),Z4763⟩⟩,⟨⟨⟨Z276,(R Z5147 u127 127),Z276,Z276⟩,⟨(R u89 (R u74 Z1343 74) 89),Z6842,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨Z2189,Z7495,Z2189,Z2189⟩,Z3193⟩,⟨⟨Z519,Z5579,Z519,Z519⟩,⟨(R u96 Z1557 96),Z6968,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R (R Z2346 u77 77) u101 101),Z7629,(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,Z3618⟩,⟨⟨(R u2 Z900 2),Z6145,(R u2 Z900 2),(R u2 Z900 2)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z7102,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,Z2628,Z4160⟩,⟨⟨Z1140,Z6713,Z1140,Z1140⟩,⟨(R u37 Z1991 37),Z7361,(R u37 Z1991 37),(R u37 Z1991 37)⟩,(R (R (R Z2968 u50 50) u57 57) u186 186),Z4804⟩⟩,⟨⟨⟨Z310,Z5213,Z310,Z310⟩,⟨(R u89 Z1399 89),Z6867,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2227,Z7534,Z2227,Z2227⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z565,(R Z5752 u127 127),Z565,Z565⟩,⟨(R u96 Z1600 96),Z7007,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2385 112),Z7761,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3715⟩,⟨⟨Z989,(R Z6313 u77 77),Z989,Z989⟩,⟨Z1845,Z7143,Z1845,Z1845⟩,Z2754,Z4484⟩,⟨⟨Z1181,Z6739,Z1181,Z1181⟩,⟨(R u48 Z2032 48),(R Z7406 u77 77),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R (R (R Z3020 u51 51) u57 57) u187 187),Z4913⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z5059,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R u96 Z1235 96),(R Z6784 u77 77),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z7451 u77 77),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,(R Z3104 u128 128)⟩,⟨⟨Z359,Z5266,Z359,Z359⟩,⟨(R u96 Z1456 96),Z6922,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2260 48),Z7590,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3455⟩,⟨⟨Z724,Z6022,Z724,Z724⟩,⟨(R u96 Z1646 96),Z7059,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2453 u127 127),Z7822,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3880⟩,⟨⟨Z1025,Z6373,Z1025,Z1025⟩,⟨Z1870,(R Z7300 u77 77),Z1870,Z1870⟩,(R u120 Z2816 120),Z4742⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5104,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1307,Z6805,Z1307,Z1307⟩,⟨Z2164,(R Z7477 u77 77),Z2164,Z2164⟩,Z3158⟩,⟨⟨Z405,Z5409,Z405,Z405⟩,⟨(R u32 Z1522 32),Z6950,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2305,Z7614,Z2305,Z2305⟩,Z3564⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6090,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z7085,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,(R u112 Z2476 112),Z4052⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z6437,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1968,Z7323,Z1968,Z1968⟩,(R u113 Z2927 113),Z4770⟩⟩,⟨⟨⟨Z283,Z5173,Z283,Z283⟩,⟨Z1360,Z6847,Z1360,Z1360⟩,⟨Z2198,Z7499,Z2198,Z2198⟩,(R Z3208 u128 128)⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5658,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1561 96),Z6994,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2351 48),Z7735,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3656⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z6234 u77 77),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1815 u67 67) u115 115),Z7128,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R (R (R (R Z2651 u50 50) u51 51) u56 56) u180 180),Z4196⟩,⟨⟨(R Z1145 u85 85),Z6721,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2009,Z7367,Z2009,Z2009⟩,Z2988,Z4814⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z5223,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨Z1403,Z6873,Z1403,Z1403⟩,⟨Z2231,Z7538,Z2231,Z2231⟩,Z3337⟩,⟨⟨(R u74 Z593 74),(R Z5867 u127 127),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1606 96),Z7018,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2389 112),Z7776,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3761⟩,⟨⟨Z997,(R Z6330 u77 77),Z997,Z997⟩,⟨Z1850,Z7154,Z1850,Z1850⟩,(R (R (R Z2759 u50 50) u53 53) u182 182),Z4568⟩,⟨⟨Z1193,Z6745,Z1193,Z1193⟩,⟨(R u48 Z2045 48),(R Z7410 u77 77),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3028,Z4923⟩⟩⟩,⟨⟨⟨⟨(R (R u2 Z61 2) u10 10),Z5065,(R (R u2 Z61 2) u10 10),(R (R u2 Z61 2) u10 10)⟩,⟨(R u120 (R u96 Z1242 96) 120),(R Z6789 u77 77),(R u120 (R u96 Z1242 96) 120),(R u120 (R u96 Z1242 96) 120)⟩,⟨(R Z2131 u73 73),(R Z7456 u77 77),(R Z2131 u73 73),(R Z2131 u73 73)⟩,Z3115⟩,⟨⟨Z378,Z5286,Z378,Z378⟩,⟨(R u21 Z1474 21),Z6930,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u112 Z2274 112),Z7594,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3463⟩,⟨⟨Z739,Z6038,Z739,Z739⟩,⟨(R u96 Z1652 96),Z7066,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2460 48),Z7829,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3884⟩,⟨⟨Z1030,Z6383,Z1030,Z1030⟩,⟨(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165),(R Z7304 u77 77),(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165)⟩,(R u120 Z2867 120),Z4753⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5127,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u89 Z1335 89),Z6812,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u74 Z2169 74),(R Z7481 u77 77),(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3175⟩,⟨⟨(R u74 Z504 74),Z5476,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1533 32),Z6955,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u37 Z2313 37),Z7619,(R u37 Z2313 37),(R u37 Z2313 37)⟩,Z3575⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6113,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1762 u66 66) u114 114),Z7090,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,(R u112 Z2481 112),Z4080⟩,⟨⟨(R u21 Z1102 21),Z6549,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R Z1974 u101 101),Z7328,(R Z1974 u101 101),(R Z1974 u101 101)⟩,(R u113 (R u89 Z2934 89) 113),Z4775⟩⟩,⟨⟨⟨Z293,(R Z5186 u127 127),Z293,Z293⟩,⟨(R Z1382 u25 25),Z6852,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2205,Z7525,Z2205,Z2205⟩,Z3226⟩,⟨⟨Z545,Z5727,Z545,Z545⟩,⟨(R u32 Z1575 32),Z6998,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2361 48),Z7739,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3680⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z6255,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1821,Z7133,Z1821,Z1821⟩,(R u120 Z2673 120),Z4220⟩,⟨⟨(R u21 Z1159 21),Z6726,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2022,Z7378,Z2022,Z2022⟩,(R Z2996 u114 114),(R Z4858 u127 127)⟩⟩,⟨⟨⟨Z330,Z5230,Z330,Z330⟩,⟨(R u32 Z1414 32),Z6881,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2235,Z7549,Z2235,Z2235⟩,Z3394⟩,⟨⟨Z622,(R Z5895 u77 77),Z622,Z622⟩,⟨(R u32 Z1630 32),Z7022,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2404 48),Z7780,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3830⟩,⟨⟨Z1005,(R Z6338 u77 77),Z1005,Z1005⟩,⟨Z1856,Z7158,Z1856,Z1856⟩,Z2770,(R Z4648 u127 127)⟩,⟨⟨(R Z1197 u85 85),Z6765,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u120 (R u112 Z2064 112) 120),(R Z7417 u77 77),(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,(R (R Z3047 u115 115) u127 127),Z4929⟩⟩⟩,⟨⟨⟨⟨(R u2 Z155 2),Z5071,(R u2 Z155 2),(R u2 Z155 2)⟩,⟨(R u89 Z1281 89),Z6793,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2136,(R Z7468 u77 77),Z2136,Z2136⟩,Z3140⟩,⟨⟨Z383,Z5298,Z383,Z383⟩,⟨(R u21 Z1481 21),(R Z6937 u77 77),(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u112 Z2281 112),Z7599,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3510⟩,⟨⟨Z768,Z6047,Z768,Z768⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7072 u77 77),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u48 Z2466 48),Z3980⟩,⟨⟨Z1037,Z6389,Z1037,Z1037⟩,⟨(R u37 Z1931 37),Z7310,(R u37 Z1931 37),(R u37 Z1931 37)⟩,(R u120 Z2873 120),Z4759⟩⟩,⟨⟨⟨Z261,Z5140,Z261,Z261⟩,⟨(R u89 (R u74 Z1339 74) 89),Z6816,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R u74 Z2177 74),(R Z7488 u77 77),(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3181⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5537,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1547 96),Z6962,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2333,Z7624,Z2333,Z2333⟩,Z3614⟩,⟨⟨Z883,Z6131,Z883,Z883⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z7094,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,(R u113 Z2515 113),Z4104⟩,⟨⟨Z1134,Z6586,Z1134,Z1134⟩,⟨(R u37 Z1981 37),Z7356,(R u37 Z1981 37),(R u37 Z1981 37)⟩,Z2946,Z4782⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5202,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u89 Z1390 89),Z6863,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2219,Z7529,Z2219,Z2219⟩,Z3235⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5745,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1580 32),Z7003,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2375 112),Z7750,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3688⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z6293 u77 77),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1830,Z7138,Z1830,Z1830⟩,(R u113 Z2712 113),Z4276⟩,⟨⟨(R u21 Z1164 21),Z6732,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2026 u101 101),(R Z7401 u77 77),(R Z2026 u101 101),(R Z2026 u101 101)⟩,Z3005,(R Z4903 u127 127)⟩⟩,⟨⟨⟨Z340,Z5247,Z340,Z340⟩,⟨(R u32 Z1432 32),Z6892,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2239,Z7554,Z2239,Z2239⟩,Z3432⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5958,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1637 32),Z7029,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2410 48),Z7789,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3862⟩,⟨⟨Z1016,Z6350,Z1016,Z1016⟩,⟨Z1860,Z7165,Z1860,Z1860⟩,Z2780,(R Z4708 u127 127)⟩,⟨⟨(R u32 Z1203 32),Z6772,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2071 112),(R Z7421 u77 77),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3060,Z4971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R Z5056 u127 127),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨(R u32 Z1218 32),(R Z6779 u77 77),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2084,(R Z7448 u77 77),Z2084,Z2084⟩,(R Z3099 u128 128)⟩,⟨⟨(R Z349 u67 67),Z5262,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1450 96),Z6900,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2253 48),Z7565,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3451⟩,⟨⟨(R u74 Z715 74),Z5991,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1643 96),Z7054,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2432 112),Z7818,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3876⟩,⟨⟨Z1022,Z6365,Z1022,Z1022⟩,⟨Z1867,(R Z7294 u77 77),Z1867,Z1867⟩,(R (R (R (R Z2809 u51 51) u53 53) u56 56) u183 183),Z4737⟩⟩,⟨⟨⟨Z185,Z5093,Z185,Z185⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z6801,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨(R Z2158 u10 10),(R Z7473 u77 77),(R Z2158 u10 10),(R Z2158 u10 10)⟩,(R Z3155 u127 127)⟩,⟨⟨Z398,Z5332,Z398,Z398⟩,⟨(R (R Z1516 u77 77) u85 85),(R Z6945 u77 77),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u37 Z2300 37),Z7604,(R u37 Z2300 37),(R u37 Z2300 37)⟩,Z3540⟩,⟨⟨(R Z774 u77 77),Z6066,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u2 Z1725 2),(R Z7080 u77 77),(R u2 Z1725 2),(R u2 Z1725 2)⟩,(R u112 Z2472 112),Z4024⟩,⟨⟨(R u21 Z1044 21),Z6414,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1962,Z7318,Z1962,Z1962⟩,(R (R u120 Z2892 120) u128 128),(R Z4767 u127 127)⟩⟩,⟨⟨⟨Z277,Z5152,Z277,Z277⟩,⟨(R u74 Z1347 74),Z6843,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2191,Z7496,Z2191,Z2191⟩,Z3201⟩,⟨⟨Z522,(R Z5580 u127 127),Z522,Z522⟩,⟨(R u96 Z1558 96),Z6969,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R (R Z2347 u77 77) u101 101),Z7630,(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,Z3619⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z6149,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨Z1796,Z7103,Z1796,Z1796⟩,Z2648,Z4168⟩,⟨⟨Z1141,(R Z6716 u77 77),Z1141,Z1141⟩,⟨(R u37 Z1993 37),Z7363,(R u37 Z1993 37),(R u37 Z1993 37)⟩,(R (R (R Z2970 u50 50) u57 57) u186 186),Z4806⟩⟩,⟨⟨⟨Z320,Z5215,Z320,Z320⟩,⟨(R u89 Z1400 89),Z6868,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2228,Z7535,Z2228,Z2228⟩,Z3333⟩,⟨⟨(R Z588 u10 10),Z5825,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1601 96),Z7008,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2386 112),Z7764,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3758⟩,⟨⟨Z992,(R Z6315 u77 77),Z992,Z992⟩,⟨Z1846,Z7144,Z1846,Z1846⟩,(R (R (R (R Z2755 u50 50) u53 53) u56 56) u182 182),Z4492⟩,⟨⟨Z1184,Z6741,Z1184,Z1184⟩,⟨(R u48 Z2035 48),(R Z7407 u77 77),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R (R (R Z3021 u51 51) u57 57) u187 187),Z4916⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z5062,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R u120 (R u96 Z1236 96) 120),(R Z6786 u77 77),(R u120 (R u96 Z1236 96) 120),(R u120 (R u96 Z1236 96) 120)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z7452 u77 77),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,Z3105⟩,⟨⟨Z365,(R Z5267 u127 127),Z365,Z365⟩,⟨(R u96 Z1457 96),Z6923,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2261 48),Z7591,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3456⟩,⟨⟨Z735,Z6026,Z735,Z735⟩,⟨(R u96 Z1648 96),Z7061,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2456 48),Z7825,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3881⟩,⟨⟨Z1027,Z6374,Z1027,Z1027⟩,⟨(R u37 Z1873 37),(R Z7301 u77 77),(R u37 Z1873 37),(R u37 Z1873 37)⟩,(R u120 Z2817 120),Z4743⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5110,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R Z1328 u10 10) u25 25),Z6808,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨(R u74 Z2166 74),(R Z7478 u77 77),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3163⟩,⟨⟨(R u74 Z497 74),(R Z5417 u127 127),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1523 32),Z6952,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u37 Z2306 37),Z7615,(R u37 Z2306 37),(R u37 Z2306 37)⟩,Z3566⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6098,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1749,Z7086,Z1749,Z1749⟩,(R u112 Z2477 112),Z4056⟩,⟨⟨Z1095,Z6439,Z1095,Z1095⟩,⟨Z1969,Z7325,Z1969,Z1969⟩,(R u113 (R u89 Z2928 89) 113),Z4771⟩⟩,⟨⟨⟨Z287,Z5178,Z287,Z287⟩,⟨Z1369,Z6849,Z1369,Z1369⟩,⟨Z2201,Z7500,Z2201,Z2201⟩,(R Z3210 u128 128)⟩,⟨⟨(R (R Z537 u3 3) u139 139),Z5700,(R (R Z537 u3 3) u139 139),(R (R Z537 u3 3) u139 139)⟩,⟨Z1572,Z6995,Z1572,Z1572⟩,⟨(R u48 Z2352 48),Z7736,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3658⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z6237,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1817 u67 67) u115 115),Z7130,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,(R (R (R Z2652 u50 50) u51 51) u180 180),Z4204⟩,⟨⟨Z1148,Z6722,Z1148,Z1148⟩,⟨Z2010,Z7368,Z2010,Z2010⟩,Z2991,Z4818⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z5224,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z1404,Z6874,Z1404,Z1404⟩,⟨Z2232,Z7546,Z2232,Z2232⟩,Z3339⟩,⟨⟨(R u74 Z606 74),(R Z5868 u127 127),(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1627 32),Z7019,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2390 112),Z7777,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3762⟩,⟨⟨Z999,(R Z6333 u77 77),Z999,Z999⟩,⟨Z1851,Z7155,Z1851,Z1851⟩,(R u120 Z2763 120),Z4600⟩,⟨⟨Z1194,Z6746,Z1194,Z1194⟩,⟨(R u48 Z2048 48),(R Z7413 u77 77),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3029,Z4924⟩⟩⟩,⟨⟨⟨⟨Z141,Z5067,Z141,Z141⟩,⟨(R u96 Z1244 96),(R Z6790 u77 77),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2133 u73 73),(R Z7457 u77 77),(R Z2133 u73 73),(R Z2133 u73 73)⟩,Z3121⟩,⟨⟨Z379,Z5287,Z379,Z379⟩,⟨(R u21 Z1475 21),(R Z6932 u77 77),(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R u112 Z2275 112),Z7595,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3465⟩,⟨⟨Z748,(R Z6042 u77 77),Z748,Z748⟩,⟨(R u96 Z1653 96),Z7067,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2461 48),Z7836,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3885⟩,⟨⟨Z1031,Z6385,Z1031,Z1031⟩,⟨Z1924,(R Z7305 u77 77),Z1924,Z1924⟩,(R u120 Z2869 120),Z4754⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5133,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u89 (R u74 Z1336 74) 89),Z6813,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨Z2170,(R Z7482 u77 77),Z2170,Z2170⟩,Z3176⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5494,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1534 32),Z6957,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2314,Z7621,Z2314,Z2314⟩,Z3589⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6114,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1763 u66 66) u114 114),Z7091,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,(R u112 Z2483 112),Z4088⟩,⟨⟨(R u21 Z1104 21),Z6573,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1977,Z7330,Z1977,Z1977⟩,(R u113 Z2936 113),Z4777⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5195,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1385,Z6853,Z1385,Z1385⟩,⟨Z2209,Z7526,Z2209,Z2209⟩,Z3228⟩,⟨⟨Z548,Z5733,Z548,Z548⟩,⟨(R u32 Z1576 32),Z6999,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2362 48),Z7740,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3683⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z6265,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1822,Z7134,Z1822,Z1822⟩,Z2674,Z4228⟩,⟨⟨(R u21 Z1160 21),Z6727,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2023,Z7379,Z2023,Z2023⟩,(R Z2997 u114 114),Z4863⟩⟩,⟨⟨⟨Z334,Z5237,Z334,Z334⟩,⟨(R u32 Z1419 32),Z6883,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2236,Z7550,Z2236,Z2236⟩,Z3395⟩,⟨⟨Z628,Z5951,Z628,Z628⟩,⟨(R u32 Z1633 32),Z7023,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2405 48),Z7781,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3859⟩,⟨⟨Z1009,(R Z6342 u77 77),Z1009,Z1009⟩,⟨Z1857,Z7159,Z1857,Z1857⟩,(R u120 Z2774 120),Z4652⟩,⟨⟨(R Z1198 u85 85),Z6766,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2065 112),(R Z7418 u77 77),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R (R Z3051 u115 115) u127 127),Z4932⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z5072 u127 127),Z158,Z158⟩,⟨(R u89 Z1284 89),Z6796,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨Z2138,(R Z7469 u77 77),Z2138,Z2138⟩,Z3141⟩,⟨⟨Z385,Z5304,Z385,Z385⟩,⟨(R u21 Z1486 21),(R Z6939 u77 77),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u112 Z2285 112),Z7600,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3512⟩,⟨⟨Z770,Z6061,Z770,Z770⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7073 u77 77),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u48 Z2467 48),Z3984⟩,⟨⟨Z1038,Z6391,Z1038,Z1038⟩,⟨(R u37 Z1932 37),Z7311,(R u37 Z1932 37),(R u37 Z1932 37)⟩,(R u120 Z2876 120),Z4760⟩⟩,⟨⟨⟨Z262,Z5143,Z262,Z262⟩,⟨(R u89 Z1340 89),Z6817,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u74 Z2180 74),Z7491,(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3182⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5540,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1548 96),Z6964,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2342 u101 101),Z7625,(R Z2342 u101 101),(R Z2342 u101 101)⟩,Z3615⟩,⟨⟨Z894,Z6133,Z894,Z894⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),Z7097,(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,(R u113 Z2516 113),Z4124⟩,⟨⟨Z1137,Z6650,Z1137,Z1137⟩,⟨(R u37 Z1988 37),Z7357,(R u37 Z1988 37),(R u37 Z1988 37)⟩,Z2959,Z4787⟩⟩,⟨⟨⟨Z300,Z5203,Z300,Z300⟩,⟨Z1394,Z6864,Z1394,Z1394⟩,⟨Z2223,Z7530,Z2223,Z2223⟩,Z3236⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R Z5746 u127 127),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1581 32),Z7004,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2376 112),Z7752,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3707⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z6294 u77 77),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1840,Z7139,Z1840,Z1840⟩,(R u113 Z2718 113),Z4392⟩,⟨⟨Z1167,(R Z6733 u77 77),Z1167,Z1167⟩,⟨(R Z2027 u101 101),(R Z7402 u77 77),(R Z2027 u101 101),(R Z2027 u101 101)⟩,Z3006,Z4904⟩⟩,⟨⟨⟨Z341,Z5253,Z341,Z341⟩,⟨(R u96 Z1440 96),Z6894,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2240,Z7556,Z2240,Z2240⟩,Z3433⟩,⟨⟨(R Z694 u10 10),Z5966,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1638 32),Z7030,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2411 48),Z7790,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3864⟩,⟨⟨Z1017,Z6351,Z1017,Z1017⟩,⟨Z1863,Z7166,Z1863,Z1863⟩,(R Z2785 u114 114),(R Z4732 u127 127)⟩,⟨⟨(R u32 Z1206 32),Z6773,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u120 (R u112 Z2073 112) 120),(R Z7422 u77 77),(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,Z3061,Z5007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z5057,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R u96 Z1229 96),(R Z6780 u77 77),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z7449 u77 77),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,(R Z3101 u128 128)⟩,⟨⟨(R Z351 u67 67),Z5263,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1451 96),Z6918,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2255 48),Z7566,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3452⟩,⟨⟨(R u74 Z716 74),Z6014,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u96 Z1644 96),Z7055,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2434 112),Z7819,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3878⟩,⟨⟨Z1023,Z6366,Z1023,Z1023⟩,⟨Z1868,(R Z7297 u77 77),Z1868,Z1868⟩,(R (R (R (R Z2810 u51 51) u53 53) u56 56) u183 183),Z4739⟩⟩,⟨⟨⟨Z186,Z5097,Z186,Z186⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z6802,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨(R Z2159 u10 10),(R Z7474 u77 77),(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3156⟩,⟨⟨Z403,Z5368,Z403,Z403⟩,⟨(R u32 Z1520 32),Z6946,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2302,Z7612,Z2302,Z2302⟩,Z3542⟩,⟨⟨Z775,Z6074,Z775,Z775⟩,⟨(R u2 Z1727 2),(R Z7081 u77 77),(R u2 Z1727 2),(R u2 Z1727 2)⟩,(R u112 Z2473 112),Z4028⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z6429,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1963,Z7319,Z1963,Z1963⟩,(R u113 Z2921 113),Z4768⟩⟩,⟨⟨⟨Z281,Z5160,Z281,Z281⟩,⟨(R u74 Z1350 74),Z6844,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2192,Z7497,Z2192,Z2192⟩,(R Z3206 u128 128)⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),(R Z5586 u127 127),(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1559 96),Z6970,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2349 48),Z7631,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3620⟩,⟨⟨Z920,Z6150,Z920,Z920⟩,⟨(R Z1812 u115 115),Z7104,(R Z1812 u115 115),(R Z1812 u115 115)⟩,(R (R (R (R Z2649 u50 50) u51 51) u56 56) u180 180),Z4172⟩,⟨⟨(R Z1142 u85 85),Z6717,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1996,Z7365,Z1996,Z1996⟩,Z2984,Z4808⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z5216,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨(R u89 Z1401 89),Z6870,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2229,Z7536,Z2229,Z2229⟩,Z3334⟩,⟨⟨Z590,Z5830,Z590,Z590⟩,⟨(R u96 Z1603 96),Z7016,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2387 112),Z7765,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3759⟩,⟨⟨Z993,(R Z6322 u77 77),Z993,Z993⟩,⟨Z1847,Z7152,Z1847,Z1847⟩,(R (R (R (R Z2756 u50 50) u53 53) u56 56) u182 182),Z4536⟩,⟨⟨Z1191,Z6742,Z1191,Z1191⟩,⟨(R u48 Z2039 48),(R Z7408 u77 77),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R (R (R Z3023 u51 51) u57 57) u187 187),Z4921⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z5063,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R u96 Z1238 96),(R Z6787 u77 77),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2110,(R Z7454 u77 77),Z2110,Z2110⟩,Z3108⟩,⟨⟨Z374,Z5272,Z374,Z374⟩,⟨(R u96 Z1458 96),Z6925,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2269 112),Z7592,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3460⟩,⟨⟨Z736,Z6030,Z736,Z736⟩,⟨(R u96 Z1649 96),Z7063,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2457 48),Z7826,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3882⟩,⟨⟨Z1028,Z6375,Z1028,Z1028⟩,⟨(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165),(R Z7302 u77 77),(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165)⟩,(R u120 Z2823 120),Z4746⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5116,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R Z1330 u10 10) u25 25),Z6809,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2167,(R Z7479 u77 77),Z2167,Z2167⟩,Z3164⟩,⟨⟨(R u74 Z498 74),Z5455,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1531 32),Z6953,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u37 Z2310 37),Z7616,(R u37 Z2310 37),(R u37 Z2310 37)⟩,Z3568⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6105,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1759 u114 114),Z7088,(R Z1759 u114 114),(R Z1759 u114 114)⟩,(R u112 Z2478 112),Z4064⟩,⟨⟨(R u21 Z1099 21),Z6533,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R Z1971 u101 101),Z7326,(R Z1971 u101 101),(R Z1971 u101 101)⟩,(R u113 Z2930 113),Z4773⟩⟩,⟨⟨⟨Z288,Z5184,Z288,Z288⟩,⟨Z1378,Z6850,Z1378,Z1378⟩,⟨Z2203,Z7522,Z2203,Z2203⟩,Z3222⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5712,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1573 32),Z6996,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2359 48),Z7737,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3660⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z6238,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1818,Z7131,Z1818,Z1818⟩,(R u120 Z2671 120),Z4212⟩,⟨⟨(R u21 Z1149 21),Z6724,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2020,Z7369,Z2020,Z2020⟩,(R Z2993 u114 114),Z4854⟩⟩,⟨⟨⟨Z328,Z5227,Z328,Z328⟩,⟨Z1405,Z6877,Z1405,Z1405⟩,⟨Z2233,Z7547,Z2233,Z2233⟩,Z3392⟩,⟨⟨Z616,(R Z5872 u127 127),Z616,Z616⟩,⟨(R u32 Z1628 32),Z7020,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2402 48),Z7778,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3763⟩,⟨⟨Z1002,(R Z6334 u77 77),Z1002,Z1002⟩,⟨Z1852,Z7156,Z1852,Z1852⟩,(R u120 Z2764 120),Z4628⟩,⟨⟨(R Z1195 u85 85),Z6747,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2058 112),(R Z7414 u77 77),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3035,Z4926⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),Z5068,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨(R u120 (R u96 Z1245 96) 120),(R Z6791 u77 77),(R u120 (R u96 Z1245 96) 120),(R u120 (R u96 Z1245 96) 120)⟩,⟨(R Z2134 u73 73),(R Z7459 u77 77),(R Z2134 u73 73),(R Z2134 u73 73)⟩,(R (R (R Z3130 u53 53) u57 57) u189 189)⟩,⟨⟨Z380,(R Z5291 u127 127),Z380,Z380⟩,⟨Z1476,(R Z6933 u77 77),Z1476,Z1476⟩,⟨(R u112 Z2279 112),Z7596,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3467⟩,⟨⟨Z749,Z6045,Z749,Z749⟩,⟨(R u96 Z1655 96),(R Z7068 u77 77),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2462 48),Z7848,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3886⟩,⟨⟨Z1034,Z6386,Z1034,Z1034⟩,⟨(R u37 Z1927 37),(R Z7306 u77 77),(R u37 Z1927 37),(R u37 Z1927 37)⟩,(R u120 Z2870 120),Z4757⟩⟩,⟨⟨⟨(R (R (R Z244 u77 77) u85 85) u101 101),Z5138,(R (R (R Z244 u77 77) u85 85) u101 101),(R (R (R Z244 u77 77) u85 85) u101 101)⟩,⟨(R u89 Z1337 89),Z6814,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u74 Z2171 74),(R Z7483 u77 77),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3179⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5501,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1535 32),Z6958,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u37 Z2315 37),Z7622,(R u37 Z2315 37),(R u37 Z2315 37)⟩,Z3591⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6115,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1765,Z7092,Z1765,Z1765⟩,(R u112 Z2485 112),Z4092⟩,⟨⟨(R u21 Z1105 21),Z6581,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1978 37),Z7353,(R u37 Z1978 37),(R u37 Z1978 37)⟩,(R u113 (R u89 Z2937 89) 113),Z4778⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5197,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u89 Z1388 89),Z6854,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2217,Z7527,Z2217,Z2217⟩,Z3229⟩,⟨⟨Z557,Z5738,Z557,Z557⟩,⟨(R u32 Z1577 32),Z7000,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2363 48),Z7748,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3684⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z6266,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1824,Z7135,Z1824,Z1824⟩,(R (R Z2678 u114 114) u115 115),Z4232⟩,⟨⟨(R u21 Z1161 21),Z6729,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R Z2024 u101 101),Z7393,(R Z2024 u101 101),(R Z2024 u101 101)⟩,(R Z2998 u114 114),Z4896⟩⟩,⟨⟨⟨Z335,Z5241,Z335,Z335⟩,⟨(R u32 Z1425 32),Z6885,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2237,Z7551,Z2237,Z2237⟩,Z3397⟩,⟨⟨Z634,Z5953,Z634,Z634⟩,⟨(R u32 Z1634 32),Z7025,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2407 48),Z7782,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3860⟩,⟨⟨Z1010,(R Z6346 u77 77),Z1010,Z1010⟩,⟨Z1858,Z7160,Z1858,Z1858⟩,(R u120 Z2775 120),Z4676⟩,⟨⟨Z1199,Z6769,Z1199,Z1199⟩,⟨(R u112 Z2067 112),(R Z7419 u77 77),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3052,(R Z4936 u127 127)⟩⟩⟩,⟨⟨⟨⟨Z159,Z5077,Z159,Z159⟩,⟨(R u89 Z1293 89),Z6797,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨Z2139,(R Z7470 u77 77),Z2139,Z2139⟩,(R Z3152 u127 127)⟩,⟨⟨Z386,Z5305,Z386,Z386⟩,⟨(R Z1489 u25 25),(R Z6940 u77 77),(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u112 Z2286 112),Z7601,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3514⟩,⟨⟨(R Z771 u77 77),Z6062,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7075 u77 77),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u48 Z2468 48),Z3988⟩,⟨⟨Z1039,Z6409,Z1039,Z1039⟩,⟨(R u37 Z1934 37),Z7313,(R u37 Z1934 37),(R u37 Z1934 37)⟩,(R u120 Z2885 120),Z4761⟩⟩,⟨⟨⟨Z263,Z5145,Z263,Z263⟩,⟨(R u89 (R u74 Z1341 74) 89),Z6839,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R u74 Z2182 74),Z7492,(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3184⟩,⟨⟨Z512,(R Z5541 u127 127),Z512,Z512⟩,⟨(R u96 Z1549 96),Z6966,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R (R Z2343 u77 77) u101 101),Z7626,(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,Z3616⟩,⟨⟨(R u2 Z895 2),Z6134,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z7098,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,(R u113 Z2518 113),Z4148⟩,⟨⟨Z1138,Z6653,Z1138,Z1138⟩,⟨(R u37 Z1989 37),Z7358,(R u37 Z1989 37),(R u37 Z1989 37)⟩,Z2965,Z4800⟩⟩,⟨⟨⟨Z308,Z5211,Z308,Z308⟩,⟨(R u89 Z1397 89),Z6865,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2225,Z7532,Z2225,Z2225⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R Z563 u67 67),Z5750,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1582 32),Z7005,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2377 112),Z7753,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3708⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z6295 u77 77),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1843,Z7140,Z1843,Z1843⟩,(R (R Z2731 u85 85) u101 101),Z4400⟩,⟨⟨Z1173,Z6734,Z1173,Z1173⟩,⟨Z2028,(R Z7404 u77 77),Z2028,Z2028⟩,Z3009,Z4910⟩⟩,⟨⟨⟨Z346,Z5258,Z346,Z346⟩,⟨(R u96 Z1444 96),Z6895,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2241,Z7558,Z2241,Z2241⟩,Z3434⟩,⟨⟨Z695,Z5974,Z695,Z695⟩,⟨(R u32 Z1639 32),Z7031,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2428 112),Z7792,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3873⟩,⟨⟨Z1018,Z6361,Z1018,Z1018⟩,⟨Z1864,Z7168,Z1864,Z1864⟩,Z2787,Z4733⟩,⟨⟨(R u32 Z1209 32),Z6774,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2074 112),(R Z7444 u77 77),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3077,(R Z5011 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z5058,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨(R u96 Z1232 96),(R Z6783 u77 77),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z7450 u77 77),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,(R Z3103 u128 128)⟩,⟨⟨(R Z352 u67 67),Z5265,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1452 96),Z6919,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2259 48),Z7588,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3454⟩,⟨⟨(R Z721 u77 77),Z6018,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1645 96),Z7058,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2436 112),Z7820,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3879⟩,⟨⟨Z1024,Z6367,Z1024,Z1024⟩,⟨Z1869,(R Z7298 u77 77),Z1869,Z1869⟩,(R (R (R Z2813 u51 51) u53 53) u183 183),Z4740⟩⟩,⟨⟨⟨Z187,Z5100,Z187,Z187⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z6804,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨(R Z2162 u10 10),(R Z7475 u77 77),(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R Z3157 u127 127)⟩,⟨⟨Z404,Z5403,Z404,Z404⟩,⟨(R u32 Z1521 32),Z6949,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u37 Z2304 37),Z7613,(R u37 Z2304 37),(R u37 Z2304 37)⟩,Z3543⟩,⟨⟨Z777,Z6081,Z777,Z777⟩,⟨(R u2 Z1730 2),Z7082,(R u2 Z1730 2),(R u2 Z1730 2)⟩,(R u112 Z2474 112),Z4032⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z6434,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1967,Z7322,Z1967,Z1967⟩,(R u113 Z2924 113),Z4769⟩⟩,⟨⟨⟨Z282,Z5167,Z282,Z282⟩,⟨(R u74 Z1353 74),Z6846,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2197,Z7498,Z2197,Z2197⟩,(R Z3207 u128 128)⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5603,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1560 96),Z6992,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2350 48),Z7734,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3654⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z6153,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R Z1814 u67 67) u115 115),Z7106,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R (R (R (R Z2650 u50 50) u51 51) u56 56) u180 180),Z4192⟩,⟨⟨(R Z1143 u85 85),Z6718,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2002,Z7366,Z2002,Z2002⟩,Z2985,Z4811⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z5217,(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨(R u89 Z1402 89),Z6871,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2230,Z7537,Z2230,Z2230⟩,Z3335⟩,⟨⟨(R Z591 u10 10),Z5866,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1604 96),Z7017,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2388 112),Z7768,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3760⟩,⟨⟨Z995,(R Z6326 u77 77),Z995,Z995⟩,⟨Z1848,Z7153,Z1848,Z1848⟩,(R (R (R (R Z2757 u50 50) u53 53) u56 56) u182 182),Z4556⟩,⟨⟨Z1192,Z6743,Z1192,Z1192⟩,⟨(R u48 Z2041 48),(R Z7409 u77 77),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R (R (R Z3025 u51 51) u57 57) u187 187),Z4922⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z5064,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u96 Z1241 96),(R Z6788 u77 77),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2130,(R Z7455 u77 77),Z2130,Z2130⟩,Z3109⟩,⟨⟨Z377,Z5280,Z377,Z377⟩,⟨Z1466,Z6928,Z1466,Z1466⟩,⟨(R u112 Z2273 112),Z7593,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3462⟩,⟨⟨Z737,Z6037,Z737,Z737⟩,⟨(R u96 Z1650 96),Z7064,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2458 48),Z7828,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3883⟩,⟨⟨Z1029,Z6381,Z1029,Z1029⟩,⟨(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165),(R Z7303 u77 77),(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165)⟩,(R (R Z2839 u115 115) u127 127),Z4751⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5122,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R Z1333 u10 10),Z6811,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2168,(R Z7480 u77 77),Z2168,Z2168⟩,Z3165⟩,⟨⟨(R u74 Z501 74),Z5459,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1532 32),Z6954,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u37 Z2312 37),Z7617,(R u37 Z2312 37),(R u37 Z2312 37)⟩,Z3572⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6110 u77 77),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1761 u66 66) u114 114),Z7089,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,(R u112 Z2480 112),Z4068⟩,⟨⟨(R u21 Z1101 21),Z6541,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R Z1972 u101 101),Z7327,(R Z1972 u101 101),(R Z1972 u101 101)⟩,(R u113 Z2933 113),Z4774⟩⟩,⟨⟨⟨Z289,Z5185,Z289,Z289⟩,⟨Z1380,Z6851,Z1380,Z1380⟩,⟨Z2204,Z7524,Z2204,Z2204⟩,Z3225⟩,⟨⟨Z544,Z5720,Z544,Z544⟩,⟨(R u32 Z1574 32),Z6997,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2360 48),Z7738,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3675⟩,⟨⟨Z936,Z6253,Z936,Z936⟩,⟨Z1820,Z7132,Z1820,Z1820⟩,(R u120 Z2672 120),Z4216⟩,⟨⟨(R u21 Z1152 21),Z6725,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2021,Z7377,Z2021,Z2021⟩,(R Z2994 u114 114),Z4857⟩⟩,⟨⟨⟨Z329,Z5229,Z329,Z329⟩,⟨Z1411,Z6879,Z1411,Z1411⟩,⟨Z2234,Z7548,Z2234,Z2234⟩,Z3393⟩,⟨⟨Z621,Z5879,Z621,Z621⟩,⟨(R u32 Z1629 32),Z7021,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2403 48),Z7779,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3764⟩,⟨⟨Z1004,(R Z6335 u77 77),Z1004,Z1004⟩,⟨Z1854,Z7157,Z1854,Z1854⟩,Z2769,Z4640⟩,⟨⟨(R Z1196 u85 85),(R Z6764 u77 77),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u112 Z2061 112),(R Z7416 u77 77),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R (R Z3046 u115 115) u127 127),Z4928⟩⟩⟩,⟨⟨⟨⟨(R u2 Z153 2),Z5070,(R u2 Z153 2),(R u2 Z153 2)⟩,⟨(R u120 (R u96 Z1247 96) 120),(R Z6792 u77 77),(R u120 (R u96 Z1247 96) 120),(R u120 (R u96 Z1247 96) 120)⟩,⟨(R Z2135 u73 73),(R Z7460 u77 77),(R Z2135 u73 73),(R Z2135 u73 73)⟩,(R (R (R Z3131 u53 53) u57 57) u189 189)⟩,⟨⟨Z382,Z5293,Z382,Z382⟩,⟨(R u21 Z1480 21),(R Z6936 u77 77),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u112 Z2280 112),Z7598,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3508⟩,⟨⟨Z767,Z6046,Z767,Z767⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z7069 u77 77),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,(R u48 Z2464 48),Z3976⟩,⟨⟨Z1036,Z6387,Z1036,Z1036⟩,⟨(R u37 Z1930 37),Z7307,(R u37 Z1930 37),(R u37 Z1930 37)⟩,(R u120 Z2872 120),Z4758⟩⟩,⟨⟨⟨Z247,Z5139,Z247,Z247⟩,⟨(R u89 Z1338 89),Z6815,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u74 Z2172 74),(R Z7484 u77 77),(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3180⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5524,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1546 96),Z6961,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2327,Z7623,Z2327,Z2327⟩,Z3593⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6129,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1770,Z7093,Z1770,Z1770⟩,(R (R u112 Z2487 112) u128 128),Z4100⟩,⟨⟨Z1133,Z6582,Z1133,Z1133⟩,⟨(R u37 Z1980 37),Z7355,(R u37 Z1980 37),(R u37 Z1980 37)⟩,(R u113 (R u89 Z2939 89) 113),Z4779⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5198,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u89 Z1389 89),Z6855,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2218,Z7528,Z2218,Z2218⟩,Z3234⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5744,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1579 32),Z7002,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2364 48),Z7749,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3686⟩,⟨⟨Z967,Z6290,Z967,Z967⟩,⟨Z1828,Z7136,Z1828,Z1828⟩,(R u113 Z2708 113),Z4236⟩,⟨⟨(R u21 Z1163 21),Z6730,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R Z2025 u101 101),(R Z7398 u77 77),(R Z2025 u101 101),(R Z2025 u101 101)⟩,Z2999,(R Z4897 u127 127)⟩⟩,⟨⟨⟨Z336,Z5242,Z336,Z336⟩,⟨(R u32 Z1430 32),Z6891,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2238,Z7553,Z2238,Z2238⟩,Z3399⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5954,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1636 32),Z7026,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2409 48),Z7783,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3861⟩,⟨⟨Z1014,Z6349,Z1014,Z1014⟩,⟨Z1859,Z7162,Z1859,Z1859⟩,(R u120 Z2776 120),Z4704⟩,⟨⟨(R Z1200 u85 85),Z6770,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u120 (R u112 Z2070 112) 120),(R Z7420 u77 77),(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,Z3054,Z4940⟩⟩⟩,⟨⟨⟨⟨Z161,Z5083,Z161,Z161⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z6799,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2142,(R Z7471 u77 77),Z2142,Z2142⟩,(R Z3153 u127 127)⟩,⟨⟨Z391,(R Z5306 u127 127),Z391,Z391⟩,⟨(R u89 Z1499 89),(R Z6941 u77 77),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2287 112),Z7602,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3515⟩,⟨⟨(R Z772 u77 77),Z6063,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1712,(R Z7076 u77 77),Z1712,Z1712⟩,(R u48 Z2469 48),Z3992⟩,⟨⟨Z1040,Z6410,Z1040,Z1040⟩,⟨Z1943,Z7315,Z1943,Z1943⟩,(R (R u120 Z2890 120) u128 128),Z4762⟩⟩,⟨⟨⟨Z275,Z5146,Z275,Z275⟩,⟨(R u89 Z1342 89),Z6841,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2183,Z7494,Z2183,Z2183⟩,Z3189⟩,⟨⟨Z518,Z5572,Z518,Z518⟩,⟨(R u96 Z1556 96),Z6967,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R (R Z2345 u77 77) u101 101),Z7627,(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,Z3617⟩,⟨⟨(R u2 Z897 2),Z6142,(R u2 Z897 2),(R u2 Z897 2)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z7100,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z4152⟩,⟨⟨Z1139,Z6686,Z1139,Z1139⟩,⟨(R u37 Z1990 37),Z7360,(R u37 Z1990 37),(R u37 Z1990 37)⟩,(R (R (R Z2967 u50 50) u57 57) u186 186),Z4802⟩⟩,⟨⟨⟨Z309,Z5212,Z309,Z309⟩,⟨(R u89 Z1398 89),Z6866,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2226,Z7533,Z2226,Z2226⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R Z5751 u127 127),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1599 96),Z7006,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2378 112),Z7755,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3710⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z6298 u77 77),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1844,Z7141,Z1844,Z1844⟩,Z2734,Z4404⟩,⟨⟨Z1180,Z6738,Z1180,Z1180⟩,⟨(R Z2029 u101 101),(R Z7405 u77 77),(R Z2029 u101 101),(R Z2029 u101 101)⟩,Z3018,Z4912⟩⟩,⟨⟨⟨(R Z347 u67 67),Z5259,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1445 96),Z6898,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2242,Z7562,Z2242,Z2242⟩,Z3437⟩,⟨⟨(R Z697 u10 10),Z5978,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1640 32),Z7032,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2429 112),Z7794,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3874⟩,⟨⟨Z1019,Z6362,Z1019,Z1019⟩,⟨Z1865,Z7172,Z1865,Z1865⟩,Z2807,Z4734⟩,⟨⟨(R u32 Z1212 32),Z6775,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u120 (R u112 Z2076 112) 120),(R Z7446 u77 77),(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,Z3078,Z5049⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26488 ok26488)
