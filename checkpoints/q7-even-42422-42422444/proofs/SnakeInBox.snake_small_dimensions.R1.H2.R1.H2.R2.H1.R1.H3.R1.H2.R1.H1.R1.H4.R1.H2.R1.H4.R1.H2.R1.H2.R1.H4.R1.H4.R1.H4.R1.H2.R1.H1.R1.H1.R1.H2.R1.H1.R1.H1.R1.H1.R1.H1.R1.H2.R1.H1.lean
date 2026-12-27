import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s18864 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 127553416003606) (lf 90117) (lf 90117)) (lf 8120639513) (lf 1126020867820241050) (lf 3391773)) (node (node (lf 96217938927759) (lf 127557442535506) (lf 96217938927759) (lf 96217938927759)) (lf 680003) (lf 136355549880520) (lf 3244397)) (node (lf 10404369013426366930954) (lf 1062970472298815628) (lf 2007157) (lf 963877533915988008)) (node (lf 15637749897) (lf 14564368581) (lf 14020088509751603462204) (lf 9002641686692668473352))) (node (node (node (lf 40133852274697) (lf 107763145932836) (lf 40133852274697) (lf 40133852274697)) (lf 138001394393243) (lf 16980353229) (lf 3326259)) (node (lf 114908697059469) (lf 1468216364308684866) (lf 59930564993069) (lf 3539321)) (node (lf 12684861595) (lf 1071971074416623758) (lf 1684415537923154006) (lf 1135014320695902262)) (node (lf 11879702671) (lf 119311441649815) (lf 140204578889919) (lf 9002893888271801679880))) (node (node (node (lf 1812045835) (lf 130855172161606) (lf 1812045835) (lf 1812045835)) (lf 12685058221) (lf 17114587351) (lf 3162451)) (node (lf 14228553880) (lf 128106595147973) (lf 13503584177088541573166) (lf 927820693310562320)) (node (lf 105014031999119) (lf 16174948553) (lf 13872496543863466033208) (lf 963883583041880142)) (node (lf 16174686381) (lf 9076798001593970114710) (lf 3293443) (lf 7305793435686459179020))) (node (node (node (lf 112711552868493) (lf 137455329034356) (lf 112711552868493) (lf 112711552868493)) (lf 17114325175) (lf 1925315) (lf 3514795)) (node (lf 48929945346057) (lf 8560262138234951729288) (lf 132507192107217) (lf 954870333855924252)) (node (lf 12282355881) (lf 51132995625029) (lf 13946306041455445753914) (lf 1117024657037197379)) (node (lf 16443154597) (lf 16711884953) (lf 3244303) (lf 115458251046926)))) (node (node (node (node (lf 1597579) (lf 135249997512726) (lf 1597579) (lf 1597579)) (lf 16711622839) (lf 6241869901) (lf 3490079)) (node (node (lf 113811198697611) (lf 135254024044626) (lf 113811198697611) (lf 113811198697611)) (lf 1613893) (lf 1925227) (lf 3457393)) (node (lf 120407060603019) (lf 61028197523471) (lf 1675405039931916340) (lf 1135014319756378152)) (node (lf 97318390243469) (lf 16443416773) (lf 139105067180221) (lf 82472499068936))) (node (node (node (lf 9740205152083120300036) (lf 1605700) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 137451571470490) (lf 6376087639) (lf 3473729)) (node (lf 792713258540826760) (lf 963883583378350274) (lf 139104127639757) (lf 3277179)) (node (lf 14832345229) (lf 5436465225) (lf 140204444672183) (lf 1135014320964337722)) (node (lf 16040452239) (lf 135804116164807) (lf 140204310388927) (lf 130851011411976))) (node (node (node (lf 10403045515) (lf 1720402) (lf 10403045515) (lf 10403045515)) (lf 16980091053) (lf 17114587295) (lf 3293523)) (node (lf 47832447049751) (lf 128107668906183) (lf 140203773255855) (lf 1116971880478695440)) (node (lf 999903581552427150) (lf 50033618231379) (lf 136905775456473) (lf 1144027563506122819)) (node (lf 3959873589) (lf 5973385289) (lf 3391749) (lf 9076680866765797359628))) (node (node (node (lf 918828891648401546) (lf 129755526299716) (lf 918828891648401546) (lf 918828891648401546)) (lf 9371806279240076607646) (lf 66528037642313) (lf 3260771)) (node (lf 12416393367) (lf 59928551661581) (lf 132506789224625) (lf 1080971123422527516)) (node (lf 1491118) (lf 12544200349672429731908) (lf 140204713140459) (lf 1135043453861691459)) (node (lf 7986405399) (lf 12765696389844770185298) (lf 3211543) (lf 90170020102166)))) (node (node (node (node (lf 4630585349) (lf 1261594) (lf 4630585349) (lf 4630585349)) (lf 12416524441) (lf 8389369885) (lf 3309861)) (node (node (lf 927837190414786698) (lf 134155988795496) (lf 927837190414786698) (lf 927837190414786698)) (lf 11953868501719538221060) (lf 1630370142700273771) (lf 3162487)) (node (lf 981871590655615114) (lf 114912858267791) (lf 139104664576181) (lf 1135014320024813612)) (node (lf 130304812884133) (lf 65426781003847) (lf 1139548161054572732) (lf 108860778528776))) (node (node (node (lf 110512261243017) (lf 130855037943876) (lf 110512261243017) (lf 110512261243017)) (lf 4094124061) (lf 8523604047) (lf 3342661)) (node (lf 936845489248239752) (lf 1646665) (lf 1135039063399416012) (lf 3441021)) (node (lf 10551960982613777399830) (lf 7583965201) (lf 1144050661371822262) (lf 1117002666804314179)) (node (lf 3288702993) (lf 122609976533143) (lf 1148553160883421374) (lf 7231862344203410636812))) (node (node (node (lf 24740957888517) (lf 1998964) (lf 24740957888517) (lf 24740957888517)) (lf 4228341791) (lf 1827025) (lf 3490133)) (node (lf 1252047979033116695) (lf 114912455598217) (lf 1144046262788145326) (lf 1143997876692082712)) (node (lf 1315075283132653572) (lf 120410953392339) (lf 1121531563521802424) (lf 1135023662652096579)) (node (lf 1482805) (lf 14564384969) (lf 3547567) (lf 134149814779916))) (node (node (node (lf 43431850270731) (lf 137452107808836) (lf 43431850270731) (lf 43431850270731)) (lf 1564849) (lf 1621361844068098120) (lf 3211625)) (node (lf 972878684850667656) (lf 130306155323533) (lf 1085497268139327664) (lf 918841536971112478)) (node (lf 11879653541) (lf 14564368595) (lf 9372081034555501134010) (lf 8043618172535514284062)) (node (lf 12819292311) (lf 138003542139035) (lf 3408153) (lf 108861718052886)))) (node (node (node (node (lf 9592613182895642705925) (lf 107763145932836) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 4094124059) (lf 14832853149) (lf 3195187)) (node (node (lf 44531361882121) (lf 134156391448686) (lf 44531361882121) (lf 44531361882121)) (lf 112163609419970) (lf 137454927315179) (lf 3309943)) (node (lf 1279072875734867994) (lf 131405532684431) (lf 1117027414004367540) (lf 963877534721294388)) (node (lf 1062952877965025444) (lf 119311441748167) (lf 69827243729007) (lf 134149546344456))) (node (node (node (lf 109962438312073) (lf 1622086) (lf 109962438312073) (lf 109962438312073)) (lf 12685107381) (lf 14967070927) (lf 3260743)) (node (lf 14295670941) (lf 57729259986953) (lf 1135039063399170220) (lf 711647910458277904)) (node (lf 105014032031895) (lf 14027448465) (lf 2039929) (lf 963882483530252364)) (node (lf 11879702673) (lf 8191327264458147414166) (lf 3219847) (lf 129751768203276))) (node (node (node (lf 112709673787531) (lf 130857453863016) (lf 112709673787531) (lf 112709673787531)) (lf 12819325087) (lf 122060556402896) (lf 3408225)) (node (lf 117658348617879) (lf 128107668906121) (lf 62129722695761) (lf 878301993364799516)) (node (lf 98967590600869) (lf 1089990970954113218) (lf 69827377979483) (lf 1144031966183538774)) (node (lf 16443187381) (lf 16711885013) (lf 3293449) (lf 1163278))) (node (node (node (lf 43433863667727) (lf 130855172161606) (lf 43433863667727) (lf 43433863667727)) (lf 104466222612656) (lf 136905372803273) (lf 3342697)) (node (lf 50029859659787) (lf 130306960629901) (lf 16846348531) (lf 1134993975838007326)) (node (lf 11879653513) (lf 134704470319301) (lf 2072701) (lf 6051162634893771505672)) (node (lf 3825655849) (lf 138003407855771) (lf 3244315) (lf 135249997512726))))) (node (node (node (node (node (lf 548869) (lf 129752439291926) (lf 548869) (lf 548869)) (lf 12416639157) (lf 1126021967331868826) (lf 3473693)) (node (node (lf 113811198713999) (lf 129756465823826) (lf 113811198713999) (lf 113811198713999)) (lf 1614019) (lf 136355549880488) (lf 3244399)) (node (lf 10404369013426501148682) (lf 1062970472097415308) (lf 68727597867093) (lf 1080956277062393896)) (node (lf 8560118009301034107016) (lf 16443449557) (lf 139105067245805) (lf 9076428662987640897544))) (node (node (node (lf 40134926016521) (lf 115459727441956) (lf 40134926016521) (lf 40134926016521)) (lf 138001528610971) (lf 14832738461) (lf 3522871)) (node (lf 114908697059465) (lf 1468220762355195970) (lf 62129722466349) (lf 3187075)) (node (lf 14832345243) (lf 1071978771065200782) (lf 1684412239320891446) (lf 1144014369366499382)) (node (lf 16040468655) (lf 122609976631495) (lf 140204578824415) (lf 9076680864566774104072))) (node (node (node (lf 1812062219) (lf 134153707094086) (lf 1812062219) (lf 1812062219)) (lf 12685058205) (lf 14967038111) (lf 3195219)) (node (lf 14228553884) (lf 110514274869385) (lf 140203907735759) (lf 954842291477438480)) (node (lf 999886538786652302) (lf 14027399313) (lf 13872496543862660726840) (lf 1117005965339246659)) (node (lf 11879653521) (lf 1777753) (lf 3318163) (lf 107761535320076))) (node (node (node (lf 112711552966797) (lf 108864805060676) (lf 112711552966797) (lf 112711552966797)) (lf 12819226783) (lf 1990851) (lf 3162467)) (node (lf 1261056277933662230) (lf 8560262142083443769480) (lf 132507192107185) (lf 963877533110681628)) (node (lf 12215238824) (lf 64327672045651) (lf 13946297033705294348346) (lf 1135039055815114819)) (node (lf 1098981675520925860) (lf 1794139) (lf 3440913) (lf 127552879132686)))) (node (node (node (node (lf 1589386) (lf 137449020801046) (lf 1589386) (lf 1589386)) (lf 12416622761) (lf 6241820749) (lf 3178789)) (node (node (lf 113811198828687) (lf 137453047332946) (lf 113811198828687) (lf 113811198828687)) (lf 46734412161093) (lf 7449976939) (lf 3482023)) (node (lf 120407194820747) (lf 12322920488879407095878) (lf 1675407238955171892) (lf 963877534184423468)) (node (lf 130304007577765) (lf 9003002018649834406084) (lf 139104664527037) (lf 90169080578056))) (node (node (node (lf 9740205152083657170948) (lf 115461874925636) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 137451705688218) (lf 6376087631) (lf 3178821)) (node (lf 936828446616682632) (lf 113263121064130) (lf 139104396091597) (lf 3342715)) (node (lf 990895282651873420) (lf 7583965263) (lf 136905775308983) (lf 954873077803057219)) (node (lf 1071961176731410574) (lf 118211661586583) (lf 1148555360443678942) (lf 134149546344456))) (node (node (node (lf 84671925944459) (lf 1900648) (lf 84671925944459) (lf 84671925944459)) (lf 16980091037) (lf 1585318752055656528) (lf 3342675)) (node (lf 1252047977422454807) (lf 119310502125705) (lf 1144046262788374734) (lf 1134986279256612880)) (node (lf 1351717) (lf 1522263958689046594) (lf 136905641238745) (lf 963886881576763476)) (node (lf 20535754804) (lf 5973286937) (lf 3449251) (lf 108861046964236))) (node (node (node (lf 918828892453707914) (lf 130855037943876) (lf 918828892453707914) (lf 918828892453707914)) (lf 1441185969646010416) (lf 66528037642281) (lf 3309923)) (node (lf 14563877015) (lf 59929625468941) (lf 1085498367919587536) (lf 1135014318951071772)) (node (lf 1384489) (lf 12544308438262711230546) (lf 140204578791643) (lf 1144050653250650179)) (node (lf 11437512784544570728470) (lf 12765696389844770185242) (lf 3277079) (lf 90170020102166)))) (node (node (node (node (lf 2483134469) (lf 107762474844186) (lf 2483134469) (lf 2483134469)) (lf 16711622825) (lf 14832853205) (lf 3326245)) (node (node (lf 927837191354318991) (lf 135255500439656) (lf 927837191354318991) (lf 927837191354318991)) (lf 11953868503918561476612) (lf 16040960235) (lf 3211639)) (node (lf 981886983818403978) (lf 131405666967695) (lf 139104664330421) (lf 819750794189783086)) (node (lf 130303739076749) (lf 47834326425623) (lf 1139548160517701820) (lf 1114120))) (node (node (node (lf 92369178460297) (lf 134153572876356) (lf 92369178460297) (lf 92369178460297)) (lf 4094009373) (lf 6375989279) (lf 3162439)) (node (lf 12147990681) (lf 57729259987013) (lf 1135039063399415980) (lf 3506557)) (node (lf 10551960982613777399822) (lf 14027448525) (lf 1117028513516011702) (lf 1135017065582231619)) (node (lf 7583703057) (lf 135804653068439) (lf 3162371) (lf 107761535320076))) (node (node (node (lf 81000833945388945089052676) (lf 2015350) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 4228243487) (lf 1810649) (lf 3391835)) (node (lf 118209782161559) (lf 128107668906181) (lf 1144045712696787118) (lf 878288799225069596)) (node (lf 1315079681179164676) (lf 981902380739748034) (lf 1121531562716496056) (lf 1135023667417153620)) (node (lf 7852171301) (lf 16711885015) (lf 3178761) (lf 135249326424076))) (node (node (node (lf 43432789811215) (lf 115462009143366) (lf 43432789811215) (lf 43432789811215)) (lf 1548473) (lf 1621361844068098088) (lf 3228009)) (node (lf 1269787) (lf 130306960629957) (lf 16577896691) (lf 954870333990141982)) (node (lf 12416524453) (lf 121510330785989) (lf 9372081034555501002938) (lf 9150422816960100646942)) (node (lf 16577454263) (lf 138003676356819) (lf 3424537) (lf 1228822)))) (node (node (node (node (lf 1122313) (lf 108862657576996) (lf 1122313) (lf 1122313)) (lf 4228341787) (lf 14832804045) (lf 3227955)) (node (node (lf 10035389090457605734408) (lf 135255903092846) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 116561655931074) (lf 1941613) (lf 3342711)) (node (lf 10478164998020038606860) (lf 131406606491791) (lf 1135041812513849524) (lf 1080962874132160564)) (node (lf 1062952877965025420) (lf 135804250415315) (lf 69827243728991) (lf 135249057988616))) (node (node (node (lf 900812294652559497) (lf 115462009143366) (lf 900812294652559497) (lf 900812294652559497)) (lf 12685107373) (lf 17114587355) (lf 3293511)) (node (lf 12080873624) (lf 57729259970569) (lf 1957999) (lf 819734301515366416)) (node (lf 122606218076311) (lf 14027432137) (lf 66528440393833) (lf 1117004865827602499)) (node (lf 16174686383) (lf 9076798002144061571222) (lf 3227907) (lf 134149814779916))) (node (node (node (lf 95118293049483) (lf 130857722298476) (lf 95118293049483) (lf 95118293049483)) (lf 17114325179) (lf 876611) (lf 3440993)) (node (lf 117659959230615) (lf 8560262142083443769540) (lf 13577312605488242360368) (lf 900827138327379996)) (node (lf 11544101029) (lf 1744981) (lf 69827243630651) (lf 1117012562409111619)) (node (lf 12685058213) (lf 14564368537) (lf 3178765) (lf 129751902421006))) (node (node (node (lf 9961593097067841052682) (lf 134153707094086) (lf 9961593097067841052682) (lf 9961593097067841052682)) (lf 1597507) (lf 136905372803241) (lf 3457387)) (node (lf 50031738740763) (lf 1062970472298815684) (lf 16577880275) (lf 1135014319085289502)) (node (lf 15637815465) (lf 14295916741) (lf 68727732084845) (lf 76974940848136)) (node (lf 3825655833) (lf 1126021967399051474) (lf 3277083) (lf 107762206408726))))) (node (node (node (node (node (lf 548875) (lf 130851950936086) (lf 548875) (lf 548875)) (lf 12416639145) (lf 1810525) (lf 3490077)) (node (node (lf 96217938911371) (lf 130855977467986) (lf 96217938911371) (lf 96217938911371)) (lf 1630403) (lf 131957033337000) (lf 3285391)) (node (lf 102815008792731) (lf 1695823) (lf 66528305913909) (lf 1116985074618228776)) (node (lf 1417261) (lf 134705007206597) (lf 139105067245789) (lf 78074452492296))) (node (node (node (lf 9740061028098951421956) (lf 129753378816036) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 104466222637210) (lf 16980353181) (lf 3506491)) (node (lf 97316510998665) (lf 1468220762757849154) (lf 68726792233005) (lf 3219847)) (node (lf 121508719730843) (lf 1071978770998018190) (lf 1684415537855774774) (lf 981891933633462330)) (node (lf 12819226767) (lf 135804653068499) (lf 140204578824383) (lf 108860778528776))) (node (node (node (lf 9597722763) (lf 135253218738246) (lf 9597722763) (lf 9597722763)) (lf 16980091061) (lf 17114587343) (lf 3227987)) (node (lf 1237015) (lf 128107132035271) (lf 140203907735727) (lf 963877532305375248)) (node (lf 999903581552459926) (lf 16174948497) (lf 136905775554793) (lf 1135020364117164099)) (node (lf 16174686377) (lf 5973401685) (lf 3326211) (lf 8560172032700990390284))) (node (node (node (lf 774704907479523466) (lf 115461874925636) (lf 774704907479523466) (lf 774704907479523466)) (lf 17114325167) (lf 16242262210) (lf 3195235)) (node (lf 1261056277933662216) (lf 8560262142083443753096) (lf 132507057856721) (lf 981891931620196380)) (node (lf 1425576) (lf 64327135158341) (lf 13946306040904549089338) (lf 1135039060579942512)) (node (lf 1499191) (lf 52232909905947) (lf 3457297) (lf 134149948997646)))) (node (node (node (node (lf 872488965) (lf 9076897045045469675542) (lf 872488965) (lf 872488965)) (lf 12416622745) (lf 8389369941) (lf 3195173)) (node (node (lf 783713206245908618) (lf 129757942218856) (lf 783713206245908618) (lf 783713206245908618)) (lf 46734143692805) (lf 8255283307) (lf 3178869)) (node (lf 120409073901723) (lf 12322848423588720590862) (lf 139104933028083) (lf 1116987273641484332)) (node (lf 130304007577741) (lf 1761367) (lf 1139548161054703836) (lf 7231862342004387381256))) (node (node (node (lf 92919001391241) (lf 127556503011396) (lf 92919001391241) (lf 92919001391241)) (lf 1548349) (lf 6376054863) (lf 3260741)) (node (lf 936845489248256140) (lf 117661167575234) (lf 132507057627309) (lf 3391869)) (node (lf 1302559) (lf 5436465169) (lf 140204310192311) (lf 963880284506996808)) (node (lf 3288719377) (lf 135804116164759) (lf 1148555360443547838) (lf 135249057988616))) (node (node (node (lf 1155085) (lf 1933420) (lf 1155085) (lf 1155085)) (lf 1564735) (lf 1827037) (lf 3391829)) (node (lf 10256777044239291973655) (lf 128106595147913) (lf 1144046262788374702) (lf 1135014318145765392)) (node (lf 29140078370853) (lf 1522266157712302146) (lf 136905641238713) (lf 1080980466318344259)) (node (lf 20535787572) (lf 8120901657) (lf 3482023) (lf 115458116829196))) (node (node (node (lf 918828892453732493) (lf 134153572876356) (lf 918828892453732493) (lf 918828892453732493)) (lf 1564861) (lf 62129453998121) (lf 3342691)) (node (lf 12416393353) (lf 130306155323589) (lf 1085498367919390896) (lf 819741998096760862)) (node (lf 57727649128485) (lf 12544308438262711230532) (lf 140204578660539) (lf 1144052856904466556)) (node (lf 12416639127) (lf 138003542139091) (lf 3293463) (lf 9076536757075279380502)))) (node (node (node (node (lf 4630618117) (lf 108861986488346) (lf 4630618117) (lf 4630618117)) (lf 16711622809) (lf 14832853197) (lf 3506479)) (node (node (lf 927837191354310794) (lf 137454523727976) (lf 927837191354310794) (lf 927837191354310794)) (lf 117111747322053) (lf 16846266603) (lf 3252619)) (node (lf 981886983952621706) (lf 131406606491847) (lf 1135043461982863572) (lf 1116988373153112110)) (node (lf 130304812884109) (lf 65426781003799) (lf 1139544861982818492) (lf 127552476479496))) (node (node (node (lf 109961364504713) (lf 135253084520516) (lf 109961364504713) (lf 109961364504713)) (lf 8389107757) (lf 8523603999) (lf 3211591)) (node (lf 14295474329) (lf 40136939708425) (lf 1080994218401956012) (lf 3383707)) (node (lf 10551960982613777367054) (lf 14027448521) (lf 1144050661371592886) (lf 1135017070347386952)) (node (lf 11879702701) (lf 135804116066455) (lf 3187075) (lf 108861046964236))) (node (node (node (lf 81000834017446539126980612) (lf 2048122) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 12819325111) (lf 1810641) (lf 3473755)) (node (lf 118209782210711) (lf 128106595131529) (lf 1974385) (lf 878296495806578716)) (node (lf 1315079681447600132) (lf 1089988771796639938) (lf 1121530463204868280) (lf 1144030862041055299)) (node (lf 12416622757) (lf 14564384921) (lf 3211529) (lf 137448349712396))) (node (node (node (lf 43433863553039) (lf 127556637229126) (lf 43433863553039) (lf 43433863553039)) (lf 1548465) (lf 1621357445551554600) (lf 3260777)) (node (lf 32437673631771) (lf 121509793800333) (lf 16846332147) (lf 963877533244899358)) (node (lf 11342749833) (lf 134705007206611) (lf 9372081034554964132026) (lf 8043618181331607306286)) (node (lf 16577388695) (lf 122610245066907) (lf 3490073) (lf 130851950936086)))) (node (node (node (node (lf 40133852209157) (lf 1343524) (lf 40133852209157) (lf 40133852209157)) (lf 8254873627) (lf 16980353237) (lf 3277107)) (node (node (lf 79724190736521) (lf 135256305746036) (lf 79724190736521) (lf 79724190736521)) (lf 116561924366530) (lf 68726792478797) (lf 3449251)) (node (lf 1279072875734867980) (lf 1071978771065200838) (lf 1135043461982617780) (lf 1135006070465912884)) (node (lf 1433647) (lf 119311441748119) (lf 140204578889967) (lf 107761266884616))) (node (node (node (lf 1138699) (lf 127556637229126) (lf 1138699) (lf 1138699)) (lf 12685107357) (lf 14967070879) (lf 3342663)) (node (lf 14228357272) (lf 114912455614661) (lf 62129856700463) (lf 900799095143686160)) (node (lf 105014032031887) (lf 16174948557) (lf 66528440295513) (lf 1135019264605519939)) (node (lf 11879686313) (lf 9076770979996205891734) (lf 3252619) (lf 135249326424076))) (node (node (node (lf 112710479093899) (lf 134156391448686) (lf 112710479093899) (lf 112710479093899)) (lf 12819292335) (lf 23757406274) (lf 3473761)) (node (lf 117659959279767) (lf 7969930299079227113608) (lf 13577312604388730732592) (lf 918841536836894748)) (node (lf 12080971941) (lf 48933972369477) (lf 69827243499579) (lf 1135026961187029059)) (node (lf 134702859460773) (lf 16711885001) (lf 3244301) (lf 107761669537806))) (node (node (node (lf 9961593105864873598986) (lf 135253218738246) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 565315) (lf 132506789159081) (lf 3506539)) (node (lf 50031738707979) (lf 990906280989720716) (lf 16846315731) (lf 900812289283219496)) (node (lf 12416524425) (lf 16443416787) (lf 14020088513050675347548) (lf 7231754255613330292744)) (node (lf 8120639543) (lf 999920078253867162) (lf 3293467) (lf 108861718052886))))) (node (node (node (node (node (lf 141841429250052) (lf 134150485868566) (lf 141841429250052) (lf 141841429250052)) (lf 12416639129) (lf 6241869909) (lf 3359007)) (node (node (lf 113810124955787) (lf 134154512400466) (lf 113810124955787) (lf 113810124955787)) (lf 1728707) (lf 136355079848104) (lf 3375473)) (node (lf 120407194837147) (lf 44535523106831) (lf 1675407239156768820) (lf 1134999473396146216)) (node (lf 59926403915789) (lf 14832804037) (lf 139105067245757) (lf 82472499068936))) (node (node (node (lf 9740205143287027277828) (lf 108864805060676) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 137451705696443) (lf 1826911) (lf 3350935)) (node (lf 114908697043081) (lf 118211393167559) (lf 13429734148749316948012) (lf 3244411)) (node (lf 12684861581) (lf 1712209) (lf 140204444672215) (lf 1135009369000796218)) (node (lf 16040583343) (lf 122609976631447) (lf 140204578693311) (lf 115457848393736))) (node (node (node (lf 10403029131) (lf 137452242026566) (lf 10403029131) (lf 10403029131)) (lf 12684992669) (lf 14966972575) (lf 3277139)) (node (lf 47830836387863) (lf 114912455614601) (lf 132507191861423) (lf 1080943082922860560)) (node (lf 999903581552459918) (lf 1728595) (lf 136905775554777) (lf 1135020368882270286)) (node (lf 16174686353) (lf 5973401673) (lf 3350935) (lf 9002893890470824935436))) (node (node (node (lf 918820095555379338) (lf 127556503011396) (lf 918820095555379338) (lf 918820095555379338)) (lf 17114325151) (lf 1908841) (lf 3228003)) (node (lf 10268893321) (lf 1679437) (lf 132507057856689) (lf 1080949679992627228)) (node (lf 1491112) (lf 102762974726248130400632900) (lf 140204713140467) (lf 1144046255204073539)) (node (lf 3825655831) (lf 67626072694811) (lf 3162391) (lf 135249460641806)))) (node (node (node (node (lf 2483101701) (lf 107762474844186) (lf 2483101701) (lf 2483101701)) (lf 16711622837) (lf 6241820701) (lf 3260709)) (node (node (lf 927828394321764490) (lf 130857453863016) (lf 927828394321764490) (lf 927828394321764490)) (lf 11953832472922519257092) (lf 8255299691) (lf 3277173)) (node (lf 837756402579759242) (lf 131405666967751) (lf 136905641320629) (lf 1135001672419401772)) (node (lf 103915460010125) (lf 48934106587207) (lf 1139548161054703804) (lf 107761266884616))) (node (node (node (lf 110512261177481) (lf 129755526299716) (lf 110512261177481) (lf 110512261177481)) (lf 4094124085) (lf 6376054815) (lf 3293509)) (node (lf 936845489248256136) (lf 117661570228418) (lf 139104127393965) (lf 3416479)) (node (lf 17044242358287) (lf 5436448841) (lf 1144050661371822294) (lf 1080973869248479299)) (node (lf 7583703087) (lf 135804653068487) (lf 1148555359906676926) (lf 90169349013516))) (node (node (node (lf 24740957921293) (lf 1949806) (lf 24740957921293) (lf 24740957921293)) (lf 4228341815) (lf 1827033) (lf 3424597)) (node (lf 1252047979033067543) (lf 128107132035269) (lf 1080995317913600174) (lf 1143993478645571600)) (node (lf 1315079681447624741) (lf 1522266157846519874) (lf 1121531563521933528) (lf 1117009263874179139)) (node (lf 20535787574) (lf 14564384981) (lf 3514795) (lf 130851279847436))) (node (node (node (lf 1171471) (lf 135253084520516) (lf 1171471) (lf 1171471)) (lf 1564857) (lf 66527500509225) (lf 3178857)) (node (lf 14563877001) (lf 114912724033677) (lf 1085498367650955440) (lf 900827138461597726)) (node (lf 57727112224777) (lf 119311307530437) (lf 9372081034555501134042) (lf 9150269686876188377104)) (node (lf 16577405111) (lf 121510733439131) (lf 3326231) (lf 107762206408726)))) (node (node (node (node (lf 4630814725) (lf 127553684439066) (lf 4630814725) (lf 4630814725)) (lf 1531963) (lf 16980353243) (lf 3162419)) (node (node (lf 9346855575561) (lf 134156257230956) (lf 9346855575561) (lf 9346855575561)) (lf 954875284611965122) (lf 16846282987) (lf 3277175)) (node (lf 1286173) (lf 122609439662223) (lf 1135043461982863540) (lf 1135002771931029550)) (node (lf 846773498580074636) (lf 65426780905495) (lf 2089087) (lf 130851011411976))) (node (node (node (lf 109962438246537) (lf 137452107808836) (lf 109962438246537) (lf 109962438246537)) (lf 8389107741) (lf 14967070935) (lf 3227975)) (node (lf 14295670937) (lf 44535120453641) (lf 1135037413930401964) (lf 684626312694005776)) (node (lf 87421577519247) (lf 16174948559) (lf 1144050111280234678) (lf 1144024264971190339)) (node (lf 11879702697) (lf 9076798002144061571270) (lf 3195139) (lf 1146892))) (node (node (node (lf 81000834017453136196747268) (lf 129757942218856) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 12819325103) (lf 1777873) (lf 3318163)) (node (lf 100066162573463) (lf 128107132035209) (lf 62129856946281) (lf 878297595318222876)) (node (lf 99517413531813) (lf 1089990970819895490) (lf 2056315) (lf 1135024766928781398)) (node (lf 134702591025317) (lf 14564368585) (lf 3260681) (lf 90169483231246))) (node (node (node (lf 43432789794827) (lf 129755660517446) (lf 43432789794827) (lf 43432789794827)) (lf 1515697) (lf 1621361843598065704) (lf 3309929)) (node (lf 32437673615371) (lf 130305886822541) (lf 16443662547) (lf 1116979577060089886)) (node (lf 15637749925) (lf 14832804051) (lf 9298289549712696230074) (lf 9150404814656219037748)) (node (lf 1107989974287310998) (lf 138003676356763) (lf 3195163) (lf 134150485868566)))) (node (node (node (node (lf 22541666230281) (lf 7305793448880598712356) (lf 22541666230281) (lf 22541666230281)) (lf 11585104751533025091610) (lf 14832803997) (lf 3309875)) (node (node (lf 97316511015053) (lf 137455329034356) (lf 97316511015053) (lf 97316511015053)) (lf 1630279) (lf 68726792478765) (lf 3506553)) (node (lf 10537361549) (lf 999913480378695822) (lf 2023543) (lf 927841584031490102)) (node (lf 1360147564766552078) (lf 135804250415303) (lf 140204578889951) (lf 8560172030501967134728))) (node (node (node (lf 1006739467) (lf 129755660517446) (lf 1006739467) (lf 1006739467)) (lf 16980091067) (lf 14967038159) (lf 3457359)) (node (lf 116560313417880) (lf 119310502125765) (lf 69826438094895) (lf 918813493921603600)) (node (lf 122606218076303) (lf 14027432081) (lf 66528306077785) (lf 1135019269370642508)) (node (lf 11879686289) (lf 9076798002144061472918) (lf 3260675) (lf 137448349712396))) (node (node (node (lf 112710479126669) (lf 135256305746036) (lf 112710479126669) (lf 112710479126669)) (lf 12819292319) (lf 1990891) (lf 3490145)) (node (lf 1253401) (lf 8560226109437932765320) (lf 132507192107241) (lf 927848736091652124)) (node (lf 12081004709) (lf 64327403610195) (lf 67627146502203) (lf 1144034160575987779)) (node (lf 16443220149) (lf 14564270233) (lf 3211535) (lf 108861181181966))) (node (node (node (lf 96216999387275) (lf 137452242026566) (lf 96216999387275) (lf 96216999387275)) (lf 581699) (lf 136904835670185) (lf 3178861)) (node (lf 10404368998033204142090) (lf 1062963875027648652) (lf 1126035163149394130) (lf 900827139132686376)) (node (lf 15637881001) (lf 134704738771141) (lf 14020088513050675216444) (lf 8559919828922833928200)) (node (lf 3825639449) (lf 1126021967399051418) (lf 3375389) (lf 115458787917846))))))
set_option maxRecDepth 524288 in
private def p18864 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x112a4d5c2c1055926a645282a2934f246c14c83cf134b106c22c49a3842e043a4d0c1d30395267e158835b1235267604e8036933707940b5816682b305d40ac49998d1611724cbc299122e0ac41ad82a3132b232c1a54993819e17ac2df49918022170a4c7c61f0395263609b808c931705a40b2813d130f08140fb48e98442261a0ebc1d711d1262619f80ae930f088c13c498587c203024c1c1db02bd26060d1817102c9196628486590c2d25fe17a891692fb074428c497b856a0a8a4bcc337038a13c24bbc16f001e05424bac1e502d10c960248137064a25ce04781a1016125c60d4816492df09242ca496b869622fc0e5491d89ea16142bb4055812e00342dd85dd00a922e60e588b902a923e6009815091a7011c47046af8506249a352c6650d26148a351c497050a249a34ac36506951a3e07380bc8d1b047c035468b8c920d2a344c8a305451a161a588c905251a06023896a8bd3072c2f480ce8cfb0a14491467b8b2e1482338c6890895198614088d28caf0a1c48e4233850608ca313c20b11f10a4e13e8292852309f4148428f84fa0a3a151c27f054518263308608800f189c00346218c4e18822f7c6270bdd17f632b85fc8bdb195c2f645d98cae17622e4c68b0b9118fe345863e80331abc00c46538d5e194a337c6850d1d17ee34285fa8cd71a5434045dd8d2a177232ec6a50ce1175635285d48cb31a8c34646298d4619ba248c67d0921172633d849088bb19ac22e444b8cba112a2e2c659089509ae314826a8033172400c40078b8a001a2dbc5b7000d0d2e140834a869f0a041a7496d8506229a152c27f0549247e19d891e85330a0c14c4355850e0d521a9c28706a50a5e1418296855b0a1415642ab850a0aaa1abc28706ad0d66143835892930a0c4a4490f848e243a4b5c11f022525a609b808e92cf0c641574069808a02740344941826e2502457c48d10990c9602488ae86430c9422883208bc3010c2f04965914618322dec48f0b3216f20a7c1d3029d258e29d852292c3148c354c6390d2f1a1434b46a78d0a1aa2150c27f05411a0e34a86828b7b15942de86a68b83117400385c10cd5234e2b288d3069d257e09b80dc92bb09fc1528635800e18d435285b68cd319a41a748af826e0252336c66d08b91786097807d000e22bc2f0495b887616c24acc441076d03b607680c085c30d140e380ae85bf0b7c22b82e092af092c2c948a186761ace20a84588d63144c20e85908d4306fc0cd4651889a1144180464f87a210fc19a8458853b124c2694233895e0a7208ec233009e04722f9c4f7050e0df41ab4581882217cc30285808c47104411b85810232181635986610c09174627984648b970a1427b88a086d71ac42e5864f06d5173e2e7865083d71a840f585d10c451ad6100854101ca1a7c2fac6610be91a7624984ca8cb7034c07845f3846e04722f2c44b0be61a7432d45cd8b9a1792343c6870c0f1ad430349558216002a4a1c9430c9d254e30c86938d4a1a4a2dfc5bf000d254607380da929f05d40ae494b8506252a4a6c45f0a29252e1c4829c92930b5414c48a5914a1172331c66308b91a262e686888bc7026c2f185cb0be6039226ec8ab0c6506ce0d9833109b91ab635786ac928f1844317c6570c5d251627b846492871a74358462b88ba18ac35186629283012408a493f869e191e00386470d0a16fa2e9c6a30ba524f61d582ae927701240054939888a1162157c285055d1806300811c926f011c03441098212002a486c90d089524d6225890d06d924ce14383b8926308f4497c25504f124b61c480c0925724741fe49298406059a493c4f508c924960da819a863f10fc153831e9247011c0054921868213c248fc29508360bf248ec35306aa13f41ff491b85060a6a48cc1570305245e141829c893312642324915808e0192489c211117b081c0b345e9917a17a2300c44b0c021abc32c491184be098c0b4490f8846018c095490d8cb21936357864c8cbf173c32f844a8bef17dc485c6a50bd124261ee8552920f095412b8168920b040c32285f98d2a17e2481c495096d240623f855491ff125425a48fd837a09040ab819691f713e423248f9848206f413c48f787ae0cec14a82e491eb125423248f384220572478c5a5099923be12a822491db0a1400548eb83aa23a60b9815c91cb02ec47280c291ab0a0c46a48e7842223961ed80f091c70f7c07848e18506002a46fc28308c9237631b88db8d2a178246cc37b1075235e24b846485530a1415448d586f60d5a469c64511a31a54353467f8d4619fa467c1e102bd1996332845c8bd71a142f5463b8cae18ea2ddc5bb000d23360f280dc8b87001c2e0c5c30b8116e62dc827f0c6a0a922efc6a50bbd232e31a86a50c85184e14985b58c5616d42d9c5b3000d171e2e38612869b0a041a648c78502231a464c8ab0c81231e1b2834c9153001c45481548c93195c32446698cd21172462c45d069a19a633488c38d0a191a460c281069e073c45fc6490cae187a45ec6a50c3122c622e88b1039d22ee334845c9173185c305c6a30c1522de45a88b108b922d60e981cc8bb71a8c2ed48b386f6030a458c6690c3b1a1430e48af8d2a16ea456c28706f60a72455c6a30c5522a630586a30b65229e022800a914b1994451c6a50c6916f62de86678cce1172450c3ab06b1) (ReplayFast.packedGroup 6 0x6ce198867103652cbe24985d0965b16c42b9499b8a76266a595c391132d159e2b388de9653124c26f84cc8b9b1664292409b8b9a026a593c545090117d62a2848281c717d4071491d882a2472565cb1b15952c9621b83b8935309fc15989a8964706fc0584b2187b60e2a58fc043000d0dfe1bf838508b12c760fa8aae96370ab419a82ae893f127c2854b19849206d40cb4b17892a13d42c185768c1b19743064a9b83262bf417b84b5153612da58ac2c305592a9e0088aa696270744588c35b01852c3e22485ac961b117c28a820f0a352c2e15f891a96130dbc48d4a698916198a1b8c371073a0d4a462c27d14d11896210891684a310842c6421f85022312099c251043e18940994b07858212124e7c283127516e62dc864291f3061c47c46618916273a303c48f0cc117fe158816b090d04c62a285168233046409886070bfd2c1611b857e9607151424349e793ce073a521ca430c652c060e880be917b05f445e803a81070ce40414929841624a257fc45f0482091425b4afd8326057a57dc3e7069d2be616682aa95ef080c0ae4af587a20d0c22c4af386120acc1504af1836e06ec24144c3850a130c19b831c8783118c28a8519048a082c13c43bd8782113c1de4aef84fa218a576c3e706992bae1eb83cf05592ba620083ff08720e8c157418b8322062c13c4ae78312063c13c4ae586962326464829095770c4418b829b08b20afc15646b1848a1ac214dc285054e2aec14c841b05352b8e15784cf09a2125c2964ae1956627bc2774921924227bc2784a9983762a6455982aa95bf22f401942338712233c0f082330a392b761e9854e95b7174c0144ad987260d2a56bc11f021d2b560f8816895a70cdc2754ad182ea27b40ae8a47159f059c566c25d040627f2565c2e505592b261ad80c0958f05dc1048166810706e404180ac958b0acc1474ac387ba0f6414d4ac1888a09842d64abf8996134c55ec1bb09e12aee327843f05360f3c22c4ab985560abc450c43711412ade2218a18956b057c105815a95670d042774ab182ea2ab2557c1a902d12ab60ad824102b90c0e199832285ff0c0c22a82fe955714c429b83d30aa92aa622285ae954f0ad41474aa58422035a551c18102c922861e888a08643110c0a440d584be111c190832302920cd406a82ac954306f411d8278953f05dc2434a9d82ee056a54dc24509561ac448b4591896612d412284210b212a6619b84c7037613ba54bc4b709660cf42774a9588b600342db4a93868213aa548c44302852a3e06882a50bde18f2546c59d0a5d25e626684d312f20592545c3d30aa52a261e783510775249e24b8926950f0eb427d83549203084c480452d888214b2542c0930122110c06a825f00920512296c2610a5a16b2257c249095e164a541c3d107be036a540c127017529fe1da82ae94fb0f842aa45118a22091423284970b2529ee17b829894f3137c53b8265099529de26f84ce94eb01ac03381bf015d04a6229812914e70ddc538c0c3017a08340784a6f89be12d2115c17f03de059a114c22904da08aa536c27f1161251e00b8291128e054a535c17502cd29a631582928c07199432e89bc8b9b17343014a4f89fa293a4cdc65d0d2611dc4cd852294cf19241a64a6589f2293a4b4c04912d1298e1d5835894c3005c1474a5f86ca0a42290ca310a41297645d8a5b8c3a072a346c0470d1929660e88a57823e030a330c5990cc119a61ca866894ab06640364a5386fa0d52528c3891235293e14288d68d4b07a43524a4d807a002a525c175007114862cc85209493005c1494a4782ea056a45fc8bf039929162498464946b005c51a4a4391560a42520c63b054128fe0b5818502a128f60fb81669477187c0e74a398086170a51bc60b02a128d6315829094670a1423246ad8d5a1712518c6971175054600b815080ab00fc02a48bf917e0d32517c65d08ed28b60ba8164945712544934a2989ba0a82513c2090aa5289609582430181288e20983fe8117022c50c4a21848e066a50fc17f02cd28760dd84ec943706ac0db81669433098c0a349cf89ae273c25343f989fa0fe41ab4a178c6a0a82239c53b08e525ce4b98094942b06e40584a138c920d3a4bac19d12e928461c882a4941f09740fb4a0d889e0b8a505c13d034a02524e1c1e5138528260f28166940f0e34502c35b06a9280e0f481ce94030a1c49149ff850e24ea4fec241036a09e2478c497034e23c24fdc53b08ed144e27a85130aed27e61b2850a8a0f14ec28349f7867a13c24fac1c109d927ce07380c093e30e4415149ef866e0aaa4f6c17702c927ae1ad83e3069927a61a582b1071a0ab24f3c61d0b7d279627e835706aa0e641f949e3861e26c24f0c25d0355277e2bb857104c2256a2cac2450b292776104855093b70c3c16282aa93b30de448d49d786ee0d5a4eac379122d274e27e837b06aa0d5c14b8399057a0fca4e8c37b12350fce1f683f308b1273e33f8662939b0de41aa49cb89fa0d624e4c09f00c916d62da828e938f18ec15249c582fe07b40b349c383a2072a4e0c27104ee068c0bd81f702c526fe24b86ae937b135c23a49bb834626e60bd8164936f07a44d049b585aa246a4d9c2c3123526c615e82aa8aeb0b0415545738aea117c2b949af801e170a4d6c90b01a11a2e34586988c4b1824312444b8c7e)) (q (ReplayFast.packedGroup 6 0x2414609c36510a1241610e8aed120a192c31081cf03ca2abc3ec4b899712213a482c21d07ce010c4824b8990aa2e241b2835b07ce0874247856310a11aae57c82cd0302304a2b1c4f317d612940e88579039a1aac2b14b8997122152613c1d310a104c627981309207160c4814c2589be120260cc3911359300e2c184b296730acc59c4ae584e208924d6c01715c90a3627a8c0281f70e4c13e81e901ee0a3460c8b9716fa187c31c8a030bd603ec06840f7872607a460480f701fa03e44d68a0281ef0e4c07b834e94870acc5218bb692a7254c2914c2397ca212a610c15d02be05cc5734c1f83e606940b44c1d890e13b60e284ec98370e441a54c198c7619245be828d15b1181e1c88606975b09f400a8bac97af06a453b44a589e6151428a448d891a1292353c4f30c3a1a9c0e68bd70ac5211e423848f1081305e2c184b0982b064c4674c1382ca020c01b4c11838602ba607c4410b55138618c8967155e06a45e282ab07a213841724c0d89be12122efc27d0bbd302e13385b098130e540f485bf127e17ac30e80d101f6280a603c1e9072a2cea5f8c48f17e12a165428c0589be2f7a5e8c01706ca2f442254be18b062f8458b4c038b06146a4c8c27d1321300642a848f109d2e8e0e88ba30a312ffe405848f10092ff622085ae97f708745014bf9808604bc5f985be97ef215427a885097870f9c10e8043025e2f0c2df4bf58b8e28222efc0150bbd25f629c897c97e717ac0684bf191761a5c2e6468b86ca1a2a5f7c5450a612f4e0f28bd297db13cc5f5c5450a312fa62a2852e95632ac45168175148e059c0ae81b504ba2f9e494827897cb27b40bb8acf82ba2b3c0ad4be3925227f25f0c56f04b616c25efc31903522b8c5574bdd83ba057a5edc51b0a2a083c5454bd9892e213a5ebc57903a2146a554c5390a2d132613284c915512f560f68b5882a309f4174818702a12f4e10b81ce978f005c5e34b7985e22de25e8c5c70c422d3a5e7c2e714c10c4618b831108b12f361d78317055d2eae5d581ce97970ebc5e4c315055d184e13e82e9007e184a5e3c27d0b812e7e04e8066950b259c18c81a9155e25c45e28b9f15092f164b3831903522abc4b88a85005e0aaa5e1c5fb02051a2e1ca81e90d16258a5e0c6490d310b2e16582ac920b04bc482834c94d729ac0ac81e503a22972225c64b0c62112a4f4c62f0c92112e4f482908617112c1854ba5802e09f45d24bbf83d21732164c2c9177b0e7c1564bbb8916213a5dcc0d101f6073a5dbc2b316f92ed61598b968c6b09fc31a8b7c8c5709fc3154bb38566212a5d8c017103925864b08b34975f111c0a24bad8082001a5c1c27f1705232e5be88cb15b11ebe3d78015103126561c98365132a2df2562c2e91589177e02085c280f7177c03d4bab820617f430f4ba98c5211da5d3c48b0b8118ae3158ac4974b010c2e048dd80862e1c09788dc974714e423b4a3984fe28e25d0c169040a05925cfc1c3173526b64d6861891bb237403d4b9d83de05a20fdc0cb01a207ec0724b9787262e5c5be4795856a0acc3ca449d86ca074c24e4b9b82ca05a4102818282a3117433386630c5e19ac3058a61094e11b40a840f78c86230448580f701a12e660fa8166972f232c1a746ab8c421aaa5cac64b06992e4e15a8b9186ca2e025c7c2b505412e36226845506392e2e0dc827897130f9c247821e970f0e4c15245b9872616e456c4b8584c605125c1c64715b12e0614884dd16f92dfe159860b115618a40a88403094611d25bec39305452dee226845307712de617c845896e32dc405e498987560ab23f2c11f01791f863f283650fc10196032898900d52dde120819896eb078c12180bc96e7047c1ff4b71841a0f540784b6f822e04024b2c5d90c21232656c8011056a2322252c57b0ac5127e4b282a0893b005c252849d093d2db615a894696d718f41514b6983e6069c0b44a3d84e209dc0bd8a3c96cf0b5c01b4b6585f629d24c3c169130e05925b1c18102cd2d86163803496bf09b413a827303ee060c0b34b5d8a761a92552c1ed154a059a5adc59d0add2d660be816696af098c0a444e1861e13845714a5b87320b24156460f82a6296c3074195832a063413c4b558b2e14c25a9c63116a3171c3108a08969f074c5044b4d8c22187c504c15302d628240e54b4b830200e25a4c2130aa92d1e16382aa968b0e641564b43872226625a0c38b07b602ea59fc0df018128a606f802a93f328a414848c585221374151450b859a0ab224fc2930c6218b42e3866f093e0552252c01704fa22ec33688c50cde171c28584a502a9127600b84a1093a05544fc866f0c1d2cf61738a48967708741f388c0917f08741f388be855303c447183d5055127363258aec93330a044cc4521891e14822dac27d0b69165612a81f68a2314442ca46038916180a462c0171189160611b8580897b13dc4e641af835e12f257bc20515ed2a5601f8a949613125c47d4b0588222c12546c2d3161129de2498a76951310dc5444a79892629e2261c4f91519111622284c2961f099c5874aef84fe2bba480c3dd120129f610a8a7c95870a0c56144af884212ba4abc42512ad2ce64f8839113292cde26f848288070acc5304401880611342004b35872e0a8a599c1f502d1136e0c9815a897b12f426d4b3189f223d2338c4c70645) (q (ReplayFast.packedGroup 6 0x2aca49ac3c9051624d2627c479121131362a58458989710f40a34c49842a0f84078414984b20522623c41b16470cec22c483f867e2c8a08cc42f019204622bfc81b107e061c3da436b86d615fa622c47f1202154c279851a988708e412b827895c72b8c0b4467389ae122c4de84a70cd619ca567cacf02c9310626f869c93b7276c52d845907462f2261fc36f08b130f619a82e2901b09fc45289f081630ce40584779802200543bc46878d0e04d23f5c80703a61faa3f6c7ed03a6203261dc8a5054130e61878458986f0bdc48b4b0587461162302c60516092dae1bd836092ab0a1c27d81f5075a03744aa8358912f04dc06c4535822208f411344c996d6132429a4825912e074c4124c3582f205f413c4c33887e0a6419989a698630a1c27e88f4985f0a6417789a6985b0b3401b4c2b84e6082c20f4c29915e2152611c0bb017a07441ad896a86c30d841aa4c13847209e2604c0e716952e4e0088b92980f07045594b2380c22c8a5f5c15b053212b42424973809204fc4b94bcf850617425ddcbbb10992f360c3897697870a0c5844b87914a2e1a5dcc48b08b925761c9895c96db0e4c0a24b6b89f214ca4c7c5d30b651a7e00b81528b6b0b9c2da468984fe2daa2a0c5c3131d0f36344861884030d945b640e3879a08042a080e30d3d2ede00685c296d7001c5b54a319462258a5d8c2b50b6918de27c86368a8703ac1c180bc870f0e044bf8b0b08b10e061c0838708b107ae0f58542877710fc1dd40839586154a01dc08300752ebe15884d509092eb61ee89dc9703154c54583d906a919d63378674836f059c0db816896b705e40d08164958b0f541ed83548163070c0584a6582ae146a329c3cf083a11621f5c5c50ca60faa510c1b9035528662308283096612dc211833d05f91f8612381968cb709745c545f7867e0bf21a2c3450fc103fe0de8a20819b03342fb80fe86eb0dd43e84207840e196a497c203125d27be14085c2932b160c24a8b170ae210ec20983fc930b069c56a407d8bb218bc015807d0521107e05d80c1083e04aa32dc3d50cb5204e409886507ce21c206ac0d5088e28640b444c7866e131c50e44e989d2034249fc20d01ad23760e2816491b702345d780908fcf039c06c47e1838e02b23e8c4f706ad1e160e5861911462cd235ac25d037609e2322c3dd0a9d18de24b8b5a82db05b40a945e588260f3c2f1c43708b1158647e848486c30d8448d43e5930a14621a0c34109610f06113825902210d8648b88a106ad0d761b289ac86630b144f78480860f043c21e811282ab061c0aa41fb83c205720f3c11f00c906be00a8ac4835b09fc2e14145850224fa07ec32b035d03ee0678561039503e608f80ba80fb037c5644069828a0e4c07e806905662edc4d488cb132a2e5c31986370c7218f4244836106ba03ec1f2862911b617ac30e8bad01f22ee4000801103ca079c03e835b068e06b400581fb008a1f842e887e683f71f442e887d2835b059c0b48ab102d605c43c287ab08ee069429c83c081fb051403482b3176e18e42f5861d176203e61c98b9711960d6c31a80f901fa191203ec393025e01f40fd83070bc901f61c9812f11ba01f406581ad0d6a178c1988470828b05140088a6514d72ac43c94a6597620512345c285114d05160a2883889c32f7c4b884e105930714490414584fa051434587d90592214a345ca65028a1a2c034499189ea279a345c557050a214c3458bf710a2279c42686a3132129960a28855180e214a0a2ca6b14ca0514142827d0fb2010c5d38b09109d29ae0a284f9050a23d44264a6580d205141428a3f14ca21344c8cbbb04fa213c22e8a6b0f2629344c84a6b84fa229c3db82e902a2198440e818514d528fe27c89e7850a23d23b8cbd110a101a6034884a828b09f40a28bc310a905163ec80f3018a2f3460f814501e608a41a38401050a09f442a8a4d07ce087451f87710192279a5aac44f07f92cfe11d82248adf160c2b74af185622f3a482c0df06b607440604791859a121a164c043181103de1a089f480d301a400b8011120a01a400b8ad1103901a6164827d01ee214c16480690a8a2cfc5aa879100861e4c3ec82b5183e2e04115835b094a161c13c817b15e205923c8c2c900d22cfc3c8879296ab0b2413e80f3068e08a42008b55007a21541f38b89843a1c940054b55872624fc1f38854967f1514279818102ca2d8c2fa8487045609740dd82b117020d6c2528beb048a09e2034c2c900d221445c9879280d309f4164839315a22d8c0f28bf9167e0104428881d0fb21edc1b28068967f304c5c14a3f87ce24fa034c09d07262b6434289ad0c820b9c158860b00d228fc01b4791856a18d2322c1cd019615860e88b3e859303141a382c90ac2004432285850f2519162b08011002e1e44568881a8ac315843228838920b2f943c5464584fa0a145268c088b0b2be428582cd030210fc24383d307751586164885289d3242c321834e8593158441c82c908ce308c40e42c997a208ac16484f9146621442a2864506b612942b485870b0a14bc29883af03e6116413c84e9058a2c9a322c017050a112c13e8a4d000d158e2a284c28ac3215410e83e7171224142798839050a15841ad8563091211922b0c54509e608741f38aed117e191432581d111a2188409881cf0af207945aa8560920b) (ReplayFast.packedGroup 6 0x18c08741bb850612542c184f50ae215bc1118415032a0bf208dc583092a13d428a828d041e017c120810d09620bc408d8571044623f40dd411b892a12c419d82f108ae083c08d8627037727f40b2411b841e16842b0410d892a160c27a81c111d209e42bb85710b4a169c2d083f10136115c272855281373134277405f89ea160c28a828d041e125424d85010aae240c259833d14560a141418287068a017c08684450892099c04d8577123a0bf422c83fd009a0f0c1ee854701e6041c4ad84e304f208b4082811b0e6a1d4c3a38757081e10b41948600820b1b8437586e30db61b7c206857d085a0ca4356409b80be240c5158287021a099c22484950b0612cc22284f50a2a0cf4142834505060024146820f093614042ab82390ada09e427384e3038a06ec0e38a19181602442a3814708b203cc082840504c2026c37286e10daa1bac36d8349079208d41b5409b8c461cd43a387110e121b3419680230135098638587570d8a32bc371410d892a160c27a85710ade105421e810d07f9017e27a85830a2a240c24a84b3067a28ac1428287068a0a3410783e100be13142b882610a5207da262c23904aa1ad408e816487c30cf424a858309ea037406c83e1098a15c42b78239125e105427384e308b20fdc57244c5841e09842948c4f144e05ec26f85b0868b0f4c170856f0a4e2562170c4150bc5017e14684f50b0614541078903092a12cc515805f068a0b8202fc287050a0cf424a858309ea131402f8571037210e4656831d09c623a20dcc009012a023c0dc8c4280bf0cf4141841505fa0a1c0048445087615b404783fd00be043a262c0090ade2c5c222823904b602545c5808e868b0a1c14283bd07a62c94293856e85c3240c24a858309660cf427a85150b460b8425284df0a961acc5f042e1920612542c184b3067a13d414682e1038a13bc64c8169098a15c2170c4f50b061454481849509660cf45158285050628641a282e094330f7416d4345806e00e41a283e116f10b8651582870506240c24a858309660cf427a851518920b8450c841505fa2e141fe4a199456240c24a858309660cf427a8515051a083c2b78b170472096c13c80bd09c6286408f8ae48b47240c24a858309660cf427a8515051a083c658844f0b4614dc2a94cb1892a160c25984f50a2a11ec0b34c138ade2c5c2d38c12995f013c2c04943881a0db44a1857c8cd30a0433445a3889e168a656c41508720ff2572cae509dd05ee24a858309ea05ec1fb843b0ae2167e11c88ee82f7113c2b78b170b3e24bc51384e702f61212655c309091e229415243f587ea11621f7c3ef06ee0d4a5b8c1f303de09e22b4cb7106a9159e2b485668c07135c1588a930e06180a654c4fb06b1329e0f080c2980f290464d48db808a027446d49bd856626f25c2c11f122915862b085529623160c14c8903180e12c22edc27f0b810c860478b8501210a4e14384fb1489015e2ed88ab00ae0a4c08b8b1084c7098c1904ca5889e114c1fd4ca3844215c2650c6db0b021cd2183c009060d168e2cf85a30aa609dc2774935966a18ec64d421587c208542a9440b865e102c49a4605884212a42c9411b8c0a046a1dcc45108ae0ee264fc2f305da11622b7c4f5092a15ba63bc4fb18ed2e1e1408b86993b0dec1a947d186f21f4264dc27f08b92ff6299853104b62ff264cc239120e06dc5f341b187460dcc22c409b8362026a64bc4f716d5325648b891b06760c02649c45f0a31184e00a8612938f2ee418489c687770ab41dd82aa992313f45b54c8f850e229a61cc0e701ad30ce1438a4c862b0c5461c4b1598662c52646c2ad186730cc1554c8b9216032a644c03d11d930864c08c209557258c068869b8bde1a6a2d4c5a903e62aaa643cc1f036e09e23c5c011002e1e2a56ac1a515a930864758c20990b10dc1ff4c839886098c0874c81834e25e4130816898770acc61d4c21984231fe0ed82788f0b07a43c249618a760e5c0f4896098fb00443c94c7b856627c24e4c0451391235e27e828711ad01660c0805880f700fc04b807b0b6d31e6096838d01b931de1d48c7586b231ce1aa82af163610e42098aeb08b131c6247845c98df09940d5492f847224ba62cc439066611622d5c5ab087611041a949a787ba1542323c43f134d03ee2f5861d01f501fe323834a80b3059414182d5129200dc19f800b00fe016462c4c6d935615d4635c2c1186531a6575891a954f0ba45534a2f8a7628bc3324c6783de07cc57340a9838602a233ac1e1119e13cc257851a8a0f14ec283867508ed127e15c849f12ed25964b2802898cb0a6448d83330701318e48784230506002c0af805d18c502b60e180ac95ff2bfc0af4c63848604aa630c4b5096e162c08e4c5f811a02c404a4c5d95aa07c413180d689bb25ec26e8aa696eb00e4019834305b50e865ba80c0829304440a4811285970e841654c5b8142019a61ec37b07f128961be83f88d0f289405e411d838a081413c409b823a013c04d44118b3a125c26642379246051a07ec3d1054e30f203cc0fd00f2094c343411b882208dc08d471384da09d40d546bb80f201cc38986bb18b306e40564c5788720c8a62ac2650b59314e1b98916963312c458c84b4954309545504b41847e09e2529c28705062d04061465f89ee294a218c4310652197a628c1c508fa)))) (q (q (ReplayFast.packedGroup 6 0x22043d386d9065614740e881e90396185c30583b903c2208a195c4ad0d621b5c17682f308b20e8c14082c111020ebc13f86ad05c210fc220856f11161b642ac853d05ee247c280842704fa12ac25480f5110a16643a4875f0eaa1d9c203832b121a0d9a2acc2810eb61dac2ac85990ed22214255869c8db32424513821302cd1b5e48b84ad0d620a6415e86d5836217b61408848897f0a040ce829d097e2212256c5ed04fe12b22f6c27d04fe218c2f682ed122e1b3613f827d06f6218a2f6c6cd01be09f413f88630d620e341bd8b6b1922245c300891b09ee21fc179887d0c9e21ec22c8441074e1ff40f480cf0d8a17b429d869910ea2efc369cc4110f11b3613e827f10c61ac4366837b193e245a366c27d04fe218c140838d074a10dc21f84410d5a0e9c3fe837b03d209fc13e8863192217cc43f80c110f607440e586190d2617344b18879188221d2362c0cf0d36148a358c3d1079e246c3588aee8d77101c1f546b389ee2912358c27d05020e6441546ad91120e8c43e46959332267c406462786f200221acc4fd08b20fcc1d383588c4709641848a408c0313ec5b545e5858629422d8c2e90b610aa606182a9017911f61ad80fa859311f416441c182b62ab40e044cf899e2afa2d6c837043a203a267cc550b5a133c13889f68bc7178c009800d0f19178e3d8800f0ef90aa610682a88b6308c414745a785560abc1d88b22838324940cd81c1099d16960b8817304f1168e08b806c8b432df44cf8ad88b0f0a04432458186ca30622bec6951782258a296ca7d0aaa084c5ba4509871a197a127c52d15820aba0fec39301a107ae284824f03fa07aa2bbc2ef052d095e12b8713044915b612b8b408ad3084401680f08ac30a144994095809202522a9c51b096e0d6c59e454b892629ba298cc3502c914a60238ad68a4f0afc5a2402b931e00aa286c2bf1779050e5488143088e0aba273c16917422e6c13881f689cb14ec1ca81e912a626da266c2f5052d13160e98842895b0a0441d448195262b4c155447f97aa09e223cc3b9135e1842224cc6702cd1116007878e816f02dc0ea88e3123510b660e8480881b15a4061440b83a60ee21ecc5170a360f6451343fd882a19441ff43e58872071c65684150cad0f860d08b71190d0f4e0fa80dc8787076407643b982de003c0a9436b80de1aea1a2c27119050d0613f8a16866b2654004432d87060f92194c27f19550bc613f89c685bb00445d8407b801a01ea146c2bf18d1099e2288972831b06340af426184fe2eda12dc2c31629096613f8bb880bf082c02f424d994a083a11ac4f317d108c600b8778845b005c1484205840a2a82111c3190555083e20a8c58838f0f5c62341bd8a8a13cc28a824517d906ee53d82f70326136c57e8c5111fe06320dac17f0a9a120a0d9c4650a1a12c2017c343005e30420cbca9902c906360ad891705321ac425c84b7092631420bdc393135101fe140807e82370ee42f241198a6e14c45bd83b908860f4c22c410d803a033a082c43f0882134a07ac43f0882132a030c08f06360182064c39f08b1026e11c80ba80f3161c651406387e6272a030c31308b1002627a84950012119202fc1bd12310026146805f048213d42c18515041e12541428283050e002403080790136018c1c680c904e22cfa064c20f09ea09e4497825b0ade14dc2a9845316a9026e24a85770ae210ec1fe845308aa10542a984b10b3a0704277407994320cec1a0406380be00240318259167d018e03084f50b060a3428a805f00120a1c1428241093614042ab81e1044a23bc138825b032e15bc0268063121e0bc405e83450a6e0852031c287050a03d404d83d3164a035c0598ca100c61d4c3b680790e7d018e2c086e101921b72030c4f50b060a3428a820f00be090403081c104f2241c03140f58de61bec37886ef01930f24145894281371bd439c874b0e5a1d6403cc4350815018e146805f048201840e084f50b0614541078063032e013413c824d08f2139426f84ad0a9612941438285092a126c28085570aee15c44ef843b088a2564605809b080a106465080790dea1ce43a587410866102a03ccca1078e04142c087290e421bec11880f50231018e0f0828c80c313d42c1828d0a2a083c02f8283092a12c40308a650316136c242833b05fa105448e825b0add01862c18495096213d428a854b094a0024141805f051a083c031810d0236121416b8061032a0bf4226841517c1018627a85830a2a12542588287050a0a34107805f0a96043408d848505ae0d14004890f08ce090424d850104e2065c026806116f2109c60985a7087210f42b8892f04ae01e42c087530eca1d5c36683c50191046e004805f0b061254258890f09ea14542a58467050e0a14146820f0936140423f8627037a23f402682f100c22de41a284271826169c21c817b087a15c412b8ca100f216043a987650d9a0f24064c40f036501e636986e90dae1b7c37186d9019201e2086c49509620434242862711fa2de448385a70ae10436141828506760b72031c583092a12c40318195031a2de453c84391825018e2c18495096209040cb88fd04e206d424284cd14ee0cd449c8b3f12390026146805f048213d42c18515041e125408684b1023606ec03181650482189c0ab800880c709944fe4009801209c412d8267032e) (ReplayFast.packedGroup 6 0x17c57783a910de007c3e187dd06ce21c404c886901fa303c43584ed065616643b3809709ae1e7457c886681fb01d405480fd01320d9c03a805f15de0e8c1d4827d07561fec175859710de1f7400f82c903d213445ab81610dda0dac38f42eb95de09f443782ab059207a45718c5502c21c8a054c07504fa017c57783a910de0eac3fd801f0f86026417f87dd06ce21c4434832706721e7405480970d6e1afc07082eb065612ec18786c10616166c21986cf161e1ae2185c27f06150cae13e886f06ce21c4607832a86732bbc16380fd06722d8207ec2ab15dd01d602f837b00be01d41d183ab073226cc48d82c101fa0af422c8425922e0aa621182a8883b13dc5ed84170fa10e6e44a888d0af6224203ac07500be05ac1b3809904fe21f4131839b136a21d41cf841d10f60a5c158803100e6141c4ab8b00883b13dc1b0439f84fe026443b836710fe15e42bd887b09ee2f6a1cdc26304fe007c3e587df013221dc1b3887f00be1e94054809707361b2c2bd8c9710f50e6e02f83670132325c312858c86ff025c365407384fe21ec43e82d50c8a01ca131c37b00bd01d6300805e803f017c1b3809904fa09fc00f83a9074a0eb41cd887f10c621dc3ef837f10f615ec20e86cd073e11542c687510aee0b3c07e802f12021d1436584bf00ea098c38b441d84fe017c1d483a5073609f4431837b04fe09f44318083084e246a1bfc37913aa020c591891a803f017c00f837f061a107418f83a7073a325c212839e80e701cc43a442585de0b444a48296863f09fc43e809910ee0d9c43f805f084a0f4416a83bf10ea113421b85f30c8a0c7a212c9d100bd10761cc83a30586120422c837b0aed0dfe02f827d04fe1e943ce841d084900861778298803f017c00d802106fe007c212830c89030dcc266442587320eac1d1837b025215dc22c401f80be00841bf83a307560e6400d836704fa0e34153841d10de1fec17281e908aa007c1be85f316e60aa220ec3a307320af41cfc08308b10dfe00d805f06ce026413e827f10fe218c43b887d10ea03ec1e882e308aa0bbc4ea8add063f21ec2c680f481f703ec02f429784fe21d443e809910ee09f4431836710fe2b7414b887a81f709fc13e89d110c503d62bd80738a761da2010c05f02d609f413f802110c621f404189d104fa09fc4318a8d0fbe02641b3838d05620b3c18f8459086e110c1d387fd06f609fc43b887f000607a42f980fb0b1a21ec2eb857b00521d1403986f881070dcc4bf40218036017c1cc83ab07460084162812908b1008602f83a301060eac010801b0252276a010c27d06ce21c402f83ab10de0e8c1cc801b181e21ac2cc8737055605fc19180f106721b4401086ce81070b04617405f850209f42c3827f10e6017c2ba827d0b0e09fc140887318d6017e13e8587073e0e24140888100be026413f887306fe0b2413b839f04fa161c15e82a707a20d9c13d808308b203d436c83af992614444a6408384fa161c22689170842133c4a68b0d010509de14088890132220c1b3827711150e7e140827d0b0e017c44488810132220c1b3888b110e2b742bd853b0ed2163420e862486ff0a0402f8889110209f42c3809911060d9c445837f110e2b7414bc57b0a761da42c6841d052d0dfe13e8a510b0d09de4428c0f09ae16643b3405f84fa161c13f828110e6017c2f2828100be220413e858702d61e9c528827d0b0e0a0413f8873075e0d9c15882bd06fe032448b820b89e6108428a851b0a72074423b86790b8e0ee433a882280bf02641b3827f050221cc1d7839f1692082c441888b110e15ec440805f110a120426b87610ec616342c78455048a09dc38d405f813209fc140887304fa161c4f1846f04fe0a04439827d0b0e278c064839f1692026444183671116221c2bd805f0ec21da4210858f0e760924251870c80bf09fc140887304fa161c4f180c901320d9c1d7839f1692082c441888b110e15ec440853f04ee109415382c307021014312827d05021d8c3a887450e3a136402f870f06d2128c326873d0b8a2ae4215875c884b09fc140887304fa161c4f1829b05550a5e210829684ef09fc1408873019202644418367111615ec0e8850504ee10942348763083a1d32212c733083a1caa13bc27f050221cc06483b5075e09f42c382c311c60e0405f84250ea1082e14088831116221c2bd888104fa161c13f887304ee09cc105858f0e3a1da4282875112421d8c26b888513c60e02237c4f1157a23721b3c28106ce2122236c9e308b111ae23587610e6211b4382446b88d61bf4234870288d711bc235872e86cf13f41b384ac897f12fc03986c90a061b2a25fc6f70a061be2256c30d080e0e641d184ad08b112ae15e84ab052d12b64e984ab866626c2064c3af019112a65b780c2884f0b4422c440784fe20e21f6c2c113b10fa627e836787da275a00fc27d10da0ac443782c50686219c322853b12c61b143648691003e2ea204cc09906190cae367859910d50c3613e8828813312b4358828104fe1b5c17982f705da0b8422c8427075e10fc22084430d5a0e8c3e6832b110e0aac16082c3123e220432287a70a761d0c3ad876b0dee15643a784bf080e1c541f48a150caa1b2431f809900e60c32195ca51050212b435886d705da0bcc22c83a307621ffc1d7827f0d5a0bdc16082c3123e)) (q (ReplayFast.packedGroup 6 0xbdc4cb4099800619b433180990b8e18a41ad8ba30d3d0bfe0c082cd18190bd61c8897a85d730345d68b3685a70a0c073800b0712245c34780c10486042a167c28314a20e242e882d3059e245c25281bd0842181422c8567076608d2170c99f13e10b6e0738ac885ab09cc47242d1856a1602154c4fb050e2a1c0fa8ca90a6e119421d856b14450a9e15a822c852f000c52e42958ab61492140c9fb0c1a1a7a13fc37d13e509ee001827a84fb10641ff427b914a25ea13bc3a907460e641bc841d09561162131c4f718e6172a128c0ad055509061d58c7314c5082e16089d0838f059450e85f4836307d45b1419b984a310429c867a82c3116418a8b4682570ccc4d2410b8846017409540a5814a05e401940fd87560d4a07dc2b905761f0207ac535022902b61cc83108157270c0604099800628d202bc1d100ad01ce12f810b1895000e13e88290bda000c4564035830609bc50d4029876a0372002c21d0399000e2f6840700060c34002801f0131008e156801f81c20cec14a82bf07ea0d4a002c407061a0014255830d00520b0400f400586f60c32001c30d006a09ec13f845b00e61f7c40a80030046026464e865f015a324430083e3082a0ffc43d887f10fa113c21e843b043a00143fe87e705c623340e7861b11a212342b288770b321b4a002c005025e07a45d5409993a20c32011c003061a09ec22a8451193a0dec495400384fe01cc186809906ce000c055801f08aa114419f83ff0fa2008c01b87a4815709fc039836710fe026443b8815006a1f7c186833b07a2228401482d50f4a1f4443d857b01ea0bd421087cb01560dfa07ac27f06ce21fc04c887710f615ec22c858d08860e9c37c812f0ff901ce18680f500e60cec160802880e700d4186804f01ea2a441d4800306ce026400f8455067a2c1c4ec8add0b1a11ac3f1881710020e6c03940f584f60c3415780ad993a0dec20a8439125501d640488010a76201a027c3ab055e0eac156829507ca0d4a01ac27d04fe02b41998035009e218c03a809900060a9c1d582ff05f626740944075815a09f413f804f10c60c5c01a833304f601d40e380e10cae248c17e407584fa09fc02782ad10c5013e01a837b01ea00d4056827b04fe013c04c83671236228443b887f0c9e10841ba80fa809f02b40b0831b009e01d407e416181ea00d40568333063a10fc21c8c9c81eb013c05683330582007c4d5404f815a0ccc0148035009e0c6c07a80fd08a6195c4ff803481fb00d4056820f193903d620d8c3e809f02b41998029006a0dec19983530872083c293831c806b0a0401a827f10e609f42c380ad0666007c1564035850202b413f88730632221413e858706660b9c15f82c305820c443d3888105e60bd4211888309d61f3426b86e7009e05ac01a404f89ae0ac430186730162013c36340ad8bda02b4157840681c3105420d8352815b02b413d827f01320d9c070839d074e0eac43b887f01ea0b8422c87d1084203ee49d887b102a15ec10e82290e4d03d607083ab015a000c04c827f08aa0cec19f80370f4a325c01140e1815a03842ba89b10051038605686cd13fe0264070896d0ca103861b3809901ea007c2bb845707fa038207ac8a107a203861ab84fb077d02b613d80ad0132229c17f40ad84fa09fc1578862804709fc1b3887f000621dc43d858d0af61b2c39980230e0d02a60f28b62814709040cd407585a63192039c12f0df1017e19d82da8053007c1e8802905c60a0413f88730c0209fc14a88a1050221cc1b38099073e1f4412880728053007c14a83d113660a9c01483a307560aa422c4029803e0a544d982b100060d9c04c82810052032421087a71102222c44180350e0e082c2bd8886806b05bc5678822805300a400f82a7052a0d9c04c828106021944440888b11062224210846f04ee133c22f803517b62b7201ac281129a03d44434029803e0a9c14a83d106ce026414082f5110200d422c84410db200a427589f7157e09d42c9894c8053026413d8277075e132a00fc91b079e106c22c801f0daa00a201ac281111202644418367111622042c6888715ba03d2014c28104fe21cc4ec83a5052d007e323857512360a0413f88d880070c3402f800307320f4407d400380be000c1b9891b003e000c02f803506e600a415382a900be314c001403580be000c22680290c020efa001c03512da000a01ac26301323252014c05f04fe00d200fc05f04fe00a400f8035875620e2014c3d1079e246a00fc003003e00a402f803506e606c422c83a5063d00d64d9840680530b440518034803f007c02f827f107208441ea83ab01e20dec4d9401f84220f5406f800300be0d9c13e838d15de21c41d583a90ff603c44378031044621ac0f485cd0d36033a001c05f02d6026413e838d003e01d457788690f860e641d583a90ff621bc00180df042203c40f480cf0bce182c47c81751041000e00f80a9015a017c03a8aef07460e64054845904fa0ea443783ab0ff6007c3e1809905fe1f741b3887101fa0a9c0f480030b3600a401a879c8053101413e8281012e1adc35f86bd01c20cbc2e283770c9a0da4361400380ea09f402f8aef075221bc00f87c30fba0264434816b00060e3429286990d22176430588f9104205d40bb81730f3a219c2378a8b012e1b1c3648469005103f6054807504fa) (q (ReplayFast.packedGroup 6 0x1a644278855177e214a066c0430fb102d65008811050a002c01e80b501960abc58d8c5706a60d6c40e80cb055a0ac43ec8829002e08b422e863081970eac3f940b598ee207405a838d18ea0abc58d84f718ae0d4c1ad87d9103a02d41c682ad0562156c22e83b90c6208b42c9886c816b1f642ad862508dd00d63ec8285001600d402583f906b600d427e89e7014f20a43db8613109900d60538a0101961f6440884fd18ea0e8c1cc838d048231dc01a87f308de03340f2830502d2286c155825704ca0b1405a40cd88de25d41d74035871a139c3f9846f03ca06dc01a81668197280440884fd0482029c3f987d9050a002c01e84fd18ea0e8c1cc838d140204bc237842103ca242c0db81690196095c63780df099e02d64f283f30ca615ca053cc7709fa090427e8c750bc20334544837d07460e6427e828507d2116416380a7099e0aac01b80b5060605e403688f5033225bc136823b165903363068a011022178417f84fd18ea0e8c1c689e506ae0f8c16380a7099e168c45e80df042a264430281690e26078c06181170c7e03343f580750eed18161c681e503ee09b40f180c3022e18122d1c60d058e029c26782ab117a00dc06f830302f2186c0b487130332168c302863f8fe618960f488528c3707940fb860504da045c52a460d8fba005c3eb46058fe60336000812f0199008615e80208c07070c03245b7963616dc56545ed905a20cc25e88348bcf085c1d445e58f8e12f43e245e3801a1e7a2e1c5c30b9517863c5878f001e2062094c8ad02520bbc5748459074632722ebc5c50b9517362e687a3002a1e0a2e6c00d00221f222e5c77b002a1e3a1f7c02307dd172650781668b8b00442e1c00d0f6512fe25f82908b37030c07fc15d01fe057a0d1cc29073d051e13c81a30a61035606a8447130a051a1f7c25b0a4e0fba255c4f70b360df40eb84aa8b8331fc0af44ab83c22e0464943ef91d60dec45680f118c602f2011c25b06f622b41f78b0b09562c1401145bf83d211ba2dec4fd18e916ee1ea8c89077116de22783228b6712241cf444383d2110c4be829687df114c1f7423783ea08da2d8c04d0b61079e02381e6868b09bc1a245a9842230aa2c7c58f0a9d147628e87ae866f0cdc33845a7850e1aca118c2310bc5166e143894486a31254601411b86a2046a03ec01100f9084e1098c448b3309bc2d4440d8732103200fc3ab055a007c027459383a62d3218ac3ab062a0aba00fc3ab003e22b22c8c7130d69163e2a889dd143d0fbe0918a72862b0eac52d83ef06290bfe51e8b6313c22a8a164c2ff05910fae2288b64808301041f5458d80122142288c4950a21161e01e88e087db0e441f64581914e1eda2bdcbbb073d10361d1840c8af3012408f8b9e815704dc07380ab187115de02483f7027e04422bac35b14b115be02087b68ad72eec5e3442986b6299a204c00708950fae414896d0f6d015e0c382e900ad0d2e00987b6865f18bc3248a49045a0d2c197834c878f295c4f58680865f10a420483c7065e0faa235c46b109912c648f84b08acf2eec1ff4565856a003c00386890c620e3450282a686eb0dec1ba456387561f9a2adc017105115661c685628a97079463c443f95f2142c616843f014e0c8a235c46b17b1150e025800a8a8313e41b9433589ea0cd202bc057083914fe02588ec8a7b2b6c20e44a987262a3a1a4c35b069212a2222c017088911a60c3846884d7172413542e18c9618f41708c1a80af015c23445358026003c3bd4521856227ea28ec01700261eca28ac0130359144617b8b10874f0e9c004405f80be01b2283c37d001114160c181628a07244c0c1408b83d20a5a014cb3303ea29fc014844701150b4e0f483a8821729441c488e105a6245c19d82e308a603ac2a18687024e042a1f6ca13193509de1f6827689e314ec0b7847689db13f412044eb87722d32266c1a113710be617c84cc898f074c007842316990b260c08aa3059a2be426384848447088c5ef82c912e113660e984d0875b0ee430f42a9875a0aa2268c3fd07fe18745fa44cf814e2d820cdc3050562066a266c3150b4d132e0c08790891b07a4246440d88b20b1412843a589f60dec46a8a8706aa10341d2827c8817102c2e383fe897f22ac1fa4003800630ea015c003005511e60018478897b000c5ae44ad800628c2252c00318e101ee001807a8947000c517448d80061502240c00317e111be0018bf888d7000c5d34469800622a222ec003163d116e0018a688887000c35244418006148221dc0030cc110ce00185bc884f000c4c94423800626ba210c0030b6d107600185b2880f000c2dd4405800616fa1ffc0030cd90ff600188ba87eb000c33143e58006199a1eac00308b90efe00186648773000c2e140078006001a02ac00300a90ebe00185e08753000c45843a786b608b21cfc0030b810e6e1588a50809f013c456437f850629121bcc379097a1f4420e8c8486ef0ac44e843758956279213bc27709790dce14188f486d729dc5608b2886d33034578854a86cf005c15d83b902de074403e4339800622da131c3ab04c5094612882ac86570d6c59c432785660a0218fc38900110c761ad800881b7035c55b80da8623062c2c8815e861f06ec2498a9a861b036c0b58a28846f002c0738951008a317406b83b3046d0c2e1c886948603) (ReplayFast.packedGroup 6 0xc5c0fb85950636097c07e4321809204dc181808d058a00b444b42d992e206a40248b9b09ce070c4c6426d84da121216bcaa3034a2d8c0c082d90502121c2a481f6838f060458182d7038d0c660b28b9b0386024218bc98b01290c561c984e8861b062c25a4303822a24c4088426983e2069413442f988ba27320e2c033122609e20cbc197038a2b82172c58b096d0b3621c83fa81fb03f405a42cb872e2efa164c1f516662e640db850301b50b1e1f3821d0c0d0b1621b83fb08a60eda161c2b305590b0600882b5055b0efc45182a3140e12fa155c8a704610a065b182090302121a0d5c0e716c6060455181f1144200ca0bcc0e703ea2ccc5cc817918ba30e409b81aa84ef0e34132c1f5061a2e62107c33f041e25a2131c3091421018e1b7806284b70c245c342518612010c1a0424f85721a22105c2b90c4505860e8816083c7037c01541618736003c0b7802b01be24b205ac049128202d2097c923102103f61fd8419021d038662f816480e72a14111403b80e6038401d40c7956200c2043c0e70fe500c640e8087102200c4161828512462944470803d0f6e214400980c6815b07a41ca840508fa01fa018c0ad050a20a440e8bd1002e2144476803d0062214c2d985d08063021c40888ed007a2f4442880170a3e00c42448a3317ee13d4600812f01fa1fca097c265072a157c0a2412983c2166a018c017003e13441ea81d113d20d6c06080ed01ce03bc1dd80310b920592092c905084d03f65ea80e7130a051c09081df017503862858b630a56132a06cc1230185021e12d80d91052021c07040f18cb20732043c0ad00d2122407987f314662f541658bd110a22fdc27a88af18022f144c281470b16021c29f40d981b20386558881c81b320a45d287d90d1603562b78bc681a70d9420440c783a613aa062c9f30fe502b600f88488113011420a8419173d021e0ca82f9096d00ee00f850b059a2be4164858516c6060455180d3087e00ea027cc5d014a09e200fc0ad102203cc027808701aa007a01ac21d10a9007e079804f010e022406280c7003e00d41d58967180226241588c77097e0d6c07e83e310aa032e10e884f0866214a062c0c7003e00d41d58967018a078c41040898196007a043c285001600d41d582ad055e007c043808901b200c40b240d597ca0352027c04f0069035601a83ab003e0abc1568acb062e114c57583df112e195a065c68b0461031e276803598ee00d2053c125022501ce34586aa806b01cc06380a70069031e00f8319155e088c46b81a9049e0a7201ac073003e149c12d802307de1a2c4ff803480e7007c063807306322f5c11140c7803e1384039c073109d02d60fb813d022902b64ff801e80e701cc00f807b93fe2042039c7f3097601cc05383ef00f5029e00f852704ee163c160833104a210b41798c5280f701cc03d80f304b6007c2738b5f0342069413c89290a4e008c094841e80f70dd4039c85300e601d4065885480eb12ec600407389fa03cc25d801f050a0fa43458c75015a09441c683990746103457a845906420b1c01e80230d0e0df447a8bbb073e31f42f6403589ce2d7c0d081a517ce107a011c91301e1007e3ec8023006a007c1f74035806a2f94011403581c200d403a807b00460a143f983ab055a2c6c55882e515060f5c1ef835301b201cc005407b804604bc55880231302029c1c682af15960ab458d830507ba0f7c057882918fa212c428879310aa14ec155881114021edc04b807b018e1dba053c0b510222804053884b03d221443c987b712c61a4c54a40a783d22144256884a80eb008c27684fd050a23d45588c75071a1fcc4148c7d0b7e029a01ac023006a0eac5588160806b00d4097851f00462ac40b0838d01aa20144058075088105862db82ae81ab30040f480d518fa16ea097c0230a3e12aa05ac12f0a3e07a42df80d118fa242c30c80b4806b13b401a84fd00460a142de8ab102c223d41c688050ff62004403878910060aec245899b077d058627e8023050a16f447a838d15620584053c81107f228041ad80a682c304bc0b08c7d0b7d0586433886d03d22aaa01aca251022010c27e8035146612241cf814398fa20a201acab100471f640708143006a007c0114143806a20440b0820b0aae147c1bc801f0aae08a428f884b10a21fcc10e853b025e149c0a1854f0ee50906428821d0671058642a8c910069038663b885281ab21ac2408870806b1f6440e835701aa00d416282850fe60c5452687f30aae090422f83ab055a0ac45e48263127a31dc181882910a6214442581d3098e0a043c9839f02d6280416581611852059407083371631035640882c500861fcc49e826301aa214426385630f250d5e16287f309da2152162c2c510390c0e33e851c858b0b142ad8285001600f41dc86110c3e28240e881d310a20df42f9810901850b1640e8811058a31dc10e80430ab60ee43128a3a858b00d41628c770c4a010c1dc861f08de26841c68c7511ae13dc44f42c5802e293c43842ab80860874132426d934e120a132c3ad1405078e43587fb10e2098c247821d067221b2065c21d05a502d64378bfb10e100d605a851d006a0a14005803d03c6032c15682af16360ac462b835306b620a4148862f109e129442a41e38a3a207463b81e307720e3463a84f704af164c42841e38772))))) (q (q (q (ReplayFast.packedGroup 6 0x21041f1804911c2207405a8115822a20c205acc1f07c60124266822b023609e4090817b0fea0e4c1a7864b0c422d440e480b482f71fd41c98315118204b44d140f1809204dc55281f5163a0f4c1988c87071a04841a7810f0c96085c11c823f0c4204c440e80b5916a217204dc09907c6026c16280b501e208d40d481cc81e3248c08f80491416085418b40b5826e2b544af852903ca085c1138239039e295c214861e813701d404d88410136026403a80b5009223841f1809b01e1045642c8bb50fe903c641887f5172e0ad43cb40b582fe08d41fd84550649026e0d48115026e025204cc0750092238411e809b0462026460f80f5027e02d440d884103522abc4b88ba103ca05ac30781d103a6210c27980f117360c6413a8313044e044c09184590706151c28c40f1983e0124266813104f208fc1258112816b0124470823d0136026460f80f5025a01d440e80b501e206a4557831903ca0c1425487f281e320c4600885902f61fd205ac049183e03d409688e1047a026c11884cd045609e40908113042e08e411f8131016a2abc4b881e502d6073c307861903a6242c1bc40b590621fd43cb8b9310b9026e08f8681120e07f204cc04911c208f403a81150352210460088310fea0e4c13d879680eb012404c800b08c6026c5ad8c1f00ea238405a83e301e200e413c8121017f0f5410f80bf0c920d6c0f2834f017a030c1c680ef03be14b429940f1816a0f8c04c809b16b6307c03a822b16c609e40f28121017d0386061841314a502fe14b8b13043d02d602480990016118c04d8b5b183e01d407084bb01ea04fc2d7811903ca2dc409085e70225026604d8c1f01c2207404c80b51246047c011c1fd060e0fec229841300461f9205ac4bb046a0f8c60f807500922384118817f07f616bc22984550246105420b8413004602fc0e88929016a0c640d08be309de060c25c816703ca0dd42bf88b8816b12ec60f817f0b5e0124470823107c601d4266811b06ea2d4442188270c96231a04cc09b183e038404c8681023e07f204cc4bb0136307c02480f5027e16bc03a80e1103a2384118809901e202d41b783fd09e6187408c81ef02f902d640e80e10136012460f80f5013203c447084bb027e16bc03a83fd0c3a05f40f7811909e602d20bec1a100920f840c1812102ce2f4c08940f180922384118822b07c204840898217047208fc09880b5104e210c0e98365116a2d4407886170c6214e43058a5f0bfe1a7a05ac23100ea13641df88a310da1fdc5be82b50f55026602488e10462307c07a812d00ea05a40b281e502d602d42668319060a05f4413883d06de13cc04c82bb0f4905f625487ef077e228c5c78786816b05940b5816903ca2e744708075173609e40908113042e08e411f81cf0262185c3058a6d104e131434f409b8976012405a81c5046a026c076c09d0112023e04780d9827e0fea04dc049038a038425d80b5046a282c1f18075103a23841168039013604fc1fd841301b2074428e84d0813701245058b5b0136023a01cc913125205f401c80ed07ae2dd204dc1f704f2059c090802d0136043a116cb6303ee0a0449482b101da0d6c1a68641115608b44144235971a0b320e2c0b501c2207402481c51246047c0e681a5042b07f4294830701020fec20a806683fb089c11c82d4839b05a45d089870b2a097c29441c580ea0124470823102fe0fec22981230826008c05f81d109a105fe21c8266822b05a44c3825f012902d603a80e1103a012408a800b08c62d6c0bf80b5034a03d404081c504e604840fb8113042e32642b683390176085428b819d10f5071661a81c4833b01240058b5b016a069407a812d02fe118c1df83d507fa242c324861d033a07940b38b59186a04840898217193215b40e680c301760d6c10a8b4315b2145c3f640b582d22e842ca80b482ff01245b181811546069407a81f701022b7a08ac81d01c205fc08a812d06ae0124470817f022a04b403a83bf121606743f9839303d20b6208ac04901ea0454137827104aa0694282419d83fa1fca0bfc04902fe1a0408f89070222261c113808104762e120bfc4cd00ea01244708231046a04b409e8987033a05fc422836f0fe20d4c0f483e507521a0c10b8113024209e40da84d50982157443f417f930e0674470823100ea13641df83d509a2242c32482d303920de40bf834f062a02c21bcc1fd0fed0b4e03a87f305a6214a0bfc3bf11460f9434182170226048413c817f036a153426a848709820ac42ae8b7d101508d602480f5034a025208dc1bd023608d21bac4d9043e0f54268835b0c9207441a7838d07260dd427987f686eb14dc2978b711892048405f436f89b2210a1abc4bb108e1fc41fe8845072a07a45f943538cd21fc2058c3910ff102560248095011a02c40b240e1897604dc1a980e102f20cc2070c13701c20cde11e82c50fcd03861a9813700922b5455280e1034209e4090810f0222085c19b40e19736023404f80e086a704dc25d8049099a271456a82790242043c088821704760cdc0bc83d307660fec22a8b8d082a1a341924337858a257c0f2807507510cc65998b99154a06840c141bd983e133411581bd04f10c861c88b3a81fb06a455180fc847b04dc0248941022208f4483822685b3224c4d4886e81fb06a45d08971155e012416c8b5b0642) (ReplayFast.packedGroup 6 0x1065ad8ad508fd00b60118041092a207403a81a9155e25c45d081e502d600b4408805109f2307c58e84110b3a0dfc26f84e3023a0a740c1858911b618dc2b8856f0a3a0f8c656820516da31843f5860e80a3008c4b88aaf03ca12ec24d855700a2214442981d313420e4414b861912d61244451869306c60d7c15289f108621492028c49509ea0cd42c182050b3e12cc26f83d8805b01d44b88aaf0352008c0208495005a13e460f84110b3a04742c48ca2805b01d4020881d004601440d48ba100922abc4b8808d03860c0c1f888e9021e05ac0f2808f139e0604016809d0bee14743f0860f1206074c1d08891113a0cac436407580822074011807509f2307c1b988290132020440880690fe607d45cc81b702d6022442881d30402251c3c982b30362212a044c3350b06089404d80aa810313e41b988290132022404a8081176502661ad83650b1902564d688cb071a02643f9408989f20dcc41480170f260ad4044885103a62d4c52f40898f2613e41b98829002e1254004858306b6025446480890fe502ae24a8335167e2a5a04dc589066a08e40984099826e0f4a04ac35b099a08ac09888e903a2144c5a883e3172901d6020881d0046214c1c88075015620a404c8793013602643c980170722125419a800906b61a144d68b3905ce0ac404a884a8157008c03a881112da15bc3db801301530e4403f899f0d1101d61c880f3139e20a404c879300ea026e42881d306ca25ac59c81e516c6212a03ac0990f260e442ab84f50012160c1ad832f1672187c34c80751095026600b8391056a0b44462831d10a102564818c1705022a8c5b1823b0d6901d605481cb0a4607445544041903a008c03a81a9155e25c424b8ba100822c74208859d12f2134c5518b0908f60c6c26182070ac20f3c0de83a0808325c40b58aaf03ca125c0d48041154625e42cb8095109a214c414884b07222dfc3488524812b2abc0f2896d137e213442887b703a6004c0c388b880830254408897102d60264426885310521e4c1c882f50082137431984a1146d0266408897102d62abc0f2896d137e15bc3c9800f0132183c30881d3104a23e43dd409580a201240d48ba112e202340e188e9021e125c0478aa3190204840a3408f83522e840248971011a070c474810f023e025203ac81d0046026c04788111776213c42683bf0cba01d43c980ab105201a43f98b99036205ac4de884a81570f544b680b480eb0ffc2e383d50c5e003c04c84d9007a2144470882906ce0a9c03a884a811f307c02480ab139e2d6c07984f91776155c427884d1052096424e832f10a20d6c0e383c311d2023a055c049177621343c9800f07aa134431781d111c220a415a84bf154e0d6c52b87b681372eec40e809b102202ac4298b4307aa0d6c05a896d1052005c03484d103a2031205ac56f0a2a1eda055cbbb00831e4c429800f07220f541dc827b0081026e5dd881d0046155c04d83fd0c3a273c426885310520e445a1849d06b621445fb80ab08861fca04dc0f30046155c5dd879310a60e441f68b4307aa203431d83c9056e0a9421586ba8133003c4f7408f807209e4090811307c602fa040cb5b0092307c1158aa3030206c4474827902420b5c2bb8113021e0fc40408b6708b1022609b833080a306a409b898a8047212402880230112204442a808f0052024603487f2811f0f9c03980ca811320e4028881d0046023c4088aaf03ca08a4200885507ce024458e808907ce005c2b78b6d0fe502461908852811f014440e8c01004608a4200885510220f9c06a8089808a2e2203ac35b03790146011881d00a221540638073180220441f38073043a20a4636884f0f26212c205821f08660ff4428835b0d4e214a028c85500462074200806f045201d404484bb03522abc4b8881103ca05ac2b783e7043a073c59d8bab0eea187c30b842f04a6067c2fe86490c1618540808aed0c12173c20783c5026a0db41c9814f0f6a01444f740898046207403a8855102215bc10e83e71802022441488390f6e004c5b683390fe62144167810a811320e442782c710a501d61148401008a25b400585ad10261c92030c1f101b9008e424804911da0124011809100c202742bc8089049a023a030c09107c6008c04c809b183e01240058b5b08c6118403a88e1016a06a45578971154614c4090806101c224bc47e8245060e0fec20a84b7185202fa030c1210092077c19680bb018615a420980d900c102d642088e1022a08ac5b1827903ca04840bd40918092026460f80f5027e008c04d800b16b6118c2308075016a06a455789710a6207940908113042e08e411d823f0176030c077802d012204ac25b8c29075102d62d7811903ca2dc40908113042e08e40e780c30c3e0d6c324884115b21fd204dc13703ea30e204cc0230092002c5ad807511c203f404c83bd1082026c1f18235141603b405a409b8136210205ac115103a2d8c0c081e503ee080c3fa817b07261f8438c870b029a1c0204dcc010339026609b8336804701d404c809b183e02d4491811f0046248c231811f026e2a9459981f5163a14a419883e117fa08e42a280e0816b0f8c02488e1046205fc07880b503522abc4b8809503ca05ac0968107023607440e586170c1605f440d869f104d05f611883150c1e1fa208dc1a91742239205acc1f0b5e)) (q (ReplayFast.packedGroup 6 0x213c429830912ba0e7c0bc8b3117fd025600b8073010301c40d680798c22187c5a78851137e068a039c283149a15ea028c2830a85003e02188108013003c2228008801f002400788d30a6900ae1848c0680131f640408009001e005c0158c9709ee01442d388290f2622bc1604051909e1424194402b944a2152004c00f001200ac039839e8057005c0078009010221243c98051091230a40158073807e029c3db402b8a0206b4210800700561a64451884b09be06d403c8853179e17d4593882916d200bc16e8073032a0b9c49b4079872228440cd89f080a3213c6008051073e01c601f87b68013005c040800f00121e4c1cf83d507fe00fc31785c70c421edc028884f137e20a41538575141101461ea863b0182234c4144009891213d4028803f10921e4c3db800911be20a415a8071012a26ec0f3819916ee01e452b859d06b6306442940bf854227e4055c63d06b629645a84071909e2eec184809913f1002601f87b70f26122427a829f109605bc15c8071030a00244df846505be1bfc0f381c3170900264278bbb06120024288835b13f220a2038c49f12ee05bc15c807112c9014624485570a02108445188490f2600ac42580511052030415a82f5109e1a242ac88528057108445181ad0cee00aa040c7d9001e020414380aa81031f6405f801710a2212441480810f2502fe00782830157248c42880170f6e00fc0d6859281030ad40e98201017e0d945c982d106ba05bc318862d071e188433788b503d62682039c4df056a18f43188b8f14c20c141738b1914ed003e039800f0f2501ce3ec801710220384040807301961e4a040c0e1002e204402184050bf628e430f845d0c96020406a884910aa01a405587f281ab2044040845d0c7a13d440887931092030417a8069109e214c3f9859d03ea2fbc16440819472187c06a884910aa087400281d10101038600b80d9902228e412b40d580860e7c24488290506212447d80a910a5032e27b80430ac903161bb825081830c245c7402b857205bc4f8802a817f0d94153402b857211dc015863501c5005e00b881c816b252c27f40a79246011c08f80a70d020c1c1fd8455082a29d2053c907044e08ec13a81e6802f005c41c40818086101c2fc83e705f20d240a2403183560bfa013c3df05c5005e3ec8081014e00c400f884910aa005c01387b6802f005c142892311da204401e806908ba108c20287f30c96187c2fd80aa804f005c01340ab843a0f9c57d80ab039d029e0538828806300c43c940ab8a96040a046c03f0119029e63680310f260a144258a4d098e11e40b08850813b00e4640814680f313d403c409b83020bac5b1409589be23c40da819506a1014e02780e700a5023e52b83db01f1023604b853c810320740408839018e238401e808d10a21e4c4c886af001e11aa046c8e1007a131c3c9408180f620e44248829050a002c01e801717a221444c889270af5014e0ef8a80809f039c5ea804e804f025c01f84070842107400383b90bba1754305844b0c3e28240e8835b0186030408b80df00a60a2c013407b803e20e2020c023005a01ec40e804110220a1c453856f0f6e004c0d686110c3e02044148057109a28ac5a7885080af004c02b4081850e229c3db801309f6325c613896d06e615bc3db8469109901ee03d897102d62abc0f281a9004600b440e8287011a229c55180810a3a183c0e984fb050e20a4425885105662cbc61482ac81032abc0f2802309f60a1c4e78c9706fe20446148080811b008c143808d055600b440e807b12e205ac55781e509f620a430781d310a22cbc047407b90aa2074600809500460a1c453802310521edc1ea85df00f502560118287114e273c4708c97102200f410e8339073e004c3dd408d805a008c4e783a481030ea4453821d10c21efc00984d8808327fc011402d804600b4618802d0046007c02081a9155e25c42d3836b02d62074040883910a2074c4298829064e212a040c02d00822abc01185a703ca25c40b5881d12da21440e9834b0c1d0106011881d180201040e983ff0c422154002807a808330040408023003e214441c885510a6213c41484f7077e0b04349879305961fcc02081df04fd020640e808103a630041ff862110aa00144e788108103008c64b8850807704dc087402d804600ec4b8816b155e07940168287103a074c30780130b0100ee016881d0ace171c4268023050e074c45387b700260552016c851103a00b40118287124e2eec0468023003e20e401183ff0b8e0f5431783e50cd60a1c42688a70f6e0ba40d7818711f20204530402d811a00b40d48023185213dc0478aa30075023e614801f10720b043c9408d804601ce64b88288077007c14383f51156213441c884b114e06bc3db402d804613dc14384988047212440e8073004600b401d89910ee101ce011803b00e601d62a0882880e72074011802d018e00ec4c8885310521e4c428800f03a62d4433c8c6d191a212c15884f08077213440e8075005a01cc5dd8829011a00ec345884b02a21eda046c02d00e6213c5dd807508b619fc455860b105200b434587b702a20ba40c388f90b62020642584a702d62eba03ac96d103a01d4040408987e223a40534081805a00c40398bbb07fe171c42687b710962f343c9407598da00b2028cbf711bd00b6424802d1071) (q (ReplayFast.packedGroup 6 0x30a45dd8489007e1f640d4897102ee25e42ce88530b2e03bc1118839155e079415c808d10920e444f886a90a49023661488d7177500fe01f87b709122eec03780031842069c4f68c80810f0ae44b0403f807e03bc006806f00062eec614808d010e20a2046cc29177600fc077800d011a20e400f88490d46034c428408d807e03bc006800701de0ad40268bbb00de000c244863d171e0c140468040810f0a0c46b8b091092214c0548839159e3234158808682032bdc0f8818a81fb169407dc18b130503d6558801681e32ac401540ef94d603b600b80e3803e00ac41c406389fa018c1aa40e183ae062c0ad815f03ba1692060c0c103ae124c64689e3057e260422c8bc9020a069c0c58bdd04f1036e0bb815d050629145f58b37158e143c4d340d98cf211d206ac38b0fc9032e13c84e3061903161f38810801300243be40c185e60e1448b403382b62ab43508032815b03042f9865f015a10dc13e40c1850e17cc08480ac817f078407f80ac817707542d4815c816f047c02383c10d0102d60ed818f02bd02c600687a0815b0df465340ab84f223a4053c13d0a510276573815a8137062c2e04045808a0bbc62d409583122b9c47481390a5102360b581c0811302e4017806c810f05ac02040818fca02dc52b4079915a057c48788b280ef0f44171407386f6007c4e888ad0cae0bbc5064027803e009c4e840718a1a2f2c23640138712233c52881fb1296078411984af002501ae00680a880b315bc408405380e21f62028c3bf07fa230c45185a0809f2b0c2aa404384e60222020c00d011900e60a082688063115c107402d8092282a015c0410005008e0168002802f008c001401387ba084a007c44d07d5002607d87c4800b0e5c1e68a02800720743ec80030ab60014004800f1402204464b837b186e30a4120885480133244002c0030ab6212401580090506010c0018013002e1edc002803110aa0f543248923046e20443f9839315f500c6141848918522f3c17b830110a2245c1c981d306b600c445f812e806308dc4054005802e000c00987b7000a30a41858852800b0bdc002402b8086000c004801710920d2c018851f050600e453d830105620e4c600802b014d00e614180388063004c0188051009e1f32028c2f700a1013e3ea87cf0fa6123c18540438006156c02189bf001e2f0c00480590506005c42489231096214c42884e507221fcc02780e7024e308c0f280db02d1010e00780090506005c02182f7166201464298b2b1091010e141803100732eec11b884f1092096c3f9403197760f5431d884f10a6098c424400f8696000a002c0b506fd000e3ec800f000600142d38079002d00160078003000a30cc4148c3118022f1a007c003000a002400b80311052003c01e8043109201c4408805316d200e40c081b100a230343f9885105622e4201cc29f1096047c01c8147032a01ac1738073080607445a940739502295c073835b14861fca029c49310a6014c425818116c62a8c26f89bb166e082412e8279032a12cc2c5809a80a731ec0558b38801f21240d68b4d03a2001c3188493053e003c03984f300a22da401c81470b16146c2a9835b048e0a445c180bb0566039c400400f835a2d340e886110c3e2d3c00386310c7a124c029807703022d8c55184df1376003c606836904ba06d413c846304920654258851a80ef214c003864b0c7a31ec60d80ad05b62002029c89d013631ec44840518302151459b403180a2000c00480170062010c01f884f10221edc18480bf05620acc425818116c62a8c5a584850e26244c35a4031806206b430f8611169e001c318863d00ee014c4244077913201dc0c08b63154608ac2c885f480ef223c5e382b3074e3002029c30912ba2bcc3f981ab109500c601880070c7a014c4428af31101015e1c980b080a7001c31e8053113627c463d80ad0562223c604880480a7001c31e830912ba2bcc13183411012224c1588c0880a30014414400f8302137c6068b37056216d40d9400380060014414800f0ad62f1c46b8c28801f010c01f881114021eda001c017000a00244248003001e00f402180711022002c2308053053e0ff426c84d1118621440e8805101f22b640434053807a01c4414800b08c2213414f8043115e12744288051065e184430f8a0903a203e406f80e70fe60e4c2dc8ad900ee322c321405186b60f0c52b81df013a051c0d38aa2801f0e7c00181ad0c22187c50481d1169e20a40078811109a30a4003864b00ae1edc07c83c7122608844838146801f01a4428884d00ae1fcc02987b680072eec427884d10520c24178849d00060e44428884b038e214a002c7d9002e0144002800f0b4e01e606c8a0100e201ce0d68256801f0014028801700f220445008080800b005c02880050506002c01e81ad07aa30f46004005802e002402c805100e6003c408845d07fe30043138811073e28e430f86110936025444c888f03a622d44d0816d000a054c10d821903f209aa04ac0c5102101463ec805111a6014400b8009012a212400781ad0c3e184417b891706b60a0c5958b83169e252c40382371139029e44d82371009025600b8095102201e651c804300f1025640880430af5014600b800900a202540538071109206b4308861f169e0a0c00382e110a62cbc42840a79092161c00382e10506) (ReplayFast.packedGroup 6 0x14a421c83f7001e063c01682268063003c038811f00ce1a340c7803108a6104c3f28a57122e29c4106803b120e2b9a018c0670d1a003c022809f006228041fd8459011e075447480a715cd019e0078045013e01c45008415107e0fec05a8ab501550116018800f00e2047c023891500ce064c20a808105f500c600780711402047c023845508ae0114050806700620ccc538807f071603e447381fa80ff047c48a800f008e0754573813d068a024a007ca01023e011c007807f122a019c0c780b70116105404a408b808e047c03f8067001e24540c780b7082a064c066407f815e003c0458415067e234c17d84db00fe3042057c00f14021a34065818f016e01fc0578455012b11441fd400f80fe234c08f8047001e114c22b8a7505f6064c26d86031709003e00780d901c202545c280d31822056a070c0e903aa03e206cc8d31402047c0238a710292104c1c581e103f603e410888e4801f234c500811f008e113422783f7022204ec538838b182a003a040c047023e03641c084590fca03ac04040d985de019c1a1829881ab114c20d8a708077032c03f8a01023e011c294803b027229d413c845508ae03a40ec80d481a72e1419f868c81a3295c59080f8819b234c17d40cb823e011c03381bf0d19022e05a80b68003000404540c5800224d2060c001058102ee00084be815300042f2409b800212f204cc0010945025e000880c81230004315408980020a5a043c00113310146000805080ff01bc491407580020ffa038c8a700df0a1c07a406b82ea11240ac406988ae154454f40039562000a032c8eb0316025a031c001077d001601e800480af00041fa405580020f52029c1db0085010657e84db14f60bdc0c98089186d00fe0f485e8806b00042ed401b92aa0aa2003c001058500161cf8001807e00040028991003e005c51f801b0fe6214c424885103d20e545678be502d6212c2be896310521a4464686290a4100160008285091200fc00f801708ca03bc600806b1092001442984ff03d20e54060882900aa004403488111246014c246812500fd001600f8849050a03bc24485d110a200144148011149a034a002cc8d0562300400f8017007e03bc567830f00e205ac0b987b705e601040c687d9183e062a000c03f000220440038c01107201ac0438035000a214c1498849172e031442a4007807e30c40318001003600fc41c8849000e015c032830100b1018e01f8b3118620a0c003c0011022006c4148091109100060358839000200fc003806f00c630c44248099119501be01f80ef056a018e03a8852800f03b401f80ef00c600042ab800701e62cd431c86970bd60e5c076803f0f0a07a400281d101a214941178afd086a014c0378132800303b4003883900d6021c0008397166a07a400286390d2e0a5442a408781da00fc077806385620ad415c8829109605dc5f54001807e214c000806310520a0c187893b00a5018e01f8c01052621245be8633115603bc2448b93051e21441738b6903ae062c17280ca800f00fc077800700c620a4600883900220ad403586890c6a0e5c424829310a501ae00d87f280c7001c031801b01de20e4414884900220ad431a87f280c730c401f4007800e30f401f801b01de300441c82930b4e00ac42980db10a2212c04387f2800f00fc00d80ef00c60bdc41c88490f6e003421080071146192c2d087f280cb00fc03182f700d603ba031c299122e0ac41ad801b1072212446587f280ab3014270401b807e006c031806511d62f9407780551052004426d80fd02d6204442582bb0136078c62e409b95aa0332032c017191e000a031c01b007e026c6008055007e006c032805900c60d1c00b80bb17ca212c054883911da2b3c0258ad501f902a6077805510520aec127841d071a0e442e9826510a5026e01280bb0135018e01f8c311091015601f80a905e60bb406c8063109200fc05480d900aa0bdc14180ef1662238401e806b8f6e214c035883880c70d641ce806281b303640128c0081b3015401f80a905ee006c077848917ca30044c28043159e0384139816b0622135402c87b71072212c00680d880ab323401f80a905e60bb400f82f705ce03bc15f84590762005c56782af1576111c07d815f030a1edc02a87d881f700fc494806101f902a60548c01004a0a0c07d803e81530a0c01f80a901f60094054cc91002e03bc01f81bb0f6e003400d8059050621245988853020e02a441c410797ca0a64158803f03761edc0778489159e065c0b5817300820c3456a87d881f7010c522819115fd035e4c2804304e603ea021c981130a09e40f68042812f03f40ad40658b8a03ba021c9850b4a059a00dc01b002e2554011402580062c74011401b91d600fc083801b0326062c0f8813901ae037c56a816702d6009200dc09711d6006c021817102b5010e474827903e204e406b810f0166057a00dc097007e03bc00d848904ea010c2c48221096612dc19e800b02be0a0c121806505f9041e475803f1802026e4c289810135019601d8064812f23ac01f8acf012e07c407e40d981de0ae400380d8812f2b3c475803f012e035c09c80fc812f037c567816b008e0124012c0ef0f6e1f640068097004a175454a4105841a23ca081c203127d02365f28016807f2eec01f87d9044620e40158bbb007e1f644b881771096)))) (q (q (ReplayFast.packedGroup 5 0x5c4648822906f6325c48d83610b562acc22f803906210036002800a80132f94015400780f600ac5f2800109f601ec0158009003e001c5b5800d18fa05d40358a2d02ce24a403381db001d0036006800109f62dac416400d801a000427d800900d2166403d802b016a23ac00cc5a50139003e5b8865b014a00dc56280b300bd0036003800d00020a1c03d802b0012229c5588c7d0c021f64418878f041620ba003c007000218044144007800213ec003807a801b000403d802b050e13ec00488a7008200344148007800e212a006c07b00560a1c5588009114e01040a1400180120a1c45387d900f600ac0048ab10002214c3f983970b7e003a000cc7d00f600ac004804d02961fcc006839703d2000403188a312160a8c067801d03fe0f2c00c85f101c9003663e807b005600240068a9d106a234c037400d98fa002441a88ad05de020c00f88d306f601cc03b891a801301ec01587f3006a00fc0168093017e00c400480750bde1ef41cb81e9008e04340624009806a00fc016807b0056024c05f8031003e1fcc63e8009001a0dec48d82b1018a1e6a018c175145a059c57b8a0e801300ec2e680c50062178c0044093812603c403d40938c0202062eb8034805b00fc01a807b00562b4401685d6807f00d403d802b007e2ac463e86010b85011e3bf80310f0100fe01a807b00561fcc0238ad1007e1eb400687d2807f00ac0bb815d03a22b4401f8785056200745f585ca808f01ec01580350fe602541cb8047013631f404089d1012602a2040c7f3010201ea04dc7f300f6026c04089d0813700d400680150fe601ec01580470f3e00c404987a0800300043f940478056253c0e88046812b01ec01580350fa6003455887ac8127141c056402d812600b201acc330069024e0bb8601153a057406d89c1014500d601a807a805b325c300802c801f003c408408f8342069413c402d805a2a72045c01f0046180440f40818562031201fc397007d01fe5588c7c80df22b41bd8a8d121e29c2013c01f050e22b41bd891b06760b8c0138371021202f2034c4f7192e007c41c882901c62ac40608792805b00b40bb826d01ee01a44fa402d805a2b1c07b8a9e805b05cc016404380de08da012c043004901c63cc8c970f1d004e18f801280cf055c0b38acd02c9011e1cb8785007e0ac406f8a4a808b1804011403b81621f1a018c397013500b65638482801f280400b811f008e003c0168111027a00c457381d5020a03e2018c02d0d02047c0078047022204f4038813703fa08844b68a010d1a272446780d504f20754068402d801e00c421e84390a5200b40af8ab50372229a016c031087a) (ReplayFast.packedGroup 4 0x13240b44009991a0af415f81f5005229fc1da80dd0092111c004400b800a002a009c84b00020232008c96d0081003e00080f480170e2400981288013000400b832308b20e040918a7100a6030a003c06501fe2392002c0b5159e00842d28387122200141d88060800b25b45678c8d005e0a3447688eb15620014033800714e223dc03640078172017448b400582be016c47240018002006c003400180462f940118ab10002001c0128023000a02040ed802700f100160008025016a008a000c001001201ea000c07b001618044298001109a212c007881d0016001442780570c52325c26b801108e214ec428401189ae0ac415c829905ce10ec0c2815b148e05ac2398070801720a4002c84b000a1edc015800b002200d2005c00b191e0acc3ec862315621ea2005c00110ae0014000828705661ee442d88a700161f6c49182511021002e03f802a800b0014000884c800b0ba400a80910012212a000c01f10720004414802b050e2ac40058c7d0009007600e800a801f052c01540018002052c0224001801e1804000400f81e200b2000c001005a00ac618800e805b01140038c31005a003e18788e117ca006c018800f004e012a018c0d7000d00b61448ab1011500760ba815b155a05740808163011e0214081400f959e0a1c49d800702e6)) (q (ReplayFast.packedGroup 3 0x2e1b280ba8013003c63e8002800f001c142800c800f000c0638c7c80030004424400580fa0152001c001109220a4009800701da23ac00288390006004405a801900a2018c45187f3130a213c3ec884d04c6188c15c885300861e4a001c00510720154001879311c200f413087b6800f004c076800510720a0c453893b00b21edc02880550fe609843c9817501ce007401940058002005c233800b10a20014567816b191a0ac404c8852800b2b3c0b98467009e323415e88e1156200240028007055e0e34064808706b61092003cc8d057a0a6c00a4005956223840048acf02e6119c0f281f3011207440028006802b) (q (ReplayFast.packedGroup 1 0xa000c00901da003c00388390002000c006800b00232f943ca400d800e20e4007879900060ad4004800100aa025c31d85d910be2df415182770fed) (ReplayFast.packedGroup 0 0x80ed03f607840b580ef000e0014001400781da003c00388390022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18864 : (runProg 6 (evenMask 217) (s18864,get4 s18864 0) p18864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h37 h50 h51 h57 h66 h67 h73 h74 h83 h85 h89 h101 h114 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u16 := (R (R (R (R Z6461 u21 21) u37 37) u85 85) u101 101)
  have u80 := (R (R (R (R Z6462 u21 21) u37 37) u85 85) u101 101)
  have u64 := (R (R (R (R Z6463 u21 21) u37 37) u85 85) u101 101)
  have u128 := (R (R (R (R Z6464 u21 21) u37 37) u85 85) u101 101)
  have u25 := (R (R (R (R (R Z7635 u21 21) u37 37) u85 85) u89 89) u101 101)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s18864 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z7371 u37 37) u101 101),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u32 Z1432 32),(R Z2346 u101 101),Z3452⟩,⟨⟨Z334,(R (R Z7797 u37 37) u101 101),Z334,Z334⟩,(R u49 (R u1 Z1679 1) 49),(R (R Z2675 u114 114) u115 115),Z3813⟩,⟨(R Z643 u9 9),(R Z1974 u101 101),Z2946,Z4292⟩,⟨(R u83 Z1025 83),(R u74 Z2177 74),(R Z3184 u64 64),Z6728⟩⟩,⟨⟨⟨Z159,(R (R Z7523 u37 37) u101 101),Z159,Z159⟩,Z1502,(R u112 Z2388 112),Z3561⟩,⟨Z383,(R (R Z1788 u3 3) u51 51),Z2744,Z3864⟩,⟨(R u74 Z703 74),(R Z2026 u101 101),(R (R Z3020 u51 51) u57 57),Z4508⟩,⟨(R u83 Z1180 83),Z2224,Z3250,Z6845⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z7656 u21 21) u85 85),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u96 Z1556 96),(R u112 Z2433 112),Z3697⟩,⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z1847,(R Z2809 u51 51),Z4019⟩,⟨Z767,(R u112 Z2073 112),(R Z3075 u64 64),Z4628⟩,⟨(R u96 Z1242 96),Z2241,Z3325,Z6992⟩⟩,⟨⟨⟨Z289,(R (R Z7686 u21 21) u85 85),Z289,Z289⟩,(R u96 Z1605 96),(R u113 Z2516 113),Z3763⟩,⟨Z574,Z1868,Z2869,Z4164⟩,⟨(R u83 Z967 83),Z2141,(R Z3128 u57 57),Z4711⟩,⟨(R u74 Z1353 74),(R u112 Z2287 112),Z3385,(R (R Z7145 u37 37) u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z7375 u37 37) u101 101),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u96 Z1446 96),(R u48 Z2350 48),Z3465⟩,⟨⟨Z342,(R (R Z7801 u37 37) u101 101),Z342,Z342⟩,Z1712,Z2681,Z3829⟩,⟨Z653,Z1996,(R (R Z2970 u50 50) u57 57),Z4308⟩,⟨Z1133,(R u74 Z2182 74),Z3193,(R (R Z6771 u37 37) u101 101)⟩⟩,⟨⟨⟨(R Z164 u3 3),(R (R (R (R Z7644 u21 21) u37 37) u85 85) u101 101),(R Z164 u3 3),(R Z164 u3 3)⟩,(R (R Z1517 u85 85) u89 89),(R u48 Z2402 48),Z3617⟩,⟨(R Z400 u80 80),(R Z1812 u115 115),Z2768,Z3870⟩,⟨(R u74 Z715 74),(R u48 Z2035 48),Z3032,Z4548⟩,⟨(R u83 Z1193 83),Z2229,Z3255,(R (R Z6859 u37 37) u101 101)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R (R (R Z7660 u21 21) u37 37) u85 85) u101 101),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u96 Z1560 96),(R u112 Z2437 112),Z3704⟩,⟨Z531,Z1852,Z2833,Z4039⟩,⟨(R Z775 u80 80),Z2084,Z3086,Z4647⟩,⟨(R u25 Z1255 25),(R u48 Z2253 48),Z3330,Z6999⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z7743 u37 37) u101 101),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1624,Z2645,Z3771⟩,⟨(R u74 Z594 74),Z1943,Z2885,Z4176⟩,⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R Z2158 u10 10),Z3133,Z4723⟩,⟨(R u25 Z1376 25),(R Z2316 u37 37),Z3424,(R (R Z7308 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z7426 u21 21) u37 37) u85 85) u101 101),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u96 Z1456 96),(R u48 Z2364 48),Z3495⟩,⟨⟨(R Z349 u67 67),(R (R Z7805 u37 37) u101 101),(R Z349 u67 67),(R Z349 u67 67)⟩,(R Z1736 u50 50),(R (R Z2705 u21 21) u37 37),Z3850⟩,⟨(R Z666 u73 73),Z2010,Z2979,Z4364⟩,⟨Z1139,Z2203,(R Z3207 u128 128),(R (R Z6820 u21 21) u85 85)⟩⟩,⟨⟨⟨Z187,(R (R Z7648 u21 21) u85 85),Z187,Z187⟩,(R u32 Z1522 32),(R u48 Z2409 48),Z3641⟩,⟨(R Z405 u80 80),Z1818,(R Z2781 u114 114),Z3876⟩,⟨(R Z747 u16 16),(R u48 Z2050 48),(R Z3047 u115 115),Z4579⟩,⟨(R u32 Z1215 32),Z2233,(R Z3262 u128 128),Z6949⟩⟩,⟨⟨⟨Z264,(R (R (R (R Z7664 u21 21) u37 37) u85 85) u101 101),Z264,Z264⟩,(R u32 Z1575 32),(R u112 Z2474 112),Z3713⟩,⟨(R (R Z538 u3 3) u9 9),Z1857,(R Z2838 u115 115),Z4119⟩,⟨(R (R Z906 u17 17) u50 50),Z2110,(R Z3101 u128 128),Z4667⟩,⟨Z1307,(R u112 Z2273 112),Z3339,(R (R Z7013 u37 37) u101 101)⟩⟩,⟨⟨⟨Z304,(R (R Z7747 u37 37) u101 101),Z304,Z304⟩,(R u96 Z1645 96),(R (R Z2649 u50 50) u51 51),Z3794⟩,⟨(R Z616 u80 80),Z1966,(R Z2892 u128 128),Z4220⟩,⟨(R u83 Z1016 83),(R u74 Z2166 74),Z3153,Z5263⟩,⟨(R u83 Z1403 83),Z2331,Z3433,(R (R Z7334 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R Z61 u10 10),(R (R Z7502 u21 21) u85 85),(R Z61 u10 10),(R Z61 u10 10)⟩,(R u25 Z1472 25),(R u112 Z2378 112),Z3555⟩,⟨⟨Z366,(R (R Z7812 u37 37) u101 101),Z366,Z366⟩,(R (R Z1761 u66 66) u114 114),(R (R Z2731 u85 85) u101 101),Z3856⟩,⟨(R (R Z694 u10 10) u16 16),Z2022,(R Z2996 u114 114),Z4448⟩,⟨(R Z1143 u85 85),Z2217,Z3222,(R (R Z6826 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R (R (R Z7652 u21 21) u37 37) u85 85) u101 101),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u96 Z1546 96),(R u112 Z2429 112),Z3647⟩,⟨(R u74 Z504 74),Z1828,(R Z2786 u114 114),Z3983⟩,⟨Z762,(R u112 Z2065 112),Z3052,Z4600⟩,⟨(R u96 Z1235 96),Z2237,Z3320,(R (R Z6977 u21 21) u85 85)⟩⟩,⟨⟨⟨Z277,(R (R Z7674 u21 21) u85 85),Z277,Z277⟩,(R u96 Z1601 96),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3759⟩,⟨(R (R Z560 u67 67) u73 73),Z1864,Z2852,Z4144⟩,⟨(R (R Z931 u81 81) u114 114),(R Z2135 u73 73),Z3108,Z4692⟩,⟨(R u74 Z1349 74),(R u112 Z2280 112),Z3357,(R (R (R (R Z7110 u21 21) u37 37) u85 85) u101 101)⟩⟩,⟨⟨⟨Z320,(R (R Z7772 u37 37) u101 101),Z320,Z320⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2671,Z3800⟩,⟨Z633,Z1970,(R u113 Z2930 113),Z4247⟩,⟨(R u83 Z1021 83),Z2170,Z3158,Z6717⟩,⟨(R u32 Z1418 32),Z2340,Z3445,(R (R Z7341 u21 21) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z7372 u37 37) u101 101),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u96 Z1440 96),(R Z2347 u101 101),Z3455⟩,⟨⟨Z336,(R (R Z7798 u37 37) u101 101),Z336,Z336⟩,(R u113 (R u65 Z1695 65) 113),(R (R Z2676 u114 114) u115 115),Z3821⟩,⟨(R Z644 u9 9),(R Z1975 u101 101),Z2958,Z4299⟩,⟨Z1041,(R u74 Z2178 74),Z3189,Z6729⟩⟩,⟨⟨⟨Z160,(R (R Z7539 u37 37) u101 101),Z160,Z160⟩,Z1508,(R u112 Z2389 112),Z3579⟩,⟨Z386,(R (R Z1789 u3 3) u51 51),Z2750,Z3866⟩,⟨(R u74 Z704 74),(R Z2027 u101 101),(R (R Z3023 u51 51) u57 57),Z4511⟩,⟨(R u83 Z1181 83),Z2226,Z3251,Z6846⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z7657 u21 21) u85 85),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u96 Z1557 96),(R u112 Z2434 112),Z3699⟩,⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z1848,Z2821,Z4023⟩,⟨(R Z772 u80 80),(R u112 Z2074 112),(R Z3077 u64 64),Z4639⟩,⟨(R u96 Z1244 96),Z2242,Z3326,(R (R Z6993 u37 37) u101 101)⟩⟩,⟨⟨⟨Z293,(R (R Z7733 u37 37) u101 101),Z293,Z293⟩,(R u96 Z1606 96),(R u113 Z2518 113),Z3765⟩,⟨(R (R Z588 u10 10) u16 16),Z1869,Z2870,Z4168⟩,⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z2142,(R Z3130 u57 57),Z4715⟩,⟨(R Z1355 u89 89),Z2295,Z3394,(R (R Z7146 u37 37) u101 101)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R (R Z7376 u37 37) u101 101),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,(R u96 Z1450 96),(R u48 Z2359 48),Z3488⟩,⟨⟨Z346,(R (R Z7802 u37 37) u101 101),Z346,Z346⟩,Z1723,(R u49 Z2682 49),Z3830⟩,⟨Z659,(R Z1998 u37 37),(R (R Z2971 u50 50) u57 57),Z4348⟩,⟨Z1134,Z2183,Z3202,(R (R Z6794 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z165 u3 3),(R (R Z7645 u21 21) u85 85),(R Z165 u3 3),(R Z165 u3 3)⟩,(R (R Z1518 u85 85) u89 89),(R u48 Z2403 48),Z3632⟩,⟨(R Z401 u80 80),(R (R Z1814 u67 67) u115 115),Z2774,Z3872⟩,⟨(R Z721 u80 80),(R u48 Z2038 48),Z3035,Z4563⟩,⟨(R Z1198 u85 85),Z2230,(R Z3258 u128 128),(R (R Z6860 u37 37) u101 101)⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),(R (R (R (R Z7661 u21 21) u37 37) u85 85) u101 101),(R (R Z244 u85 85) u101 101),(R (R Z244 u85 85) u101 101)⟩,(R u96 Z1561 96),(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3706⟩,⟨(R (R Z534 u3 3) u9 9),Z1853,(R Z2834 u115 115),Z4043⟩,⟨Z883,(R (R Z2107 u9 9) u57 57),Z3092,Z4652⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R u48 Z2260 48),Z3333,(R (R Z7001 u37 37) u101 101)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z7744 u37 37) u101 101),(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R u32 (R Z1642 u16 16) 32) u64 64),Z2646,Z3773⟩,⟨(R u74 Z595 74),Z1944,(R Z2887 u128 128),Z4184⟩,⟨Z989,(R Z2159 u10 10),Z3145,Z4727⟩,⟨(R Z1385 u19 19),(R Z2319 u37 37),Z3427,(R (R Z7312 u37 37) u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z7445 u37 37) u101 101),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u96 Z1457 96),(R u112 Z2375 112),Z3496⟩,⟨⟨(R Z351 u67 67),(R (R Z7806 u37 37) u101 101),(R Z351 u67 67),(R Z351 u67 67)⟩,(R Z1737 u50 50),(R u113 Z2708 113),Z3852⟩,⟨(R Z669 u73 73),Z2013,Z2991,Z4375⟩,⟨Z1140,Z2204,(R Z3208 u128 128),(R (R (R (R Z6821 u21 21) u37 37) u85 85) u101 101)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R (R Z7649 u21 21) u85 85),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u32 Z1533 32),(R u48 Z2410 48),Z3642⟩,⟨(R u74 Z497 74),Z1821,(R Z2782 u114 114),Z3878⟩,⟨(R Z748 u16 16),(R u112 Z2058 112),(R Z3049 u115 115),Z4583⟩,⟨(R u32 Z1221 32),Z2234,Z3317,(R (R Z6972 u21 21) u85 85)⟩⟩,⟨⟨⟨Z269,(R (R (R (R Z7665 u21 21) u37 37) u85 85) u101 101),Z269,Z269⟩,(R u32 Z1580 32),(R u112 Z2477 112),Z3735⟩,⟨Z548,Z1858,(R Z2839 u115 115),Z4124⟩,⟨(R (R Z907 u17 17) u50 50),(R Z2131 u73 73),(R Z3103 u128 128),Z4668⟩,⟨(R u25 Z1316 25),(R u112 Z2274 112),Z3351,(R (R Z7014 u37 37) u101 101)⟩⟩,⟨⟨⟨Z309,(R (R Z7769 u37 37) u101 101),Z309,Z309⟩,(R u96 Z1648 96),(R (R Z2650 u50 50) u51 51),Z3795⟩,⟨Z618,Z1967,(R u113 Z2921 113),Z4228⟩,⟨(R u83 Z1017 83),Z2167,Z3154,Z5265⟩,⟨(R u83 Z1404 83),Z2333,Z3434,(R (R (R (R Z7335 u21 21) u37 37) u85 85) u101 101)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z7503 u21 21) u85 85),Z141,Z141⟩,(R u25 Z1478 25),(R u112 Z2385 112),Z3557⟩,⟨⟨(R Z379 u16 16),(R (R Z7813 u37 37) u101 101),(R Z379 u16 16),(R Z379 u16 16)⟩,(R (R Z1762 u66 66) u114 114),Z2734,Z3857⟩,⟨(R Z695 u16 16),Z2023,(R Z2997 u114 114),Z4455⟩,⟨(R Z1145 u85 85),Z2218,Z3223,(R (R Z6827 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z192 u67 67),(R (R Z7653 u21 21) u85 85),(R Z192 u67 67),(R Z192 u67 67)⟩,(R u96 Z1547 96),(R u112 Z2430 112),Z3649⟩,⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z1834,Z2787,Z4003⟩,⟨Z763,(R u112 Z2067 112),Z3054,Z4611⟩,⟨(R u96 Z1236 96),Z2238,Z3321,(R (R Z6979 u21 21) u85 85)⟩⟩,⟨⟨⟨Z281,(R (R Z7678 u21 21) u85 85),Z281,Z281⟩,(R u96 Z1602 96),(R u49 Z2500 49),Z3760⟩,⟨(R (R Z562 u67 67) u73 73),Z1865,(R Z2865 u64 64),Z4152⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z2136,Z3120,Z4699⟩,⟨(R u74 Z1350 74),(R u112 Z2281 112),Z3372,(R (R Z7113 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z322 u3 3),(R (R Z7773 u37 37) u101 101),(R Z322 u3 3),(R Z322 u3 3)⟩,Z1659,Z2672,Z3806⟩,⟨Z634,(R Z1971 u101 101),(R u113 Z2933 113),Z4248⟩,⟨(R u83 Z1022 83),(R u74 Z2171 74),Z3163,(R (R Z6719 u21 21) u85 85)⟩,⟨(R u32 Z1419 32),(R Z2342 u101 101),Z3446,(R (R Z7354 u37 37) u101 101)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z7373 u37 37) u101 101),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u96 Z1444 96),Z2348,Z3456⟩,⟨⟨Z340,(R (R Z7799 u37 37) u101 101),Z340,Z340⟩,(R u113 (R u65 Z1701 65) 113),(R (R Z2677 u114 114) u115 115),Z3823⟩,⟨Z647,Z1977,Z2962,Z4303⟩,⟨Z1095,Z2179,Z3190,(R (R Z6740 u37 37) u101 101)⟩⟩,⟨⟨⟨(R Z162 u3 3),(R (R Z7541 u37 37) u101 101),(R Z162 u3 3),(R Z162 u3 3)⟩,(R (R Z1513 u85 85) u89 89),(R u112 Z2390 112),Z3595⟩,⟨Z391,(R (R Z1791 u3 3) u51 51),Z2754,Z3868⟩,⟨Z707,(R Z2029 u101 101),(R (R Z3025 u51 51) u57 57),Z4536⟩,⟨(R u83 Z1191 83),Z2227,Z3252,(R (R Z6848 u37 37) u101 101)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z7658 u21 21) u85 85),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u96 Z1558 96),(R u112 Z2435 112),Z3701⟩,⟨Z512,Z1850,Z2822,Z4028⟩,⟨(R Z773 u80 80),(R u112 Z2076 112),Z3080,Z4643⟩,⟨(R u96 Z1245 96),(R u48 Z2243 48),Z3327,Z6995⟩⟩,⟨⟨⟨(R Z294 u66 66),(R (R Z7741 u37 37) u101 101),(R Z294 u66 66),(R Z294 u66 66)⟩,(R u96 Z1607 96),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z3767⟩,⟨(R (R Z591 u10 10) u16 16),Z1870,Z2878,Z4172⟩,⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z2144,(R Z3131 u57 57),Z4716⟩,⟨Z1360,Z2308,Z3395,(R (R Z7149 u37 37) u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z7395,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u96 Z1451 96),(R u48 Z2360 48),Z3489⟩,⟨⟨(R Z347 u67 67),(R (R Z7803 u37 37) u101 101),(R Z347 u67 67),(R Z347 u67 67)⟩,Z1727,(R u49 Z2686 49),Z3842⟩,⟨Z660,(R Z1999 u37 37),Z2973,Z4359⟩,⟨Z1137,Z2189,(R Z3205 u128 128),Z6796⟩⟩,⟨⟨⟨Z184,(R (R Z7646 u21 21) u85 85),Z184,Z184⟩,Z1519,(R u48 Z2406 48),Z3637⟩,⟨(R Z403 u80 80),(R (R Z1815 u67 67) u115 115),Z2776,Z3874⟩,⟨Z724,(R u48 Z2039 48),Z3044,Z4568⟩,⟨(R u32 Z1209 32),Z2231,(R Z3260 u128 128),(R (R Z6861 u37 37) u101 101)⟩⟩,⟨⟨⟨Z247,(R (R (R (R Z7662 u21 21) u37 37) u85 85) u101 101),Z247,Z247⟩,Z1572,(R u112 Z2472 112),Z3708⟩,⟨(R Z535 u9 9),Z1854,(R Z2835 u115 115),Z4044⟩,⟨Z894,(R (R Z2108 u9 9) u57 57),Z3093,Z4659⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R u48 Z2261 48),Z3335,(R (R Z7009 u37 37) u101 101)⟩⟩,⟨⟨⟨(R Z299 u66 66),(R (R Z7745 u37 37) u101 101),(R Z299 u66 66),(R Z299 u66 66)⟩,(R u96 Z1643 96),Z2647,Z3774⟩,⟨(R u74 Z605 74),Z1962,(R Z2890 u128 128),Z4207⟩,⟨Z1002,(R Z2162 u10 10),Z3147,Z4732⟩,⟨(R u83 Z1394 83),Z2327,Z3428,Z7318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z7453 u37 37) u101 101),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u96 Z1458 96),(R u112 Z2376 112),Z3542⟩,⟨⟨(R Z352 u67 67),(R (R Z7807 u37 37) u101 101),(R Z352 u67 67),(R Z352 u67 67)⟩,Z1749,(R u113 Z2712 113),Z3854⟩,⟨(R Z670 u73 73),Z2020,(R Z2993 u114 114),Z4411⟩,⟨Z1141,Z2205,(R Z3210 u128 128),(R (R Z6823 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R Z7650 u21 21) u85 85),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u32 Z1534 32),(R u48 Z2411 48),Z3644⟩,⟨(R u74 Z498 74),Z1822,(R Z2783 u114 114),Z3881⟩,⟨(R Z749 u16 16),(R u112 Z2061 112),(R Z3050 u115 115),Z4584⟩,⟨(R u96 Z1229 96),Z2235,Z3318,(R (R Z6973 u21 21) u85 85)⟩⟩,⟨⟨⟨Z270,(R (R (R (R Z7666 u21 21) u37 37) u85 85) u101 101),Z270,Z270⟩,(R u96 Z1599 96),(R u112 Z2478 112),Z3738⟩,⟨Z557,Z1860,Z2840,Z4132⟩,⟨(R (R Z908 u17 17) u50 50),(R Z2133 u73 73),(R Z3104 u128 128),Z4671⟩,⟨(R u74 Z1347 74),(R u112 Z2275 112),Z3352,(R (R Z7015 u37 37) u101 101)⟩⟩,⟨⟨⟨Z310,(R (R Z7770 u37 37) u101 101),Z310,Z310⟩,(R u96 Z1649 96),(R (R Z2651 u50 50) u51 51),Z3797⟩,⟨Z621,Z1968,(R u113 Z2924 113),Z4232⟩,⟨(R u83 Z1018 83),Z2168,Z3155,Z5537⟩,⟨(R u83 Z1406 83),Z2334,Z3437,(R (R Z7339 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨Z156,(R (R (R (R Z7504 u21 21) u37 37) u85 85) u101 101),Z156,Z156⟩,(R u25 Z1485 25),(R u112 Z2386 112),Z3559⟩,⟨⟨Z380,(R (R Z7815 u37 37) u101 101),Z380,Z380⟩,(R (R Z1763 u66 66) u114 114),Z2742,Z3861⟩,⟨(R (R Z697 u10 10) u16 16),(R Z2024 u101 101),(R Z2998 u114 114),Z4463⟩,⟨Z1148,Z2219,Z3248,(R (R Z6840 u37 37) u101 101)⟩⟩,⟨⟨⟨Z194,(R (R Z7654 u21 21) u85 85),Z194,Z194⟩,(R u96 Z1548 96),(R u112 Z2431 112),Z3651⟩,⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z1845,Z2797,Z4011⟩,⟨Z764,(R u112 Z2070 112),Z3060,Z4615⟩,⟨(R u96 Z1238 96),Z2239,Z3322,(R (R Z6980 u21 21) u85 85)⟩⟩,⟨⟨⟨Z282,(R (R Z7682 u21 21) u85 85),Z282,Z282⟩,(R u96 Z1603 96),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z3761⟩,⟨(R (R Z564 u67 67) u73 73),Z1866,(R Z2866 u64 64),Z4156⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z2138,Z3121,Z4703⟩,⟨Z1351,(R u112 Z2285 112),Z3375,(R (R Z7129 u37 37) u101 101)⟩⟩,⟨⟨⟨(R Z326 u3 3),(R (R Z7774 u37 37) u101 101),(R Z326 u3 3),(R Z326 u3 3)⟩,(R u49 (R u1 Z1669 1) 49),Z2673,Z3808⟩,⟨Z638,(R Z1972 u101 101),(R u113 Z2936 113),Z4275⟩,⟨(R u83 Z1023 83),(R u74 Z2172 74),(R Z3179 u64 64),Z6721⟩,⟨(R u32 Z1420 32),(R Z2343 u101 101),Z3447,(R (R Z7362 u37 37) u101 101)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),(R (R Z7374 u37 37) u101 101),(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17)⟩,(R u96 Z1445 96),(R u48 Z2349 48),Z3460⟩,⟨⟨Z341,(R (R Z7800 u37 37) u101 101),Z341,Z341⟩,(R u113 (R u65 Z1705 65) 113),(R (R Z2678 u114 114) u115 115),Z3826⟩,⟨Z648,Z1984,(R (R Z2968 u50 50) u57 57),Z4307⟩,⟨Z1114,(R u74 Z2180 74),Z3191,(R (R Z6767 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z163 u3 3),(R (R Z7643 u21 21) u85 85),(R Z163 u3 3),(R Z163 u3 3)⟩,(R (R Z1514 u85 85) u89 89),Z2401,Z3613⟩,⟨Z392,Z1796,(R Z2757 u50 50),Z3869⟩,⟨(R u74 Z714 74),Z2030,Z3031,Z4547⟩,⟨(R u83 Z1192 83),Z2228,Z3253,(R (R Z6856 u37 37) u101 101)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z7659 u21 21) u85 85),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u96 Z1559 96),(R u112 Z2436 112),Z3703⟩,⟨Z519,Z1851,Z2823,Z4035⟩,⟨(R Z774 u80 80),Z2083,Z3081,Z4644⟩,⟨(R u96 Z1247 96),(R u48 Z2247 48),Z3328,Z6998⟩⟩,⟨⟨⟨(R Z295 u66 66),(R (R Z7742 u37 37) u101 101),(R Z295 u66 66),(R Z295 u66 66)⟩,(R u96 Z1608 96),Z2628,Z3769⟩,⟨(R u74 Z593 74),Z1924,Z2879,Z4175⟩,⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z2157,Z3132,Z4719⟩,⟨(R u25 Z1363 25),Z2314,Z3422,(R (R Z7150 u37 37) u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z7424 u21 21) u85 85),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u96 Z1452 96),(R u48 Z2361 48),Z3493⟩,⟨⟨(R Z348 u67 67),(R (R Z7804 u37 37) u101 101),(R Z348 u67 67),(R Z348 u67 67)⟩,(R Z1735 u50 50),(R u49 Z2692 49),Z3847⟩,⟨(R Z665 u73 73),Z2009,Z2976,Z4363⟩,⟨Z1138,Z2191,(R Z3206 u128 128),(R (R Z6819 u21 21) u85 85)⟩⟩,⟨⟨⟨Z186,(R (R Z7647 u21 21) u85 85),Z186,Z186⟩,(R u32 Z1520 32),(R u48 Z2408 48),Z3639⟩,⟨(R Z404 u80 80),(R (R Z1817 u67 67) u115 115),Z2780,Z3875⟩,⟨Z735,(R u48 Z2041 48),(R Z3046 u115 115),Z4575⟩,⟨(R u32 Z1210 32),Z2232,(R Z3261 u128 128),(R (R Z6947 u21 21) u85 85)⟩⟩,⟨⟨⟨Z261,(R (R (R (R Z7663 u21 21) u37 37) u85 85) u101 101),Z261,Z261⟩,(R u32 Z1573 32),(R u112 Z2473 112),Z3710⟩,⟨(R (R Z536 u3 3) u9 9),Z1856,(R Z2836 u115 115),Z4047⟩,⟨(R (R Z905 u17 17) u50 50),(R (R Z2109 u9 9) u57 57),(R Z3099 u128 128),Z4663⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R u112 Z2269 112),Z3337,(R (R Z7012 u37 37) u101 101)⟩⟩,⟨⟨⟨Z300,(R (R Z7746 u37 37) u101 101),Z300,Z300⟩,(R u96 Z1644 96),Z2648,Z3793⟩,⟨(R u74 Z606 74),Z1963,(R Z2891 u128 128),Z4216⟩,⟨Z1005,Z2164,Z3152,Z4748⟩,⟨(R u83 Z1395 83),Z2328,Z3430,(R (R Z7333 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z7462 u37 37) u101 101),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1466,(R u112 Z2377 112),Z3553⟩,⟨⟨Z354,(R (R Z7809 u37 37) u101 101),Z354,Z354⟩,(R Z1759 u114 114),(R u113 Z2718 113),Z3855⟩,⟨Z671,Z2021,(R Z2994 u114 114),Z4415⟩,⟨(R Z1142 u85 85),Z2209,Z3211,(R (R Z6825 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z7651 u21 21) u85 85),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u32 Z1535 32),(R u112 Z2428 112),Z3645⟩,⟨(R u74 Z501 74),Z1825,(R Z2785 u114 114),Z3975⟩,⟨Z761,(R u112 Z2064 112),(R Z3051 u115 115),Z4587⟩,⟨(R u96 Z1232 96),Z2236,Z3319,(R (R (R (R Z6974 u21 21) u37 37) u85 85) u101 101)⟩⟩,⟨⟨⟨Z272,(R (R Z7673 u21 21) u85 85),Z272,Z272⟩,(R u96 Z1600 96),(R u112 Z2481 112),Z3756⟩,⟨(R (R Z559 u67 67) u73 73),Z1863,Z2841,Z4136⟩,⟨Z920,(R Z2134 u73 73),Z3105,Z4688⟩,⟨Z1348,(R u112 Z2279 112),Z3355,(R (R Z7087 u37 37) u101 101)⟩⟩,⟨⟨⟨Z315,(R (R Z7771 u37 37) u101 101),Z315,Z315⟩,(R u96 Z1652 96),(R (R Z2652 u50 50) u51 51),Z3799⟩,⟨Z632,Z1969,(R u113 Z2927 113),Z4243⟩,⟨(R u83 Z1019 83),(R u74 Z2169 74),Z3156,Z5595⟩,⟨(R Z1409 u89 89),Z2337,Z3443,(R (R Z7340 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨Z158,Z7522,Z158,Z158⟩,(R Z1490 u21 21),(R u112 Z2387 112),Z3560⟩,⟨⟨Z382,(R (R Z7816 u37 37) u101 101),Z382,Z382⟩,Z1765,Z2743,Z3863⟩,⟨(R u74 Z702 74),(R Z2025 u101 101),Z2999,Z4483⟩,⟨(R (R Z1174 u19 19) u21 21),Z2223,Z3249,Z6842⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z7655 u21 21) u85 85),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u96 Z1549 96),(R u112 Z2432 112),Z3684⟩,⟨(R u74 (R Z508 u73 73) 74),Z1846,Z2807,Z4015⟩,⟨Z765,(R u112 Z2071 112),Z3066,Z4616⟩,⟨(R u96 Z1241 96),Z2240,Z3323,(R (R Z6981 u21 21) u85 85)⟩⟩,⟨⟨⟨Z288,(R (R Z7685 u21 21) u85 85),Z288,Z288⟩,(R u96 Z1604 96),(R u113 Z2515 113),Z3762⟩,⟨Z565,Z1867,Z2867,Z4160⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z2139,Z3125,Z4707⟩,⟨(R u74 Z1352 74),(R u112 Z2286 112),Z3384,(R (R Z7137 u37 37) u101 101)⟩⟩,⟨⟨⟨Z329,(R (R Z7775 u37 37) u101 101),Z329,Z329⟩,(R u49 (R u1 Z1675 1) 49),Z2674,Z3810⟩,⟨(R Z640 u9 9),(R Z1973 u101 101),(R Z2942 u89 89),Z4276⟩,⟨(R u83 Z1024 83),Z2176,(R Z3181 u64 64),Z6725⟩,⟨(R u32 Z1425 32),(R Z2345 u101 101),Z3451,(R (R Z7370 u37 37) u101 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18864 ok18864)
