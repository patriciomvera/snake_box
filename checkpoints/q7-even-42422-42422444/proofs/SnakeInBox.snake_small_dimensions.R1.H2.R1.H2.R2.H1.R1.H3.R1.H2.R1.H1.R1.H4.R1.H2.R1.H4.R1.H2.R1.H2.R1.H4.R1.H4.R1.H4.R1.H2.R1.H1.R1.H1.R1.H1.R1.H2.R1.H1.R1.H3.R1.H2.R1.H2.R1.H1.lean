import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s27731 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3350935) (lf 286731) (lf 286731)) (node (lf 99517413531813) (lf 6346436649659320827928) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466157489772093634) (lf 7822320301741961707564) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1990885) (lf 141303620632692) (lf 1990885) (lf 1990885))) (node (node (lf 9887652997286160605194) (lf 3309941) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 12684992653) (lf 981868290106933272) (lf 12684992653) (lf 12684992653)) (node (lf 5436465169) (lf 7379535399074901999670) (lf 5436465169) (lf 5436465169)) (node (lf 1974481) (lf 82472901722126) (lf 1974481) (lf 1974481))) (node (node (lf 46732801155093) (lf 878300893853155356) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802505322663) (lf 918820094346887196) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415303) (lf 725164211797442572) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641238745) (lf 1126015363751493652) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 120409073868947) (lf 7600743184681767469072) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819325111) (lf 7600842277067709333544) (lf 12819325111) (lf 12819325111)) (node (lf 6241869853) (lf 1125988427595989014) (lf 6241869853) (lf 6241869853)) (node (lf 3326221) (lf 9224254832549881741348) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9597689991) (lf 3260743) (lf 9597689991) (lf 9597689991)) (node (lf 127005875298439) (lf 7600833261072361553944) (lf 127005875298439) (lf 127005875298439)) (node (lf 128107668906183) (lf 7379508373079091216430) (lf 128107668906183) (lf 128107668906183)) (node (lf 1908967) (lf 1044925282630533128) (lf 1908967) (lf 1908967))) (node (node (lf 1171471) (lf 3441021) (lf 1171471) (lf 1171471)) (node (lf 1433767) (lf 6862945485923151052828) (lf 1433767) (lf 1433767)) (node (lf 50033618231379) (lf 7896107285733515526202) (lf 50033618231379) (lf 50033618231379)) (node (lf 1675407239156768852) (lf 115458251046926) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 118207768879251) (lf 878301994170105896) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416639157) (lf 8043537107742221467678) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061472918) (lf 725162012908371982) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139105067229371) (lf 107762206408726) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 103914386186381) (lf 7895918111459421437968) (lf 103914386186381) (lf 103914386186381)) (node (lf 1056825) (lf 7896026211044618059816) (lf 1056825) (lf 1056825)) (node (lf 16980353181) (lf 945846092506480676) (lf 16980353181) (lf 16980353181)) (node (lf 3211543) (lf 7748515307749944885286) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1188989886728896521) (lf 3162451) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 128104447402149) (lf 7379508360984463310872) (lf 128104447402149) (lf 128104447402149)) (node (lf 6107553803) (lf 6863008549512073887796) (lf 6107553803) (lf 6107553803)) (node (lf 136904835670185) (lf 9395404812) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 96217938911367) (lf 878288798419763216) (lf 96217938911367) (lf 96217938911367)) (node (lf 11879702697) (lf 6641611578635998052380) (lf 11879702697) (lf 11879702697)) (node (lf 64327135158341) (lf 927851482857455688) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298276040563618382004) (lf 1107967979624251412) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 31337759301641) (lf 954870335466537012) (lf 31337759301641) (lf 31337759301641)) (node (lf 12819325083) (lf 6863008537417445982238) (lf 12819325083) (lf 12819325083)) (node (lf 16711885001) (lf 88520752545812) (lf 16711885001) (lf 16711885001)) (node (lf 16980549853) (lf 91269800181786) (lf 16980549853) (lf 16980549853))) (node (node (lf 86441664234464075638292494) (lf 7822320286348798918672) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 2105521) (lf 7896161319033439420456) (lf 2105521) (lf 2105521)) (node (lf 14967038111) (lf 1900705) (lf 14967038111) (lf 14967038111)) (node (lf 3440925) (lf 9076897053841562697766) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7379454317793767399558) (lf 3539297) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12550791341) (lf 8043618169236979400728) (lf 12550791341) (lf 12550791341)) (node (lf 14832738445) (lf 8043681235024925491252) (lf 14832738445) (lf 14832738445)) (node (lf 138554573095084) (lf 9002758782482003574796) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 97316511015049) (lf 702645107102547992) (lf 97316511015049) (lf 97316511015049)) (node (lf 11363464596172608667668) (lf 7527091322972686172188) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 9003002018649834406084) (lf 88519813005320) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1117028513516142806) (lf 891803990382395412) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 50029859676187) (lf 963886881576763476) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107357) (lf 8043744273325080887326) (lf 12685107357) (lf 12685107357)) (node (lf 121510733439131) (lf 17248878612) (lf 121510733439131) (lf 121510733439131)) (node (lf 3219847) (lf 7305658340891777351716) (lf 3219847) (lf 3219847))) (node (node (lf 270367) (lf 7822122132363240767512) (lf 270367) (lf 270367)) (node (lf 8412670172896167502018) (lf 7600869300864496861228) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1827033) (lf 1126007669787672644) (lf 1827033) (lf 1827033)) (node (lf 3309863) (lf 135254024044626) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597573) (lf 3473729) (lf 1597573) (lf 1597573)) (node (lf 810742502202318980) (lf 7379454317788934766616) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8486466157489704943750) (lf 7600977387255553949740) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990851) (lf 630578715964833800) (lf 1990851) (lf 1990851))) (node (node (lf 95117487743109) (lf 3408249) (lf 95117487743109) (lf 95117487743109)) (node (lf 12684992677) (lf 6862900449926877265948) (lf 12684992677) (lf 12684992677)) (node (lf 7583965201) (lf 7822320307239519846454) (lf 7583965201) (lf 7583965201)) (node (lf 16175145137) (lf 84671925010446) (lf 16175145137) (lf 16175145137))) (node (node (lf 1243039680132481045) (lf 981891931620196380) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 1107989974287311014) (lf 954848891365916700) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 122609976631447) (lf 10805673996) (lf 122609976631447) (lf 122609976631447)) (node (lf 9445854497302812360888) (lf 84672461881366) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 981886983818403986) (lf 5829873768000938803216) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12819292319) (lf 6715425583125804515368) (lf 12819292319) (lf 12819292319)) (node (lf 8389369933) (lf 882794047985975322) (lf 8389369933) (lf 8389369933)) (node (lf 3326223) (lf 1044950573277397028) (lf 3326223) (lf 3326223)))) (node (node (node (lf 10134610055) (lf 3457353) (lf 10134610055) (lf 10134610055)) (node (lf 1035927981128999046) (lf 774702707247513624) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 128106595131529) (lf 810743598894448686) (lf 128106595131529) (lf 128106595131529)) (node (lf 2023655) (lf 108860778528776) (lf 2023655) (lf 2023655))) (node (node (lf 43433863553039) (lf 3359103) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015105872015) (lf 7895963154052764991516) (lf 105015105872015) (lf 105015105872015)) (node (lf 185823505596499) (lf 918836587021303866) (lf 185823505596499) (lf 185823505596499)) (node (lf 136905641320629) (lf 137448483930126) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 100615985488019) (lf 981891932425502760) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416622761) (lf 7600833264370896437278) (lf 12416622761) (lf 12416622761)) (node (lf 5973401625) (lf 747686058359308302) (lf 5973401625) (lf 5973401625)) (node (lf 138555311210682) (lf 134150485868566) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 990895282853224602) (lf 7379472327789397770256) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1564861) (lf 7600959370658021179432) (lf 1564861) (lf 1564861)) (node (lf 8523604059) (lf 1098968476816801825) (lf 8523604059) (lf 8523604059)) (node (lf 3408153) (lf 7748524314949199642662) (lf 3408153) (lf 3408153)))) (node (node (node (lf 110511187370119) (lf 3293523) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104447402121) (lf 7896017195049270280216) (lf 128104447402121) (lf 128104447402121)) (node (lf 1486246156383649802) (lf 7896026217641687826484) (lf 1486246156383649802) (lf 1486246156383649802)) (node (lf 9150634525732254580904) (lf 82472767504396) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 927837190414786694) (lf 819734300642795536) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11879686289) (lf 8043564128240474112028) (lf 11879686289) (lf 11879686289)) (node (lf 51132995510293) (lf 8043735291414593568844) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023543) (lf 891797393312530452) (lf 2023543) (lf 2023543))) (node (node (lf 84628054252200188107194376) (lf 107214464335924) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4094124085) (lf 7600896314765679738910) (lf 4094124085) (lf 4094124085)) (node (lf 67626206978131) (lf 91270269943828) (lf 67626206978131) (lf 67626206978131)) (node (lf 14093889002893577273406) (lf 9224119719063502241818) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 87421577519247) (lf 9298059812248247402512) (lf 87421577519247) (lf 87421577519247)) (node (lf 1630403) (lf 963862687690440744) (lf 1630403) (lf 1630403)) (node (lf 778321) (lf 16510099574) (lf 778321) (lf 778321)) (node (lf 3408159) (lf 115461874925636) (lf 3408159) (lf 3408159)))) (node (node (node (lf 106507) (lf 3260771) (lf 106507) (lf 106507)) (node (lf 1523884) (lf 7896107267041817853976) (lf 1523884) (lf 1523884)) (node (lf 5302181903) (lf 7896125296833490157620) (lf 5302181903) (lf 5302181903)) (node (lf 16175128783) (lf 108861046964236) (lf 16175128783) (lf 16175128783))) (node (node (lf 114910844559497) (lf 783709901133471768) (lf 114910844559497) (lf 114910844559497)) (node (lf 1098981675520925860) (lf 7527109337371195686940) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1098999269653364932) (lf 9127075848) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1117028512710705334) (lf 1125991174495322132) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 50029859659787) (lf 116561319805012) (lf 50029859659787) (lf 50029859659787)) (node (lf 16980091061) (lf 981871588641816606) (lf 16980091061) (lf 16980091061)) (node (lf 138003676356763) (lf 725164212468531222) (lf 138003676356763) (lf 138003676356763)) (node (lf 3293443) (lf 9224119724561060380708) (lf 3293443) (lf 3293443))) (node (node (lf 1319071) (lf 6198817661073102192664) (lf 1319071) (lf 1319071)) (node (lf 8412670172895966150788) (lf 7379517379178834346028) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1810649) (lf 127556637696070) (lf 1810649) (lf 1810649)) (node (lf 3522857) (lf 16779116666) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 106662426886276) (lf 3178821) (lf 106662426886276) (lf 106662426886276)) (node (lf 1026919682631049348) (lf 7895963151853741735960) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12101460473106039095304) (lf 918828890439909420) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 15638241477) (lf 693629111150739464) (lf 15638241477) (lf 15638241477))) (node (node (lf 95118293049477) (lf 3506553) (lf 95118293049477) (lf 95118293049477)) (node (lf 1360121175547961358) (lf 7895918118056491204636) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 14027448465) (lf 7822338321638029361206) (lf 14027448465) (lf 14027448465)) (node (lf 16846348531) (lf 91268994875406) (lf 16846348531) (lf 16846348531))) (node (node (lf 47830836387863) (lf 918841536971112478) (lf 47830836387863) (lf 47830836387863)) (node (lf 1107989974220062870) (lf 9150566931048665137180) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 135804653068487) (lf 891801246301208588) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056315) (lf 9076536757075279380502) (lf 2056315) (lf 2056315))) (node (node (lf 51129237069845) (lf 6198817656675055681552) (lf 51129237069845) (lf 51129237069845)) (node (lf 516153) (lf 7822230227550390878248) (lf 516153) (lf 516153)) (node (lf 14832853197) (lf 11006148641) (lf 14832853197) (lf 14832853197)) (node (lf 3457297) (lf 9224471005331995918372) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355901063) (lf 3244363) (lf 13355901063) (lf 13355901063)) (node (lf 22542605918217) (lf 7379481339386699038744) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443753096) (lf 7600959373956556062766) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577781927) (lf 135249057988616) (lf 16577781927) (lf 16577781927))) (node (node (lf 43433863667727) (lf 3473791) (lf 43433863667727) (lf 43433863667727)) (node (lf 3288719405) (lf 6862963500321660567580) (lf 3288719405) (lf 3288719405)) (node (lf 8929206034056162730178) (lf 954865384040333370) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104933028053) (lf 9076689875064563744782) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 6715326495144419672198) (lf 927836086473162787) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16711622825) (lf 8043564129339985739806) (lf 16711622825) (lf 16711622825)) (node (lf 8120901657) (lf 882794047180668942) (lf 8120901657) (lf 8120901657)) (node (lf 14020102025499227619420) (lf 9076689879462610255894) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 17044242358287) (lf 7379508356586416799760) (lf 17044242358287) (lf 17044242358287)) (node (lf 2105535) (lf 900812292907139112) (lf 2105535) (lf 2105535)) (node (lf 6376054815) (lf 127554489204769) (lf 6376054815) (lf 6376054815)) (node (lf 3522841) (lf 9224263840848648126502) (lf 3522841) (lf 3522841)))) (node (node (node (lf 92919001391241) (lf 3424599) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104984289417) (lf 7379517368183718068248) (lf 128104984289417) (lf 128104984289417)) (node (lf 5436448781) (lf 7822257255745224917044) (lf 5436448781) (lf 5436448781)) (node (lf 16980517093) (lf 90169349013516) (lf 16980517093) (lf 16980517093))) (node (node (lf 9346855575561) (lf 918841536031588368) (lf 9346855575561) (lf 9346855575561)) (node (lf 16174686353) (lf 7527082315773431414812) (lf 16174686353) (lf 16174686353)) (node (lf 102762974726248130400518164) (lf 981896877409255500) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69826975031351) (lf 11006148628) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 828750302635278472) (lf 954873085252239432) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4094074925) (lf 8855274911780210950174) (lf 4094074925) (lf 4094074925)) (node (lf 67626206978075) (lf 107762944606228) (lf 67626206978075) (lf 67626206978075)) (node (lf 1056889) (lf 15570518042) (lf 1056889) (lf 1056889))) (node (node (lf 105014031999119) (lf 6198808653873847435288) (lf 105014031999119) (lf 105014031999119)) (node (lf 1459212463857270853) (lf 7527055302971760164908) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 761889) (lf 945863679390810145) (lf 761889) (lf 761889)) (node (lf 3178789) (lf 137452107808836) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1155085) (lf 3375473) (lf 1155085) (lf 1155085)) (node (lf 1351112876781576204) (lf 918817895323631640) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 14027448463) (lf 7896134304032744914996) (lf 14027448463) (lf 14027448463)) (node (lf 16108011694) (lf 135249326424076) (lf 16108011694) (lf 16108011694))) (node (node (lf 7674638256168252850312) (lf 954870333587488792) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1098981675520925860) (lf 9150422815860589019164) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 65426915254343) (lf 945844441561317384) (lf 65426915254343) (lf 65426915254343)) (node (lf 13872528070710259286072) (lf 1900564) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 10404368998033204142090) (lf 1135026965952036954) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1564735) (lf 7527046293573482151976) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029675162) (lf 17248206870) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3449251) (lf 15570599972) (lf 3449251) (lf 3449251))) (node (node (lf 303139) (lf 7379409281792660979736) (lf 303139) (lf 303139)) (node (lf 1468220762757857351) (lf 8043600165833586163756) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1777873) (lf 127557442355233) (lf 1777873) (lf 1777873)) (node (lf 3506477) (lf 1044943978355015748) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 11074117765) (lf 3293509) (lf 11074117765) (lf 11074117765)) (node (lf 1324087979945549858) (lf 6715389545532692463640) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 128106595147973) (lf 954857687458938924) (lf 128106595147973) (lf 128106595147973)) (node (lf 1876133) (lf 1125974681820758024) (lf 1876133) (lf 1876133))) (node (node (lf 918820095555379332) (lf 3244411) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1450159) (lf 9297870667660967264284) (lf 1450159) (lf 1450159)) (node (lf 16174948553) (lf 954863185017077814) (lf 16174948553) (lf 16174948553)) (node (lf 68727597867093) (lf 9076545759876487626766) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1252047977422454807) (lf 981891931754414110) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 3825639465) (lf 6862945487022662680606) (lf 3825639465) (lf 3825639465)) (node (lf 9076798002144061571270) (lf 1098966829160628236) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69827243630651) (lf 7748380190965030502422) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 85837127537679366701088780) (lf 7379409277394614468624) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 499761) (lf 6863008542915004121128) (lf 499761) (lf 499761)) (node (lf 16980353237) (lf 882795697723179044) (lf 16980353237) (lf 16980353237)) (node (lf 3195157) (lf 15570616358) (lf 3195157) (lf 3195157)))) (node (node (node (lf 40133852274697) (lf 3391821) (lf 40133852274697) (lf 40133852274697)) (node (lf 10920724719606218129416) (lf 8043564126041450856472) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 7181393997) (lf 7822347324439237607470) (lf 7181393997) (lf 7181393997)) (node (lf 128108474212521) (lf 1108013060809736200) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 96216999387271) (lf 684626310546522128) (lf 96216999387271) (lf 96216999387271)) (node (lf 3288702993) (lf 7895981168451274506268) (lf 3288702993) (lf 3288702993)) (node (lf 8929206034056095482002) (lf 9298140900131284402234) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104664330421) (lf 1108013061212389390) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7896026205551489900678) (lf 981891932828155950) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11585104751533025091610) (lf 7527082316872943042590) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564384921) (lf 945833995731091470) (lf 14564384921) (lf 14564384921)) (node (lf 14020102025498824769596) (lf 90170288537626) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 52228882915343) (lf 7896044212248988041232) (lf 52228882915343) (lf 52228882915343)) (node (lf 1515697) (lf 8043699242826365239336) (lf 1515697) (lf 1515697)) (node (lf 14967070935) (lf 13288874054) (lf 14967070935) (lf 14967070935)) (node (lf 3293467) (lf 9224317884044176670758) (lf 3293467) (lf 3293467)))) (node (node (node (lf 6198790635083801870468) (lf 3440993) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560081976655523119240) (lf 7896026202248525037592) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14027432077) (lf 7527172400960118521908) (lf 14027432077) (lf 14027432077)) (node (lf 16174915757) (lf 91268860657676) (lf 16174915757) (lf 16174915757))) (node (node (lf 82209907429036952849072140) (lf 963849490866135056) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 64325255864357) (lf 8043591149838238384156) (lf 64325255864357) (lf 64325255864357)) (node (lf 134705007206611) (lf 134151224172660) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905775538359) (lf 1098968476816801812) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 972878685320454280) (lf 954875284275494988) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8389107757) (lf 8043681222930297585694) (lf 8389107757) (lf 8389107757)) (node (lf 6107586587) (lf 115459526115348) (lf 6107586587) (lf 6107586587)) (node (lf 2105585) (lf 7748524308352129875994) (lf 2105585) (lf 2105585))) (node (node (lf 8191210140627843104918) (lf 6862891440528599253016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747322053) (lf 6715425585324827770924) (lf 117111747322053) (lf 117111747322053)) (node (lf 1056849) (lf 127556503216196) (lf 1056849) (lf 1056849)) (node (lf 3326245) (lf 135253218738246) (lf 3326245) (lf 3326245)))) (node (node (node (lf 24740957921293) (lf 3506545) (lf 24740957921293) (lf 24740957921293)) (node (lf 1450157) (lf 954846692342661144) (lf 1450157) (lf 1450157)) (node (lf 14966972559) (lf 954862085505450036) (lf 14966972559) (lf 14966972559)) (node (lf 1974385) (lf 9529622542) (lf 1974385) (lf 1974385))) (node (node (lf 14161240211) (lf 711654505380560924) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 8043681221830785957916) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426780905495) (lf 1098966828892192776) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775554745) (lf 945863679390810132) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 120407194837147) (lf 6346364587667236257808) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228309039) (lf 774711503340535848) (lf 4228309039) (lf 4228309039)) (node (lf 1810525) (lf 945838393777602582) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 7305793448880598712356) (lf 3178761) (lf 3178761))) (node (node (lf 10773132750418941878306) (lf 8855148807692109463576) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 118211393167559) (lf 8043618180232095678508) (lf 118211393167559) (lf 118211393167559)) (node (lf 9445732885817342951584) (lf 1108000967859552338) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3359031) (lf 9224471024023693590598) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 17314365450) (lf 3375425) (lf 17314365450) (lf 17314365450)) (node (lf 99517145063557) (lf 6420223625954293252120) (lf 99517145063557) (lf 99517145063557)) (node (lf 7896134315035445444742) (lf 7896107278036934131756) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1876163) (lf 137454524047482) (lf 1876163) (lf 1876163))) (node (node (lf 9887797112474236461066) (lf 3211639) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1548461) (lf 6198817663272125448220) (lf 1548461) (lf 1548461)) (node (lf 5436448841) (lf 7527109351664846848054) (lf 5436448841) (lf 5436448841)) (node (lf 1974449) (lf 7305586271203111387150) (lf 1974449) (lf 1974449))) (node (node (lf 46732801187861) (lf 878304192388087836) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505322647) (lf 8043708243428550230044) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311441649815) (lf 738678858970333196) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641238713) (lf 135255500439572) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 837756402579759250) (lf 7822104113566684741648) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819325103) (lf 7822203205952626606120) (lf 12819325103) (lf 12819325103)) (node (lf 6241820749) (lf 738678859909857306) (lf 6241820749) (lf 6241820749)) (node (lf 3162383) (lf 1044943976207532068) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10134560903) (lf 3293511) (lf 10134560903) (lf 10134560903)) (node (lf 819750800968704134) (lf 7822194189957278826520) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 119310502125705) (lf 7527082325669036064814) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577798375) (lf 9224110701968642834440) (lf 16577798375) (lf 16577798375))) (node (node (lf 17043571204107) (lf 3473789) (lf 17043571204107) (lf 17043571204107)) (node (lf 12819226767) (lf 7379454319987958022172) (lf 12819226767) (lf 12819226767)) (node (lf 1522266157846528083) (lf 8043681238323460374586) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1675405039931916340) (lf 15570419726) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 100615985504407) (lf 900827139132686376) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416639145) (lf 6420241643651337650206) (lf 12416639145) (lf 12416639145)) (node (lf 9076798001593970114710) (lf 725164211931660302) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067032763) (lf 108861718052886) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 121506572230797) (lf 8043492064049366286352) (lf 121506572230797) (lf 121506572230797)) (node (lf 401441) (lf 819747499614322728) (lf 401441) (lf 401441)) (node (lf 9298154428528259072156) (lf 127554354970657) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3277079) (lf 1044942876830105638) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1188989886728962057) (lf 3195219) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 97318121824393) (lf 7527082313574408159256) (lf 97318121824393) (lf 97318121824393)) (node (lf 7181295627) (lf 7379517383576880857140) (lf 7181295627) (lf 7181295627)) (node (lf 9150666052579048063176) (lf 882782497342128140) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 113811198828687) (lf 756683904920084496) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879702673) (lf 6862972507520915324956) (lf 11879702673) (lf 11879702673)) (node (lf 46734814781461) (lf 7896161336625625464904) (lf 46734814781461) (lf 46734814781461)) (node (lf 9150688575524852891828) (lf 738675003700232212) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 84626873552489231146975240) (lf 981891933230809140) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16845889723) (lf 8043600158137004769310) (lf 16845889723) (lf 16845889723)) (node (lf 14564270233) (lf 88521021014036) (lf 14564270233) (lf 14564270233)) (node (lf 16980549821) (lf 7231871359099246788634) (lf 16980549821) (lf 16980549821))) (node (node (lf 86441664369572614550798358) (lf 7896107262643771342864) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2105505) (lf 8043735271623384268840) (lf 2105505) (lf 2105505)) (node (lf 14966972575) (lf 2105576) (lf 14966972575) (lf 14966972575)) (node (lf 3473693) (lf 9224471006431507546150) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7379454317793767399556) (lf 3162467) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12483674284) (lf 7527172385566955733016) (lf 12483674284) (lf 12483674284)) (node (lf 990906280989720716) (lf 900818889976905780) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 131956697825452) (lf 9076545758776975998988) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 114908697059465) (lf 878287699444989976) (lf 114908697059465) (lf 114908697059465)) (node (lf 93091568025198314593222676) (lf 7822239228152575868956) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 990910679573217476) (lf 725162012505718792) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1117028513516142774) (lf 945847186716147732) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 50029725442059) (lf 981901280086278228) (lf 50029725442059) (lf 50029725442059)) (node (lf 16980091067) (lf 8855419026968287068190) (lf 16980091067) (lf 16980091067)) (node (lf 138003542139035) (lf 134148203487252) (lf 138003542139035) (lf 138003542139035)) (node (lf 3227907) (lf 7748380198661611896868) (lf 3227907) (lf 3227907))) (node (node (lf 270365) (lf 7895909108658213191704) (lf 270365) (lf 270365)) (node (lf 7822338331541218279556) (lf 7822230229749414133804) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1827025) (lf 945864778902454305) (lf 1827025) (lf 1827025)) (node (lf 3326247) (lf 137453047332946) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204359) (lf 3506497) (lf 1204359) (lf 1204359)) (node (lf 1026919682631073957) (lf 7527028270378879615000) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1646665) (lf 7822338316140471222316) (lf 1646665) (lf 1646665)) (node (lf 133056343867586) (lf 76974940848136) (lf 133056343867586) (lf 133056343867586))) (node (node (lf 95118293082253) (lf 3424633) (lf 95118293082253) (lf 95118293082253)) (node (lf 11611185293) (lf 7379409283991684235292) (lf 11611185293) (lf 11611185293)) (node (lf 14027448525) (lf 7896107283534492270646) (lf 14027448525) (lf 14027448525)) (node (lf 16577896691) (lf 7748326143371455447054) (lf 16577896691) (lf 16577896691))) (node (node (lf 1243039680132513813) (lf 878304192522305566) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 1107989974287310998) (lf 8043744272225569259548) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 135804116164807) (lf 882794047046451212) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854497302812229816) (lf 90170020102166) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 981886983952621714) (lf 6862891436130552741904) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819226783) (lf 7379508369780556333096) (lf 12819226783) (lf 12819226783)) (node (lf 6241755165) (lf 891801247240732698) (lf 6241755165) (lf 6241755165)) (node (lf 3375377) (lf 9002956954059747770404) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208351879) (lf 3490121) (lf 11208351879) (lf 11208351879)) (node (lf 1035927981531652230) (lf 6641611576436974796824) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8560262142083443769540) (lf 7822257252446690033710) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1892551) (lf 115457848393736) (lf 1892551) (lf 1892551))) (node (node (lf 25840603750411) (lf 3383707) (lf 25840603750411) (lf 25840603750411)) (node (lf 12819226791) (lf 8043537106642709839900) (lf 12819226791) (lf 12819226791)) (node (lf 120410953392339) (lf 7896134307331279798330) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664576213) (lf 1044942875219492878) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118208171532435) (lf 878300894926897196) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416622745) (lf 7822194193255813709854) (lf 12416622745) (lf 12416622745)) (node (lf 5973385289) (lf 9529729038) (lf 5973385289) (lf 5973385289)) (node (lf 1135045111048782010) (lf 135249997512726) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 8117414157133615939724) (lf 7895981161854204739600) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564857) (lf 7822320299542938452008) (lf 1564857) (lf 1564857)) (node (lf 6376087583) (lf 1098968479837356068) (lf 6376087583) (lf 6376087583)) (node (lf 3424537) (lf 1044943976341749798) (lf 3424537) (lf 3424537)))) (node (node (node (lf 84122371432581) (lf 3342675) (lf 84122371432581) (lf 84122371432581)) (node (lf 97318121808009) (lf 8043591147639215128600) (lf 97318121808009) (lf 97318121808009)) (node (lf 1486246157188956170) (lf 819754096684089396) (lf 1486246157188956170) (lf 1486246157188956170)) (node (lf 9150666052579047833768) (lf 1044917586317459468) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 927837191354318991) (lf 900799095143424016) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16174686381) (lf 6715425576528734748700) (lf 16174686381) (lf 16174686381)) (node (lf 64327135043605) (lf 954875279644983372) (lf 64327135043605) (lf 64327135043605)) (node (lf 69827109511255) (lf 127553683800084) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 101715094462601) (lf 963877534855512118) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094124077) (lf 7822257243650597011486) (lf 4094124077) (lf 4094124077)) (node (lf 51133398278171) (lf 141298384551956) (lf 51133398278171) (lf 51133398278171)) (node (lf 14093889002893308837950) (lf 107762474844186) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 122606218076311) (lf 900799098767605776) (lf 122606218076311) (lf 122606218076311)) (node (lf 1728707) (lf 981877086199955496) (lf 1728707) (lf 1728707)) (node (lf 778273) (lf 16778535034) (lf 778273) (lf 778273)) (node (lf 3440927) (lf 15570862148) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1812062219) (lf 3309923) (lf 1812062219) (lf 1812062219)) (node (lf 1523886) (lf 8043681219631762702360) (lf 1523886) (lf 1523886)) (node (lf 12322848423588720590862) (lf 8043699249423435006004) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16175128751) (lf 115458116829196) (lf 16175128751) (lf 16175128751))) (node (node (lf 6493974569610265067656) (lf 900827138058944536) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 134153036562613) (lf 7822257242551085383708) (lf 134153036562613) (lf 134153036562613)) (node (lf 1098999269854716100) (lf 10805641224) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 1112522164304265398) (lf 13153894420) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 50031738740763) (lf 981902379597906006) (lf 50031738740763) (lf 50031738740763)) (node (lf 12684992669) (lf 6641602578033813061672) (lf 12684992669) (lf 12684992669)) (node (lf 138003407855771) (lf 738678859641421846) (lf 138003407855771) (lf 138003407855771)) (node (lf 3318163) (lf 107763145932836) (lf 3318163) (lf 3318163))) (node (node (lf 1319069) (lf 6346391613663047041048) (lf 1319069) (lf 1319069)) (node (lf 1630279) (lf 7527091331768779194412) (lf 1630279) (lf 1630279)) (node (lf 1810641) (lf 1098987168514752545) (lf 1810641) (lf 1810641)) (node (lf 3391789) (lf 135256305746036) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 9463472261) (lf 3195205) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 756688308737998872) (lf 1368103) (lf 1368103)) (node (lf 12101460473106039078920) (lf 7822347323339725979692) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15638241445) (lf 738665108095533064) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552835717) (lf 3539321) (lf 112711552835717) (lf 112711552835717)) (node (lf 11142112670088899641358) (lf 8043492070646436053020) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14027432137) (lf 7896125297933001785398) (lf 14027432137) (lf 14027432137)) (node (lf 16577880275) (lf 7748380186566983991310) (lf 16577880275) (lf 16577880275))) (node (node (lf 47832447000599) (lf 954870333990141982) (lf 47832447000599) (lf 47832447000599)) (node (lf 1515577) (lf 9298140883638609985564) (lf 1515577) (lf 1515577)) (node (lf 122609976533143) (lf 945844441829752844) (lf 122609976533143) (lf 122609976533143)) (node (lf 69827377979483) (lf 91269531746326) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 33537051025421) (lf 6346391609265000529936) (lf 33537051025421) (lf 33537051025421)) (node (lf 516145) (lf 7896017203845363302440) (lf 516145) (lf 516145)) (node (lf 16980353243) (lf 11007172644) (lf 16980353243) (lf 16980353243)) (node (lf 3490065) (lf 107763280150566) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13356032135) (lf 3260747) (lf 13356032135) (lf 13356032135)) (node (lf 26940786647049) (lf 7527055291976643887128) (lf 26940786647049) (lf 26940786647049)) (node (lf 6107553869) (lf 7822320302841473335342) (lf 6107553869) (lf 6107553869)) (node (lf 15503777959) (lf 137448081276936) (lf 15503777959) (lf 15503777959))) (node (node (lf 9961448981879765196810) (lf 3506559) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 3288719401) (lf 7379472334386467536924) (lf 3288719401) (lf 3288719401)) (node (lf 8043744303020015894674) (lf 963872583295090746) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104933028021) (lf 1044950571801001998) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7895918115861830975622) (lf 954870334929666092) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622809) (lf 6715425577628246376478) (lf 16711622809) (lf 16711622809)) (node (lf 14564384981) (lf 1157532865903755278) (lf 14564384981) (lf 14564384981)) (node (lf 14020102025499227619388) (lf 1044950572337872918) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 34636696870935) (lf 7379517363785671557136) (lf 34636696870935) (lf 34636696870935)) (node (lf 1548473) (lf 7600977385056530694184) (lf 1548473) (lf 1548473)) (node (lf 8523604047) (lf 127554490212390) (lf 8523604047) (lf 8523604047)) (node (lf 3195163) (lf 1044950573411614758) (lf 3195163) (lf 3195163)))) (node (node (node (lf 110511187435657) (lf 3318163) (lf 110511187435657) (lf 110511187435657)) (node (lf 128105521160329) (lf 7527091320773662916632) (lf 128105521160329) (lf 128105521160329)) (node (lf 5167947789) (lf 7896044232040197341236) (lf 5167947789) (lf 5167947789)) (node (lf 16175112365) (lf 7748371178268217606156) (lf 16175112365) (lf 16175112365))) (node (node (lf 26939175854089) (lf 927820693310300176) (lf 26939175854089) (lf 26939175854089)) (node (lf 8855234388183685070992) (lf 7600869292068403839004) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 119311307530437) (lf 88519813898248) (lf 119311307530437) (lf 119311307530437)) (node (lf 1684412239320891446) (lf 882795691481792532) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 972865490711134344) (lf 963880284506996808) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4094074909) (lf 9150422816960100646942) (lf 4094074909) (lf 4094074909)) (node (lf 6376087635) (lf 108856349040660) (lf 6376087635) (lf 6376087635)) (node (lf 1056881) (lf 134150754304026) (lf 1056881) (lf 1056881))) (node (node (lf 122606218043535) (lf 6346382606463792283672) (lf 122606218043535) (lf 122606218043535)) (node (lf 178125984563269) (lf 7600842279266732589100) (lf 178125984563269) (lf 178125984563269)) (node (lf 729169) (lf 945863684692525124) (lf 729169) (lf 729169)) (node (lf 3195173) (lf 115462009143366) (lf 3195173) (lf 3195173)))) (node (node (node (lf 42332338626571) (lf 3441009) (lf 42332338626571) (lf 42332338626571)) (node (lf 11068316686594672459788) (lf 7896134288639582126104) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14966972615) (lf 927840487741177908) (lf 14966972615) (lf 14966972615)) (node (lf 131956832059566) (lf 137448349712396) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 7674638256168252833928) (lf 963877532842246168) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1499191) (lf 9297996768450533867548) (lf 1499191) (lf 1499191)) (node (lf 65426781003847) (lf 127552475897864) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872528070710125068344) (lf 16375513108) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 10404369013426366930954) (lf 5756068777307456864272) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4228341815) (lf 7600833269868454576168) (lf 4228341815) (lf 4228341815)) (node (lf 1126021967399051418) (lf 882794047717539862) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3482023) (lf 134151425392676) (lf 3482023) (lf 3482023))) (node (node (lf 319523) (lf 7600770210677578252312) (lf 319523) (lf 319523)) (node (lf 179225630408775) (lf 7527109346167288709164) (lf 179225630408775) (lf 179225630408775)) (node (lf 1777825) (lf 141302815146066) (lf 1777825) (lf 1777825)) (node (lf 3457327) (lf 9224317900536851087428) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 13221601413) (lf 3342661) (lf 13221601413) (lf 13221601413)) (node (lf 1324087980348203042) (lf 6862963498122637312024) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 110514274869385) (lf 8043744281021662281772) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547845) (lf 82472499068936) (lf 16443547845) (lf 16443547845))) (node (node (lf 918828891648401540) (lf 3375485) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879702695) (lf 711654511487467548) (lf 11879702695) (lf 11879702695)) (node (lf 14027399313) (lf 8043744286519220420662) (lf 14027399313) (lf 14027399313)) (node (lf 68727597867061) (lf 9224119712466432475150) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1252047979033067543) (lf 107212987940894) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 3825639449) (lf 7379454321087469649950) (lf 3825639449) (lf 3825639449)) (node (lf 8191327264458147414166) (lf 1107974028415385612) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69827243499579) (lf 1044926383081701398) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 85837127663781805736280084) (lf 7526983229984559317008) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 499745) (lf 7379517376979811090472) (lf 499745) (lf 499745)) (node (lf 14832803997) (lf 882795695575695396) (lf 14832803997) (lf 14832803997)) (node (lf 3277077) (lf 134151559610406) (lf 3277077) (lf 3277077)))) (node (node (node (lf 40134926016521) (lf 3457357) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318121824421) (lf 783709906502271000) (lf 97318121824421) (lf 97318121824421)) (node (lf 6107537419) (lf 8043708253324154880046) (lf 6107537419) (lf 6107537419)) (node (lf 136905372803273) (lf 5682236762817187397644) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 96217938927759) (lf 878285499884830736) (lf 96217938927759) (lf 96217938927759)) (node (lf 3288670225) (lf 8043555121041219354652) (lf 3288670225) (lf 3288670225)) (node (lf 1744981) (lf 981886981804605498) (lf 1744981) (lf 1744981)) (node (lf 134705544077493) (lf 738672804676943892) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7896026205551422750854) (lf 878301994975412276) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11585104751533025091610) (lf 7822230222052832739358) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564368585) (lf 141302814588942) (lf 14564368585) (lf 14564368585)) (node (lf 16980599029) (lf 7748371185964799000602) (lf 16980599029) (lf 16980599029))) (node (node (lf 52231030431771) (lf 8043618164838932889616) (lf 52231030431771) (lf 52231030431771)) (node (lf 1515681) (lf 918826691416653864) (lf 1515681) (lf 1515681)) (node (lf 14967070927) (lf 14094180434) (lf 14967070927) (lf 14967070927)) (node (lf 3326235) (lf 1099005863568244774) (lf 3326235) (lf 3326235)))) (node (node (node (lf 7379382255801213173892) (lf 3473761) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560118005452542083208) (lf 8043600154838469885976) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14832738501) (lf 7600959377255090946100) (lf 14832738501) (lf 14832738501)) (node (lf 16980418733) (lf 7231871351402665394188) (lf 16980418733) (lf 16980418733))) (node (node (lf 82209907429036952849072136) (lf 981863889644052496) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 33538661720085) (lf 810733703289798684) (lf 33538661720085) (lf 33538661720085)) (node (lf 134704470319301) (lf 137449759055994) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775440055) (lf 1125990074983677972) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1269787) (lf 963882483530252364) (lf 1269787) (lf 1269787)) (node (lf 8389107741) (lf 8043699237328807100446) (lf 8389107741) (lf 8389107741)) (node (lf 67626072694811) (lf 115457378631700) (lf 67626072694811) (lf 67626072694811)) (node (lf 3162371) (lf 9224317877447106904090) (lf 3162371) (lf 3162371))) (node (node (lf 8191210140627843104910) (lf 7379400274593406222360) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 112713432342661) (lf 6862999537914772619308) (lf 112713432342661) (lf 112713432342661)) (node (lf 663585) (lf 141302815031364) (lf 663585) (lf 663585)) (node (lf 3211559) (lf 137452242026566) (lf 3211559) (lf 3211559)))) (node (node (node (lf 42333143965709) (lf 3539313) (lf 42333143965709) (lf 42333143965709)) (node (lf 12684992677) (lf 8043744270026546003992) (lf 12684992677) (lf 12684992677)) (node (lf 999913480378695822) (lf 8043744285419708792884) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1657395039200477232) (lf 891790796242714638) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 115459056910483) (lf 878288799225069596) (lf 115459056910483) (lf 115459056910483)) (node (lf 135802102669479) (lf 7822338307344378200092) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151126) (lf 725157614727577612) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775456473) (lf 127556502716436) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 102814874558611) (lf 6641512492847125954576) (lf 102814874558611) (lf 102814874558611)) (node (lf 8523341879) (lf 6715398561528040243240) (lf 8523341879) (lf 8523341879)) (node (lf 6241869909) (lf 127553415421974) (lf 6241869909) (lf 6241869909)) (node (lf 3211529) (lf 7748515306650433257508) (lf 3211529) (lf 3211529))) (node (node (lf 1315075283132653602) (lf 9150296712871999160344) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 127007486189767) (lf 837764097147093036) (lf 127007486189767) (lf 127007486189767)) (node (lf 876579) (lf 1126015366369067090) (lf 876579) (lf 876579)) (lf 3359035))))) (node (node (node (node (node (lf 1106053) (lf 3408193) (lf 1106053) (lf 1106053)) (node (lf 125905424130181) (lf 6641584554839210524696) (lf 125905424130181) (lf 125905424130181)) (node (lf 8486430125394151096454) (lf 8043681230626878980140) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990887) (lf 141304023285882) (lf 1990887) (lf 1990887))) (node (node (lf 9887797121270329483274) (lf 3252619) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1417357) (lf 6346391615862070296604) (lf 1417357) (lf 1417357)) (node (lf 5436448785) (lf 7822257256844736544822) (lf 5436448785) (lf 5436448785)) (node (lf 16175145169) (lf 9076473702282449567758) (lf 16175145169) (lf 16175145169))) (node (node (lf 1243022086335823893) (lf 918841536836894748) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 135801968320663) (lf 7896161312436369653788) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415255) (lf 1157515273583230988) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905641107641) (lf 1126035154961088532) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 981871590655615122) (lf 7895891089861657165840) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819325087) (lf 7895990182247599030312) (lf 12819325087) (lf 12819325087)) (node (lf 8389369941) (lf 10805788698) (lf 8389369941) (lf 8389369941)) (node (lf 3211535) (lf 9002902910864219226148) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11208302727) (lf 3342663) (lf 11208302727) (lf 11208302727)) (node (lf 1035927981531660455) (lf 7895981166252251250712) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 128106595147913) (lf 7600869301964008489006) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 91268592222216) (lf 15638257863) (lf 15638257863))) (node (node (lf 25840603766799) (lf 3506557) (lf 25840603766799) (lf 25840603766799)) (node (lf 1564847) (lf 7527028272577902870556) (lf 1564847) (lf 1564847)) (node (lf 185823237144659) (lf 900822188511789114) (lf 185823237144659) (lf 185823237144659)) (node (lf 1675407238955171892) (lf 134149948997646) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 118208171548823) (lf 918841537642201128) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416639129) (lf 6862963501421172195358) (lf 12416639129) (lf 12416639129)) (node (lf 1777753) (lf 738668406630522894) (lf 1777753) (lf 1777753)) (node (lf 138555311407322) (lf 115458787917846) (lf 138555311407322) (lf 138555311407322))) (node (node (lf 846764701413228684) (lf 9150296708473952649232) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1056817) (lf 8043618178033072422952) (lf 1056817) (lf 1056817)) (node (lf 1826911) (lf 127554355994660) (lf 1826911) (lf 1826911)) (node (lf 3326231) (lf 9002893904764476096550) (lf 3326231) (lf 3326231)))) (node (node (node (lf 84122371432583) (lf 3227987) (lf 84122371432583) (lf 84122371432583)) (node (lf 101716168335497) (lf 7600869289869380583448) (lf 101716168335497) (lf 101716168335497)) (node (lf 7181393931) (lf 7527091336166825705524) (lf 7181393931) (lf 7181393931)) (node (lf 9150666052579048063144) (lf 1098955282677137420) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 783713206245908614) (lf 878294295977984016) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 16174686383) (lf 7379481341585722294300) (lf 16174686383) (lf 16174686383)) (node (lf 64327135158293) (lf 954873080621727816) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298262528114529304756) (lf 747682203089190932) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 84628054252200188107210772) (lf 1116999922052169780) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16845856923) (lf 7379535385880762466334) (lf 16845856923) (lf 16845856923)) (node (lf 16711884953) (lf 90170758299668) (lf 16711884953) (lf 16711884953)) (node (lf 9445872513900345000124) (lf 7748380193164053757978) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 86441664369572614550798350) (lf 8043681215233716191248) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 9445588753034933305504) (lf 954855488435683368) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778333) (lf 16375881844) (lf 778333) (lf 778333)) (node (lf 3490077) (lf 9224480013630762303526) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1006739467) (lf 3195235) (lf 1006739467) (lf 1006739467)) (node (lf 12483674284) (lf 7600959361861928157208) (lf 12483674284) (lf 12483674284)) (node (lf 1695823) (lf 7600977391653600460852) (lf 1695823) (lf 1695823)) (node (lf 138554572898476) (lf 9224119711366920847372) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 97316510998665) (lf 711652306357305368) (lf 97316510998665) (lf 97316510998665)) (node (lf 134702591025317) (lf 8043600157037493141532) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269854716114) (lf 725164211529007112) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1117028513516011702) (lf 1098969576328445972) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 50031738724379) (lf 1080980471888609364) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685058221) (lf 9150566932148176764958) (lf 12685058221) (lf 12685058221)) (node (lf 138003676356819) (lf 135250735710228) (lf 138003676356819) (lf 138003676356819)) (node (lf 3252619) (lf 1044926384021225508) (lf 3252619) (lf 3252619))) (node (node (lf 270361) (lf 8043483061248158040088) (lf 270361) (lf 270361)) (node (lf 8412634141899923931268) (lf 7896017206044386557996) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2105567) (lf 945864784204152902) (lf 2105567) (lf 2105567)) (node (lf 3424553) (lf 16376463476) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1597575) (lf 3522881) (lf 1597575) (lf 1597575)) (node (lf 1026915284316102788) (lf 7600815246673852039192) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 40136939708425) (lf 7896125292435443646508) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908965) (lf 78074452492296) (lf 1908965) (lf 1908965))) (node (node (lf 112710479126669) (lf 3449251) (lf 112710479126669) (lf 112710479126669)) (node (lf 12684992653) (lf 7526983236581629083676) (lf 12684992653) (lf 12684992653)) (node (lf 14027448521) (lf 8043681236124437119030) (lf 14027448521) (lf 14027448521)) (node (lf 16846332147) (lf 90169483231246) (lf 16846332147) (lf 16846332147))) (node (node (lf 1237015) (lf 900806791724818462) (lf 1237015) (lf 1237015)) (node (lf 1107986675685179542) (lf 963856090620674076) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 118211661586583) (lf 882782501436162060) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445854497302006923448) (lf 7231862349700968775702) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1286173) (lf 7379400270195359711248) (lf 1286173) (lf 1286173)) (node (lf 860289795624386718) (lf 7527082322370501181480) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 8389369885) (lf 1107974029354909722) (lf 8389369885) (lf 8389369885)) (node (lf 3408145) (lf 9076743930354720194596) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13355835527) (lf 3162443) (lf 13355835527) (lf 13355835527)) (node (lf 1384489) (lf 6715398552731947221016) (lf 1384489) (lf 1384489)) (node (lf 7969930299079227113608) (lf 8043618181331607306286) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1892519) (lf 15570370568) (lf 1892519) (lf 1892519))) (node (node (lf 43432789794827) (lf 3408255) (lf 43432789794827) (lf 43432789794827)) (node (lf 11745419407) (lf 6641602571436743295004) (lf 11745419407) (lf 11745419407)) (node (lf 118211795902611) (lf 8043708259921224646714) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104664576181) (lf 9076680867865308987406) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118208171532423) (lf 900827139401121836) (lf 118208171532423) (lf 118208171532423)) (node (lf 16711622837) (lf 8043555122140730982430) (lf 16711622837) (lf 16711622837)) (node (lf 5973385241) (lf 10805690382) (lf 5973385241) (lf 5973385241)) (node (lf 138004951417018) (lf 137449020801046) (lf 138004951417018) (lf 138004951417018))) (node (node (lf 990895282853224588) (lf 7379481334988652527632) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1564849) (lf 7896107275837910876200) (lf 1564849) (lf 1564849)) (node (lf 6376054863) (lf 11141390374) (lf 6376054863) (lf 6376054863)) (node (lf 3473689) (lf 9002902911963730853926) (lf 3473689) (lf 3473689)))) (node (node (node (lf 110510650499205) (lf 3391829) (lf 110510650499205) (lf 110510650499205)) (node (lf 101716168319113) (lf 810731504266543128) (lf 101716168319113) (lf 101716168319113)) (node (lf 1486246157188972554) (lf 7379535397975390371892) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 9150666052578913616040) (lf 84671790792716) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 927837191354310790) (lf 900827137522073616) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11879653521) (lf 6862999529118679597084) (lf 11879653521) (lf 11879653521)) (node (lf 102762089264516544363790356) (lf 8043744298613848326220) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 69827109511223) (lf 1107970178647539732) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 119307280507017) (lf 981891933365026870) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094124061) (lf 7896044219945569435678) (lf 4094124061) (lf 4094124061)) (node (lf 8255152219) (lf 1318932) (lf 8255152219) (lf 8255152219)) (node (lf 1056895) (lf 108861986488346) (lf 1056895) (lf 1056895))) (node (node (lf 105014032031887) (lf 8043708236831480463376) (lf 105014032031887) (lf 105014032031887)) (node (lf 1613893) (lf 6641611587432091074604) (lf 1613893) (lf 1613893)) (node (lf 761945) (lf 891820483057057825) (lf 761945) (lf 761945)) (node (lf 3490079) (lf 134153572876356) (lf 3490079) (lf 3490079)))) (node (node (node (lf 122891) (lf 3342691) (lf 122891) (lf 122891)) (node (lf 1417261) (lf 9298059816646293913624) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 918833288486420532) (lf 14027448519) (lf 14027448519)) (node (lf 16174932143) (lf 15570403340) (lf 16174932143) (lf 16174932143))) (node (node (lf 7674566190327676371080) (lf 918841536568459288) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 134152768102564) (lf 8043618171436002656284) (lf 134152768102564) (lf 134152768102564)) (node (lf 1761367) (lf 9127862280) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 13288128532) (lf 2039929) (lf 2039929))) (node (node (lf 50031738707979) (lf 1080981565829988387) (lf 50031738707979) (lf 50031738707979)) (node (lf 16980091053) (lf 6715389554328785485864) (lf 16980091053) (lf 16980091053)) (node (lf 1126021967399051474) (lf 747686058896179222) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3326211) (lf 108862657576996) (lf 3326211) (lf 3326211))) (node (node (lf 1319065) (lf 6641539518842936737816) (lf 1319065) (lf 1319065)) (node (lf 47834058006599) (lf 7822239236948668891180) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105565) (lf 1107994370789785670) (lf 2105565) (lf 2105565)) (node (lf 3440941) (lf 137455329034356) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 11074084997) (lf 3227973) (lf 11074084997) (lf 11074084997)) (node (lf 30239724216359) (lf 6420241640352802766872) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912455614661) (lf 7896161321232462676012) (lf 114912455614661) (lf 114912455614661)) (node (lf 2007269) (lf 9126969352) (lf 2007269) (lf 2007269))) (node (node (lf 112711552966797) (lf 3187075) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702695) (lf 8855148809891132719132) (lf 11879702695) (lf 11879702695)) (node (lf 16174948557) (lf 8043699250522946633782) (lf 16174948557) (lf 16174948557)) (node (lf 16846315731) (lf 1044926382544830478) (lf 16846315731) (lf 16846315731))) (node (node (lf 47832447049751) (lf 963857187447529502) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655861) (lf 981870489130188828) (lf 3825655861) (lf 3825655861)) (node (lf 135804653068439) (lf 1157540562351046668) (lf 135804653068439) (lf 135804653068439)) (node (lf 69827377979451) (lf 7231871356900223533078) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 51129237069837) (lf 6641539514444890226704) (lf 51129237069837) (lf 51129237069837)) (node (lf 516129) (lf 8043591156435308150824) (lf 516129) (lf 516129)) (node (lf 14832853149) (lf 11006910500) (lf 14832853149) (lf 14832853149)) (node (lf 3522833) (lf 108862791794726) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1122313) (lf 3293515) (lf 1122313) (lf 1122313)) (node (lf 89462576903014139050622984) (lf 7600842268271616311320) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 7181295693) (lf 900815591442022446) (lf 7181295693) (lf 7181295693)) (node (lf 136905372803303) (lf 1044942874816839688) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9961593105863934074890) (lf 3539327) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 3288719377) (lf 7527046286976412385308) (lf 3288719377) (lf 3288719377)) (node (lf 8929188018558074372242) (lf 8855419042361449857082) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905641205973) (lf 9076743918260092289038) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 7896026205551489900690) (lf 981891932693938220) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9150418326558640242840) (lf 6862999530218191224862) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564384969) (lf 891801246435426318) (lf 14564384969) (lf 14564384969)) (node (lf 114852675792889672658288700) (lf 9076743922658138800150) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 52228882915351) (lf 7896026197850478526480) (lf 52228882915351) (lf 52228882915351)) (node (lf 1548465) (lf 7822338313941447966760) (lf 1548465) (lf 1548465)) (node (lf 6375989279) (lf 141302814785574) (lf 6375989279) (lf 6375989279)) (node (lf 3244315) (lf 9002956955159259398182) (lf 3244315) (lf 3244315)))) (node (node (node (lf 110512261177481) (lf 3375457) (lf 110512261177481) (lf 110512261177481)) (node (lf 6789194545579406164104) (lf 7600878297068635340824) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12249052440094493409292) (lf 8043618184630142189620) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16980517069) (lf 1044925282898968588) (lf 16980517069) (lf 16980517069))) (node (node (lf 26939175837705) (lf 954842291477176336) (lf 26939175837705) (lf 26939175837705)) (node (lf 1482805) (lf 7822230220953321111580) (lf 1482805) (lf 1482805)) (node (lf 134704738771155) (lf 88520082333708) (lf 134704738771155) (lf 134704738771155)) (node (lf 1684415537855774774) (lf 891802890870751252) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 972878685320454294) (lf 981894683016511560) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 8389107765) (lf 9297996769550045495326) (lf 8389107765) (lf 8389107765)) (node (lf 6376087579) (lf 108862456250388) (lf 6376087579) (lf 6376087579)) (node (lf 2105597) (lf 135250265948186) (lf 2105597) (lf 2105597))) (node (node (lf 7010483411371519295630) (lf 6420169582758764707864) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 178126521434181) (lf 7822203208151649861676) (lf 178126521434181) (lf 178126521434181)) (node (lf 1056857) (lf 945863682545041476) (lf 1056857) (lf 1056857)) (node (lf 3260709) (lf 15570878534) (lf 3260709) (lf 3260709)))) (node (node (node (lf 24740957888523) (lf 3457393) (lf 24740957888523) (lf 24740957888523)) (node (lf 11879686309) (lf 8043708241229526974488) (lf 11879686309) (lf 11879686309)) (node (lf 122609439662223) (lf 7896161325630509187124) (lf 122609439662223) (lf 122609439662223)) (node (lf 16107815086) (lf 7748515293456293724172) (lf 16107815086) (lf 16107815086))) (node (node (lf 10403111059) (lf 981891931351760920) (lf 10403111059) (lf 10403111059)) (node (lf 65424633159703) (lf 837755301054070812) (lf 65424633159703) (lf 65424633159703)) (node (lf 47834326425623) (lf 127554154463240) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775554793) (lf 16509747220) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10404369013426501148682) (lf 5829855753602429288464) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4228341791) (lf 7822194198753371848744) (lf 4228341791) (lf 4228341791)) (node (lf 1126020867820241050) (lf 882787998994300950) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3514795) (lf 135250937036836) (lf 3514795) (lf 3514795))) (node (node (lf 1351717) (lf 7895918115857467949080) (lf 1351717) (lf 1351717)) (node (lf 179226167279687) (lf 7822257251347178405932) (lf 179226167279687) (lf 179226167279687)) (node (lf 2105553) (lf 1098993765584617505) (lf 2105553) (lf 2105553)) (node (lf 3522863) (lf 1108013064836268100) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 13221798021) (lf 3162439) (lf 13221798021) (lf 13221798021)) (node (lf 100617059377319) (lf 7379472332187444281368) (lf 100617059377319) (lf 100617059377319)) (node (lf 128107132035271) (lf 963864886713696300) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443547813) (lf 84671522357256) (lf 16443547813) (lf 16443547813))) (node (node (lf 918828892453732493) (lf 3391869) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12819226791) (lf 6346436651858344083484) (lf 12819226791) (lf 12819226791)) (node (lf 16174948497) (lf 963870384271835190) (lf 16174948497) (lf 16174948497)) (node (lf 66528305913909) (lf 107761669537806) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1252047979033116695) (lf 878296496611885096) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 3825541145) (lf 7527028273677414498334) (lf 3825541145) (lf 3825541145)) (node (lf 9076798002144061571222) (lf 1125988426924900364) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13946297033705294348346) (lf 9076545764274534137878) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 85837127663781805736280076) (lf 7600770206279531741200) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 466993) (lf 7527091329569755938856) (lf 466993) (lf 466993)) (node (lf 16980353229) (lf 891802890870751265) (lf 16980353229) (lf 16980353229)) (node (lf 3293461) (lf 135251071254566) (lf 3293461) (lf 3293461)))) (node (node (node (lf 40134926082057) (lf 3490125) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168335525) (lf 6715425574329711493144) (lf 101716168335525) (lf 101716168335525)) (node (lf 7181279243) (lf 8043735274921919152174) (lf 7181279243) (lf 7181279243)) (node (lf 136905372803241) (lf 6124958620587021942796) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 113810124972175) (lf 702640709056036880) (lf 113810124972175) (lf 113810124972175)) (node (lf 7583703057) (lf 9297933718055750565916) (lf 7583703057) (lf 7583703057)) (node (lf 48933972369429) (lf 7822338331533634011208) (lf 48933972369429) (lf 48933972369429)) (node (lf 9298276040563618513108) (lf 747680004065902612) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1253401) (lf 900827139937992756) (lf 1253401) (lf 1253401)) (node (lf 12685107355) (lf 7896017198347805163550) (lf 12685107355) (lf 12685107355)) (node (lf 16711885013) (lf 1098966829294845966) (lf 16711885013) (lf 16711885013)) (node (lf 139105067245789) (lf 1044925283838492698) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 34636696838159) (lf 7527172381168909221904) (lf 34636696838159) (lf 34636696838159)) (node (lf 2105529) (lf 7896134297435675148328) (lf 2105529) (lf 2105529)) (node (lf 14967070879) (lf 17248698450) (lf 14967070879) (lf 14967070879)) (node (lf 3375389) (lf 1108013062823002150) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7379454313395251101828) (lf 3490145) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118009301034123400) (lf 819738703521300504) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 121509793800333) (lf 7822320306140008218676) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980222125) (lf 7748380185467472363532) (lf 16980222125) (lf 16980222125))) (node (node (lf 82209907429036952849055752) (lf 1116971880478433296) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 64325524299813) (lf 6863008536317934354460) (lf 64325524299813) (lf 64325524299813)) (node (lf 134704738771141) (lf 725156514947497992) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905775308983) (lf 11140382740) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 17044376608779) (lf 112163273293900) (lf 17044376608779) (lf 17044376608779)) (node (lf 12685107381) (lf 8043708244528061857822) (lf 12685107381) (lf 12685107381)) (node (lf 8255135771) (lf 15569526804) (lf 8255135771) (lf 8255135771)) (node (lf 3187075) (lf 1099005862762938394) (lf 3187075) (lf 3187075))) (node (node (lf 8191210140627843072142) (lf 7526974227183351070744) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125908377215173) (lf 7379508371979579588652) (lf 125908377215173) (lf 125908377215173)) (node (lf 106390194915959185433296928) (lf 1098986069003108385) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3227943) (lf 15570976850) (lf 3227943) (lf 3227943)))) (node (node (node (lf 42334217707533) (lf 3178869) (lf 42334217707533) (lf 42334217707533)) (node (lf 11611185293) (lf 963853891597418520) (lf 11611185293) (lf 11611185293)) (node (lf 5436465229) (lf 963869284760207412) (lf 5436465229) (lf 5436465229)) (node (lf 1657395039200477232) (lf 1107963581577723918) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 29139004497941) (lf 878294296783290396) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802102669463) (lf 7896125283639350624284) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441748167) (lf 88520081440780) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775456441) (lf 1126007667169984532) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 120409073885339) (lf 7379382255796850196496) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341871) (lf 7379481348182792060968) (lf 8523341871) (lf 8523341871)) (node (lf 6241869901) (lf 127554154577942) (lf 6241869901) (lf 6241869901)) (node (lf 3178765) (lf 1044942876695887908) (lf 3178765) (lf 3178765))) (node (node (lf 1315079681179164706) (lf 9297870665461944008728) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 113812943986823) (lf 7527172396562072010796) (lf 113812943986823) (lf 113812943986823)) (node (lf 23757406242) (lf 134155988795425) (lf 23757406242) (lf 23757406242)) (lf 3391803))))) (node (node (node (node (node (lf 1204357) (lf 3440961) (lf 1204357) (lf 1204357)) (node (lf 125906229436549) (lf 6715371531134182948888) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486466154191170060422) (lf 900814491930394668) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892547) (lf 1126035157578367094) (lf 1892547) (lf 1892547))) (node (node (lf 9887797121271134789642) (lf 3277175) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 11879686285) (lf 6641539521041959993372) (lf 11879686285) (lf 11879686285)) (node (lf 5436416017) (lf 8043618185729653817398) (lf 5436416017) (lf 5436416017)) (node (lf 16175145137) (lf 6125012664882062114830) (lf 16175145137) (lf 16175145137))) (node (node (lf 1243039678521868309) (lf 954870333855924252) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 855785096552431766) (lf 8043735265026314502172) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 122609976631495) (lf 747686058225090572) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445854497302812360920) (lf 6125012669280108625942) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 981886983952629915) (lf 8043465042451602014224) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819292335) (lf 783718702595293224) (lf 12819292335) (lf 12819292335)) (node (lf 6241820701) (lf 17248239642) (lf 6241820701) (lf 6241820701)) (node (lf 3244303) (lf 9224263839749136498724) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13355786375) (lf 3424585) (lf 13355786375) (lf 13355786375)) (node (lf 1035923583082487942) (lf 8043555118842196099096) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 128107132035269) (lf 7822230230848925761582) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 107761266884616) (lf 15638257831) (lf 15638257831))) (node (node (lf 43432789811215) (lf 3539325) (lf 43432789811215) (lf 43432789811215)) (node (lf 1433743) (lf 7822176177757792567324) (lf 1433743) (lf 1433743)) (node (lf 185823505580115) (lf 8043699252721969889338) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104933028083) (lf 135249460641806) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 118209782161559) (lf 954870334661230632) (lf 118209782161559) (lf 118209782161559)) (node (lf 16711622839) (lf 7527046288075924013086) (lf 16711622839) (lf 16711622839)) (node (lf 5973401685) (lf 738678859104550926) (lf 5973401685) (lf 5973401685)) (node (lf 138555311407290) (lf 15570485270) (lf 138555311407290) (lf 138555311407290))) (node (node (lf 990879889489084556) (lf 7379454313390888255504) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 96718788214909369626001440) (lf 7527172394363048755240) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087639) (lf 141302814769188) (lf 6376087639) (lf 6376087639)) (node (lf 3375385) (lf 9224254833649393369126) (lf 3375385) (lf 3375385)))) (node (node (node (lf 92919001325703) (lf 3277139) (lf 92919001325703) (lf 92919001325703)) (node (lf 128105521160359) (lf 7822230218754297856024) (lf 128105521160359) (lf 128105521160359)) (node (lf 1486237360290627594) (lf 7822239241346715402292) (lf 1486237360290627594) (lf 1486237360290627594)) (node (lf 8855486620552901755048) (lf 6124994649384040972300) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 927828394321764486) (lf 810727101253836816) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11879686313) (lf 7822203199355556839452) (lf 11879686313) (lf 11879686313)) (node (lf 64327672045637) (lf 7896161338824648720460) (lf 64327672045637) (lf 64327672045637)) (node (lf 9298276040562678857908) (lf 10334978068) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 84628054252200188107210760) (lf 1135014320561684532) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1126004373065261210) (lf 7527109338470707314718) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1794139) (lf 141298250317844) (lf 1794139) (lf 1794139)) (node (lf 115457138711704186634616894) (lf 1044926383350136858) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 86441664369572614550765582) (lf 9150485859658302554128) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1614019) (lf 8043744278822639026216) (lf 1614019) (lf 1614019)) (node (lf 778329) (lf 16509747233) (lf 778329) (lf 778329)) (node (lf 3359007) (lf 108864805060676) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1812045835) (lf 3228003) (lf 1812045835) (lf 1812045835)) (node (lf 1425580) (lf 7822320290746845429784) (lf 1425580) (lf 1425580)) (node (lf 5436465223) (lf 7822338320538517733428) (lf 5436465223) (lf 5436465223)) (node (lf 138553767592108) (lf 107761535320076) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 114908697043081) (lf 878294296514854936) (lf 114908697043081) (lf 114908697043081)) (node (lf 103366442524836) (lf 7379535384781250838556) (lf 103366442524836) (lf 103366442524836)) (node (lf 1098997070630109380) (lf 738678858701897736) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9150697582724241866934) (lf 1107976775717404692) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 32437673615371) (lf 1117009268907638868) (lf 32437673615371) (lf 32437673615371)) (node (lf 12685058205) (lf 9298140884738121613342) (lf 12685058205) (lf 12685058205)) (node (lf 122610245066907) (lf 137449758998548) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260675) (lf 9076545771971115532324) (lf 3260675) (lf 3260675))) (node (node (lf 270353) (lf 702645113209454616) (lf 270353) (lf 270353)) (node (lf 8412670170696942895236) (lf 810742499382820908) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1826977) (lf 127556636950561) (lf 1826977) (lf 1826977)) (node (lf 3457321) (lf 16510681206) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1597587) (lf 3547567) (lf 1597587) (lf 1597587)) (node (lf 1026919682362613892) (lf 7822176175558769311768) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 99135164195684672269221896) (lf 8043699245025388494892) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443580645) (lf 1044913188002447368) (lf 16443580645) (lf 16443580645))) (node (node (lf 112711552868493) (lf 3473785) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433647) (lf 7822131141761518780444) (lf 1433647) (lf 1433647)) (node (lf 16174948559) (lf 900819989488533558) (lf 16174948559) (lf 16174948559)) (node (lf 16443662547) (lf 7748371179367729233934) (lf 16443662547) (lf 16443662547))) (node (node (lf 30238650343447) (lf 900827138461597726) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651826838) (lf 8855419025868775440412) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164759) (lf 1157532865769537548) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445854496202495295672) (lf 7748371183765775745046) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 15944730714125) (lf 8043483056850111528976) (lf 15944730714125) (lf 15944730714125)) (node (lf 516157) (lf 7600869298665473605672) (lf 516157) (lf 516157)) (node (lf 14832853205) (lf 747687700647411745) (lf 14832853205) (lf 14832853205)) (node (lf 3440913) (lf 9224317882944665042980) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11208417415) (lf 3195211) (lf 11208417415) (lf 11208417415)) (node (lf 31338833174565) (lf 6862972505321892069400) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443769480) (lf 7527172397661583638574) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577781959) (lf 134149546344456) (lf 16577781959) (lf 16577781959))) (node (node (lf 43433863536651) (lf 3441023) (lf 43433863536651) (lf 43433863536651)) (node (lf 12819226767) (lf 6715389547731715719196) (lf 12819226767) (lf 12819226767)) (node (lf 133605361361107) (lf 8043735281518988918842) (lf 133605361361107) (lf 133605361361107)) (node (lf 134706483601589) (lf 7748524301755060109326) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 118209782210711) (lf 918841537910636588) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416524441) (lf 6862972508620426952734) (lf 12416524441) (lf 12416524441)) (node (lf 5973286937) (lf 17248141326) (lf 5973286937) (lf 5973286937)) (node (lf 2072701) (lf 9076680872263355498518) (lf 2072701) (lf 2072701))) (node (node (lf 1302559) (lf 8043564121643404345360) (lf 1302559) (lf 1302559)) (node (lf 1564833) (lf 8043681228427855724584) (lf 1564833) (lf 1564833)) (node (lf 8523604055) (lf 882796797234806822) (lf 8523604055) (lf 8523604055)) (node (lf 3490073) (lf 9076689888258703278118) (lf 3490073) (lf 3490073)))) (node (node (node (lf 110511187370117) (lf 3424597) (lf 110511187370117) (lf 110511187370117)) (node (lf 128104447385737) (lf 6863008534118911098904) (lf 128104447385737) (lf 128104447385737)) (node (lf 1679437) (lf 7527109350565335220276) (lf 1679437) (lf 1679437)) (node (lf 1007723) (lf 7748326142271943819276) (lf 1007723) (lf 1007723))) (node (node (lf 1187857) (lf 918813493921341456) (lf 1187857) (lf 1187857)) (node (lf 16174686377) (lf 7379508363183486566428) (lf 16174686377) (lf 16174686377)) (node (lf 102762974726248130400632852) (lf 963882478899740748) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528440148023) (lf 1125984577425457172) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 119309428007049) (lf 981891933633462330) (lf 119309428007049) (lf 119309428007049)) (node (lf 8389107771) (lf 8043618172535514284062) (lf 8389107771) (lf 8389107771)) (node (lf 6241869851) (lf 107756703195156) (lf 6241869851) (lf 6241869851)) (node (lf 1056893) (lf 115459056353306) (lf 1056893) (lf 1056893))) (node (node (lf 122606218076303) (lf 5829873772398985314328) (lf 122606218076303) (lf 122606218076303)) (node (lf 46734412161093) (lf 7379481350381815316524) (lf 46734412161093) (lf 46734412161093)) (node (lf 761937) (lf 891820487016497220) (lf 761937) (lf 761937)) (node (lf 3522847) (lf 135253084520516) (lf 3522847) (lf 3522847)))) (node (node (node (lf 221195) (lf 3285391) (lf 221195) (lf 221195)) (node (lf 1351112876781576228) (lf 900803496814116888) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 114912858267791) (lf 7822347327737772490804) (lf 114912858267791) (lf 114912858267791)) (node (lf 16108011726) (lf 134149814779916) (lf 16108011726) (lf 16108011726))) (node (node (lf 7674638256168252850316) (lf 927825091356811288) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134153036538020) (lf 8855274910680699322396) (lf 134153036538020) (lf 134153036538020)) (node (lf 48934106587207) (lf 882794046778015752) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445950812216) (lf 14093533204) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10404224882845128286218) (lf 117660831432790) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 16980091037) (lf 7379472340983537303592) (lf 16980091037) (lf 16980091037)) (node (lf 999920078253867162) (lf 10805755926) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3350935) (lf 115459727441956) (lf 3350935) (lf 3350935))) (node (node (lf 1319057) (lf 6862900447727854010392) (lf 1319057) (lf 1319057)) (node (lf 1468220762757857351) (lf 7896026213243641315372) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1810593) (lf 1126008769299300422) (lf 1810593) (lf 1810593)) (node (lf 3457325) (lf 137455463252086) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 13221568645) (lf 3260741) (lf 13221568645) (lf 13221568645)) (node (lf 1324083581899038754) (lf 6641602569237720039448) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 119310502125765) (lf 8043735273822407524396) (lf 119310502125765) (lf 119310502125765)) (node (lf 1876165) (lf 891787497707831304) (lf 1876165) (lf 1876165))) (node (node (lf 774704907479523460) (lf 3219847) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11879702671) (lf 9150296715071022415900) (lf 11879702671) (lf 11879702671)) (node (lf 14027432081) (lf 918834387998048310) (lf 14027432081) (lf 14027432081)) (node (lf 2007157) (lf 9002758783581515202574) (lf 2007157) (lf 2007157))) (node (node (lf 1252030385236410391) (lf 963877533244899358) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 3825655833) (lf 6715371534432717832222) (lf 3825655833) (lf 3825655833)) (node (lf 135804116066455) (lf 141302814572556) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727731871803) (lf 7305658333195195957270) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 85835946946058649289785356) (lf 6862900443329807499280) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 499769) (lf 810740300359565352) (lf 499769) (lf 499769)) (node (lf 14832804045) (lf 882795691481792545) (lf 14832804045) (lf 14832804045)) (node (lf 3178773) (lf 115459861659686) (lf 3178773) (lf 3178773)))) (node (node (node (lf 22541666230281) (lf 3342667) (lf 22541666230281) (lf 22541666230281)) (node (lf 10920724719606218145800) (lf 7822203197156533583896) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 5302231051) (lf 7822338317239982850094) (lf 5302231051) (lf 5302231051)) (node (lf 128108608430249) (lf 9224263824355973709832) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9961593105864873598986) (lf 107212047671312) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 3288703017) (lf 7822194192156302082076) (lf 3288703017) (lf 3288703017)) (node (lf 8929206032956583854226) (lf 9150566947541339553850) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905641074869) (lf 1099005861957632014) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7896026202252887867526) (lf 963865983540641827) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1531963) (lf 7379508364282998194206) (lf 1531963) (lf 1531963)) (node (lf 16711885015) (lf 945844441963970574) (lf 16711885015) (lf 16711885015)) (node (lf 14020102025499227422780) (lf 9224480004834669281302) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 34636696870927) (lf 8043600150440423374864) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548449) (lf 7896125290236420390952) (lf 1548449) (lf 1548449)) (node (lf 8523603999) (lf 13154656324) (lf 8523603999) (lf 8523603999)) (node (lf 3277083) (lf 9076743931454231822374) (lf 3277083) (lf 3277083)))) (node (node (node (lf 110512261243017) (lf 3408225) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034123428) (lf 7822239225953552613400) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027432133) (lf 837768495193604148) (lf 14027432133) (lf 14027432133)) (node (lf 16980517037) (lf 9224110704167666089996) (lf 16980517037) (lf 16980517037))) (node (node (lf 44533509398537) (lf 954870333050617872) (lf 44533509398537) (lf 44533509398537)) (node (lf 31339638464533) (lf 7896017197248293535772) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510330785989) (lf 10805583892) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905775538391) (lf 945846087204503572) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 7969822190145161576584) (lf 109964250038344) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4094009373) (lf 837756400565698590) (lf 4094009373) (lf 4094009373)) (node (lf 8255135827) (lf 115454224113684) (lf 8255135827) (lf 8255135827)) (node (lf 2105593) (lf 137449289236506) (lf 2105593) (lf 2105593))) (node (node (lf 8191075032088930599054) (lf 6641530511643681980440) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 178126521466949) (lf 783720901618548780) (lf 178126521466949) (lf 178126521466949)) (node (lf 729121) (lf 127556502716449) (lf 729121) (lf 729121)) (node (lf 3309861) (lf 134153707094086) (lf 3309861) (lf 3309861)))) (node (node (node (lf 42334217674763) (lf 3482023) (lf 42334217674763) (lf 42334217674763)) (node (lf 11879686285) (lf 927825094578389016) (lf 11879686285) (lf 11879686285)) (node (lf 13893165199) (lf 8043735278220454035508) (lf 13893165199) (lf 13893165199)) (node (lf 15436726446) (lf 1108013061078171660) (lf 15436726446) (lf 15436726446))) (node (node (lf 14161207443) (lf 107212585287704) (lf 14161207443) (lf 14161207443)) (node (lf 11437260579666835849238) (lf 7822320292945868685340) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 65426781003799) (lf 141302814539784) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775554777) (lf 16778215444) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 102815008792731) (lf 6198790635077291409424) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341883) (lf 7895981175048344272936) (lf 8523341883) (lf 8523341883)) (node (lf 1126021967331868826) (lf 891795194289332246) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3547567) (lf 137449960325156) (lf 3547567) (lf 3547567))) (node (node (lf 29140078370853) (lf 8043492068447412797464) (lf 29140078370853) (lf 29140078370853)) (node (lf 179226167328839) (lf 7896044227642150830124) (lf 179226167328839) (lf 179226167328839)) (node (lf 1712289) (lf 1098993766457311314) (lf 1712289) (lf 1712289)) (node (lf 3391797) (lf 9224480030123436720196) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 882795696314450053) (lf 3211591) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 127005875314855) (lf 7527046284777389129752) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912455614601) (lf 981879285223211052) (lf 114912455614601) (lf 114912455614601)) (node (lf 15369543845) (lf 90169080578056) (lf 15369543845) (lf 15369543845))) (node (node (lf 918828892453707908) (lf 3416479) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11745419407) (lf 6641584557038233780252) (lf 11745419407) (lf 11745419407)) (node (lf 1728595) (lf 981884782781349942) (lf 1728595) (lf 1728595)) (node (lf 68727329169461) (lf 108861181181966) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 100615582834835) (lf 878300894658461736) (lf 100615582834835) (lf 100615582834835)) (node (lf 8120639513) (lf 7895963155152276619294) (lf 8120639513) (lf 8120639513)) (node (lf 9076770979996205891734) (lf 88520215658510) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139105067229403) (lf 9224119716864478986262) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 85837127663781805736230924) (lf 7822131135164449013776) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 466977) (lf 7822239234749645635624) (lf 466977) (lf 466977)) (node (lf 14832738461) (lf 945846087204503585) (lf 14832738461) (lf 14832738461)) (node (lf 3326229) (lf 137450094542886) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1188972293469110281) (lf 3457359) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 92919941079177) (lf 6862999526919656341528) (lf 92919941079177) (lf 92919941079177)) (node (lf 7181393999) (lf 954858786970566702) (lf 7181393999) (lf 7181393999)) (node (lf 132506789159081) (lf 78074720927756) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 113811198713999) (lf 711647908310794256) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879702701) (lf 774704906270769180) (lf 11879702701) (lf 11879702701)) (node (lf 51132995624981) (lf 918844283602698312) (lf 51132995624981) (lf 51132995624981)) (node (lf 9298276040563618513076) (lf 10066509844) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 13745439023113) (lf 918841538447507508) (lf 13745439023113) (lf 13745439023113)) (node (lf 16845873339) (lf 8043591150937750011934) (lf 16845873339) (lf 16845873339)) (node (lf 14564368537) (lf 1107974028549603342) (lf 14564368537) (lf 14564368537)) (node (lf 16980599005) (lf 9224110711864247484442) (lf 16980599005) (lf 16980599005))) (node (node (lf 52228882882575) (lf 7600959357463881646096) (lf 52228882882575) (lf 52228882882575)) (node (lf 1450145) (lf 927833890671411240) (lf 1450145) (lf 1450145)) (node (lf 14967038159) (lf 1900577) (lf 14967038159) (lf 14967038159)) (node (lf 3391773) (lf 1126027461332516902) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7379454317793297612932) (lf 3514795) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8560118009301034107016) (lf 7379535382582227583000) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 13758931085) (lf 7896107282434980642868) (lf 13758931085) (lf 13758931085)) (node (lf 138554573095116) (lf 1044926382410612748) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 79724190736521) (lf 79173293203472) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987297813) (lf 7379517370382741323804) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206597) (lf 725157614459142152) (lf 134705007206597) (lf 134705007206597)) (node (lf 135805189939383) (lf 882796790993436692) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 32437673631771) (lf 963883575726948387) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107373) (lf 8043735266125826129950) (lf 12685107373) (lf 12685107373)) (node (lf 138003542139091) (lf 15570575380) (lf 138003542139091) (lf 138003542139091)) (node (lf 3195139) (lf 91270471270436) (lf 3195139) (lf 3195139))) (node (node (lf 1318945) (lf 7600761203478323494936) (lf 1318945) (lf 1318945)) (node (lf 117111747289221) (lf 7527082324569524437036) (lf 117111747289221) (lf 117111747289221)) (node (lf 1827037) (lf 1107993268392067105) (lf 1827037) (lf 1827037)) (node (lf 3260711) (lf 134154512400466) (lf 3260711) (lf 3260711)))) (node (node (node (lf 42334217805837) (lf 3277173) (lf 42334217805837) (lf 42334217805837)) (node (lf 1417381) (lf 8855419023669752184856) (lf 1417381) (lf 1417381)) (node (lf 5436465225) (lf 981883683269722164) (lf 5436465225) (lf 5436465225)) (node (lf 1974505) (lf 6124994650483552600078) (lf 1974505) (lf 1974505))) (node (node (lf 46731190542357) (lf 878296495806578716) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015642742935) (lf 8043699236229295472668) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441748119) (lf 725162012774154252) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775325369) (lf 127557442355220) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 102815008776339) (lf 7526956208386795044880) (lf 102815008776339) (lf 102815008776339)) (node (lf 8523341855) (lf 7527055300772736909352) (lf 8523341855) (lf 8523341855)) (node (lf 8389369947) (lf 141302814654486) (lf 8389369947) (lf 8389369947)) (node (lf 3244301) (lf 9002893903664964468772) (lf 3244301) (lf 3244301))) (node (node (lf 1315079681447600162) (lf 711652312464211992) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 118210990497927) (lf 7600959372857044434988) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892581) (lf 134155989164148) (lf 1892581) (lf 1892581)) (lf 3473723))))))
set_option maxRecDepth 524288 in
private def p27731 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cda86cc69121b11fde00b86110fed049e093832521e5440630b83e4a1ff185c1f450fd879e120c22a50fb8052031285ac5dd216a071a207c52b079e103a87cc5290222051287bc1e306ae01e40cf50f585be3bb23c8c31f0a6217743c88144a1e714e40aa50f1805242c23d9c7b304310f9e30b83e6a1df0a7c13550ed8eb21d5c31290bf883242fa816c619205943ae1758210a1d3188433750e790f21e4e42f8792a1cb0af424480d8a1c7004c00850e184da027a86fc68b0c1e4366311860a8c6f18dc30550b98b1a42e486c8738a1bb143409950db8792005c20d83e4a187186c86150d9914a1f1642f87c4a1ab1a3486a50d78c36182a866c6150c152bd68668b1515ea05ac54d50cda19a2d5c0b08cbaa1ab0f24869c61520b940061e480f70d1e40023e7c7550e511dde3bb87cea1a3185433050cf88360172866c16502be2da2865c1e302921efc0cd50c98956138a863c61f07cd43160f2858d01fa42e23f3c8770fcd220e0f28882a1871d5c3aa84db0d1e1af2403c3a7028e201c3d5c88d0f55430640383a6a17f18443215077a0ee0e9a85ec7590c5619c285dc1e502920374455c7ab111a1e3a3fcc8ab0ff12e8e5d1819c8f5f217c3d750b986b6067a1aac69b06a942de2ee80d90ee6216a85ac7c710a9401e2ee87918f56223442c47738ee61e423e3c8ab0f8d220e0a487bf033d21d644b88828fef10a41f247958eee1e521f7c3ef200e17f2171c2e30fee1ea2414c8630bf91efe3df889f0f5119363b988748c9719342ff864a8d8f21dc41446c18d8e180436050b388260f3427547e98eee1fa2858c0f5002142be347860aa15b0a8411550aba022207233ec2bd091219f21aac3550e7142a61ad858d0de61ce4853c889113b227c44e48198fae1f6642988188edf1f643b783d6a14b080417847b18eee1ec2851d055111120462fe88112143225443143b18d2a0ec2423c06d08911d9e001884710de1d9a84fc6290cdd427631584088fc707240c24779912a1de210dd02904350ec63aa87250ad60ec23d9c7e30f660fd284dc50d081142660188408a12f0b7c0ff50958eb21d5432f50938c7a1c3a848c2c70402095255ed091069e0d2c55e509195620d64579440987921022847cba3033d0ff6246801107fa0f1c216508d82f600420d4c1eb035121762ee885d09a142262ee90890e8d422e2ee9057211322a442a508783d60d841c083c4a0ff41fc2b750858d1a182a687c3c70b7642043744d0b9a16343c1e2508387b2165c23150818b1e16441f44d479a8e35141e24805900a0e9a374c48d0dd217e283fc4b3096a1a542b9507d878e0f9a837d06f074d1ba620b847a87fb0f241fe80108dcb1b9430286e8a0f7182400850798eee2182445c21d060d1dc63b8888a974717743df889f10ad2dee5d1837d16f513362bd84cca0ef20143f5c89f0fd513362d384cc85c30dcc17044cd8a4e12842ee84cd10bb215c426c89f10991dd63ba885d0bb920f61ac883ca0eb178423d483d8b1209cc22a87f110be20f2839c7ef10ee228a838c3150da20e9c82b906f900622a645588a88f43225c3d0506b8ab23e3a170c349062a0e9c83582e08fef227c3fb506d85c60e9c835c7f7113e20123dac8850f6941a630883e6a0cf127c07d50658c821c3a682c9fd0d3627ea681cd051a060f12831c6910c150ba6100836505d14186306860a82a307b40a841d583d207526a5c3d9086135266a48d4b0789410e0f481ed13d1055e0f681568fb7410c3ed505f9062211282ec62b0c15416e314860a8fbb1f7444287868e971d342d7874aa0b318a437547fb91561fea200c3c90801415e3a6874aa0ab227c3df50538cf60e9c43a8877101141464228899910a2262827c27d012d409630e860a9b7b40a410b486590ca17f26c3c7df0f4721bc3d143c38bea0f0c1e0808f01dd208e42988228edf1dbc40d4d718ede1f8a697c7e307ee1ece3b788248763084c3aa85ed0bca0ec434886290e4a40942b743b184261d643aa85ed0bca0f0c1de83b1061236f42ff86010cde19c4392872708ca0a3c2a38337054e076c6c38d2f00d615bc8278d71036205d405b87b30f0b225c3c2504f8bea179407b847b209b1434018813aa0971d9c0015041802e00426ded0411b7a0f2c34a860b1b8718846e15041a082127c2f685e50add4126279904787ee12a4822c81f2087225c42150418eb21d5439487250c0a19c481fc2610cc120c64428830a07b0f5c3aec8110eba1d6e3ad8002a0771dbc3ec5039a0222102805c067201540b63ac875520594036001900d03fd1e5e44a8796a06f019c0c78172a06b008c008484990a62122434c8690bf940ce34f90318bfa129c434c869205f21bc423502d84fe1982815c4190c8540a62fe87db112e2192813c01b002140963ab83bd07621b84371850f060d408e0c7810aa04321a42fe501f912a1f423bec8950ef91d8e4428762a03b037c01080c8a037400c226483590a620d280cc02d00211d9622588310eca405e3b18002a007400c4185015a00a20ba809c82d20232254408476b8bfa21ac3b4c76b0ed2000a807c029002140363e888950eb5402e0c78086a0130084008476187ee207c3b0875f8ebe000a803c865200b225c40f50038eca219e43385fca003143425c4fff912e1f6a7fec759054219c27fdc1f30435) (q (ReplayFast.packedGroup 6 0x3ba888d017234620c4888518f88da463a8e1c57b07ad4706009805ea37f0c9c38551bd88da107420251bb87a643ce40c81fa862311a4879430d86220eac18650f3a1e60fca8dcc28f1ff546de308841907c944462059110a36b0bd474051b386621c2a8d8c2530e1546be20986c710ad46b68d384b68acb157c2b285f8a357006c1f251a9896a469e00383e8a34b1a5425c5151a0220f4a1e8c4a5108a21044189011089245441e851a38eba0f4a801d00308914686226905f094d467e41183f4a33b06140f581a30bf1466e26284a4a3331a348cbc60f0c1546561f484bb094d464e17a811ca3230f4c04287811035463e20a8404a31b189420c8404a31708c40fd5189802e41a28c3c48b07c945f6312917ca30b0bd47fd47cd8f9a0e9a8c1c465035e03328c0c40b097641a280ad015089945fe2328676a2fb1064203517b889e12ec1f451798a6e1c2a8bbc3c70c22182a809d013089145d620584bb20f945ce1188786a27f44fc3a450fda1fa17f28b8c469089240541fb5045a08a12928b7c13f02361e8c825516d839243ea8b5c323061545a630f90f8a2cf16841b781aca2cb222444e8734853718b414d823b044d117622e83e8a2c711a43b051619eda227c746515f881a0fd2888d11108093dfe26084c51da53b667bf84c31db145766cb880ca2b708b40fd515989da119420451578ab21014203846509da113482f9064a2ab21243eb5153855a089a8a8c40b08ca10128a7c4c32151453606890170efe02128a5c44920260f4a8a4c3c70021451e1e3868d21ad451643a86d2a2870f243159024a283193433d513f8eea22ca88cc61f07d1444e30f801d07d141c601883c920e144462328448a1fb212425250f9803a0842879c4490816113c1f250cf8ebe42e680283f4a1531294849d03907ad40963469024a11f106c013805aa0e3006485850658ab212a244fc46907ed225e33d864d10ad225625485470e5922361bd90709117078c8474885890e44421f3c3c707cd1e460f2879090ff078c85c487d8e9e42a243bc52d2225103e241840e90df005c867486b83ca43e2430c58321f9217e3a790f286ab1d441aa48538eae424a415c3231115203e3ab90648de71d4437946f18ea21bc20cec1e30339066e0f1819a832f078c0cb419983c606620cfc1e3033d1d1e3a687468e931d343a446ef8ea21bba399c74f0e6507ee0f881fa83fb07c40fe41f983e207e206ec1e701b903660f380d8829307940a4414583ca05120a1c1e50285051e0f281468e6b1d3c39a47398e9e1ce2398c74f0e611cde3a787368feb203c3fa480190be20aa3e6c85f0f99000e40080028f7720043dd47a590021e923cfc8010f3d1e0640087808f73214c3dc479d90a61e7241fc877107d20ee43b883a8fe721dc3f947ef90ee1fba428c88d10a1213e446884e904f22344134839913e20e23fec89f0ff9216e437887e8f6f21bc3db479b90de1e6a3bfc8850efd1dee44b877a90b3225443e45fd90d617f22eec8610bb9215e42d85dc90ab21642ee480b90ae1772404c8550bb90e9e40583a68edb20241d340038eda000a887c7591b8619ba886c3c7204d07060f081c0838707840e141c583c2071206dc1e701b508660f98218842f07cc10b41c783c2071a092c5c102490246048910ea20b1d54882510b83de4432883c1ef220d431e00e90c6a2030f1c88050ff878e43fa872c1e721c919f63a9867ca12f07c484b509b8062426a840c3c7210142461949090a107124c841504f8032413a834c3c720d10ba619482e881e707bc07940ed83de03b2075c1ef01d503c60f780f087cb0f1c1f240ef83de03ba0d3c1eb034d06960f581a4835707ac0d541dd83d207720ecc1e903b10f8e1e383e287d30f1c1f444b5879612d2259c3cb096512c61e584b087c30f1c1f044078792101a201c3c9080510161e48404896f0f2c25b44b9879612e20acc1ed02b1054e0f6815282ab07b40aa470f8eae1c3a386c7570e191c2e3ab870a8e131d5c38447078eae1c1a0ebc1e903ad076e0f481da8e8b1d543a250bd83de442a3fbc3c70fed049e0f68126a0f342f48954ffd8c5a3ff23f2c88d0fc920361d385dd20f22032431c5fd2232218a401c803074d44f61d3880f101944ee3158477005a102289cc0df013544de06f80c4a26713cc8995135853e00ac06651338aae411a655c017085d26e65a68cab014e26e2898c29f005608aa897c34504d544b61e5860aa25717d46e187590cde179433882a708f544a634586bc8f1320043c447d183e21f42893c4f907ed36f60138dbc80c701ac0315125804a4102891c0f70275221e437888683ff07c40ff5121802e40d2850c28504d1207e44b881f07e51f460ff85fd21421f4288fc2d50d7d447600e820ca23734bc7fd5119912a1f440fd421b83e6086a88bc0f50392062a434c869095140a68148218a22b00a40e480cc90db21b42fe4dbd802a0042598c021208126be09785208f0f07cc6de47638ec6268c05889ae8ec7029c0548b3080c706c405b80030ec61e1a030c063000a0182889c1e301fe0c740a4511180720ae403c90baa21f0dac0d6510d859203ba885c49d05a203c2884c4930b2217e233dc7530cf504960f6812503b9441e24d80eea20b1ae42cc8744a2071d5419686b30e1506b60f581ac817302e484650f386b6) (ReplayFast.packedGroup 6 0x774133802f0456089c17c904ea507170c33b4d69850209a267fc1f1116e07cc7af8cff1ad149fe133904f858e0d7c1774d6983e207cc7af829f005618b41134cff853e18b4877826722620d7c1c282c706460bba672c4cb07a9337e31386488447088c4fac38104d522de0f981eb03d207bc6d689f5209e23946848ceb116e034469688e1805649f245bc8e103e636b44fa88e519d635342f981ef03d207ac2f781ed117a22e445b80ff027e23546b7802f01ea00440998185003a4322470c1f31b5a27d44728ceb03d607bc8278d091a9a3614470818f250222f40688d2c91cb07bc0f68025002a4a0a470c1ef03d600ac017802511c234846a08d6919fe338c0c780d1117923860f781ed11c2350c6728d231a0204fc06888b891c307ac0f688e519f6337c68f818f027e2382472c1e903d606c447c88e519ba063c67048e583d207b40d888e524fe04fc67e5283847e0162940c1ef03d249f293fc1ef03d206c406888bea4e749cc1eb527d853e031293dc62f248549e60f781eb24ef006c22f8098a4eb113c1eb5273a072129a938c4f5208d49be03482851a1127d60f88d92930b07bc0f481ed14e6261405389f4a4db00741b48655220a4462935c6610cc60da4934c59d0e89499e150826aa4cb04741fb87a58f4a2092858c0232161498e31486e0a4c3193c2ae844ca4bf03cc92ec2c304cd496e19391bf0e1e1b6436d9060a4b314dc38652578a6612ac28e52558c424662929c0f70a1e1a4c25a480f8662203a928c373062a2012927c7eb04e149360918154a4971514924c33302b1491e16880f28c7315140aa46378c7218da922c0130359490e018851708111efe3df8144a48315143874139940a2e4407f8a9e826b04d40058138a47f1a4482d523d8542486a8d5c45f235548ee133838304d148e6310867f0ce548de2c88597096d48d63068461246719fc33151d78f0a1e8405b91590239467679284c11e410ec61d891d6a2130ec48ce456587621592843c3b12211343e1d88d0e8dd30ec484345f987621ba21e2c3b10bf10bbe1d883c485db0bbc1d982eca46309e4133522f8762099c113822b04f20c8c1e2475d8eba0f52916c33704d52c4e5898b6695e7058457948819092220290fc3d5103207f2844c5b706fe422289cc4c1215144ae2db837f1019204640883d6a21f22a43a450f395fe2d6c0af8ca6965b03e42b58184964b2a145968165164943b606f805aa18710ec3b550b9868a09a284ac7730f8520460f88810a0f31934447502983e640a244cc8990e391ece0f984f905ea1eca816cb17174204445034ffd88160fca702c51706112c4e65c815f1625380628684b89be71e1405a4ddb802644e26e1d01f03f936d62ac84a69b4f01bc2264d61806608a269dd0f307a933de1478266974706bc14780cc96af00bc113486989ee21a25a6c025002121be5a68b41022627ba431c71316ad207e234881f108d1f3e85c884287df1b2c1f747598066101a3aac27d003208322fac37f0e9117b636487468bcb00542fa43c38792182a1e0c6950c150ef60f1835700fe2e8a1d8d12b221e11dc23285ed1a7640b40368da703e20ef42f283b120050ef6895910f08ee17b469d8ffd1b6a40b41e083bd04ae369c036846520f20a3c3ac87550c2e4254330844f07861f3c4178fff042e33dc013886e8bcb17b42f28dda8eaf07c443145f5847e08322f6c5ed0816370c3ac87570c1a190a2f6c5ed0bea43b48954d1785be07f22fac5ed0bea430c6f986171b8640b484a91471b4e113c22f8e0503e2345c327855700d21d922face01221e40b46d385ed0c2e425422f8d1700d21d643aa866104da113c23287cf105a407c2fa47cf8892111c32785470f9e38122fad0971ac117b63ac87550bea17b490f860d0cc2484432f521fa05a369c6ed85e507a640441d881f1105117963ac8755089e114c33282851a2d0ec63278e051ffa17941d88db48bcb17d42f685e5243e1f3c231856f24570d148505229804e438a913c0fd110548660f89218a44b40441ea520da41a19ea911d04507ed4886116826d03f5487e83c87590eaa199432f82610c021c9a3e7d0790eb21d5439287cf0c0240fa8e4d1c907a948760138406a4370a14133521990220f5290bc6190c15202e44e880aa42b155c254514d80ca4532909c7d31ffe0862908c28508c5483e224881f903e20ba906c64d1161482e11f9209804a089a855d0ab07e545461f99151103933de67b82311b69481e193870ca40b079c42b88550ee61eac06d839d0291480e2f485e10a7e14e483f52018b1e15ca8ffc0c323f147f600e83e4a3f700cc11551f98716076a699c057065e0562698cd311a6617e28fbc6950ad603e425b51f58816191a8f9c0cd018e0b0c0794085819e02128f8c015042135fe27983f69afb35fc6be83c4a3df227440251ed89ee12928f5c4bb0a8e12da8f4c2f50431479e27691e5897612d28f1c61323c3188430551df89da12ec25851dd8ad603e48d251db88ca0fda8ecc3b507720baa8ebc365057e0f1268ac62b0809344e68a8d1307893b962608ee4910f221c3ef51d18c4e47428eace9d081a38323b8c7710de5464e27b9192a3a713cc1fa51d18482089a837d06f0e91473e194825ca39b456483251cb894a472620584ed080d471e27683f6a31310a48c451c58026))) (q (q (ReplayFast.packedGroup 6 0x842224c1f311aa39644198f93118e03a400e861f000217ec13f820d04224a9c16a88dd1262234c224882d0d5e21647cd86a50e5e198433f81f31f31237e2ab84a691a703a430f844f251601f48fe863f059e234c02a825c91bb03a40f988d510663e4c30f801d04fe4a9c108820d116e237422786630cce0b3c93683690cda0bbc1a1826491bb07cc074827f11aa20cc7c9861f003a084446380010bf611243578f9b05aa20b442c86a50e5e404a46ac1f301d212ec46388df04fe3e6491981f30976231c7c988dd1cb2114c46a91191c4a10347ca8f990c4a102c45b80e911be09fc94684050916118c2ce92a58cfe1982946c0050dcb09a4133820d04224a9c1ae86e4a23307cc074827f0976231c46f8015041a093c7cc50138cc219b413348df83e63e4c46f80e891bb07cc25d88c71f2603a446e88df8c3a3e6c2658edc91bb03a400c827d116e1d54933821104d2099c91d86cd86ba1b3246ac0010bf6452a463c1f301d200042fd83c70c3e007486391190816113c224882f200a1dec1f98f950836106445e827d0eaa499c12e82c104cd22f620c841b081603a400e861f078e09fc0f98e591c4a03a410692a7045a097402083ad059a0b040688e91005a0314101801102520c1a419c0010bf6114c80983d68d5f12ec419902f105a1e5c16a81f309b61abc35c8edd1f2e408c2538f410a8e155c7cf83450e551b961c186cd85820bba172c59f0359080e13d80e9116e07cc8fd8299054a0a9c1778e9124ce396494692a51c4a03ac06888c911be4a9c00e8edd1f26080c105832d06560b9446e88b91f361b3409f84cb1f3a3c4c46a86290dc61b94282869309cd080e101832f118e22e407e8101117a23542cd81aca54f0844194820ca54b0054126820ca51b09fc074528b81d2113c13f8662a4cf09f400c8755065208428fdc0e90f7709fc133427b82ae03a413d9135000207cc2fd91fb066e0cf41ae833f1e8208447cf855d0032007472c8edd1f26114c81b844b0f7620da8fdc96d01d1417e00a823f20bd45c6015862d055a08aa8b0cfd5081a3f2a89ac61901d1448e2cb83c4a0bf08341b2820e99ff00cc204496d84f609a2486c36304d1055e150829481d307c40f98f5f01d2243431881572159257e1b08268844b1b8c37585370e1d055e0f881f31ebe00cc0128f6d1c3e055c206905f1ed5055e0f881f31ebe03a4486863119fe00cc7b6896d02ae0fdc40e8779044a08b40128e1f005e257c785505f83e207cc7af80e9121a18c48988e8d0bf633fc0198f6d000245c4227800508160f943088f7099ff03a40f881f31ebe243431880331eda00bc78584ed09ea3dbc34986ea92db07c40f982a11ebd24360f881f31ebe0a840f88f7503e63d7c07489371eda417c67f88b712da055c1fb88210f46448c015802f004a3a347858e1f0c5a499c1338225209e0b1c1a0825f0ce23ce485e863f036222fc48680390231448e0f881f31ebe03a4316822aa0bf03a467f81f103e63d7c27684f909e63c2c7b7802f2245055e0f881f31ebe03a449b8f6d19fe119489a81569a670cbc098496d83e207cc7af862d03e207cc7af80e9044a091c7b8495fa55a010a49bc63323f5245609f804291f3155c82f48e98a8634ca074c1f1116e07cc7af80e919fe0a7c015927d11d2087c113927f070243ba10fc21f04ce0a5411182c905dd23a60f881f31ebe03a414f802b0646089c3138f708f4b0a7c015862d251a43ba074c1f103e63d7c45b80e91e1600bc17f82f905424a9214ac26b06be099a074d2a903e24a2c7b68e8d19fe07cc7af88b701d2245427c8f75060218c417d87a505de0a54133927f059209dc90488bf1ca2034470f42cb8596099a3d2ccff03e23db448a84f51ede07cc7af87a51e7223a41af88ef8542099a474ccff03e209a4140836b1ca223e40c78ed08f4b33fc07c833d020f19e40c140e9821a4aa40f8928b1eda3a3467f80010bf606c479c815701d20ea41d9833d0616041c2268547030e19e61b58268820f07c47b68e8d03623ce419e8cff105e20b4802879722c213d40888f6f01f21a4c25a8183097606340838ed082af07c495340e983e23a340d88f39021a4aa49458f6d05e607cc7af88b70cf21e9427a84f91ede3dd407c8693096a0c0431882fb0972163c177856701d20a54474853f02ae090c90440e9916e0a3c05286e10a7a0f14074848f0ce103a647788d301d2055a3d2c3f70f4a046a33cc1f11d1a4aa4088895f126e0a3c05288d909224abc33c896ca55f0b4490d80ee8cf30a3c0f881f31ebe19e43168670926f07c495481f31ebe0a8449b52a983e207cc7af82a103e24a2c7b684ed25520fdc41087a305e607cc7af88b70c5a19c4135826707020d7c16582ef06460be49048f0b1c3e046c956c13f1da14aae3168676a55307c49458f6d254f11a474652a58c5a49fc11352a38a6a421a82fc44d20be12a2950c68f21994a7e1508226a53b0d143948269030e0db485081aca5370a84897529988e6102294bc327240e1c3c36c90cca52b0a0c949c33f04d14a4640a8831108d4a3e1b0817d03514a26319803325114a36113826707020c8c827528b83e207cc7af80330c6622dc1509289844e0c8c135838124ff49fc1355287871204bc942c5c103b933fe0f888b703e63d7c67f9283854218b49419267070a) (ReplayFast.packedGroup 6 0xefc0f68a8b154609543ae821d02622b7c0878d408ebb07ac0f48a8b03de03143ae8ac483333424009809319c2133c01b83b7077600641df83af1a8e33f46a88007000a07a40cc8a5f963609543cf81ef03d201b44f8d27d1a3d06666a883b707760efc1d78d4703de07a40f5879f0146057468f8d43033203140c187c30fde27c48dd8357057209c24f8c1ef03d6113c130809c8f3f22dc0f781eb0eb6468c80f844f219207ea267cd09012633f46a881ed03d6276c0f489f1099e05740af8a5f000a1e7c45b81ef04c2027422791a28f3f07b40f489f103de0314518875d814a347a267c1ed03d6276c1db8d09077600641df83af0126351c0098ce119fa00143ae8587099d1d760f681e913e2354445b83bb076e0efc1d783d5102640443bd875b0086028c1188d1f25023522267c1e903d6001c68480931a8606143ae856b00320eec1db85ef03da133c34b82f10e8a290434f8a6c899f024c0f681eb13b606643e187730f82213c3de87c70eba127c6a181e913e2001c26785c70ba61e7c0e2839301b11e7e0f481eb030a15ac6b3864f0a8e07b44f888b70146029c80d475d800e07ac0f480931a86060c0c281ed13b633f46a885f30bce17bc6ac84e314ce161c26081990f8a22942b687110e4629b41ad8734812734240098cfd000a17cc2f381ef03d217dc2f781ed166e27c43ae80a3012633bc93e8d30812707b40f48b3713e207ac4ed8cfd1a121d740ae80a30032001c00283bb076e024c6c18d27030a36646c48d6b03d207ac0c281ed13e20eec1d78d0314d204545289281060d024e684801319d607b40f48b3713e207ac4ed8cfd1a121d740ae80a300320eec1db8d2107aa204c40d877b0f3e010c08482bb06a607dc50e809314c6162c242819d212a03623aec0191b6e07b40f589db116e339c081875c99cf0eec1db81ed19cd465e3139196a44b36bc11451fb916e1d6c80f81ef03d6468c0ff844f219309b404e4daf8be6179c31886330a4136660f681eb13b60eec0f483b70266340c6c4ca671a43040c673c2e714812cde59b8cfd1b6d2cde00280071a1200640098b37006e33aa59bcb37116e0eec0f481eb077e07b46838d8915162a8c12a825f0c4e339c10e813115be043c3ad80a322623482673c1eb03d22a2c0f780c5158a02946964b37877607bc0f481eb077e07b4673813f006e35ac0988b3715162a8c12a821d018a36bc5624b3783da07a4673813f1ad604c401b83bb03de0efc07e8d9917162cdc12a821d018a30846d7c0a51a4d36661dd83b705cd3626808901f07aa04040fe4cdd83de07b4116803700c23372685d2251039341e07f80fd243d340e2f985ef219133f600d8d0899df0eec0f583b7077e0ebc0f68cef003a006c681825519fa337468382311546282407e82e7171533be00380050be60eec0f481eb076e17bc1df83af03da342c6d78cef0032366412a8d5104622a8c58d8a0902ba04fc07f8d891ae62eac0c290c902654646194832104514546300836506d2199a89ac019051608423d9c40d0f6544662ad84a8a20b16540d65087884a009c20246a98c8a0cb435482eaa103016402f849b221540e630691e0a027114c8c8493180be016429a849b0789237600682cd0582032246dc6090c061af4361836906520bba455c31f0a62051c291c8ab01b5147e29185e10a3d23661e583c90a6a146246ac3c70792178c2f0842a91a70c8c160821d04b91bbe18f86ee919f008c09d48cb8a7614cc20348c9894a231e81c83d491870da488248bf8c62418a17fc02f05fe08aa45ec4f5094922e63cf881a9067126c078482d8b4206a21d8c229070e0c841d848158c3e083a3c1c49101e5000600082a123f51b36206915087ff09f41ff46af8cda1eea224c27f0c32198a20ac32705dd0ffe357826687a31a2c82d427b898249ca103c5410a7a431a102c38713e9080e2628edc82333c4c07a8f4081d716e49514001a3f60a9c00040e988a60f4a000d1fb053207cc3668e590892119407480010bf63a442348f95054a18ac07580cf014e034471280271a2a4274205841b09da3e4c22983d310262054418844b02323c4c84d8f970aae0f447cf84c122863e6a08cc7a1004e03a400a88b7023204f413d8059049a0bba075d1fb03e6112474882a508d23e5414c828f0d9a00041028031004e3894075820311960ffc20a88d9040e02cc45f878303ba1de42ef85bd11b610cc46788bd08c5080e0f982a501d220b410186131f3120b6183882b064a230c01e88b8840f07cc78981150222232445c8325060d08160f984491d2211a47ca862b079247ec15282990d9a119407488b71a2a427429a910709da20cc41691f903ba4a1c09280f5248609ec101801105de18743098205040e1c1c19a483383e611242348f9501d2144c288830d0c32080a416c8bf03e611242348f95082a22dc4168833078910560f986cd1cb2124c20a88cf08a63e4a419c44903e620cc46d8433119e167c0c2818701f20d147cb85571f3d20ce07488b7210e164c13f86190ccd20b60f9844908d23e5431586cd1cb2119407480010bf63d040d88f1321363e5c8328559108a236c418856f0896114c7c9861f003a4202366c0e904fa099c0749135116e09f4357c2a50d5e09a2224c0e9116e112413e923b04ce09a430c86af803209f43aa92670d9a)) (q (ReplayFast.packedGroup 6 0x64e0f790471375057686681e9169e05740f789bb03da29841cc835703260d4c1ad8bf918aa32e432b8cb51b5600dc0fc8ba50d2e0ba26d5c1ef1376122406e879310f219ea0fccbf918aa07bc4dd81ed14c2253c45b83bb077e00d401b8039174a328c3b482010fae097c0fc86370d5a36aa951c739090a202a829c2bd0912414a946c1eb03de263c57690cd05720af455d8657161d1aae0f681eb13ca1aac3568b0715b204046a6528b8caa2d5293ec1e9219a1cac936873102c227643588b4b01fe49f2398d0cd24da2764395869703d207ac57a87310d621acc5758acd020249f62ae8d668e6307a40f58a8906fe16ac5798b550afe49f4398526d8e561a5c86681e903d605940b58af50e3616a41bb926d15320d3c399927da21e226a936c1e903da07ac4e786b10d662a3c5438b638202359a587c1e903d62c3c0af8b62a4cf0f4465b5243806e0c7406e8193227932de2f983bb0cfe1c32588d0cd162232da589d0cd03d207ac589522d86ee1d1a90ec5f307760edc2f780ff01fa0bac2728c50a3f709fc1324b41a0461e5c3ad4b1183d207ac5884adda19a07a40f58c871682058456e51c18c4245da61dc27f05e12d76232901a939b07bc0f48b5d139a029461d51bb8cfe188433851658c5233ba872c6930a1612e286ec2bd0cf5225e15e8489112d024e21680928ebb0c743ae4b698c1e1bd4322486387760edc175471790c61c5c38a8b6890c7218c5a750cd83d207ac0c38d849db31ec43ca8ed8a19332b43368c2c8beb16dc2fa41bba2ca1bca0c8c1bb09120af440683a7032206543c987af21ca06c40a241bb857a06ea5b2c2bd0a620c7c1ad90c9037706ec0dc81b5074e1e4c3d78b64a1930d6c2c68489057a14c418f880d0bba06dc0d9879521ca063c3c850c783d22d3c0f5909586fe2bd27bfc7af0f2614bc7bf4b218be607a418e831b16422cfc35b880e9ffb17cc1dd81e9116a229c3a386c90e161a5c3588ffca0a307a40f5837715e9381618e82bb006e0e9c3ae87931c091cd60f4815f03de268c1a685f3220646fc6c18b670d2e1cd445190478c9a19f27fec73516cd3dfe01c84871db30524702c18f01b91d7601b82bb0eba05226d8c6b7160d36660f781e9132e0af45a84d8983d207ac5a9816115e12bce0f481eb15e527660f481eb03da27640b089ee96cb43940c7814496232c440af8b649b07057c2c68b668f9b07a40f581ed13ee057c4f241c7821e0c5c3e681c69afb07a40f5871b0e2a2c4a5aac1e903d61c4c579caf316a935ce279919a849303dc00580070492189c114805f0c920c9431c4d6d80161014204840b09da23226b5cf7f1db11d9e3b384a69abf078c0f381e11312014c5454d598b72146a6a8c7b502e133ce67982311b6135260bc8d478b2a06aa6a1c5c103b1350607791c101e1025604a82e49a770cb435b870e9a630b240794d2180d6000a685c1f30005340e203848d081133f68858491093a19d2677c68b2199339e348872c99c7342c1f8472b8d1a1cec3954cdf8836487266bc83708991f8e00387e285470a8c14b82ee88bb006c22e40b9850a486c85083c708be006c04d80b9013d2cde30c928c9637105c83e4adf87a610d41f94ac58986129a551c3c7218d29b63cd87d494bf004c804471d8c9e155c25390510e3927c6311917693931a3439d8726938f00b406349c5854e44ba4e1c6250832184432349b3800e02624d8cffd07c9269e320842a931b13b482347cb83de07a447047c9877607a41d781ed006204c470281328f3f1e7c032806b1a011e7e67d80671a451aee147922c8d7318ac20044cf8c1e47821c7c38f00da34b21c7c2a724de099a119c40d0125070e15380c4832f07a40f680f721b90506153826a814718a4349860a812717cc0f781e903d617bc0f68005000e33f468480190026024c4c6897d1332028c07f80fd138226c427586b70d721aec34b89c713920c7c298835b0b1a050468189c502c206743b887c0828307bc0f4899903da25f40f5898d07760edc1df83af0266270c0888d6b19c635cc683822d046235f466f8d6c814707bc0f48093133207b44be81eb131a3424009801919fa001c00283bb076e0efc1d78ce119ae35446a380a3032e340c0a089c10b0e14b41c784cf0466070c2db89ca846707bc0f4899903da25f40f5898d03be05743cf91fb063a08cc1a981450ebb1eac86044cf8f921f2c82a87ab033e0e5c0a2438f871e0e440e2c7bf033d065e0f781e9133207ac4c68185138a05846a14141800a0eec68483b7075e0efc00c8d47002633840498cfd1aa2065c1188d49046607bc0f4899903da25f40a080070146335c0f5898d03be340c4e08587038a47ec1a9819f0f8a0e9c0de89f0838b024c67e8d09000a0eec1db83af077e00646a3801319c235440cb82311a9208b46af8627044e01b41568d1e833316dc1bf81c4832f07bc0f4899903da25f408789b3076e0eec1df83af1a8e269c3cf8255043a03144d680ab1a3d028e0f781e9133207b44be8133138604446a040939a12004c00c8cfd000e00141dd83b7077e0ebc0498ce11aa2351c26780370eba06642e78587243e34ec1a982b914be1e7c051815d01b242540cb4a5f99c200dc1db83bb077e0ebc6a38d5103d2297a0ccc005000e342400c80130126133c0cc875d99c200dc1dd81e903d6) (ReplayFast.packedGroup 6 0x2b920dac1eb03de05744c7819101b61e2c454879315da07a4549837503da279486686c9038e2c4445581b50e8e2bd20e3c15f03d6057457681e915260dd40ef82930b0a0e9c1a481c68b0b07ac86681e90e9a2bd2149c1ed03d605744f2831b038f064c56c415f832207ac0ae8aed219a07a4549816706ea07bc4c78b1302be17142c4858521e62c1c0fc8af50e52071c2e380db0f160a4c45485ec8b8f07b40f589e503de263c45b803915f2468c174c3d91bc10a4e0fc81eb02ba2bb4589834f0e9e07a4549837503da27942f983bb03be1e343c9889d074e1ccc18f86970e162c420e3c15d03d607a454981ef131e029c58180a51592433457a81f903222bb433685f5241a2c3a065c2a70195057e0f5815d15da2c4c0f490cd02be071a0fcc1e903d64334589815d02be2bb20e3c1eb02ba2bb41a7874f032207a4549837503da279486685f30776077c39b889b114a229c454913d063e0c6c5888ad915ea16dc3a387750d9214b46d8870a832307ac0ae8aed03d22a4c1ba81ed13ca07bc4c78909219a17cc0ef85d90b9e1214244848121e62c3c58186590caa2c4c55e81910e6e229c89e831d062e0c7c5558ae5162218f43349296832343340f481eb02bf1c5457a415da19a05740e3815f20a206420afc1ef03d243340ae815f134607ac3a9874f161e2d9c32a865716b6027403d8cd4838f07bc0f490cd02ba057c4d182bd161e07ac15c8b250cb22d6c03d865716261ca438b90a11a3906460f490cd02ba057c1a687cd03be07ac1db85ef0322171c2e6852d0a6214bc5af8b1116b22c8457a913d1ffa1c446be86b10e8906460f490cd02ba057c3e681eb03220c5c18f831b16862c4459f8af503262c4c6c18d7d10be229444d88a9038e16bc5b086dd196e1cd458741c783de07a4866815d02be268c0ef877509121d1c58786c9196d064e2f983b70bde440c3598ce70e8906460f781e9219a05740af89a3069a1f340ef81eb0eda44f440283a70fde20ec32688a720aa3dfc0c88e05032620346c1858b21e619548298b0e832743340ae815f03d20d342e2867b161e064c58987170e6d064e0f781e9219a05740af89a3069a1f340f586570caa2c945ad807904e643dc6838454832307bc0f490cd02ba057c4d1834d03d6121424490f3161e19645928079249d057686683bb03de07a40ef81eb075e07b44a78b4f14c226ec0ae883d10c62c443a8853103262bd41bf85b7032232d40fc8cad0cda19a46168cef056a02943b681c70fe62b741498213061107e60ef90cd03d22d3c0f789bb03da29844318b110ea214c441e815d03d62bd41bf8191196a16dc0fc8481014e0ba415c8bf90cae2c4c2c68775114a1ce2174c76d101a1dcc0ca80d8832707b45308863162214c43a8883d02ba07bc4dd81e9169e43340ef81eb032632d484a8190832707a45a790cd03d642544318b110ea220f40fc815d03de26ec0ef81eb032644f417488a717f201e468c809d0caa2c4c2c68738832707b45308863162214c43a881f902ba07bc4dd81e9169e43340ef81eb05722fe40c986591626329c57a858d0e7212142db880a90c720f40fc815d03de26ec0f68a61219a17cc1dd81df218e218c66c870f20a632d4429863b174a018401b8cf890c74334863883d03f205740f789bb03da29840f48b4f03be07ac57a874d10c632d415e8191227a173429688a7195e1ce43588cb890c718544a79266907b07e40ae81ef137607b453081e9169e43340ef81eb07420c7c18d8b1118aa2bd42db883d0d661adc5898caf0b1a14b407f873910fe229403c807b0eea2fe487984890cb232d241ec1ed14c20c7c588831715ba253c2f9925a83f307b4530894f0be61a5c0fc8317063e2b7492d8b1083f31a5c0f68a6103f203f44318c5483f307bc4dd8b6517f20ae40ae90cd03be07e42ea85cd21ee1f1486383a683f30edc2f7869703f232e43a281ef13762d945fc8079057207b4530894f219a17cc0f481eb0bee2214651883d0b9e162c2c390bb21e632bc01a803707b22e9421884e10d2a18da41ec1ef137607b45308b6517f22214651807905721a5c0ae81e9169e43342f981df21ee220c3e087c5006e1eac5d28145101e06cc5888751074d07e60fc8b110d3232bc34d8c5503da298418f883d03de26ec5b28bf900f20ae434b815d219a17cc1dd83b70bde0bc427581f507b209cc6518f7f0fe107e634b81ef13762d945fc82b903f232d43a7815d03da298486685f30776077c38790c710a618ec5d28ca3063a3dfc1d3483d8d2e07bc4dd8b6517f20ae40fc8cb500f207b453085f3077607ac653809d107a2c4438788530c7633745d2483d83de26ec2428b6517f201e415c86970be60eec1db85ef0d361a6462a8caf05e213ac0fa83cd10792d9634b81ef137617cc1dd83b703262c4c17482bb057a2e9465a885316221a6c8528c5485d3064c58981ef137607a45a781f9196a1964653848500f60ba43b980d9014a029c86442e983de26ec0c98b1303f232d432c8ca700f607b453083bb076e1f0c8628c3b18a907e62c6874f03de26ec0f68a6103d22d3c86685f303be07ac5b284891622431c33e887910f619343c99243174a203c6518af50a5e16dc42b419382ba07bc4dd81ed14c2195c32e8cb5194e01ec2c581930f86067c0fc80fd18a907e61dd83b71875)))) (q (q (ReplayFast.packedGroup 6 0xc7c3a881e9090a2ba432c8ab105722bd41bf8191036906ce86680d302c2071c0f781eb131616ac0a189d9063e14c43a881e903be06dc2428ae90caa2bcc0d981f98e262bd20d9c16103d607bc4c581df13b216ac0e381b7090a2ba432a8af30cb22af401b82bb036a1cdc0d988a10f56051a0e3c1eb0afe15f4579865515d106de01b82bb01ab03542ee879501b506d60f781eb1316077c2e7848515d2196432a8abd15e644f44538736832707a40f78997219a07ac0da8d9905722c9432c8b47090a064a0dac0d303d207ac544858103de265c0a190cd13b20c7c3a881df15ea06440c98485091212045a38b511692196432a866d164a2bcc59783570e6e0df48f74193a19a034c0f481eb15ea06442d48a890b02050c4ec85310ea217cc2f383bb03be0edc2f783af03da1dd4452885f15e61d14673872d0d2a48743c8810d061614744374191876e17bc388874516a9057e0f481ef132e077c31f815e82db00e424381679db217720afc89716a105760ef88968287034c86685f3077607bc0f481df03d607b40a181610b0205944cb89ef16a6057c0b3880f0e1e214c5a2815d16a214bc3a9867d10f206443ba416781a643340a1816103d205945a9858103d61a5c93e8af515e616a45aa835b0e72226c454816707261d220b3c69702864334069816502c207a45a9927d15e60d6c2c087391146193444d88a903d62bd45aa85a902be07bc4cb85f30776059c1c887470d921c3431e815d0cf62d420b3c69702864334069816502c207a45a9927d15e60d6c2c08739114e22940f58af50e9a057c0ef913d02ce0dec56e416783d2242c0f689ef03de265c2f983bb1efe2d14320870d0db64a5a0afc0d3219a050c0b081e902ca2d4c0f689ef03de265c2c081eb163200dc0af86970e5649f457a8af316aa0d6c39c88a10f5621dc5a586b7166a03f46b3415fa19a034c0a1816503da07a40b089ef03de265c01b82bb16a6242c2f983bb03d61c2c387862302ba057c06e807900f62c945a3865d20c22bcc36c86d70d221c5c43781351b01057e0f481ef132e0eec2f9870f02ba07b44f78037057617bc3c787930f56209c43c88770cf62d2c5a8863b168a14bc859415d8912121c5a8863b1689050e06990cd0be60eec0f781eb02ce1cc4387815d02be27644c5814302da12242438aef0c762b9a0b6c1ef03d6262c5508037057605b406d414383de07ac4c58aa1006e0aec18e81e915120eec2f9870f03be0edc0d881b70cfe2bbc3a9867d20a621e443d87af0fd2050c11c81f505b60bc4566416d83de07ac4c58aa1006e0aec0f48a890b560eec2f9870f03be17bc0f6878f0f261e5441388790cf62bbc31d806115ce334c29784130bba0f342bd84eb15d5057e1dd85f301a61cc4387815f0d9243340f481eb02d6064c0b6867f152905b60f481eb219a034c0b581ef131219f443888a915ea1c6c916415da19a034c0b385f30e620574407816d116e07bc0f481df03d627644c58a8915de2b9c0b485ab0ea6122433e852f007221e44008775082615f42bd903c82db034c86688b703de07a40ef81eb03da05b40b58989139e2a545458753091219f4297803910f2193440084130006206c0c988570afa470a0c9c0d3219a07a40f581918b522bd20b3c1e903d636240b58a9682bf034c2f983bb0e621c2a0aec0d30be60eec0f5815d15e21cc4429415d81a643342f983bb03d207ac0b58a9724da214a069d0cd0be60eec0f781eb02ba2424576898f02be0ae415d82bd15762aac587865301a62c44429863d07a21c32069c15d02be43340f58aed03de263c15e8b0f01a60aec55582b515920e740f48a9303da27941d7853102ce051c086810f10562b920b3c15d02be4a3458981eb03de263c15c8abb219a2bb415e8b0f0cb22bfc2c483990f5222740fc873681ab06c40dc9007028d034e0f581ef131e0aec55582b515920ae455d81ed13ca0eec1df8035007203540698af90c7e097c12e828b055a33ea0afc1e903d6057454981ed13ca07bc4c78aed121243341dd83b7077e057c0c881b1036a0e5c1a5834915762b640c98b110a62059c0a38035006e00e45558af90402097c17886ab0c6d059e0f5815d032207a45498aed219a2bd40b381b906ea443c3d341b583d207ac866815d02be06445498af50e9a059c0dc81b115da0dd40f689e50be60eec0ef81b5038e2c441498803218222a43d58747028e1b24296870b0d622c1a0e3c531063e201a0dac16703d605740f48a9303de263c0af8aed06ea07b44f281df006e00e45558af9036a2c443a8831f038d059e0f5815d03d22a4c8668aed02ce22dc2c2419183d6057457690cd03d22a4c0b388b70322161657a87190ed506460f5815d15da43340f48a9302ce07b44f281ef131e22dc0c88035006e2aac3b487d70b0a0d2c1a48abb03f62b64848820121de349a2c2c1ed03d605744f2815f03de263c0c88037155600e457c81b516220c7c3a88aed03d22a4c1ba81df038f200c45481eb02ba2bb40f48a9306ea433457a85b70e9106d60f681eb02ba27942f9880f0e561acc3588ad916c62c1a0c8c15f032207ac0ae8aed03d22a4c1ba81ef131e17cc1dd81df01b61e4c0da81c716221c2c14991030e562b6466d8349074d071e0f581ef02ba263c0c881e9152607b44f283bb075e22ac086810f0616) (q (ReplayFast.packedGroup 6 0x217e1c18936905b0d840d447238e46217a332c665013e0d8c416486389fa232c25a485f86c61d12429c02f05f234cc114484d870608aa41ecc491666044451e482b90562cf40878a489057045408989ec901f291c0888b3a8ea3054c523428d8ea23a92143c28d050e0bba405c85b0d4520261508574900f0a541774801823e00423fcc2a102c51fa60f8886d207608c48c587390f0d1f6e20683d48f9b13cc87e443b8bfa21b43ec903107ae10ec00147a58062108428184068f2b1f5c0fe4791a0ee09c23c7c78b109641923c6c53d0e0d1e2e03780028ee734f42658d1e8ebb13fc25a4759a1560f523a9c01320691d4616f8e788e6307c439884a48e9f08c48c582170e7309b467b47378b1e0f1239ac1f11022430c81847338fb6129220ac3ef0c8210541ce47319082404433e83d68e57009c21284068e330f5c21d84a68e2f145c274c031080d139e27485e909cd1bbe1a2872c8dbb0a3c90d46db80de433a35bc60d1d451aae685886c8d53111413d467d887210f43b3465d8c9e3aa2322c5570c9e40c2320c281252515c62b880d28c77042c84b818d21c118e613b829904cd0c4603683108c6f1d34895421f83de087a2fac06f22ad17b63a6888c82bb14b40ae45d983ce1d722e6c0692025171e30286a88b6f01b48b145ab83c242221dec58b077916261a492508b0b07c43b442bd8ea21e420d9c621036505b615e816c8aff004c8584223853a088a2bbcd3124bd15d694489368aa3004c876415f8d66057a2a5c62316d1096e015915284b3096c1dc82588a6309fc59b44eb81ee3802244c325249912163d29170890316e492b445583d24a0a209c06f24c10fbe3489058873b1a44931439785424aaa1c9c62b23790e462c6885e86eb0cc4429435b870e20aa0b1c02f02c502561b58094869f14f469d41978062065a18fc63319fd0bde312908685d3186489a42bb8c661d6215cc3332481081e1e38206855b127492342938c2e46aa145c3330c71080630f91fc8123166c04841f98982474c2799044838f151c27684b8836f0cbc0aa41b5892203ba0d9c67f0c89064e30d84e483230eb41dc830682db122406c90e721b905ae2bb85df0ae905a6262903082cf13e41fa41638c620c14115415f86d20cb40a1c7450bd21c3a06dc5930e89035e1b187210e8903560f2831b1009034e0f481eb219a2bd40a190cd01a603540b281e903da07ac0b589cf063e14c40f789890ea2077c38d85a906ee035c54c857f069e1cdc45288a70eea44f4242848905722a3454a86591649035e06a837701a616a438d8143219a05940f481ed03d605ac4e7831f03de26243a881df01ae15f454686550cba2a5459282bd069641ba06bd0cd01a603540b2816b01ae0ddc2d4871b028607a40f681eb139e14c43a881df227d035e0f581ef03d226242428489151a195454a40d582861d4406990cd03de07a40ef81eb13b214c418f80db0d2e03540b08581132e2bd42d480d70072121c0b6815f0eea0e6415c88a50e722c9432b8af281af034c0f481eb219a036c30a872b01aa05844858af50b5207bc4cb85810d2e050c4ec85310ea222dc0ef8b4501ae12143ba855d0ab210cc21c88911bf62d24377868f07de182c1fd8dee81af034c86680d502c207a40f580db15ea16a40b185810d2e050c4ec831f0a621d445a380d702be195443e8af282bf07a40f7899703be2d446cc848902cd057607f80dd8292134442687a881af07a45a38b4503de265c2988751116e17cc2fb8035006e2c648d1815f01ba10c444483d9109a2d2c07f84d081ab036c39590cd01a6276445b81ef03d207ac4c58a8902d2035401c8ae701ae15f42bd855115d2468c1748aea81af034c86681e903d62a240f7898b13b2036c57a837f0b561a5c0a1831f0a621d440ef80d701ba22444498775227a12142448ae915de196432a8abc81bb0c7c29886f281af07ac0f7898b219a034c4ec80d500722b9c01b8aa103d22a2457a837f0b56050c298875103be0af415a80d715de2b0c404863f0ff2064206ac1e903d6433406d8af501a62a242d581ef13161a5c0a189d9063e14c43a881df01ba057457780d507320ae455886590cae2ba49518af281ab07ac0ef89d903de262c0f48a890b560574577837f01aa12140da928b15d1057615e848901a903760f590cd01a615fc2be8af315d2197413440db83de07ac06990cd032605844c5816913b20edc2f7815d0afe15f42bd854b15e62bac3a280db006e06cc55040dba19a034c0c9816103d607bc4c580dd15de122415e814313b20c7c29880db0362051c8a087ac836707ac574890303de262c45b803903662b9c8d1863707b21a546e940db83de07ac4c58489057a036c3c988790cf906ce0f781eb131617cc2fb80350072352c573415d83de07ac06990cd032605844c580dd15de16ac0a189d90a621d440ae419181a643340a189d9063e0eec1df803504ba234c1098add021e0bda06ec1eb01a643340c981610b56050c4ec85310ea207a40ef81c703662a840c885dd10ae1dd43ca883b114a080455880dd15d219540db81f915e508060e381eb07760edc32b8af306aa429456640dd83de07ac4c585f30bee0ae403e80dd08aa00d401c83cd15ce18fc21841b7838e07ac32c8655157a1cdc579419181a643340c9816103d607bc4c5814313b2) (ReplayFast.packedGroup 6 0x11860059281053e15d2095c12b08c120a636286bd065a49623b5c1f3153118ee037876a88eb18ec0b1894f24f6170c8fc41f184da098a084c1090e6218347ea4109821211d44f2810908ea2cec30a8a61105207c43b3447588ea04243068b3688eb01bc5588474929f49ec31d80c302c511d64148109129e03dc30a8b49095a11d47354ab1898630b44144475899607c423a494f82b603ec24f810915e920a641486191da120a608488290c32262a414c109105222ae26188a780021d9a414c61911551c668088717800220a2354c7190bf904ae005812a8c770c1428b863b0e2d04ae23b82a7227604ac066463b845223a409a417b83e640f2084c61902f60424657417b8c3205ec00080f9021217fc00580071e721e2c30a881b129e0f5c1ea844f08a6102c31d8e508ccb0d74175417b821205ec30c8f6e8c771994202446196d22d6222cc45908c112b616f84cb0c7511d63b48ab082132bb4256847500de042223ac47515de12b40ad810d16b239e231dc453114d04262658ae509960b7c0f8800b000e1da4001875b207a1f5c40d8797089e345c1ea81090c7608b4205813d027e1aa223ac4ad15da07c4690806b103611d45a881f10eb61e5c3b487d70016001c16f84cb15ca345c81e83d5021208b4118844f081604f431d86a980be382a23ac1f1095a01ac3b487d70ebe06c457785ff165e3b7423a822d03f609b43544b2f83e212b4035875b0f2e1da43eb875f1a42206c0d88aef15da17fc005800705be132c68b83d5021208b4205813d027e11d402f8e2495df12b457687311dda01bc26581f10e622b9481e87690eb639a422787d70f2e18ea256caed0d2e07d40bd810d0e6217fc59782df09960bb45b28b6704262bbc07c8ba50a1612b47aa830d05ea311a5d2c00b080e102c90f82311c3a1cac59e4aef9e9e2cbc577873116ca01b45b48ea096cf05ec5d280f91b0a2d9c7a04ba582f636ec7cb8b678e6220245b24aef89960b7c0f887690eb6403481e87d70f2e113c085863b00fe2bba5b2cf4d01f23f4a5a7c13f02111aa60f8806b20961edc0d8826904ce0cdc147817500c610cc21f8b6688eb002c114822705e62e92237c47508de0f120bdc00102f613045a787190d5217f25a7c00102f613045b2417b8c2a18647b98ca700d22d3c57684c10c1a01bc35b87310bfe001c7368fd51ea24284142921b1ada05ec05f8096994f2bb426081f116c92d3e5a784c100da00045b2ccad20792d3e30c86151ee601b40f8800310962d3c26084a7207a10e439a4b4f80da07c45a780030c2a2d946534cb788a60f5a65ac5930add30b60f88c2c8e331f644248718995f1cc47b64cad800619f44364ca78e623f5a354c67d0d51328e0f8876a98ab00040014b4f89862d3a288c5112531312687e87d9239130ee0038d0924de21c2616c00316c92fe63db8174974b0a3c8eb4b6980160504153847702fe03325b3c5ff001601b48884b658bfe2d8e0058b5e8a031404211c423080d2d7e425881b23960f525adc4f721f92d660058477028244ec15380cd070a350a5aac4210a02101a398c6190e612d4e000876a91573dbc07b8f0a8e631cc43068f708e631cc44558af58c1a2d1a455c73103e218345a88b3711562bb2398c7310c2e2bd2398c73116a207c457684cb0c1a2cf40378ae520961d6c81e8e6d0f36407c55e4b518c1a3bc25a7c6151de51cc627a81f115da185c57a84c10e6211025a5c4c5094d2d2679480f71fbd2d1e79380f71fb92d1603784691a42335a5a1c3270e1d2d0680e80c504d6170c59fc38503b12cf67a880f91fb92be657c80f901ee3c2259dceef01ee3afa59bcf2701ea3d4259ac4f522712cce2349015113d110627a8440965f3bbc07c8ec691430d0c13544418bfa208c42488a1095211043b54b259076215a590c43f09512c6627a906493b3056c4ec4b13854e486a588c4c11b69229e4539022961f0cdc0a04b03800240f257ccf2501ea3d3a57ac60d1f952bce2e181d895e311948e34aef9c9a03e47354aed8c2a18347f24aeb8a6a017a574c59f034d29862618a6095cf130445e4ae580ce07c416f8b4094db29b47944add80ce000a566c1a50cf30d8433c4ac9898a22f23eec53b0a7e1542059c0b30fba3fea561c7e11ff5199614290a1243619b43324abd889e18ea558d03d20961f5c227879b0c752a8690981fc953301ac3b54a95800217f2549c35703392a2e1158323044d2a2606f809694db03d47a94a6189823bca4f2cebf01ea3b1a17dc2fb0455276608690669317262c79c49bb8a0a0e724cbc13d0211262e07a8f0a929f3dcc2658ed092170b7c262890a8f2b16143ca4937a2aa345a485c10914da345a481c797203e404493a863a91a7103467248b9a076345a3c7c4f50f1d06de06f800b000e06da45bc40d07e51d9e2ac806f0ecd22ae2ac806f098a1d9a0dbc551036e0172453c8b907ad22960a880588eb310343ac48a389962042450c4f507ed18ee00382df0c75227684b826d112f0a9c1334893850a376a448c5590f16212c251488d89ea0fd20a8c15102aa150c02e48898a66138a442c5df0bd2146a441c0970136167c0d4446188c20f1243fc50d080d21f61188e0e90f70e1c13548798016001c212805e90e307ac0f780968c6f078431b486f87020bba42fc38110bd218e30085ff10c5))) (q (q (ReplayFast.packedGroup 6 0x12da5b3c5410e0d2d8e31584730cdd2d263068b4896bb183433f8b598cc6197c1b685990e892d5634784db096912ae2c784ab111103ae075907c966701a4229844a95df126432f40eb87d203ac25b4ab18b760f124f2d07d07ca14cc8914869830616f40c442218c5e33ba10fc221043d17b62d785ec8447009411147cb80da2cca0aec58702b916ae3a685aa8bf718542fd47a5804a2ac2090c62502411c0631287008dcb1864372479387960f02280c62f0a011d9e31690ac8e5718945aa41b38c1a06ca2a8c0210aa1194e00b908e8aeb18943d2455b8c4a1caa242c7cb090903663c980d888c30f2480c425ba262096c877802b070245aa14cc29905dd0bee65a87268553194c338424f8c2a42120fdc73b0e4900ae318802b053e4a0417d81fa848300642ba423f8056189c11f41fb84b60a7c154927e80071d9c0018b370ece000c4f284c3049e21a42ad810916b2171c27984a51082407c80883d50816188400081fb04821184261843b15de342a5adc73b0ccd2d660848b51801e43625a4c67f0c852cd615680c894c3114c73645fb8e7617ea3b3c8ab0002156c007876714c2495477845fb850a199a2f2c27f0e761982220c00f24a9091e8028fff07e633dc10b423fa5020a7c877825b04ce0d0c123904e8447417c472823f0bca09d41114003966a130c22085fb000613d433e914e966b000c2ad8441166a3bc400792551de52cd62fd84c10cfa2cd2220c00303e700042204003849e3bb40f985fb15de000a0f9c24f1dda130c0f98fd909ee2b9e2528add90922a520f9c24f1dda130c2ad8109001e07cc45f8f9483e707cc21d433584a60cd22fec00115b9156e2ad85fd15ce2d92577c4c315dd1fee3fd833a95df111421e8aee95cf17f477b84c3049e3f6c27a8001215219f487e4a6d8dda19222fec5fd118f130c322c0010c8907ee084800f0c42182c33f86470c8608b468b81fb14da09b4353866090d33d3407a8f2285530c04154822a8447088c17745fd821217f47688d4d0dc917f60058ae71dea17f476e862d10d20a840ab826b1a9a2d222fec55b118e279427a864f13ca0bd400081090bfa21944118fff1de20fd410c86210cfe33da573c55b13ca231c084800f22ca18a477984c115ce2cd4420844f203e40441ea8ef1081619fc32392210cc52d261a0922e965f102c446498b89e612922adc55b00023bdc26187668d530f3c1f684468ab7193c354855b0002262c2ad800f19724084779902f223213cc77a90df1de1262e261903090d3002c0ab82a10c5a09ac434822a8d531aa4463c24f1dd921e615391ba90d30e041a34735875e0d1a354c55b158a40bc000864f204117d633f90e8849f127c315824e8007000c230c4c31096206c4368ac508720f5a127c4610bea043407d824f0d52130c5b1812b0002000c0368ea91d1a193c39a46a98212003c84290b919a609b45b1903b025621a403686a890d33a9484b8e8c8beb17d445584608beb1184000824f131617d45978b648beb2d8c81d8b670212003c305908514da425c136826904ce1c84336866088c311840008109001e002c2fa9085118e3bda2fac00114c23bcc2fa812b10f239e2230c46113ca04240078b4909823bcc8428ef70c9e21a25a4c4611dea279427b8001215219f443489e4957b0a0c19e82688d5300045a844618212003c67786a90002418c2308abd0c9e155c65c8b491f352af65ad80a116b11186084800f19de1aa466984c320c611845ad8557158a21043cb901f16ba01b40348ea51d1a38fc55e827a96bb193c5ae4b5b80023aa40368b508d530424007800119de418c77b8ef30982193c3548b5c965f193c59742cd859a03c2434c00102123bd44348b5b0aae130477b8cdd1de533ee2ac884b106e47346d34431893610c2120c00f0c16262c59b8241023133e633f864699ef08b48fa4ce586460c22463c64f118d3376007908499b71cec3624aefa1262b1243cc06d0cfa40f208dc13f02351ab63908666849f04241e6800f000e1b9413f8cd30c1617bc2fb821110e2118c356866682432bbc395824f024221e2463c5fd1092231a66cc8492429231e832855900de231a37ac68b0de9334e0038cd299af09fc4774cd5850a48d23a8c10d006a04fc3a84b5180162d42669c6e504fe0edc1dd90ea8483002c003867f04812d460018b50994f193c7c745f5801617d2288c62f0a212d766538d6c918f13b45ae84088dcb001c13f86e48beb231c20585f49973130481848c78982231c5884571875e17bc1db83470ae111d6317800b01ea11d2657c2eb04fe0842656c64f1dd1329e2ab8465234131263178b5f801e418a37ac6f516be1afc2cc84e2988f01ac0d883ff20951c0621087010c852fe603581b117f2412a399d18509ee1cca3f9c8b10fe60a42616c7b11169171e7aa80f51e550ffe3d1811c876334a41ff8e3c84830ec412083b70b8e083a5b1c4c316c52ac64728ab0974b01b40348e3c96d31ddc45a4b67898635b25b2cf2d01ea3d5a5afc6f50d852d660958ea896a3130c5af4b4983e62cba59dc6f50dc12cbe261800b189217f2577c24f084a2bbc43c473d8d861afc39e84e295eb003c8cc4aef85161922558d05f241608fc2f28229041e0afc1c3919105dd2a66120929e87634744120820f076208324a7c69520b915d61ff827d10e1) (ReplayFast.packedGroup 6 0x78c0ef81e7006a25cc4bc83610dd21a94191897b011e25da023c1e503c6079c161829712e605dc0ed85df1059011601581e503ce07844ba8045008e02340f2802b03c607844e7836103be1ba43528327064627b44f480b313d609840f281e113f627b42eb85d1073e03ec4fe8d0506aa429c37940fb83ca078c0f089cf0bb6175c1d1839f0b42195c0d589f9225e19ec3a288730d2e1dc2059c3a3073e0e6c01a808f83ee09bc3f687e5047102360f2802b03c607844e7836103ce25d41d1839f0736077c179803500e2037c072808b24361ba435289eb051e0c8c4f682e904e227a43f681f70fca349411a806d0165012e2d081ac808b079c01581e103ca25d40ef81e3139e08144f785db0bae0e8c1cf89ff214209a4022836b064e0c844fd89ed009602342d086570e8a27e434b867b20f21bca046c1e103ca0c9c4fd83210bae17441cf839b13fa341438a81ba809707940f181e1139e0dac4f785d107360e54388804b13fa1ca41aa8d471136056c3fd404b83ca078c0f089cf06d6176c1d1839b072a168432b81ab13f2056c33d864d0675011e164925c808b09ac13482c306d60bba015c325008a0e2424481230bc20774183802b0615011619281e303c2011429f81550046047c0238d83009623ec0084053893a32e2027c3ed1bcd012e2cd8053034e06b41b08106808f352c048859b12be4912022c12703ce07840228007002e004c027804b1a96267c4d08999159a011c02484b3220a05f4083404783ce07844cf8d4b002e001c0468595196a011a046c6792489011e0f381e10b3e16544cd89a3079e12846e8404583c6079c0f08047133e2a3c4898045011a0c94008811f02aa17a42f881a7035a42341d483b506d6098c183829f01dd02360f0804703ce267c0f18a8f064a014e072808b0dd209a2023c04701f6049c0c8804907960414093805301f6011c0c88049022e0c940f181e703c2047c0aa85e9011a01441ad8989105a334c0d4408d82aa17a4145800b03c607840a8875505da02340d2808f152d06962f4882d011609a2047c1e303c2357c5438a8d0d3a0f3c6ee408d83c60784046808f152e2a0c5438a850d3a07dc6d44191864a0f1c6b64053808e03ec093832500a6045c024880120f9045e1e580f9020b004425a8b4d00461a4c1864053808e03ec0f181e703c2041402483cb022e262402880530322402408f828b034a0924324821f8c520c320d2cdd71bfa132c6ae419183ce07840f18117131201440228047020a0c940d2811f02aa17c407782c30322087c11341a583ce07840f18989008a0f2c02380fb024e230425a84b30d26480c8df829c822f049c19281a70bd216540aa811f0965041683e83e908162ba46af4049809237446ab84cb1be901260248d4f098a3772024c4c10986358a023c1270c0203ec08284b50c060c940ef81e703c2004401380230092011c022828b133e26844cc81170c22192c0d2899d07da378c6a984c31b9906963368687040a201a08bcde71af613d46f841058bfe049c19281e503c60784179800b023e1cc40aa8543080e06946bb8d531bd6187c6ce82df020a045c3cc40fb824e0c946be80fb0bfe1804301860f0446002c08f81a508460552111c1e703c2004425a8045133e35746eb84c31be1069639881091b9903ee19281e303ce07840d283a90446262447d80450022047c14580fb06d244a418542238cf2069619281df0446069411b827d035a17a42d081550d8a008c83d423783be088c0f181e703c2092c192823706ce1ba4850436784ee039404d427d83c6079c0f0824b931223ec6b341a583be088c19281e303ce0784173824b05de1a941c3827d034a262447d8051201233f4106427d84fa098a0d2c1a5220a062a14ec1e303c22a446af8a8f152e2a3454d83cf0d96377a125c27504960832111c325023e0a2c07d82e70446064418386a510f503ee361868f0d1603ec186830b053a0b961a0826a846f35f434b83250bae0e8c1cf81e303c200d41b388c1023e055414585e9132201440468a83152e1bcc44787e7046e08e410981f505ca0b9c361868b06190b961d48306811b02341728abd034d26466be86971b020d9c460811f03c6079c0f0898900ba02541ad826686cf0c942eb83a3073e078c0f381e1006a008c0238045051626444c489a5012a08344c986f3111e1f9c11c81f7132a0d9c17348c183c6079c0f08d89002223ec04688c09b13078c0f08d83092e118c2cf859d11f640248858cb90cc1360e0f381e1118200426c0c3251003079c0f0805300ae012446088009afb0c941e3861b1adb41f40298057009220064008150822f1e8408b4d0583ca078468289ec9acf011400844d989b232d26a5c1e503c6079c0f089cf00962622437c7ef04e11a96190886e87231a0c9354359898a345c84b902302161a9415b835904e241cc1c84d4385560bfa69dc12b002120f6312860a905720ac41e4299854a0a62699c5590aba3fca694cd1d1e7e155c79d4d1d8aba41aa68cc02f0261205600e88149a0f341c7dc855d1e89341e2ab85591e911ffe2c885728c9b19343ff4cff99fe3e847d284c51dbd33fe67f8ee51dc533fe26584c31f692bce0628af30191200e1a4880299ef16840d54cd386d60992401c319100532e616880ee81d71a3c00584b5000a186c0754cb58d1e)) (q (ReplayFast.packedGroup 6 0x22460018d128f971f2c447c1ef03d6342404ec28501391f2e3e58db708a621ee19d883110eb372c327844b03d207ac2a38557030a03e46dd48458c9e23e2400c4f50fd91f2e1d783b7068e179c2f786498ae6034a0b9c0130c9205ca3e4c00910e11e3e25d92228ebf0194362c4531605192612588708577102c55142a981fa299a104c3bb0be637041e4862523321b1438582a9080e00142ad82bb076e0efc175875f0c02192412a827f04111d7e1e4862520c11b1609a83bb05520aec1d7830707dd0aa66e083c90c4a183409a85f30bce418c362408f84fe023a0e1c1ef03d20aa401081c285531b6c15446d38c4a0f2409a85f30bce18448be90d90d8b1e4c28e445180d2075a154c4510552003411942a9854e099c91f8629055111466758db903de07a447081350be6179c290878f0fc20af422887291b59114615e81ef03d223841dd83af026a0c3c6e481ef03da13e44da8a591b5a00dc10c42bd826a35ba119c1ef03d2070a0dcd01f1a2d065e03381d6812701c42f985f70036024a0cac4ed0fd905d6432821682e707bc0f58013013104d609a8d0902ea36e40b98d090026006c67582331b6d05d64478d2d00da07a40f68197006236ec0ba81330d5613b443d8d8482eb04d4684800702e70a1443841358bce17bc034813501ea03dc6a68d851b7615bc2ac80d3066e10b209ac135111e34b209ac1730a8e01a42f381ef03d207ac2fb81ed014205d46c281830d560d140cb8dcb1b7211ec32784690f96113409a8133105e0bcc0178023200a3ffc6d68ceb0432034440083f282eb05cc2f385ef02b615bc2b98695079640e46e0417380d204340f781e903da034c3cc83371b0a1f246d6802f1a320c14470813305e6372469684ed0ebe065c6dd855920ca210c42288750f6a20c481b817302ea06540dc82a10d8a1194223845100f61b4c15e89868ebf07b40f487c91b5a00bc09984ed03de238469680690ebe36e2447c1ef03d20a9c87d47c984261f246dc87991b0a0ebc1db80d3068e0cdc03483bb03d207b46a68d0b085a20942ac8dbb234a143c2768309113e04c40148d2c90f715643f6420987760efc10882090c260972439cd8b1aaa063c688486d9b6608c46d24867a072380a432c1d70fc1201e3f68d36900300f44c047fb83ae2b0a3f9d00505151f2e27681970f9636e2119c5f30bee0fac11947ed8ec612a23e6caad13a6040455b442da06e1ed419d4233885a08ca379c4690de60fc23ccc1e903d606121efc3df096d1e3e1c781d68f170eec1db801d0c3e2a8c26d8cae8ee308c43ca476f8462085a2b8d23f0ae11da630d83c707a11d9620c90688ec7315442545718bce15c23b0c4530cf91d7e234827c8eb713d427c8df88eab18b490b473589f209f2394c2f51b911c962348d3e8e2b0fcc379cc5510491b6e0f781e908ee271a365c1ef03d626ca362c1ef03d21d8c4e646c188d20fca355c5e703d207ac2f7818503060d142b6469d87760edc1df83af1a26087c69b468783ae1f5a33ec4cb160519ee84b84cb0edd19e60f781ed03be0d54205901f22b60182000c0010f9910ee000843a8c9b0004355463b800218ea325c001188d175e0008b448b97000480645b7800234822cec00111211656000878a89cb00043c7449d80021b6a0b4c00102d11256000867c891300042db4423800240c21d1c00120350e7e00087648737000488843958002400a1b3c00122dd0d6e000875e86ab00043ad433b8002405a174c00120950b26000886c853b000481042978002219a145c00110c9018e000806284fb00043b04271800240ca131c00117f1098620681de84970f34124c5f70bde484211cc28d1a4d08de1db873484471a44392421f80024532102c03d1305077e00091a283af00043b441bb99ea10346f441b58a8e0cdc06941a7858e09720d2c53f02a506462cb84e482ff16fc28e41558b3620b20a8c797169d04be2a091be82531c3492c853d0969047e115802504bd045e215842f002e43fa083c389026e075a082c029026d03ee01181308167122c231859d0cc1023e30c820c811b17fc32f408b892a118a027c9130021011e4878010808b022c885402b808a0e2401581df008e42841358269057e0a0c17783270646013c046808f1a9207940f38987012a06b44bf85df03ba030c2198980811f00ac0f281e7008a0e2402390a104d609a414182bf03be0bbc1918327009e02346a48321004604a40978059035a005c04885a10d8212cc0248982811b02ec88585eb0359013e15f838903ca078c0f389730176442c88385e3009e008c0ee4047808a00ac0f281e303ce011c142808f011a25ca047c177159902360228389008e09e4141826100560e8c1ca85cb03ca078c47189d5011a03ec05083470e22279c3f98748811b078c0f280450712011c13c81df05060bbc191802b064e238c142817f011a0014026804f039236fc30686490c4e087a027c1e303ca276c9438053036a278c32589df0806013a046c0112012008c88585e303b9011e022838900560e8c1cf839b03ca078c0ef803504ce011c04680bb0166238c4e980fb157a1a9417789d70646023c4e840fb871207540ed80230252178c8e28010816702ec1c4817706c21ba40ea81db064e0c8c01181290bbe178c6a0924503662354008408d80560e8c1cf839b03ca) (ReplayFast.packedGroup 6 0x1e407543bb80f21a921dbc07908b10ebe03c8808871f01e4372436780f211ba187c07908290a1e03c828685df01e446d42bd80f214c2151c0791261097e03c82a2849701e493f424980f2413a11cc079245d08ce03c8564841301e468741ef80f217e20f6c079078907ae03c82ee83d301e42ff84090b76340c25a88630e6d06f68c98ba3230906ee3a6837b2181061e0e791f283031c641eb417380f218bc2c784e30a16340c5588408826b15641cf40d38266029e1928158814b01e407b80170836143420184070bfe18140de907d09d648dc24584d3156101e603c81eb03de49dc68480a7089e0e3c15e80a518aa0cec425877f041213d409a833701a609a42a3826d04fe128c6a680871b26040c2e5413587d6179c2fb8181093e1aac005823308f604d42f9851b057a13d41c78c55106e05cc0f781e9137234b2052c0a5014e0e3c0c081e903d6151c62a8837030e113c0b9c34503020e3c43a40cb88d2211a053c1ed014e07b406581bb0a8e05ca0ddc18103761e620f6cd2d0302032c0f481eb03da02942a38187068a08242ab8dca8413032c6dd41ed83020e3c62a88250d56001c03c873108d226c20b9c38f057a36ec27a8172819706041c781e903d603e459687990a8e315406588371a5a02941c78dcb08d2193c22640cb871e3154412838f030203e43cc8547014a01e419d883103d207ac59682bd078e032c893844d0c9e381c3498866819707a40f780ca83870d4489e41bb801608ca052c0a5037636e20dfc62f0dc106f62ff83fb07c906ee0c081ed00f207bc32984ed078e04d41dd81e903d60edc1d781bb000a002c01986ab030a0c1c5aa82eb037a18443128765095e182a0dec07907760efc12e83df102a1a720ddc07909da45f46e041b58c3e4472052c181014a0e3c6a6867900160af403c83bb03de0edc0f6835b1b721dec32986d30c560824675914708160d9c175891505e608b440a8d6110d902960538db9014a35340c080f90f320e3c19d88311b9607b403c81ef0ca60e3c327844d089611942278ceb071e0af409f836705e606d46968dad130a142c39441b583da01e40f78653026a0eec1df81bb00660c7c912918d0902444c12f40a78db636e2052c1350be6179c0e1851b0db608e42f385ef0ada06d40c081e903d60294403806918760612052c1ef03da261c0f489f70d920af40df81bd014e029453a8a390cda29fc5409057208e22c211cc1ed00f207bc09a85e70be6070c28d8653057a353409f8cea8387179c2f7856d057a04d41dd81e903d60edc1d781ed14f62d84585810f19360c1c6a6813f01fa31ec67588e505cd06d615e81350be6179c1dd81e9075e07b428e8a7b16c2043c1858c9a8303179c1db85ef075e15c403c9279061e060415e8249036a36346c584f904fa11a412541b580f20fcc1248181057a19241ad9005038608e468d8d3f1aca063c0da423982ce102c3c58649057a13e40e18249061e04d403c83f306b640141f384db030217cc2f38521077607a41db83af03da0bc4185882b113e08e2324c249038619221f9c24907ce12ec1878181057a0fcc6f68de51b1613dc2ce43f383020af43ad835b05d2401481784a5113e070c69b43e7857a06042f981350bce0c3c29083e707e6070c3cf87250eb60d6c6969005113d1c963cf864887e71a5425843e7861e06042f981350bce148403c83c7057a17bc1c7907f000e0f9c20581c30c920d6c80281670e4a0fca324c30f1b1621cc0da8d348ae30d1c324430f80f20edc1d7830f01a60d1c6e0841904110c3e2f385ef0ae615bc34a830f1b810f7e1ef8570861f0c3c03c46bb878e185c30543df87be0af234ec86d19e915c615e81e903da40b21efc3df022a044c82143df857a07a40f68a11021e2c7a187c62522ed092e0e18d228493070c3cf418180f2185c03c83c70ae201e43498180846f001c1ef41bb8a160c7a0c0c3c720b505ce3f68dba8127035c3304079871e024c6db8079089e19f46a64093812607a40f585ef0bee01e423182490302060c1a2838f089e21ea049c17300f236dc12585ef0bee118c3e48871061e08dc0499061049e37fa049c62b012640e40dd42378bde17dc03c8463046e4282187c5f70bde01e423190a1076e0ebc1a3868d1b8905ce2fb85ef00f2118c0b98db6849301e42f985e703de07a40f585f70bde118c1249109000e025a0c0c181214106d615e82e90f6e06d203cc0791b6d027627a827c80c7098c35d806280f307bc0f58079061e1a7404e8d008d9718ac1cd469d861e1f2c1dd81e903d60edc1df83af0cf22cb436588908cf307a40f58b2d0d550c3e1c784530f96070c3e580791b0a01c40f481eb21720d14596826d0306000c13f869c80f31f2c15e8135077607a40f583af03da223c03381c308a619e403c8d1f031e19f44828a8d13ba34f4088810f204a2bf45708daf061d01e615e81b100f209fc46041b5836205bc0da889a8cf3019c1aa877d0bfa206c33c8d1f07ae063c3b9808704da1b7a33cc067057a07a40f581b100f22a3410f818f19c219e46a2407983de07a40f588f9151a01e44cd48f983de07a40f5807f00fa262234ecda10d3a19e467846df8c2a2d6a065c46501950c3e36f830e91c7157413148e189ee1fb2460c1ef03d207ac5938a8500f6264a44dc1b11aa20cea3e5c38f0f95))))) (q (q (q (ReplayFast.packedGroup 6 0xd361a684a5096213342ed86d11b8d176e0f28a0714ae296c0fb84a11b3d13361a885af0e9a176c15b85ed0cda321c6418c85149e120c1e78101099919b63a68377221e200a2edc74d0bb61d2445988b5227a0ac433686a18d4215f42c18bc28d432ee42bd8bb48cdb1d343ba877309062ecc3368b7e8bb70ddc1bd8b98896316bc3a685810e9222cc2ed84b1172a2e342be84830ee9176e0f285d10bb628f45218a47079e223a258c2b70b5e16043a488b50e9a44f41a58a3f007a12c22c0c37706f63102258c5af0e9a1d2445788b50f5644f40a3834b02263102252c74d09620adc2528c7b18d2292462985a90afa120c0f2837706962032258c74d17422edc2b28a11178e0dec24181e50e6112960fb8f6b1ee63dbc26084a511021a821a6c74d069a322c62f8cc314d232845d681e502020adc0fb82e0869b1d342d7834d188631345c58a4106f60d2c15b81e520dd0d361a68b9b175622445d7434d86a20adc0fb84b1069a32241b38a6689633234535836783ca17b21a6c5af09423e346cf86d119020ddc258404b91b6012c2c0874711821c941a681e3113628945bb8c1b17ee00f41b3489b8e9a16bc44d8483116221545118b750f5600f40a448db983e30746088c07183212841e78fc88097012c460cbe91802300c4488c0480971d340258a25182a2ddc6068c1b17ca079401e8583090616a480380f08097012c44d48b189061d341e78583111e28645f881e50999223e2d7874d06f61b446ef908a8097012c038888e9137302c6078beb112312843688fe0911f16bc3a68483111e2fb45118c1706f61b440f2857d2115223e241804910c2160c5924747955e2ad45598abf0b022ae455b837b090601243a685af0da2422a1bfc37f0e8d21fe29a85371691146e2f185f10a3521ee034839e90eb01a45a9461b8d1a185466d41fb8d1a07ea0f4c60103d1113621a8b52884f12e425b850709ae07b206ec52d01b90efe3088407080a109c30883be82ff101c0bf8404846f186c26d868f07c208dc83e43f1881a2b7c1f8844d09da151c1ea84bb096521ce36d911706c206b2438c029221911b6239846c87f7193c23483fa844b0c04112486d85ea0912433c69507964782431c5f120e9217603681d6885b019c21647fd800e0014317850b0972102625a84091a0616ec2c788cb03d916267ef84c31f990ce61a485890ffa0ce218bc2b706a20e9a0bec36102fa33da0cdc317022605120b0c16103350eee1ae83ba875b0b041dc83ad04950efe2df83be8a67184400b855b2312436c17b85330b2e16fc21381ec8413106431286110a161a4c2038401000a002c3b28209097120f61e4883c90a3188c59d48458ec61292419c45322951fde22f87f6905718a433842bb803a187c87c820d05aa08b45a7891509760aea40ac64f0aba0e7a2fcc5f9042d19e613f808f04d2099c10892a7058219e2404c62b0f7e426420b851303d9201e03c82668fc72144457403f81a200fa3e5d15104211f2602f8059093610aa372c1850dca0622096c12d031502468fb856b21720d1404881888cb7196c39347bf806210122e9c50d0ba51c6e35188590e2d07a60f484b88bf302a402045d38c0212e401881e88327064c27145cf80ce0ba2161c2c3106507162e985cf038906ae1b185a10356491484645eb81fe161c3df819a87f314d41fc85f889631d341a4871b20dd0f8e26b83e3096217ac2ef83f90c2e11741f491ad000a005c30286950d2611ec15385eb07f2177c2f4852108f61f2415686708f93030c06243e387c60f840038601096d12c625884b30c02469a3cfc6110eca40ac4e18005066245e48be479987d232ac1f043c38c560f0a3c5c53503d909261c082488a470d8c0f5407b80f603f470443a5801a003c2e185bf02650e8690283a1074a148c0a4477f80d22c0a323c6030c0e191c32182c10d3f0cc40f5469b868607aa34cc69912821a6c4b346998d3e1a644a247738b6611fc3ba475b8a560f3c42e473780da0e8a05dc03501751cc62d4913e8e530db448647258e16285c07f8be28e17040c07e8a228b0316043858afb0af62bfa385c57d0b062c1a2c0c5870b16160466446e5870a077236dc7e321e11b4e24981ec8d571514199870a822b1aac3698a11022a281a369c10f02222e82355cb1f13d2044c58b40f1863603c2352c111028d1a76830871f01b519e61ae838303d5194e2ab839e8c930a84135862d0ece0e0411c45f9891a10ba0e8c7f323a503ae26d80ea818707440e480c304d60a541a345f78c42183467c45f38c56426a2f7d1611c59179e2e085188ae33c5c78e84f31e310d361a6835706a62f6a2b2cbc10b062eda236c46d03d914c622f83e88a3b12846ea84cc820f041c0ed44af9ad63dec7c584cb1dad122e77882df1fc903c60808148817f0d7c0c440bd874e1f140cd40bb81e202ec05e80bf164502ee59480bb17a50d9e0b290ca863f18cc18f8d030b7607b2104c5bb0b1e134c1b381ed0412461a053c133027614fc053448180520724099446f806221fa22cc7310c1509167fd8d870239090e121824503d506a62d0836f0351109e245842707c910562df83e509160efa201c3cb0d2a41821fdc55707450fce234922287cf01b4234884487bf34bc10b43c5891a126484f42998012182a03cc07905310efe03c89e481d7) (q (ReplayFast.packedGroup 6 0x7dc13987f10fde0aa46608cbf086e1132154c1e50e9a1db41be8c33185e30c4296858308fa16cc3ba40d9863228c450e8a6f14ca298c159837d06a207dc3a680d912fa0ab403882730fd6368c40240d988fa0acc18c81e7015201f406c831682730c641a881f70271081618c80370202272c4d689a90e9a0df41a881f720d906ee0fb8e1303762bdc08089da8377040c15441438e9a0df4860413982020b8c07841298d0618a416582e10672045c102837305b618142ff86690caa195c335862b07c2082c09c85e90bc214dc0dd8143176a2f145078b8317222dd45e084830e9a0df42d782b106360d4489e85ed038a22d45cf86a10e920c9c388856d0ae603e4094414385960b840dd837305b6050c5c68b7f14162ecc5b88bbb176e0c6c08082b108fe0d443a6837d038a17b48608587173a1eac552832710d60dbc58e82d7871207aa0a1c4830b060b5c16c8bc916ee2e145c98bbd0e9a0df42d9814285b3160c24182d907da2dcc5df8b81171e0d44158831b03890b661e78ff085af160c1e78483140a28345008a13140628442d982b106a21d341be83ed10aa20347bc884f05ae0b6426841bb83ca28345078a0b14220f3c1f68dcc82730b2c170837305b61c34383920707660c4c34b874103da0d3424181bb027207840f285d113d2281c5078a130b820f3c4478a1083771d345e283cf1bb104e624185a506e606ec2c1875b033601c40d681390202040c4e841bb8b4a06ec5e28b8317222dd41a882b106ce20321b9c52b0a5e283a1b3c5830d422e7c2dc85ed0ac90d362d281bb176a2e345bf8a0b17662dc45ce8bbb0a56079423f82b106a217b43a6880d176e16e435041178c520b842a086550c56045a19cc62905b617fc16786570c5a09ba102c2050caa2e9a102c629059628241708bab0a5a079416d85830cd2195c335820485c31ac43c642db865a1acc38442cb8a8a0ccc386426f866209748f88256840b2dbc5d48bb116fa2e2c50485b308fa1d341be814385620c6c0a141c58e9a0df42d7880c83772dec1bd8379170d067e241852b0b061d6c16d880c833b0d440fb915c8337160c2958857107621820b2c80502c31fac137414386a2203208ac115040a270208ac03b006e299a07fcbc5042a3262029c2c50595012e029804b0ca248fa029c04b05c2180434586930dae1b643948052817b3bbc77984c11dd502ee24584ae80a7050c32b86550572057c364874501b615e42f485990b420dd438783ab062602f4029819f0176274c5128a23144e1c940b240bb83ca03fc60e8ab917ca305460d8bef0e9a0dec1a987250a5a16a482b908b0bb222b445788b508fa26ac82a87ab227a058443b82b3017503fe294811517ce2ab45ec819d0e4a03fa08ac115156e2aec3e6816589423bba08ac52906a61c94777816517da045460c416582ca12845f841658a52044c0cd85eb0f4e056c4548347033a307c0b28bfa833f2dac5bc8b6d16ee2a745008b750e16149c08ac19d01ff30b40cd40538caa195c06d87450af217a42cc85a1017a0c4c1d585df0d92014c07f8b97153e2e4c5c48b91027228143a6835700fe16bc2938113069903fe07f8aab15522a9c4e884a102023bba07fc35100fe03fc081819f0f7a1f043e188a90f5620ec4308115140e2844509819d86f61d2a08ac52d028a043408a81dd2276045c5d6819b173503fe0f18bc3173e2f045e28a0f0b520dec08985290e9a03f40e2908a80a7195432b80db0e8a15e42cc85a1017a0c4c10582b703761d3407f835103ee014c0f1807f04e61fc43f587c5100a067c1bd810301fa295a029c1f706a20adc02984af15c627841b38b0480a707dc2f485df0f3211741f4913b000a001c0298339026e01f43728d29131d03fe36480ff15b22b5c56a89d7159616a429384a106f6044c82b87e309f503fe3a6831307561b240f1835700fe0dcc0ce819f02b60d1c2c08399227a03fc45a8c770b52415a1ccca4b02ca28fa1b9c86f0f8506ee0dd8c7f18f231f456d8a4d1896149c25085a706ae01fc07f81131ab60d360e2888a83770adc0fb81bb162a2c2458689e70942040476b41bb86a201fc13987f10f8a067c08180fd14f102f610580bd199e2eec5808c6d1822334466581f706e502f6189820b017a06ea19cc1f71ca906ee5ef8ab51816303c3858c0d09423bfa05ec339069a02f45688afd13ba2b841a88366817b078c1ab80bd18d231146338a430376149c07f87ab033502f61ab81e30e9a07dc1cc8c93198e33341bd81031a3a02f21ccc1e30bda325464883738206128476b434d976e2e345ce8aa506a2078c2f6433987320adc5db8b8d173a2ee45da8aa51416044c0818527094217ac2ae8f0082870ed41dc814285c31944305404b8ca2012c38486a70c15012e328872f0dda0ecc1898333065a0cc419386550cae182c10586a716ce1c1c2f485250a6e14f43a280d707c21c4434a871f00960d3425282e118ae2e5c6318c6d18fe312c63c8c7d06960dcc15b84830afa0f3c2d384a11baa2032170c4b105c2323c64b8c9f1932297419c8c9c89632eec5e58bc517622f24509833989060f3c080851c85c30adc0fb84b105c232c46528cbb196632a425083cf1ef50b861b98d951ed63dcc19c82e10996056c07e81a9161112c65378a7114f20f3c7b544a583ca293450981f71b21) (ReplayFast.packedGroup 6 0x1ee1e583c701762542027c00d0012017c483895111e225644a0892711ae00f403d402b809600243018369065a057c1a786b305b60ae438785370a82195432b802b041a0bc2015c5250bc217a43648711079618241e48607059e07ac1f78371070e0e041128303071219dc396825d10c615bc01580a102b6013c03e896f0b62246a03ec5c90b8a16ac2d78916809f003400780090152037406c8961009e25a403e88f081bb0034007800912a6011c4ab807d11d503662c183c709060f3c06a896f123623dc0888d75216903563a6908a8153256c476891112ba01f6088837f16d20702030c1f70289014e3a181ea8097012c2ff86050c520b6c1708339022e04a402986690caa195c335862b0c5a0f8410580a900fa0794297803d01b2018406a8bdf17ce2f8c5f084830b0604e410280710f6221dc8b38aac81ab0b6c1708115007a14bc18e81e501aa1d341be80dd1816304c24185b301de20341a98349156e2fd42d0928f0866305a077c37d0e9a15e42be858b182e2adc94781a917ea056c0bc880316561f1c058819881bb1d3429781e501e21ebc3d883a706a60d2406e8c09156a2fcc23f82050b424a3c2bd8c0e81bb04041e7858301ba0b7476940d5982230641e781011df5018606c82db05c2045401e852f01de07dc7b28e2100c2035417080ff064e1c243a181eb0702099206ac3510e9a0df40b080d481df00f4297831d03ca0b8416d82cb01de319c63c8c6f09061d341be85b30286081440687b106ae0d2c0a38ad518a204340d4816502ee203c63a41438af215f42c58c7715aa4a3c8b38c5100e20d2c3c840ef807a14bc18e81e505b605243d487ab0f6220e40a18c6d10c201fc077414382860d5c1a580ef10c231945688c4f08fe08142d0928f0af631aa0a4c03d0a5e0c740f282e105b621dc0a3810d01de05246398c6515a61d3424181a9033605942d78c70829314bc0a3810d03ca0b8416d814906de06a40b2817d027231a408986a5188a2ce419382d682fb11fc6368c7d079e16b41f68dcf0335059629b85210a3e1c1c2dc80f9196904e623f8138829311fc5688adb02731d342d9819a81df01c48b38ad315b62b441be874d0b06120c2d9820510aa1fd4413840f08d20a4206cc2db05c2045401e81e501b203bc6148c27184630943a684830b66066c038807f22ce2b02077c03d0a5e0c740f282e103ee0d447108061186e30fc61c84830e9a16cc077814901fa2b1c1b785a1035a01c413987f10fd61dcc402857d06ee30f49478c2a81df1d341a881f70f521ebc3d587eb062e215413983770afa162c0388c2b187a05f45634061859601841a881f701e204e43d486970fd61c1c139853700e203bc010805f000e12d425740d98a5e079406c4115807a14bc0f282b7056603665ea8bd117a62f345eb80f10906160c3d8820480fb0b2c03e82b70566285203ec2e105b60b2c03e8a37145628ec5198a15146a14ac18c874d09060f3c2c185b3033a375c0cd837b06ee01fc5168a2f13aa0c9c374407d85c20b6c16580d9028a33cc03e81f7143e0454511407d948e01f452141459efa38842068f8280fb120c1e78f7d1bae04540fb8a4d148a1d342d9819b00e201f4079897a822b160c241852b142e28a451083190e9a0df42d9819f05ba203206cc2e105b60b2c03080d9142e287c5118a2914420c64241852b079e160c3a6837d0b66375c0cd880d00e20d4c1a480ef13a6286c01081aa81b30b8416d82cb01b2291c5268a43148a0f3c3a684830b6604546eb819a822b0184038807f01de05144eb40d985960c641a881f71eca08540b280d914f2045452b4165842a07dc1a88319059629c452981158e9a0df4015816481b314ac1658483079e160c6cb8f791b36036452e8a77064e0fb492c8a7c81b30df431b81c5101a16942d98a7314aa27cc29b89ae81530ce42ff862905b6014c32b820b022e0b8432a83e10c5a19ac334812905961cbc054803501b20c640e18115146228745338a6f14ca298c1a881f70b0616cc23e82351b1e00ac14b423586fa1d341658143101a1f942928235240e0a5e10a8a5083870adc1598bce822b079416582db05c200d406c8319022a32f45fe8cbf185e03c41a887ab028504560f282cb05b60b8401a80d90632070c07887ab022a30c46608bff06a2050a08ac0f10f62160c29681e508fa04541028c34822b03c43d687e70a5a079418c8115040a301c0fb8139046a1a5c10a8709064e323a102c74d0b6617720e1c06118020aa4038807f01de2bdc0a2c02106de1684922805e822b07943d8811501e23314600837d038503c629680f0822b1d342ea80f11989036662e8a411842318c5ee8c5b18b214b40f2831d05660df43a6847d0b66160c406835706962b3c62685a1251e10cc63040a9815231745208c2118c62f7462d8c590a5a079418e82b306fa1d3423e85b30b0620343ba834b11661d24219843511320a5a054c0d9028a02a415b8114815330044d48c07179e2ffc5fe852d020200dc054847d0b66160c1d0411586a207dc7be8e2103ca0c6408a8037040a14b44e589ad137e26f4263874d06fa11f42d9880c828b0ab485e80710142051415b82a8828b079418c8c01180e2f3c5ff8bfd0a5a04043a6837d08fa16cc2c188552116215c3d5883f028a11ac21a81678fe6059a154c31906a2))) (q (q (ReplayFast.packedGroup 6 0xd8e17a9185110e1b521abc4cb03010d463df90990a261b4a1a7c42103d908f68dd80790dfa094c0d9423b847608f40f54191a0fa06441f2434d85a22d942ab8f4e86970b1c34f4349911a45d445e433989e6227a0dfc6030c0217fc0df92970dd50c7e7d385571f410c760268576863301bc0368e3a81c307ac12f802101c22bca112c03304490c5e14a81ea862b193c1644025804a055a189c1eb00f248c2187c46900da1c52180c4f3098a21120f1c469226507860f081e302e10bee03681090c0212248f38b0285e31f5c3f0874e848b1a1c8c542438706148a10ec02901990476191821c81db125c07640b18c1a48ca057c243241102b630e90ae815702ac122811d24ca1e8c05782e8815702ac41283f7016202b43fd40ab9ae2342c0558ffa85cf3c3c79d82631d1d033e2328400810309b4067808085c7105c27e840685c31d8c5a541098c2e042216ec4c5114d0b6e0378e8685b3193c5a942d79a2e45548cd41b7836e14e42a842d18ab215747f142cd80ca0ba2165c23117210ae649b8b4a8213183408442b782be3e4a159c55916950aae30082aa8563002c06f807b070a0312156c59519f504260848fca8557144417d8ce684ab155c0a2421d8582087412a42a984d6190412f429783da138c22b82918d02197a112c58f11960892139c4c107e509be30786f4826b1a5c09a403b8ad600ea124c069106508d63278652830f178c0c3422b805a34ea113c639061d05de0bb916882af055c324422580660c7a106c62110fd0246003809084171a2c42841e58c3219e20e2c00f08b1029601380a4838718ac8c741c18c422d220ddc5bb0ffd06b600a87a48243184c090407d88ee01f20d5c6930ff906a607b85d2833f164c391419d8c5a350a0cdc0270a0105f6242845482f31a3439e4055893601541664177803a187c87f88c30ccd059600580070093189402441618dd61b8c442851b0b8214dc0f6415f8c5a002c3b382a111de089c545824904d505760018f92829318ac274414785ce1b0a0a2cadd0951050e2df866e82730b7c2c44103818e11e40814135817a13142658fc88003130c00041319fae43d47b641299fb213d47f0411f8ae2047c7d784f51f6d047e27b84f91f51045e11991a4820711c40f641018c36040434686150e761af41968102822317a42f8846282070d9413c81eb06861c9a080c73b0d1a1c9c30d868d0c2a1cec35e866106ba0cb4341869a81ff467c54a40f3884e03c62b381ec81df01e413540d58d2612e2060c06f026902ee30c82408147114c13d407f87963c6403f86451e3e028c78383c71e2a48ac72380a980d21b12051c07f0796229c78c407f87963c641e38f1509863af203ec02d1a2901ee01080df15e5014e03484530729013e46988191a2d012e31284190c22190c38086fb0a7a1e7a024c419077d011e39d90d0807b0f2c051403b879602441a2912f0022062c060838b250900de08f82568057012c3038603001a00ac32b811706c600dc19882cf04de07ac1c0884c806f00ac025800f001200ec2a085450a7a14dc2f481170caa180c32b82110796003402f803705a23504079809f03524a3c0bb8481007a24f4496892312a223ac4a98955008e07dc08884a11e1d00f601d804b001215142a0800d007900de01d85450a82012c004802b0a7a195432b809b22ce00dc0068009007b017c054403b822e0d8c02583c70caa00240158657079600341e4842b00fa040403f85df00921d1434b807b00ba026c05d924922ce013c01b803b007a481a01dc03b123e231449088e711fa0c5401c815c807b01fc2ef811706c601243a286f907021a0c029403b878e38d401d803d117502ee006800900ba177c1b18745078e0f2c08080bb0df20564004809b001a0174301821122ce013c01b80ef01fe0f3c710803b11a102ee004809b001a01741e383cb0202180c10883c90596459c01b80ff028900de004800d00ba180c108893d125a248c46681bb006e23aa03dc07d00960f241e3842b001a0024168807b05961f246a08b1301e501ee168807f0bbe045c1b180490e8a012c30486070df2014c1c083830dd601862df867680931cec03f85a500960f1c1e5810100fa0f2421586550012180c01586570422003438382b90e1e1b243e4832700c224f44a0893f129224ec024852b0906160c06a406187960f1c03d80bb00c103561bd80d480ff07b439f804b0cae0f1c32a800903da168404f83cb020200ac2c9807d079210ac09480f11246249c492891d01de23f4081807f1c8504a6004809f07960f1c49e8941127e24ac48089430a56120c1e7807f1a66343473a8553077903c602583c7079604040f685a10b260f2421586550cae04a4499892d01e224d447f81031df2155c77e41298096195c1e38655001207b42d0809f079604040158117066e180c108872f03ee04a44ac890700fe395c38e8e52825307b402583cb0012180c0158657042207dc1e38741095d045e32b8268822b15a439641018d621664270407d8cae00ac025800d0c06181c19882cf06ea09bc3868053055601f411540ff81de03c40fb8941079e24fa078c933079e24ba077c927079e249206ec00f10d103661e5800d001e0f2428f85c1026102a61e383c90bdd01f6193802b0096180c16780530cae0c041374061878e0f244998061124d) (ReplayFast.packedGroup 6 0x13d412a413b82c60c14017847524f604ec2e191fe88131a5420444e180da11a41d144cd805e055a1cdc33f015d0bfe229887a853f114c1cd425b80da098211cc25b005e0a7c17f8295047112a630a84b50a1212a2258c06d194500e601c8f50892f11942fa40398a0200e21a8c46d06a11136347849687fb451414543fb90ba2a521dfc2df0b95021604284b4807300e47a8423d9ffe401410c821705e60a3c1f78af10ced069634590d680730efc0d28039047a13ec24f8f57089a193c7a981691d8d0efe0d28039099a3d3a11ec611078e418a0d2cf4b047a06947ab85570c9e0a748178ac51d8d0a6603683fa847b3d2c0d280391ea208f41398f5b1eb2193c43c83be84e70f2c3499060847b183441e86931e9d06960d28f4a846f1a44306906116be07c614c80ec834b069427581f106863d720f8c1010976092a0d2c03909d61a44306829920c2000c076d295001a1a44306883d0cfe17d48dd82a7054a218c323823d07f9021635a839c80733d047aa81f1010a08dc24f816b1ea200e40768f5681ff193c12a40ed8aae193c7a684f301da006c14e902f01fd03b62ab80ec807314cc7ab8e1d0aae00e400d855f0ec900e601c800522fa13b4076c7ed00d2393201cc4190a661d9402484e1236e069401684b1061a03b44db8a5b0072323207fc4f301fe460425142379e7207c40428f5104e6151421482368a8b3d5c327829d10b60c5481d8611046e462425d8f531d8e0b7c68b86a3080b08b45364273880a3d3a11bcf571c3a08c47a98273062906ee20c861101d6136c11b918d03760f82291c9c3217e012c8d9441589e61fb2202c68f22ed035e22f837f050a428406b866683e307c47a841f98c2e07e2180c017004e337c20d8415080909ce45c8ec683e307c47aa41f988be14920f8c0851e7207e41e3919920c207c43fb82731e9a3d4c726806906023b1a1efc5f7236207020f8ce1d046209cc7a684f30a520504744833908d220741ef901f051e07c48c542738a663d4c70e823105ae3b1a0fccf4f0c221e4a042cf4b010a09cc0fc8085093e148c7a48d070c9e0a748178ac51d89148e0fc80850a46154c2a2455f897619122a9c5570c9e0a748178ac51d9214b6327852c8a8b3b3c2a0c4c30495148e29181f9010a15047ab864f0aae0a748178ac51d9515067ab85570c9e0a748178ac50a82384418a8d710c9e1c5c80f874e8a83156c27692148a7319fc30682312316085c136828f016202cc91c452383f2021424f8d290a4514b627982548a473cfc327829d205e2b1476140859eaa3d040428f4f0a463d42042cf5103f202147a7452185ea14821dfca95106a3a2c23480cb00a6113c7278285016102161df8f39010a0a2c7ff83cb0c1a182c347852d09621482296ca95106a1c5c808828b200a0f2c07b852d0a7203dc1e58f4d1c3a11a4011805321c6393229cc06d1e9a11a41f8452d859240ec1458fff0e9e3d4c7448e1d14be393476384531145021604283bf8c9e3d5a042ca9510ba0efc74482c90f020a2c7ff802d1ff60a3c90d829504d6099c1a3826d070a3934062845300d202121dfc4b11d12426c06183be8a470f2c81c91bb0d1e0e1c672812e8a433fec14791ba89630bd4784443b8a1a12c21ebc45310f647ac40843438982092a0fcc1f91ea909ce12584c31d99092e21d84951606111493941f98a423d442758f4b07ae3d342798f5303f209cc2058e89028207042fb82a706860cc412543d7820212ec7a684f30a460f5c409900523b617d2291c44f08a617ec72644eb9ea2100c7a744098062143427580f7081114867a88f4b0a42148c1e490611ea61304294814121423a243af8e4c8a5319fc3068721207e46ea292c2850d5a4282291c3791e9d14861e491988a3b08c481445138c5a451a280c2a1237505460a88840825f17dc09781b289f70f1c86f44e18062012216bc4c505be345c16b8aa10faa1b3c405411b89ee0bd408d8d8723d10a0e38c88d2814f16f4053426585060992268c68f0796465a254c68f105212dc08084a8899b1a4c4f844c78c1e1a3c89644b18d1e03dc0188409200102b61e580ac8953164c2b944a58c3a0902112c6930449125e307883c8927157c26c441f804e07b4236841f1a291206314839d0a7a103a239cb21152911ae8ac87ec80b714fc29d805a88c7143407b84b288bb193c2ab887a81570bd405544598b721e2a0e7c1cf018d11566978218889b155c2ae8f4e87db0fb41ea4107820e04ca21bc4bb114d10ce31692a087ef01b437941bd89ee002c80287a11ffe0fdc23281bc881f1b845a186ea880f143407b803101a5054e0ac8153064a0efa1f9c473213904ee28b813a87cb006c04f40db8cc6197c1b680da87b303dc284802903a6029a1dfc0f720990ef6003810907c905de13f817681a7034c09d40f181f20e6424983d9082e03c425943a781ee00a405343a1803a07921ccc5910b2e12ca1cac00522f90e46013801722910e2e8b492a70cc90e0e249842a86ff135c22e437d800e042483e4237883208da1bdc62523310de63128402819b033459f826a86ef005c8804375878e44821b9c27f22d10dc626d810086df185c34a845b09ae157c8d642338d2a07b4119850909710d3e3128d03069e101a112c63121ca142c11284b486d30e448e743678b2e138a1b2c4c31605)) (q (ReplayFast.packedGroup 6 0x49cc68584950746212c40d83ed094503b6320869b05510246306855900de00a40048eeb078e443486c8e411dea173c20a902f072a3bb2004c55900de024400483c91dda10540768ef481230f3486c8ef50ab201bc24f8415114e3bb41bd80bc811b04a47518129011a157c04880f91d420244094808d0abe000c07a8109001e002c0038e811cf234ac74e8049225e3a7c86c828f09ea3a9c436836305ea1ccc0cc911b097a12fc3bb8467040904a6046855f012204a403685a4825302342af8091025203e4084800f15f221743f0912f21b20a3c2be4129811a157c048806d000604a40b286251dd62bd485c8fcd04da0efa2d2c1d70fc203d4084800f225e3c9c14791850b4904a60eb87e118aa209407a80f90212003c89790d9051e16a419c84890252171a2d4cf23230a3f622b5c4f50911158e2228443209102460488ea3012202342af834521722724136806d03c3122c2e54095878e1722048c08d0abe19fc3068345225e42e455e82a502e202445b1841d084207b42b1873f0312025432f4091a25e0a9485c8abd02e202442fa41398a823bb2096c1010e76420c32f4091891a11ec2ef85690b8900ee1e5856b23ba02441a2803b025a0042046c139011a078424f85a91d4604240078b470b0e16922d4c13903c20234084800f077b253c7ea41e1811a04e41de81e08a4b117c90d82850a4a1aec3358662877b0ef4759806f0212003c2ac84150b810ef67ee830f081611a40378d0b106e2094084800f0006156419c8447089e0ef491f8fce8af7042462444a98c560c020f0c08d1fba04e404681e0886f042400785a483c301bc62a884b1de20acc0848fd51fca18ac66e408d827215ec09c808d0bb23a840378559082a07821a5c4bb06f907860848b511d4d023609c808d069605940378c551096003c7e4925503c10d2e0378c551096003c7e99255069502360018ea100063f4c0018625001e4184037843701190f0627691e50fb504e609c85ed1d450a4634a84930c2a12a439d84bb09aa2c0c119844f052105ce79391e91fcd04e60358c55104a17b40b9813907820fac3608e2d0ee216a48b043c180d617b409c85f90462075c3eb83cb1de23f5468b862b15da0f022fcc5ed02e638b21bbc4bb0a8e0f54205840108ca018a0b9c13902e611a434a859706ee122427684b90a8e018c79343778796008c871859708d201ac34a8d0b09120c3c41b84ed081612e42a38447089e29841bb8fca83d30f2c81c4173827217b42fc861b0d2a009c1e58f272082009c1e581731fce15e427681e920b9186e31584088bf317b47ea4173804e4394285819b02e612d22f8c61110cd17b62cb81388bd70f1c2d545e388d249c22eec079114207aa0fcc44f232904e60fc81391d41095612a8a94827304e40fc8fdd0bb30c3c2ebc40b0aab17dc0e08331252a153e03c91ba83f304e40fc85d70aaa1a440378d0b1096229c25d81010c521aec2a78eaa8baf07c42aa45b580de19322aac06f0ab2105475342c38586026a208c27703d507e609c806b0b6e20dc2088469061e15640fc840b088e113c24a84bb079e3f2c1f0c61707c1104609c806b0b6e20dc412846906720c3c2ac81f90816111c227849509760f3c20881f18c461a4430681f0882318341f08fce83e307c486c41f98ab2175a09cc1f91d4207e409c8fd308222174295c2f11c5507e60fc81390a563a8a2a7cb111d6d14ae3068437107a3a7a208c3c9245107e609c84111faa14ac0fc862b0d7514ae09c841100d60ba481785db1f962c447f244118822183441e84378a524282208c4110036117c21b90fe882301ac174902f050a3f1c588867f008e3f5a09cc41102723f4c86a8fdd099311fc239c62508e5121e3b18394882304e403784110bb60ba481783951fca0acc7784395914e419425d84ed072a1d9223fc6910c5e1aea239c67f0a45104603782e9205e229c25d810106973f5c1598eec827304e47e4813900de176c174902f03c33bac1598fcc82e317dc1a581c0827311cc735806f08a6077c58184bb18aa20dc17487b708220784223847f1dde063c25684c902e216d409c441188a62c0c25d81df06aa1df42aa854f1dde063c256808303ce121c09cc1010a5637dc09c88570d8e1042239c06f05d240bc2ec8559162211cc56290d51c8911ce62a883705d240bc0eb845303be111c239840b08ca13b435c44118ee210422edc437020117667348fd30bab3bb42e9c45309861dfa2e8c67d1ddd172607a91208b8b170c94e42e78a8e0b9a22ac2f509f211522e0d23f1d7116f641182f08b670eac0ed45b1a47e3fd22d7ce7121be39ba2d5c617247d16a61b8848a8b4b48fc7f345a1931645d48e945978c1a219a2c9c4bb2311162e11888b7081a17e22c4cb0323be09f22c3c4f90af115ee0848866811b0f34046857a847b18a411e457da30a3f82046d1990c0a17fc080873b097615f422786df011a09b431a911f0b9516063b184a68acb13dc2b240e181c2097c450457d80d62c0a2bdce6b1fbe04d45728eee8af30bd432545538aa63cf22b9c069074515c601c862b1e9915be3c781008acb46143ef8605205e22522afc5531ea108ce07b82328aa7188401c45458fe622da275c64f03e511d61e391248623155c39b430b85421d9c54589f506150c1632783fa84ab208c41a831082c7) (ReplayFast.packedGroup 6 0x1b410484190402091407582e906aa06ac3cd87791dba196415d4273819e09cc3128f9f1e26426c1488c5508ca3d0441b8412847b033c3098625047a3e7c32780bb057a0a7c72c40338066189454c42918c4a426c21d857501ee1434236856107322d74231427380d201b471e8e7f20e20b6a124c44f0161091600e8048845701b416d4121824208aa11ec06900da0ec2115c3c91b7908963be835484430bcc32540cf86f2033a102c61f071507be0348760817b0f3405e412d8c2a04b20dfc6910901035e30080d6837718340df41ab8c4a148a0cbc49b0639063630a85e482f7188c1394173879610ca079c069063103c61e48220801307d400440cf819e19fc025c16504121894025852301d606ec347839301e1033e31280cf0a1a13a4205909908ca15d4079846d1f3e3e4c327824919aa3962067c0cf01e63a42067c0f31f3e193c0798f131ebe3e4c067855f0aba16dc4718837066e2ccc8508e58819f11347c9806d0c4a03e41aa879702f6063425985470ace0e8c0b980ce831b12ec581844f16b905ee2268507031a15840bd418d8a0e03e47cd86e51dba063416f84cb021505ce20e842102e505ee31284fd08da07b4342866e81e71894079850d09d200cc31282a1253e18fc33840f3806618940af8225061503c60798561084d0136018850d014a0b8c07884070b860132094c0f9025105ce0f680f90ac212cc2cd86e48253158426c404d83de15841f1402d8c560f24115847700fa0a9c01686730192099c24c804d011234c2066c109095102360048e1e810f00247b740818976265a01dc0f9007500260438109001e002c066810d025200240468b3d1de2056c03781d706aa1f843be817b1cda063c94a8173046238b407083ab086e4614147826701022bca0b9c10d032e0f440b9417b967a01bc0eb87e102b6001c320817b046238b406f8285110505ee0868217051e09ac13382b104da05ea0d4ce6714be389a0cbc48b0f29021e04381a90796002404682dd0076121a0bdc2451c59021e0bd8087019a0434004808d1f9601a42118e2d0462075c1ad87e1047a05ca0bdc1a9001200ec03484530abe05ec77884bb095a128a043c0091de200247ea80cd011a00b400481291fba0f2c01d80110abe06ac0378fe706aa075c17a877d0fc208648c28231051e0b747168267031e108c136808708a63f2a066c12900122d1c0048f2703521a541e580cd0012023401d855f032e39b416e8871040a3f2a0cbc2911f96108c7168ef10462065c3eb8d1706e23f92148c06f00761a541e58ef1095a3f94576905b052106a609480091fb903360948009168e02341548495005a06a489d84770a0e00ec15380cc83530f2c00481a907790aa60948009011a3f4c792807d079208ac218801b08360aa20dece6914be38a2095ce3914be39da094c08d093a04ac25e8129001202340de80030212003c1a585b0897b04ac0948109001e00244ec855f1de20d148978fd5051e15ec7f387330aca13148428fe4825704a4004808d166e01bc25e812b1fa912f659b8559082a10da0bac4bb114e157a094c08d0252108c0ba810d097a02340048129078e0b74178858500de127225ec3c7001201a40eb87e11c5a08c42d58172825302340048fcb097a04a47ea44bd801202340ba84bd07920b747788231023604fc7f3890b0d2218bc576860a897b01a4229817b09761304251c1011fc90b767368a5f1c590306060917b114d0b5e00980df114905d604682dd084600247938e2d10e208c47368ef100d205d4147912f05ae157a16ec08d05ba00247e58129825212721f6c4f3028904a62ac806f02520fb43f642dd811a0b742118495005a4434154c02d054e11dc0e182a8892b00247ea42dd8012125416e4487890e157a24acf27011a00b41e48011001210c601682a7227611dc03e85030192013421842dd811a3f1c16e8e69162602321bdc3450abd0b7622982a7225e157c2ac827b06f63f5a004c08d093a00240848867011a125416e44418a52470216ec06f05ba02347e484a3097d0b762208009011a0b7424ec9c50abd0b7616e8495a38214a40a042dd80063f3416e8eea837b06f44218b18869713d424e859d08160d2a221c6ab0365110622080098012271404640bd817a04d42618fde887b1b6c2cd88728783110c21e86cc80130f042f8808d0782108c00484950abd0f062cb84bc840b0bc410287d9078112f60048fc90012157c03784bd097f075c29544bd8abe01bc04680090947128c2eb81de8947113c22988931cd51256715848780de0e52233cc55106e114c59991eb1605108e1e38b3087db01bc685881b106e20942ac864d0d522b7a1b1c3cf088d0aa62bb80c88123130c21140098122157c037855900120aa420a8363078e184486c84e51e550aa62ac806f07da0f1c30890d908ce0aa475f88e11de9119e79188e11fb10fb677582a91f8d002645580090b2a183c4258b111de50e560eb82f086f7040425d9273089e114c2fd8e6886b3130445342058b7a457a048c08d0052157c048806f0ab222ac15482051a1610544258b4b05ae0d641b1c1f11f9d0d661e3910d0b5d0b5e2ac8b0f08590aa638883c906f60aa415982df10821e5c80f885906b10aa603784871f9908167e383c70c22448486c8e291fb208c416b85db1fad066611882b88253)))) (q (q (ReplayFast.packedGroup 6 0x212c19c82b31de90c062db8837104a0ce4173815f1fd63fb40f88fe485ef10d438a42e788d2104a171c55d206d00fe1d78f6d075e3a7c036803f1dda23bc13683bf1faa13447eb403f875e00fc7e98e9f1fb6155c327806d074611941cb42db8c9e21d2161c543085d0aee23688088563006c30b8530815338ac0018e26807f057c1d7803f01523f4c0df8fd481533f1c1588101247a12ec0548e6885633f5c26088a7056100fe1d7803f1fa60ade30b82ac807f0ebc23a8e29007e0ac694d8f4c807f3a7c03683c70ab20d6c3f6877b09da18b40be82a10bd63f644708f23005e04cc5ab9027027a08b401f8e68855b18b43c942ab89ea2a545738823055507fe24581fe855712ec597837c855318b401c40998b2202620c3c5bb030d0a7e037841480c713e439a918300c5087e06f801300b1034e2ef85e90a32034a0b7c7b902dd056e257864481ab03dc06a406580ca087c39c815a852714f4370429186fe117c14290a1105a0f9213dc4910aed071e0368489038e0e8a139c27704cd099600d845f05260a14161921a84c701940ad420f904a20dc40d83f0841313543ae41bf8c4e100a0ddc3cb087a12da0dbc4bb0a8e32d20d3c5590829035628780d4832b185c45f415b81a237cc1ad415389e609f208bc4d3022d04ee42585a0824301b4067c46b0745033603781d6815f486c72940ad86a202c2048c0ad019a0242056c391012300cc04840a38aae3f42048c0ad01460fac2b8809101ea02bc0018f6b00123f4432785571f96000c2ad842505ee13b423287ed0ae601b473381b71d3902be04880191ede006405680091fc6193c0518af902122cf4312855b084a20f4276804b015e3f82048c0ad012201a4067812108a608d42298069027600241b28ed08277114c03483651ded048604880691ed6002416c8fd08123033c01383c921c6399c72880091ce6193c2ab80911c81033e00c8fc9004e0f2487180191ede00247f1864f1cd6114c03486ca815b02b40668391015b02b40678003056d033e01680270792438c06780ad075e3e4c72c8edd08a60d92067c06d019d02b600c83af1f2d028e051862b0c2e0c02051c02d015a04ec0a9862b004e048400c82ad0c9e056c0ca8559014602ec7364195817605fe73780bd0151056e2ac914302fd054e05681211f9504ee05680191f920064037863b0c9e3f8c05d90d51cd63f7c22980190ba102b600c80ad02a60b441d7815b004e04ec0bfc06f18aa212c5628ef682b700647cb8fe31d42193c3b54159a47a39aa0a9c0ad004e054c7e8813b8c9e18ac15640af8dae0702056c0ad015e0f2491f819b0ab201bc0ca81ba815f02b40cd815b004e00641e480af010e3d8c09d923f0a220aac20f83370e7e0b9c11140af815a066c0ad802700320f24004923f0a220aac20f83370e7e088c2a380af1d26098c78c8517037502be317885f05420e6a056c0ad02b202bc315817f0792093c1ac8f72815f056405680af001205fc0018559004e0f2486a8f9b21c6028c72c40af8c5602bc056417f9ed6002431580af1f25056605680191ede00247cb8633015f0a840ce80af067e09920a9c0191f9102b600c80ad0ab6009c312842502fe14dc0e040ad804e0f2486a8fcb015a000c2ac81531e5209ec871815882a71564037835911c23faa056c0191fb90296205804a80c70ffc1744019805a0062025c2c91ae20bd48f4840507f900ce00a81e4803318ac0258033042618641e187930d1e029400c806300963a040a985f280c7018c1e480ac80c700cc00c804b034e3a9c031806f00763a220d3c0190cba012c00c8b5300d202ec71f40cf80d238fa042c20f034e084200cc04b003218ac1e48695242d013638c83d48033012c067862b010a012c01980190a1a00c484d83f3009a054e30c81528033084c7968f290032029479040198c9e1c5c808801903c905662298e488033006475f8e49099632da0a9c6af016709fc05d80b3089102161e48085015b1a4c104804a810b00cc02580850c5601b410980ad014a3f3c031c86500c5029613f82bd0c3218ac1b98301048a0da40da4085809602141e4862b0d26485a042c04b0c32012c120862b015a00cc0428e7105223faa042c85d0fc2018e8c2828f0f75012e025803300123a3401980a500960024042862b08121a540a980630d763c32031c085001200ec2af81590c561e4c08480090d2a469425a854700c6119420083dd1ed50216315879302121a541e4850b010a06fa0a9c033009618ac20480091e1600cc02580090076157c0a9815989da15e47ba41538b6e206c315879302121a548d28377096902961bc804b80960f2434790d2809718ac0258ea3009601b416c8fe8809705ec025909b0aea03dc286860d079219fc236839901622d7432f836d0d3a118a025c0330cfe012c0528f0b1e5a193c0a98e1b004e109413983de82a70b246b8903b22e61b7429c40a5806602947538ea9062a35c429040a5806601b45a9864f1fde21743f08520809b426c237803101ee143405282e3009a041c0a985b302b10a460f78ef484e717a42f084fd069d08f62ca831480670ebc01941bf8d2648fc0df810909690826315921684034a441e940cf8c3a033a019c0331f3106ae3278f9e819f1a3c1e14033819e00cc06786130c4a1e4c139823d019e04847488e251f26) (q (ReplayFast.packedGroup 6 0x602088c3a1022202147348fc702a6022c7ed415388a601a411a8fd3010a1a3c327845300d2205423380f91e9904d60e4821c822304d41d0808504fe225c04580b302a638fc73982990221054e22981528167187433f80b30be9054e7f48ea30c9e207c20681e5002a38b2088ce6b07961a3c81c8e6c811709fc080808b022104d61d081351cce01a468588251f92021413f88971d3a0a6419c8fd11f9e1a341114135810a1a3c1d0827f071e225c74e813501170e3c13f818d0926022c36f413582a63f42042c1f1003204d41098ef31dde02141a18eea810b09fc30c8091003200740c88373010a06d20f8c0bb006604d4776827f03e2225c09a8e411c2a3bac73c845304b505fe0338225201504d605d81f1026a08f40bf8fcc826b07c4141827f047a04d415b8645048d0a467e380911c4d091e0f78246850707c411e8e670a8239aa123cfd1114e0a420f8c01d0c3e07c211ec0bb07960e8411e8e6f1f9a01a422982471ea620547f68fe50d2a478a123ce6f1f9a114c00c8fd7007600ac13f81e504ce0054717840d103e0a9c752423d8742091c13f823d050601a430c88670ec23f2a141ce671c9a01bc33e844f016239b211ec23d05b601a43b08fd0847b39cc11e8e4c848f0e8400c803b048e39a47e382ad1fb5091e13f826703ca005401d861907420a0c14782a7048e193c7e88e331d52132c2348758848f091c227845301623f2a123c3571d3a11a44238fcb105e188433f82468507399c7398e0b0c9e0a0a0f8c27f06e607c4953896d05d50b3607981d6810b473c1dc91d901090ade0f78fc8840f037c01082af018a073444141918c3e007420c8191040e07020a8c4c502a22b22156c4530c9e0d5a149c33705c5088e39d82230201044608886de84f7492c0e088e90365088e31482230b1e12ac14984e2822304441b3421d843a09ec87d42a988a6117214ec7450cc1059e22985fd0b1220dc0b3429785ba3a8a148d0b91e95098e03c8676847300c431581c30576232c58d411d823a04ba10fc28b053a40bc8028348815b18ac056420580420b5a0fcc617052106ee07a81ba83e3007410240d78d1e035a0f3c021043d06fe11c8024832700843ee418b9ec605ce242802482b3079c85b415783260a5a09dc7e12371019674681591ede05cc7b6806521aa055a05bc55718aa033c4258837000a07e4225406582e63db409d806502b212bc0368c551096129c2a388a70abe44bc147834506b61e147b58003031606bc05b843f16a5056e348865b247d04ee03284c91ee10196032813b02b2056a09dcf9106863e02032c3050276071c3158f9100da395c76d82cd18aa40bc5a5919b09da337c71182c9087e10e4032413b82e63e1c327813a82e705640b98f6e825b183c39d867f0cc20a14096855482e706fc0b981f108d23dd4279856e8417151c2ac86ef0abd07c60df817308d2098c2f1898d073a1be41f78f0b06064a5418941c5867a35a20dfc1591ede082c0df8f750d2218a40e281f11ee1098e2a3855906f6339a107c6170a49082e2798339104240bc7b9919b1da1077e2348262838f185c00d845f21420a141f483e50cce166c1b08744837f05647b7817385323dda0b3c547088d05660ab83cb0d2a40e47b8415787f6193c7bb40a589f202940b340938cfe1804850828519aa024a0a9c64f01d504ee76a8f850aae05a2074c1f30ac6238421f809c815b48d42ba80ac807f20940744025807e0094746813b08d201b40ab802f1e161cd47b8817b1ee904ee01f80251ede055c0178f0b09ea1224746406b8c9e3bda030cc55027500ae3278fec804b009401585011d4500ae015803f02a611a4035815902e606fc2a2840d0c9e22dc91e881d00c239ca0dfc5011c5905ce1f591dd23ee06fc27684bb0bde338a0acc5011f95054e01f815902e611a403683c722ca054c7f087350615054e1e391650a2615ac0e3846900da054c234831082a7054c7f741c78c9e055c0178f2c8277209409d41958d0207b20acc06d11de09b428081e080d701ac0ac83051fc5056601f8157005e14042b58f2681d711a40e340e9892e35fa035d29b0055018680880e880570aa4015803f00de01848ea8e9d03be114c91e8e3e80c300fc0308ea100de0adc16c8ea880c301bc2ac84e5082a3a043fc8ea6805700fc0ac80eb00560f2c2db8825106e11a41738061116e3f4492a8fca80c316dc41b82e7055900ae03583eb0b6e209441b82e7032a083c3fc802b1e5a3f8c168880080570a84316868d10560e5c247847b0b760184111820b00561b82107c469116e3f2419c8fce832b11a42db883700d638ac71385590e2a111c1e7824a81d706540758156832b0f1c2db8825106e0b9c2898fe31fd20ce43138cef1fdd056601f8159032a01ac2db883708d20b9c15682fb1fa2057c10742fb88d201ac2db881b106e20940af83f1037e3f2a156ce271c660ab417d8453247a382a0cac159007e16dc41b82e70c5a1aec34a85011fd1056601f81950b6e212c40d831506023f2420680e902b10c062db884b0602419427984f506321fe48ce88a686332c447e743159c5e38ac5888e26832b0f1c01f85b7104a20dc0ca846905ce3f8c7ee8611117e3f84893830b899a3c920cac03f0b6e20dc035830106161fe40ca855910020b9c7964195878e0652185c5b7104a) (ReplayFast.packedGroup 6 0x19409a802b08160c3a069c141112e0d7c0694135810e00ec889855f011f01bc0774087810e023c0bb40878c9e023c04384bb0076157c0b98f69026a229c0864135811e021c25d803b09b607e46568fc315ca3992053c1ff1dba1f5c0c7816e811f12ec04380a7011e05cc01d855f114e3e5a058c499091a19ba047c3c70c2e005401a801d026a09fc224808f254e02c40da40a789a60dbc11986170d02198c13680a7007607d42af86950d7618841b8806f03c1029e340827f00ca11c41538674810f021c053862101af02140dd40a7810e051430b84db16b2134c26b80f70032021c3028015006a1884340842f03da44042848005014e12e2043c015010a021c30b83c70c161a5426b84d30d1e2d640ae80d705e200ec00a80350d0207b41ec82cc82bb005401a806507b20652043c085007600e425d815d114e021a0aec085007600e425d806f02ba03bc653415d810a16040778d1c82b700ec00a803504ca03ca069c0d3068d04d630c809d0eaa0a243e540ef872a005205ac15d1f2d0276017829b033a07ac17c862d033a08ec114403b837e09e401d8015013a08c4136918b0fa63ffc10b828f050a00d407782f10012059a04ec09d00ca06fc1428015006a0a9c09a403f851e3eac74a81df1cbd00ee00a809d02e606fc0d58abd050a00ec89783451cb23e5c1478141054a01a474880d102b63e5423480b51f321e240e8803f1f39056e00a80d1013a05cc0df83c921aa056c7cc826d08e605c47c9840b0b9906fe04e90b904ce0a9c0328173002a099c15381ab05e2059e42e865c825f193c7e8410d8c9e3ee2077d1150f0645b204ec27f2172335c04281aa8067193c7d8402b8c9e3a6a011c40d05ee098200ac015037e193c01180911fb5008e0e7864f002a04340118f2d0ad63f8c7f4817b025d008e04e80150c9e3f440118fe30a823bda011c0ef157a027400a864f1fa206fc019802300ca0f2c2bf8e731dee114c7f486210c1a131c0c8802b04da19ea077c1bf0066008c032809d002a193c0e78fd1021a11a4036855f03ae3f8c1e580ef01ee1d4c7398ef7095a00ac347816681df3cb4077817b1fd1075e234806d0ab216dc453830f106e0d8a086c64f00460054754409d8c9e008c00a8ea908d201b40e7864f002a0434796809d1fc6185c01e812e821b06fc3278015021a0dd404a80f7069a3f8c2c085931fd1073e00a81b7035506fe00a864f1c6506de66b8172825f3fbc055c4f9015503be7548f570b0e3fba011c015054e193c8dd8fe8802b03bc011812f002a0934047412f825e008c0428e2481df008c0db896d01dd06de011833f025a09d4403412f99ae008a096c33f0d35008e011800900ca0a9c897855f011b050419b889704da0a14012ce511da210b421c817e804705cc7cc802500463894011808c804b08fc01240fd89ce015a049c8f3021e245a02bc51f19fe047c4b0404585da00340b9801303ce01640328045001233fc4a088f1120e03f476e402383a204b40db80910c42100c0e8810310f206fc0e7802300ae04bc003800f252a40e4294809304d209ac840825300f1015e0a6805707bd04be0118133026e0e2409782530611015e02b8442839f019400486210806139c67f81ce83a3188411b41cf85da0194004862108060244081811f18ea04c4244828c822f1a5408b84b4836f462421481c10a7a0f7a0d2c7cf2429055e004815683234a9493480b082eb02140ab41639fda3bdc71982df057211143b8407d8a6638cc20c816300fa0bc442e8ea882c7021403e806482af00b40324145818202140ab860500ca05140d2862902823dd42968f77068a082c14f855282af030400481a5028a18a43108fe90a5a3f9a0a2c6210c563f52088c0851ed9030631681911ebe18b43148111018206940c881b7041e18140ab8e5900d205142448c5509e6212c7e0820b16963b9a0a2c1110c5a0304107862902ae39640a28fc11d323b9c03486871139055e08880c1034a0644080815702e905160d281b7032203040b1814482af040426f873b09ba055c2b481fa828b13cc302820b0289058e0d281b709e6064406086050ac6082c3f640c18c5a18ac7ca81a5022218a4310862d0182006c0b18fc505b6398a0b1c4f31f7e397c2ab80690fd903060d281110c52188431686070bfe3ef47df864f0182058c7df8f1b1e8e078c8788e9483230e84088413980123f42088c1110c423f2a088c62102223f72043c085010d044608886290c42150478141118c5604e40c880850c4204440ddc0091ee1044631081110c9e3fa2088c191010a18843038111001214b47f4411183a210340018875022106de315862d1f2906963108fdc832318843168f98830f0ed41638882828702e4132413b8c5e0f240d240b381ea02ca094c4bb1f5a04047d8411180ca388452f8e54820719fc310820d02861462071c3611511035624b845481a70abc1c290fa816700a40e480d310e6061c2b6402182521a3c0dd81c90ace082401081ed01c6040a031c2f503ae04ec031408ba4a6143c06a83d9074e072490040019d423a7c0008e9c810b02ec0888019016602141d0808b1c823bbc77582a91ded02ce0c88085036e0af412280b2836f02ec0c8801903ca00747368fdd0ba63f2a0dac68304b9064608884a50109063606f802108f2073a0a9c39f036e))) (q (q (ReplayFast.packedGroup 6 0xdc0238083061a0f2428f8065013e252c00283c9014202fc06284f316a601b474140c587963ccc0e2854e817f00141e583c909f213dc1fd8eae814300141e580a1017e12c475a40bf800a0f2427a84b11d6102861e583c91e623a1479b82991e69027e1e583c9013e0bd48da8f251e46078c796409f87960f247f08fd91fde0a64753407b8c0e00e403d80d0813301bc058407b801a037c06a8b40808f008c023809901aa01ea04cc04700460ea407040478046037c0068047039a0abc06240478046002414380df01420f2c1e3801300e2376c544859f0342081410381eb11ba0b3c0c6847103da064c02384af11ae05b44b24037801a034c01b809f00ca037c06281cd225e020c18380df001e004c04c80bf0c7207aa04fc0d30192002401b80d3079618241e486070026058406b809f04e607aa04cc0e303460262071c3cb0c12181c071409f8796003c30486070342060c0c2835f013e1644071c56d0b721baa06bc3cb0c120f243038161006e034c1a0838c806f034c06b8023006d035e1e5800d0c120f2430380df00f603140468160806f034c1e5816b0c0e00e430482d112720324133894d04ee085449486e3006e18f433840d381aa034c0e2807881ab004c12f828101c609a2069c6070072034603780b100c902fe0d080bf15110326135829504ce0e0420840c1928624a40fb89348177001410d40b1800a328a056c0050b69027604e80a7864a0c8c0f3409d8702004c37481eb06be2a22047c32b0652079a046c00d070e0e240624087800a0fea041c6030c0e06b40b9406b86a6489a033c0050515013e80f803f800a1c5a01dc005152900ce00287e8805f001417f402b800a1f42012c0050c75008e042800900c900565a98005836e008c00a80051e25008e01580151f2e00cc00a8f93004a00b401d802f002a083c23f8ba518aa212c8f680228077009401790d5002a080c7cd4025804a00547ca403380560094327801500663ea41a18129049500ce01790d5005600547cb83431f3500be3278015036e3e7a015c019004a00540db8f94804b00ac0db864f002a3e7c0128015000a00bc91580bb0abe13941078f14805f009400a8005005e3c5472d84f500d209f421f87ec805f185c1e38015000a48fc789801501d23e72012c0250c9e00547cf4025802a00947d083cb0d2a40e47d14025802a3e5c30b801510ce3e62011cf9d002b0054011800900d5008e00a8067010a193c76d8015810a00540328141066e225c142826d054e193c00f80250abd007e8978f76802b007c00a8231001200d432780231fc6058c2a0811b025e1da47f740238c9e00240028f2c803f0064011801f0c2e00541188009000a00f43278f2d1fde03547f440238012193c7ed401f802a08c4004801f0c9e3f440278fec803f0f2c8b2864f002a08c400480051fa23cb43d98fee800b00ec00f8005010a157c0478064800b06dc0178019003e001401d864f045600cc7d880231f4d007e01780f70796001400a8035112e403c13f8285003d00ce01783cb0d2a40e40db8f98805f06dc002803b005e020c01f8ee31e8a3e8403780231f5243547da81ef1f6600cc72e408380760214004855f011a019201fc02f036e001401f81b7000a00ec453824b1e8500fe25d810119fd00ce14280ac805f06dc002802f0c9e00cc77485411f4d00ce002864f007602142af88a700de03bc76d84c31f0100be3278fe28057008c1e080148047008c00a401d8c1a0642002c00508b6115c01580a70066113c30b83c70076021c041803f005e02c400e8ee2805f3b84316815f02fa0a84017817310a647ec14d812c807f3b142af809d067e00fa058c06f0ab20cec0d38831088e11a4058923f1dcd02c645f84851cf9020e1d08087000a116c22b802b014e117c22783c70076157c0a2824f02e6005403782e9205e020c72e82b31cc1020e03782e9205e0d543be818f02fe020c13680d1112e3a4c1598e96814f03dc11984ff022d021e0158617078e00ec042855f00ce0214004806f01ae342c92a886710963dcc1598f6e80cf00240428ed08057005401a800508be115c01d857701a600ac042800508be00ec03280f301dd00ae00e800508be113c0438cad005600ec3278f488057019c00a817f031e0d54136877d112e020c068802a810f193c732401d82e6185c00e809d051208441ae803f854247ea019c00508ae116c30b823905760f6c2818148800b021c88983e102e600cc002841902ae3e62002c03f0c2e0f1c019923f010e04041f48007000a444c00a80352376219c081827b023a04da01fc03b010e444c2af806f0066185c1f481730192002400d8015014e09ac0a0803e814f00cc0648009010e04041f08617014e181406091ad06de46a40cf8aef08b1029e19b8087222605cc01981010c2e0f1c064800907d2006c72c80070076157c00283e1002a00d430580b10e421e6416186670a6a04cc13681af014d03260198617010e0fa4003801b07c2065c1e3923f222605cc002840b002a00d40328141054e11040648465091a0fe408b80d71ece3d840c585630e2900ce043911302e600ec30b83e9003600141f08197159a034c032815b026a32b4174902f02ba00cc00c81c30832105c0b5810d1a0e0aec2d18b4b0e823eea0aec03b010e444c30b83e900360f840cb80d302e6) (ReplayFast.packedGroup 6 0x149074055800a05a2028c0051021011e0028270800300043a94045800a151201cc005043d00de002871880270014164400d94be00063018241007200041e586090792181c0098b13006e00340a583250666053c0238d590dcd0036041800116263a4401c800d0792004c022840b00be0c8c02a80a1008d01161878f94806f00041e5808316263a4401c8037001a0f1c1e4860300260114028814b063e015402f840b00b601641ea8817205e015c46f88c91f6213cc7e2405b800a3ea423482011f66113c142923280b312842618ee107ce3ba202ac039162601941d5800100260cc4191805b011a038402a4057802600e406286070c12014417e86e70296000458980650756015407081b301ad01561e58083078e33fc17684e71282026c2454051962600e400086090c0e004c02380c500a21b8c1e583c90a3613b40098039000200dc5898047018a020c74883b3001a0c8c190812700be102c29a83f701a10146009803900022c4c02380c50c12181c37040478796020c1e4830d0a3e047c4a583c90796020c08f851f00fe0eac006805100aa011c194832b11e6017c087891703ba06cc46a4055801a0f1c1e4833106661c0c02a405187960f1c1e480fc808f0f241e5811f0a3e01fc1e386090c06011c27386bf0b32138c2f0853f03ba024a023c3cb078e18241e486030d86015a022c039006e00041e580830792011c06f809f0a3e0112023c0010072019402890a107720f2c041800d001e18241e486070026011c142805d01820eec19681b301ae016202ec3ab0796003400786090792181c198832301c2016609b86e70089011e1e583c7008d015638287c880a30cac19782850181011e67f84e712c5011608f896a807318e41e580830002011401b8d0702d6181c01c801300e200d40238281052a0374134824300ca0d841ae8971012e24244a180c10b1a0154028895511ea14bc18d806a808f003430380790192017448c82630ce2123c89b8083001e0f24748847b036216fc467807e808b071431c807905ca07aa01bc0370c8218e42ee4037808e004c03d8047029600dc032808d06460c9c190800d0026017c1e583c70c060114273853b02f10116006801300b2039c00083cb01060f1c30486030d8633fc0228941124e07dc499408d829600041e58083001a003c1e48013026e03ec2f380d90bd20a8c1298f9880f7182430380d2808f190400086090c0e011c31c85dd064a0ccc19586e30119011e32080470bba003400980e5075a0162023c0010796020c03f80371d2218241e4860700260eac023922b007206c403d84ed0a3e031411086e280f70f2c1e48227023e245a023c60903aa07741a28114806f00041e58083079200dc1d5808f00f6029c023807f013e147c08f894b011a079c2a888f304a6043c46a8917138a0762046c3cb01060f1c1e48603029e05e407e403781aa09cc0764001806e000406f8047828218e4096809d029601ec02389bb0119037e15380df203a030c87d40dd8766035414a40c7800a1932046c1e70aa20f1c30483c90c0e0f144d386e2808f037c041800d001e079c2a8804711b204dc02d808d0611011e00681d3074a031a000c047000a2a5442e8ea7000a0f2c1e383c9000239e206bc00d078e0f2457587c880bb0a54135838503d5016e006800f02960c8c09b4047808e0a1491d4047806e004c023805b00ba035c04d831681af011c133826d05aa00ac032409b85fa052c062833480bb011c133805b006e004c02e809b01ae145428281db01ba052c14081ea81bb020c006800f078e0f243e480fb05fa095a06bc00d001e182430380d7020e178420740d78c0e18240a6840e81370174136805b004600dc1e58083001a003c1e386090792181c009809b03d6095c1b5835f030603740c4856d0bd21c3c3e48123024a1b9a04dc3c7006e003430483c90c0e004c17e814b018a1b9c28287c9045a00143ab806480bb016c01b800d078e18241e4860700260a040f582fd02960314373850501c21f2202dc3b9050e038c07283b9076a011c006801300b6026c12880d700b9016e00686090c06004c02d86f7028d026e00980e5013600dc006800f078e0f241c1805d045a061c1db81cb0a2a233c17980052051038e07283b50046180c00980e3058e0b3c04d92690cc1038e009804701ca003402e803700b2053413b80d7878e0f24169809b0d120e0a023c023006e00341e383c90c06004c02383b501ca0afc16082c500b2017404d8097029a0e0c2cf854b0539011e06b828f004601941e5860703d607141408d69007205ac1ae80e3008e0302071c02307960b42070c3b907960f1c304860306520bbc35f85991111035e01b86070c12004c069c0c505fa1b8a023c22d000a1e1a01bc013006e011c05082f324360a3c05d40d1878e0f2421583cb110a11641e583c70792222413787450262251c4a189490d321c4c7fc40a18142031600683c707920cc419986ff0dfa1f22050c6090c0e1b8a04fc6090c0e01ec05386e280f70cc419981e6808f0f2c04183c90a3e0c3404f8047013e0f2c79283c91e4601ec0048f0a813f02847888009013d02861e480a11fb202fe00281f281430f2c7f04037806e035490d409f87960f1c79b8f2f1e6a231c760407b8a5a3cb2023c3cb07920bd44a584f909ee3f4a01bc07b0796)) (q (ReplayFast.packedGroup 6 0x2640428065054e13d40d2801e803b00ac01e8769013200a4017803f0066007201fc0871d3d00f67eb802f0052026477684c5007900be08880988057000c7e98fc7007600ac2a0885d1cf500ae015800d01323f1c01f8009005e02647e380a5007f02142a08ed480573f1c01485d51cd100a60018fd28043000c00e8e2b001a017c7358fc91fba014c23282a724710076010801d010a00a4015803900be04e47b54039810a387c0048e328057000c8998465014100a60108e2900be0a42010c01d004200340158029005f38dc4638e16805700340428e1f001214b42a08e18804300740428021004a157c4e2852d000a39ca010c0210053021400480a6804300bc7ed401d9c62017c00e8fcf004215047824021918e3bd200ec08500123dd200cc0051ce1000e001808700323a9434783cb099e3a8a00ac2a7015200a2001c019002a0f2c0018f290d1e133c793400381320214012855f054e225c00c83cb010244548b68471011234c48dd80031fc9006604c8085015a00640608015003a3afc027809d04da0924793401d8182006400e805308a6119402884cb0bea3bc200ec0c10032029400e84cb1c2a0004720401d803a030400c80a50d2e005404c800900f2016405a840b089e18342fb867f16ba070419880db22f200aa00ec0c10032029400a8693007205ec05a401980421a4c0608019002a0264004803f014a01c480f801d00ba012c0458e0c8043030404c8019002a008401f901f00ba012c0528e15011e002401d883500ce40146748e3319da38c4706809f09121b0402d85a70a9a13c424191ae80bb3afc68b82311e4e386c308801700be024a010c0c1003b1a5c04c80091dd6013c1368fcb157a007200cc0191faa005406080191e4607a4347805d1f8e0084734808d1dd9017604c80090076071c2288e688043000405e40158042005400c817b1fa9008600a8693018201c402e803902f6008202ec0150d2601c401d80c10796029402e91c108a201d202ec3cb1d3a1144030402181820f2c0528074802b03041e5801500da01a402e868f00c6008404c80b91de90176031801500d201b406083cb00ba029403791e10d6e39c40068e3080df01bc75c405d802a0304034806d0796008604c82f500ce02ec02e9005051e01d4010912680c70054034806d0182026400c83cb1fb23a7c17a805d00c502e67f58e711d4e02e400682311c61030601d8099010a0194153845124363942056c0ad0abd00a61538029166a19d205ec0a51c5102362298069013a02347eb40b59cda3c9c0008e2c8153030c10e40a5806602660db809881430a9c0a286768133029415391bb1f31025e0e482a724360872047c89704da013e02790968043119491c400380060082046c00301410206001900e80ef000c082407580060a5a038c003011d01be001812a80c7000c0de4061800606a202fc0030845012e00183748093000c4384039800601c2006c003001900ae00184b28023000c008400f810a154a000c0030001002e0018460800f01d454940038056127c0038003071e3dac0af80b5001602a47e3400b8076018401584f50006001c1c78f6b093e057c05a800919b23f42003c05f005601840058039000e01240af804b071e003c7ca8f6d1c5208c4776811b027e3f6448590df1fad012e0058039000e01241c7815f0056462425d805f1f2a3db401ec0090c8a3f6a01cc039007a02447ea403d8056000c0258fca807300ac0018fcb00c2042400380390056057c7cc8ef1071e3dc401e80611c5a04fc4858fe5023603c47f3403980723f5202fc061011a00aa025c08d00c100f61188e2c8057012c042802b01f2006403081090016157c02f80651eda01bc01e80631ee9017e0258085005603e404c855e8097057c015803b01f203347a0402b82be00ac7cb80851edd00ae0af8f9703ea012c015815f00163f4c777805f010203c417684e71fbe02f416f807703361cac12c82cb1c5501de0308751012238aa025c02b02be01840848fd31f2e3f840428f6f006638ac7ee855b084a1894276804a80570184084800f018a00ac0a283d11fc2025c7ee402b81823dbc77780811fbe02f416f8015013a00fc481802b00ee39aa062c15f1f2d03060af80851f2d02e60dc803e816f370c01f40819f92017e7ee81651fa607d40b98f9700c204240a291c100be0b7c7ef868b012e3f8202fc1f502e63e5c01d803f00661e7480f8e2b03fa08b4005800708524624040805e8153024401980a880c3009405c8061010a02da05cc15f023102de07a855e80c30184790800315f201bc05b8173018e3c4a05bc08502be3c4a030c061010e3a02049c0931d01018600381e500c200b4791406180c202e405b406180c20a9c8dd8e4a80c305cc7898109001e018401e9165247e3afc7928f291e5a01a42ab82e080c304240038f2b1e163afc034800900c20cec796814115f21ed414940b78562117c850828502aa0f92053ce1f01223db2052c0871d2100be2ab802f1cd100160028874814300140a9409f800a138204ec00506ad026e00280b6812f00140524093800a0952047c00501d5023600282aa810700141f6407f800a048203dc005019d0136002804c809700140254079800a4862038c00507ad01ae002871a80bb001428e405b800a032a029c00500a50166002818080af) (ReplayFast.packedGroup 5 0x94001800500023f240008005000e021c74e4007802200040028007017e3c82003c00710f200140008fca800f001404c800b001200047e88557000e3a74006806d003a18bc018807a800b000c0058005014a38ac02f802e800b003c00e8099078e002c004800700263b1c7ab80051ea2437c7a9401380260264007801d001600240038769017e3afc79680051e51004e04c800f003a002c0048007012a1da40528e151c660014717400f8006002c00780910025003e007802d000e002c09d8091010e026443e828d016d003e0168099000e18bc00580090c2201f427d85570132024404d806d1cf23a940cc8e0c8017001c04c808500ca002c0078011805a0072007c00301320214032805f0bd600543b48f6f013202147bb8099010a01940a083370aae3b4470f8f0b1ee613140a880470e39002e04c808500023daa003c007001e00447aa8017003e0074005801b0031007e001809900be02147ba80091fde0f1c1f58143016613ac7954017801e021c753401580be012400a401180063f84007c003000e0f1c04c800f1e9e007c7508021002e02540088f25004e02ac00e40218006026404280131edd007e0018099010a3dbc02f8013814a38aa007c013001e02440168099006600a2007c013003a003c27980990012122407f8ea8801f026400780138006026404280651e7205144e2802d054e3ddc00e917f2265001e003800300023f22003c001013202140038f6b005a003e0198020800f001c04c80230002028a006c0990046000474e82991fa1001e04c80230002001c00e80831d5a0a647fb40078006001c0a283eb01320214032800105223bac74e823100fe046c0188f20800f00047e74005818e004c81d803b10921e7416f804f1a2e01542628d73233608bc2a4806b021613bc37890a3000d00060078099010a00040328e1f001a007a000c00300020a9c00291bb1fb90016015801d0002001405f887901690006001802b003a02640048001005f021c75040018132001401780351c7e02fc0008e80806b001414c856b1ce60004796402f80720a64706402b805a0244014c0871c19007e0028e50801f0294007801d02ea0262007c099010a003c0148065054e01142328003010a007a014c04500ce103404c800f005200dc1e9858308fa08c4802877b1ffe0fd42c5804300821dbc10c84ed0a4e16b409e8113056a0bcc015815900e602c2015c0031a7201dc6bc4029881a01e4001800f0132021403282a7015e000c04c808500ca0a9c007840d00d2114c02b8465003f48e47c4400f881a013404c803301321034012800f098600d400f8099010a019404b8eba803f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27731 : (runProg 6 (evenMask 217) (s27731,get4 s27731 0) p27731).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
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
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6661 := (m.poolC false [51, 57] [15] 0 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h25 h37 h50 h51 h52 h57 h69 h74 h85 h89 h101 h117 h118 h119 h127
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s27731 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3613,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z920,Z4937,Z920,Z920⟩,⟨Z1812,Z5466,Z1812,Z1812⟩,⟨(R u113 Z2508 113),(R Z6664 u52 52),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z268 u2 2),Z3848,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u85 Z1129 85),(R Z5050 u127 127),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u48 Z2039 48),Z5653,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 (R u118 Z2869 118) 119),(R (R Z7057 u25 25) u89 89),(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩⟩,⟨⟨Z475,Z4140,Z475,Z475⟩,⟨Z1404,(R Z5164 u127 127),Z1404,Z1404⟩,⟨Z2223,Z6042,Z2223,Z2223⟩,⟨Z3092,(R Z7277 u74 74),Z3092,Z3092⟩⟩,⟨⟨Z663,Z4743,Z663,Z663⟩,⟨(R u96 Z1599 96),Z5332,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2352 48),Z6290,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3380,Z7530,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3647,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z982,Z4958,Z982,Z982⟩,⟨Z1852,Z5511,Z1852,Z1852⟩,⟨(R u119 (R u113 Z2602 113) 119),(R Z6800 u52 52),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩⟩,⟨⟨Z300,Z3876,Z300,Z300⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5077,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨Z2084,Z5711,Z2084,Z2084⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7121 u25 25) u89 89),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z542,Z4268,Z542,Z542⟩,⟨(R u96 Z1440 96),Z5203,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2240,Z6106,Z2240,Z2240⟩,⟨Z3138,(R (R Z7343 u25 25) u89 89),Z3138,Z3138⟩⟩,⟨⟨Z705,Z4778,Z705,Z705⟩,⟨(R u32 Z1638 32),Z5357,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2390 112),Z6374,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3424,Z7590,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3697,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1019,Z4981,Z1019,Z1019⟩,⟨(R u37 Z1886 37),Z5587,(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨Z2674,(R (R (R Z6906 u25 25) u74 74) u89 89),Z2674,Z2674⟩⟩,⟨⟨Z343,Z3984,Z343,Z343⟩,⟨(R u96 Z1232 96),Z5102,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2144,(R Z5767 u127 127),Z2144,Z2144⟩,⟨Z2995,(R Z7186 u74 74),Z2995,Z2995⟩⟩,⟨⟨Z573,Z4444,Z573,Z573⟩,⟨(R u85 Z1506 85),Z5247,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2285 112),(R Z6170 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u118 Z3201 118),(R (R Z7412 u25 25) u89 89),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z746,Z4861,Z746,Z746⟩,⟨(R u96 Z1656 96),Z5397,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2434 112),(R (R (R Z6510 u25 25) u52 52) u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3454,Z7630,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z192,Z3764,Z192,Z192⟩,⟨(R u85 Z1070 85),Z5007,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u118 Z1970 118),Z5612,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 (R Z2782 u117 117) 118),Z6968,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨Z385,Z4049,Z385,Z385⟩,⟨(R Z1328 u25 25),Z5129,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2183,(R Z5962 u74 74),Z2183,Z2183⟩,⟨(R Z3046 u127 127),(R Z7218 u74 74),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z622,Z4652,Z622,Z622⟩,⟨(R u96 Z1548 96),Z5298,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2328,(R (R Z6212 u52 52) u74 74),Z2328,Z2328⟩,⟨Z3320,Z7492,Z3320,Z3320⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4914,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1759,Z5435,Z1759,Z1759⟩,⟨(R u112 Z2473 112),Z6566,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3505,(R (R Z7716 u25 25) u89 89),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3617,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z930 u81 81),Z4942,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1817,Z5473,Z1817,Z1817⟩,⟨(R u113 Z2518 113),(R Z6714 u74 74),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z285,Z3859,Z285,Z285⟩,⟨(R u118 Z1139 118),Z5062,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u48 Z2050 48),Z5665,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u118 Z2879 118),(R (R Z7071 u25 25) u89 89),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4172,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R Z1408 u89 89),(R Z5177 u127 127),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2228,(R (R Z6058 u25 25) u89 89),Z2228,Z2228⟩,⟨Z3100,(R (R Z7296 u25 25) u89 89),Z3100,Z3100⟩⟩,⟨⟨(R Z669 u69 69),Z4751,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1604 96),Z5340,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2362 48),Z6310,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3390,(R Z7546 u52 52),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3656,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z986 u81 81),(R Z4965 u127 127),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1860,(R Z5520 u127 127),Z1860,Z1860⟩,⟨(R u119 (R u113 Z2612 113) 119),(R (R Z6830 u25 25) u89 89),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨Z310,Z3880,Z310,Z310⟩,⟨Z1191,Z5082,Z1191,Z1191⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z5724 u127 127),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2976,(R (R Z7127 u25 25) u89 89),Z2976,Z2976⟩⟩,⟨⟨Z550,Z4296,Z550,Z550⟩,⟨(R u96 Z1450 96),Z5214,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2249 48),Z6118,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3155 u117 117) u127 127),(R (R Z7350 u25 25) u89 89),(R (R Z3155 u117 117) u127 127),(R (R Z3155 u117 117) u127 127)⟩⟩,⟨⟨(R Z720 u74 74),Z4803,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1643 96),Z5374,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2404 48),Z6389,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3433,Z7598,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z176,Z3704,Z176,Z176⟩,⟨Z1025,Z4985,Z1025,Z1025⟩,⟨(R u37 (R Z1894 u33 33) 37),Z5592,(R u37 (R Z1894 u33 33) 37),(R u37 (R Z1894 u33 33) 37)⟩,⟨Z2678,(R (R Z6921 u25 25) u89 89),Z2678,Z2678⟩⟩,⟨⟨(R Z349 u69 69),Z4001,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u96 Z1241 96),Z5110,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2154,Z5797,Z2154,Z2154⟩,⟨Z2999,(R Z7193 u74 74),Z2999,Z2999⟩⟩,⟨⟨Z591,(R Z4468 u127 127),Z591,Z591⟩,⟨(R u32 Z1520 32),Z5260,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2301,(R Z6182 u74 74),Z2301,Z2301⟩,⟨(R Z3235 u55 55),Z7422,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z761,Z4866,Z761,Z761⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5407 u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2458 48),(R (R Z6526 u25 25) u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3462,(R (R Z7690 u25 25) u89 89),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3771,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5015,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u37 Z1990 37),Z5619,(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨(R u119 Z2819 119),(R (R Z6983 u25 25) u89 89),(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨Z398,Z4065,Z398,Z398⟩,⟨(R Z1355 u89 89),Z5139,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2187 u74 74),(R (R Z5985 u25 25) u89 89),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R Z3050 u127 127),(R Z7226 u74 74),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z633,(R Z4672 u127 127),Z633,Z633⟩,⟨(R u96 Z1558 96),(R Z5306 u127 127),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2337,Z6234,Z2337,Z2337⟩,⟨Z3325,Z7500,Z3325,Z3325⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4921,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1763,Z5444,Z1763,Z1763⟩,⟨(R u112 Z2477 112),(R Z6578 u52 52),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3515,(R (R (R Z7722 u25 25) u52 52) u89 89),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3632,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R Z934 u81 81),Z4946,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1843 u52 52),(R Z5480 u127 127),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u113 Z2551 113),(R Z6749 u74 74),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z290,Z3863,Z290,Z290⟩,⟨(R (R Z1172 u21 21) u55 55),Z5067,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u112 Z2065 112),Z5673,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2930 113),(R (R Z7096 u25 25) u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z519,Z4220,Z519,Z519⟩,⟨(R Z1412 u89 89),Z5184,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2232,Z6066,Z2232,Z2232⟩,⟨Z3105,Z7318,Z3105,Z3105⟩⟩,⟨⟨Z678,Z4768,Z678,Z678⟩,⟨(R u32 Z1628 32),Z5345,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2376 112),(R (R Z6357 u25 25) u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3395,Z7565,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3665,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z992,Z4969,Z992,Z992⟩,⟨Z1870,Z5543,Z1870,Z1870⟩,⟨(R u113 Z2616 113),(R (R Z6837 u25 25) u89 89),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z320,Z3884,Z320,Z320⟩,⟨(R u32 Z1203 32),Z5091,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2130,(R Z5737 u127 127),Z2130,Z2130⟩,⟨Z2984,Z7143,Z2984,Z2984⟩⟩,⟨⟨Z559,Z4337,Z559,Z559⟩,⟨(R u96 Z1457 96),Z5230,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2261 48),Z6130,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3179 u54 54),Z7368,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z735,Z4828,Z735,Z735⟩,⟨(R u96 Z1647 96),(R Z5381 u127 127),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2408 48),(R Z6425 u52 52),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3439,Z7604,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z184,Z3719,Z184,Z184⟩,⟨Z1034,Z4992,Z1034,Z1034⟩,⟨(R u37 Z1928 37),Z5601,(R u37 Z1928 37),(R u37 Z1928 37)⟩,⟨(R u118 Z2771 118),(R (R Z6948 u25 25) u89 89),(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z354,Z4016,Z354,Z354⟩,⟨(R u96 Z1247 96),Z5118,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2162,(R Z5810 u127 127),Z2162,Z2162⟩,⟨Z3018,(R (R (R Z7204 u25 25) u74 74) u89 89),Z3018,Z3018⟩⟩,⟨⟨(R Z612 u74 74),Z4564,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1530 32),Z5264,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2305,(R Z6194 u74 74),Z2305,Z2305⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z7438 u25 25) u52 52) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z767,Z4905,Z767,Z767⟩,⟨(R (R Z1734 u2 2) u33 33),Z5422,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2464 48),Z6541,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3488,(R (R Z7696 u25 25) u89 89),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z247,Z3826,Z247,Z247⟩,⟨(R (R Z1119 u21 21) u54 54),(R Z5028 u127 127),(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R u119 Z2013 119),Z5626,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R (R u119 (R Z2835 u117 117) 119) u127 127),(R (R Z6990 u25 25) u89 89),(R (R u119 (R Z2835 u117 117) 119) u127 127),(R (R u119 (R Z2835 u117 117) 119) u127 127)⟩⟩,⟨⟨Z404,Z4096,Z404,Z404⟩,⟨(R Z1359 u74 74),Z5145,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2197,Z6002,Z2197,Z2197⟩,⟨(R Z3077 u52 52),(R (R (R (R Z7242 u25 25) u52 52) u74 74) u89 89),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R Z640 u9 9),Z4704,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1572,Z5318,Z1572,Z1572⟩,⟨Z2344,(R (R Z6252 u25 25) u89 89),Z2344,Z2344⟩,⟨Z3333,(R (R (R Z7516 u25 25) u52 52) u89 89),Z3333,Z3333⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4927,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5449,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2481 112),(R Z6629 u52 52),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3533,(R Z7735 u52 52),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3639,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z960 u3 3) u51 51),Z4954,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1847,(R Z5493 u127 127),Z1847,Z1847⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z6763 u74 74),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨(R Z295 u69 69),Z3869,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5071,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u112 Z2073 112),(R Z5692 u127 127),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2958,Z7105,Z2958,Z2958⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4236,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1424 32),Z5197,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2236,Z6090,Z2236,Z2236⟩,⟨Z3120,Z7325,Z3120,Z3120⟩⟩,⟨⟨Z693,Z4774,Z693,Z693⟩,⟨(R u32 Z1633 32),Z5352,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2386 112),Z6362,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3413,(R (R (R Z7582 u25 25) u52 52) u89 89),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z159,Z3672,Z159,Z159⟩,⟨(R Z1015 u52 52),Z4974,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u37 Z1879 37),Z5559,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2670,(R Z6872 u52 52),Z2670,Z2670⟩⟩,⟨⟨Z332,Z3973,Z332,Z332⟩,⟨(R u32 Z1215 32),Z5096,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2135,Z5745,Z2135,Z2135⟩,⟨Z2991,(R Z7161 u52 52),Z2991,Z2991⟩⟩,⟨⟨Z563,Z4404,Z563,Z563⟩,⟨(R Z1489 u25 25),Z5238,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u112 Z2275 112),Z6143,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3184 u54 54),(R (R Z7400 u25 25) u89 89),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z739,Z4853,Z739,Z739⟩,⟨(R u96 Z1652 96),Z5385,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2428 112),(R (R Z6498 u25 25) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3447,Z7617,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z188,Z3760,Z188,Z188⟩,⟨Z1038,Z4996,Z1038,Z1038⟩,⟨(R u118 Z1966 118),Z5608,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 Z2776 118),(R (R Z6960 u25 25) u89 89),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z377,Z4025,Z377,Z377⟩,⟨Z1322,Z5122,Z1322,Z1322⟩,⟨Z2168,Z5943,Z2168,Z2168⟩,⟨Z3029,(R Z7212 u74 74),Z3029,Z3029⟩⟩,⟨⟨(R Z617 u74 74),Z4596,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1534 32),Z5272,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u37 Z2313 37),(R Z6206 u74 74),(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7454,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z773,Z4910,Z773,Z773⟩,⟨Z1749,Z5431,Z1749,Z1749⟩,⟨(R u48 Z2468 48),(R Z6547 u52 52),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3496,(R (R Z7703 u25 25) u89 89),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z261,Z3831,Z261,Z261⟩,⟨(R u118 (R u85 Z1125 85) 118),(R Z5041 u127 127),(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R u119 Z2023 119),(R Z5637 u127 127),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2840,(R (R (R Z7042 u25 25) u74 74) u89 89),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z450 65),Z4121,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1394,Z5152,Z1394,Z1394⟩,⟨Z2209,Z6018,Z2209,Z2209⟩,⟨Z3082,(R Z7250 u74 74),Z3082,Z3082⟩⟩,⟨⟨Z648,Z4736,Z648,Z648⟩,⟨(R u32 Z1577 32),(R Z5326 u127 127),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2348,Z6267,Z2348,Z2348⟩,⟨Z3351,Z7522,Z3351,Z3351⟩⟩,⟨⟨(R Z905 u50 50),Z4933,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z1796,Z5459,Z1796,Z1796⟩,⟨(R u112 Z2487 112),Z6646,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3572,Z7795,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3614,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨Z923,Z4938,Z923,Z923⟩,⟨Z1813,Z5467,Z1813,Z1813⟩,⟨(R u113 Z2509 113),(R Z6670 u52 52),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z269 u2 2),Z3852,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u118 (R u85 Z1130 85) 118),Z5057,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R u48 Z2041 48),Z5654,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u119 (R u118 Z2870 118) 119),Z7059,(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩⟩,⟨⟨Z478,Z4148,Z478,Z478⟩,⟨Z1405,Z5167,Z1405,Z1405⟩,⟨Z2224,Z6046,Z2224,Z2224⟩,⟨Z3093,(R (R Z7281 u52 52) u74 74),Z3093,Z3093⟩⟩,⟨⟨(R Z665 u69 69),Z4744,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1600 96),Z5333,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2359 48),Z6294,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3382,(R Z7533 u52 52),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3649,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z983 u81 81),Z4959,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1853,Z5512,Z1853,Z1853⟩,⟨(R u113 Z2603 113),Z6805,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z302,Z3877,Z302,Z302⟩,⟨(R u85 Z1188 85),Z5078,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5712,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z7122 u25 25) u52 52) u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z544,Z4276,Z544,Z544⟩,⟨(R u96 Z1444 96),Z5208,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2241,Z6110,Z2241,Z2241⟩,⟨Z3141,(R (R Z7344 u25 25) u89 89),Z3141,Z3141⟩⟩,⟨⟨Z706,Z4779,Z706,Z706⟩,⟨(R u32 Z1639 32),(R Z5362 u127 127),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2399,(R Z6377 u52 52),Z2399,Z2399⟩,⟨Z3427,(R Z7591 u52 52),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3699,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1021,Z4982,Z1021,Z1021⟩,⟨(R u37 Z1887 37),Z5588,(R u37 Z1887 37),(R u37 Z1887 37)⟩,⟨Z2675,(R Z6907 u74 74),Z2675,Z2675⟩⟩,⟨⟨Z346,Z3985,Z346,Z346⟩,⟨(R u96 Z1235 96),Z5104,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2145,Z5768,Z2145,Z2145⟩,⟨Z2996,(R Z7188 u74 74),Z2996,Z2996⟩⟩,⟨⟨Z586,Z4452,Z586,Z586⟩,⟨(R u85 Z1507 85),Z5253,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2286 112),(R Z6174 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u118 Z3202 118),Z7413,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z747,Z4862,Z747,Z747⟩,⟨(R u96 Z1657 96),Z5398,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2436 112),(R (R (R Z6512 u25 25) u52 52) u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3455,Z7631,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z193,Z3765,Z193,Z193⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5012,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R Z1972 u101 101),(R Z5616 u127 127),(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R u118 (R Z2783 u117 117) 118),Z6969,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨Z386,Z4052,Z386,Z386⟩,⟨Z1333,Z5131,Z1333,Z1333⟩,⟨(R Z2184 u74 74),Z5966,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R Z3047 u127 127),(R Z7220 u74 74),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z627,Z4656,Z627,Z627⟩,⟨(R u96 Z1549 96),Z5303,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2331,(R Z6221 u74 74),Z2331,Z2331⟩,⟨Z3321,Z7494,Z3321,Z3321⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4915,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1760,Z5436,Z1760,Z1760⟩,⟨(R u112 Z2474 112),Z6573,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3506,(R (R Z7717 u25 25) u89 89),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3618,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z931 u81 81),Z4943,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1818,Z5474,Z1818,Z1818⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R Z6720 u25 25) u89 89),(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩⟩,⟨⟨Z287,Z3860,Z287,Z287⟩,⟨(R u118 Z1140 118),Z5063,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u112 Z2058 112),Z5666,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2921 113),Z7075,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4212,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R Z1409 u89 89),Z5178,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2229,Z6062,Z2229,Z2229⟩,⟨Z3101,(R (R Z7309 u25 25) u89 89),Z3101,Z3101⟩⟩,⟨⟨(R Z670 u69 69),Z4757,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1606 96),Z5342,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2363 48),Z6314,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3392,Z7549,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3658,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z988 u81 81),Z4966,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1865,Z5535,Z1865,Z1865⟩,⟨(R u119 (R u113 Z2613 113) 119),(R (R Z6832 u25 25) u89 89),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨Z314,Z3881,Z314,Z314⟩,⟨(R u119 Z1192 119),Z5083,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2110,Z5726,Z2110,Z2110⟩,⟨Z2978,(R Z7131 u52 52),Z2978,Z2978⟩⟩,⟨⟨Z551,Z4320,Z551,Z551⟩,⟨(R u96 Z1451 96),Z5215,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2253 48),(R (R Z6125 u25 25) u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3156 u117 117),(R (R Z7351 u25 25) u89 89),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z721,Z4807,Z721,Z721⟩,⟨(R u96 Z1644 96),Z5375,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2405 48),Z6390,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3434,(R Z7599 u52 52),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z178,Z3706,Z178,Z178⟩,⟨Z1027,Z4986,Z1027,Z1027⟩,⟨(R u37 (R Z1896 u33 33) 37),(R Z5597 u127 127),(R u37 (R Z1896 u33 33) 37),(R u37 (R Z1896 u33 33) 37)⟩,⟨Z2679,(R Z6926 u52 52),Z2679,Z2679⟩⟩,⟨⟨(R Z350 u69 69),Z4009,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1242 96),Z5115,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2156,(R Z5801 u127 127),Z2156,Z2156⟩,⟨Z3005,(R (R Z7196 u52 52) u74 74),Z3005,Z3005⟩⟩,⟨⟨Z599,Z4492,Z599,Z599⟩,⟨(R u32 Z1521 32),Z5261,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2302,(R Z6184 u74 74),Z2302,Z2302⟩,⟨(R Z3236 u55 55),(R (R Z7434 u25 25) u89 89),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z763,(R Z4867 u127 127),Z763,Z763⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5411 u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2460 48),(R (R Z6530 u25 25) u89 89),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3463,(R (R (R Z7691 u25 25) u52 52) u89 89),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3773,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5016,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z2002 u55 55),Z5620,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 Z2820 119),(R (R Z6985 u25 25) u89 89),(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨Z400,Z4084,Z400,Z400⟩,⟨(R (R Z1356 u74 74) u89 89),Z5141,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R Z2188 u74 74),(R (R Z5986 u25 25) u89 89),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R Z3051 u127 127),(R (R (R Z7238 u25 25) u74 74) u89 89),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z634,Z4676,Z634,Z634⟩,⟨(R u96 Z1559 96),Z5314,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2340,Z6238,Z2340,Z2340⟩,⟨Z3326,(R (R Z7512 u25 25) u89 89),Z3326,Z3326⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4922,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1765,Z5445,Z1765,Z1765⟩,⟨(R u112 Z2478 112),Z6589,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3528,(R (R Z7730 u25 25) u89 89),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3633,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z936,(R Z4951 u127 127),Z936,Z936⟩,⟨(R Z1844 u52 52),Z5481,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u113 Z2552 113),(R Z6750 u74 74),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z292,Z3864,Z292,Z292⟩,⟨(R Z1173 u55 55),Z5068,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u112 Z2067 112),Z5674,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2933 113),Z7100,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z522,Z4228,Z522,Z522⟩,⟨Z1413,Z5185,Z1413,Z1413⟩,⟨Z2233,Z6074,Z2233,Z2233⟩,⟨Z3108,(R (R Z7321 u25 25) u89 89),Z3108,Z3108⟩⟩,⟨⟨Z679,Z4769,Z679,Z679⟩,⟨(R u32 Z1629 32),Z5346,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2377 112),(R (R Z6358 u25 25) u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3397,(R (R Z7578 u25 25) u89 89),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3666,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1001,Z4970,Z1001,Z1001⟩,⟨(R u37 Z1873 37),Z5544,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u113 Z2617 113),(R (R Z6838 u25 25) u89 89),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z321 u3 3),Z3885,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u32 Z1206 32),Z5092,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2131,(R Z5742 u127 127),Z2131,Z2131⟩,⟨Z2985,(R Z7152 u52 52),Z2985,Z2985⟩⟩,⟨⟨Z560,Z4344,Z560,Z560⟩,⟨(R u96 Z1458 96),Z5235,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2269 112),Z6132,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3180 u54 54),(R Z7377 u52 52),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z736,Z4839,Z736,Z736⟩,⟨(R u96 Z1648 96),Z5382,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2409 48),(R Z6426 u52 52),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3443,(R Z7612 u52 52),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z185,Z3756,Z185,Z185⟩,⟨Z1035,Z4993,Z1035,Z1035⟩,⟨(R u37 Z1931 37),Z5602,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨(R u118 Z2773 118),Z6952,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z359,Z4017,Z359,Z359⟩,⟨Z1250,Z5119,Z1250,Z1250⟩,⟨Z2164,Z5875,Z2164,Z2164⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7205 u74 74),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z613 u74 74),Z4568,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1531 32),Z5265,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u37 Z2306 37),(R Z6197 u74 74),(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7441 u25 25) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z768,Z4906,Z768,Z768⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5423,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2465 48),Z6542,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3489,(R (R Z7698 u25 25) u89 89),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z251,Z3828,Z251,Z251⟩,⟨(R Z1121 u54 54),Z5030,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u119 Z2020 119),(R Z5631 u127 127),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u119 (R Z2836 u117 117) 119),(R (R Z6991 u25 25) u89 89),(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨Z405,Z4100,Z405,Z405⟩,⟨Z1360,Z5146,Z1360,Z1360⟩,⟨Z2203,(R Z6005 u52 52),Z2203,Z2203⟩,⟨(R Z3078 u52 52),(R (R (R Z7245 u25 25) u74 74) u89 89),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R Z643 u9 9),Z4733,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1573 32),Z5319,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2345 u101 101),Z6254,(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3335,(R (R Z7519 u25 25) u89 89),Z3335,Z3335⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4929,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5455,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2483 112),(R Z6632 u52 52),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3540,Z7753,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3641,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z962 u3 3) u51 51),Z4955,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1848,Z5494,Z1848,Z1848⟩,⟨(R u113 Z2556 113),(R (R Z6768 u25 25) u89 89),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z296 u69 69),Z3873,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u119 Z1181 119),(R Z5072 u127 127),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u112 Z2074 112),Z5693,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2959,Z7106,Z2959,Z2959⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z4252 u127 127),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1425 32),Z5198,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2237,Z6094,Z2237,Z2237⟩,⟨Z3121,(R Z7326 u52 52),Z3121,Z3121⟩⟩,⟨⟨Z694,Z4775,Z694,Z694⟩,⟨(R u32 Z1634 32),Z5353,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2387 112),Z6363,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3417,(R (R Z7585 u25 25) u89 89),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z160,Z3675,Z160,Z160⟩,⟨Z1016,(R Z4978 u127 127),Z1016,Z1016⟩,⟨(R u37 Z1880 37),Z5561,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2671,Z6886,Z2671,Z2671⟩⟩,⟨⟨Z334,Z3976,Z334,Z334⟩,⟨(R u32 Z1218 32),Z5097,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2136,(R Z5746 u127 127),Z2136,Z2136⟩,⟨Z2992,(R Z7174 u74 74),Z2992,Z2992⟩⟩,⟨⟨Z564,Z4424,Z564,Z564⟩,⟨(R Z1490 u21 21),Z5240,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2279 112),(R Z6148 u52 52),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u118 Z3189 118),Z7404,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z740,Z4854,Z740,Z740⟩,⟨(R u96 Z1653 96),(R Z5389 u127 127),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2429 112),(R (R Z6506 u25 25) u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3449,(R Z7620 u52 52),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z189,Z3761,Z189,Z189⟩,⟨Z1039,Z4997,Z1039,Z1039⟩,⟨(R u118 Z1967 118),Z5609,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 Z2778 118),Z6961,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z378,Z4029,Z378,Z378⟩,⟨Z1324,(R Z5126 u127 127),Z1324,Z1324⟩,⟨Z2170,Z5951,Z2170,Z2170⟩,⟨Z3034,(R Z7214 u74 74),Z3034,Z3034⟩⟩,⟨⟨Z618,Z4600,Z618,Z618⟩,⟨(R u32 Z1535 32),Z5280,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2314,(R Z6207 u74 74),Z2314,Z2314⟩,⟨Z3317,Z7473,Z3317,Z3317⟩⟩,⟨⟨Z774,Z4911,Z774,Z774⟩,⟨Z1751,Z5432,Z1751,Z1751⟩,⟨(R u48 Z2469 48),(R Z6548 u52 52),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3500,(R (R Z7704 u25 25) u89 89),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z262,Z3832,Z262,Z262⟩,⟨(R u85 Z1126 85),Z5042,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R Z2025 u101 101),Z5638,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R (R Z2865 u52 52) u55 55),(R Z7044 u74 74),(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4124,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1395,Z5158,Z1395,Z1395⟩,⟨Z2212,Z6030,Z2212,Z2212⟩,⟨Z3086,(R (R Z7251 u52 52) u74 74),Z3086,Z3086⟩⟩,⟨⟨Z650,Z4738,Z650,Z650⟩,⟨(R u32 Z1579 32),Z5328,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2349 48),(R Z6269 u52 52),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3352,Z7524,Z3352,Z3352⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4934,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1797,(R Z5463 u127 127),Z1797,Z1797⟩,⟨(R u49 Z2501 49),Z6650,(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3615,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z925,Z4939,Z925,Z925⟩,⟨Z1814,Z5468,Z1814,Z1814⟩,⟨(R u113 Z2512 113),(R Z6672 u52 52),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z270 u2 2),Z3854,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u118 (R u85 Z1131 85) 118),Z5058,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R u48 Z2045 48),Z5656,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u119 Z2872 119),Z7066,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4156,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1406,Z5172,Z1406,Z1406⟩,⟨Z2225,Z6048,Z2225,Z2225⟩,⟨Z3094,(R Z7292 u74 74),Z3094,Z3094⟩⟩,⟨⟨(R Z666 u69 69),Z4745,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1601 96),Z5334,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2360 48),(R (R Z6306 u25 25) u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3384,Z7536,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3651,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z984 u81 81),Z4960,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1854,Z5513,Z1854,Z1854⟩,⟨(R u113 Z2604 113),(R (R Z6807 u25 25) u89 89),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z308,Z3878,Z308,Z308⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5079,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z5716 u127 127),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7125 u25 25) u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z545,Z4280,Z545,Z545⟩,⟨(R u96 Z1445 96),Z5211,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2242,Z6113,Z2242,Z2242⟩,⟨(R (R Z3152 u117 117) u127 127),(R (R Z7346 u25 25) u89 89),(R (R Z3152 u117 117) u127 127),(R (R Z3152 u117 117) u127 127)⟩⟩,⟨⟨(R Z718 u74 74),Z4781,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u32 Z1640 32),Z5368,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2401,(R Z6378 u52 52),Z2401,Z2401⟩,⟨Z3430,Z7594,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z172,Z3701,Z172,Z172⟩,⟨Z1023,Z4983,Z1023,Z1023⟩,⟨(R u37 Z1891 37),Z5589,(R u37 Z1891 37),(R u37 Z1891 37)⟩,⟨Z2676,(R Z6914 u74 74),Z2676,Z2676⟩⟩,⟨⟨(R Z347 u69 69),Z3988,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u96 Z1236 96),Z5105,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2146,(R Z5773 u127 127),Z2146,Z2146⟩,⟨Z2997,(R Z7189 u74 74),Z2997,Z2997⟩⟩,⟨⟨Z588,Z4460,Z588,Z588⟩,⟨(R u85 Z1512 85),Z5258,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2287 112),(R Z6178 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3207,Z7416,Z3207,Z3207⟩⟩,⟨⟨Z748,Z4863,Z748,Z748⟩,⟨(R u96 Z1658 96),(R Z5402 u127 127),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2456 48),(R (R Z6522 u25 25) u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3456,Z7632,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3767,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5013,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1977,Z5617,Z1977,Z1977⟩,⟨(R u118 (R Z2784 u117 117) 118),Z6970,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨Z391,Z4053,Z391,Z391⟩,⟨Z1348,Z5133,Z1348,Z1348⟩,⟨(R Z2185 u74 74),Z5970,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3048 u127 127),(R Z7224 u74 74),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨Z628,Z4660,Z628,Z628⟩,⟨(R u96 Z1556 96),Z5304,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2333,(R Z6226 u74 74),Z2333,Z2333⟩,⟨Z3322,(R Z7495 u52 52),Z3322,Z3322⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4916,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1761,Z5437,Z1761,Z1761⟩,⟨(R u112 Z2475 112),Z6574,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3510,(R (R (R Z7720 u25 25) u52 52) u89 89),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3619,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z932 u81 81),Z4944,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1822,Z5475,Z1822,Z1822⟩,⟨(R u118 (R u113 Z2549 113) 118),(R (R Z6737 u25 25) u89 89),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨Z288,Z3861,Z288,Z288⟩,⟨(R u118 Z1141 118),Z5064,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u112 Z2061 112),Z5667,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2924 113),(R (R Z7084 u25 25) u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z512,Z4213,Z512,Z512⟩,⟨(R Z1410 u89 89),(R Z5182 u127 127),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2230,Z6063,Z2230,Z2230⟩,⟨Z3103,Z7310,Z3103,Z3103⟩⟩,⟨⟨Z671,Z4758,Z671,Z671⟩,⟨(R Z1624 u127 127),Z5343,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u48 Z2364 48),Z6342,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3393,Z7550,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3661,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z989,Z4967,Z989,Z989⟩,⟨Z1866,Z5537,Z1866,Z1866⟩,⟨(R u119 (R u113 Z2614 113) 119),(R (R (R Z6833 u25 25) u52 52) u89 89),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨Z315,Z3882,Z315,Z315⟩,⟨(R u119 Z1193 119),Z5089,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2113,Z5727,Z2113,Z2113⟩,⟨Z2979,Z7135,Z2979,Z2979⟩⟩,⟨⟨Z556,Z4332,Z556,Z556⟩,⟨(R u96 Z1452 96),Z5217,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2255 48),(R (R Z6126 u25 25) u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3157 u117 117) u127 127),(R (R Z7352 u25 25) u89 89),(R (R Z3157 u117 117) u127 127),(R (R Z3157 u117 117) u127 127)⟩⟩,⟨⟨(R Z723 u74 74),Z4816,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1645 96),Z5376,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2406 48),(R (R Z6406 u25 25) u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3436,Z7602,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z180,Z3708,Z180,Z180⟩,⟨Z1029,(R Z4990 u127 127),Z1029,Z1029⟩,⟨(R u37 (R Z1897 u33 33) 37),Z5598,(R u37 (R Z1897 u33 33) 37),(R u37 (R Z1897 u33 33) 37)⟩,⟨Z2680,(R (R Z6935 u25 25) u89 89),Z2680,Z2680⟩⟩,⟨⟨(R Z352 u69 69),Z4012,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u96 Z1244 96),Z5116,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2158,Z5802,Z2158,Z2158⟩,⟨Z3006,(R Z7200 u74 74),Z3006,Z3006⟩⟩,⟨⟨Z600,Z4496,Z600,Z600⟩,⟨(R u32 Z1522 32),Z5262,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u37 Z2303 37),(R (R (R Z6190 u25 25) u74 74) u89 89),(R u37 Z2303 37),(R u37 Z2303 37)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7435 u25 25) u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z764,Z4878,Z764,Z764⟩,⟨Z1712,Z5418,Z1712,Z1712⟩,⟨(R u48 Z2461 48),Z6533,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3465,(R (R Z7694 u25 25) u89 89),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3774,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1095,Z5019,Z1095,Z1095⟩,⟨(R u119 Z2009 119),(R Z5624 u127 127),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 Z2823 119),(R (R (R Z6986 u25 25) u52 52) u89 89),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z401,Z4088,Z401,Z401⟩,⟨(R (R Z1357 u74 74) u89 89),Z5143,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2189,(R (R Z5987 u25 25) u89 89),Z2189,Z2189⟩,⟨Z3052,(R (R (R Z7239 u25 25) u74 74) u89 89),Z3052,Z3052⟩⟩,⟨⟨Z638,Z4677,Z638,Z638⟩,⟨(R u96 Z1560 96),Z5315,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2342 u101 101),Z6242,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3327,(R (R Z7513 u25 25) u89 89),Z3327,Z3327⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4924,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1770,Z5447,Z1770,Z1770⟩,⟨(R u112 Z2479 112),Z6594,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3530,(R (R Z7731 u25 25) u89 89),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3635,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z941,Z4952,Z941,Z941⟩,⟨Z1845,Z5488,Z1845,Z1845⟩,⟨(R u118 (R u113 Z2553 113) 118),(R (R (R Z6753 u25 25) u74 74) u89 89),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z293,Z3866,Z293,Z293⟩,⟨(R u85 Z1175 85),Z5069,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u112 Z2070 112),Z5675,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2936 113),(R Z7101 u52 52),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z531,Z4229,Z531,Z531⟩,⟨(R u32 Z1414 32),(R Z5186 u127 127),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2234,Z6076,Z2234,Z2234⟩,⟨Z3109,Z7322,Z3109,Z3109⟩⟩,⟨⟨Z680,Z4771,Z680,Z680⟩,⟨(R u32 Z1630 32),Z5347,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2378 112),(R (R Z6359 u25 25) u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3399,(R (R Z7579 u25 25) u89 89),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z141,Z3668,Z141,Z141⟩,⟨Z1010,Z4971,Z1010,Z1010⟩,⟨(R u37 Z1874 37),(R Z5550 u127 127),(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨Z2659,(R Z6842 u52 52),Z2659,Z2659⟩⟩,⟨⟨(R Z323 u3 3),Z3886,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1209 32),Z5093,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2133,Z5743,Z2133,Z2133⟩,⟨Z2986,Z7156,Z2986,Z2986⟩⟩,⟨⟨Z561,Z4352,Z561,Z561⟩,⟨Z1463,Z5236,Z1463,Z1463⟩,⟨(R u112 Z2273 112),Z6134,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3181,Z7381,Z3181,Z3181⟩⟩,⟨⟨Z737,Z4843,Z737,Z737⟩,⟨(R u96 Z1649 96),Z5383,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2410 48),(R Z6428 u52 52),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3445,Z7615,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z186,Z3758,Z186,Z186⟩,⟨Z1036,Z4994,Z1036,Z1036⟩,⟨(R Z1950 u54 54),Z5603,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 Z2774 118),(R Z6953 u52 52),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z365,Z4021,Z365,Z365⟩,⟨Z1307,Z5120,Z1307,Z1307⟩,⟨Z2165,Z5879,Z2165,Z2165⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7206 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z614 u74 74),Z4572,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1532 32),Z5266,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u37 Z2310 37),(R Z6198 u74 74),(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7442 u25 25) u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z771,Z4907,Z771,Z771⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5424,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2466 48),Z6543,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3493,(R (R (R Z7699 u25 25) u52 52) u89 89),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z255,Z3829,Z255,Z255⟩,⟨(R u85 Z1122 85),Z5031,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2021,Z5632,Z2021,Z2021⟩,⟨(R (R u119 (R Z2837 u117 117) 119) u127 127),Z6994,(R (R u119 (R Z2837 u117 117) 119) u127 127),(R (R u119 (R Z2837 u117 117) 119) u127 127)⟩⟩,⟨⟨(R u65 Z443 65),Z4104,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1380,(R Z5147 u127 127),Z1380,Z1380⟩,⟨Z2204,(R Z6006 u52 52),Z2204,Z2204⟩,⟨Z3080,(R (R (R Z7246 u25 25) u74 74) u89 89),Z3080,Z3080⟩⟩,⟨⟨(R Z644 u9 9),Z4734,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1575 32),Z5320,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2346 u101 101),Z6255,(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3337,(R (R Z7520 u25 25) u89 89),Z3337,Z3337⟩⟩,⟨⟨Z883,Z4931,Z883,Z883⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5457,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2484 112),Z6641,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3543,(R Z7757 u52 52),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3642,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z967,Z4956,Z967,Z967⟩,⟨Z1850,(R Z5498 u127 127),Z1850,Z1850⟩,⟨(R u113 Z2557 113),(R (R Z6782 u25 25) u89 89),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z297 u69 69),Z3874,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 Z1185 85),Z5073,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u112 Z2076 112),(R Z5697 u127 127),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2962,(R (R Z7118 u25 25) u89 89),Z2962,Z2962⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4256,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1430 32),Z5199,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2238,Z6098,Z2238,Z2238⟩,⟨(R Z3130 u57 57),Z7330,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z695,Z4776,Z695,Z695⟩,⟨(R u32 Z1636 32),Z5354,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2388 112),Z6365,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3418,(R (R Z7586 u25 25) u89 89),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z161,Z3677,Z161,Z161⟩,⟨Z1017,Z4979,Z1017,Z1017⟩,⟨(R u37 Z1881 37),Z5567,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2672,Z6888,Z2672,Z2672⟩⟩,⟨⟨Z335,Z3977,Z335,Z335⟩,⟨(R u32 Z1221 32),Z5100,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2140,Z5754,Z2140,Z2140⟩,⟨Z2993,(R Z7175 u74 74),Z2993,Z2993⟩⟩,⟨⟨Z565,Z4432,Z565,Z565⟩,⟨(R u85 Z1500 85),Z5241,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2280 112),Z6158,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3190,(R Z7405 u52 52),Z3190,Z3190⟩⟩,⟨⟨Z741,Z4859,Z741,Z741⟩,⟨(R u96 Z1654 96),Z5391,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2431 112),(R (R Z6508 u25 25) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3451,(R Z7621 u52 52),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z190,Z3762,Z190,Z190⟩,⟨Z1040,(R Z5001 u127 127),Z1040,Z1040⟩,⟨Z1968,Z5610,Z1968,Z1968⟩,⟨(R u118 Z2780 118),Z6964,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z379,Z4037,Z379,Z379⟩,⟨Z1325,Z5127,Z1325,Z1325⟩,⟨Z2176,Z5954,Z2176,Z2176⟩,⟨Z3035,(R (R (R Z7216 u25 25) u74 74) u89 89),Z3035,Z3035⟩⟩,⟨⟨Z620,(R Z4620 u127 127),Z620,Z620⟩,⟨(R u96 Z1546 96),Z5287,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u37 Z2315 37),(R (R Z6209 u52 52) u74 74),(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨Z3318,(R Z7476 u52 52),Z3318,Z3318⟩⟩,⟨⟨Z775,Z4912,Z775,Z775⟩,⟨Z1752,Z5433,Z1752,Z1752⟩,⟨(R u48 Z2471 48),Z6557,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3501,(R (R (R Z7712 u25 25) u52 52) u89 89),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z263,Z3842,Z263,Z263⟩,⟨(R u85 Z1127 85),(R Z5046 u127 127),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u48 Z2032 48),(R Z5642 u127 127),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2866 u52 52) u54 54),(R Z7051 u74 74),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨Z471,Z4128,Z471,Z471⟩,⟨Z1396,Z5159,Z1396,Z1396⟩,⟨Z2217,(R Z6034 u74 74),Z2217,Z2217⟩,⟨Z3087,(R Z7256 u74 74),Z3087,Z3087⟩⟩,⟨⟨Z654,Z4741,Z654,Z654⟩,⟨(R u32 Z1581 32),Z5330,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2350 48),(R Z6270 u52 52),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3372,(R Z7525 u52 52),Z3372,Z3372⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4935,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1798,Z5464,Z1798,Z1798⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R Z6661 u52 52),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z929,Z4940,Z929,Z929⟩,⟨Z1815,(R Z5472 u127 127),Z1815,Z1815⟩,⟨(R u113 Z2513 113),Z6710,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z272 u2 2),Z3855,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u118 Z1137 118),Z5060,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u48 Z2048 48),Z5658,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 Z2873 119),Z7069,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4164,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R Z1407 u89 89),Z5173,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2226,Z6050,Z2226,Z2226⟩,⟨Z3099,Z7294,Z3099,Z3099⟩⟩,⟨⟨(R Z668 u69 69),Z4746,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1603 96),(R Z5339 u127 127),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2361 48),(R (R Z6308 u25 25) u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3385,Z7538,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3654,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z985 u81 81),Z4961,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1856,Z5514,Z1856,Z1856⟩,⟨(R u113 Z2605 113),(R (R Z6829 u25 25) u89 89),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z309,Z3879,Z309,Z309⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5081,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5720,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2973,(R (R Z7126 u25 25) u89 89),Z2973,Z2973⟩⟩,⟨⟨Z548,Z4288,Z548,Z548⟩,⟨(R u96 Z1446 96),Z5213,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2243 48),Z6114,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3153 u117 117) u127 127),(R (R (R Z7347 u25 25) u52 52) u89 89),(R (R Z3153 u117 117) u127 127),(R (R Z3153 u117 117) u127 127)⟩⟩,⟨⟨(R Z719 u74 74),Z4789,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u32 Z1642 32),Z5373,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2402 48),(R Z6380 u52 52),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3432,Z7596,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z175,Z3703,Z175,Z175⟩,⟨Z1024,Z4984,Z1024,Z1024⟩,⟨(R u37 (R Z1893 u33 33) 37),Z5591,(R u37 (R Z1893 u33 33) 37),(R u37 (R Z1893 u33 33) 37)⟩,⟨Z2677,Z6919,Z2677,Z2677⟩⟩,⟨⟨(R Z348 u69 69),Z3997,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u96 Z1238 96),Z5108,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2153,Z5796,Z2153,Z2153⟩,⟨Z2998,(R (R (R Z7191 u25 25) u74 74) u89 89),Z2998,Z2998⟩⟩,⟨⟨Z590,Z4464,Z590,Z590⟩,⟨(R Z1515 u89 89),Z5259,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2295,(R Z6180 u74 74),Z2295,Z2295⟩,⟨Z3234,(R Z7417 u52 52),Z3234,Z3234⟩⟩,⟨⟨Z749,Z4865,Z749,Z749⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5403,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2457 48),(R (R Z6525 u25 25) u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3460,(R (R Z7688 u25 25) u89 89),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3769,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5014,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u37 Z1978 37),Z5618,(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨(R u118 (R Z2785 u117 117) 118),(R (R Z6982 u25 25) u89 89),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨Z392,Z4060,Z392,Z392⟩,⟨(R (R Z1354 u74 74) u89 89),Z5138,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R Z2186 u74 74),Z5974,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3049,(R Z7225 u74 74),Z3049,Z3049⟩⟩,⟨⟨Z632,Z4664,Z632,Z632⟩,⟨(R u96 Z1557 96),Z5305,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2334,(R Z6230 u74 74),Z2334,Z2334⟩,⟨Z3323,Z7499,Z3323,Z3323⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z4920 u127 127),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1762,(R Z5442 u127 127),Z1762,Z1762⟩,⟨(R u112 Z2476 112),(R Z6577 u52 52),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3512,(R (R (R Z7721 u25 25) u52 52) u89 89),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3620,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z933 u81 81),Z4945,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1840,Z5476,Z1840,Z1840⟩,⟨(R u113 Z2550 113),(R Z6742 u52 52),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z289,Z3862,Z289,Z289⟩,⟨Z1148,Z5066,Z1148,Z1148⟩,⟨(R u112 Z2064 112),(R Z5671 u127 127),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2927 113),Z7088,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z518,Z4216,Z518,Z518⟩,⟨Z1411,Z5183,Z1411,Z1411⟩,⟨Z2231,Z6064,Z2231,Z2231⟩,⟨Z3104,Z7313,Z3104,Z3104⟩⟩,⟨⟨Z676,Z4763,Z676,Z676⟩,⟨(R u32 Z1627 32),Z5344,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2375 112),Z6349,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3394,Z7551,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3663,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z991,Z4968,Z991,Z991⟩,⟨Z1869,Z5542,Z1869,Z1869⟩,⟨(R u113 Z2615 113),(R (R Z6836 u25 25) u89 89),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z316,Z3883,Z316,Z316⟩,⟨(R u119 Z1194 119),Z5090,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2115,Z5733,Z2115,Z2115⟩,⟨Z2982,Z7138,Z2982,Z2982⟩⟩,⟨⟨Z557,Z4336,Z557,Z557⟩,⟨(R u96 Z1456 96),Z5224,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2260 48),(R (R Z6128 u25 25) u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3158,Z7360,Z3158,Z3158⟩⟩,⟨⟨Z724,Z4821,Z724,Z724⟩,⟨(R u96 Z1646 96),Z5377,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2407 48),Z6410,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3437,Z7603,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z182,Z3710,Z182,Z182⟩,⟨Z1031,Z4991,Z1031,Z1031⟩,⟨Z1924,Z5599,Z1924,Z1924⟩,⟨(R u49 (R u37 Z2698 37) 49),Z6939,(R u49 (R u37 Z2698 37) 49),(R u49 (R u37 Z2698 37) 49)⟩⟩,⟨⟨Z353,Z4013,Z353,Z353⟩,⟨(R u96 Z1245 96),Z5117,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2159,(R Z5806 u127 127),Z2159,Z2159⟩,⟨Z3009,(R Z7201 u74 74),Z3009,Z3009⟩⟩,⟨⟨Z611,Z4536,Z611,Z611⟩,⟨(R u32 Z1523 32),Z5263,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u37 Z2304 37),(R Z6193 u74 74),(R u37 Z2304 37),(R u37 Z2304 37)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7437 u25 25) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z765,Z4904,Z765,Z765⟩,⟨Z1723,Z5421,Z1723,Z1723⟩,⟨(R u48 Z2462 48),Z6535,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3467,(R (R Z7695 u25 25) u89 89),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3823,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R (R Z1117 u21 21) u54 54),(R Z5020 u127 127),(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨Z2010,Z5625,Z2010,Z2010⟩,⟨(R (R u119 (R Z2834 u117 117) 119) u127 127),(R (R Z6989 u25 25) u89 89),(R (R u119 (R Z2834 u117 117) 119) u127 127),(R (R u119 (R Z2834 u117 117) 119) u127 127)⟩⟩,⟨⟨Z403,Z4089,Z403,Z403⟩,⟨(R (R Z1358 u74 74) u89 89),Z5144,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2191,Z5990,Z2191,Z2191⟩,⟨Z3075,(R (R (R Z7241 u25 25) u74 74) u89 89),Z3075,Z3075⟩⟩,⟨⟨(R Z639 u9 9),(R Z4692 u127 127),(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1561 96),Z5317,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R Z2343 u101 101),(R (R Z6250 u25 25) u89 89),(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3328,(R (R Z7515 u25 25) u89 89),Z3328,Z3328⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4926,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5448,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2480 112),Z6598,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3531,(R (R Z7732 u25 25) u89 89),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3637,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z959 u3 3) u51 51),Z4953,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1846,Z5489,Z1846,Z1846⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z6755 u74 74),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨(R Z294 u69 69),Z3868,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 Z1177 85),Z5070,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u112 Z2071 112),(R Z5679 u127 127),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2946,Z7104,Z2946,Z2946⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4232,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1419 32),Z5196,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2235,(R Z6080 u52 52),Z2235,Z2235⟩,⟨Z3115,Z7323,Z3115,Z3115⟩⟩,⟨⟨Z692,Z4773,Z692,Z692⟩,⟨(R u32 Z1632 32),(R Z5351 u127 127),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2385 112),Z6361,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3412,(R (R Z7581 u25 25) u89 89),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z158,Z3670,Z158,Z158⟩,⟨(R Z1014 u52 52),Z4972,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 Z1875 37),Z5552,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2664,Z6855,Z2664,Z2664⟩⟩,⟨⟨(R Z326 u3 3),Z3894,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1212 32),Z5095,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2134,Z5744,Z2134,Z2134⟩,⟨Z2988,(R Z7160 u52 52),Z2988,Z2988⟩⟩,⟨⟨Z562,Z4397,Z562,Z562⟩,⟨Z1466,Z5237,Z1466,Z1466⟩,⟨(R u112 Z2274 112),Z6142,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3182 u54 54),Z7397,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z738,Z4844,Z738,Z738⟩,⟨(R u96 Z1650 96),Z5384,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2411 48),(R (R Z6494 u25 25) u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3446,Z7616,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z187,Z3759,Z187,Z187⟩,⟨Z1037,Z4995,Z1037,Z1037⟩,⟨(R u118 Z1962 118),(R Z5607 u127 127),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 Z2775 118),Z6958,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z372,Z4024,Z372,Z372⟩,⟨Z1321,Z5121,Z1321,Z1321⟩,⟨Z2167,(R Z5887 u74 74),Z2167,Z2167⟩,⟨Z3028,(R Z7208 u74 74),Z3028,Z3028⟩⟩,⟨⟨Z616,(R Z4588 u127 127),Z616,Z616⟩,⟨(R u32 Z1533 32),(R Z5267 u127 127),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u37 Z2312 37),(R Z6205 u74 74),(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7443 u25 25) u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z772,Z4908,Z772,Z772⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z5430 u127 127),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2467 48),(R Z6545 u52 52),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3495,(R (R Z7702 u25 25) u89 89),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z257,Z3830,Z257,Z257⟩,⟨(R u85 Z1124 85),(R Z5035 u127 127),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u119 Z2022 119),Z5633,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R (R u119 (R Z2839 u117 117) 119) u127 127),(R Z7025 u52 52),(R (R u119 (R Z2839 u117 117) 119) u127 127),(R (R u119 (R Z2839 u117 117) 119) u127 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4120 u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1381 u25 25),Z5150,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2205,(R Z6008 u52 52),Z2205,Z2205⟩,⟨Z3081,(R (R (R Z7247 u25 25) u74 74) u89 89),Z3081,Z3081⟩⟩,⟨⟨Z647,Z4735,Z647,Z647⟩,⟨(R u32 Z1576 32),Z5321,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2347 u101 101),Z6257,(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3339,(R (R Z7521 u25 25) u89 89),Z3339,Z3339⟩⟩,⟨⟨Z894,Z4932,Z894,Z894⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5458,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2485 112),Z6643,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3564,Z7768,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3644,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z971,Z4957,Z971,Z971⟩,⟨Z1851,(R Z5502 u127 127),Z1851,Z1851⟩,⟨(R u113 Z2558 113),(R (R Z6795 u25 25) u89 89),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z298 u69 69),Z3875,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1186 85),Z5075,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2083,(R Z5701 u127 127),Z2083,Z2083⟩,⟨Z2965,(R (R Z7119 u25 25) u89 89),Z2965,Z2965⟩⟩,⟨⟨Z541,Z4264,Z541,Z541⟩,⟨(R u32 Z1432 32),Z5202,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2239,(R Z6102 u74 74),Z2239,Z2239⟩,⟨Z3137,Z7331,Z3137,Z3137⟩⟩,⟨⟨Z697,Z4777,Z697,Z697⟩,⟨(R u32 Z1637 32),Z5356,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2389 112),Z6373,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3420,(R (R Z7587 u25 25) u89 89),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3684,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1018,Z4980,Z1018,Z1018⟩,⟨(R u37 Z1885 37),(R Z5571 u127 127),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2673,(R (R Z6890 u25 25) u89 89),Z2673,Z2673⟩⟩,⟨⟨Z336,Z3981,Z336,Z336⟩,⟨(R u96 Z1229 96),(R Z5101 u127 127),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2143,(R Z5760 u127 127),Z2143,Z2143⟩,⟨Z2994,(R (R (R Z7177 u25 25) u74 74) u89 89),Z2994,Z2994⟩⟩,⟨⟨Z567,Z4436,Z567,Z567⟩,⟨(R u85 Z1501 85),Z5242,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2281 112),Z6162,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u118 Z3192 118),Z7410,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z742,Z4860,Z742,Z742⟩,⟨(R u96 Z1655 96),(R Z5396 u127 127),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2432 112),(R (R (R Z6509 u25 25) u52 52) u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3452,(R Z7622 u52 52),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z191,Z3763,Z191,Z191⟩,⟨Z1041,Z5002,Z1041,Z1041⟩,⟨(R u118 Z1969 118),Z5611,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 (R Z2781 u117 117) 118),(R Z6965 u52 52),(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨Z380,(R Z4045 u127 127),Z380,Z380⟩,⟨Z1327,Z5128,Z1327,Z1327⟩,⟨Z2179,Z5958,Z2179,Z2179⟩,⟨Z3045,(R Z7217 u74 74),Z3045,Z3045⟩⟩,⟨⟨Z621,Z4625,Z621,Z621⟩,⟨(R u96 Z1547 96),Z5293,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2327,(R (R Z6210 u52 52) u74 74),Z2327,Z2327⟩,⟨Z3319,(R (R Z7490 u25 25) u89 89),Z3319,Z3319⟩⟩,⟨⟨Z777,Z4913,Z777,Z777⟩,⟨Z1756,Z5434,Z1756,Z1756⟩,⟨(R u112 Z2472 112),Z6561,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3503,(R (R Z7715 u25 25) u89 89),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z267,Z3847,Z267,Z267⟩,⟨(R u118 (R u85 Z1128 85) 118),Z5047,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R u48 Z2035 48),(R Z5646 u127 127),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u119 (R u118 Z2867 118) 119),Z7055,(R u119 (R u118 Z2867 118) 119),(R u119 (R u118 Z2867 118) 119)⟩⟩,⟨⟨Z472,Z4132,Z472,Z472⟩,⟨Z1403,Z5160,Z1403,Z1403⟩,⟨Z2219,Z6038,Z2219,Z2219⟩,⟨Z3088,(R (R Z7272 u52 52) u74 74),Z3088,Z3088⟩⟩,⟨⟨Z656,Z4742,Z656,Z656⟩,⟨(R u32 Z1582 32),Z5331,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2351 48),(R Z6272 u52 52),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3375,Z7528,Z3375,Z3375⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),(R Z4936 u127 127),(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1800,Z5465,Z1800,Z1800⟩,⟨(R u113 Z2506 113),(R Z6662 u52 52),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3594⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27731 ok27731)
