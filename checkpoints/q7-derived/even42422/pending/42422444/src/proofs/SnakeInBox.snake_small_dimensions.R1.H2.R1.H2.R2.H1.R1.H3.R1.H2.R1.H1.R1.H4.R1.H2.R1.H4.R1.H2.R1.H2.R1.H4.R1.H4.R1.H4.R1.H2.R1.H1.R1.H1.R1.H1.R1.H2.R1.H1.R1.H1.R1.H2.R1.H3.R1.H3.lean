import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s28254 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 918813493921603600) (lf 548875) (lf 548875)) (node (lf 11611185293) (lf 7600959373956556062766) (lf 11611185293) (lf 11611185293)) (node (lf 121509793800333) (lf 9076707886164538376200) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023543) (lf 137452242026566) (lf 2023543) (lf 2023543))) (node (node (lf 95117487743109) (lf 1135009369000796218) (lf 95117487743109) (lf 95117487743109)) (node (lf 3825639449) (lf 9372026965513663807564) (lf 3825639449) (lf 3825639449)) (node (lf 1540282755513507910) (lf 129751768203276) (lf 1540282755513507910) (lf 1540282755513507910)) (lf 1153060609606779068)) (node (node (lf 14429905031) (lf 6715326497336932417564) (lf 14429905031) (lf 14429905031)) (node (lf 516157) (lf 882794047180668942) (lf 516157) (lf 516157)) (node (lf 16980353181) (lf 91269800181786) (lf 16980353181) (lf 16980353181)) (lf 3391773)) (node (node (lf 95119098552453) (lf 8043618172535514284062) (lf 95119098552453) (lf 95119098552453)) (node (lf 40136939708425) (lf 1126008766681628705) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621357445551554600) (lf 7453367402570055188518) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3318163))) (node (node (node (lf 11208351879) (lf 810733699330375708) (lf 11208351879) (lf 11208351879)) (node (lf 855780697969049742) (lf 9150539922645040398388) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122609439695047) (lf 639588120685297676) (lf 122609439695047) (lf 122609439695047)) (node (lf 9372063017957968363734) (lf 1062977063193772136) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 17043571204107) (lf 5829873768000938803216) (lf 17043571204107) (lf 17043571204107)) (node (lf 8254890043) (lf 9372081016405773746266) (lf 8254890043) (lf 8254890043)) (node (lf 5973401625) (lf 9224065669270903930894) (lf 5973401625) (lf 5973401625)) (lf 2105597)) (node (node (lf 32437673615371) (lf 6862963500321660567580) (lf 32437673615371) (lf 32437673615371)) (node (lf 1515681) (lf 1044919784603189274) (lf 1515681) (lf 1515681)) (node (lf 17114587343) (lf 909811794909413402) (lf 17114587343) (lf 17114587343)) (lf 3424553)) (node (node (lf 100617059377319) (lf 9298140884738121613342) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912455598217) (lf 141303082811500) (lf 114912455598217) (lf 114912455598217)) (node (lf 8255283307) (lf 9224416963235979001894) (lf 8255283307) (lf 8255283307)) (lf 3309929))) (node (node (node (lf 92918464454789) (lf 927833887450095656) (lf 92918464454789) (lf 92918464454789)) (node (lf 16174686353) (lf 9298276005921082507318) (lf 16174686353) (lf 16174686353)) (node (lf 5436448785) (lf 7231871351402665394188) (lf 5436448785) (lf 5436448785)) (lf 69827377979499)) (node (node (lf 783713206245908614) (lf 7600959357463881646096) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8389107757) (lf 1157516372826439688) (lf 8389107757) (lf 8389107757)) (node (lf 1794139) (lf 891790799330131982) (lf 1794139) (lf 1794139)) (lf 3449251)) (node (node (lf 1946378253) (lf 8855274910680699322396) (lf 1946378253) (lf 1946378253)) (node (lf 117111747322053) (lf 1157562554194542628) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810593) (lf 7231871364596804927524) (lf 1810593) (lf 1810593)) (lf 3408193)) (node (node (lf 89464347826477860678582280) (lf 8855274917277769089064) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 99740291233317385855918146) (lf 78074452492296) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 139104396091597) (lf 909834884653596740) (lf 139104396091597) (lf 139104396091597)) (lf 3342709))) (node (node (node (lf 1812045835) (lf 927837185984978990) (lf 1812045835) (lf 1812045835)) (node (lf 12349513892) (lf 9298239979323086733370) (lf 12349513892) (lf 12349513892)) (node (lf 16309248215) (lf 8560181039900245147660) (lf 16309248215) (lf 16309248215)) (lf 139105067032763)) (node (node (lf 6493974569610265067656) (lf 7379409281792660979736) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8523341883) (lf 1157515273583230988) (lf 8523341883) (lf 8523341883)) (node (lf 6241869853) (lf 135249460641806) (lf 6241869853) (lf 6241869853)) (lf 3490065)) (node (node (lf 8191210140627843104910) (lf 7379454321087469649950) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1468216364308684866) (lf 1157554859760517188) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 15906676933) (lf 108862657576996) (lf 15906676933) (lf 15906676933)) (lf 3342663)) (node (node (lf 8560118009301034123400) (lf 9372062974519473537064) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 100344237589254090412032012) (lf 7453232278088559411208) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1153054011597586640) (lf 8560199086184591867974) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3441021)))) (node (node (node (node (lf 9463472261) (lf 756688304778575896) (lf 9463472261) (lf 9463472261)) (node (lf 15906218125) (lf 9150512897748741242926) (lf 15906218125) (lf 15906218125)) (node (lf 8707800064226900869260) (lf 1062924286635638792) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826975031351) (lf 1044946172009840714) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 112711552868493) (lf 1080976068271767619) (lf 112711552868493) (lf 112711552868493)) (node (lf 8120639513) (lf 9371909873022863589454) (lf 8120639513) (lf 8120639513)) (node (lf 1777879) (lf 9396191244) (lf 1777879) (lf 1777879)) (lf 115457138711704186634616894)) (node (node (lf 117659959230598) (lf 7600770212876601507868) (lf 117659959230598) (lf 117659959230598)) (node (lf 499761) (lf 1157552657113350158) (lf 499761) (lf 499761)) (node (lf 6376087583) (lf 8707745992987516633114) (lf 6376087583) (lf 6376087583)) (lf 3178789)) (node (node (lf 125905692565637) (lf 9371783745845017919518) (lf 125905692565637) (lf 125905692565637)) (node (lf 99135164195684672269221896) (lf 17248632906) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 128108608430249) (lf 9224254833649393369126) (lf 128108608430249) (lf 128108608430249)) (lf 3473761))) (node (node (node (lf 13356032135) (lf 927827290380328988) (lf 13356032135) (lf 13356032135)) (node (lf 3288670225) (lf 9297996782744185028662) (lf 3288670225) (lf 3288670225)) (node (lf 999913480378728646) (lf 6125012663782550487052) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 9372058511608756486326) (lf 1108013059601760360) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 43433863553039) (lf 6198817656675055681552) (lf 43433863553039) (lf 43433863553039)) (node (lf 16845873339) (lf 9372081032898448162936) (lf 16845873339) (lf 16845873339)) (node (lf 5973286937) (lf 7305793436785970806798) (lf 5973286937) (lf 5973286937)) (lf 3187075)) (node (node (lf 10404224882845128286218) (lf 7379481341585722294300) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 2105505) (lf 17248239642) (lf 2105505) (lf 2105505)) (node (lf 778329) (lf 9076843004048964386842) (lf 778329) (lf 778329)) (lf 3391789)) (node (node (lf 127005875364007) (lf 7600842277067709333544) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107668906121) (lf 17249026170) (lf 128107668906121) (lf 128107668906121)) (node (lf 68727060930667) (lf 135251071254566) (lf 68727060930667) (lf 68727060930667)) (lf 3342701))) (node (node (node (lf 110512261111941) (lf 1116985074618228776) (lf 110512261111941) (lf 110512261111941)) (node (lf 20535787572) (lf 8855337977568157040698) (lf 20535787572) (lf 20535787572)) (node (lf 14027448525) (lf 8707610877302113878028) (lf 14027448525) (lf 14027448525)) (lf 68727732002875)) (node (node (lf 927837191354310790) (lf 9150485859658302554128) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12685107357) (lf 1157533965012746248) (lf 12685107357) (lf 12685107357)) (node (lf 16846135515) (lf 111060204470286) (lf 16846135515) (lf 16846135515)) (lf 3383707)) (node (node (lf 990879889489084556) (lf 8043681221830785957916) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 117111747289221) (lf 909818394999078950) (lf 117111747289221) (lf 117111747289221)) (node (lf 2105553) (lf 747687705881919524) (lf 2105553) (lf 2105553)) (lf 3522881)) (node (node (lf 92919941079177) (lf 7600959370658021179432) (lf 92919941079177) (lf 92919941079177)) (node (lf 99740291233317385788735498) (lf 7305604282303086018568) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104127590573) (lf 1044942873474957380) (lf 139104127590573) (lf 139104127590573)) (lf 3449251))) (node (node (node (lf 5033385995) (lf 1144009971319988270) (lf 5033385995) (lf 5033385995)) (node (lf 7986421815) (lf 9371864833728054919240) (lf 7986421815) (lf 7986421815)) (node (lf 16242131156) (lf 9076689873965052117004) (lf 16242131156) (lf 16242131156)) (lf 1144052860663316666)) (node (node (lf 7674638256168252833928) (lf 7379508360984463310872) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8523341871) (lf 1157532865769537548) (lf 8523341871) (lf 8523341871)) (node (lf 8389369933) (lf 7231862351899992031258) (lf 8389369933) (lf 8389369933)) (lf 3293461)) (node (node (lf 270361) (lf 6862972508620426952734) (lf 270361) (lf 270361)) (node (lf 127007486189767) (lf 1126007669787672644) (lf 127007486189767) (lf 127007486189767)) (node (lf 16577798375) (lf 111061680865316) (lf 16577798375) (lf 16577798375)) (lf 3539273)) (node (node (lf 12483674284) (lf 9297969755648862617644) (lf 12483674284) (lf 12483674284)) (node (lf 130306155323595) (lf 747672312719130632) (lf 130306155323595) (lf 130306155323595)) (node (lf 9445818463007429755056) (lf 9076707920249398837318) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3359103)))) (node (node (node (node (lf 13221601413) (lf 900803493190197272) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488437388) (lf 9372080992216517935150) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1695823) (lf 5682236762817187397644) (lf 1695823) (lf 1695823)) (node (lf 140204444672231) (lf 9076861044835752968266) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 112711552966797) (lf 1117009263874179139) (lf 112711552966797) (lf 112711552966797)) (node (lf 16711622839) (lf 9372081009808703979598) (lf 16711622839) (lf 16711622839)) (node (lf 1827031) (lf 6051225688587089690638) (lf 1827031) (lf 1827031)) (lf 1153061709118423230)) (node (node (lf 12416393353) (lf 8855148809891132719132) (lf 12416393353) (lf 12416393353)) (node (lf 1564849) (lf 88520216444942) (lf 1564849) (lf 1564849)) (node (lf 8523603999) (lf 7453376403172240179226) (lf 8523603999) (lf 8523603999)) (lf 3309861)) (node (node (lf 1026919682362613892) (lf 8043699237328807100446) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 119310502125765) (lf 1157562556744679498) (lf 119310502125765) (lf 119310502125765)) (node (lf 132506789159081) (lf 9224263840848648126502) (lf 132506789159081) (lf 132506789159081)) (lf 3162467))) (node (node (node (lf 40134926016521) (lf 1134992876326379548) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879702697) (lf 9371864823832450269238) (lf 11879702697) (lf 11879702697)) (node (lf 999913480378695822) (lf 8707556834106585333772) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 113643749955258445145505848) (lf 137454792163436) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 9961593105864873598986) (lf 8855148803294062952464) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1126004373065261210) (lf 141303082745889) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711885015) (lf 107761669537806) (lf 16711885015) (lf 16711885015)) (lf 3252619)) (node (node (lf 120409073885339) (lf 8043591149838238384156) (lf 120409073885339) (lf 120409073885339)) (node (lf 614467) (lf 909817295487451172) (lf 614467) (lf 614467)) (node (lf 1827037) (lf 9076861018447473901594) (lf 1827037) (lf 1827037)) (lf 3162419)) (node (node (lf 1035923583082487942) (lf 7822230227550390878248) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8560262138234951729288) (lf 76974940848136) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 59930564993069) (lf 8560181070686570725444) (lf 59930564993069) (lf 59930564993069)) (lf 3441009))) (node (node (node (lf 110512261243017) (lf 918828887084392492) (lf 110512261243017) (lf 110512261243017)) (node (lf 434213) (lf 8043699252721969889338) (lf 434213) (lf 434213)) (node (lf 14027432137) (lf 7453367388276404027404) (lf 14027432137) (lf 14027432137)) (lf 69827243499579)) (node (node (lf 26939175854089) (lf 9371873810140984098832) (lf 26939175854089) (lf 26939175854089)) (node (lf 16980091061) (lf 1157554855733985288) (lf 16980091061) (lf 16980091061)) (node (lf 14967070875) (lf 127552879132686) (lf 14967070875) (lf 14967070875)) (lf 3178765)) (node (node (lf 1302559) (lf 8043735265026314502172) (lf 1302559) (lf 1302559)) (node (lf 954875284611965060) (lf 141298385190950) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 23757406274) (lf 8560172045895129923620) (lf 23757406274) (lf 23757406274)) (lf 3227973)) (node (node (lf 97318121808009) (lf 9371864816135868874792) (lf 97318121808009) (lf 97318121808009)) (node (lf 14631403723) (lf 693629117190586376) (lf 14631403723) (lf 14631403723)) (node (lf 1135039063399366828) (lf 1062957271984472132) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3187075))) (node (node (node (lf 42333143965709) (lf 954862082686738484) (lf 42333143965709) (lf 42333143965709)) (node (lf 135802102669479) (lf 9371927884122838220872) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327672045637) (lf 111060070252556) (lf 64327672045637) (lf 64327672045637)) (lf 68727732084845)) (node (node (lf 5704687645) (lf 8043618169236979400728) (lf 5704687645) (lf 5704687645)) (node (lf 12819325087) (lf 10805673996) (lf 12819325087) (lf 12819325087)) (node (lf 14832853197) (lf 8707601877799440515098) (lf 14832853197) (lf 14832853197)) (lf 3424537)) (node (node (lf 1319065) (lf 8043591150937750011934) (lf 1319065) (lf 1319065)) (node (lf 1035945575865450695) (lf 1157536168196784198) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16577781927) (lf 127554355527716) (lf 16577781927) (lf 16577781927)) (lf 3293515)) (node (node (lf 1417261) (lf 9150539918246993887276) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 107761266884616) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727597867093) (lf 1044943972986585158) (lf 68727597867093) (lf 68727597867093)) (lf 684626312694005776)))) (node (node (node (node (lf 1122439) (lf 711654507528044572) (lf 1122439) (lf 1122439)) (node (lf 12819226791) (lf 7822320306140008218676) (lf 12819226791) (lf 12819226791)) (node (lf 12322848423588720623686) (lf 7453124193896525578252) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 140204310421719) (lf 1107996566927343690) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 918828892453732493) (lf 1117024657037197379) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416524441) (lf 9298239996915272777818) (lf 12416524441) (lf 12416524441)) (node (lf 16577650887) (lf 8559982882616152113166) (lf 16577650887) (lf 16577650887)) (lf 1056893)) (node (node (lf 17044376608779) (lf 6641584557038233780252) (lf 17044376608779) (lf 17044376608779)) (node (lf 1548465) (lf 882794047985975322) (lf 1548465) (lf 1548465)) (node (lf 14967070879) (lf 891797396399898650) (lf 14967070879) (lf 14967070879)) (lf 3227943)) (node (node (lf 1324087980348211239) (lf 9371873817837565493278) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 128107668906183) (lf 17248878696) (lf 128107668906183) (lf 128107668906183)) (node (lf 8855486620552901755048) (lf 9076707902657212792870) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3309923))) (node (node (node (lf 1188989886728962057) (lf 927828389891956766) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11879686289) (lf 9371900852629469298742) (lf 11879686289) (lf 11879686289)) (node (lf 7583965263) (lf 9224065668171392303116) (lf 7583965263) (lf 7583965263)) (node (lf 1153058410315055288) (lf 16778215540) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 113810124972175) (lf 7379517363785671557136) (lf 113810124972175) (lf 113810124972175)) (node (lf 4094124061) (lf 1157502079175065608) (lf 4094124061) (lf 4094124061)) (node (lf 14564368537) (lf 7453376396575170412558) (lf 14564368537) (lf 14564368537)) (lf 3318163)) (node (node (lf 981886983952629915) (lf 7527109337371195686940) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11953868503918762827842) (lf 17248321572) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 1826977) (lf 137449289236506) (lf 1826977) (lf 1826977)) (lf 3309875)) (node (node (lf 22542605918217) (lf 9150404808059149271080) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829174317131) (lf 7305550239107557474312) (lf 58829174317131) (lf 58829174317131)) (node (lf 68726792233005) (lf 9224263857341322543172) (lf 68726792233005) (lf 68726792233005)) (lf 3539313))) (node (node (node (lf 7379454317793297612932) (lf 810743594935025710) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7852171301) (lf 9150566947541339553850) (lf 7852171301) (lf 7852171301)) (node (lf 14027399313) (lf 882782500563746828) (lf 14027399313) (lf 14027399313)) (lf 13946297033705294348346)) (node (node (lf 82209907429036952849055752) (lf 6862891440528599253016) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1564735) (lf 1157562552315494408) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029609626) (lf 129751902421006) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3244303)) (node (node (lf 10551960982613844549646) (lf 9371927859933582409756) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1630279) (lf 1157533969039278148) (lf 1630279) (lf 1630279)) (node (lf 16242229476) (lf 9224254832549881741348) (lf 16242229476) (lf 16242229476)) (lf 3162439)) (node (node (lf 6789194545579406164104) (lf 9371927866530652176424) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 42336231399437) (lf 7453223270889304653832) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577380161132188794928) (lf 135253084520516) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3309947))) (node (node (node (lf 9887797112474236461066) (lf 1144013269854871604) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1107989974287311014) (lf 9372062992111659581512) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14832804037) (lf 8707908114877520871436) (lf 14832804037) (lf 14832804037)) (lf 114852675792889672121417788)) (node (node (lf 14429708441) (lf 9372080980121890029592) (lf 14429708441) (lf 14429708441)) (node (lf 17114325175) (lf 1125988426924900364) (lf 17114325175) (lf 17114325175)) (node (lf 16980353237) (lf 9224110711864247484442) (lf 16980353237) (lf 16980353237)) (lf 3162395)) (node (node (lf 160531650773029) (lf 7527109338470707314718) (lf 160531650773029) (lf 160531650773029)) (node (lf 1035945575865442438) (lf 1157554859894734918) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 66528037642313) (lf 11006804004) (lf 66528037642313) (lf 66528037642313)) (lf 3457359)) (node (node (lf 90673421238059478307602444) (lf 9298276000423524368428) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306155323589) (lf 8560199052099731406856) (lf 130306155323589) (lf 130306155323589)) (node (lf 1675407239156768852) (lf 9076861042636729712710) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 783705504496336912))))) (node (node (node (node (node (lf 17314627594) (lf 927820693310562320) (lf 17314627594) (lf 17314627594)) (node (lf 15906218149) (lf 8855337970971087274030) (lf 15906218149) (lf 15906218149)) (node (lf 130305886822541) (lf 127552476479496) (lf 130305886822541) (lf 130305886822541)) (node (lf 69827109511255) (lf 1126008766682005574) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 112709673787525) (lf 1080973869248479299) (lf 112709673787525) (lf 112709673787525)) (node (lf 8120639541) (lf 9372062994310682837068) (lf 8120639541) (lf 8120639541)) (node (lf 1540295950055702615) (lf 1062926485658894348) (lf 1540295950055702615) (lf 1540295950055702615)) (lf 9445872513899808129212)) (node (node (lf 100066162573446) (lf 6862900449926877265948) (lf 100066162573446) (lf 100066162573446)) (node (lf 516153) (lf 1157532865903755278) (lf 516153) (lf 516153)) (node (lf 6376087639) (lf 9076545766473557393434) (lf 6376087639) (lf 6376087639)) (lf 3359007)) (node (node (lf 125905692598437) (lf 8855274911780210950174) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729259986953) (lf 1044946175029739594) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621361843598065704) (lf 8560172046994641551398) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3375457))) (node (node (node (lf 13355835527) (lf 837755297094647836) (lf 13355835527) (lf 13355835527)) (node (lf 3288703017) (lf 9372026952319524274228) (lf 3288703017) (lf 3288703017)) (node (lf 113813078204559) (lf 9076437672385918910476) (lf 113813078204559) (lf 113813078204559)) (node (lf 9372063017957968232630) (lf 15570206824) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 25839664226315) (lf 6862891436130552741904) (lf 25839664226315) (lf 25839664226315)) (node (lf 67624193450011) (lf 9298276037806919712880) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973385289) (lf 8560027918612425900046) (lf 5973385289) (lf 5973385289)) (lf 2105593)) (node (node (lf 50029859659787) (lf 8043555121041219354652) (lf 50029859659787) (lf 50029859659787)) (node (lf 2105529) (lf 10335035418) (lf 2105529) (lf 2105529)) (node (lf 14966972575) (lf 8707908122574102265882) (lf 14966972575) (lf 14966972575)) (lf 3457321)) (node (node (lf 96218610196615) (lf 9371927861033094037534) (lf 96218610196615) (lf 96218610196615)) (node (lf 128107668906181) (lf 2105460) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315742795) (lf 129753513033766) (lf 7315742795) (lf 7315742795)) (lf 3342697))) (node (node (node (lf 110510650499205) (lf 954855485616971816) (lf 110510650499205) (lf 110510650499205)) (node (lf 3959873589) (lf 9372062982216054931510) (lf 3959873589) (lf 3959873589)) (node (lf 7583965257) (lf 7305658327697637818380) (lf 7583965257) (lf 7583965257)) (lf 69827377979483)) (node (node (lf 927828394321764486) (lf 7822320286348798918672) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 8389107741) (lf 882794046778015752) (lf 8389107741) (lf 8389107741)) (node (lf 67626341195803) (lf 9224263827654508593166) (lf 67626341195803) (lf 67626341195803)) (lf 3482023)) (node (node (lf 6241361947) (lf 9150422815860589019164) (lf 6241361947) (lf 6241361947)) (node (lf 125907840344261) (lf 882796797234806822) (lf 125907840344261) (lf 125907840344261)) (node (lf 1777873) (lf 7305658340891777351716) (lf 1777873) (lf 1777873)) (lf 3440961)) (node (node (lf 89464347826477860678565896) (lf 9150422822457658785832) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 99739700883462732043010058) (lf 9076437670186895654920) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 139104396091565) (lf 9076707919149887209540) (lf 139104396091565) (lf 139104396091565)) (lf 3252619))) (node (node (node (lf 5033271307) (lf 954858784151855150) (lf 5033271307) (lf 5033271307)) (node (lf 12617949348) (lf 9298276008120105762874) (lf 12617949348) (lf 12617949348)) (node (lf 133055538446548) (lf 8707754992490189996044) (lf 133055538446548) (lf 133055538446548)) (lf 140204578660539)) (node (node (lf 7674566190327676371080) (lf 8043492068447412797464) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4228309039) (lf 747686058225090572) (lf 4228309039) (lf 4228309039)) (node (lf 6241820749) (lf 137448483930126) (lf 6241820749) (lf 6241820749)) (lf 3522833)) (node (node (lf 1318945) (lf 8043537107742221467678) (lf 1318945) (lf 1318945)) (node (lf 1468220762355195970) (lf 17248583748) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 15906676901) (lf 891802893958037540) (lf 15906676901) (lf 15906676901)) (lf 3424585)) (node (node (lf 8560118009301034107016) (lf 9372080988917983051816) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 100344827939109294114947084) (lf 8560036922513145774088) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1153054011597586608) (lf 8707773038774536716358) (lf 1153054011597586608) (lf 1153054011597586608)) (lf 3473789)))) (node (node (node (node (lf 11074084997) (lf 774702703288090648) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577765) (lf 9371873826633658515502) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132620) (lf 135249057988616) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140204444672243) (lf 9076843030437243453514) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 95118293049477) (lf 1135019264605519939) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416639157) (lf 9150666037728258162766) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415303) (lf 137448349712396) (lf 135804250415303) (lf 135804250415303)) (lf 14093889002893577273406)) (node (node (lf 117659959279750) (lf 7822131141761518780444) (lf 117659959279750) (lf 117659959279750)) (node (lf 466993) (lf 1062938032275816462) (lf 466993) (lf 466993)) (node (lf 6376054863) (lf 107762474844186) (lf 6376054863) (lf 6376054863)) (lf 3195173)) (node (node (lf 810742502202318980) (lf 7600959365160463040542) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 99135754527527676485877768) (lf 111061479882826) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 128108474212521) (lf 8560181054193896308774) (lf 128108474212521) (lf 128108474212521)) (lf 3490145))) (node (node (node (lf 1122313) (lf 954848888547205148) (lf 1122313) (lf 1122313)) (node (lf 7583703081) (lf 8855337975369133785142) (lf 7583703081) (lf 7583703081)) (node (lf 8191291231262545068174) (lf 7231817308207136849932) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2039929) (lf 9224480049914646020200) (lf 2039929) (lf 2039929))) (node (node (lf 43433863667727) (lf 6862900443329807499280) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819325083) (lf 88519813898248) (lf 12819325083) (lf 12819325083)) (node (lf 8120901657) (lf 7453367389375915655182) (lf 8120901657) (lf 8120901657)) (lf 3195139)) (node (node (lf 10404368998033204142090) (lf 8043564128240474112028) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 9445588753034933305504) (lf 882795697723179044) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 761937) (lf 9224416956638909235226) (lf 761937) (lf 761937)) (lf 3457325)) (node (node (lf 127005338427527) (lf 8855220874082240544808) (lf 127005338427527) (lf 127005338427527)) (node (lf 8560262142083443769540) (lf 141303753916532) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129722712141) (lf 137450094542886) (lf 62129722712141) (lf 62129722712141)) (lf 3285391))) (node (node (node (lf 92919001391241) (lf 1134999473396146216) (lf 92919001391241) (lf 92919001391241)) (node (lf 20535787574) (lf 9150485882748046737466) (lf 20535787574) (lf 20535787574)) (node (lf 14027448521) (lf 91268860657676) (lf 14027448521) (lf 14027448521)) (lf 68727731871803)) (node (node (lf 1187857) (lf 9371864802941729341456) (lf 1187857) (lf 1187857)) (node (lf 16980091067) (lf 909815644542287880) (lf 16980091067) (lf 16980091067)) (node (lf 14832853147) (lf 909805197839646734) (lf 14832853147) (lf 14832853147)) (lf 3178761)) (node (node (lf 990895282853224602) (lf 8043699236229295472668) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 125907840311429) (lf 1157552658723962918) (lf 125907840311429) (lf 125907840311429)) (node (lf 1712289) (lf 9224119724561060380708) (lf 1712289) (lf 1712289)) (lf 3547567)) (node (node (lf 128104447402149) (lf 7822320299542938452008) (lf 128104447402149) (lf 128104447402149)) (node (lf 120410416455883) (lf 8559982879317617229832) (lf 120410416455883) (lf 120410416455883)) (node (lf 130307497500845) (lf 9076843027138708570180) (lf 130307497500845) (lf 130307497500845)) (lf 3473785))) (node (node (node (lf 1155085) (lf 837768491234181172) (lf 1155085) (lf 1155085)) (node (lf 7986470967) (lf 8855365006862502707272) (lf 7986470967) (lf 7986470967)) (node (lf 16242131158) (lf 9224263826554996965388) (lf 16242131158) (lf 16242131158)) (lf 1135045111048782010)) (node (node (lf 3557007385) (lf 7379517368183718068248) (lf 3557007385) (lf 3557007385)) (node (lf 8523341855) (lf 891801246301208588) (lf 8523341855) (lf 8523341855)) (node (lf 6241755165) (lf 7305649328194964455450) (lf 6241755165) (lf 6241755165)) (lf 3326229)) (node (node (lf 270353) (lf 7379481342685233922078) (lf 270353) (lf 270353)) (node (lf 113812943986823) (lf 909835981346619425) (lf 113812943986823) (lf 113812943986823)) (node (lf 15638257863) (lf 909817292467552292) (lf 15638257863) (lf 15638257863)) (lf 3162443)) (node (node (lf 1425580) (lf 9371765739143089799212) (lf 1425580) (lf 1425580)) (node (lf 114912724082829) (lf 9224119709167897591816) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846348531) (lf 9224281872839343685702) (lf 16846348531) (lf 16846348531)) (lf 3383707)))) (node (node (node (node (lf 13221798021) (lf 1116976278525206552) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 7379517383576880857140) (lf 1433647) (lf 1433647)) (node (lf 44535523139655) (lf 6124958620587021942796) (lf 44535523139655) (lf 44535523139655)) (node (lf 140204444672215) (lf 13556940874) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 774704907479523460) (lf 1135023662652096579) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12416622761) (lf 9372026969911710318676) (lf 12416622761) (lf 12416622761)) (node (lf 16577650887) (lf 6125012664882062114830) (lf 16577650887) (lf 16577650887)) (lf 1153061708849987774)) (node (node (lf 14563877001) (lf 9150296715071022415900) (lf 14563877001) (lf 14563877001)) (node (lf 1564833) (lf 141296774578190) (lf 1564833) (lf 1564833)) (node (lf 14967070935) (lf 8560181047596826542106) (lf 14967070935) (lf 14967070935)) (lf 3326245)) (node (node (lf 1026919682631049348) (lf 9371864810638310735902) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 128106595147973) (lf 1157554862176436328) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835670185) (lf 8560199068592405823526) (lf 136904835670185) (lf 136904835670185)) (lf 3195235))) (node (node (node (lf 40134926082057) (lf 1144000075715338268) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702673) (lf 7896134305132256542774) (lf 11879702673) (lf 11879702673)) (node (lf 999912930287337614) (lf 84671790792716) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 113643749955257345633878072) (lf 1126029657402933356) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 96216999387271) (lf 6641584550441164013584) (lf 96216999387271) (lf 96216999387271)) (node (lf 1548349) (lf 17247928353) (lf 1548349) (lf 1548349)) (node (lf 14564384921) (lf 882783600075374606) (lf 14564384921) (lf 14564384921)) (lf 3260675)) (node (node (lf 120409073901723) (lf 8043600157037493141532) (lf 120409073901723) (lf 120409073901723)) (node (lf 1613893) (lf 1157536165915082788) (lf 1613893) (lf 1613893)) (node (lf 1827033) (lf 9224434971037418749978) (lf 1827033) (lf 1827033)) (lf 3195187)) (node (node (lf 1035927981128999046) (lf 8855247895680004816936) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8560262142083443769480) (lf 630578722407284744) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68727060930637) (lf 8707755023276515573828) (lf 68727060930637) (lf 68727060930637)) (lf 3457393))) (node (node (node (lf 6198790635083801870468) (lf 954857684640227372) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7852171301) (lf 8043708259921224646714) (lf 7852171301) (lf 7852171301)) (node (lf 16174948557) (lf 8560172032700990390284) (lf 16174948557) (lf 16174948557)) (lf 67627146502203)) (node (node (lf 82208726765350394861289480) (lf 9372026932528314974224) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12684992669) (lf 10805641224) (lf 12684992669) (lf 12684992669)) (node (lf 16846119115) (lf 1044913186661007374) (lf 16846119115) (lf 16846119115)) (lf 3244301)) (node (node (lf 34636696870927) (lf 8855419025868775440412) (lf 34636696870927) (lf 34636696870927)) (node (lf 1026932878649892996) (lf 891820483057057825) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1892581) (lf 107763145932836) (lf 1892581) (lf 1892581)) (lf 3260741)) (node (node (lf 128104984289445) (lf 8855364989270316662824) (lf 128104984289445) (lf 128104984289445)) (node (lf 14631420107) (lf 9076491713382424199176) (lf 14631420107) (lf 14631420107)) (node (lf 1080994217999302828) (lf 9076861041537218084932) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3219847))) (node (node (node (lf 42334217707533) (lf 1080962874132160564) (lf 42334217707533) (lf 42334217707533)) (node (lf 16577405111) (lf 9298239987019668127816) (lf 16577405111) (lf 16577405111)) (node (lf 7852433477) (lf 909804098328018956) (lf 7852433477) (lf 7852433477)) (lf 68727732084797)) (node (node (lf 151736094523416) (lf 7822320290746845429784) (lf 151736094523416) (lf 151736094523416)) (node (lf 17114325179) (lf 17248124940) (lf 17114325179) (lf 17114325179)) (node (lf 16980353243) (lf 90170288537626) (lf 16980353243) (lf 16980353243)) (lf 3473689)) (node (node (lf 1319057) (lf 8043600158137004769310) (lf 1319057) (lf 1319057)) (node (lf 963883583378350214) (lf 1044943976006484038) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 15503777959) (lf 1044925281288912932) (lf 15503777959) (lf 15503777959)) (lf 3342667)) (node (node (lf 59926672416781) (lf 9298113870836938735660) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306960629963) (lf 882780301540491272) (lf 130306960629963) (lf 130306960629963)) (node (lf 68727597867061) (lf 9224416980828165046342) (lf 68727597867061) (lf 68727597867061)) (lf 702640711203520528)))) (node (node (node (node (lf 11208302727) (lf 756690503801831452) (lf 11208302727) (lf 11208302727)) (node (lf 11745419407) (lf 9150485879449511854132) (lf 11745419407) (lf 11745419407)) (node (lf 114912858300615) (lf 8559928838321111941132) (lf 114912858300615) (lf 114912858300615)) (node (lf 140204310323415) (lf 1126010965705261130) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 918828892453707908) (lf 1135039055815114819) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16711622825) (lf 9372026973210245202010) (lf 16711622825) (lf 16711622825)) (node (lf 1777753) (lf 8707556835206096961550) (lf 1777753) (lf 1777753)) (lf 1056889)) (node (node (lf 32437673631771) (lf 6862945485923151052828) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548449) (lf 1157533966220705818) (lf 1548449) (lf 1548449)) (node (lf 14967038159) (lf 9076689881661633511450) (lf 14967038159) (lf 14967038159)) (lf 3260711)) (node (node (lf 161631296618535) (lf 8043744273325080887326) (lf 161631296618535) (lf 161631296618535)) (node (lf 119310502125705) (lf 141302814376040) (lf 119310502125705) (lf 119310502125705)) (node (lf 9150634525732254580904) (lf 9224281855247157641254) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3342691))) (node (node (node (lf 92918464454791) (lf 1134993975838007326) (lf 92918464454791) (lf 92918464454791)) (node (lf 16174686381) (lf 9298140897932261146678) (lf 16174686381) (lf 16174686381)) (node (lf 5436465169) (lf 7305649320498383061004) (lf 5436465169) (lf 5436465169)) (node (lf 9445854497302006923448) (lf 137455463252086) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 113811198713999) (lf 9371765723749927010320) (lf 113811198713999) (lf 113811198713999)) (node (lf 8389107771) (lf 725157614459142152) (lf 8389107771) (lf 8389107771)) (node (lf 16711885001) (lf 8560181040999756775438) (lf 16711885001) (lf 16711885001)) (lf 3326211)) (node (node (lf 119859250954395) (lf 7600896313666168111132) (lf 119859250954395) (lf 119859250954395)) (node (lf 1459208065542299714) (lf 141298250973220) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1810649) (lf 1107970178648277018) (lf 1810649) (lf 1810649)) (lf 3326259)) (node (node (lf 57727112241189) (lf 9371765736944066543656) (lf 57727112241189) (lf 57727112241189)) (node (lf 43435877294091) (lf 7453124191697502322696) (lf 43435877294091) (lf 43435877294091)) (node (lf 13429734148749316948012) (lf 8560199085085080240196) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3178869))) (node (node (node (lf 7379454317793767399558) (lf 819750794189783086) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 103366442524836) (lf 9298140900131284402234) (lf 103366442524836) (lf 103366442524836)) (node (lf 16174948497) (lf 9076680866765797359628) (lf 16174948497) (lf 16174948497)) (lf 13946306040904549089338)) (node (node (lf 79724190736521) (lf 7379400274593406222360) (lf 79724190736521) (lf 79724190736521)) (node (lf 4228341815) (lf 725157614727577612) (lf 4228341815) (lf 4228341815)) (node (lf 6241869909) (lf 1062927585170522126) (lf 6241869909) (lf 6241869909)) (lf 3293455)) (node (node (lf 10671579279) (lf 9372026939125384740892) (lf 10671579279) (lf 10671579279)) (node (lf 47834058006599) (lf 1157536168062566468) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906709733) (lf 7453376408669798318116) (lf 15906709733) (lf 15906709733)) (lf 3211591)) (node (node (lf 8560118009301034123428) (lf 9298239969427482083368) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 59928551710733) (lf 90169080578056) (lf 59928551710733) (lf 59928551710733)) (node (lf 13577380161131920359472) (lf 137452107808836) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3375485))) (node (node (node (lf 9887797121270329483274) (lf 918836583665786938) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3825655849) (lf 9372081006510169096264) (lf 3825655849) (lf 3825655849)) (node (lf 120960776315076) (lf 127552744914956) (lf 120960776315076) (lf 120960776315076)) (lf 114852675792886373586534460)) (node (node (lf 14429905049) (lf 6198817663272125448220) (lf 14429905049) (lf 14429905049)) (node (lf 12819226783) (lf 1157562552583929868) (lf 12819226783) (lf 12819226783)) (node (lf 14832803997) (lf 7231871359099246788634) (lf 14832803997) (lf 14832803997)) (lf 3244315)) (node (node (lf 160532187643941) (lf 7600896314765679738910) (lf 160532187643941) (lf 160532187643941)) (node (lf 1646665) (lf 13288874054) (lf 1646665) (lf 1646665)) (node (lf 66528037642281) (lf 135250937036836) (lf 66528037642281) (lf 66528037642281)) (lf 3424597)) (node (node (lf 11879686309) (lf 9372080991117006307372) (lf 11879686309) (lf 11879686309)) (node (lf 114912724033677) (lf 8707773004689676255240) (lf 114912724033677) (lf 114912724033677)) (node (lf 1675407239156768820) (lf 9224434995226674561094) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 810727102260609040))))) (node (node (node (node (node (lf 1106053) (lf 954842291477438480) (lf 1106053) (lf 1106053)) (node (lf 12684992653) (lf 9150485876150976970798) (lf 12684992653) (lf 12684992653)) (node (lf 8707854109071898132676) (lf 1044909888126124040) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69827109511223) (lf 8707908148962381332554) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 95118293082253) (lf 1117002666804314179) (lf 95118293082253) (lf 95118293082253)) (node (lf 3825541145) (lf 9372081008709192351820) (lf 3825541145) (lf 3825541145)) (node (lf 14564384967) (lf 9076861010750892507148) (lf 14564384967) (lf 14564384967)) (lf 1153060608667254972)) (node (node (lf 117658348617862) (lf 7379409283991684235292) (lf 117658348617862) (lf 117658348617862)) (node (lf 516145) (lf 909815644944941070) (lf 516145) (lf 516145)) (node (lf 6376087631) (lf 7305793443383040573466) (lf 6376087631) (lf 6376087631)) (lf 3408159)) (node (node (lf 99517145063557) (lf 9150422816960100646942) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729796874309) (lf 1157552661139882058) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789404873) (lf 8707745999584586399782) (lf 132506789404873) (lf 132506789404873)) (lf 3408225))) (node (node (node (lf 1368199) (lf 900805692213452828) (lf 1368199) (lf 1368199)) (node (lf 3288702993) (lf 9372080995515052818484) (lf 3288702993) (lf 3288702993)) (node (lf 122609439694991) (lf 9224011624975863758860) (lf 122609439694991) (lf 122609439694991)) (node (lf 9150697582724241866934) (lf 135255500439656) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 25840603766799) (lf 7379400270195359711248) (lf 25840603766799) (lf 25840603766799)) (node (lf 8254873627) (lf 9372063014101892137072) (lf 8254873627) (lf 8254873627)) (node (lf 8120901717) (lf 90169483231246) (lf 8120901717) (lf 8120901717)) (lf 2105585)) (node (node (lf 50031738740763) (lf 9297933718055750565916) (lf 50031738740763) (lf 50031738740763)) (node (lf 1450145) (lf 10805788698) (lf 1450145) (lf 1450145)) (node (lf 17114587295) (lf 127553684439066) (lf 17114587295) (lf 17114587295)) (lf 3522857)) (node (node (lf 127005338443943) (lf 9372026940224896368670) (lf 127005338443943) (lf 127005338443943)) (node (lf 119310502109321) (lf 17248993398) (lf 119310502109321) (lf 119310502109321)) (node (lf 8255266891) (lf 1062940779310055462) (lf 8255266891) (lf 8255266891)) (lf 3178861))) (node (node (node (lf 92919001325701) (lf 963862685005930536) (lf 92919001325701) (lf 92919001325701)) (node (lf 168229171806260) (lf 9372080996614564446262) (lf 168229171806260) (lf 168229171806260)) (node (lf 5436416017) (lf 7453232280287582666764) (lf 5436416017) (lf 5436416017)) (lf 69827377979451)) (node (node (lf 927837190414786694) (lf 8043681215233716191248) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12685107381) (lf 1157532865501102088) (lf 12685107381) (lf 12685107381)) (node (lf 67626072629275) (lf 8560199055398266290190) (lf 67626072629275) (lf 67626072629275)) (lf 3514795)) (node (node (lf 85837127663781805736280076) (lf 9297996768450533867548) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 112713432342661) (lf 1157532867514368038) (lf 112713432342661) (lf 112713432342661)) (node (lf 2105561) (lf 7453232293481722200100) (lf 2105561) (lf 2105561)) (lf 3473729)) (node (node (lf 97318121824421) (lf 9297996775047603634216) (lf 97318121824421) (lf 97318121824421)) (node (lf 99740291179273090748661770) (lf 6051225685288554807304) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507057627309) (lf 9224281871739832057924) (lf 132507057627309) (lf 132507057627309)) (lf 3408249))) (node (node (node (lf 1812062219) (lf 963865983540813870) (lf 1812062219) (lf 1812062219)) (node (lf 103366442524836) (lf 9372062984415078187066) (lf 103366442524836) (lf 103366442524836)) (node (lf 14631485652) (lf 108861046964236) (lf 14631485652) (lf 14631485652)) (lf 1144052860663513306)) (node (node (lf 7674638256168252850316) (lf 6641584554839210524696) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4228309023) (lf 1157516373094875148) (lf 4228309023) (lf 4228309023)) (node (lf 8389369941) (lf 1107963581578510350) (lf 8389369941) (lf 8389369941)) (lf 3178773)) (node (node (lf 270367) (lf 6862963501421172195358) (lf 270367) (lf 270367)) (node (lf 1468220762757849154) (lf 141300398456900) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 15369543845) (lf 9224263839749136498724) (lf 15369543845) (lf 15369543845)) (lf 3457353)) (node (node (lf 12550791341) (lf 7822230229749414133804) (lf 12550791341) (lf 12550791341)) (node (lf 100344827939109294114897932) (lf 8707610875103090622472) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1153054011597390000) (lf 111063962566726) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3506557)))) (node (node (node (node (lf 13221568645) (lf 810731500307120152) (lf 13221568645) (lf 13221568645)) (node (lf 130304007577741) (lf 9150666020136072118318) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854107422429315212) (lf 137448081276936) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905775538391) (lf 129755928952906) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 112710479093893) (lf 1144026463994478659) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416639145) (lf 9372026966613175435342) (lf 12416639145) (lf 12416639145)) (node (lf 14564384967) (lf 1107962482066882572) (lf 14564384967) (lf 14564384967)) (lf 14093889002893308837950)) (node (node (lf 1253401) (lf 7895918118056491204636) (lf 1253401) (lf 1253401)) (node (lf 96718788214909369626001440) (lf 10805690382) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604055) (lf 882790197145141274) (lf 8523604055) (lf 8523604055)) (lf 3227941)) (node (node (lf 1026919682631073957) (lf 8043681222930297585694) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 99135754527527676485861384) (lf 141300801110090) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136905372803273) (lf 8707755006783841157158) (lf 136905372803273) (lf 136905372803273)) (lf 3514795))) (node (node (node (lf 22541666230281) (lf 963856087936163868) (lf 22541666230281) (lf 22541666230281)) (node (lf 7583703057) (lf 9150485880549023481910) (lf 7583703057) (lf 7583703057)) (node (lf 936862535504150670) (lf 7305604284502109274124) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 66528440393833) (lf 15838642284) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 9961593097067841052682) (lf 7379409277394614468624) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 16845889723) (lf 88520082333708) (lf 16845889723) (lf 16845889723)) (node (lf 14564384981) (lf 8560172033800502018062) (lf 14564384981) (lf 14564384981)) (lf 3219847)) (node (node (lf 10404369013426366930954) (lf 6862999529118679597084) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 565315) (lf 891802890870751265) (lf 565315) (lf 565315)) (node (lf 1056849) (lf 129752707727386) (lf 1056849) (lf 1056849)) (lf 3506477)) (node (node (lf 819750800968704134) (lf 9150368779262130241576) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 7969930299079227113608) (lf 6124949611188743929864) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 68726792478797) (lf 1125991174495961126) (lf 68726792478797) (lf 68726792478797)) (lf 3375473))) (node (node (node (lf 110511187435657) (lf 810742495423397932) (lf 110511187435657) (lf 110511187435657)) (node (lf 1482805) (lf 9298059835337991585850) (lf 1482805) (lf 1482805)) (node (lf 16174948559) (lf 747674511742386188) (lf 16174948559) (lf 16174948559)) (lf 69827243630683)) (node (node (lf 9346855575561) (lf 8855364976076177129488) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685058221) (lf 1044923633363648520) (lf 12685058221) (lf 12685058221)) (node (lf 14967070923) (lf 9076707889463073259534) (lf 14967070923) (lf 14967070923)) (lf 3211529)) (node (node (lf 8117414157133615939724) (lf 9371864809538799108124) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125908377182341) (lf 11141390374) (lf 125908377182341) (lf 125908377182341)) (node (lf 9445732885817342951584) (lf 7305793448880598712356) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3178821)) (node (node (lf 128105521160359) (lf 9298059825442386935848) (lf 128105521160359) (lf 128105521160359)) (node (lf 119860593524939) (lf 8707556831907562078216) (lf 119860593524939) (lf 119860593524939)) (node (lf 139104127393965) (lf 9224416979728653418564) (lf 139104127393965) (lf 139104127393965)) (lf 3506553))) (node (node (node (lf 42334217674763) (lf 900818886352986164) (lf 42334217674763) (lf 42334217674763)) (node (lf 7986405415) (lf 9150512912042392404040) (lf 7986405415) (lf 7986405415)) (node (lf 1744981) (lf 8560199054298754662412) (lf 1744981) (lf 1744981)) (lf 1144052310303523002)) (node (node (lf 5704491033) (lf 9371765728147973521432) (lf 5704491033) (lf 5704491033)) (node (lf 12819325111) (lf 1157552656979132428) (lf 12819325111) (lf 12819325111)) (node (lf 8389369885) (lf 7453223280784909303834) (lf 8389369885) (lf 8389369885)) (lf 3375385)) (node (node (lf 1319071) (lf 8043564129339985739806) (lf 1319071) (lf 1319071)) (node (lf 118210990497927) (lf 909835987185123398) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257831) (lf 9076707901557701165092) (lf 15638257831) (lf 15638257831)) (lf 3195211)) (node (node (lf 1523884) (lf 8043618180232095678508) (lf 1523884) (lf 1523884)) (node (lf 121509793849541) (lf 7453367386077380771848) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023667) (lf 8707908146763358076998) (lf 2023667) (lf 2023667)) (lf 3506559)))) (node (node (node (node (lf 882795696314450053) (lf 1134990677303123992) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 11879702695) (lf 9371765743541136310324) (lf 11879702695) (lf 11879702695)) (node (lf 43435743043599) (lf 7231763265011608305676) (lf 43435743043599) (lf 43435743043599)) (node (lf 140204444672183) (lf 135253487173706) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 918820095555379332) (lf 1144030862041055299) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12416622745) (lf 9372081013107238862932) (lf 12416622745) (lf 12416622745)) (node (lf 1761479) (lf 7231817309306648477710) (lf 1761479) (lf 1761479)) (lf 2105473)) (node (node (lf 972878685320454280) (lf 9297870667660967264284) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 2105535) (lf 1125988427059118094) (lf 2105535) (lf 2105535)) (node (lf 14967070927) (lf 8707755000186771390490) (lf 14967070927) (lf 14967070927)) (lf 3162407)) (node (node (lf 1368103) (lf 8855364983772758523934) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 15570575464) (lf 110514274869385) (lf 110514274869385)) (node (lf 9150666052579048063176) (lf 111061815083046) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3228003))) (node (node (node (lf 1188989885655154697) (lf 756691603313459230) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 16174686383) (lf 9150512902146787754038) (lf 16174686383) (lf 16174686383)) (node (lf 1712209) (lf 693631316213841932) (lf 1712209) (lf 1712209)) (node (lf 136904835801273) (lf 9224480052113669275756) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 113809185431687) (lf 7379481334988652527632) (lf 113809185431687) (lf 113809185431687)) (node (lf 4094124085) (lf 137449759055994) (lf 4094124085) (lf 4094124085)) (node (lf 14564368585) (lf 9076680867865308987406) (lf 14564368585) (lf 14564368585)) (lf 3285391)) (node (node (lf 102265185861787) (lf 9371765730346996776988) (lf 102265185861787) (lf 102265185861787)) (node (lf 46734412161093) (lf 1157552658589745188) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827025) (lf 10335715354) (lf 1827025) (lf 1827025)) (lf 3227955)) (node (node (lf 1035927981531652230) (lf 7379517376979811090472) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8560262142083443753096) (lf 9224002615577585745928) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68727060930605) (lf 108864805060676) (lf 68727060930605) (lf 68727060930605)) (lf 3482023))) (node (node (node (lf 7379382255801213173892) (lf 1080958476085649452) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 958517) (lf 8043744288718243676218) (lf 958517) (lf 958517)) (node (lf 14027432081) (lf 8707745985290935238668) (lf 14027432081) (lf 14027432081)) (lf 13946306041455445885018)) (node (node (lf 82209907429036952849072140) (lf 9372080975723843518480) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16980091053) (lf 17248092168) (lf 16980091053) (lf 16980091053)) (node (lf 14698504347) (lf 9076842997451894620174) (lf 14698504347) (lf 14698504347)) (lf 3326221)) (node (node (lf 52228882915343) (lf 9150566931048665137180) (lf 52228882915343) (lf 52228882915343)) (node (lf 1026937276696404100) (lf 891820489163980868) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1990885) (lf 882795694703280164) (lf 1990885) (lf 1990885)) (lf 3293509)) (node (node (lf 128105521160357) (lf 9150512894450206359592) (lf 128105521160357) (lf 128105521160357)) (node (lf 1679437) (lf 9224065665972369047560) (lf 1679437) (lf 1679437)) (node (lf 1135039063399170220) (lf 9224434994127162933316) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3244411))) (node (node (node (lf 42334217805837) (lf 1116991671687995444) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819292327) (lf 9372026963314640552008) (lf 12819292327) (lf 12819292327)) (node (lf 12544308438262711230532) (lf 9076707888363561631756) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 68727732019293)) (node (node (lf 151738242203672) (lf 9371864807339775852568) (lf 151738242203672) (lf 151738242203672)) (node (lf 12819292335) (lf 141296640360460) (lf 12819292335) (lf 12819292335)) (node (lf 14832853149) (lf 738675009069023258) (lf 14832853149) (lf 14832853149)) (lf 3490073)) (node (node (lf 1351717) (lf 9371765731446508404766) (lf 1351717) (lf 1351717)) (node (lf 1035941177416278150) (lf 1157552660871446598) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1108013067185733798) (lf 129753378816036) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3391821)) (node (node (lf 59926403915789) (lf 9298140892434703007788) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793849485) (lf 7453376393276635529224) (lf 121509793849485) (lf 121509793849485)) (node (lf 66528305913909) (lf 129755660517446) (lf 66528305913909) (lf 66528305913909)) (lf 711647910458277904)))) (node (node (node (node (lf 13355786375) (lf 774704902311346204) (lf 13355786375) (lf 13355786375)) (node (lf 12819226767) (lf 9371864822732938641460) (lf 12819226767) (lf 12819226767)) (node (lf 114912858300559) (lf 8707502790911056789516) (lf 114912858300559) (lf 114912858300559)) (node (lf 140204310323383) (lf 9224480033421971603530) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7527046286980976582788) (lf 1135043453861691459) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16711622809) (lf 9298276025712291807322) (lf 16711622809) (lf 16711622809)) (node (lf 5973401673) (lf 84671925010446) (lf 5973401673) (lf 5973401673)) (lf 1056881)) (node (node (lf 50029859676187) (lf 7379454319987958022172) (lf 50029859676187) (lf 50029859676187)) (node (lf 2105533) (lf 909815645750247450) (lf 2105533) (lf 2105533)) (node (lf 17114587351) (lf 9224263834251578359834) (lf 17114587351) (lf 17114587351)) (lf 3309863)) (node (node (lf 161631833489447) (lf 8855419026968287068190) (lf 161631833489447) (lf 161631833489447)) (node (lf 128106595147913) (lf 1157562558757945448) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052579047833768) (lf 127554489745446) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3211625))) (node (node (node (lf 110510650499207) (lf 810740296400142376) (lf 110510650499207) (lf 110510650499207)) (node (lf 11879653521) (lf 9150666024534118629430) (lf 11879653521) (lf 11879653521)) (node (lf 5436448841) (lf 7453223273088327909388) (lf 5436448841) (lf 5436448841)) (lf 1153058409375531192)) (node (node (lf 113810124955783) (lf 8043618164838932889616) (lf 113810124955783) (lf 113810124955783)) (node (lf 8389107765) (lf 738678858701897736) (lf 8389107765) (lf 8389107765)) (node (lf 14564270233) (lf 8707754993589701623822) (lf 14564270233) (lf 14564270233)) (lf 3350935)) (node (node (lf 119859250970779) (lf 7822257242551085383708) (lf 119859250970779) (lf 119859250970779)) (node (lf 1459212463588810818) (lf 1157560355171254308) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 1810641) (lf 1125984577426194458) (lf 1810641) (lf 1810641)) (lf 3350935)) (node (node (lf 57727112241161) (lf 7379535391378320605224) (lf 57727112241161) (lf 57727112241161)) (node (lf 58829040082955) (lf 8559928836122088685576) (lf 58829040082955) (lf 58829040082955)) (node (lf 13429788191944845393964) (lf 8707773037675025088580) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3277173))) (node (node (node (lf 7379454317793767399556) (lf 837765192699297838) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 103366442524836) (lf 9371927876426256826426) (lf 103366442524836) (lf 103366442524836)) (node (lf 14698602709) (lf 9224254819355742208012) (lf 14698602709) (lf 14698602709)) (lf 140204713140467)) (node (node (lf 114908697059465) (lf 8043483061248158040088) (lf 114908697059465) (lf 114908697059465)) (node (lf 4228341807) (lf 725164211797442572) (lf 4228341807) (lf 4228341807)) (node (lf 6241869901) (lf 9224434964440348983310) (lf 6241869901) (lf 6241869901)) (lf 3375377)) (node (node (lf 12819095695) (lf 9372080982320913285148) (lf 12819095695) (lf 12819095695)) (node (lf 12027664488512367419458) (lf 1044942876494856260) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 15638241477) (lf 8560181053094384680996) (lf 15638241477) (lf 15638241477)) (lf 3260743)) (node (node (lf 8560081976655523119240) (lf 9372026945722454507560) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 59928551661581) (lf 738665113464373256) (lf 59928551661581) (lf 59928551661581)) (node (lf 111225898279994892218925104) (lf 1107993268392460356) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3391869))) (node (node (node (lf 9887797121271134789642) (lf 954865381221621818) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 3825655833) (lf 9298086866831360507980) (lf 3825655833) (lf 3825655833)) (node (lf 1761367) (lf 1044912087149379596) (lf 1761367) (lf 1761367)) (lf 1153060609606910172)) (node (node (lf 14429708423) (lf 6346391615862070296604) (lf 14429708423) (lf 14429708423)) (node (lf 17114325167) (lf 725164211931660302) (lf 17114325167) (lf 17114325167)) (node (lf 16980353229) (lf 7305658335394219212826) (lf 16980353229) (lf 16980353229)) (lf 3277083)) (node (node (lf 160532187676709) (lf 7822257243650597011486) (lf 160532187676709) (lf 160532187676709)) (node (lf 48933166964805) (lf 17248600134) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129453998121) (lf 137449960325156) (lf 62129453998121) (lf 62129453998121)) (lf 3359063)) (node (node (lf 15906250925) (lf 7379508373079091216430) (lf 15906250925) (lf 15906250925)) (node (lf 130306155323533) (lf 111059801817096) (lf 130306155323533) (lf 130306155323533)) (node (lf 1675405039931916340) (lf 13288505414) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 837748700024881168))))) (node (node (node (node (node (lf 1097860) (lf 1134986279256612880) (lf 1097860) (lf 1097860)) (node (lf 15906349229) (lf 8855364992568851546158) (lf 15906349229) (lf 15906349229)) (node (lf 8117504253868195217548) (lf 129751499767816) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 66528440148023) (lf 127556905664586) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 112710479126669) (lf 1135017065582231619) (lf 112710479126669) (lf 112710479126669)) (node (lf 8120639529) (lf 9150548944137946316878) (lf 8120639529) (lf 8120639529)) (node (lf 16577667287) (lf 9224434963340837355532) (lf 16577667287) (lf 16577667287)) (lf 2089087)) (node (node (lf 117659959279768) (lf 7526983236581629083676) (lf 117659959279768) (lf 117659959279768)) (node (lf 499769) (lf 1044923633766301710) (lf 499769) (lf 499769)) (node (lf 8523604059) (lf 8560172040397571784730) (lf 8523604059) (lf 8523604059)) (lf 3490079)) (node (node (lf 125906229502117) (lf 9297996769550045495326) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259970569) (lf 13557309514) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404841) (lf 107763280150566) (lf 132506789404841) (lf 132506789404841)) (lf 3440993))) (node (node (node (lf 1630343) (lf 918820090991370268) (lf 1630343) (lf 1630343)) (node (lf 7583703085) (lf 8043618185729653817398) (lf 7583703085) (lf 7583703085)) (node (lf 122609439662223) (lf 6051225687487578062860) (lf 122609439662223) (lf 122609439662223)) (node (lf 9372063017957162926262) (lf 137454523727976) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 43432789811215) (lf 8043483056850111528976) (lf 43432789811215) (lf 43432789811215)) (node (lf 12685107355) (lf 9372081028500401651824) (lf 12685107355) (lf 12685107355)) (node (lf 8120901705) (lf 91268994875406) (lf 8120901705) (lf 8120901705)) (lf 3162371)) (node (node (lf 50031738707979) (lf 6862972507520915324956) (lf 50031738707979) (lf 50031738707979)) (node (lf 2105521) (lf 10335821850) (lf 2105521) (lf 2105521)) (node (lf 778333) (lf 1044919783730774042) (lf 778333) (lf 778333)) (lf 3375405)) (node (node (lf 127004935774343) (lf 7379481348182792060968) (lf 127004935774343) (lf 127004935774343)) (node (lf 128106595131529) (lf 16778535034) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 11141021734) (lf 1941613) (lf 1941613)) (lf 3244397))) (node (node (node (lf 110511187370117) (lf 1080956277062393896) (lf 110511187370117) (lf 110511187370117)) (node (lf 20535754804) (lf 8043681238323460374586) (lf 20535754804) (lf 20535754804)) (node (lf 7583965201) (lf 8560036924712169029644) (lf 7583965201) (lf 7583965201)) (lf 68727732002907)) (node (node (lf 927837191354318991) (lf 8855337954478412857360) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12685107373) (lf 891801246032773128) (lf 12685107373) (lf 12685107373)) (node (lf 14832853195) (lf 8707773007988211138574) (lf 14832853195) (lf 14832853195)) (lf 3547567)) (node (node (lf 103914386186381) (lf 9371783744745506291740) (lf 103914386186381) (lf 103914386186381)) (node (lf 117111478853765) (lf 891803996489564198) (lf 117111478853765) (lf 117111478853765)) (node (lf 1777825) (lf 91270471270436) (lf 1777825) (lf 1777825)) (lf 3506497)) (node (node (lf 101716168335525) (lf 9371783751342576058408) (lf 101716168335525) (lf 101716168335525)) (node (lf 99740291233316286277107722) (lf 6125012661583527231496) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 139104127590605) (lf 127556503011396) (lf 139104127590605) (lf 139104127590605)) (lf 3424633))) (node (node (node (lf 5033287691) (lf 1135002771931029550) (lf 5033287691) (lf 5033287691)) (node (lf 1499191) (lf 9372080998813587701818) (lf 1499191) (lf 1499191)) (node (lf 16242098388) (lf 891789699818504204) (lf 16242098388) (lf 16242098388)) (lf 1144052860663513274)) (node (node (lf 7674638256168252850312) (lf 7379454317788934766616) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8523341879) (lf 882794047046451212) (lf 8523341879) (lf 8523341879)) (node (lf 6241820701) (lf 6125057707475405668378) (lf 6241820701) (lf 6241820701)) (lf 3277077)) (node (node (lf 270365) (lf 8043555122140730982430) (lf 270365) (lf 270365)) (node (lf 118211393167559) (lf 1157560357318737988) (lf 118211393167559) (lf 118211393167559)) (node (lf 1062977070777794724) (lf 8560199067492894195748) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3490121)) (node (node (lf 12483674284) (lf 9150395803058917769260) (lf 12483674284) (lf 12483674284)) (node (lf 114912724082885) (lf 91268592222216) (lf 114912724082885) (lf 114912724082885)) (node (lf 1153054011328954544) (lf 909835984165224518) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3539325)))) (node (node (node (node (lf 11074117765) (lf 837753098071392280) (lf 11074117765) (lf 11074117765)) (node (lf 130303739076749) (lf 9372026949020989390894) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898083468) (lf 1107960283043627016) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136905775538359) (lf 1062960570519355466) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 112711552835717) (lf 1135020364117164099) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416639129) (lf 9372062995410194464846) (lf 12416639129) (lf 12416639129)) (node (lf 14967038151) (lf 1125976880844800012) (lf 14967038151) (lf 14967038151)) (lf 140204578889919)) (node (node (lf 10330573028833030774792) (lf 8043492070646436053020) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1564857) (lf 17248141326) (lf 1564857) (lf 1564857)) (node (lf 6375989279) (lf 9076680874462378754074) (lf 6375989279) (lf 6375989279)) (lf 3260709)) (node (node (lf 1026915284316102788) (lf 9150485867354883948574) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 114912455614661) (lf 1157560357721391178) (lf 114912455614661) (lf 114912455614661)) (node (lf 136905372803241) (lf 108862791794726) (lf 136905372803241) (lf 136905372803241)) (lf 3539297))) (node (node (node (lf 40133852274697) (lf 981870486714081308) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879702701) (lf 9371846809433940754486) (lf 11879702701) (lf 11879702701)) (node (lf 999913480378728590) (lf 8559982881516640485388) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 66528306077785) (lf 135255768875116) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 9961593105863934074890) (lf 8043492064049366286352) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 16845856923) (lf 141302814277665) (lf 16845856923) (lf 16845856923)) (node (lf 14564384969) (lf 8707745986390446866446) (lf 14564384969) (lf 14564384969)) (lf 3227907)) (node (node (lf 10404369013426501148682) (lf 7379508363183486566428) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 581699) (lf 891802896977936420) (lf 581699) (lf 581699)) (node (lf 106390194915959185433296928) (lf 1062934182240288794) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3522861)) (node (node (lf 1035927981531660455) (lf 7379508369780556333096) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8560226109437932765320) (lf 7305541231908302716936) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68726792478765) (lf 7453376426261984362564) (lf 68726792478765) (lf 68726792478765)) (lf 3408241))) (node (node (node (lf 110512261177481) (lf 837764093187670060) (lf 110512261177481) (lf 110512261177481)) (node (lf 466997) (lf 9371846811632964010042) (lf 466997) (lf 466997)) (node (lf 14027448465) (lf 7305793435686459179020) (lf 14027448465) (lf 14027448465)) (lf 69827243630651)) (node (node (lf 26939175854093) (lf 9150512881256066826256) (lf 26939175854093) (lf 26939175854093)) (node (lf 12685058205) (lf 1157552656710696968) (lf 12685058205) (lf 12685058205)) (node (lf 16846151899) (lf 9224281842053018107918) (lf 16846151899) (lf 16846151899)) (lf 3293449)) (node (node (lf 990895282853224588) (lf 8043708243428550230044) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1026937276964864197) (lf 17248337958) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 876611) (lf 7453367401470543560740) (lf 876611) (lf 876611)) (lf 3195205)) (node (node (lf 128104447402121) (lf 9371846801737359360040) (lf 128104447402121) (lf 128104447402121)) (node (lf 13826097355) (lf 84671522357256) (lf 13826097355) (lf 13826097355)) (node (lf 1135039063399366860) (lf 129755526299716) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3539321))) (node (node (node (lf 24740957921293) (lf 918833285130903604) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416639143) (lf 9298140907827865796680) (lf 12416639143) (lf 12416639143)) (node (lf 64327403610181) (lf 8707773006888699510796) (lf 64327403610181) (lf 64327403610181)) (lf 2072701)) (node (node (lf 5704687641) (lf 7379535382582227583000) (lf 5704687641) (lf 5704687641)) (node (lf 12819325103) (lf 1157554856002420748) (lf 12819325103) (lf 12819325103)) (node (lf 14832853205) (lf 8560027925209495666714) (lf 14832853205) (lf 14832853205)) (lf 3408153)) (node (node (lf 1319069) (lf 7379508364282998194206) (lf 1319069) (lf 1319069)) (node (lf 127007083520135) (lf 909835985037639750) (lf 127007083520135) (lf 127007083520135)) (node (lf 16577781959) (lf 9224281854147646013476) (lf 16577781959) (lf 16577781959)) (lf 3244363)) (node (node (lf 1523886) (lf 9371864818334892130348) (lf 1523886) (lf 1523886)) (node (lf 130305886871749) (lf 8560172030501967134728) (lf 130305886871749) (lf 130305886871749)) (node (lf 2056435) (lf 127556637229126) (lf 2056435) (lf 2056435)) (lf 3539327)))) (node (node (node (node (lf 9597689991) (lf 1143997876692082712) (lf 9597689991) (lf 9597689991)) (node (lf 11879702671) (lf 8043618184630142189620) (lf 11879702671) (lf 11879702671)) (node (lf 52232104501263) (lf 7305550241306580729868) (lf 52232104501263) (lf 52232104501263)) (node (lf 136905775308983) (lf 137452510462026) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 918828891648401540) (lf 1135024762163740739) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16711622837) (lf 9372026971011221946454) (lf 16711622837) (lf 16711622837)) (node (lf 2023639) (lf 7305604285601620901902) (lf 2023639) (lf 2023639)) (lf 1056895)) (node (node (lf 1269787) (lf 9371657643955939688476) (lf 1269787) (lf 1269787)) (node (lf 1548473) (lf 738678859909857306) (lf 1548473) (lf 1548473)) (node (lf 17114587355) (lf 108861986488346) (lf 17114587355) (lf 17114587355)) (lf 3211559)) (node (node (lf 30239724216359) (lf 9150512888952648220702) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912455614601) (lf 15570313320) (lf 114912455614601) (lf 114912455614601)) (node (lf 9150666052579048063144) (lf 909818391979180070) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3260771))) (node (node (node (lf 1188989886728896521) (lf 783713201077731358) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11879686313) (lf 9371873831031705026614) (lf 11879686313) (lf 11879686313)) (node (lf 5436465225) (lf 9076491715581447454732) (lf 5436465225) (lf 5436465225)) (node (lf 1153058410315186392) (lf 16509747316) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 96217938927759) (lf 7379508356586416799760) (lf 96217938927759) (lf 96217938927759)) (node (lf 4094124077) (lf 725156514947497992) (lf 4094124077) (lf 4094124077)) (node (lf 16711885013) (lf 9224254820455253835790) (lf 16711885013) (lf 16711885013)) (lf 3293443)) (node (node (lf 119857371906203) (lf 7379535384781250838556) (lf 119857371906203) (lf 119857371906203)) (node (lf 11953868503918762827842) (lf 1062939682818326564) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 2105567) (lf 135250265948186) (lf 2105567) (lf 2105567)) (lf 3277107)) (node (node (lf 1384489) (lf 8855256902879259574312) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 7231763262812585050120) (lf 1663051) (lf 1663051)) (node (lf 62129722466349) (lf 891820486144081988) (lf 62129722466349) (lf 62129722466349)) (lf 3506545))) (node (node (node (lf 7379454313395251101828) (lf 1135001672419401772) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4094074917) (lf 8855419042361449857082) (lf 4094074917) (lf 4094074917)) (node (lf 16174948553) (lf 107761535320076) (lf 16174948553) (lf 16174948553)) (lf 13946306041455445884986)) (node (node (lf 82209907429036952849072136) (lf 5829873772398985314328) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16980091037) (lf 141296371925000) (lf 16980091037) (lf 16980091037)) (node (lf 16846119067) (lf 9224416950041839468558) (lf 16846119067) (lf 16846119067)) (lf 3211535)) (node (node (lf 10551960966121102983182) (lf 9298140883638609985564) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 1026937276964839556) (lf 891820487016497220) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1990887) (lf 9076680879959936892964) (lf 1990887) (lf 1990887)) (lf 3342661)) (node (node (lf 128104447385737) (lf 9298140890235679752232) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928551710789) (lf 7231862342004387381256) (lf 59928551710789) (lf 59928551710789)) (node (lf 1135037413527748780) (lf 13154287684) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3277179))) (node (node (node (lf 9887652997286160605194) (lf 1135006070465912884) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 135802505322663) (lf 9298276015816687157320) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564368581) (lf 9224281840953506480140) (lf 14564368581) (lf 14564368581)) (lf 68727329366109)) (node (node (lf 151738242203676) (lf 9372026936926361485336) (lf 151738242203676) (lf 151738242203676)) (node (lf 12819292319) (lf 1157560353560641548) (lf 12819292319) (lf 12819292319)) (node (lf 14832804045) (lf 9076536759274302636058) (lf 14832804045) (lf 14832804045)) (lf 3522841)) (node (node (lf 29140078370853) (lf 7379535385880762466334) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035945575462789254) (lf 1062958374515998790) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1908841) (lf 1062939679798427684) (lf 1908841) (lf 1908841)) (lf 3457357)) (node (node (lf 11068532865974057410572) (lf 9372026947921477763116) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 130305886871693) (lf 108860778528776) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727329169461) (lf 1062958371496099910) (lf 68727329169461) (lf 68727329169461)) (lf 756683906732064784)))) (node (node (node (node (lf 1171591) (lf 783712101566103580) (lf 1171591) (lf 1171591)) (node (lf 105015105872015) (lf 9150512901047276126260) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858267791) (lf 78074720927756) (lf 114912858267791) (lf 114912858267791)) (node (lf 135805189939383) (lf 129757942218856) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1171471) (lf 7379382255796850196496) (lf 1171471) (lf 1171471)) (node (lf 1531963) (lf 9372063002007264231514) (lf 1531963) (lf 1531963)) (node (lf 8120901719) (lf 693632415725469710) (lf 8120901719) (lf 8120901719)) (lf 2105599)) (node (node (lf 50031738724379) (lf 8043537106642709839900) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515697) (lf 1044919782924886042) (lf 1515697) (lf 1515697)) (node (lf 14967038111) (lf 111061009776666) (lf 14967038111) (lf 14967038111)) (lf 3326247)) (node (node (lf 161631833538599) (lf 9150566932148176764958) (lf 161631833538599) (lf 161631833538599)) (node (lf 128107132035269) (lf 17248911468) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150666052578913616040) (lf 1044926380800540710) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3260777))) (node (node (node (lf 84122371432581) (lf 900812289283219496) (lf 84122371432581) (lf 84122371432581)) (node (lf 16174686377) (lf 9372026953419035902006) (lf 16174686377) (lf 16174686377)) (node (lf 7583965261) (lf 90169349013516) (lf 7583965261) (lf 7583965261)) (lf 2056315)) (node (node (lf 113811198828687) (lf 7527172381168909221904) (lf 113811198828687) (lf 113811198828687)) (node (lf 4094009373) (lf 747686057956655112) (lf 4094009373) (lf 4094009373)) (node (lf 16711884953) (lf 108861181181966) (lf 16711884953) (lf 16711884953)) (lf 3416479)) (node (node (lf 1286173) (lf 8043618171436002656284) (lf 1286173) (lf 1286173)) (node (lf 1459212463857246274) (lf 1125990077601628196) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 2105565) (lf 9224480007033692536858) (lf 2105565) (lf 2105565)) (lf 3375425)) (node (node (lf 57727112224777) (lf 8043618178033072422952) (lf 57727112224777) (lf 57727112224777)) (node (lf 58829174300683) (lf 8707502788712033533960) (lf 58829174300683) (lf 58829174300683)) (node (lf 139104396091621) (lf 111063828348996) (lf 139104396091621) (lf 139104396091621)) (lf 3309941))) (node (node (node (lf 1006739467) (lf 918829986596020270) (lf 1006739467) (lf 1006739467)) (node (lf 12617973941) (lf 9150666026733141884986) (lf 12617973941) (lf 12617973941)) (node (lf 16309248213) (lf 7453376395475658784780) (lf 16309248213) (lf 16309248213)) (lf 139105067229371)) (node (node (lf 97316510998665) (lf 6862900447727854010392) (lf 97316510998665) (lf 97316510998665)) (node (lf 4228341791) (lf 738678858970333196) (lf 4228341791) (lf 4228341791)) (node (lf 8389369947) (lf 9530408974) (lf 8389369947) (lf 8389369947)) (lf 3440913)) (node (node (lf 14966579343) (lf 6862945487022662680606) (lf 14966579343) (lf 14966579343)) (node (lf 12027664488512367419458) (lf 1157552660737228868) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 15638241445) (lf 8707755005684329529380) (lf 15638241445) (lf 15638241445)) (lf 3293511)) (node (node (lf 8560118005452542083208) (lf 9298275998224501112872) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100344827939109294114947140) (lf 7231871349203642138632) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057856721) (lf 9224480030123436720196) (lf 132507057856721) (lf 132507057856721)) (lf 3416479))) (node (node (node (lf 86321394720901) (lf 981886979388497978) (lf 86321394720901) (lf 86321394720901)) (node (lf 8120639543) (lf 9371900864724097204300) (lf 8120639543) (lf 8120639543)) (node (lf 65427317907527) (lf 9224416948942327840780) (lf 65427317907527) (lf 65427317907527)) (lf 1153060609606910140)) (node (node (lf 14429905055) (lf 6641539521041959993372) (lf 14429905055) (lf 14429905055)) (node (lf 17114325151) (lf 738678859104550926) (lf 17114325151) (lf 17114325151)) (node (lf 14832738461) (lf 8707610884998695272474) (lf 14832738461) (lf 14832738461)) (lf 3293467)) (node (node (lf 99517413531813) (lf 7896044219945569435678) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259987013) (lf 141300532674630) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500509225) (lf 7305793449980110340134) (lf 66527500509225) (lf 66527500509225)) (lf 3424599)) (node (node (lf 12684992677) (lf 7600878309163263246382) (lf 12684992677) (lf 12684992677)) (node (lf 130306960629957) (lf 909801899304763400) (lf 130306960629957) (lf 130306960629957)) (node (lf 1675407238955171892) (lf 135253218738246) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 900799095143686160))))))
set_option maxRecDepth 524288 in
private def p28254 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22ec20780db08613ce6115822d1376013c45d4f379da61a7c3528a3f0d4229141a08a310b662b441d38b929e6b151429f847a9e1f111c06c4ed38d3e1a8c52186a1148a151429f8ed31e1e15842ad8b9b0be23cce23d8a389e6308b422385dc9e5f0af433d4f2d926a02440a74f21858613b4319867b0f8a1f7e3ef87dc9e1f1a9435085cf0ba23b4c2d3869f0d46290c51f8a450d2a14fc194831d1e4226ec143822b1e5a3cbc31987c50f8e1afc36087dd0f62177429584470cf622ec16180891e1d3cbe34f86a3148615141948323094e12ac51788ed022a3c3402380069e5b1a8434f86a314862914191831d0be6285472e82649e5704544764f298a920ca4193808901d13c9e793833e866f0cdc793c7570e2605f2792c7110eab1e043aa4f218d3e1a9435085d106460c747908f239e362852790c69f0d46290c3508a450be62e8a769c69f0d46290c35086a5147e15ec4dd83231e4617447698e5d0d3e1a8c52186a11e422912791c69f0d46290c3508a4506460c742b1825d1e43285478fc5f304a22cea78ec6a10d3e29143518a43147217c47854f1b82fe096a024c049000d143e51b850f12e93c6619d8f178aa21d3478ac7d10f213c4e2b185d09e171a7c18e853f0652053c49a83231e163c3447680eb04be2852786c54506520c8c00c81149e171a7c29f832906460c74003814f126a3c2c59d82651e193c4629f8329063a053a787c14f12693c361288a149e171a7c2a2832906463a540058a39022a03b44764f09863a0c5450982b09d7f17bc75f4f078662019c1e24f0582b604da365c7d10d953c0e29f8329063a04dc03f814e9d7f1a8434f866509ae284a38fc71f1d7e0d8a780c49506f13bfe01383789dfb09640be4efb8d4a1a842e74ef98b1e18f2770c23702fe0762492cee105760adc4924ee192420b044a242e3893e1a6c13f82e30c0e0c343188ee10e853bc62288ef09def14dc2184ef5862a14dc0b04ef382de052a777c16f09ea3bba778c34107593bbe28a854c9ddb112c28a8eed1dca15341e584b506ad2ba65738ae9065517a635285e89ddb13bc27883569dd70f2c2154ee98e820c32772c44b1dca1532773c46508ce17bc26c496b9dce02a4053896a9dcf262c0528a009db73b6c1864ee5872210aa313c36b000d188e31185570c4d3b8e363878e9dc31b043e34edf8fbe1ca276ec16f09fe02440a6478b8d8a1e2c2974edb8e7e1fa63f587e88df71f0c37d4ed98aba0d5276bc5930c792b8611b82cd02fe2b7e5708adf06552d0659f8b4106553b562f585589da705fc768c2cd04b93b3e2ad85589d9b12d42288ecb86820ed2764c4fd0d091c6638c86d98f861b62346c6970d193b1e18687b30f6a1d12762c7df0f5d1f563e187d49d370804049477d8fd61df23d2c7d10f492a86750819a94cf1e4c2a849c38a9214fc00c8007001a002420749c1864e0c7400980110421194e2a48329064e022407246478d421a7c32386490c9e194c55049bd8d4a1a8c4e189bd0af22702326c5ed1d35191e350869f0c9a29743238a668c9b19343208a5a9d871e043af4ec19d0a1c52357c6af0df51af635e871e9d7f1af43b046d78fa61b5a75ec4951d6f009c0854e99865e105475b4e8f9d32067a39bc26d1d1e3a2235ac7370d6a1ace35980029d7700340034e979d2e1d6a75cc151021528f635286a30afa15fc51e4eb78b4639ba3b7c7c30edd284e350869f142617bc3324eb5867e3ace3a686a90d4f1a9c0014eb18e9a1f4439847138d7a1c4a757c6a50d42398a756c01107e20d5a755c0611cb13a96191831d04bd397635286a11d491be60018e5d02f904b60308141025a03dc37c86e58fa21b92754c061028204b2753c019000d3a9610185d09d4708840f74ea18aa21c5c3e987929cfb09b45d24e6387de173a509c1950d421a7c19183150bde134c333829f1cfa156474d82791cc638fc5c48ea1032a0c5419182790a92151418e85a3173e2e945be85610ac6156c1368ba304ba2d8c1d58b391732094c1bf8a129d432e9474fc26d1cef154473b824a9d3b00440034e9b8d461a7c24b86209cfb1a8434f85ef0cce134c73e4e998e2e3a5e356873304953a562a2853f002611ea749c14101ed3a461228e8f833e390c3994e8d8e663a2e356871703393a26136824a8f2f1e5c2a84e878e623a163e887089d0739fc73b85509cff094c1244e7d8aa60a7c26086a50d422ca45c480691cfe0f5473e8b9f0ba207c41048af3028204b403e86f90da31f443684e818662168c3584e459c8a1dba73fc553053e1a9435085cf173e39f62d18331174639ee12a8e798aa2092473bc7971ceb1eac39b46af8f861aba739c03d01cd39c62b48ba4951f181c5474e6f9c920f223b8c7810ee139b601180069cd72cec0dd8b9a8d630f1c3b786b11cd31abc0014e499c921dba3b6ce4b0ed91dae3b58e678fa21d32732c6a30d3e124c3104e638a8a0ca41918027092a0ddc08480071cc3011c08a4e519ca21c5a35cc5510f321ade35c86b70005397e00f80069cbb1c243e886a69cb701a40fa83db1cb3050403e4e57802e001a72ac3651ca71d6c728c6ad0d571aac0014e4f8aa20d94726c7931c971f4c3ad4e498d621e563ca85509c8f12542354e458f861e52721c7d30e2d39061bf8b629c7f0cbc1988b709c7b110c115857d0bb5) (q (ReplayFast.packedGroup 6 0x22343528a810a920ca419385970b2a06dc0eb81cb06f603a45a888cb03360674116833b05c62d941b1839316fd28e60c3869f0d4a2a043508a85172616a444686a315062e6c2f98671173a17bc350869f0cce0a7c73c4a379e2e0cfa518c7910aa128be4a680eb11ea014408a433780c6154472283c4830f28c412686a10d4a17540f8869f111a1a8c5418a85150215242a281870be228bc77d85530aaa156c2b08a370c5a15e453483ab1cca2d9c19b8b3c946f2cd47938b5e945f1a8435282030ba925d60168974830f28c435086a50baa1a7c44686a315062a0451781870b9d28c635086a50baa1a7c44686a315062a145408a1d0be6080c517c6a10d4a17540f88b3b1df6156c2b08b9b16ca15e42bd833b142b3c940bc49eb841217524ddc6c30f6525d608a88f4827f04fc0f885b500de027457749358d4a1a8c5cd8b3b03ae167e2cf85530b3923b65648ac506fe2b3a45dc00f000d1e1601d8006894b0c9c19181db03c202de0058e5681231a9435186a10d3e1a542a2853f148a28fc52180b7145e110c2538579012212944f582270b6a17743d886c10ec61e143e3c93507191e163e3806b0d3e1e1447680b7145e15241948327005600bc07488ba8f8f1a7c3528a3f016e28bc22186a3148615e43508a45094a27ac2da8695044e17743d786bf0e523b4c5d085f3142a0b04191831d03f205d413244a58d3e1a9451f86a3148602dc51785791da61a845228323063a12942f98a150f8e28c42d98b9304ca1a94351818702fe167a49ac33308f51f1e34f86a314861e14476828902d202dc51784a70d4a28fc3e38935011222ec1168f411e1d24d63e3869f0d46290c3508a45094a17cc50a878511da0a243528a3f016e28bc2bc84a708863b4c2a4853f064e0c742078211066605d40bf838d13761da411581c30ecb1b1c39244a58d3e1a8c521878511da0a243528a3f016e28bc2bc84a708863b4c3508a450d2a152429f8ba10c6616cc3e58a310d861d943e3838d094a0ccc20747c78d3e1e1447680b7145e00ac0178f2911751e1676987850122151429f847b1e1a2704003478581221a7c3528a3f0d46290c05b8a2f0af23b4c3508a450a8a14fc1948323063a27ac2da8b93174217cc50a847b04ca04542ae800d0d8b075c0c744a580d61a7c3528a3f0d46290c05b8a2f0af2129c2218695051218cc3e386c1094a05a436f8935010a22ec11680d8894b01ac34f86a5147e1a8c52180b7145e15e425386a1148a1a5479089750b6622ec0448a3081231a7c3528a3f0d46290c05b8a2f0af21a845228a390be2024425280111e15129676c8b9a81231a8434f8a450d46290c51c85f10d4a28fc05b8a2f0af23b4c2a4853f06460c743628a31081e01ac5d085b513d6022404888bb126a129414382831e4626ea362c5b3066a2d8205bced30d3e1a8c52186a5147e1a845228a37146216cc05b8a390be22e8205bc5490d8a00ac2a280b7076615dc79583330d3e1a9451f8a37146210fc3508a450b6613a43518a430d2a0c8c18e8f2d00d60f943ba87770d7e1b0c3d787e30bba0c24113822b0cf627ac4dd85f31e4502de795834706663b4c34f86a5147e1a845228a37146216cc558843f09d21b1401586a314861a5419383230726009c5c9857b1376078c0f08573036a3cb403583e51e3a1dd435f87850a5e02dc287c201012d02de34f854906520c9c07380bb016e143a796c69f146e28c4362802b0a920ca419380e91e7a22ea795c6c5005615142a483ad004e0ca41918115092a042251bced3146e2e8434f86a314861a8452285450a7e17c451c834108f528de362802b1da61a7c3528a3f0d4229142a485450a7e16d479d89eb1e5222ec51b840f076a01ac0488577126a12947994f1d8d8a00ac34f86a314861514194832309563caa4bac6a10d3e291416184ed0d4a28fc223822d02d61a8c5218695065225d2252c6a10d3e291416184ed0d4a28fc223822d02d61a8c5218695065217c425289758c661f143e386bf0d821c0436f8787028a0354297811702aa027c77a8974946f1a7c3528a3f0d4229142da89eb0d8a00ac2a2853f06520c8c18e83411472045447680ed1e591b16769869f0d46290c3528a3f0d4229141938323146e15dc2bd89bb0d8a2b440f185b513d605fc50a85f315ad1b1634f86a5147e1a8c5218a370af626ec3508a450d2a3ce4028804f11da22ec0b484471e3a28c42d98f3d00d6036437086c50f6e176279ec69f0d4a28fc3508a450b663b4c57780711e8d3c7634f86a5147e1a8c5218a370af626ec02788bb00a223b479e8f391da6152429f8f45081e0d0478e4f479e2224d27a2c69f0d4a28fc22386a3148612ac0b4806b1e8703647a0c6df0d823cde378810e946f3cec51b8f371e693cee34f86a314861514194832305123cf47954a378d3e1a8c5218a390d4229142f88ad70d3e1a8c5218a39094a1a8452285f10d2a18cc3e386c10dbe1a9451f8a370b6628c42da89eb1da6152429f8f391e1e103c1d38b9a9e1f01ac04488bb02d63c3a51bced30d3e1a8c52186a5147e1a84522869515a22e4c1ce83a71e7228dc3d886c10f8e3cf479d8a390be212943194f3f9cce1d6279ec287051226ec02888ec9e773b4c5688b93074e3cd251bced30d3e1a9451f86950a9214fc29b85dd087e10e42238a31146e) (ReplayFast.packedGroup 6 0xe5402b40f980ea1a8c34f8a650af6271a069c11f0236268a03ac6a50d3e14fc194831d01a601d40a7895a81a317542878aee819f3bec10840758d421a7c3528aa709da1a8c552869506460c7406786bf0fba0344141807501a61a9434f85490a7e103c17289c301f203ec549834114e90b9634f86a501a60c7419380d1042227dc2a48075065201bc46989c301d101d606880d30d4a1a7c193831d027e0b9410889f70a1e01d457742e581a2033c35f87dd0d421a7c3528aa709da1a8c552869506460c74141c5a70e46099451141458aca0d52068c0d100161a7c3528ea5144603ac3c988f681a3033c35f86a10d3e1a9455386a3154a03442f98a230d4a1a7c07c8a930a920c9c19480d301d2234c3ba86a1154e13b42a2853f0646051408a847b11ee0ccc1a0813f00e2110414183e481a31a9434f80cf0d7e03e45498549064e0ca406980e911a61f743508aa7058613b434a8545064619ec08a88f701d6288c0a280d1076a0d0409f80710507143c55c817f005a27720a2c69f0d4a0ca41918545022a23dc0758a230a920c9c06980e911a629d435480fb02fe01bc4fb40f98d4a1a7c2a28329064603b407c40fb8d3e1a942a483270652034c07488d30a8a0c8c55c802f01f3045447b40d18b521a7c3528549064e0ca406980e911a6033c35f87750e021a8455382c309da059c29f85371e6a0ccc1a0813f00e211040a28ae507c2045c50983b715f613643f540cf8d3e1a940678ea51445033e3a087050d421a7c3528aa70586059c06986a3154a1a542a48329064e0a0c07588f70f8a14a424f8a9701f203ec4d2809105ca0c340ac809f01ca234c06886a50d3e0c14067815901f22692068c69f0d4a1a8c55287c5094e29d424f8a970a5203ac47b82830e821c143508aa70586059c069869501f203ec4d2809105ca0c340ac822901a227740288ab88f8b1a7c35186a5154a0a0c3508aa70be61a543e2863301d623dc2a28329064604543c98047008a1b223c9cf0d000d034e3c980d3000d2536186810f0e861bc63e486f08e531ca45bf48f58e860c323c9c69f0d4a1e4c47b85450a7e0c8c18e800f002211ec1328a9301de288a476c55d0b29034e069801f0a920ca4193801901cd034e00f80270a923bdc069869f0d4a234c54687b1141e232e0548b0e8f630c9c18a86c183460882069c69f0d4a234c002879311ee05a403589dd005a08a400c86a911961b0436f80d901a610ec04f8a8d0c4e1ec2465c02d0d3e1a8c3528aa5051212ac0b48f36911b1bc43e486de8fd7131454d47b18d3e1a942a483270652039c46985450a6e10ec2228441151a29d409f842b07e20eb23c9cf0d000e1d362a283290646002408a472b8f9a1e3437a472995ae0e045b246c78afa1b1a393c021000d1c8e2f98f2e8e2f0a0c31946ad8d5a23b45ac838316bd1b26352869f0d9215e438b46c98d4a1a7c3648a748d871b0c3c147038a5e1bc43e487868d871fac38146ad91da0e1c356450f8d4a1a8434f850f0d862a9a38bc57f13b91b262bd89ce8d8f00c456746c38b6e27ea287c6a50d3e143a356c38116e91aa635286a30b3e1a7c55288f713ba29d42bf8033159d143e2d985b913ed0d7635286a30a921514193832303b20eb42b6859485c70ac40f7413f8d3e1a84542813f0d462a0c191831d04ba3c7c50e42bd804a001a113c3a706a507e6792817a830f1a94351856d039e165a0a5c6c70dc504fe0c3869f0d462a0c3508a850d4a2a0409f800f029627442bd81f913de063c2da855f172507e6100813e82af0d747268550829704fc03581750d3e1a8c54186a1150a1a945408695029629a4221857902ae27bc0bf8183143a17cc5cd82e30b29055e11385b5058207e42ee8ec50e51052e34f814b009e0af4465414b8d3e1a8c54186a1150a0c8c18e814b0be6097c50e414b827e003c34f854506520c8c15e88cb0296253404d817f0d5228720a5c549064e0ca4073809f027e01ac0ba81870d3e1a8454286a515021a5429f831d010a27bc11385b505822ac40fc87270e561b2436187030fc6052c33d81170a4e055c0ad8992857b032c09f800f0a1d04fe351869f15061a9454085450a7e0ca4191831d027e15e42bd8a6913a20af40bf8a1d029e28ba354c11501d623d215ec69f0d462a0c3528a81027e15e4534857b13a20af446581870d422a1429f8329063a27bc2da8aef00de1aa215ec54906520c9c02780e8827f1a7c29f8329063a0af409f86a9829e253215eca390b521a7c0c386a315061a8454286a50a92151429f8329064e0c8c4e8859f057a17c453f847b074e03a408a88cb11ea00b45608ad11d7e19c456c42bd94721a94351869f15062744143859f02ea1a7c194854506460af446586a9005625d2354c6a50d3e2a04223822b0d2a070c39086c10f62176a15ec6a50d3e2a0411586a315061a542a48329064e03a4015804d038623d439184ab0d861f2c319413f8d3e0af450e8a39030e1a8454286a515021524194832702fe06140eb89ef01d204fc46545a98abe1a94351856d0396165a15ec1870d461a7c54186a1150a17cc5d08a390d461a7c54186a1150a17cc3528a810b52223417182bd0aa10b8e19183150ada15a45a88bab04f209b404842bd8f261ab43ad87170f221aa43a686a30d3e2a0c3508a850be62acc15e8a390abe))) (q (q (ReplayFast.packedGroup 6 0x342115cf1112ba012c350869f0a8a14fc191831d08f62a54078822a809700f4350869f0652151429f8323063a00340088013029e099408a804a807b397c01e438b8e3e0672042c35106aa1584205404d843607ba025c04d11f100f6350869f0d462aa403a83270646012c01e80850716105c58485790af629ec4f1839503c5105e35286a30ad60e4c47642878ade0a1a1c5c085162600f43824085807a012c042838b073a0e4c068c6a10d3e0ca42a2853f06460c74132811508f60344512438b810a00f402586a10d3e1a8c55480750a8a14fc1938323063a09941c58a250af6278c0f1839500a211ec068c8f901de2a52042c03d0d421a7c3518aa900ea29ec2bc808501a20e2e5cd8b350d421a7c191831d0de9034603a86a10d3e29ec22186a31552129c02583590af20e2c3b3878d0f9a00f4352869506460c742b585950aba0994382871714490216350869f14f60ca42a483270056039c46a80cd01a1013e2b18e5c807b05d402586a10d3e1a8c5548075065215241938323063a00f446a80e701ca002c0278a7b0af224d420b856506a6022412f8192809f1a8434f86a3155201d41ca839d009e105c4f1857b173500f6042800b0079105e350869f0d462aa42a2853f08f62a54191831d082d0216042800f0079105e2fa822a850f17b4732403d807a001a068c69f0d420ca41918545022a23e43518aa900ea00bc20b86f715ad021634f86a106520c8c2a2811511f205d402580750a7e0c740a7895d01da03ac54a8a2508f61594042806f00e227ec542817f0682278c35486c6810b0ccc350869f0d462aa403a8323062a2ae420b802d14f6278c1a08ae101a1012e350869f0652151429f8323063a012c0428115029e23e44ae80eb0457097c512409d87e20252042c6a10d3e02144ae806b0a920c9c194804b01ce23543518aa900ea1514191811511f208ac1438333082e29ec21f802d013a278a21fc04b15a9105e2558447045a05ac2bc802f01b20e34371874b0ed10a1e34f86a106520c8c2a2811511f214fc20b422b8d421a7c2a485450022003c1d687050e5229ea042c03d0d421a7c0038011011a022c46589fa80971a8434f86a3155201d4015804b0af215ec53d89e30456014402788f911aa05a414484ab088e02147a1409d8d421a7c191831d12ba03b40758a95144a0d04132817f0139021634f86a100ea1a8c554804b0af229ec2bd89e3009e235404281c90d59021603580750d3e1a843518aa9009615e453d857b13c6014447c86a10d3e0ca429f8323063a053c132804d92ba03ac512404b8d421a7c3518aa900961f14025822b050e0e9c21f869f0d42013446a802b0d821ee43a587250f661ed43e586a315521a5404289e300a2075c47c84ab0e0a18ca360c0750d2a176a042c1c1032a1ab2026c04b050e0e9c350869f0652152419380e5009a23e43608f35152a232c4fd808501da2572465c69f0d422a1403a86a503e216dc2ea8ba10dee2d82360c6a10d3e151429f80870d8110fe350869f00ea0ca42a485450a7e0c9c223843f11aa2a14072804d010e23e4360c95d082f03b43604287809608ac03a86a10d3e1a5419485490a8a14dc19383ab050e176c2238439087e23545488a8501ca0fc4215428780962e6c115802b0d421a7c3518aa906460c743d987b90f6a1d2c392841711f201444f18287038605d437ac26504b2289220bc6f3155e1a8434f86a315520a24255810e845701d4350869f045608b44f1804f11a9012e01586a10d3e1a8c55480750d2a29ec22184a7082e23e437a8b9b0dee0e343b3878d0f6e176c71e822d13c6012c46a46f78d421a7c2a2853f066611cc36046f58d3e1a8420b88f90d461a942cf81cf00962354356c5490a6e0c9c18a86ac882f1a8434f86a3155229ec2538075088600ac352869502d20a2408786f50dee1e343a587cd0ed218cc1c68333082e167c0eb87058d421a7c3518aa90a8a14fc191831d04ca11ec51285f51529105e350869f0d462aa434a828914f6129c0158169021e01d422186f70e961da41c5878f0a9214dc58488cb0a5e105c38248cb80ea1a8434f8a7b088600ac3518aa9094e05a4144810f0dee1d2c3b4838d06661a5437a878d0f9a18cc2a2853f08e21b0201ec01900791c162188a908d8311ec54a46ad8862251a01ec02700ea1a8434f86a3155200f453d85790a9214dc3608b0916ea1ab45c2842b082a2a42360c69f0d421524193832901ce235401e86a50d4614dc18a859f08621b0446546ad8d3e1a842a483270652039c46a80750d462aa401e8a7b0af200145848acf0e0a1ab4066856506a60fc4576403d807a1a7c35088f711aa0c9c18a8025128f0884465c6a10d3e2a444658a10922f1edc370c78d0dc123de1948549064e39ca01ec5490a6e0dac218403b8d4a1a8c1948549064e039c01e803b0b3d234e116844701a91fae22e81368fbb002400347c5850e0a244f1805111f11e4e26a83d08eeb15a42ac47418b121562382c0750d421a7c2a48545064e0c8c0f183b313c61b1e3638a7a827f125408240d18d4a1a84068813e8e0300341ca83528d7f0de41b9856b07691aa635286a30ad6165a33dc39500b1034e0698959128e049448b450f868a001a069c0d31312047452e449f8ae608821f0c42307a50b96350869f0cd10a0e76385dc81f7) (ReplayFast.packedGroup 6 0x10c40d485570a8a14fc191898b132a276471f8b7d1ce200ec099846b08d203f40038181119100ee2528315064615a413c809f064e08840d481b70d461a7c19485490eb622a41b2875f0f021c7401d81d701ce234201dc315064615a413c84a5013e0c9c110875b035206dc351869f03b200ec468c8d112b218140ce8b4e807706a4252809f007601040034995862a129404f83270442283c0f7498b93ea06a24aec95d014a23042bc88cc92bb26542bc898a91a3266405288d092b3265c05288ce91930764006847a91531a8c34f88a9151e0242454c6030c1228d21b7c3290a920c9c073800901c906a61b7856d03522e620d5c56d173106a61b78571174a0dbc45481ab035215cc29b8549094a027c21886a306520c7418a895d0d92187c4ac871f0c0a0f3c51389d905623bd40f680070ca6281c4648e4116f925764d4836e91630fc41e748a986de26a419484a5013e0dbc2b985370a9210c430f871f13b23bd41e786a503d6257432980a9015622c4456857d115126a62b9856d0a9215141d583b3131f006c75d436f894a027c193831504420dba47bc8ed0d921a8c35088c913c615ec32289cc9193263c05388c88c3f1a9447b861f0afe15ec535461f8d4a1a8c545857d14d90dbe1b7861f0ade2e9230fcb4f0c3e0dbc0f784a5013e152429b8f090862276438f89a91ce22e6230fcb4f06de07bc0f584a5013e152429b8e711e1215d42188b9913fe187c4d689c90e3e287447b49ff8aea3c244d68a1093b313541e9475b93fe1a8c34f8a0b0c0a28221b7c1ef06de2d3c3008315064609e435186a50b3e0dec2b5829f1e122df4197826d13b211f43ad836293b3024429b8549094a027c21886a313921c7c519860314690dbe5148b4f0c020c5419182790aae12545cc846704da25641b789d9000d28a63008574944f155c512c6a10d3e288e26986648eb71d6c3e987331d111f5e3d587d6940f154c75789c093531a9435189a9141215ec50349d393a62a22510c5490a8a0d141d54a1d837a06ec56a89d116712576351895c942314dc2a484a5013e10c42b48b9912b2065c47b871f015202ac1e783d30ca604cc45448f78d4a1a8c47b4a0f9e122d3a4f1c6a313c626f24fac3270646076c0f089d180163a9a4d6c5490a8a0eac1d989a7801a3a9a38fc71f16f925764ae89d1135a15e44d349cf86521514191800500160454082471f882a2e22252cb0f0d3e155c35089cf0cca12942b983290a920c9c10d802103d6001c269871f13ea0314005820101d128361978360939f12942b985490a6e0c7418a8b0f043600840f780070562056c46580c1139e10a24adc10512b60302502c081042128060be87098aa23c5438444a58aae1a8434f8a01094a15bc2ab853f0a6e0c8c18a8279161e008c003849508ce11ac4ec83730846271c26c49d98a8a14fc1a3847a91f3056c47c80c280eb1a8c34f8075153e15ec4ec47698ed200f435080910ed2191451d4a038d4a1a8403a8a990c8a295a252c4a50d3e155c3508a018cce0abc5098b4e93f7004c0c749f783ca17424fac5530d4a1a8419485490a7e14dc193831d0852031404080e90422003420385ce93df1f44384817893db390c3a749ab96523aa457949358196030a252cb0f094a24d24adc74d06521524193895a8f8b1d3478844a58d461a7c25287c5092e188a4aec6a50d4626aa3e2c5490a6e187c4e4815b08522572252c569063a0c541588ba917322ca415286a3094a1f144de88ed0afa278e2bd8a4a926b24d458749c7803e271a4f0c2b113bb27740f749358aea0c541918279126a0ca42a28323003e056c003810313c2011408a49e18d4a1a8c1948545064639842cf4935926a27761098ba9169e2e94594826d054a3a3a49ac315064609e418e81ef126a0ac24edc645148127561098e8e93a728cc3028a8691db1b2435286a30f9619144de8a5f0afe29223e5c6a50d461a843e546c98d461a7c03a86c911da15f453c49d18af615f450249ab941a26ac2bf8a02939f135478149c98aae1354235493582b6007c49a822a938f056c08549b98796173a4dbc15b027926963028e76932711f47274975865e39524aec3290a920c9c00f8105000e030c3a6895b807e03a24acc6a50d46256451e8a2b0af628b24acc6a50d4626dc4dc85791369251e750819c926b001c47cc3290a8a0c8c081803f022923de4e989d50af22722476c6a30d3e1b244f048d58d4a1a8c5048a070af22802465c01f02b603223cdc79b0aa11f3600580068f972a8c4ed857f14e51f162a4854507560ecc3d9c0171d751da63508091144e190c514403d8ca2192c01e47298aa61c9600883528e3f152429b857308511c5e4f6864513e91c1659484c517511bde4b588c080bb14fc2a2847b06460c7413286a3170a2e3c5ad8b33171a0964239862d1441016e02e800500b51bd6169814e88b708e407243b18a2e1a4a120c45b0482039a1d7c3af0a860ec2371c2d70d051b1e2248eea8d871144278854c8bb71a742ed46c189f21a02357c6a1052e18e20a7c16f029d1ab616186788d2b17ac3ba4227801a157411344a78ac20d4a24fc56106ad110e2988535081510fe257851b089615321c4c31f061e127a115c01f018104a629786c302b1034625183350711012e00186af025100f634f86a1045600f40258009001e)) (q (ReplayFast.packedGroup 6 0x176634e85d88e5f1d2c397473d8f1a1d9a383c78d0e0d000e39e80028e771cf439d46eb8e7a1baa36ac73d0da91bfe3c086fe8dd31e0437446cf8f021b3a3bcc7b50ef11dde3da87768ef71f243bf47698f921dea3b1c7c90ec51d263d587bc8dfb1eac37e46e78f561b9a3a3c7c30f4d1b4e3e186d28e8b1f4c3ce46cd8fa61b323a1c7d10f7515463cc85508a5f1e3c297473f8f1214ba37ac7870a5d1aee3c1852e861b1d1c18643658e8a0c32001c6bb0005035e0b580d682cb0cbc1b2415982ca0562045c08b0de91b1e28a86c687631a7c1d846c18d421b02371c6a10dc5116e0b9845a813b004404e414580260512390c16b11a51c7e34e8f308d27009c7804691896a3bc2342c2931dc11a0e0078e9a8d031a8476440e982e603a2071c17301c503860b980e081cf05cc07340e582e603920a4c16f029105360b7814c8bcf1a942f345e58d4a17922f1c6a50bc5178635285e0822b05c408a467f8d421a1231ec6a30c7919f634f86928c771a8c31d46398d4618e231bc6a30c6d05860b681608ca71a7c34846478d421a0a2d4c6a10d011676350867e88671a8433e424182e60902216c2d31db907060e0830d0e861f24390436f861a14bc771874886bb15444f7879086531cfc18642e3861a1d2c3a441a982b6030a0d3c02306f1060e219853508590246067809100761a8434f81830bde19942ac84c109ae134c2ad855d034e2c6c5b88b7916b201a41eb8e80834f060c048803b0bde15642af869f0d42199426985490a6e10a42ad84c11d7e2d3c01281a717122c3c0c38b9e834f0c9c18e821b000e07ac50280c4830f019c74c418396fa14dc2a48183086206a4048831d062a061c4ec83cf056207bc17181a1034d0b8e04881a9030e14dc2a4818308620f3c19385a90f8a0c7418a89d9056207b410883f1011e07bc17187b1000d0b8e048803b0d4a1a8c2a485450b3a06cc00d83ac830f06a40c182e30a6e152421880910d4214fc5d48b89161e1c7c0c3855b0aba10145cf8b6317460f5c3388a7c830f009400380910b5200ec35286a3064e0c742ca8597030e0d741b781a100223bec46442e3807606a401280910366073c171847d065e060c5d48b0f0c8e1c7c72742e38652151419181150211060e0d480910042001c01d875b0436060c07f88a883532df42a48537064e0c7418a8653035210c411089d905c506a6329831d062a06a426a89e08717084c0f741a9969e23dc5d48315064609e4329832f012200ec35286a3063a0f443b482b1035216542cb837b036e0e2c23e89c691ab0cbc1c54653865e2354587871f1752191c4c985490a6e10a418a832311aa09e4587871f0ca62e9247bce7d169d23562a48537085214fc191831504f2235447b84d891ab0c541918279169e2ea473e86470ed20a7c46a48f7803e23e400348d5974a0cbc74f48d19c961c2a464c21103d522a601d86a50d460ca42a4832703d608ac04080e90082010c2ce47c580761a9435185490a8a156c1f78595030e0eb21b7c5490a8a01241b7409181222df2382c29f03e207b2048c0cf0121062610d802101910246350869f012206242f78a22831306245d44183843607bc18e83150f8a0ac2048c09103122d3c2a48537085200ec35186a10d3e0c8c18e8b9917522e945c485ef0ab2199426084d7165201a40c18b0f0e3e3a645cf804f16722e8c12e862d11a1060e01d83270646086c01080c503d606c40c180070082078a329c8a90d461a7c4e9461f8ac23aba15ec20903d9062631f80910076152429b8327063a0c545a78b99057a1c1415881ef03da086c21883d3079e187c23080250ab2001c0c485cb011e084230fc091169e2e6415e863f063a0c5438282b103de086c0f685370a9210c41e78653065205845878b29054a00940858007034228844de88ed0c3e15f447b47058076152429b832706462764218821b00421d6c3e281eb0362001c07f818111910af65d2863f065e1a8c34f853f0a6e0c7418a864717120af426c82b116521c141528a5d134a296215ecb890c8e152429b8429065e1d7c587871f00ce264c1978ba512b20f2426088d5057925661978e4891ab1a8c191831d08ca2e8c74a862d16720974468c253143d23260f1804101811f1610d802102b6256c003475f8436232a3adc21b004206d236dc2af03dd19362be89bc8c8f16945c444a58d4a1a8432389b90949024604880cf80761932048c6db032a152429b8323062a09e404889d909aa10c400f815b000e033c09b40919d7e2ea40ca8315064609e435186a117322e945d18e7d0eb618b44ed80908eb72df41978ba51712169474f46db9e12065450989dc894b16845cf4049803201221b7c345075906a62af855b03510d86729836083571e0436d41a9864e0c8c0d389c303b1069e01d86a50d4615242a2859d0b2e156c2ae89c3075900ee01d83230ae606a4193856b03c200743e681da819f1f14081403b8a6e1524252809f007610c40d481a5034e15b42a9853f064e0c8c18e81eb03de06ac4ec80070302078c0068009080e033a0d5c5370a92129404f803b086206a40d281a70d4a1a8c194831d062a3bd40d582b1144e1c7c00389a906de23544ae89588077129404f85490a6e0c9c18a8431044207bc01d871f169e2764784403b894a027c18a8327044207bc0f585370a92) (ReplayFast.packedGroup 6 0x158412e8b38878f0cc4358425d96c60cec3ab80f98e7639fa01ec3c7007901d612e8577094a188c35286a10a9214fc04889c5057a01d407c84070b9e15542a2853f08f6125423340f98ac20d1477d407595da001a01ec0f9007a01d24e2c091094a188c35286a10a92151429f81e50baa17441a183b5080e00743ee43c78d4a1a8c35083c7007a190c5308a630af627121e3c6a114060f1c2bd89d70c8a26fa1e3c6a30d422a743228a5884bb28941e384a50c461a9435186a10d3e09745ad8b8f065a18b453b8a790c8a1904525855103ca1d5452f85d484bb28945b185a506620f1c31186a50d461a8434f8323063a013c526862d14ee29e42a886450eaa292c0f285d504ba0f5450d85f70671293619886a50d4215443aa833b07aa0f642ea820915ed289604885610c461a943508a4d0ba207945124a4d8ac2188c01d86a50d4215642e881e5149e117c23083550c3f00141bb43c7812215dc2528b8d06621694526879b0f2a28c4389876f1cce187c5378b650ac23bec1ea8403078e018c57a4a6f8d4a1a8419d83d5152e2bcc2ea461f8c461a9435084c1144a07942ea85d107aa15542b084690c3e2d92512c03d0d421a7c5124a4f8d421a7c5238a710c8a29ba526c04f1675289652786431499187e2368338894b024430f84a516c5172e2f78a24894b12942aa862315da187c2e5803b16262c6e24a837696270d9c5814b0f8e221d54584c47306792c0e2a2853f135711ec23345cb894a188c576803b155e0dd41e783d313b20dec1ea85cb09820cec0f68751053e1bec4d549e386f211841e944a58d4a1a842e881f10b9e0f545d1832d0c462bb401d804f167207942ac85ef1752094c0be87111d0a1d54518833b094a278a579c1f102f12bb61938315004600a41104a5f87aa0cea4fbc6230d4a1a8434f85d50b9e07942aa866685cb188c35286a10d3e1994172855513ed1aa603286b68c47297c311803b0ab207ac2e583d103e207bc570804f16721aa40bc87110dfe2bb2577c01d06ed2bb6260829f09aa26aa52fc62300761a9435085490a7e013c2ac856115c2101c2ea81f115e62e245b18b3917460f6435481790e221d5452f4ae1841207aa56ccf1706792ac62b185588d5302440db8ab10d512b5e00e80068087010c0744ad5826a01fc06046738ce60dba19bc331066d01ee02f807a8c47188c5d186a50d4215542e881f10f76013c59c4ad1850e2e92354c6a91731188e048803b04ce2a345a782670d461a7c73e84990c452b3e0bc8ac99d161c2a562c209080d2ae63a28582956707245544ab1807606ec0df81b7169e2aa456a4aaf87ee0f3a554c01b03612a9e1bf89ee954b3cfc50649ef941a27bc3ac4a9f86fe3c6254dca9b159e06ec5604a9b837206fc5a54a998012015a54bc175036e39ac5a8803b005206cc13386a50d420f542ea81f10f791aa62ad86a8952b14ec29984b909663b9a549c4ef09b12a460f783cf017e0bea547c01306a5179611a85e4951b00a40da42fb85f60582545c05105320452544c4b5095a0dc2543cb0116061532542c5ef09ae11a2541c23301d12a06259811494ff1f7c7744a0f87ae283a53ec46d14f713042344a7584ce06ca539c26d033929b623e8a6b88da119a534c4d713e9299618c831f04bd297e239833e94bb0b34117832a949309b40cc4a4584da091a521c62d0bf529061ed83d7188128fe11d85e4947315b451c4a3d87022f2a51dc44d06e928e60e581b0946b3b6c3454a338ede0f1a22dc45508b51e662398798945f11f40b24a2d8aa60dd2515c31103c526b61d389ac944f125434983770896289a514c755067d289e1bb89f5073228121d8c5ef08d2119c2428a0485f319ac33382f90761288e3368665059619fa510c4db067d28761488638942b285419d4a1386fe0cea508c213033d283e1e384c108d211b419f4a0b837a0672504c55d07260d4a3c8c37b0f21281e260847d13e9281626484cf0a991e963d28a3093ff3a144dc49f58bde11aa4f7ce670675278e1bd837493c33acc19d49dd88a617924edc44d0bc9274e0068056939b1b543ab49c9871e0dd24e1c56b07260dd24dec44f085126e60dc8178935b003476c49a988920d4a4d2c56b13491de63bc873e934b0e4c1bb499988da0d5a3c6cf170f19265e2ae80111db20d4c25684f70a9926562ae85589327094c123498b86fe0d8a3d5c7ab0d1525761c1836292b70e1c5e449598c5a17f247cc6b70e72091a47bc255048d1e3e2b2878e91a7115407348c98cba1562454c5fd0fdb1d0c39847d388020d5a3e8c24d03151f2620a89748f8b093412447c387020d8a3c8c79106e91ef612887b480f7033473486d300f51eee12987b5848e1ec6743817c8f571e2c3f647a78aca0d5a3cec56500260d5a3ccc3d7067d1e4620883c48f1f004c0c9478d87ae0cea3c4c027000d1e1e20a81648f0717643c0c9bb0e7d1dfe121817c81a310f4068467b801a19ea07dc00d01f51ab634c86ac8e471a6c39147678d463be23a5c6a31dad0cfe196833e8c671a6c31946318d3618c2344c6970d111a2e34b868a86730cb419c433d865a0cf219dc32d06750d7e197835e86c70cbc1b140d982d6036206ac16b01a9177634e85dc821f05a408746798d3219e21e2c33107890f1e19883c687870cc41e143c186620f021e4c3310791)))) (q (q (q (ReplayFast.packedGroup 6 0x2e4617e82f303dd2e3e25d84b702892b4617a8ad08dab004c2b286d4971b273c5a586468f4f1e9c1e74b89846a17a25c2c513065612bc256814496ff10fc28d8145095a0caa3d3c0130aca1e9c1e88a8f096a1454277844b06552df61e783d306ea0de4599c51316652de610185630bad147e28f82fa96eb259c1104b63801e08041438b6116c6064a5b8c2c504c52d9600286d583da07ac0c781930daa0b145b24b67821a03ca5b1c2c516c52d961778b638462098a3d4c4ff029d1b560c98293031d16ee2dd86d50f512d86100800f050e0a4c0c94a77805229da5afc3cf0ba20fa42f3445788ae179a5acc00b03922d625adc4f706552d660c782cd03212d460e5856d031e00140d94b4f80520de25a5c2cb03d9103616281ec8813103429e8408968b0e0419d4b3d8a4219f2546c57315192a2e25e8a8a96770dfc19e4b3989a627d259ac1ef058e07aa599c4af0a912ca615481ec9627082415e809902630b240988ef296070fb41c8832a95ef15cc0148af695f707ac176828d15d92bde0d8828d03de0bb4579caf303dd03fe0c180290a46060c2178573089603fc1bb4af5840a07b2579c1eb15db08dc163826295cb06b4568c2ed03dd2b160fd81ea9583008454c47eb8fd6041254ec17302e2006c00581c900a52a6e0b9816d1533086c06049b18ade26c24ffc1b9033627fc38a4a978ba2174c16884fd0b5129e622682350bcd29de2b9837494e3154c2eb8a6f8ba2298e22985e694c3115c2f04a5f895a297628d832a94a3169426283c8949f0cc473742d385a63bca513c0e9046607aa512c4b10c751d2e24b85ed08cd0a6e14d874a940b3b7c0fb49e387de0f3a4e7c2d50b9a191a12ec1bd0b0609740ce4741895e12f4084458b8b161d024d8c02709320de248cc4bf0c79239647289b101da24624e0c55f0319265e26983d08e4b100c392496783d60bbc0f6474d89e213dc234403b80762972361c03b144d172e01d8996876300ec1d8454d807628122a4c03b0d8510fe01d843e8a8b00ec776453f80763bba29bc03b1dc90cae01d854c84c700ec195426184c60c5c13043278bce178411a831d83fa07aa02ec03b03d606c40da81fd051a0caa01dc05d0b9600ea18aceb3067903ee1ea809188220f3a01ec29f03dd00ee048803b00ba00f421180fb0046278a01ec03d01220174193831d062a08840f581ef05621e4c2a48788807b0244014800700ba00f40f78315063a0ac40f585490f2500f6048802900ba001c10d803b0a8a14fc18e8315007a07b415884d5092a1e4c1bb8465068a11ea01ec05d000e15241e8879301f600f429b8327063a0c540b08461139e04143a6821092af255c4d0496583ea28024a2c11d128923f602f86b68a9300f44e085490a7e023c207478d8eaa1efa34fc73b049107e60fc833c880b0cb435c433788160044202405d80ba0cdc34f46a59296264408d8a508d47135c09b459591fa259c08f896480bb01745d44417855e07b207dc33701f5017602e8091144a105c19b86a500761a8c2ca837b17121694198878d16c5289601e8b9f144a2e8a525c1bd03352896338809117322e242d2833115a21e5c3a482551485255e52d811b12ad280e36b80ae93ef3a140bd49df8be6275e384817a93130dec19e48ed805206ca3e5c7970f4b39d412346c98eaa0cf2350c3d706761d542d183310aa1193610981ea8c470cbc35c44a58036001a1aec64313110cde19b849501210cde2aa8467066e001c1a6855516050cde0138090864711f41af41578c06055a172c02906ed0a1e100800f031d03ee01d8558819f180434440758016289202ec03d173d013e3d285bc807b1a9435085490a7e188c252807506f6280c01e8b85019e2e4402785cf0ba208240f2840713ae1b243e588ed0c8a1932027c091094a00f45018561009e0a1c02e40cf809e00f450184a50076033c2f785590ac2017201ec2e506461584048803b00ea0dec3118aed06ee292c2088a030d4a1a8402789d71df615642e883d5080607944ef833701f62cd4230803c81f702442a48a4b094a14dc217862315da0c8c35286a10ac217440f88a03043602ec4eb80fb05ca2a6c198835c866f0cdc57d49df8ac21a7e01d83c58bde1562172c3230ac2024401d807506f6188c57683770d4a1a8434f85a50ba22ea40f282e508c2199a191c5490122292c2528537085e188c10d83230b4a2ea475f8b4e8647013c59c80910a92292c2528537085e188c10d89df0662084c191879b168a1af452643238c4602442a48a4b094a14dc217821b1406277c03a8387009e0c9c19181db0f960dec364841106621a9435087950f361dbc35e8a4f078a0f241ea83d90c8617544fb820915f5293e311809115da152452584a50a6e10bc10d8a0313be013c193832303b602ec03a837b0426018c5268ae515322b02526c1bb0335277e5018b988f970dec35186a10f9615f42bc89de949701d41bd862300762bb41ba4a258392063a501c07506f600ec35286a30ab6165203aca0300ea105c0484a1b84b205ea501c4a50d4a1a842a4853f00ea156c2e88ac50b9d01d65cc80cf00e9275e0278091094a188c01d85490a6e0c9c19181db03c6086c0d18395085e0dd24e2c1bb02f21ac6760819a84bb1af43d1407580ea2ea45d185ef0d3e1a84333829f00762ac44fb855907aa) (ReplayFast.packedGroup 6 0x395c011886d0f622d1c3f58ac68f6307c45698b4d070200043d88b37167e168478c481182e605bc04e806b0a8e152c04a8e5500120eb4050881110db2b0c59589ff168520465698381168e1fae4ff8b2e8f6306e450a474f82e605b40b78093013200141e580c2833306645c346c984a20c563d88248833306640b6816f00d2019c57e813f026a0a7c033806315b605cc0b7868315fe00041288e78833305cc0b6801f018614e42a58119085106161288248827f05b40b785a5174e1a8c592411982da05c409f404f8ce2013a063c17302da05bc06080c7000a0f2c04a40a18a8e05cc0b7854102e222dc05088a5113e03b423d88c2814705cc2a083f7162502860c28009116e00142a3853902e605b42a5854102e2028c4708199014204643f58a99150d04660b8816d014623840b788db116e06140cc8119001e001418a8b1710da04da18ac0a3030a003c18a833d0eae1bac12880f4862b05c40b788db06420c6c3a74199800a003c004819902e205bc46d88110d9203c418a46c986420c6c0b886c8833305c44088ac31656066414f86b70e721a9c3658039036e06e40df8b4316ba15b40d9826704a20912436c17102de236c190816d0636041422e88f30e9f03c4364c25b11d106660b8816d11c205bc46d813511de046c58c40a3830a002400780050332028c128817102da040c13383210636096c43688f8814700140b8816d014622dc0c280091586040c016800f0332151c29c832102e60c6c2a585410fd6096c128896f135e02840d080c1150d028e0028185001e00240cc816d02e222e401686c901da03ac19e874f1c86040c13388d50146239c0cf8abe91cf05cc0b688e7064205b418d80a104b625ba051c17302da084c05180c115751b260028185001e002436448e795322aea46ac32d02e605bc00186a713c21d5c74283d5067a026407781f102f922e60cc89b50d9305bc0cc83210636096c128892e83330c840b9816d02de0c940b88abd005a040c0cc8905123a07640d080c10d9224a20ccc17102da2af4081802d064205cc19280eb033226bc4b781d9034203044fe86c9814a2bfa0ccc3210636096a0c2c8b7064205cc0b6816f06360c941898ae715d6066445689051d2e258407589b512de061456f419995d622dc573832d064205cc0b6816f06360c9418986c9053e2ba409a88a503322b7474b8ab70242002c47386a68d932bac45b8ae702e605bc45c88a515c603b474d86c90e7122e646a88b891cf3a8456f48d595d63a5c45b8ae7064205cc18d8325062605c446a8ab7153a016c56f89b511ce06844e548d595d622dc573832d03322b8c74d88d50e713a867338e85067a03bc0bd4e9b81d6091274bc17302e206dc016805b156d2bae0b8816f11b605b44708ae915c60014082847d092a2bac74b836295d305b40b7829f023604d456e48d58d6e028446a8ada936b03b407581f891ab001454d48b991aa05cc0b8805b156e2b8c45c800502da0414190831311d7125c13c48b982e605c44da88eb005a22e2571c00502da05c457448d595c600140b6817111aa2ba6133810291ab06dc002816d02e2041423e849511aa2baa0ccc02b116e2b9c190817302de0c940b888a511b600b448e88e70426272c13381a103b22b8c0c28199125e1c7407786c8939705c40b680050205239e0b7816d120a05cc45280050182239a45bc005064205cc0b6816f064a05c4009800d00222adc45b88a5120a236c016891d020607640d0822b11cf2ba449448b7801a004455b88b7036e272a45bc00d0022004c002832102e605b418d832502e2239c075810304b622dc4b789af03b2068411589fd15d3029456d48e7801a004455b8013000a0c840b9816d064a05c4408889f11ce23840ec80390d9a1aac0508a9915b5272e008801313962ba4189832506420c6c56f817104b609444744ae9864205cc18d80eb005a096c45b49cb86420c6c0b889ca8fd70c840b7831b064a0c4c0b887eb0026004456f81d9156e2b8c0dc891d1397239c075825b135d1fae002832102da05bc18d8325062605c45748b431586003c59581d9037224744b088e7023203b458c87eb13953a661c3837f158d3a561fb85d50cc20f425ccc44f17313a2e149828b03653a0619686b68f430e1c316833d0f42160a73ec15b136e04d427a814e9ce70e7400e83749ce308b422385da911b0a24255810f111a035a37ac44109c61bd2737c28d046206840f04e6b85e20584248851908d5399625a84ad06ed3986298853d085d397616886c08f431d543d04e5588460f3a51dc4571476179a53bc573005229dc1bc84af0769393e11a8a7908ae29da726c5711da9392625886369c8b1b2c01b4e41804a09d40da4e3f8dd61d5a22cc45901cd38f6227851508612f2622685e09757003c1fb820f012d00ee0d982f5051600ea5d4c56503212e9610081ec8a4b0ed41bb42ff85fe14940b049ef870227ba512c63b144a12dc23341af83f606ba4e0c21503ca27025b8c1ed03de07fc0fd8b518432098a0d7c1ff0ada072c2af81e5147206bc00282ed03220a2c13149c18396157c0f581ed16a2270410c828b16e12e6e1008b9a9747113453c81eb03f6080c2f44ba18406158c2e94b9f8abe1a525cecb910ca52e6e0f581ed12ce2d8a5c6c4fd17192e6611980bb01c92e4e1008203081d)) (q (ReplayFast.packedGroup 6 0x5bc019893f02da243c16f817111ba05cc453813902ae169c0b183250a5a14ac220844708761a94462894f0b8a17044ab8925057219e43f382e3050a0a2448f84ed0b1e26d215cc1390a7205b40b783130c7e0a8e32280eb8ca6034a019c13902ae169c0b680eb0586046c1ae836500660c0c15188e309da12ac15c895705d61ab43f086f1021e04e4075811b02da05cc45782c306ba0d9401981570b4e0a8c15c82eb12ae1ab43f2868d131a1f8c4dd82dd12da0b6c4b9802b005a258c73785770b221c7c46242b9827203ac161811b06ba0d94019816d02de0b8406982dd12da0b6c4b98173115e0ae40ab85a70942231428685950b9214e418985298ca619f430e8ed48a1b111c03781f70e5a3b7c37087af01b21774015802d0aee39bc4b144a18a72152c19283130b7e179c32986950cf90d960b9816d027203ac08d88af02ae05bc34e8699118a26842e085c3132202640388aac86bb05cc0b6813901d6046c45781570a7205bc1898225045a165446285c30e2e05cc0b6813901d6046c457822d118a055c0b782250b2a17144c880710b86255c334835d057a2be2019c16d027203ac08d82b90586058c0b7831b0a8200cc29484a1095612a44cd84ed131a184c4aa80d305c61fbc31f85a915c500ce0b6813901d6046c16181570b4e05bc1b2827d05120a044b984ed12e2185406985d912ae0bac57186ad0fca1f6c3f480330a1a266c30b88bc806705cc0b6813901d6046c45781630f16111c34488c50c0200ca2ecc547063615043578a870b510d960b9816d027203ac08d88af05720b0c0b183651dd20c344dd868d140a236409c80eb023605b44b1898d02ae169c2a583250bb2231450bc5910bcd28160b9816d027203ac08d88af0572055c2d3816f0882111c35288c50b8a16540378a0491e317ac76740eb863605c4478832101d6097c50b499d93761762141c22d088e0a0a4a9c16f02e6229c49f813902ae089411689230b8623123c0c4470f021c7a462c16d02de254c08d899c806704e42a383210c760b0c0b981710b1e163402d8a5915a600b401988c494b305b40b7891f0236258a276c13909da29624abc13902da05bc4ab4a5b85c21a2252bce930dca1a9a276c16d02de13b252ac7430bfd23260b68171000a04122e3c5c71191294e33586690bd62cf2523c20303d9287618983251d4526fe2f6849308d5268e11685d88f0708b4223878293030fdc1e8464b8a720c4c329404f8b42013a1aec35d0c9619144d1435d86ba260209cc16d02de04e4592415782da05bc09c81571649267e0b7816d02e2235c25084ab121a184c48946478296191a3e7c5390a96124c21441578a820c6c33f87cf02ae19a45d3468d8dc21a324aac54702da0a1414d89628fdf151c19087ef128b1a2430086388c2714e418986130cf9238e0b6816f05b60b844b9861501a523661428229005a0c343708646917b151c50e46158a720c4c30a867c8f9f1f3c43fc53906261c5a3e7c31b0a8219fa38bc67d0c82194a346c02f088a191e0a080d88c8317ac33541578a720c4c31f865302ad18ce0b9816d115608b44c1460382da05bc4c2811d1285176e0b6816f1289164e0b6816f02e2236408e88de89db255408d899e85d7046c27689a0858705b40b7817111c6046c46e41578a820c6c31f864702e605b40b7854b01a62b8c4c388bd02ae08941168717147e295a0abc16f127e150418d863f0c8e296c27682c302da260428882eb02e223c40b988bd0d2e058c2a583250b260c3417187ef0f9e1a3430085db14ae17a42bb815714b21634523844509520dba0abc16f127e150418d863f0c8e296c276864102da2604288817111e205cc45e887f0d2e058c30184ab14aa1e2c3198445087619c4523815714a60d9c5bb45db82c60b8c3dc817111e205cc45e85470642111c738836f0aee12ac31d8a588b2705b44c0851102e223c40b988bd0d2e151c0b1828505120a044df8a59142e2b9c52b8447157e15dc2c985db148e1edc254878a95cf152c192858f0bd12b8e0b6816f0ca219144ab498782da05bc3218945928a261a56fce6506552b7617e82210ae219f2169c4f505a5149655b852495b712e408a4ac7843606c255fc2970c7908e611c80e8957b01940014abb87de0f4255bc37708960de254ccefd04b215442d7c5af0bfd2a1e2f5866c94bf0f4422483d2942b0fa43c949ff801a0d424fec4f10815272e3a2870a936b11342f349af872a2bba1e4c7730791087610e821704c51f4e00887d292df0fc41e646bf8a6614d435f496184a224be0be89298e0a092248ec29f03d923ce2b18b6491df0e441aa48e9889217bc3a685ef13ea297c23448e786760ee450648e188ee3b6246dc6e70e1d23560048e5691870cb451b48b993c614541e848b78ad22652452c56b072615742cc489f83ea05e2436c86d00be019456e486d95b6018457e4811833e092c3f5c21300791d3e14f8248814315042a585390a8e2a1c0358009076a2aec1c380a0881f095418a40a38a9615044ca85590ab6103a047c08f0e9e028a3d8c54702e6152c0b8805300b600341d5474f80c22bc20ccc17302da008c21180c2818f19c423982590bfd023e04780a300ca2c32051c19909aa2c92047c199014605cc0b78683013a05b4063874f0426086c0f884d310220f541e5808f0186) (ReplayFast.packedGroup 6 0x4840918577024e054e3c08982824f14e418985870cfa23c4329412382da05bc48181731156152c19281230bce260a091c5390642058c1928313088e14bc323867d0ca600ac2f581e103c615c4558412182da00cc0ab853906261414281897b12fe19f432987cf0c32186c161866a819f152c19285e6814700cc09c81570b4e151c190817302da05c4067811d023e22ac46f898501460a6c31e876712ee15dc4c186330e3e1a343db40a3806604e4067811d02da047c4af81390066033c08f817102da047446f8173115600b4114898502ae169c2a383210c7218f42b4812102460364035807112f2028c307860d020d048e0b6817311560c842a3863d024215dc0b888df005a08a42a086df0dc21d8c3db80ed0bba25f44c1858d12ee12a43e34121888e11144c1858d12ed033e019813902ae169c2a3832102e605bc0d081210c7a033c09185931146054c0938447088a25042c68936824f05cc0b788a3123600b4114812701ad054e0b9816f1146246c0168229050a05b448183210a8e18f42bb85a702c60c6c04f80a5014e054c493893b02ee250434e871f05061ee43b281c302ea095c132892c82ef15a429c854b064a0c4c2c6822108621264172412782e605bc451891b005a08a40b689030a120c842a3863d0aee058c2a081710dbe1b840a587630f6e17744a0858d00b624dc55584a9071a14bc19984db08f624f2091c3210a8e00cc31e85770242180409c817302da05bc0b881251142235c13e88fb005a048c488858d00b62b4a091c16d02e205bc09c8033024a235c0b988a1005a08a41428819024e055c2d381630d3a111c38f87ad0f6e1ee43f486e10eca03640e186b31cd21b9c3698123133e034c3288a5a82471e2c26e84db1d2605dc03e40cf827200cc0d083210a8e18f42bb81570b4e033c14d828102e605b40b1816f0b26228c4118903128224dc09185090d3a111c38f84a9005e1edc39e878b071a137426d8eb485030c842a380330c7a15dc09c81570b4e05cc0b6816302de05c409381251142206446b8911120a1a74223871f095200bc3db89bb0e7a0e34001875704fa1cfc26e8a2084fb00cc09c816d02de141c28180d30c2624320d0c16d02de180c09289128243151c1908638819f151c190816f019e1d9c4a140cf806604e42a3832102da05bc0928767122500ce09c8547064205cc0b78033127e229c0678229045a247c46281210ece13b2090c033019e04e40b7893f02e6229c11688c502420c2c0b888dd0956043c01980cf12a6255c0b78173114e08944918157027224fc11688c50b8a252c27483090b4e1bbc3ef82a30cf105660aa8703021d04860b78173114e08a448f817111ba152c192802f142e2522067c16d02de00cc487817111ba05cc453893f02ae0c8418d80cf02b2027c05280a71256253c16e827d060e0adc15a89231262176427684ab0242043c0168f1b123d04860ab816f0066033c0ac809f02da243c0b988a7014a24ac053894f05ba24fc13e82b5126217642768139056e248c2e188c501a604840aa82b905be169c37686f30fd226ec0d085dd0af6296213ec16d02de04e40ab8033019e056404f890f02e6229c052892b014e253c16e80d30d2e04840aa893f05be05c446e85470642058c14082eb09da09f419487e912890bae255828912990b7629c854b064a0c4c56e8653085e0b0e2e383d0850304840b7803302da243c0b988a702b20294495813902aa027c067893f05be05c446e81570a720c840b18325005600b4017891f12920b0c276869b05120ca43f482dd0342034c32e8add0b162ac40f141a182de0c9418986890c0a24cc0d08220824305bc019816d121e04e449f8121105e0a020acc16f006624fc09c816d121e04844178159050318fc32580d30c9e1ae20acc16f006624fc09c816d121e04840b888dd02e6229c4178281005600b448f86b70e22056415b82b5124605e4498868502fe013457f415982e205bc01988dd019e05cc4538281005a247c0178949058613b4144869b127e05b4487802b05be055c2a3832102c6152c192830d06521c1c3f482dd02b219742c583b303c2078c2b98ab082b305bc019893f02da243c16f813901a614440ac42dd82de00cc49f816d121e0b7c09c864b01a6144434542c38a8e0a6a140c54706420a04175816f02e600cc45382b902e2223446e428182de05cc01988a70572035c370817111ba0a0444684ec8503033c0b78033127e05b448782df02ae058c13e82c3061a0adc15a8923126217242ec860b05010b0e0b78033127e04e40ab816d0d3a1a5c55a88c501a619742df82818c22156213ec17102de00cc46e827d050224cc49886150bb1033e15c816f006624fc09c816d121e048416f8173114e255c161852709d213943528951054621fc069866905ba0d7406b86dd06061fa4067435d82e205bc46e8173114e20bc017894913c20d045b4430382de00cc49f895705761a640b6890f05be05c446e85470642058c370830d05120bae31c84ec85bb05b40b78033121e05cc45385390a96027c053894f0862046601381188587255c16182a38c7e14e4189816d02de04e44ab8033054624fa161c16f006624fc15d869902da243c16f817111ba04e40ab85a70a8e0c840b186790fb61f9c3f482e304fa0a2449984ed0c2a034c28889448573))) (q (q (ReplayFast.packedGroup 6 0x9943cd42bf8e921c3a0fcc25303760dfc0fc42b98fd6067a15ace851cea24ba102c20516510a8e1fa832a8537134c4cb898107ea288a144c32d13c10a1603387c88507001456a42818ad61b0a0b5c16b0de9028600880a084fb0bbc5b1422d871e2c0a06ac22d01a90996197800284af0fbc45c422984322b92112c239144d083e57b8a8c83ef0854562402f895600ba0efc021158d07760ef831f03b9070e1d188e08343080c479417f80d229420bbc2fd0cf9058e00e867a819f158c06741598ae62d3a0abc56b1ce5054e2b982e482970a7448c41398ac21c92093c4fd139d04962b28a8e811713ec04541238a021b8a090c4c108fa11aa08fc387067904760d981b5038e07145a840eb889e039206cc25102f5035622380d5122e268a06bc4f30b51034e165865f0b51033e007820f031d028e22583ce80673b3c33f402f851218c2016c53902da05bc189813901ae034c38b816d02de04e406b80d3006600b4092811f02ae028c0178503121a033c325865d0ab217240f640cf8a720c4c30d867c814718fc325402f82da05bc09c80d701a6028c019802d023e05c409288d7095605cc450869b02ae169c29c81630626036418082db120203ac01789150cf21f943c5843b1212294c329402f82ae028c34d8139006600b408f812502da05c40b788d70956036418080d701a60b6c48080eb019e1cbc18281731142169c29c8313005e241c08e85950b9214a208ec07303ed03ae0b6816f09be137448a89070a720c4c329867d0c3a171a06cc16d02de04e406b80d3014600cc016811f02e2049446b8289095605cc450869b02ae169c2a3853902c6152c18980d901d6165415b80cf09be137426d8915120e242c2e08911050615dc2bc89050ca619f41a085c70ade0eaa067c7e70b4e05b40b1816f0a5e19e4067891481d705bc0b9816d1142058c075852f0882111c48385c5122103ae0b6816f023903660518139006600b408f816d02e205bc09288d7051205cc450869b02ae058c075859501b2047626f84dd122a173448340d9827205bc0b68033005a04940b180a30d36047c0b988a102e2235c14480eb0b2a035c06984ab02ae169c29c8321064a0c4c06c8915019e1cfc4dd85c30b922444116878102460dbc2bb88fb056a194c33e88ff0cba05fc2ac857103b503ae15b822505c503660518139006600b408f816d02e205bc09288d7051212ac0b988a10d36055c2d38163057619e417187e5045a08943c589110b2a11042e2890681af028c09c8033005a047c0b6817102de049446b8289095605cc450869b02ae169c0b186510a0e0b8406b891509be0aec33c87e50fce1e2c1718441088e089448389110b8a165206bc02d05c200cc2838651014604e408f816d02e205bc09288d7051205cc450869b02ae058c06b84dd120e17042e689110b2a08b415b8a3481af055c09c8033005a047c09280cf05c2141c32880a302da05c40b788d709561a6c0b187aa819f05bc0b9816d1142110422389070b822442017c5cd03d900b60b9816f006604e4090811d1146164c18d854101ae137c26e84db0bb624f42d480cf005a00bc48d40cf82ae04e40198121023a05bc0b988a3019e2504223822d0146164c14484ab0b4e043c4ce86f2805f05bc49c8173114600bc06c89370bde162a06cc17302de228c2a3854b005600bc765893681af05cc0b780330272048408e88a3019e250428480a30b2612ac34d81570b4e058c3c140cf82de00cc09c8121023a1424051859309561a6c0ab85a70a7205b40b18313024e035c48d80cf0a5e1cfc3c5814b0eee1f940ac892101b224e42e0815301d6176a0acc12702de169c190831b0b86176c3918f1b125903660b9816f1146151c2a5822500e603641f2802b005e0ccc49b85910769054e09385a702de17142e089250cf2176a067c0330272048408e816f01ae246c0b988a3088a24dc2c880ce81af055c09c8033023a049c0b9816f114614240518593051212ac34d853902da058c18980d7088224e42e085db02a603ae31f864301d5054e08e816f02e6228c0b185930a12049c06b8441127217042ed85c5124a00b42d386790fc21bc4087412782de137c26e85db0b8224e206bc02d04520564297814b01ad048609c80330b26055c2a3817302da05bc2a088ab1206048406981a102ee11042238979130617142e085950cd201bc57c80ed080611ec4be412182da04844af81731156028c019813902ae14e418981270882111c4bc89830cfa194c2e08640824f164c0b68173115600b4114816f12061384255869b0b4e14e40b1831b0a820c4c32387e70f7214bc26186ad0bb616a432e81231306033c76785690cf9048e2bd871e824305b40b988ab0272055c0b7854b064a048431982250b2a17144bc84410342049c2f34121806605b40b7890309c205cc45580a30272164c14484ab0d36055c2d381630242034c283812312ee054c0bb81a10882111c21d8979130625ec2e285c114f216542ed8969057e19e41748a7e834304e4019816d02de034c0bb850712061384051859309561a6c0ab85a702c60c6c2a0878b0fca1ab42ed85a90bde19b20bbc31b0a8218fc2d4898682a705b40b988ab02c615dc2c88152824700bc22286470a5d0486019816d02de240c27081731156028c09c859309561a6c0ab85a702c6) (ReplayFast.packedGroup 6 0xee51c81cb032200ec0c742f385e619f2297cb9b040214ba3e7ca9b0436083a340c26d0d011f262d08d388f8f07c40f347b984aa358a3dbc7310e862562346c1410d191ed60dd80d88f5f08043968ba48e572b8439582bc8f5b09543e547ab84b211cc2d8c3d90b611e96239811e8f4311cc749479199b6156c669478b837e03623c1c5a31b291e066fb855b1be11de6213841f06551d9e38880d88ecb1d543b887910675164e2c9833e8c2b06ec30a4751860e05e23a7c06118e11cfe0308c188e7b07c410989c48e5f0cb475a45cd8eaa1732396c1eb0e570a7c4ea448b89160e6c1bb4199884606645be44198ef21062343c62b0d0e1882307cd0d0ac234ba1e4c069082a183c1e44725852218f2391c7770e7d186e30d855d0ac2388238fc2530c051c5e704855d1b811bd637a85630ab635ca0b3ccf50abe349a087cd6b0abe3822079c16702d203ca017c02f0e56043a383cda50ab6367a381c0670d6d1bd66bb855f1c411bce704855b1c1d1bc61978a9e8ddf0f742d8c5b11d251bb63a78ba48dc735dc2b08d548dc311cc75a464184ca190236ec473098501f64e6807c8d87156c63e464384a20cbc321463f8c7e185a357c7150d5b3a1406c46a980c207d437c46a59a4e156c697468d87ba07d403e46438d6e190a345c06104b2295a344c06100051a160fa8efc8d031c7439c88108bd308ec2f4467b9d0e0922334c0610d6d02b636b80ac8cbb1ce4124465989a60f4a31fc37f1d861d5431f465395920362328c1e10315193e12a82488b9b094c32142df88e6096416f429b84a61732063c29b0f82031a325c0650d71191e1bf828881230f540488a0c8c871c4439c892e8c830dfc3b087570c7f283407d8a12846b094411a45d9932e134c1ea85d88c670cbc35446318d6e185a30ec1bb02f5186e6e8855b1b9118662d08dda8c2f06ec388871d0c2b05e41838a4c8c271ce438889608c231cec0db87d10491183e1978abc84e309c40da460d821a03d2305ca9b0aa6086c3ad81df15f60132301c7130e7624ba300caa5168917766ba85a11af9176e10d81ea85371c4c14d45d987a6104455345cd8f2e0ad451845c984a21f2a2e3c8db01e90e961d289fe8b8b06fc1c6c6b70719170e1c08b088b830e0450645bf8a6214f421445b19c7e0cfa2d7c5a11be916b61ea8a288b2b3acc08f459394661d422c7c093012e13fc779458d8a2a2a4a2c5c1bb03722ef206ac0d50656106c1e745878126234c04d452f82de05cc049452d895a11ea295c5ff0a531d0c518440d859a1032293c6710cb114860be85bd0e8e1c32283c37f07d70cb456c4235848e1ed439981f11c8628440f5409984c208d404c42dd8ec20d8a151c7610eae239c3cd40f987020a2206ac3eb05450286210848f0d7d026606a809901f2028416e44db8aaa154c28343fd85923bca050c3330ab62b8472782bd041200a4003800907fa02842a18533085e29da1fec53d1cc229da050c55509da123c2ad80a108f60ff423485d508c7198423142dd8aaa0ccc04c80d50ace138416e40f981aa026407c855b07ee26044cb84c709b502862aa8553000e02841958507890a399423340a181422c1a26dc209057a2b8426d8463859616a216ec49509d903e606a80990666159c65280f904a20ccc196879b11861c4c1ea80d902fa06dc23142418462078a106c1bf0f41037e1e98a5f14b9026606a83330aaa0b746528025013211ac23384ed0a2212e4082810904ea058409982bc813309442ad83330aaa122404c8cd10616141a04cc50d08f61d3427d84f90132179c4f54099841a02642ea80df04811446298853308f5143629e854308f514263ab833c8a0f0ccc1d78a1906fe0e1c5dc450580361f72276c46709da11aa16ecca504a2336466f82e105ba03e4664446383e200a42a981b109c2155424a815906022adc23180990a0708cc07344638a7e118c27d847a89db13bc23d44e1890a0e640a944df82f61e9438744dd89e610ca26dc3f71c9e1752261ce851cce1d0c0bd833d0afe17f2254c7ed0bfd1286388873906df05ec0db8a75048d0a6e39d896081ab035411ac47319bd035614d8ca5194e332466f836f0b4633641048ae112ce156c1108cd1046a08c41198253037626cc06a88b286df337c196836f0ab633440dd848d8f3611163898a1a86df0b8466c429b994a0a6c222836f01f333642d08ce309a603e2222cca705360cb42a98b0d19be1544461879b0eaa0f54389833d07a20f3c1bd84c7099a106c195848506ee00745e084418372286a14dc4410536338c2d0836519b10a6e2aa829b09a60f4c52f8521086111061968cbf0aa21d5419e838106162f0221dc38106790fd6013839907cb12341bb438d8e2205ea1b7c55b155e106c4c083f7057a0824570832712ce08842ea8e950632035a07cc20519be15541e883d50d020cfc3358757053e03e21b2c3f7155e260428a84310a7a113c589435d89de13dc1e8432980d2000a186caa506790c2e0048ea6861306e44dc819b060f07c4326430589a6265c47483d2860713bc1954301803a0e741bb42eb848e06e44fb873085d3009c1bb42e584262b82171c1bb14350b862d183d711850b7e16e82df067e1d5c3a987130e9216bc0be42df8b6216b40be82bf857e17fa16ec32d0f2e1e6c46187490e2617fc2dc817c8587)) (q (ReplayFast.packedGroup 6 0x2740428341068e04fc1bd831307a204e415889f508fa0d8c3ae83251cea064c5c5413982da05bc09b409d82da05bc18d8313013a1db426081390e96151c08c854b010a0ecc1a3813f0aba0c840b6831b062605c437b878d04f20d5c08383d508fa118443682b109a615642c4825f0d06064412d486d89aa24fa37bc5470232152c04283b302da05c437b476d8a8e04642a5808507660d1c0b68171143a1bde012810508c21a8a33ec47d06930cbc16e4347864205cc0b6831302e2007c0828103092e2b0413c413f810a0dec197817302da05bc09f834706822c440c987390d6e023c04a813710d9064e12a816d02e223dc1248267053e2484083413f865e0c840b6831302e21d2c09c80030ec20d8c23e8937020d04e60b6816f06360c4c047809d805a04dc23485ef05610216197816d02e204fc1a4878d013a19f408381031226007c042802d053e064c09c8325163a2cc45c5806512750c9623e828482732bf457f8b05162201a449d408588fa152c2a084c1011e11740a2808506a204e41ea825b078e1a0c2d18b0a84b70c9419081d90636096c0b7817116922cc4565892b03722392341c4150f0e1db41e1467d813a04fc1a48119064205b4189817104f2125c2f68105003e006429c854b08561a0a04ec13f06921e340b68171013a125c2f6810708d6041400c867c8d6b0fbc253467d84ce19f42b2892d12821ce233ec31b0642097c04782670bda0cbc19288b703c206440bbc6b51259027609f83490f1a0c840b6831b0a820c4c0b88279020e040c489801f02ee00b455d809d056215942f7867f0cf905de22e8ed906a20f2c37b409d82de05cc04e8539063615041928313005a2aec15882110bde07ac0bb8a228f1b0c840b6831302e2001446488eb02050d2608c816d06360c4c0b8802512060414003826708fa004c008878d125a1ce44a0802d05620f442f7834908d12506197808f0d6d24b6123824b053e00b4269825106420c6c192831316820a9458b478d865e1e3443680030d6e1d8439c8247116a09443c38b308d4715b44ca413f82da05bc09b84d50326023c09a829f0d4604641908173062605c409f80051192040c23e849704f22b04496893f924e25d2496c32f16222c5457f8b050b4a3a0a09fc16d02de04dc26a808f0982045c08c8e5f000e009400c893f0aba0c941898221161a24b4493813f149d24fe0b6816f026e13541908007004a006408c85390a96397c215831302e20d5422f845d020e09e4341c8b70ded064e190817302de0c6c2a585410026159409286830326102a38cc0af0e32066a49ec1b9071924ee35a8e7e8def24ec19283130ded24ee569838317291bde11086f7161924e601e8248926f09e401281049267004c00342dd80060b72498c3d90dc124b6565892d16d924be2f58ab0925709545c548ad925622b45aa492d9706151c29c854b06b20e0c21583b30ded0976316825c925722b45ae83831585249e5bd8925882a2e1a02ac01900a9248e20a8a0c9243117401646c9853e1b22370c32d0dc1247e35b86f90e3a090c0cf48b584a22bfa33ec3d30a72152c18985590cca19f42b784308def05cc0b686f6915b3a64566838116e51bde4b586f7116a02ac45646f782e605b437b478d8a7205cc0b6854b004210a406147538eae1d4c3aa873b0e92154412486490bfd047e08f878d12b1246e5c7863a923312e4083479f8e921e7a48bc4b30972119a362c55f0d890bde17b8108922b0b442d449138032040a2e8c449080e102427e85d09223158c0c7490f8aca063a043c455010e13fc205490d8402079a167c2cf029d242e277851706551ac60dc86b102f524260c180ff0a460bec54649079afa33cc2628d68920b2b7c2184903804a040a480c013175123c61ae88f091ff11342f246cb844208bc0f641ad804206b201cc6cb03723a8401c48fb897618da360c5d30b9e0b5436048f38aae0f44234846b09ee23c625680de91d30e0c1b048e789de12b4289832a91c70d541ab8b3308d1238628a832a91bf0d541a984ad16b50266035809891bb0cbc35b432986620ca2140c0270501072600d81c8891715bc24543f58ad60fd2180c56b0601236e2d18a0e91b31efc54c43998732152246bc4c1027909c650589ed023d087e2b8802104362a6c138821e8a5f003c29748d380ca3322305c0210c15231607d833a8077157c01d47cf80521f3a0e6c0210ada073245ec55f0ab1087e0ef821b043e2bca0d3c423034d0666011819891733b0c04841cd9536086c02681df03d60ab40e68aec84ef12b4312421f84ee087c0da4689865a1a2201dc56d0075149e2d085268a13099428448b38ada073c0ef48af8b4a34e2455c5a51c71229e10382a703d9228e227823d01cd08d613682348e5b1cb40f648a185961742446c32d0cd121fe0dd875085730ae474447518ea23a2414f81ed03de07c410981791d8229223a8c7330e62390c7428751149120be12a85b08cbf197c2eb481187b231223f7ce0d0b4a38c23f6c05f18651fae6908067193d064e12f82030325171e2e3817a8c2b1af438986148fd309440ef875b036e099c26f477f8efe067a3f3cab70a4a14cc21741c9953a07223f2c06100ca307a3f0c5a11c2d1f7e10081928fb71af415c47d18556079a0e4cb591566072403a81b3032208bc17a8e8b04c5) (ReplayFast.packedGroup 6 0x2b602f80cd015a1aaa029c061065e014a4b5c15108fa042a4b4c00512c715bc249846b08ce1df61bc8ab70a2a13bc732832a8d7717b424984ec89031aec3be8480896f1454224832a84ef12dc13b496184a20dba3dbc2550f6e29123d4c37f1245140e26a83f107ce0fb423b832b026e04f629189d8826f04f409b82c90f5102ee05d8502898b169426283c6929325240cd48ed8ae623b211ec23d01c1257e1368a0a8f3f18b4521879f0b051cf620b873d0db5255e0de8a0b12ae160a4adc95b06fe28f24adc95b1a25255e133862b8c56254a1c3c38704b925564e5858284bb09b412e49538aaa154c24b862484b711f4535833c8277119c260825a81fb03f409e408b950a135c20b82af011604ea4a7c1ed03d60aac153894e92a3168c1eb86f0918b3b0c3aa88c51419252e2aa84d5129611aa4a2c4951289253e10a82628a5314a42fe4303860611aa4a6c497092a37a24a5c55509aa1e342344949815200da4a2c55508d6009c181494389a611a2215c515000a1b1c1a88357089615542158467098e10fa22cc23308b1250600e8701072a28b2072c23301c924fe28a842e926f0ac417781ea8b3b1d8c2ce48e584a22392496c1b90ea124ae23c8465124e0d9c1e885be924f0d3c492c55508d119f6176867c92430b2c131491180c63ad2487c2c70b230ab41314457847e164422b46bf875a109c35f476385aa2d2a35ac51902c105ae08a832b051e146c08540d182d61d8c06844bf89ee1144195423988aa08e214ec4bf053a18e22a2c9e30ac22aec2a286b4921711dc195475d9d5a1d744b7490582ba056c05f890383de2cd415848f78ef2297c24a802708461084232835d0ded23d6225832a91e736740df8d468777056c08142c38662299c72582c307762832478c44d065523ae19886b891cf05f4792833c85ef0bdc0b048e584aa33d2471c57302b22adc28a832a91c3145427784770daa0cac2a289a891bf155c2334347820a042c25c83469193007c0ad810486d3007c1b448bd804e2c6a45ac56b004e1a4c723849505020fd428a858d156e132c19548ad84da3a42436c25104aa2f722c6c4670b1a11aa406c5ef1d9d16262ae835307f616223d8c37f067100b6233802d11c51e9e01688de8f1b00b447840df805a037a3bcc02d11e51db6016890a8ebb00b447346f7805a24121ccc02d073100ee016803a8dab00b43bc4305805a0c1206ac02d01a90476016811c8d8b00b45b841a1805a068210ec02d04391abe0168b32835f00b40d74687805a2702341c02d15e519f60168aec8cab00b45c24627805a2d9213ec02d04f917e60168b7e8b9700b436a422d805a08b2107c02d041d164e01687a680bb00b402e4281805a0a022c4c02d0b950ec601683b08a9b00b42a64549805a152221fc02d087d151601685448a6f00b429b432b805a0caa131c02d04c50c0e016855306f2145455b846709b60c0a2a5c5530b4219c43cb87490fae17e4343865484e712dc0a5863d04e604222a3c3e7079d15061f78561000a278c31383528a7300b41f78561069e0e4c1c8838f04ae2aec19584f30b9e175c11d845685cf1a5c17388f48473022411c420b841608fc48743ab805a15bc2778493156e23841bc436982b6271c1afc105068f0a3c08a4325805a00341ca849506e60ddc2a9855706420d54723874d089211dc4704323882a3c1a190c55306d20d4a18dc56513f50c4e2498a68860f15841aa42f980161b1216ec5a10aa1096e23685928327084c02a417782821fca0b9c0ed101905c60f8831482df080c488416d8ad604fe2ae83c482731abc52641358662018c35b41198b461fba04ec1b902f5023e2088322810b02bc183807680ab0cbc728819a80a73aa437d8e6880670944749402d805a04645bd402d8642152c2a38085023200cc1d5805300aa027401288ad005a023c197816d062605c409a847d020e099c13c874b08da1adc001871d0eae0cf45a18b5d14162b0a09ac54b0a8e021408c80330756014c02a88ad005a023c1a4409d8a96151c042811900660eac0298055115a00b4047809c80ab05cc0b88054813b05b40b8867d0209014e0b9816d0f1a2b040b68171000a040c133802d119211f404281190066023c197805309aa027445682dc813b0cbc0c9405382da05c4002810304ce00b4464847d0066023c042811900a61ec400581b7127e04fa029c32f115a394c04e8b0c8067021401680530f1a05b40b880050206232424b84610272099c2b6808f0a7205b40b7831b0a82237439c824b053e04d426c803305f104e6133808f065e135409c800f02ed04e626a8267011e0cbc09c8193801605da09cc015020315b445e4053800e014c016808502da05c400f8101020e11f409c801f005a064c012831b062613541588a1c8273023c09c4101804a02142a383210626040413c85ed09d9064e0c98053864205cc0b6831302e200644898053020a073c4754193800e150401684d70a72134c04281931dce11f4047801f02730d244ba8ad3124a0e04580402d86260c6c0168139056217bc2348193810a151c2a0847a810b0c840b6831302e2021400c8913001a041424b84a504f1064612884de827f2bfc45a84de813b249c1af4085810a04642a3832102da152c18981710766027409f845d08be041c0828025116e09e209fc02d0636))))) (q (q (q (ReplayFast.packedGroup 6 0x268a0e2c1c5038e098a34dc4b902111a6634e86990d362a8a352c4ad12311a7e4a285588cf3168c63842d7829a0b5c10385d48c9304643f087ee86bb0d7425a832a8c37019460945cd80d2019c60841d1801607ec0e844ef805213ba274c5a50f3512964fd88d112b90f8e2aa8ec30eaa096c1b142bb85760f8c640446f86621c0a1f1c56118ad0aee15d8c88870b019c20a8360857711bc640855b18f6094c15d89930dba1cc215dc267094a32042ad8c7b08de0aec0dd8553036e06fc1c2894518850e160d988ed00362eba15dc4731902156c63d846f0b9a0e14129817b0e1e39d473f87490e221d54196833f0bfa17fc15d89df0c9213a433c87e30eee0f8c1de86b68b9b094c587817a894b32042ad8c7b130e1734237cc810aa615545588c3e86fb154c250433980161292181c493060504ae237837d0679014e09586c300a60c2c4f240538c3601e43c889450f02014c3798067082a0e044d4412b80a61bcc30d83d90672009c02986f30c360f6403c879100ce0cb42aa855302561e04144872f00060dec236877306ea104453d83c28257014c379861b07b204aa19cc12b0f010a8e2d28e268257014c37980790f22186c042c0670aaa0a14536872e80f3014c37986f50c360cb403c89e511aa1b0c03180850e72094449486f8810b014c37988d50d86018c042407980f2279a042ce810c3501e619c861b0702014c379832d0545014e4a589e70d4a27c44f4869f0ec2186c1968555010a1e4446a80170d86050435986a70dfa1b4403c841102ca11f40958053098211aa095c60b0e0e27a437a861b065a0a7c0f781ed042607c448f407987a60f3c26083d5025601e40a88934810b1a944fc861b0d3e1d844f889e9065a1a9c35586d10dae390c524816508fa006418586c3028202144f9819f0162099c75c4a498c360cb44f486a70da21acc37e89f108220f4c1e784c107aa292418586c29493050409580a700f127e630d832d13d21bd44f887070d4e3a143598e750036154c4b049f3842602940f7829f009527c64f289e90d3e1d5c3b0861b13ce15541c080f9067a023e1ea846d079e023c23343098e221c7418449e98d3e1d5c3b0861b0aa6252c352806500c21e44361819911aa1e044f28381067603ec2e049e7928a1e024f2cc050ab6302234fc6f50e261a7c0f8825102f91a7e37a81ed053e1a7a361c6c319050ce635e87130dea182c184870681233b0c3aa8091067124863ab88da8beb00441fd83508be7068c1b880230ad600741c481e0893b12cc4dc448185de248222dc01f01910226044845a86b7142c1ad849d09011096212832a857309b415c43e587220f922f8c5f10be627c42fb89f88be717d42f989f28be327a44f385f113c9234e03488d2948b10041a84a3d84da1ef412981f103d6084c0f6829f115928d65308bc906e919ee128867b01b128ce1f980de945b017c359469f84a21a7a371c6e30ac63742514c70901b1289e03488ea81cf0ff429e80e68fb709b474f87db0f35288613681bb1d1a264a50ec26d05d5286619885a30f35285e17880c0942713f43354a0f863e0c5c1088a0b926e07b2502c4c7065513d612989fa826313d409846bf8a2a12fc27883cb1dcd1a4625f83410d22008c35f44ef89de399447147b186fe1ec4536836293f706fc0bd46bf8a6a1afa1b0c32f06c123ce0ba88f2898b01a4262496f801e25ba2cac32d0b29127e24f878e91c700a44714977803225da4a1c5ef128525a62b08e62864b0074192420b8026082a08cc3b70231072600581c88cfb0a3433e48d98bda25a225bc4f1096d12fe25a84be88c713cc231448b803a122a18ec71111b1085610a831c93ef0684003449f8026159424f8e5d0bad27b600e87cc887b004c21e812493d70bc415849e184a232924eac23316e9273e0f181dd051a2a324e6c4151c19272e12a89ca81a3128c068402f84da00ba4e5c2511af127066638caf07b230723dcc2510f710bce2a689f482671464178813302c105a628e82f2825305a42858128937714ec2a18406847708ec2f349b989e2144c19549b793462fbc0dd8bde936b15bc2498370895312a4124497f92fe1956268832a8bf3164c1f383ed0caa17e41e949b3804e2ada4d4c32d06c123a60048e6c9173134c1e646f78bda11aa2a0c1990a82151c55d825713c614e427786f68f0b0cb41bf86f111721542271c00f019e1e145d541d183a2062a13ec563057a09f4570443d82de115c5d041b1805215cc0d843df865e23a219ac4e3087a0cd41ef49a397ae35440de8d4093430cbc1968d4c91e726844798be6934306e40dd8c02933f29940c645fb84a628c43a185fa878f018c1e3444584b225640dd84450f81267674985ff0dd61f024cdc06311d5162600885889323107c011838f06e526361f3832a930f0dfc584498591f618dc23b835492f3001428a8519019112664d884990ade17b44b4874b128a391c470897893070cbc2a845478836151a181c555060525fe235846905a7123c04bc4790655025604a82d3012d25f61bf825b131525ee20e83ce92f3009c7328525156e1a4c45a8e47034e028426386f692ef12240898108829f3c144db82c9029d25ce0db890092e3007c74e40bb889e02ea497c571125d25be10081eb000e105c102858f016608cc2c380e70a7a3bca4b6c06711b9) (q (ReplayFast.packedGroup 6 0x27f422184690aae15541ba80050f4d09060eb801106aa155423484851371075e06f81d700220d542aa84690fa6121c4dc41d781a2102c3a685ed0fa5037e0ec83d30de612c424e84d507e20fb406f8367028a0f540d285f701a205240eb832f048207ac5c485791aba31840fa8dec8483214c40580ed1039037e06f81a501a212c42cf85e5147e07aa0edc54f1062224c078852083b307641f684950b7d05ce12c882102e621c20ecc51b09120caa0ebc32f0a9e07c42f485791be637b46f88d5d0ce220fa0d2c05103ae069428d81d9091213aa0ecc1d7034a146c0ec824100a2076c257843f0de624aa120c4ad012d076e0eb8125069e27fc2ae81dd03ae07640d2851b00a20d9c305843083b3069402881d70bee03442258449024a076c493834f0bea27fc26a855d141e09040ec41db834a1124028845d07a106962fb80d100a2075c24784af095a0f4c0d288b10aba13540a283cf0696001c50781d90462068c0ed41d98d0607ac59a83110421069602881d7091e150c25784ad07a6118426a81450bee034440c875d001a15640ec81dd034a283c515868283b3075c24784ad00a2150c25783d31032118426a875d001a05142fb80d10d46283c0ec831104621a0a247c1d700a2123c1f386dc896738046fa86711bf9123e1e78050883316cc42a4367890a123c27582cf091e1214275841b06ce0b4c3798926859f151c37983cc859b0a9433d41d7892a08ca091c9db13ba0f3a077c32f1b6901460aa8489024617dc0688331065e125400f8deb1bc6014422e84791bce10cc3388e9d18be053c68881490ec50146091801f03ae14f474e8331065e034424a8de30bee37ac0288de7086619c440a889301da03bc41882cf10ed075e19781d7066212545fa85f71bd62534248812301a215fc1958e5f0026379c198832f1bc606dc62f8d5b113e1c3c3a4870d0e8e1c2c36681f50a9e19c412c85bd14860f546f0855d069e0dec01b8419046e084416a82cc883301bc280885683af1ecc091405189660a640aa8051022a125c24a84910af9014614c84b3022a125c198832f02aa125462f81d700a226b43e94123824605521b6c331065e1062091c495092e06dc198832f1bd221ec09189ad1bc208f46f387d31c9218b41bd80511122204c077879e847b0cc419780d11bc617dc1498dea824721ec198832f06da317c65c80d11bc617dc6f58bf5047a03340918807052719c46f34123900a17dc06881230fe603c407687fb0fe20a4c540487b86620cbc1b68c5f197203446f185f71bd6125c23c8de7086619c40eb8bf5047a21d6066880683af0cc419780d11bc617dc6f58de70ce211e421985890fa615740eb458986620cbc6f38de9074e23ec2c441d7801a0cc419780d11bc617dc6f58de70ce2153c3e9835303ae0f546ad81f5107f096429042cd859a21da413c5ed00591d8e0a0883086db125c1b6457f865619943b1855d07650db62bf836d02aa125424884890afb0cbc1988de901a2378c2fb8deb1bce19c4413832b08f21d8c2be89ad11f613cc2c4c5891bc1209e1fd83a1044e1f4a2bec479124a19921b6c331065a0cbc5fa8bed090a123c1b687630afa0cac1fd81248afb123c2be81dd00523a723b1c01108f229122bfc57f092a1d8a1b6c36d1d391d8e01585f701a20cc41978deb1bc637a46f087d3095e0ecc29e8e491bce10cc3b147d3865e0cc46f08de901a2378c1968daf0bee37ac7248de70ce218b444e84dd086613e427e89268ec719c42c4c62d113915fe198832d065e15fc6d780110aba19943b184910b111d8e196832f066236bc0e1839f0cd71244195466588f21f4a2bfc48f02aa15f61c985888af315e444c88850afa21222bcc57f107e15e4423457f8afe15ec44143b1899205a427c83b082d319ac0b486648be30e3c1aa834f000a17c22fbc4950ec517c622489c88a270cc42f885130bee18b47088d6d03ea31d22fbce051ace07d46364513912221d42fb889c81bf0cac28980de90330d5c357835490030cbc1988d1118be05240a088188fff13ac23c88b911ea0d4a3b1c30511a11c8e3b1867e89d70fb44c644a3879e0f4420d86f2866b15ac76742d78ad620320aac331065a36fa068c49501a101ce61e8c6d188a31d42228c7280df01cc037807110a101ce4138073103903462d38331065a0cbc468892116a62d5c4d4853d086a28541f48d0512f632a41e783d1132e112c226844f08c211746dc8b13189e0b5c15287fd1cd6034440087f5100a1ffc3f984eb02aa128c391833481a30cbc1968b57019a0504413882b103220940aa80d08ffb21ec3fe8071104526a646884890de628cc468848913471bcc1e8492189120fbc49086f3079a146c49ac92b065524861f78561123e11743c6491f81460d3a48cc89501de03b443c82cf106523b61978de491d70fe41d0800d094d234619783311bc91fbe0a0881e84670cbc1968db48087397c46580c30466010a3c7c2030f1d14ae239852a8fc717bc195854d092211aa3f0c01313ed1e4672384950aae3bfa3c0c5a311d51dde3b989208277124c09d89be8e5f15cc23384ef08d51c1e2b889bf092613bc233470389aa1de234ec9b713461a740df8d82876b14cc28983b506e11bd61e986f3899a281236ec9b907a50fce1f983e9065501f603e833a8d8711cc461469d8372) (ReplayFast.packedGroup 6 0x144e189a51cca0694452844d05a5021e2b2852e81071594143403181de00c40948083014e03bc0188129014a030c0438477015225fc2ab82e8815303bc224802706e5021e0538467010e0c1c2ab861e814f030c22883410722195423240878186119423384d10aae15542f8832b066e23ba041c49501dd00c60528331065e076c6f380a506620cbc0ed80310252020c1a08d11014e37ac152825504921ce439a86ff0faa021c2608464810f04a40528331065e3aa4293808718bd029e0948083068200c42f78466810700c419880a5065e076c6888de70106119423680a713ea37aa053c25502520294198832f054a092439c86e91d2612a462f8671010f100c6f14083825200c405481db014a037c28c84cf014a0cbc1988deb01061b1c2788de71a2232e45b78b6b025202ac2018de309ba19c44438897111e20ec21b80a706b6201c0a18087106102ae0528331065e34440418cb918be052440081411052029c05587f301ca207a06fc4f1024e3b9a054c1db06620294197812907f6317c22a84490a6a14f46888083197205240a088290fe6029c054880105f6207a018c0a506620cbc0ed812901a2069407180df0a7a11540188bf50032274a071c0a5065e076c19885f71bd603446f18083197204a422884af03ae0e9c5fa8de70ce219ac20084fd18be038c43a42338af2381a0edc0a50106076c094422d9c0e2ff4709825d1b29076e24a802703b61a4c1b985570682119a0edc4950892076c1a086bf08c905ce25e817283b7009c1bb8557127e391a094c331065a02946df4083814a020c0aa40ed803e0d1a041c331014a0cbc6f280ed01061124011839301be2692093c4f7121503be05288d081db020c22481d7014a0cc419780ed09ee11dc36a8de481db112423284670a2a12dc2ab842900460f92041c12701de007c04189c3064a03b41bc8ecd11bd020e0ed80ef024e04a419880a5065e379c5b78b6b0186020c21a83f907f611546f18c5f03523444773846d0292050412a8829105a20944ce867706b506a600f81a8818713c427b84648107007c19584771dce232c0ad80830185076e052801f0a62057c061808308b504a600f850e824f03bc00f81270a1e037a093c01f092a03bc0d280d1014a0cc4197853d08a211544e9803117e903be0528331065a0cbc6d7849506620cb4052832f1b5e008c07683790aae11443a68467080e12d446a869080630cbc19885f71bd606946f18de7086619c440388870062212a041c4550166001c0418407001a2a0a076c02306e50296077823303b619644ec80ed065a0cbc093812903de2cd40f582b101122e4417680a510c22194434883710b61fe430480a7196a26c465440a583b608cc07680ef024e04a419689d90cb207bc59a82b105da07ac044832f045a200c41c80a51d6e32a2116c0ed01de049c094832d03d6022465880ab01521fd2094c12701de08cc0f7813307a5031600f80c4824f03bc119845b01de08cc32c89d902ba240a077c0ed065a03bc11981db01da0cb4093854308a2114c1b88373136a15ac011822d071218ec094412783b608cc1278127034e008c2ab856b06e63b34233412783b608cc19680ed024e0dc41b989b50aae15ac1c4822d064e2894094c5791b8d049e11981db02b20cb41e984cd13b20bec379849b0cb213c4127821301da12fc1cc84bb097a11641938107053e07b45c9822f024e10b434e81dd04421a643fb88471036210c4228841106a202416c844709ce029c0944107865a361c7478267020d093e11982b308a2093c196832f01da36d2159c32d065e03b40ed82331b6a00741b9424f87361bd2116c2310be503b611983e701da0f4c0f9c4770de503b607681db04660f4c266822d11be0dc2076c3ed07ce0fbc1f8823303b60f544ec865903e605241e98b8d099a1bcc24d8477049e0a7c0f680ed173a20cc1a18895097a03c40a282b310f103b619780010a9e1a5c0768831105619142728b811bf6347463583450b763962076c32f06960b9c322840d04be224c14a80ed10290b9e197834b0c8a224c0788876849f11dc32c89d9049e214c40e884f126e1034078884c849f11dc32c89d9049e0b1c158831105e20bb41088145097a041a127c24f10450ace5078ed0849f21f4078886b081a097c14a80ed101d07ce0f882330cb227641f383ef07e20cbc1e985cb03da2e3426086f3053e126c23b893705660b2420681f318c631ac61d825110ee19c463341f3865e07cc68a8d5f0282094441041f3865a0cbc2a781f303ea35946758b2d02823aa4418882b10421bec37f86710cea11d412787350fb21da412582e70cb50d16414882d0872142c1b6423d8dce03da119c23307e208f412b85230a620d141e581db026e05241978c651a2e2ce40a08433096620c221fc51108c908f611e8233868a08ca11ec1db079608f21a5cc6b028234721a2c3cb11ed0d0e48c8816847b08f42754293800a2692120c0cd03721c6211ec47708c9076e24a823307ce0fb406f843f0d5e0f4a0ecc3f1026d075e06f86af03ae0fb421f83d283af037c257849507660d041a18345104e17dc068823d171a162206fc0df09ee12b433540df87aa17dc0688331065e05140ec80df03ae3b640028011066e270c62f84ff09fa356c6f58de303ea0a4c0ed41d781be076406881d70482))) (q (q (ReplayFast.packedGroup 6 0x3ba02bc30300463244677855d0ab633a4678810719da168c03383d700ad041e0008cef0ab633c40b385550926119c23689bf09822ce42a58cf881e309442e340ef892a1192072c37f0709038e0008aa081bf121436a40a584da34fa051c5ed08d21e3437b40578bda04ea01ec6b90003000401e815480a310bc49f843e80631884392862880030004198803d11d9000601e803100a2015c24c8031007a014402b80e301460cc40008495004e030c0528637012e104429180df06561b5429b844d156e04940a985790e522fe46628d9318da09046b340df8062038c01e805100ae030c04b80a30a7a11e4730892b0f3a02fc29f826110c62164078881e812f009c24a869306e61e442ab838f0a32025c23340c3892a009c05540a9822a0a3c75e40518062069408580a5007a02a402881dd02b200a4545838f01c6042417980ab120a03fa054c03101c606940858125071e02a2052c293141101be2eb81db0ba900f6018806f1caa00c41e8803d018600c426683cf014a118c0f640c380620f4423181ee807b03bc018806f01be028c0618495007a21741e884a3041e04cc25c8106818700c41e7806f0842030c077803107a2029422f85d5066a29e2061c06f018623fc0bb80e508420296018806f0f260bec117841b01de128c052835d02a6088456886a482ef01bc01880df065a373a077c031079e00c407784cd00de106c37987931caa05dc0eb41fd863208820ebc48503ad041e051810683af237c1744177890a0dac0a6c4bd01d70bdc0824071889a278a037c22d014600c419783cf07a201bc03885930ac2035c22686f303e60d3c1d182610f7229e442c407180de00c41e884c70f260f3c051832d065e05dc2318b791342075c2ea85cf03e2081c0fe820903ca156c627814d10be207c6d88071138a1fe46bf860b01d5075e01883d102ee118c03783cf03ae175c0f581db8ab629e20ebc03102ee1e4c196832f1a0a01bc1e884c70146081c10481e5189e05343f7417780621e4c196832f1a0a08b46dc806f07a2131c1e781ef03da0af45cc8207189e053415287fc80df00c41e883cf00de113437988ff03d617a40ed855d074607cc1a7406f845a167401883d1098e1e4c1e7832f03ae07ac0f6823b07fa026c5cc80e51a2a318c037817681cb00c407282370b6a16e44444237806208da11dc031065a0cbc6dc8db31b6e19c40728237911616dc44d409b8022026a0ebc22d00621e4c19781f103b6164c0eb8d5f1bee37ec68a82591dfa1c3c73a8233854a09220ebc03107a2131c19782610f72075a0edc22d0b3a00c43c980a3065a0cbc6dc8d051b6636dc338886703ca0a9444040d78ac225a455d80d70ba5075e2d3803110de21cc2d9872310ed05ce20e842481cb00c442b841910a1035e16a80d680af038c006870112820e5400e80570642155422780e506a1037e07180de82bf15ac19341498922007c0af8346825307cc1e840a5890a128a051c331065a028c0528dbe81a314d41da40a58146084c018832d065e36d407784d309aa39540f78b3502660cb41978db505620bb475e40a383b6075c052821300620cbc5fb812901a203bc05181f281a30cbc5fb812900621e746b0820b1bfa08cc068856108ca1e4c48f8ead04c21bcc0a4817284670cbc018820b0f3a35841168dfd096610cc129887703de07ac59a8ed10f260c3c1584129865e08b40188129124e0d3c1a884c709aa15840088d17029210cc259876318c904a61978031024a3584116846d08ee11e41198011069a319409489e304ae23c43604129865e37f412c8df5096604a2119c32f1bfa00c40928d6104b211b42538353096615742ff8def0f821c4c4fd422d8062265a0edc1d7014a00c4197800d045a37f40ed812513fe129c6b0846d1436096438787490bfe0c1425941db8062076c1d08031134508b6018800d03ae08b42a9835306ae12d41d089a2845b06dc018822703ae0294109832f155237bc6c781bb0b263582105c4c712560f320edc4770749075e05288d08287080c24f4129857e1a12085c7010aa626ba077c03107a1030e01883ce814b25140778395071e00c40718495014a02a63ce8479028502960188213014a03bc1c78395092a04a407180c30216273c0ee8319046e0564054892b08ca050e093832a815315cc014803101c6037c052833111c6153427780d70cca02a42ea82610a26384a085c0310426029407784950252038c06f83310216381a094c38f01c623ec31e856f11b217b414883570c521db437b410b836200c41bd838f072a125407180df0662042c23c832b025215bc2f686210a2e1bda094c46d1ad2384c70a84451b29049e01383470a4614643c8410b836200c405280e301be0cc41ab88d9045a3852077c03101c6037c06180a5066204944a2870106a6236431b823300a301440a981dc81cb11e416982f312fe16341b840e388ee0e441a78351000a136a06fc547059e1bcc21089348187029401880c306ce151c2f0823b0bce158429c85d706322ce423c85a88187029424a80270662381c0188e130186154c2ab85730ade1c042338d951c2a2ff42368477037a18b431b8445109235a422b812481870cc47098e07146a28ec4d7823f04162ff46b481bf14ca094c41e40ab86be042a054c8d906060d5a052c0310aba0e4c2b5834f06a6) (ReplayFast.packedGroup 6 0x30ca077cd1f115e34f412982e705d63a1473a802506dd027661982e3179d022600b80570f9e138424a869306420c0407f80c2810b125434988bd136624fc1bd80ee80af203402b80171a3e02146848d050b46260c0e6846f1929021640680171a3e07341e2834101120f5c68b80851939022668a8c9b00b325b44c1403185b20b543aa877100b200c446d40599a2a25b464d405799e6005c68f8d0b101a07341e28029068234d46968c9d04a60f5c033876506f900c6033819c802f340404e8057002e00c42f6874b092e11e423b846b05c21362018c0170062027402b8d1f00b2061c2f682b3011206ec2f682b30e96125c00c83410ab209cc17d89528113348c2d18088830f17b41598ceb19e2168c1508e4b19e2003472b8c91030e281c3c3405980ae005c018809d1a3e17b41598cf30ab2349468b80590683168c696405985420b9c72187451d0a01641c189568063027402b80170062124c2f689bf08ce11dc1708a928063015c00b85ed013a124c4df846708ee1df401880230d1e198c36581ee85f7099c11d42e391aa3272170c517006106960f8835282cf0c0c32e409d80ae059c00b40579a16027468f8057034a0cdc00b82e101a217b468b83d705aa0b644a887550ee230bc5a2832306822f2a170c5ed1a3e0cdc69182c30d3e345204ec1a500ae005c6798d1f013a0b840edc46d0e9502762f68d1f066e0b9c7428d2f092e094c16c817b013a30c40db8bcd0012076a15dc2e705c6399c3b782fa83d3000c3bb41a5802e0e842d38057002e347c2f6855901a233cc0f485a5034907a669e8d1d03d234aa0d2c1a505aa0b641f182bb0616256a1d0c5ed1d9d034624985ed137e1634068846687330c0c38e40d18efa2a4c00e80d083f334d40fc8d16800300042744395800214aa1c8c0010c610e3e0008a2c871b00041c6438980021aa21bcc0010b8902b600080ac86ef00044884375800223e216ec00105b90dc6000893a86db00043a9436b800219a21afc00111f90d76000864a86b700043d6435380021be21a8c0010d150d2e0008abc809f0004027431d80020c721a2c0010d550d0e00086a6865f0004734432d80021aca17bc0010f350bae000879685cf000451842e380021e5216ac0010aa10a860008a6680070004001407b800201ea14ec0011401012e000804a8537000473d4293800239da135c0011d3d09760338063033b02642e640579a16015c679819d078a34941738d1683d30dfc17b41a580021c2416a419d802e17ac34f4057802e347c40680571a5a347c2d18d35027f000414d4057800220342bb85eb19d233c42d183c500ae28c42a88e670ee20bea00bcd01000209ac68f813f002e34fc67b85a5033a0a84694419d800215dc69f8d1f0b4a34ec129819d17a626b423681550f361eb413f86eb01ea00be255802e833b00040dc89d6802f33cc09f826b002e0cba044c001001a154472b846f193101665e582e317a1005e68f8017074e069200bc00104ba13a435e855d034a003411381c304da06740db859b053a18e402c805b061e0c5c00b8089056207a212ec0011a7a09b445787ac834b00040d285a5125a2f4413687ac834b2f5413688e505d5034e201866504120af406985d6827f00041358d1f19e604fc1498d29037634ec0d28d310b4612320d2c0011a7606ec2b082b304ba069215fc0011a4630bc2d18964852704fc679826b1a3e17bc15982931442000469185a3057d0a4e69382931a5d0c1e000893c84bb018c61b840304b904fe09f826a8583094c50e42b38ac21562135c2b31a3e09ac1608d3e85870dfc16186f0858316940008cf70f361c7c69d42a1837628a2135c3071a0109a61ec83228257000412985a514623a140be817b04461e5c3eb826904d604ac0e082c1054217ec302865682570004135826904a616945188e8502fa05ec11189830eaa04ac76187c30876170423f860708e2104c33985fa86430c84196434191aa326217dcceb1d9e33c417d83d706450cde2d285a31a650cbe68f832f0b4a21fc69543078566347c457832f060d0cd61c086a0866309140be829f0f8d0cbe13680010b910cb63498ebd092a148c4d9842e86431a4c4828ebc85f733c417d8c2700c6236a183cd1f04da000467c85a50f5a33d2181c0010d6d0bee6758cf119220f5c46a8b45178903be1f5846d01dd07a650881e885b30f641e38a7d1185037e01180df06ed0ace14882b31a3633dc6818d0f05b234a42f7837f0ab234ec17bc3e304a61c4430e42d9901a34c467b82df1a750ace1488d0105660b64683887f19d10b661598d1f19e60b642b383c485cf0dfc1f1861685b30f1416c82e703760dfc1f1871d14e50b9e0008d2704da094c39588f900c630ba16ccd131442346216acd1305c63462159cd1f0566203416985a3147a34ba169c0010fb50b3e00082bf84a609b43e542b38002203467885a30fb50a4e13685a3037608ea148c5ef0d3d0976104865f05790966081851f0211093e000804f0ce20f544cc85fe84831ac438782131cea24e211dc001128d08de00083dd146d076e2f681db075213b2117c5ed0abe1dd2116c0011e2e170a0eec519068d076e00c8059152a13b20ebc0010f950696129838c82ef0f8c1be41678bda22da0aac0010a51037e06f83748277080c396410b8bda1c1a083c46d0982)) (q (ReplayFast.packedGroup 6 0x3c40dc80330bde0c1401c8cab0ca609b445b8ccc807303c400e8033060a0e0401c8343076a0c1411a8099199903c6019830501e205b4034818685af11dc3f1416d9776331400c816d072103c601980f100d2089e2f782d7044e22dc65842d78bde07a41138569101a3362113c33b19c103c6019830517760064078816d8fba0ed2078c25106060cdc66685690e962034665846d063a331a00ec033060a0074078802b022e03de2f780271c8e1254267846701d60d1c56d830f0d6903c665c806903720c0c3888a1b198100760198305003a2ee45dd806901e2162c24c8751178503c65dd85ef02da0b5c5db81e9177d0076019801d001a2b5c65f401d806617bc182801d19520eac1288cb504da091c39888b51d0a1ed4656401d844e00cc07b83c7003a1f7412885ef022e391c24a84cf08ce03ac236810d0b62306c0dd80f0844f03dc03480330bde0c1465f801d05ae1f740f48cdb13821b8207bc033060a32e400e8ebb00660c142f783ab199a32ac128826d09be06ec66282d7198e0b7c665403381ee00cc032822705f706e41818766844f01941c88c0281ef00cc2f78305044e03dc03283451c861b341a587610bde10045fe8323116e36fa142cbfb05be2ffa113c033060a0a1417d816d0bde15ac16b8227069601941a28e43078638bc0f48dd8878729cc50c81b9180d0bee032819786061c440cb428580ca37940b6856b0bde1004113c493137e1aec2338543127e2a220cbcbf7088237f208dc6bd0e760ae2019c0330bde0c1411382fb01ef1054142847d08ce11b403283030e220d1436b832d1cea1b9c12880d901ee0dd4124811b032e02c217dc0650bde0cec17d83ab072237ba17dc06507223892113c06506961dcc2f782fb082a0a1423e846b09820f0c1ea82270bde11f423584cf0992119c08b801901d6245c23d42fb8bde045c45a80190fba0bec24b874b116e0ff217dc065065e1b4c19d82fb18d2203472d8df880670c14032832d0dce00643ee8033092e100619d8e14806717bc233846d006631c21fec4ed0a22245c07543fb91d611dc2a643ab803a26fc249848b0756119a1f1c66709e619fa0c3ccd1030e337a1e6c5a319b10f2e2b0834e878f01a41c88cba87330e644af41878376061a1dcc39119890ed603480650e7d0ea67228342811b397c0468f04874f39143ac43a5873615221b0c30b17b503ee07d836087130e04462409981321a521c2c4830ef61b7a1becec306110586187816086f318cc30943518612302a19dc251066f09b41ba43338606184a0cec3030e72094c0ce8e7e866314745114323837217041c08948864327540f5426198ae375c1308dce860f094c18342fb8ad237fa171c26d0f790aee032828986061a02139c47306a10986129838883f3018c61b409d85d60a2414e4031802e00c41718d1f002e09cc67982bb0062027417d81f90aa634dc68582511a6a09843168321179e00344c28e571a3e060c64e8415143d0c8627a81bf0706255217dc1f91a2d0b8e2b88d00813b07e468b809d05c303bc1df83bd154d07e62b98d0080630aec68f801719e60b842b781f90376342c06c83910e2211bc031803083f3076c0fc42e1857633cc0dd819104da34da15fc10d01e10aee1398d24813b0dfc2ab82d505b2141c761846d1246119c23e895d01390ad6136835a84e7005c2b682731a010ace1738251056a0baa144ce75125109ce00b85691a6e08d4679425d80c630aa018cc9d12e230ca00bc0170062042c68f88af04b909a601483e50d260c9448480c284bb0b5468f846f1939087e18182dc833b1c141a940319a3e005c0188cf3066617bc1e289950566182c10f85a30c1e348c64d825300ce0de45e6801b0339087e00b8cf3004a02120e7c0211d390676181837c830f094c1c6410b8eb6086c0ef804d0cfa07aa072c25301a30c0c250405783e201ea018cd0b0062005c02b8d1f021633cc06883590bda156410f80e481a3034468b412b86061ce2085c03100ae005c68f83a1066e042c20287e91a3e019c64e410b821617b415d408584a20212044c975140e293a018c0571a1600c468f80171c9a042c04440e584ba0394077c37f080a0d841dc828881cb182c0728c990036256c1c240319a3e005c08585ed1d9e39340e683410061015e02b8d36810b0bac17b8e750e260dba02ec4c30685015e6858d1f01de017419b8057002e33cc042812b030e254468b418785ee1c4c16a8ec31a2a0dfc4918c9b03be06dc06c412b85aa1dc43aa8d131a460f5c19d832312b6326469388d504a60afa02ecd0b1a3e005c02b80ef19e602144578d1f02560b54761875500ba345c1bf8923130e327a02ec0250436390459a805c825734ac6898b21163e0654693812b06b5039630580e4810b347c07788af002e1f3c04240ff80ce00f2077c057002e347c68585ef0ab20a44044c089004a182c0728d1706fe0e1464e40e59a4e344c64c825312da0df2044c60b19de33ac0728c9080af342c044805719e6005c69b8d1f01de0cdc07f818713061d543b88d2d07ae2d141918bcf039e077c64e418780020b54389873b12c200842378c9681ff0cdc6998d1d07ae0b543aa8771168a0c8c5ea88b3194103be68f80ef0b4a15dc0ca8d17130600043b887130e762c8c5938d3504a604ac1228331053e086c15e8c9d04d2) (ReplayFast.packedGroup 6 0x1de426684c7000a0352028c789000a236402883c70aae1c0c3bc84c7099a035624a80eb122e1bcc06a8015083609da1e3c78911b20f0c028c0011c2a01442b585731c0e21fc6ca43c3800a12540a6c9b3117a1a4c210837709aa053437943b9925a30321d8c249052339d41754261854a09820c2c2a5030907d61068be081ff09546a440f7854a0a6a054c2a504d501763958c8a8003000407b80a9092a2514534852f04fd000608a80f700c603fc0548027000e003c612805d01fe03dc03180a9004e001c0078c230236000207bc0f703e908fe00589f683eb03fc0b0803c81ff03fc07bc5ef092a009c7238a69099e03ac48b80f709d905ee110816282d7004c101843d02de3c4c11f8a6281ff03fc08ac56f0229041e0138495020e155c0fa40ff82f6017405480ff05220b3a055c945004e125400983250132155c23580ab005902661928027092a26cc349809907ca3984291816b020907d623581f508cd0eae2d185a51ba90e76101827d0ba22e821c6c33714e609344b9429184da04ea054c05d0152007465280a9071a15bc148438d80ba02a400e8d7b00ba11bc340433d87ae1312167c5a51c7505ee1db864901fd02a6054856f0ad601741c682cf067a329435e871300ba06ec0bd825314e63392167ccd51946334c15182ce871b15bc1c6839d01fe0e862d28d7c873b019c01e85a51c76288471c438d8ad60a8c07f433d85ee05862d28ce2822b17b434f40a9876e12544d98693127e10bc299852301860c9421f40998d2622f40138495064a0f9404c80eb0152058408a43138b46169471a42ff8652000211ac649007907d623684c1149e0b9c2088e6713120dca055c8e108ee025c055405d80ba0edc2b98693092a26cc217893f087e15cc11a405d80ba329a0a5c3d516f101760a5805d01ee361a02ec14b00ba019c14885531b4e14bc4988c4a820f0b543aa88bd0d260dec208833d020e293a0b1c20303d5052e03380a7007901766538d47073a0bfc1db8313006201a40fa83a100ba11bc39c8711092615bc2f78da704a6264c27a838d04ce06dc312814b1b0e058c5f3405d9b4e094c02e43a180d206746cf42ff85fe329a07bc495064a29a407b42ff9a8e07d41ce8d9d1b5217bc23787390f7e369c1298e7f13262564521829f08da19bc3338267150a0bfc75e405d8bda124c233846d00b90e7605380ff194d0e5e3688342872711dc3ff4043803e010a1bec0631261034e2aa80d2824f125409340d787de035a1bbc8f70f21076626a81d886a312d434842e98bda258a16bc5690741082e1f6820a84ff018c2e6401d82ea0072134c3d906ed00be13f802e846b125477f82e9013209a2068c25101a1089e033819c83eb07d41c9856b117907d62b583b700a1029e2d28daa80a312540288efe8133009c24a832507ca029c0618523013101464d9805082db12542b589b30d26009c4d28050813314dc265892a80f312f41b4401d806600741138079060a0b5c01882350bde09440b6826704da382c00f82bf0dce0cb40308c6d03ea3a7404c8dba82db0944329816d037201840fa42358bde37840118963046a382a16bc033044e01e400e8305006201a41a186e504a20cdc00f816d04ce389415fc4970e960424236860c82db0c0c0b64227803a0c1411385ef003e06ec06c870b1c9621fc128865304ce0afc23e894d092e12944c58c010f66370a15fc467021211b415f42858bde391c264849513220b5a13bc39706e5098612881668483090406c42458b46373a113c30507221cf4034803083eb31b446a8bf882db1c4438e873902da09120cbc8dd0e71055e2d18c0681fb09443584079806601e206fcf0509f6053a021c15b008501e6182803100f2157434a801d0f66037c03483030e3a1ce415c835081bf157434a8305003a1ecc06f806101fa06e4329826d044d03f600e87b3060a065a06fc303061207d203cc3050062007403c80df00d20c0c07e830917e103f603483030e3a1ce407e88d504c103f62ad86950572376206fc5ef01be2fb40dc865304ce09b46e18569092e1d2c13b84ec81bf15dc46a8c5100c209440ce83370e2e1a546e1407981be0c14018801d01fa01a418187390e3a17bc0f48577033a0ae403c86951c6d03f62f7809902ae03f20fac19d17fd03f611a8c010ad20e841424099861203f43aa8098832f08d4600415791aa055c0cb806118de0b7c639419782ae0674128823506a6065c0fa8c72832f15dc03c86951c21055e2ad86950802018411a8c7481bf0c14018801d02ae01a406f81970ad617bc1e2837d05f606745f9437d80d215dc0f4819d00f1065e06f83050062055c034819681bf007406f8db5003a037c00e83050062055c46a837c870b168c6fa437d98ca1eac6fe432384a206920abc3050502379206fc56b02ae0e74180841f0bde037c24983b0863b008c4d242af84da1cb40f887bb159e06e45ff422792e231d20c3c19d1bad05b614f81ed03de07c4109877e81fb0df43e140f180ce017c628408b88de184a00ec305003a00cc018403982a2235a01bc76b067d00ce26b8a6901160abc07e8006803b0c14019801d01e200e401b806905f500de0dc8cc507060ee403086150c2e1d843d186cf12ba28342c18581006e332c285862f0c5a0e14390409988fa29ac21d4039807201a401982268073)))) (q (q (q (ReplayFast.packedGroup 6 0x5cc1f983ce80930e0c1a440478b4a303201fc063183d00e603180ad0072293a01bc73912520d4a011c8a90491000624a8001004600fc01b8423034e39541b9855706a2119a01bc047009200dc68f4047807e125400088c9019201e40a940378002008c023893300b615ac1fa8693007e00dc061800080b7000401182e9009200fc02380e5006e22ec08b894500b6028416a80731b86223463a40a18c92080c52381eb126e085c18b82c503c2063202dc0491b29011e01f80470002008c1748049006e3854157816d015235ba023c049006e016c06a403f8092000401182e9092a011c01f80ab1a3e000405b800100460ba401b80470092125418080ab11d20c9405080d504ba01cc0b6887f1c0d01ce136807304d503566cd80a7054a03fc1d840ab892a0004011842307c202ac72a40a19b8636046dd887f1a9d0126000802305d200dc1db80a101d201240ca80c901aa00c445788bb020e018c0e482b518690356000802300d20ba401b80a101aa0b3c08340d5820a01a401b83b70142012413680d5020d0416034800100460ba401b80a101d2012408383b7059e16941dc816c81d3000401182e9092a01240ca803f076e03a405b803081d3000403480b70002008c1748037092a012418080a1076e041c167816d10fe0a8a050c049032a028408280c98002008c174849502b6397c46489c7051e09e418882f505da03241158283083e03a2082c001004604144998001004622ec01b80b903fa00f2082c0a100920edc01b800100460ba424a803100d2041418e823b032a0edc01e816d11e61d42082c3b7006200dc51380b98b4a376a050c001092a008c1748049032a00fc05b80a0807f056c72f88c9138e044401f827905ea08aa050c001092a008c1748049060200dc19280a10b4a0bac73a83b700620a941358d571cfe3772050cddf1b9a21fc6ac4049809202e401b8001014215ac1fa86930187241406140a18002008c45d80a10172016c01b83b7014e0b54083875500c6311c5d687a5189902e600080b70093000424a802305d2028402d83b7006e029c0838069023e00c2023c49502a605640008023000e012402381b1017e0412050c0010046028449980a101720edc6c380e5892a0004011815902120fd451c80bf0185028605c83b70002008c174849500b6028408f80310002125418e8037014e039417382eb1d0a39d41198112823f23244e3828f15a209e2089cd4b1b4227ec5f54109892a0004011857302b2054c29284270a76399425e88c91dcd02e619280a19b0e016e3e78000806f000401182e9092a17bc14080a114d227d43978467098211b414280371a3e02e4089801d00b6047c45d84ed068e245c25a810906e6099c05f81ef053e07d46368e0904aa04b20fac27118021edc5ff411f9ada359c6b5838717b1044e000802305d20a0405084950bde1cbc2338285006e29a468f80b908da364c6cc8d97022602dc5f08255023d044e01b80a1092a17bc3978d970002008c1748d990502364c233828514d2347c05c846d1a8a016c0fa40b99b8636046dd801d1a9e22ec05b8c5117da01841cc4037800212542f78467050a0284140802305d202e401b8113117602dc276850d13760c9c5d0820d0b46055c70f8e2d070e38ba106c001022602dc24a85ef08ce008c1a3828509da12d41b980bf03de0a7c45d803714d20ba4106826b0391083608380b8822700dc00e80b90002008c14082e900b62f6c6b88d79070e35ea01bc0b90002008c24a85ef08ce0a1423689f509821cbc0508281041a22ec276850d096a26ec1938373174210440898277006e0f02106c001092a17bc39782810172119c236802305d2016c6a38da917ce369c1068d9c8227168c6d140b9800212542f78467050a27d42608a6901420a040118945017222ec0fe84ed0a1a12d41938373073a10441228a4e8173000424a85ef0e5e119c1428d87003a354a02dc001092a17bc23382850e5e008c17484ed12ee044c1cd810506e6057405c8279051a016a13bca41102109766b68e1904e631d211dc2cf007907f6034825c83f3018c3c041c980d207e20d5c00f0fbd05b61d08d68829b0924382829c814f029c6ca40ff84a23512075cda30b4236aa039c2a500e5039612880fe81430004211865880a30f64262402988e620ba013c473046d0006013800100a2125401480e506ee27b400380a1098e0f0c0758557122e26aa08ac1eb03da0bbc0fe893681570dcc26683a4805313541bb40018002332402880ab0051025e02f821e805305b408a8029012d04ce1af8680824f31dc2d08c6e816316846de4029805202c413680510002381c01380d5047606f43e68bfc81ab04ec32440b18052000401982bb1a3d026633c8c6e80e70d6c70d40298002014424a89451b2a15cc0e480290ae61f9c0ac405180a203940398001199101ce02880e5029a01440728072812f000470a407380a201cc2b5809880e7035400e8051022a06540008495004e251419280990aae119c723846d08f211dc1a381270656054404b81331d3a1044226844900e61b0402f864905aa06ac1c580b081ab014407280d5029b00046b440d580a20354072c3670a8e03942ab8e4703e6119a072c027029903560008d9500a200042b980291d3a384c638805f01c901463c4800100a235a41e185570e06) (ReplayFast.packedGroup 6 0x141461c80c7186903160628332829f11e42698b3906620e4a09fc98f006104be4f0831481d30ccc06fc0650fd903760318c1481a3338c2d08cd8815332dc2d08cae813b0e0c7034031815202740188cdf199204fc2d28ce3022e0372054c0a9044e00dc0548031022e03742378e390b4a260a054c09d01522ff40ce805f04a6027401b8c7101a236fc06f82df1c19037e15e829f04923ac42e140d1804a3a72054ce13013b00c40548036812b0e044ec879308220f543004031804a00c401b8333012a3274018803706b2061439d88d305ee168466c83650fc90256128835900ce017c0328d1f013a168461983651a5900c6018809519c6019469c40958c8600da018c095006e094406885710ada0c14018833300d22eec6668cc507061e2c0df84a50e1606443038ab881a30944182803101a201a41da8bbb078a3a74655838102ed025606e8379006f00dc06f408b8b4a266a01bc001197e00dc000808b1bc900de01b8001025e38041b280e9012a0d940838d191a2a031c68240e9854a019410f80e8812b00441f888b11d3a0f443c9842b03e6113c04a413d83da29c41658936825f0004632805f066503ee02f80fa825b017c638411f8b42322a086c5a1181903fe164858681f703341d440e986e237da01bc03701bf00046b04037800200da062c0651a1500de18280dd006e32e4032819d1bcd00de12880c5033a3304237803681bb00cc1828030818b00040338069017f00cc64b4045808a086c0f581f103de0a7c00080bf1ac101160228034817f103c6fe40899c2a168c7174081870a379203fc2451b7d01ce0ab8bfc80b70f6407c405980c201261c080fb01f1011610d8251009a0a7c0b881ea8087065c0c24041817e04da01cc001020d00d601c803319e600d46b480690bde0104652834b0ec2010c6a981e91aea012416b81130089012601a8d690f5235c2021c039006633cc01a8d6900d217bc02186a3116e01160248d46808701046528039006633cc1a58761006a35a420a80690bde35c43c3808907be11f42d18bdb13ea119c1fd8d74808300e40198cf3006a35a403485ef0082354c0218d4704ca0a240f487610eae35ec6ba82d712fa35c2021cd53007200cc67980351ad201a40e680ef1ae1010601c803319e600d46b480690bde1ecc5ed8345065a390c73a80411a8e0ae46bd88b71ae20e0c1ef81bd149610441d4821301960312020c045009900e601a8d69007233cc0348042807301640208d470072354c01a8d6900b6018c61f80351ad2007c3ee817f17b635ec1c0826d0d421cac6ba405b806a05b46b48d53058635c406f82d7009101060208059994a00d40b680591ad1010601a83590081010e01a812c80831c9c03f815b158204f402080dd0aae077a01cc03502da35a40218ca5007233cc48383c88073010c65280391a8e00d46b4841500ce05b40748049851235ea01cc98f17b600d46b48043194a10540b680251d3a30fc1c780391cea011614f89cb0491010e01a816d1ad2010c67980690c45010e3d98bdb008a00d46b4835901fe25c408f8043187e11f46b880630091011601a83590e4e073c0a74035860a054c01a8d47008a329402d8cf3022a0aec0328d7b01be0b5c10480731ae1016e0548045806a351c0468cf302a6397c00f80451af617b424b874b00b6018461f800906c20d1c4828aaf0bba048202dc74b08da099406f875705ae2cec6b8404599e635f4152826d05121cdc3968061042630fc0f78b350102285c158403582a635f402d8ca5015233cc152834b0c661d8439c824b04ce32946798065065a1bf41a286cd06b2009400380df06ca30fc09781b3036a0964086804517b60e040668034825f00943bc856d098235c4097837f12d60d8a054c359020d016e085804d043605a43818b3500b602a40ae41a7854a0dac32e41539aa635e46be8359034e054c08385dd01ee33ca0d3cd791afa02ac2ee829b011a0a9467940df8bba00f206ec75f02b6037c28a8ac101ba10a20aec21b009a04f459a815d0561016e04687790562131c2668ad112ee016a0c4c45113f905fe46a84970e96056c076413d83122b04227822480ff056c72f81891582113c03f842909a23c1207fc7b301fe1d2a051c4d5014502ae55d825707de02ac263805b08ee0e8c1e5410789aa27643c98a5f086204f428d81d9087d010e2ae87b312e2010c08f80ff09a2132c244832b073e041c1a741698042013410d810b03d62cd4381856d05620c3c188822905e2078c10880db158105664c0820907ee2b844ea8b1282a7278c12b807181ae01c421840e580be03920a7c60b0436010c3af815b045625e44de412d82da00f2094c37f021104861c081098542392c1b18a6d07d502360468108822715b440641118bde27d4234816909f214b206fc0df08d1042626a815b026e1e4a046c4d5011a1e4a044c0030ee602240bf8d7c820f115425b81a881ff397c1a680fe820b125c37b40ff88ee25c4021845d06d103a62f68a4f024225d2072c0cd14060d12021c0df02b604dc0a7834f0a7a16fc02140d587de265a064c47705e502a605482bc81870184196406f955e2b841fb820900dd02b61f78561001a23ac094835680e701cc61f40ab81ae01c419340a9955e0fdc570898104120286231806e80f30b5476187550f6101ce030864080b7)) (q (ReplayFast.packedGroup 6 0x3d2013c649003e014c12a835b05ee0b54133826d0dd601441af8055000a009c035c2bf1b85015600f80f101ea397c6554053802627dc11a805318de017c72f8cc680a7004c4fb823500a6049c2d0805f00a9014e12a801313ee001c11a835b05d609b43a4805100be014c02ace5f199d014e00985650366093a028c21f03b631d200fc051003e0554100827d001e0154000808700a6081445d81eb0b1e02cc10980cb00d601a419782230db202bc00184151b6e1ddc6fb406b9a5e34343f581e880a7021c13e800100a636dc7018d19067a37da029c27d044e003c16a862308de01a472f8c9e80a3095400f815504fa01ac000808701ba14bc5d2855f01160a7c2d181670492373c70f80670e7625bc01b815e803f007c02a80011bfa022402885ef02ea322403181f901c6014c37140e380c617bc7168203027609b46eb83d90c8e03e40a68c0f05f238a2028c00101c604246db8e0300a23462084c0e300c6099445582f681c730d417f8c8e81131f8464481f91c59007e02a801f0112168c071820d00020df46da40e384aa038c0318167053e0df45238dce81c7095462b8c3308e601a42848265065a0dd407783810f821b9c017c02f0bf9022612a81d705d60b54133826d0dce0224237899b000231a40f98c16811303d40fe8622803f015400081090fc202241c285ef0026159412a800103ae0bac133826d0dce39d4124829f003e07d40718e9308da0d541ab8451081627f450940e380020afc6344089821215943f0801304aa01540ca80e30b463204031817f02ce0cb41ba829f0dce099c2f7818f03da07bc0ff818705fa02240f982208213004c02a89f700260954000810902d20bac16a8e751cbe05741af8c2d046631aa084c11901c709540eb82eb04ce09b43738623035207cc0e4405580660154084827d044e080400787af0116090c32680e28213015401980dd84aa09f408c808b85d639d437640558066000402a80dd18ce022c70140dd80aa00cc12a80dd040607b414f82491cea0bac2d281ce81bb079c0008055006605a417b82d50eaa07846318799189d01560f3803301ba06f42b1820313ee07b40f5800b053e084c0848063065a015473a81b70f8a0632084cc59191e2ecc1c085a5021217b411241bd8066089c311806700c6308462c8c83016e0cd45d940dd83ce00cc12a80dd040627dc0f6800b053e09240b38e7500c60bac2d283bd077e31744f78bb481bb079c0198255037a03d41ad862305ee099c136806301ba1bac0f98c5a837b16940de85a308e609a464341e7827a079a00fc03d00ce018c00f8c16827b15940d58b61027a097a113c5a50b4638ca112c62305a6018c64641e7802627dc0198119007a018c033801303cd05562aa852e805b17bc016414f8aca053a07ac25508e60b9c1ad815507d608b4372837f005f00bc07a422399b607a465940b589c602d2067cc85018634c205ac00f016a2eac0678aaf1cda228a10fcc6f03be31da10ecc6b03be318a10acd2b03be348a108cd391a5a077e33885a114aa0b9a061c1df018508360008c6483f711cc2ff41f5857e346a0a7c5ef01aa053c4a141f3803e0afa0f3ce5f183d078e1f7859283c3018c00141df8dce3a4a0e9c319058e19420e7c0011c0107362d78e008383043460341bf915e347a01fc067007d06f61d580b0836b18646e741b383e2189a058c0b11b8906c662e85a118a905c61898170831f07ec0c7823103cd06a61da827f1a3d065e54b85e714c614f448a8b78832308740a9c15303d505362978033173e34d4644814d1c4502d60c888bb155e02d45d540e385ee184407140f18002397c65c40dd876e03c406e4191955e2eac71e89808207056c00f8102830f0f8c336417f868a390c1c6415d982e32f464b815d198505a60b485a30b4a37ea0bec1fb03a6267a0bbc0cd074e248a0b8ce1d0b4238420b4cde30b4237aa0afccbd11aa318a0aec3db0989055e0f8824e82a707bc0fd82ab04c501160228030829b1a2401b413f8b4208da06bc54701ad015e1ea805681af15040af80d6827b0a9c57a412f8b421e12072c41501c9044e0a080c304aa08f204dc5610022100c15e820906ae026c2eb84fb059216a2083c255046503ce1a58036818f0004062c0351ac10216068805f00f900de3ab876112f900c601b8031006901f608f8c80806300c407980c501d20bac73a89e1029900c601b80c5018e03cc018801b06b200e404285570ada041c1b28215027a07c401c8c9d025e309466b8251028201841bf807d11ce0f5423683cf08ce146c089412f854a04ba089cc2519ae09440a087bd00c20dfc0be831500fa099c388829f07aa1ba45488b671225041e06882b2810b00e41ac8085193a03441b2825109421ba460f87a119bd03ce1598305006e04fc0628cb101b2044c6688cdf04a2180c3ab898681d3058466440d9879a3322063c13f196203160628037027e00c406380e900ce00ac00d846f01de0362074c107033a384a063c0c7030d036619686e70e22094407980d906a6088c39c8711032a0dbc12482470ada0adc13d82db172e0702062c0c5006e0d641b2803901d1014e001875700a60dfc12d8348818b00dc01880c50c86019c083c5050259031e28280f0818b00dc09f803106b2041c062833300ca017c06385051861031e02f8065060a) (ReplayFast.packedGroup 6 0x1ba43a181eb04262234644819f08e600ba05ec0731bb6315c04681a7017901de03b808d179d01de0398045021a301c0378bb1181a0a94030886d02cd012e0a080610686012c368815100ee032c06040bd80e634e468585a1015a34b205dc06118ad011e039804717f902ce0fb80b2815f000402180c480e70c140394027804e2fa2039c0a5015e02940fb8073016702c43624073814a071c19c81f700e60684101856302c607b40c6831b0d0e3a2c4978a710cc20442058c2a90b2102be00c8097047e2f9a054c0431a890296063801d0085025e3c18da2811717bc064846680cf019c044c019010f00740634067800201762d280191afa380403382cf04da0cec08c85a500c60172033c1190b4a0b5c151806705c2376a033c0190b4a35f41c8806700c605844b88c8a810b351c021c04302ea01146ca804302ea011415980a70066369c68080690339010e02182b280e3278c12b80d5015601c2021c175008a010c042806f95c201bc1fb8981155e13cc589815901b602ea042c30501d5010e1828175008a00046258d8f04a202140438043011a3402021c0610085021e0ba804518960944042808d18963404030819d1b590216653803900be069408a406b80d6324c02f8c2880d7018430d40538e96125c082814901da056c549401f8b4238ea00cc01f003214bc10081eb174a157c4b3800f032a02140358052810b23541108a6503a101ae18b840d03a5014e4a58305126d008e0f581ed05de0884118899e803f000400f80530045015614c818c80a7157c00c822f00a6080c0f581ed060a084c1778041053e0ac4206818d036e066c38e871b1cea01541b58e891a7501567448c8c80a70064117855f02fa0c1402a812300a634d403082891c6d01566418c8f191a168416940538abe1354381879313b200e40208a5f026e02dc05e8b3502a6001c0ea80130b2e166431a83ac804700640ca8023040607b40f58563060a01040358a0b17462282020c0410071008e00f8019060a00640118dfd00aa021c716808500c2014a043c08d007102161ee86471c45015663e8c83023e1e12029cd27025e34f2011c01919120c1400c80231ba202140da82d51bba0dac0518d0c804717e42c985cb00a20f540f880551a69007e00f80230abe05f400c820303d606540f682ef0442084c0f1822f060a014c239804114161034165818d16f206dc1ea833f1cce1c540cd404189aa1e4c02089d880a707b414f81eb042609540b388ad18b602340308d0e8047007c0118473003208bc182805304aa08740438df91bf609b42d7835a810f04fc7004053803208bc182847304aa03d402980c3010e02240468210811311cc12a80c301120f543c980cf0266326a044c25508e60cfc370836d00be3372043c3dd027e0cfc3ab811b1c75014e182807c8047007c00c822f060a008c0298dcf010a021c6ef82dd06d6023468740858c320b4a029c1b1056a316a011c305045e004c2fc85930b96082c0e183d507ce01440f886f307a605cc02980551a5a013c0528084803f008c00c801f0112080c0f6829f004f11cc12a802681130c1423982550112030c10a80a30f260f5419f875706da046c715408998f2077c63f401f803202240f1820318a607ac0f6825504260a7c00f88ad00c2372c0518d0681130064182801904aa02240da8c5306b60bac16a82d304ce1b9c1af8dcb03e632b2044c5f90b26172c1ea805103e2022402a8d23009e34aa044cc79009e31fa035c3d30ac6080c0f581ed022a118c10b8b5e8047008c239801900d6319412a87b71bfe028c68b80610dde16546fa823f17ed01ae23985d9130e0dfc186841113b209541b685091916018469c405580c20e5c75540238032008c6da80130b26172c0a781e307aa07c4700804f1be9008e02a846d0032022462b806b0ac6008c030805f1a160234658406b84aa0c140da806b06b60bac169800504ce1b9c15f8dd880d7397c03540898026164c2e5814f03c60f540f8808b010a09b43a58088810b09541ad808506e9022e0098e5e811338ec0278e2e80d701ac3a580870d020b4c1af80a8810f32d46ef80971ba501ae0d8835b04da1d2c62d4055803209543db806b03c60152035cc571bb2030c0518d0a80ab004c2c985cb029e0f540f880530186084401c89d903b202f400340539916013c640405189aa140c23240278952092433787390b5a2de2011c203003e09340c681b7032607aa00fc203123a059a00cc02702aa007c00081750046379c0438dc1003200cc297896f1a3e043c05b80f3199500660438dc10002379c13e8e0f02aa003c70d85a1000e048400c8bfe8047009c100800f003e06540438007004600cc10281eb0b1e02cc190402384aa09f404587af0162099c136852f174a11cc0b8829f0c56008a013c01f1c26007c01385ef0066347c028805300aa068409d826704da31d424b874b0d3613b2029c05300ab095403080c3066e11b4239874b1b85014e0008c5f18a2026407a4051803e009c0198d1f0bde09542b280130fc20144061846d06aa0d5c0c4846880a300cc68f8c6f0cf209541ad82f706ba0b4c13386eb183207cc63a402784aa007c0298027040606840f681eb053e084c12488ad1d1e1ce439882670dd21d543a1806b03f611cc337814b067d009e00f80530002009c6de8de30c92))) (q (q (ReplayFast.packedGroup 6 0xb9401940278022361a012c05b0011008e2978044802f158c0224011800600441ff83f9002e1f8c244808a802f005c00a801d037d005e00b8019000600442018001002a008c0624017802e00540534017808a0094009803b0002000c00883f9001200ac0b7816b0f1e39741688145038a0ecc13a87408023000c2b0801706ae00443ce8015003a009c01681bf014e05b4011c023006701a43a7402d810e0212013c0170f3a011200bc0150006005c01380a702860112013c0a5087a000a00bc019010e005c00c81950006158400a801d001200ac00086c1004e026c016857500a606a403383071c2500b623b8479002e155c00180090056177c2c2832b094e124400281dd08d5005e00c80030ac215642f780270002005400e801701a6017463880610045009e0b68015860a000c00a802701561512013c003002a27dc182801d0002000c017806f0012009c0628309005a002468b83891a1500b60628023000600bc037802d00c23192016c003005e01bc00480350612008c1c480ba804f009c0044015805a000c182802f00de0024015801501ae01c4001402d80060c14017806f003a078c000802c805f000c02f8044805b002401580150032009e6808d8f189601646c3402385f6002200fc29500a90076016801d003e07c4011802702f100b601180090372007600e80ae804f1c2c721819b042600ba011c01d018d007e00e81eb0426031c00480fd00850076001801d003e080c4a7401f803a007c00188a7032200e200fc0190006080c20b80a6803b000c00e828d0532040c0e3831f061e05ea00ec0030ac606841018417031a0a2c14a83bb0006080c2b1805f0045002e0078201174a161c073858e8007002c18280028017002c07580450006002400e81b50aca004c2c985cb0a5e0f540f8807d00f61c9c068401d804e007405e8003012a002200ec0030012007400f8045036a009c024806500c2034403e860b0a5d009e00081cc803f002c075401d822e002c0018009005603ac02285650b26172c29783d503e207fc11c807d00f6034402689eb1581002e016801f004e168400e80090006002c184830506d618cc08f897119c500b6004800300160c2400e8389060a06d200fc003004e002c1828009017a028c496801e804f009c0048003001606e4182802d1a5e0b34719402d8012002c0dc82530481009e004800300160c2400e83891d86028c4ec87930822059423e80511ba60b046e8401d8002000c18281cc8017006400183050bb9000e013801d0016192404b800301b2182c010821b009a14bc36d81eb053e026468f81f10095000e02b80470002027c0c18081003a002c04b81f7004e1924004802b0bde04042f1802d00060ebc2a9852f0132038420480cd118e230445f85ab139900b601386490066347c00e85650026020c4808099049a00b423680c280070004040800b012e009c00e86490bde00cc1e281011a3e1594032807f000600dc7034057808e00040408027003a00241bd838100fe020c092831b00ae0262023c00101020074005809703ee009c3248009036e071c0e580b1174a026404e80fa804f192400e802703ee168c02385530ada15cc2b8852f0bc6387c0408c8100c6036410d804d03d62cd4156890f038a01b613781ac80c700241c1802b013e105406681770306038446688c1036e15ec1d788cf12020a5c48d40478c92007401385a3008e105c0f581ed16520d04177868700d2071470f831b00fe03bc0008080808f007401385a3001208046408047009a07bc1e68213000203940404047803a009c2d182011902018c00481af03ca042c70f820f079a02044e683de804f002c04b401d8016011404b400b8c92006400e80671ad10026013800b00e6002405340278016011401382030ac601d4023402780e61924005c0730016011402f8026801701cc00480eb00de002a02fc1f70406158c0f581ed0d0e017c24081c7032e063202fc563040629bc5bc400b801201cc057800b01d6009e19c80730381002e00480af00e6078c4fb82030ac6002c0f581ed00820bbc14f82b1081a0b2c0c68b791e260fa419381cb004e361a004c0190011003605081ec8013002403685a1180e0c2c0464009801a031c004804500be01bc3f2826100d90236036800d018e017c3f2826080db01cc0e7805f00e600346718065018e01b4718839700e630344d3830b1bb61a3408f406d80be01cc0068ce3015e00240638073181a02b46ed863f1c4e0b5c15d8e3a80bf01b42d08009008a017c037830b180d017e004800d018e0114039808d007230cc08a805f0645023601c8c9c80ef0004038406d8012003403980391a7100260638333008a01cc0538067001a03a4324804700be31c415e820906420024395809304da04c40828e14801b0114039800d014e05b403680671c0e184c03980670c9201dc396826d05ae385203bc1f1040e0824638830300c2347c3648e7c80db01140068073014e05b40dd806d042604e2036c073001a05b40f581f1005f1b240f7400d8002031403b804500e6010c036830b011a397c00681b5005e02f63e48d2c80db0944000807300de02b405e802f011a34e46198d171a6a18fc239819d1a4a0db416b833f1a6e01b4171402f80e600bc64582731c7100be12882a5030a19ec18a87330e721cc40dd81f11c86) (ReplayFast.packedGroup 5 0xac1948d00800700340014011801a36540088155003e04d46254011801a3654023800d1b2a312c100827d1b460f5c19a803b17ce0be46ce400d803a0004014800d016e00e400e800d00a214bc05b8024801b003400880510a5d0046021801d1a8d003600e83051b56000400680271b4e007c01980230e923a140188037185200543428cfb04aa339c00885cb0026055a01bc01d001a009c1828dab1b4e007c018879307aa013c0f8804103d500c676180011b1a2f9467f838913b236142088a2f0091009e00e8da7006639d400e8305020e36aa00accfd07122f1a006c00d003a369c0158713002a3bf40008026801b00746d3803103e200dc1e883cf001a07aa01bc3d5007900c600e80771b0d005600e820303c602d40f581ed053e0c146d3804114160b2c5bc83d5007a310467d80150c9d0076018803700720072018c045013e00e40184037808a07dc01b405192960042010c0210bb606040ff822904c500de01087270bb6086c0c081ff045206b41378262806b1b140224031802214bc06f800880231594018860b006a0044015834b1a1500460088c94806b00c419c860b0abe155401a8057006e004464c4037806e01445e54035806200043058d1700a232fa018c053006200642af8555006a362c01b89d117c500d602a856300a600c400c8da700ae363433882550069015e2aa837f003e00ec761808f012101561828053006200646d3855f1b22368400f8755130d00c62b2801919f6369c1828d89054a00c2029c05513da154c0cc896f00a5015600c855303320092029c2010229012e025818c80a30194004400380063652025c24d005b00b4124404980a21e4a001c0031335011e00182d8807b000c361403b800601e201bc003024100d600183948067000c175403180060a6a017c003052500b600182908057000c17b40298086009e01a8d42804b01ac004402380060b9a00fc00305a9007664e80118022337a00bc0c700060aca008c003002203dc671401580c204aa008c01100020c1465c80bf0006289a008c003002a00c400b80110aca00f4297803e8023005401880110ada157c1e240118bde33440088cb0802f0c1466440158112329a008c0030251002601e80038022002400a80170152002400b8027002a004400e8d1f1b2e11cc00185630a5e044c6224017808a007c01740118012004400a801d0006169401480a7037e02e400b802300d2322c01281ce80530294004801d0006158c297801f004e312c68080291b4d007e00185630406068400e81f703d607b410d80b104de007c12c400980ce005400c8d69001206e400e8d1f0d5a000c38a83430336)) (q (ReplayFast.packedGroup 3 0xa1c0d5824d000e068c00e890c80230004008800303ee00340d480210e4d0046005800300020034187831716c20ac402681a88017000c000800d0166071c00282870352086c036400580020c5c00181f7001a182c19c800b0351000e00081f70022176c00980050036000c2c38147002a07140c5824d03da007614f802c802b08643e84003800200442ed80028027000400880130aa6253c0f681c7053e012a009c0010022005418b811d04ce004c0f640158002253c008c0010022086c3938181035a099c0f78013853e00ba008c2010007003401f812d199100060008d8f000200a40088d87001a36540018c4b027a) (ReplayFast.packedGroup 1 0x2006400b4001801202bc000800d03ee000c00580070c160ce400280350352080400780ff1415001e0008011001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28254 : (runProg 6 (evenMask 217) (s28254,get4 s28254 0) p28254).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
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
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6659 := (m.poolC false [51, 54] [63] 0 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h25 h50 h51 h55 h57 h69 h74 h75 h85 h89 h105 h117 h119 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u105 (R u75 (R u65 Z447 65) 75) 105)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s28254 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4015,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u85 Z1127 85),Z5543,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1968,Z6861,Z1968,Z1968⟩,⟨Z2999,(R (R Z7793 u55 55) u119 119),Z2999,Z2999⟩⟩,⟨⟨Z285,Z4547,Z285,Z285⟩,⟨(R u32 Z1425 32),Z5813,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R (R Z2211 u11 11) u41 41),(R (R Z7027 u55 55) u119 119),(R (R Z2211 u11 11) u41 41),(R (R Z2211 u11 11) u41 41)⟩,(R Z3207 u122 122)⟩,⟨⟨(R u75 Z558 75),Z5061,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u32 Z1627 32),Z6130,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2390 112),(R (R Z7419 u55 55) u119 119),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3452⟩,⟨⟨Z921,Z5263,Z921,Z921⟩,⟨Z1822,Z6597,Z1822,Z1822⟩,⟨(R (R Z2651 u50 50) u51 51),Z7589,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4139,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1199 u119 119),Z5635,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2014,(R Z6898 u122 122),Z2014,Z2014⟩,⟨Z3046,(R Z7834 u122 122),Z3046,Z3046⟩⟩,⟨⟨Z302,Z4751,Z302,Z302⟩,⟨(R u25 Z1473 25),Z5868,(R u25 Z1473 25),(R u25 Z1473 25)⟩,⟨(R u48 Z2249 48),Z7081,(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z632,Z5091,Z632,Z632⟩,⟨(R u96 Z1653 96),Z6327,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2435 112),(R Z7465 u122 122),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3510⟩,⟨⟨Z967,Z5305,Z967,Z967⟩,⟨Z1857,(R Z6680 u122 122),Z1857,Z1857⟩,⟨(R u49 Z2686 49),Z7622,(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3799⟩⟩,⟨⟨⟨Z179,Z4283,Z179,Z179⟩,⟨(R u96 Z1247 96),Z5705,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2045 48),Z6961,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3107⟩,⟨⟨(R Z347 u69 69),Z4860,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u32 Z1534 32),Z5980,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2295,(R Z7142 u122 122),Z2295,Z2295⟩,Z3333⟩,⟨⟨(R u10 Z676 10),Z5144,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1749,Z6400,Z1749,Z1749⟩,⟨(R u112 Z2480 112),Z7491,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3615⟩,⟨⟨Z1014,Z5369,Z1014,Z1014⟩,⟨Z1892,(R (R Z6744 u55 55) u119 119),Z1892,Z1892⟩,⟨Z2774,(R Z7745 u122 122),Z2774,Z2774⟩,Z3849⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4391,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R (R Z1357 u74 74) u89 89) u122 122),Z5748,(R (R (R Z1357 u74 74) u89 89) u122 122),(R (R (R Z1357 u74 74) u89 89) u122 122)⟩,⟨(R u105 Z2121 105),Z7003,(R u105 Z2121 105),(R u105 Z2121 105)⟩,Z3141⟩,⟨⟨Z400,Z4927,Z400,Z400⟩,⟨(R u32 Z1576 32),Z6048,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2352 48),(R (R Z7168 u55 55) u119 119),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3397⟩,⟨⟨Z774,Z5198,Z774,Z774⟩,⟨(R (R Z1788 u3 3) u51 51),Z6552,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u113 Z2554 113),(R (R Z7535 u55 55) u119 119),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3651⟩,⟨⟨Z1040,Z5416,Z1040,Z1040⟩,⟨Z1946,Z6810,Z1946,Z1946⟩,⟨(R Z2887 u119 119),Z7770,(R Z2887 u119 119),(R Z2887 u119 119)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4059,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1131 85),Z5563,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1973,(R Z6875 u122 122),Z1973,Z1973⟩,⟨Z3018,(R Z7805 u122 122),Z3018,Z3018⟩⟩,⟨⟨Z289,Z4607,Z289,Z289⟩,⟨(R u32 Z1432 32),Z5827,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u105 (R u75 Z2219 75) 105),(R (R (R Z7031 u55 55) u119 119) u122 122),(R u105 (R u75 Z2219 75) 105),(R u105 (R u75 Z2219 75) 105)⟩,Z3234⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z5065,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u32 Z1633 32),Z6148,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2405 48),Z7448,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3488⟩,⟨⟨Z928,Z5267,Z928,Z928⟩,⟨Z1840,(R (R Z6616 u55 55) u119 119),Z1840,Z1840⟩,⟨Z2664,Z7596,Z2664,Z2664⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4159,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u32 Z1218 32),Z5661,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2024 u119 119),Z6933,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z3051,(R Z7840 u122 122),Z3051,Z3051⟩⟩,⟨⟨Z310,Z4768,Z310,Z310⟩,⟨(R u85 Z1501 85),Z5872,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2260 48),Z7128,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3318⟩,⟨⟨(R Z639 u9 9),Z5105,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1657 96),(R (R Z6336 u55 55) u119 119),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2457 48),Z7477,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3528⟩,⟨⟨Z980,Z5332,Z980,Z980⟩,⟨Z1864,(R (R Z6700 u55 55) u119 119),Z1864,Z1864⟩,⟨Z2736,(R (R Z7628 u55 55) u119 119),Z2736,Z2736⟩,Z3817⟩⟩,⟨⟨⟨Z183,Z4303,Z183,Z183⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z5713,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨(R u112 Z2058 112),Z6966,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3114⟩,⟨⟨(R Z352 u69 69),Z4865,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u96 Z1548 96),Z5996,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u105 Z2327 105),(R (R Z7148 u55 55) u119 119),(R u105 Z2327 105),(R u105 Z2327 105)⟩,Z3341⟩,⟨⟨(R Z719 u74 74),Z5152,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1756,Z6418,Z1756,Z1756⟩,⟨(R u112 Z2484 112),(R Z7498 u122 122),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3619⟩,⟨⟨Z1018,Z5374,Z1018,Z1018⟩,⟨Z1897,Z6784,Z1897,Z1897⟩,⟨Z2778,(R Z7756 u122 122),Z2778,Z2778⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4419,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u25 Z1364 25),Z5760,(R u25 Z1364 25),(R u25 Z1364 25)⟩,⟨(R u105 (R (R Z2134 u73 73) u97 97) 105),Z7007,(R u105 (R (R Z2134 u73 73) u97 97) 105),(R u105 (R (R Z2134 u73 73) u97 97) 105)⟩,(R Z3155 u117 117)⟩,⟨⟨Z405,Z4981,Z405,Z405⟩,⟨(R u32 Z1581 32),Z6064,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2362 48),Z7401,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3418⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5224,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1797,Z6566,Z1797,Z1797⟩,⟨(R u113 Z2603 113),(R (R Z7542 u55 55) u119 119),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3660⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5441,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1953,(R Z6815 u122 122),Z1953,Z1953⟩,⟨Z2892,Z7774,Z2892,Z2892⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4083,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1147,Z5586,Z1147,Z1147⟩,⟨Z1977,Z6886,Z1977,Z1977⟩,⟨Z3030,Z7810,Z3030,Z3030⟩⟩,⟨⟨Z293,Z4663,Z293,Z293⟩,⟨(R u96 Z1446 96),Z5837,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u105 (R u75 Z2228 75) 105),Z7068,(R u105 (R u75 Z2228 75) 105),(R u105 (R u75 Z2228 75) 105)⟩,(R Z3261 u119 119)⟩,⟨⟨(R u75 Z599 75),Z5069,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u96 Z1645 96),(R Z6158 u122 122),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2411 48),Z7453,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3495⟩,⟨⟨(R Z933 u81 81),Z5280,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1846,Z6628,Z1846,Z1846⟩,⟨Z2673,Z7604,Z2673,Z2673⟩,Z3765⟩⟩,⟨⟨⟨Z160,Z4183,Z160,Z160⟩,⟨(R u96 Z1232 96),Z5679,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2028 u119 119),Z6941,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3077,(R (R Z7845 u55 55) u119 119),Z3077,Z3077⟩⟩,⟨⟨(R Z326 u3 3),Z4780,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R Z1515 u89 89),Z5934,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2274 112),(R (R Z7133 u55 55) u119 119),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3322⟩,⟨⟨Z654,Z5122,Z654,Z654⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6370,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2472 112),Z7481,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3553⟩,⟨⟨(R Z985 u81 81),Z5345,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1868,(R (R Z6727 u55 55) u119 119),Z1868,Z1868⟩,⟨Z2744,Z7735,Z2744,Z2744⟩,Z3828⟩⟩,⟨⟨⟨Z187,Z4335,Z187,Z187⟩,⟨(R u25 (R u10 Z1315 10) 25),Z5720,(R u25 (R u10 Z1315 10) 25),(R u25 (R u10 Z1315 10) 25)⟩,⟨(R u112 Z2067 112),Z6993,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3121⟩,⟨⟨Z359,Z4882,Z359,Z359⟩,⟨(R u96 Z1558 96),Z6012,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u105 Z2334 105),(R (R Z7159 u55 55) u119 119),(R u105 Z2334 105),(R u105 Z2334 105)⟩,Z3372⟩,⟨⟨Z724,Z5173,Z724,Z724⟩,⟨(R Z1760 u97 97),(R Z6440 u122 122),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z7525,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,Z3635⟩,⟨⟨Z1027,Z5389,Z1027,Z1027⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R Z6790 u122 122),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R Z2782 u117 117),(R Z7760 u122 122),(R Z2782 u117 117),(R Z2782 u117 117)⟩,Z3866⟩⟩,⟨⟨⟨Z262,Z4443,Z262,Z262⟩,⟨Z1395,Z5782,Z1395,Z1395⟩,⟨Z2153,(R (R Z7012 u55 55) u119 119),Z2153,Z2153⟩,Z3163⟩,⟨⟨(R u10 Z478 10),Z5007,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u96 Z1601 96),(R (R Z6086 u55 55) u119 119),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2376 112),Z7406,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3434⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5242,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1812 u97 97),Z6572,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2616 113),(R (R Z7553 u55 55) u119 119),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3668⟩,⟨⟨Z1095,Z5491,Z1095,Z1095⟩,⟨Z1957,(R (R Z6844 u55 55) u119 119),Z1957,Z1957⟩,⟨Z2958,(R Z7784 u122 122),Z2958,Z2958⟩,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4123,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨(R u85 Z1185 85),Z5610,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R Z1998 u55 55),Z6893,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨Z3037,(R Z7815 u122 122),Z3037,Z3037⟩⟩,⟨⟨(R Z297 u69 69),Z4711,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1456 96),Z5864,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u75 Z2235 75),Z7076,(R u75 Z2235 75),(R u75 Z2235 75)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z620,Z5075,Z620,Z620⟩,⟨(R u96 Z1649 96),Z6310,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2431 112),(R Z7458 u122 122),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3501⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5291,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1852,(R (R Z6660 u55 55) u119 119),Z1852,Z1852⟩,⟨Z2677,Z7610,Z2677,Z2677⟩,Z3773⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4223,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1241 96),Z5692,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2038 48),Z6945,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z3101 u122 122),(R (R (R Z7850 u55 55) u119 119) u122 122),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z335,Z4839,Z335,Z335⟩,⟨(R u32 Z1522 32),Z5956,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2281 112),Z7137,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3326⟩,⟨⟨(R Z668 u69 69),Z5139,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1734 u2 2),(R (R Z6388 u55 55) u119 119),(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u112 Z2476 112),(R (R Z7485 u55 55) u119 119),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3560⟩,⟨⟨Z992,Z5360,Z992,Z992⟩,⟨Z1874,Z6739,Z1874,Z1874⟩,⟨Z2754,Z7740,Z2754,Z2754⟩,Z3832⟩⟩,⟨⟨⟨Z191,Z4371,Z191,Z191⟩,⟨(R u10 Z1327 10),Z5744,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u112 Z2074 112),(R Z6998 u122 122),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R Z3130 u57 57)⟩,⟨⟨Z379,Z4910,Z379,Z379⟩,⟨Z1572,Z6028,Z1572,Z1572⟩,⟨Z2345,(R (R Z7163 u55 55) u119 119),Z2345,Z2345⟩,Z3385⟩,⟨⟨(R Z749 u11 11),Z5186,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1765,Z6536,Z1765,Z1765⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),Z7530,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,Z3642⟩,⟨⟨Z1036,Z5411,Z1036,Z1036⟩,⟨Z1931,Z6798,Z1931,Z1931⟩,⟨(R Z2864 u55 55),(R (R Z7764 u55 55) u119 119),(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z3871⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4467,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R Z1408 u89 89),Z5787,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u105 Z2167 105),Z7022,(R u105 Z2167 105),(R u105 Z2167 105)⟩,Z3182⟩,⟨⟨(R u75 Z545 75),Z5056,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1605 96),Z6098,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2386 112),Z7410,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3441⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5259,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R Z1817 u97 97),Z6584,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2645,(R (R (R Z7561 u55 55) u119 119) u122 122),Z2645,Z2645⟩,Z3684⟩,⟨⟨Z1121,Z5506,Z1121,Z1121⟩,⟨Z1962,Z6857,Z1962,Z1962⟩,⟨(R (R Z2967 u50 50) u57 57),Z7789,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z4019,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R u85 Z1128 85),Z5547,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1969,(R (R Z6870 u55 55) u119 119),Z1969,Z1969⟩,⟨Z3005,(R Z7795 u122 122),Z3005,Z3005⟩⟩,⟨⟨Z286,Z4575,Z286,Z286⟩,⟨(R u32 Z1426 32),Z5815,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R Z2212 u11 11) u41 41),(R Z7028 u122 122),(R (R Z2212 u11 11) u41 41),(R (R Z2212 u11 11) u41 41)⟩,Z3208⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z5062,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u32 Z1628 32),Z6132,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2402 48),Z7421,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3460⟩,⟨⟨Z922,Z5264,Z922,Z922⟩,⟨Z1828,Z6606,Z1828,Z1828⟩,⟨(R (R Z2652 u50 50) u51 51),Z7591,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4147,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u32 Z1212 32),Z5649,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2016,Z6899,Z2016,Z2016⟩,⟨Z3048,(R (R (R Z7837 u55 55) u119 119) u122 122),Z3048,Z3048⟩⟩,⟨⟨Z303,Z4757,Z303,Z303⟩,⟨Z1482,Z5869,Z1482,Z1482⟩,⟨(R u48 Z2253 48),Z7089,(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z633,Z5097,Z633,Z633⟩,⟨(R u96 Z1654 96),(R (R Z6333 u55 55) u119 119),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2436 112),Z7474,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3512⟩,⟨⟨Z968,Z5306,Z968,Z968⟩,⟨Z1858,(R (R (R Z6692 u55 55) u119 119) u122 122),Z1858,Z1858⟩,⟨(R u49 Z2687 49),(R (R Z7623 u55 55) u119 119),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3800⟩⟩,⟨⟨⟨Z180,Z4287,Z180,Z180⟩,⟨(R u25 Z1255 25),Z5706,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R u48 Z2047 48),Z6962,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3108⟩,⟨⟨(R Z348 u69 69),Z4861,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u32 Z1535 32),Z5990,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2311,Z7144,Z2311,Z2311⟩,Z3335⟩,⟨⟨(R u10 Z678 10),Z5145,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1750,Z6410,Z1750,Z1750⟩,⟨(R u112 Z2481 112),Z7492,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3616⟩,⟨⟨Z1015,Z5370,Z1015,Z1015⟩,⟨Z1893,Z6746,Z1893,Z1893⟩,⟨Z2775,Z7746,Z2775,Z2775⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4395,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R (R Z1358 u74 74) u89 89) u122 122),Z5750,(R (R (R Z1358 u74 74) u89 89) u122 122),(R (R (R Z1358 u74 74) u89 89) u122 122)⟩,⟨(R u105 (R Z2130 u97 97) 105),Z7004,(R u105 (R Z2130 u97 97) 105),(R u105 (R Z2130 u97 97) 105)⟩,Z3147⟩,⟨⟨Z401,Z4932,Z401,Z401⟩,⟨(R u32 Z1577 32),Z6050,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2359 48),(R (R Z7169 u55 55) u119 119),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3399⟩,⟨⟨Z777,Z5203,Z777,Z777⟩,⟨(R (R Z1789 u3 3) u51 51),(R (R Z6556 u55 55) u119 119),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u113 Z2555 113),(R Z7536 u122 122),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3654⟩,⟨⟨Z1041,Z5417,Z1041,Z1041⟩,⟨Z1948,Z6812,Z1948,Z1948⟩,⟨(R Z2888 u119 119),Z7771,(R Z2888 u119 119),(R Z2888 u119 119)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4063,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1134,Z5565,Z1134,Z1134⟩,⟨Z1974,(R (R Z6879 u55 55) u119 119),Z1974,Z1974⟩,⟨Z3026,Z7806,Z3026,Z3026⟩⟩,⟨⟨Z290,Z4615,Z290,Z290⟩,⟨(R u96 Z1440 96),Z5832,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2223,(R (R Z7033 u55 55) u119 119),Z2223,Z2223⟩,(R Z3235 u55 55)⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z5066,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u32 Z1636 32),Z6150,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2406 48),(R (R Z7449 u55 55) u119 119),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3489⟩,⟨⟨(R Z930 u81 81),Z5269,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1843,(R Z6618 u122 122),Z1843,Z1843⟩,⟨Z2670,Z7599,Z2670,Z2670⟩,Z3762⟩⟩,⟨⟨⟨Z141,Z4163,Z141,Z141⟩,⟨(R u32 Z1219 32),Z5668,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2025,Z6936,Z2025,Z2025⟩,⟨Z3052,Z7842,Z3052,Z3052⟩⟩,⟨⟨Z320,Z4773,Z320,Z320⟩,⟨(R u85 Z1506 85),Z5875,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2261 48),Z7129,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3319⟩,⟨⟨(R Z640 u9 9),Z5110,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1658 96),Z6362,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2462 48),Z7478,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3531⟩,⟨⟨Z981,Z5336,Z981,Z981⟩,⟨Z1865,(R Z6704 u122 122),Z1865,Z1865⟩,⟨Z2737,(R (R Z7629 u55 55) u119 119),Z2737,Z2737⟩,Z3823⟩⟩,⟨⟨⟨Z184,Z4307,Z184,Z184⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z5714,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨(R u112 Z2061 112),(R (R Z6967 u55 55) u119 119),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3115⟩,⟨⟨Z353,Z4875,Z353,Z353⟩,⟨(R u96 Z1549 96),Z5998,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u105 Z2328 105),(R Z7149 u122 122),(R u105 Z2328 105),(R u105 Z2328 105)⟩,Z3351⟩,⟨⟨(R Z720 u74 74),Z5160,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1757,Z6428,Z1757,Z1757⟩,⟨(R u112 Z2485 112),Z7500,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3620⟩,⟨⟨Z1019,Z5375,Z1019,Z1019⟩,⟨Z1899,Z6787,Z1899,Z1899⟩,⟨Z2779,Z7757,Z2779,Z2779⟩,Z3862⟩⟩,⟨⟨⟨Z247,Z4427,Z247,Z247⟩,⟨(R u25 Z1373 25),Z5764,(R u25 Z1373 25),(R u25 Z1373 25)⟩,⟨(R u105 (R (R Z2135 u73 73) u97 97) 105),Z7008,(R u105 (R (R Z2135 u73 73) u97 97) 105),(R u105 (R (R Z2135 u73 73) u97 97) 105)⟩,(R Z3156 u117 117)⟩,⟨⟨(R u10 Z471 10),Z4992,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u32 Z1582 32),Z6066,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2363 48),Z7402,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3420⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5225,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1798,Z6569,Z1798,Z1798⟩,⟨(R u113 Z2604 113),(R Z7543 u122 122),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3661⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5453,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1954,Z6817,Z1954,Z1954⟩,⟨(R u113 Z2930 113),Z7775,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4111,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1148,Z5588,Z1148,Z1148⟩,⟨Z1978,Z6888,Z1978,Z1978⟩,⟨Z3031,(R (R (R Z7812 u55 55) u119 119) u122 122),Z3031,Z3031⟩⟩,⟨⟨(R Z294 u69 69),Z4667,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1450 96),Z5849,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u105 Z2229 105),Z7069,(R u105 Z2229 105),(R u105 Z2229 105)⟩,(R Z3262 u119 119)⟩,⟨⟨(R u75 Z600 75),Z5070,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u96 Z1646 96),(R Z6160 u122 122),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2428 112),Z7455,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3496⟩,⟨⟨(R Z934 u81 81),Z5284,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1847,Z6656,Z1847,Z1847⟩,⟨Z2674,Z7606,Z2674,Z2674⟩,Z3767⟩⟩,⟨⟨⟨Z161,Z4187,Z161,Z161⟩,⟨(R u96 Z1235 96),Z5681,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2029 u119 119),(R (R Z6942 u55 55) u119 119),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z3078,(R Z7847 u122 122),Z3078,Z3078⟩⟩,⟨⟨Z332,Z4786,Z332,Z332⟩,⟨Z1519,(R Z5942 u122 122),Z1519,Z1519⟩,⟨(R u112 Z2275 112),(R Z7134 u122 122),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3323⟩,⟨⟨Z660,Z5133,Z660,Z660⟩,⟨Z1712,Z6372,Z1712,Z1712⟩,⟨(R u112 Z2473 112),Z7482,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3555⟩,⟨⟨(R Z986 u81 81),Z5348,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1869,(R Z6728 u122 122),Z1869,Z1869⟩,⟨Z2748,Z7736,Z2748,Z2748⟩,Z3829⟩⟩,⟨⟨⟨Z188,Z4343,Z188,Z188⟩,⟨(R u25 Z1316 25),Z5727,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨(R u112 Z2070 112),Z6995,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3125⟩,⟨⟨Z374,Z4900,Z374,Z374⟩,⟨(R u96 Z1559 96),(R (R Z6014 u55 55) u119 119),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u105 Z2338 105),(R Z7160 u122 122),(R u105 Z2338 105),(R u105 Z2338 105)⟩,Z3375⟩,⟨⟨Z738,Z5183,Z738,Z738⟩,⟨(R Z1761 u97 97),Z6533,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2506 113),(R (R Z7527 u55 55) u119 119),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3637⟩,⟨⟨Z1028,Z5393,Z1028,Z1028⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z6791,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R Z2783 u117 117),Z7761,(R Z2783 u117 117),(R Z2783 u117 117)⟩,Z3868⟩⟩,⟨⟨⟨Z263,Z4455,Z263,Z263⟩,⟨(R u75 Z1396 75),Z5784,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u10 Z2156 10),(R Z7013 u122 122),(R u10 Z2156 10),(R u10 Z2156 10)⟩,Z3165⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z5014,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R u96 Z1602 96),(R (R Z6088 u55 55) u119 119),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2377 112),(R (R Z7407 u55 55) u119 119),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3436⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5253,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1813 u97 97),Z6578,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u113 Z2617 113),(R Z7554 u122 122),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3670⟩,⟨⟨Z1111,Z5492,Z1111,Z1111⟩,⟨Z1958,(R Z6845 u122 122),Z1958,Z1958⟩,⟨Z2959,Z7786,Z2959,Z2959⟩,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4127,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1186 85),Z5614,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2004,Z6895,Z2004,Z2004⟩,⟨Z3042,(R Z7816 u122 122),Z3042,Z3042⟩⟩,⟨⟨(R Z298 u69 69),Z4715,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u96 Z1457 96),Z5865,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2242,Z7077,Z2242,Z2242⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z621,Z5077,Z621,Z621⟩,⟨(R u96 Z1650 96),Z6316,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2432 112),Z7459,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3503⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5298,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1853,(R Z6664 u122 122),Z1853,Z1853⟩,⟨Z2678,Z7611,Z2678,Z2678⟩,Z3774⟩⟩,⟨⟨⟨Z173,Z4247,Z173,Z173⟩,⟨(R u96 Z1242 96),Z5700,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2039 48),Z6950,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3103,(R (R Z7851 u55 55) u119 119),Z3103,Z3103⟩⟩,⟨⟨Z336,Z4848,Z336,Z336⟩,⟨(R u32 Z1523 32),Z5958,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2285 112),Z7139,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3327⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5140,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R (R Z1735 u2 2) u50 50),(R Z6392 u122 122),(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u112 Z2477 112),(R Z7486 u122 122),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3561⟩,⟨⟨Z993,Z5362,Z993,Z993⟩,⟨Z1875,Z6740,Z1875,Z1875⟩,⟨(R Z2757 u50 50),Z7742,(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3842⟩⟩,⟨⟨⟨Z192,Z4375,Z192,Z192⟩,⟨(R (R Z1354 u74 74) u89 89),Z5745,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u112 Z2076 112),Z6999,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R Z3131 u57 57)⟩,⟨⟨Z380,Z4911,Z380,Z380⟩,⟨(R u32 Z1573 32),Z6030,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2349 48),(R Z7164 u122 122),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3388⟩,⟨⟨(R u75 Z761 75),Z5189,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1770,Z6540,Z1770,Z1770⟩,⟨(R u113 Z2549 113),Z7531,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3644⟩,⟨⟨Z1037,Z5413,Z1037,Z1037⟩,⟨Z1934,(R (R Z6802 u55 55) u119 119),Z1934,Z1934⟩,⟨(R Z2865 u55 55),(R (R Z7765 u55 55) u119 119),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3873⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4519,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u32 Z1418 32),Z5788,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R (R Z2188 u74 74) u122 122),(R (R Z7023 u55 55) u119 119),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,Z3184⟩,⟨⟨(R u75 Z548 75),Z5057,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1606 96),Z6100,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2387 112),Z7413,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3445⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5260,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1818,(R (R Z6586 u55 55) u119 119),Z1818,Z1818⟩,⟨Z2646,(R (R Z7562 u55 55) u119 119),Z2646,Z2646⟩,Z3710⟩,⟨⟨(R u85 Z1122 85),Z5508,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1963,Z6858,Z1963,Z1963⟩,⟨(R (R Z2968 u50 50) u57 57),Z7790,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4023,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1129 85),Z5548,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1971,(R Z6871 u122 122),Z1971,Z1971⟩,⟨Z3006,Z7803,Z3006,Z3006⟩⟩,⟨⟨Z287,Z4579,Z287,Z287⟩,⟨(R u32 Z1430 32),Z5816,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u105 Z2217 105),Z7029,(R u105 Z2217 105),(R u105 Z2217 105)⟩,(R Z3210 u122 122)⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z5063,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u32 Z1629 32),Z6138,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2403 48),Z7444,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3462⟩,⟨⟨Z923,Z5265,Z923,Z923⟩,⟨Z1830,Z6608,Z1830,Z1830⟩,⟨Z2660,Z7592,Z2660,Z2660⟩,Z3759⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4151,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u32 Z1215 32),Z5652,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2018,Z6900,Z2018,Z2018⟩,⟨Z3049,(R (R Z7838 u55 55) u119 119),Z3049,Z3049⟩⟩,⟨⟨Z308,Z4758,Z308,Z308⟩,⟨(R u25 Z1485 25),Z5870,(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨(R u48 Z2254 48),(R (R Z7091 u55 55) u119 119),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z634,Z5100,Z634,Z634⟩,⟨(R u96 Z1655 96),(R (R Z6334 u55 55) u119 119),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2437 112),(R (R Z7475 u55 55) u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3515⟩,⟨⟨Z969,Z5309,Z969,Z969⟩,⟨Z1859,(R (R Z6696 u55 55) u119 119),Z1859,Z1859⟩,⟨(R u49 Z2698 49),(R Z7624 u122 122),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3810⟩⟩,⟨⟨⟨Z181,Z4291,Z181,Z181⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z5707,(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨(R u48 Z2048 48),Z6963,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3109⟩,⟨⟨(R Z349 u69 69),Z4863,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u96 Z1546 96),Z5992,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2315,Z7146,Z2315,Z2315⟩,Z3337⟩,⟨⟨Z695,Z5146,Z695,Z695⟩,⟨Z1751,Z6412,Z1751,Z1751⟩,⟨(R u112 Z2482 112),Z7493,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3617⟩,⟨⟨Z1016,Z5371,Z1016,Z1016⟩,⟨Z1894,Z6779,Z1894,Z1894⟩,⟨Z2776,Z7747,Z2776,Z2776⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4399,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R Z1359 u74 74) u122 122),Z5751,(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨(R u105 (R (R Z2131 u73 73) u97 97) 105),(R (R Z7005 u55 55) u119 119),(R u105 (R (R Z2131 u73 73) u97 97) 105),(R u105 (R (R Z2131 u73 73) u97 97) 105)⟩,(R Z3152 u117 117)⟩,⟨⟨Z403,Z4939,Z403,Z403⟩,⟨(R u32 Z1578 32),Z6052,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2360 48),(R Z7170 u122 122),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3412⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5211,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1791 u3 3) u51 51),(R Z6560 u122 122),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u113 Z2558 113),Z7538,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3656⟩,⟨⟨(R u85 Z1070 85),Z5436,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1950,Z6813,Z1950,Z1950⟩,⟨(R Z2890 u119 119),(R (R Z7772 u55 55) u119 119),(R Z2890 u119 119),(R Z2890 u119 119)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4071,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1137,Z5581,Z1137,Z1137⟩,⟨Z1975,(R (R Z6880 u55 55) u119 119),Z1975,Z1975⟩,⟨Z3028,(R (R Z7808 u55 55) u119 119),Z3028,Z3028⟩⟩,⟨⟨Z291,Z4619,Z291,Z291⟩,⟨(R u96 Z1444 96),Z5834,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u75 Z2224 75),(R Z7034 u122 122),(R u75 Z2224 75),(R u75 Z2224 75)⟩,(R Z3236 u55 55)⟩,⟨⟨Z565,Z5067,Z565,Z565⟩,⟨(R u32 Z1642 32),(R (R Z6154 u55 55) u119 119),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2407 48),(R Z7450 u122 122),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3491⟩,⟨⟨(R Z931 u81 81),Z5272,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1844,(R Z6620 u122 122),Z1844,Z1844⟩,⟨Z2671,Z7600,Z2671,Z2671⟩,Z3763⟩⟩,⟨⟨⟨Z158,Z4167,Z158,Z158⟩,⟨(R u32 Z1221 32),Z5669,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2026 u119 119),Z6937,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z3054,(R (R (R Z7843 u55 55) u119 119) u122 122),Z3054,Z3054⟩⟩,⟨⟨(R Z322 u3 3),Z4774,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u85 Z1507 85),Z5879,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2269 112),Z7131,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3320⟩,⟨⟨(R Z643 u9 9),Z5116,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6365,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2468 48),(R (R Z7479 u55 55) u119 119),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3533⟩,⟨⟨(R Z983 u81 81),Z5337,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1866,Z6718,Z1866,Z1866⟩,⟨Z2742,(R Z7631 u122 122),Z2742,Z2742⟩,Z3826⟩⟩,⟨⟨⟨Z185,Z4319,Z185,Z185⟩,⟨Z1307,Z5715,Z1307,Z1307⟩,⟨(R u112 Z2064 112),(R Z6968 u122 122),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3119⟩,⟨⟨Z354,Z4879,Z354,Z354⟩,⟨(R u96 Z1556 96),Z6006,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u105 Z2332 105),Z7150,(R u105 Z2332 105),(R u105 Z2332 105)⟩,Z3352⟩,⟨⟨Z721,Z5164,Z721,Z721⟩,⟨Z1758,(R (R Z6434 u55 55) u119 119),Z1758,Z1758⟩,⟨(R u112 Z2487 112),Z7522,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3632⟩,⟨⟨Z1024,Z5380,Z1024,Z1024⟩,⟨(R (R Z1919 u69 69) u97 97),Z6788,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2780,Z7758,Z2780,Z2780⟩,Z3863⟩⟩,⟨⟨⟨Z257,Z4431,Z257,Z257⟩,⟨(R u25 Z1375 25),Z5765,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨Z2136,Z7010,Z2136,Z2136⟩,(R Z3157 u117 117)⟩,⟨⟨(R u10 Z472 10),Z5001,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u96 Z1599 96),Z6080,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2364 48),Z7403,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3432⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5230,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1800,Z6570,Z1800,Z1800⟩,⟨(R u113 Z2605 113),Z7544,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3663⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5459,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1955,Z6840,Z1955,Z1955⟩,⟨(R u113 (R u105 Z2933 105) 113),Z7782,(R u113 (R u105 Z2933 105) 113),(R u113 (R u105 Z2933 105) 113)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z4115,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u85 Z1175 85),Z5597,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1990,Z6891,Z1990,Z1990⟩,⟨Z3032,(R (R Z7813 u55 55) u119 119),Z3032,Z3032⟩⟩,⟨⟨(R Z295 u69 69),Z4671,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1451 96),Z5852,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u105 (R u75 Z2230 75) 105),Z7072,(R u105 (R u75 Z2230 75) 105),(R u105 (R u75 Z2230 75) 105)⟩,Z3264⟩,⟨⟨(R Z617 u74 74),Z5071,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1647 96),Z6166,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2429 112),Z7456,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3498⟩,⟨⟨Z936,Z5288,Z936,Z936⟩,⟨Z1848,(R (R Z6658 u55 55) u119 119),Z1848,Z1848⟩,⟨Z2675,(R (R Z7608 u55 55) u119 119),Z2675,Z2675⟩,Z3769⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4191,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u96 Z1236 96),Z5684,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2030,(R Z6943 u122 122),Z2030,Z2030⟩,⟨Z3098,Z7848,Z3098,Z3098⟩⟩,⟨⟨Z333,Z4816,Z333,Z333⟩,⟨(R u32 Z1520 32),Z5951,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2279 112),Z7135,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3324⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5137,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1723,Z6380,Z1723,Z1723⟩,⟨(R u112 Z2474 112),(R (R (R Z7483 u55 55) u119 119) u122 122),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3557⟩,⟨⟨(R Z988 u81 81),Z5353,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1870,Z6730,Z1870,Z1870⟩,⟨Z2749,(R (R Z7737 u55 55) u119 119),Z2749,Z2749⟩,Z3830⟩⟩,⟨⟨⟨Z189,Z4355,Z189,Z189⟩,⟨(R u25 (R u10 Z1317 10) 25),Z5738,(R u25 (R u10 Z1317 10) 25),(R u25 (R u10 Z1317 10) 25)⟩,⟨(R u112 Z2071 112),Z6996,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R Z3126 u57 57)⟩,⟨⟨Z377,Z4903,Z377,Z377⟩,⟨(R u96 Z1560 96),(R (R Z6016 u55 55) u119 119),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u105 Z2339 105),Z7161,(R u105 Z2339 105),(R u105 Z2339 105)⟩,Z3380⟩,⟨⟨Z739,Z5184,Z739,Z739⟩,⟨(R Z1762 u97 97),Z6534,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2508 113),(R Z7528 u122 122),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3639⟩,⟨⟨Z1030,Z5394,Z1030,Z1030⟩,⟨Z1924,Z6792,Z1924,Z1924⟩,⟨(R Z2784 u117 117),Z7762,(R Z2784 u117 117),(R Z2784 u117 117)⟩,Z3869⟩⟩,⟨⟨⟨Z267,Z4459,Z267,Z267⟩,⟨(R u75 Z1403 75),Z5785,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R Z2157 u41 41),Z7014,(R Z2157 u41 41),(R Z2157 u41 41)⟩,Z3166⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z5028,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R u96 Z1603 96),(R Z6092 u122 122),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2378 112),(R Z7408 u122 122),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3437⟩,⟨⟨Z883,Z5257,Z883,Z883⟩,⟨(R Z1814 u97 97),Z6580,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R Z2626 u119 119),(R (R Z7557 u55 55) u119 119),(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z3672⟩,⟨⟨Z1114,Z5501,Z1114,Z1114⟩,⟨Z1959,Z6848,Z1959,Z1959⟩,⟨Z2962,(R (R Z7787 u55 55) u119 119),Z2962,Z2962⟩,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4131,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1188 85),Z5624,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2007,Z6896,Z2007,Z2007⟩,⟨Z3043,Z7817,Z3043,Z3043⟩⟩,⟨⟨Z299,Z4723,Z299,Z299⟩,⟨(R u96 Z1458 96),Z5866,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2247 48),(R (R Z7078 u55 55) u119 119),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z622,Z5078,Z622,Z622⟩,⟨(R u96 Z1651 96),Z6318,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2433 112),Z7460,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3505⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5303,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1854,Z6672,Z1854,Z1854⟩,⟨Z2679,(R (R Z7619 u55 55) u119 119),Z2679,Z2679⟩,Z3794⟩⟩,⟨⟨⟨Z174,Z4263,Z174,Z174⟩,⟨(R u96 Z1244 96),Z5702,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2041 48),Z6951,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R Z3104 u122 122)⟩,⟨⟨Z344,Z4854,Z344,Z344⟩,⟨(R u32 Z1532 32),Z5974,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2286 112),Z7140,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3328⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5141,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R (R Z1736 u2 2) u50 50),Z6396,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2478 112),(R Z7487 u122 122),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3613⟩,⟨⟨Z999,Z5363,Z999,Z999⟩,⟨Z1881,Z6742,Z1881,Z1881⟩,⟨(R Z2759 u50 50),Z7743,(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3847⟩⟩,⟨⟨⟨Z193,Z4379,Z193,Z193⟩,⟨(R (R Z1355 u89 89) u122 122),Z5746,(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨(R u105 Z2110 105),Z7000,(R u105 Z2110 105),(R u105 Z2110 105)⟩,Z3132⟩,⟨⟨Z386,Z4916,Z386,Z386⟩,⟨(R u32 Z1574 32),Z6042,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2350 48),Z7166,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3392⟩,⟨⟨(R u75 Z767 75),Z5192,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R Z1786 u51 51),Z6546,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u113 Z2551 113),Z7533,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3647⟩,⟨⟨Z1038,Z5414,Z1038,Z1038⟩,⟨Z1943,(R Z6803 u122 122),Z1943,Z1943⟩,⟨Z2866,(R Z7766 u122 122),Z2866,Z2866⟩,Z3874⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4527,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u32 Z1419 32),Z5794,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2189,(R Z7024 u122 122),Z2189,Z2189⟩,(R Z3205 u122 122)⟩,⟨⟨(R u75 Z556 75),Z5058,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u96 Z1607 96),Z6110,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2388 112),Z7414,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3446⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5261,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1820,(R (R Z6588 u55 55) u119 119),Z1820,Z1820⟩,⟨Z2647,(R (R Z7563 u55 55) u119 119),Z2647,Z2647⟩,Z3716⟩,⟨⟨(R u85 Z1125 85),Z5511,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1966,(R (R Z6859 u55 55) u119 119),Z1966,Z1966⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z7791 u55 55) u119 119) u122 122),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),Z4043,(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,⟨(R u85 Z1130 85),Z5562,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1972,(R (R Z6874 u55 55) u119 119),Z1972,Z1972⟩,⟨Z3009,(R (R Z7804 u55 55) u119 119),Z3009,Z3009⟩⟩,⟨⟨Z288,Z4583,Z288,Z288⟩,⟨(R u32 Z1431 32),Z5825,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u105 Z2218 105),Z7030,(R u105 Z2218 105),(R u105 Z2218 105)⟩,Z3211⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z5064,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u32 Z1632 32),Z6146,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2404 48),Z7447,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3465⟩,⟨⟨Z927,Z5266,Z927,Z927⟩,⟨Z1834,(R (R Z6614 u55 55) u119 119),Z1834,Z1834⟩,⟨Z2661,(R (R Z7593 u55 55) u119 119),Z2661,Z2661⟩,Z3760⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4155,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨(R u32 Z1216 32),Z5658,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2021,Z6932,Z2021,Z2021⟩,⟨Z3050,(R (R Z7839 u55 55) u119 119),Z3050,Z3050⟩⟩,⟨⟨Z309,Z4763,Z309,Z309⟩,⟨(R u85 Z1500 85),Z5871,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2259 48),(R (R Z7103 u55 55) u119 119),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3317⟩,⟨⟨Z638,Z5104,Z638,Z638⟩,⟨(R u96 Z1656 96),(R (R Z6335 u55 55) u119 119),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2456 48),(R Z7476 u122 122),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3527⟩,⟨⟨Z972,Z5330,Z972,Z972⟩,⟨Z1860,(R (R Z6698 u55 55) u119 119),Z1860,Z1860⟩,⟨Z2734,(R (R (R Z7627 u55 55) u119 119) u122 122),Z2734,Z2734⟩,Z3813⟩⟩,⟨⟨⟨Z182,Z4299,Z182,Z182⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z5712,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨(R u48 Z2050 48),Z6965,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3113⟩,⟨⟨(R Z350 u69 69),Z4864,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1547 96),Z5994,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u105 Z2326 105),Z7147,(R u105 Z2326 105),(R u105 Z2326 105)⟩,Z3339⟩,⟨⟨Z705,Z5147,Z705,Z705⟩,⟨Z1753,Z6414,Z1753,Z1753⟩,⟨(R u112 Z2483 112),(R (R Z7497 u55 55) u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3618⟩,⟨⟨Z1017,Z5372,Z1017,Z1017⟩,⟨Z1896,Z6780,Z1896,Z1896⟩,⟨Z2777,(R (R Z7755 u55 55) u119 119),Z2777,Z2777⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4415,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1360,Z5752,Z1360,Z1360⟩,⟨(R u105 (R (R Z2133 u73 73) u97 97) 105),(R Z7006 u122 122),(R u105 (R (R Z2133 u73 73) u97 97) 105),(R u105 (R (R Z2133 u73 73) u97 97) 105)⟩,(R Z3153 u117 117)⟩,⟨⟨Z404,Z4942,Z404,Z404⟩,⟨(R u32 Z1579 32),Z6062,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2361 48),Z7398,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3417⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5217,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1796,Z6564,Z1796,Z1796⟩,⟨(R Z2574 u122 122),Z7540,(R Z2574 u122 122),(R Z2574 u122 122)⟩,Z3658⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5440,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1951,(R (R Z6814 u55 55) u119 119),Z1951,Z1951⟩,⟨(R Z2891 u119 119),(R Z7773 u122 122),(R Z2891 u119 119),(R Z2891 u119 119)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4079,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1140,Z5583,Z1140,Z1140⟩,⟨Z1976,(R Z6881 u122 122),Z1976,Z1976⟩,⟨Z3029,(R Z7809 u122 122),Z3029,Z3029⟩⟩,⟨⟨Z292,Z4643,Z292,Z292⟩,⟨(R u96 Z1445 96),Z5836,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u105 Z2226 105),(R Z7035 u122 122),(R u105 Z2226 105),(R u105 Z2226 105)⟩,Z3250⟩,⟨⟨(R Z590 u11 11),Z5068,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1644 96),(R (R Z6156 u55 55) u119 119),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2410 48),Z7451,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3493⟩,⟨⟨(R Z932 u81 81),Z5274,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1845,Z6624,Z1845,Z1845⟩,⟨Z2672,(R (R Z7601 u55 55) u119 119),Z2672,Z2672⟩,Z3764⟩⟩,⟨⟨⟨Z159,Z4171,Z159,Z159⟩,⟨(R u96 Z1229 96),Z5671,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2027 u119 119),Z6940,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z3066,(R (R Z7844 u55 55) u119 119),Z3066,Z3066⟩⟩,⟨⟨(R Z323 u3 3),Z4779,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u85 Z1512 85),Z5930,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2273 112),Z7132,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3321⟩,⟨⟨(R Z644 u9 9),Z5117,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6366,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2471 48),(R Z7480 u122 122),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3534⟩,⟨⟨(R Z984 u81 81),Z5342,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1867,Z6722,Z1867,Z1867⟩,⟨Z2743,Z7733,Z2743,Z2743⟩,Z3827⟩⟩,⟨⟨⟨Z186,Z4327,Z186,Z186⟩,⟨(R u25 (R u10 Z1310 10) 25),Z5716,(R u25 (R u10 Z1310 10) 25),(R u25 (R u10 Z1310 10) 25)⟩,⟨(R u112 Z2065 112),Z6992,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3120⟩,⟨⟨Z356,Z4880,Z356,Z356⟩,⟨(R u96 Z1557 96),Z6008,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u105 Z2333 105),Z7151,(R u105 Z2333 105),(R u105 Z2333 105)⟩,Z3357⟩,⟨⟨(R Z723 u74 74),Z5167,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R Z1759 u97 97),(R (R Z6436 u55 55) u119 119),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2500 49),Z7523,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3633⟩,⟨⟨Z1025,Z5381,Z1025,Z1025⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R Z6789 u55 55) u119 119),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R Z2781 u117 117),(R (R Z7759 u55 55) u119 119),(R Z2781 u117 117),(R Z2781 u117 117)⟩,Z3864⟩⟩,⟨⟨⟨Z261,Z4435,Z261,Z261⟩,⟨(R u75 Z1394 75),Z5781,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2150,Z7011,Z2150,Z2150⟩,Z3158⟩,⟨⟨(R u10 Z475 10),Z5002,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u96 Z1600 96),Z6084,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2375 112),Z7405,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3433⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5237,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1801,Z6571,Z1801,Z1801⟩,⟨(R u113 Z2615 113),Z7545,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3665⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5480,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1956,Z6842,Z1956,Z1956⟩,⟨(R u113 (R u105 Z2936 105) 113),(R (R Z7783 u55 55) u119 119),(R u113 (R u105 Z2936 105) 113),(R u113 (R u105 Z2936 105) 113)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4119,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1177 85),Z5603,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1995,Z6892,Z1995,Z1995⟩,⟨Z3035,(R (R Z7814 u55 55) u119 119),Z3035,Z3035⟩⟩,⟨⟨(R Z296 u69 69),Z4687,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1452 96),Z5859,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u105 (R u75 Z2231 75) 105),Z7073,(R u105 (R u75 Z2231 75) 105),(R u105 (R u75 Z2231 75) 105)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z618,Z5072,Z618,Z618⟩,⟨(R u96 Z1648 96),Z6294,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2430 112),(R (R Z7457 u55 55) u119 119),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3500⟩,⟨⟨Z941,Z5289,Z941,Z941⟩,⟨Z1851,(R (R Z6659 u55 55) u119 119),Z1851,Z1851⟩,⟨Z2676,(R Z7609 u122 122),Z2676,Z2676⟩,Z3771⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4199,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1238 96),Z5686,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2035 48),Z6944,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z3099 u122 122),(R (R (R Z7849 u55 55) u119 119) u122 122),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨Z334,Z4828,Z334,Z334⟩,⟨(R u32 Z1521 32),Z5954,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2280 112),Z7136,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3325⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5138,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R Z1733 u50 50),Z6382,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u112 Z2475 112),(R (R Z7484 u55 55) u119 119),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3559⟩,⟨⟨Z989,Z5359,Z989,Z989⟩,⟨Z1871,Z6738,Z1871,Z1871⟩,⟨Z2750,(R Z7738 u122 122),Z2750,Z2750⟩,Z3831⟩⟩,⟨⟨⟨Z190,Z4363,Z190,Z190⟩,⟨(R u10 Z1324 10),Z5743,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u112 Z2073 112),(R (R Z6997 u55 55) u119 119),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R Z3127 u57 57)⟩,⟨⟨Z378,Z4904,Z378,Z378⟩,⟨(R u96 Z1561 96),(R Z6020 u122 122),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u105 Z2340 105),Z7162,(R u105 Z2340 105),(R u105 Z2340 105)⟩,Z3384⟩,⟨⟨(R Z746 u11 11),Z5185,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R Z1763 u97 97),Z6535,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2512 113),Z7529,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3641⟩,⟨⟨Z1031,Z5410,Z1031,Z1031⟩,⟨Z1930,Z6796,Z1930,Z1930⟩,⟨(R Z2785 u117 117),(R (R (R Z7763 u55 55) u119 119) u122 122),(R Z2785 u117 117),(R Z2785 u117 117)⟩,Z3870⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4463,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨Z1404,Z5786,Z1404,Z1404⟩,⟨(R u105 Z2164 105),Z7015,(R u105 Z2164 105),(R u105 Z2164 105)⟩,Z3175⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z5053,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨(R u96 Z1604 96),Z6096,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2385 112),Z7409,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3439⟩,⟨⟨Z894,Z5258,Z894,Z894⟩,⟨(R Z1815 u97 97),Z6582,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2628,(R Z7558 u122 122),Z2628,Z2628⟩,Z3675⟩,⟨⟨(R Z1119 u21 21),Z5505,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1960,(R (R Z6852 u55 55) u119 119),Z1960,Z1960⟩,⟨Z2965,(R Z7788 u122 122),Z2965,Z2965⟩,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4135,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨Z1191,Z5629,Z1191,Z1191⟩,⟨Z2010,(R (R Z6897 u55 55) u119 119),Z2010,Z2010⟩,⟨Z3045,(R (R Z7833 u55 55) u119 119),Z3045,Z3045⟩⟩,⟨⟨Z300,Z4741,Z300,Z300⟩,⟨Z1466,Z5867,Z1466,Z1466⟩,⟨(R u48 Z2248 48),(R Z7079 u122 122),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z628,Z5083,Z628,Z628⟩,⟨(R u96 Z1652 96),Z6325,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2434 112),(R (R Z7464 u55 55) u119 119),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3506⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5304,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1856,(R (R Z6676 u55 55) u119 119),Z1856,Z1856⟩,⟨Z2680,(R Z7620 u122 122),Z2680,Z2680⟩,Z3797⟩⟩,⟨⟨⟨Z178,Z4275,Z178,Z178⟩,⟨(R u96 Z1245 96),Z5704,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2044 48),(R (R Z6955 u55 55) u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3105⟩,⟨⟨Z346,Z4859,Z346,Z346⟩,⟨(R u32 Z1533 32),Z5978,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2287 112),(R (R Z7141 u55 55) u119 119),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3331⟩,⟨⟨Z671,Z5143,Z671,Z671⟩,⟨(R (R Z1737 u2 2) u50 50),Z6398,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2479 112),Z7488,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3614⟩,⟨⟨Z1005,Z5368,Z1005,Z1005⟩,⟨Z1887,Z6743,Z1887,Z1887⟩,⟨Z2771,(R (R Z7744 u55 55) u119 119),Z2771,Z2771⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4387,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R Z1356 u74 74) u89 89) u122 122),Z5747,(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R (R Z1356 u74 74) u89 89) u122 122)⟩,⟨(R u105 Z2115 105),Z7001,(R u105 Z2115 105),(R u105 Z2115 105)⟩,Z3138⟩,⟨⟨Z391,Z4926,Z391,Z391⟩,⟨(R u32 Z1575 32),Z6046,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2351 48),(R (R (R Z7167 u55 55) u119 119) u122 122),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3394⟩,⟨⟨(R u75 Z768 75),Z5197,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R Z1787 u3 3),Z6548,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u113 Z2552 113),Z7534,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3649⟩,⟨⟨Z1039,Z5415,Z1039,Z1039⟩,⟨Z1945,Z6808,Z1945,Z1945⟩,⟨Z2878,Z7768,Z2878,Z2878⟩,Z3875⟩⟩,⟨⟨⟨Z284,Z4535,Z284,Z284⟩,⟨(R u32 Z1420 32),Z5801,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2206,Z7026,Z2206,Z2206⟩,(R Z3206 u122 122)⟩,⟨⟨(R u75 Z557 75),Z5060,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1608 96),Z6114,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2389 112),Z7418,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3447⟩,⟨⟨Z920,Z5262,Z920,Z920⟩,⟨Z1821,(R Z6592 u122 122),Z1821,Z1821⟩,⟨Z2648,Z7588,Z2648,Z2648⟩,Z3719⟩,⟨⟨(R u85 Z1126 85),Z5524,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1967,(R Z6860 u122 122),Z1967,Z1967⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7792 u55 55) u119 119),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4011⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28254 ok28254)
