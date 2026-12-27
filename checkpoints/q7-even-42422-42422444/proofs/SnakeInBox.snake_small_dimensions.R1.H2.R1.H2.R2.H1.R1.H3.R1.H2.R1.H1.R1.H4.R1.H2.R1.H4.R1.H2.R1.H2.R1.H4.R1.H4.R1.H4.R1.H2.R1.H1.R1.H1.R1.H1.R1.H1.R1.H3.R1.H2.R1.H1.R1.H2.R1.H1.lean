import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s31344 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3440993) (lf 1044925280483311652) (lf 548875)) (node (lf 3154485259) (lf 7896044218846057807900) (lf 3154485259) (lf 3154485259)) (node (lf 14027448519) (lf 9530515470) (lf 14027448519) (lf 14027448519)) (node (lf 2007283) (lf 76973061914636) (lf 2007283) (lf 2007283))) (node (node (lf 6346382602072256233604) (lf 1080943082922860560) (lf 1044943972449714246) (lf 6346382602072256233604)) (node (lf 133053390700690) (lf 8855274917277769089064) (lf 133053390700690) (lf 133053390700690)) (node (lf 1761367) (lf 1044925284308811812) (lf 1761367) (lf 1761367)) (node (lf 9445854497302812229816) (lf 9224047654872394416142) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 963870386419859607) (lf 1117002666804314179) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4094074909) (lf 9371909855430677545006) (lf 4094074909) (lf 4094074909)) (node (lf 16846151899) (lf 17248977012) (lf 16846151899) (lf 16846151899)) (node (lf 3260675) (lf 135247849275412) (lf 3260675) (lf 3260675))) (node (node (lf 1319071) (lf 8043483061248158040088) (lf 1319071) (lf 1319071)) (node (lf 12027664488512367419458) (lf 9372063014101892137072) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 876611) (lf 1044909887320522760) (lf 876611) (lf 876611)) (node (lf 3424553) (lf 1044917583901917206) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1188989885655154697) (lf 3309933) (lf 137449960325156) (lf 1188989885655154697)) (node (lf 97318390243469) (lf 6862945487022662680606) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436416017) (lf 10805084180) (lf 5436416017) (lf 5436416017)) (node (lf 139104664576213) (lf 9076545758776975998988) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 96216999387275) (lf 1144000075715338268) (lf 1126015363751706706) (lf 96216999387275)) (node (lf 1499191) (lf 9372080988917983051816) (lf 1499191) (lf 1499191)) (node (lf 135804250415255) (lf 17248337958) (lf 135804250415255) (lf 135804250415255)) (node (lf 9372081034555501134010) (lf 9530015758) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 50029859676187) (lf 1135039055815114819) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341791) (lf 7896161326730020814902) (lf 4228341791) (lf 4228341791)) (node (lf 14832853149) (lf 76974940848136) (lf 14832853149) (lf 14832853149)) (node (lf 3178765) (lf 1098969576328445972) (lf 3178765) (lf 3178765))) (node (node (lf 810742502202318980) (lf 8043618169236979400728) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 48933166964805) (lf 88519813398536) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781959) (lf 9076842994153359736840) (lf 16577781959) (lf 16577781959)) (node (lf 3359035) (lf 134150485868566) (lf 3359035) (lf 3359035)))) (node (node (node (lf 900812294652502148) (lf 3309943) (lf 11140956198) (lf 900812294652502148)) (node (lf 96768768655502) (lf 7379535385880762466334) (lf 96768768655502) (lf 96768768655502)) (node (lf 1522266157712302146) (lf 137449758998548) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 69827109511255) (lf 115458116829196) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 114908697059469) (lf 1134999473396146216) (lf 114908697059469) (lf 114908697059469)) (node (lf 9076653869361651826838) (lf 9371864818334892130348) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401673) (lf 134151224066116) (lf 5973401673) (lf 5973401673)) (node (lf 139104664395965) (lf 9224317870850037137422) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85837127537679366701088780) (lf 7895918111459421437968) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516157) (lf 9150566947541339553850) (lf 516157) (lf 516157)) (node (lf 14967070935) (lf 747672307484491784) (lf 14967070935) (lf 14967070935)) (node (lf 3211543) (lf 14093533204) (lf 3211543) (lf 3211543))) (node (node (lf 126455515512999) (lf 7600770212876601507868) (lf 126455515512999) (lf 126455515512999)) (node (lf 119310502125705) (lf 88520081489932) (lf 119310502125705) (lf 119310502125705)) (node (lf 136904835670185) (lf 639588120148426764) (lf 136904835670185) (lf 136904835670185)) (node (lf 3211591) (lf 557082) (lf 3211591) (lf 3211591)))) (node (node (node (lf 42334217805837) (lf 3359103) (lf 1108000964973576260) (lf 42334217805837)) (node (lf 16174686383) (lf 8855419026968287068190) (lf 16174686383) (lf 16174686383)) (node (lf 64327135158293) (lf 108862456250394) (lf 64327135158293) (lf 64327135158293)) (node (lf 9372063017957968363734) (lf 891790796242714638) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1243039680132513813) (lf 954858784151855150) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12416524441) (lf 8043618181331607306286) (lf 12416524441) (lf 12416524441)) (node (lf 16711885001) (lf 1157562556476244038) (lf 16711885001) (lf 16711885001)) (node (lf 1153061708849987774) (lf 82467935666196) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 52231030431767) (lf 8043618164838932889616) (lf 52231030431767) (lf 52231030431767)) (node (lf 1515681) (lf 9372081006510169096264) (lf 1515681) (lf 1515681)) (node (lf 106390194915959185433296928) (lf 891787497707880456) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3359007) (lf 945838390623027222) (lf 3359007) (lf 3359007))) (node (node (lf 101716168335525) (lf 8043555121041219354652) (lf 101716168335525) (lf 101716168335525)) (node (lf 119860593524874) (lf 1125988426924900364) (lf 119860593524874) (lf 119860593524874)) (node (lf 68727060930637) (lf 1125976880844013580) (lf 68727060930637) (lf 68727060930637)) (node (lf 3195219) (lf 1126015363751493658) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1204363) (lf 3539297) (lf 1107975676206022692) (lf 1204363)) (node (lf 1342104577880981514) (lf 9297996768450533867548) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 13893165199) (lf 1125988427059118094) (lf 13893165199) (lf 13893165199)) (node (lf 16846315731) (lf 1125976880844062732) (lf 16846315731) (lf 16846315731))) (node (node (lf 7527046286980775231620) (lf 711652308504789016) (lf 1107994367904022598) (lf 7527046286980775231620)) (node (lf 64324987297813) (lf 7822320299542938452008) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426781003847) (lf 17248321572) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827377979499) (lf 945833992576516110) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 31337759301641) (lf 1135019264605519939) (lf 31337759301641) (lf 31337759301641)) (node (lf 8389107741) (lf 9372080992216517935150) (lf 8389107741) (lf 8389107741)) (node (lf 6241869901) (lf 1157560360539963508) (lf 6241869901) (lf 6241869901)) (node (lf 3326211) (lf 891802890870751252) (lf 3326211) (lf 3326211))) (node (node (lf 1351717) (lf 8043492068447412797464) (lf 1351717) (lf 1351717)) (node (lf 1468220762757849154) (lf 10805583892) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1990885) (lf 7748524298456525225992) (lf 1990885) (lf 1990885)) (node (lf 3162411) (lf 1107967979624628246) (lf 3162411) (lf 3162411)))) (node (node (node (lf 92918464454789) (lf 3441009) (lf 91266713419814) (lf 92918464454789)) (node (lf 96768634421388) (lf 7527046288075924013086) (lf 96768634421388) (lf 96768634421388)) (node (lf 16174948559) (lf 141301337702420) (lf 16174948559) (lf 16174948559)) (node (lf 136905641074869) (lf 1098955282677530636) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 927828394321764490) (lf 900806791725080606) (lf 15570141288) (lf 927828394321764490)) (node (lf 11437512784544570728470) (lf 9150368781461153497132) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 135804116164807) (lf 108862456250436) (lf 135804116164807) (lf 135804116164807)) (node (lf 9372076526007534436538) (lf 7748524301755060109326) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 32437673615371) (lf 7379382255796850196496) (lf 32437673615371) (lf 32437673615371)) (node (lf 4228243487) (lf 9372062982216054931510) (lf 4228243487) (lf 4228243487)) (node (lf 16980353229) (lf 5534662808028219293704) (lf 16980353229) (lf 16980353229)) (node (lf 3211535) (lf 7248314388) (lf 3211535) (lf 3211535))) (node (node (lf 1026919682631049348) (lf 9298059816646293913624) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 57730333745223) (lf 1044923633363648520) (lf 57730333745223) (lf 57730333745223)) (node (lf 1908841) (lf 1125974681821478920) (lf 1908841) (lf 1908841)) (node (lf 3440961) (lf 11006148634) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1812045835) (lf 3449251) (lf 9224480013630762303526) (lf 1812045835)) (node (lf 3288719405) (lf 8043618172535514284062) (lf 3288719405) (lf 3288719405)) (node (lf 120410819158163) (lf 88520752922646) (lf 120410819158163) (lf 120410819158163)) (node (lf 1684415537923154006) (lf 127552744914956) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 7674638256168252850312) (lf 918828887084392492) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3825639449) (lf 9150548925446248644652) (lf 3825639449) (lf 3825639449)) (node (lf 8120901717) (lf 137449758998596) (lf 8120901717) (lf 8120901717)) (node (lf 1153060609606779068) (lf 9076842997451894620174) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 120957017759884) (lf 7379454313390888255504) (lf 120957017759884) (lf 120957017759884)) (node (lf 1056831) (lf 9372026955618059157562) (lf 1056831) (lf 1056831)) (node (lf 14967038159) (lf 1044909887320129544) (lf 14967038159) (lf 14967038159)) (node (lf 3424537) (lf 1099005860212703252) (lf 3424537) (lf 3424537))) (node (node (lf 26940786663461) (lf 8855148809891132719132) (lf 26940786663461) (lf 26940786663461)) (node (lf 1044953874766045382) (lf 88520081833996) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 9150634525732254580904) (lf 9224011624975863758860) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3375433) (lf 945864778902454298) (lf 3375433) (lf 3375433)))) (node (node (node (lf 95117487743115) (lf 3539327) (lf 884804) (lf 95117487743115)) (node (lf 11879653521) (lf 9372026940224896368670) (lf 11879653521) (lf 11879653521)) (node (lf 64327135043605) (lf 127554154201114) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372063017957162926262) (lf 9529622542) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 47832447000599) (lf 1116988373153112110) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094124059) (lf 7896107279136445759534) (lf 4094124059) (lf 4094124059)) (node (lf 67626206978131) (lf 141301337915474) (lf 67626206978131) (lf 67626206978131)) (node (lf 1056889) (lf 10066509844) (lf 1056889) (lf 1056889))) (node (node (lf 105014031999119) (lf 8043681215233716191248) (lf 105014031999119) (lf 105014031999119)) (node (lf 2105505) (lf 9372081008709192351820) (lf 2105505) (lf 2105505)) (node (lf 2105567) (lf 9127018504) (lf 2105567) (lf 2105567)) (node (lf 3178789) (lf 1107967979624284182) (lf 3178789) (lf 3178789))) (node (node (lf 128104984289447) (lf 7379481341585722294300) (lf 128104984289447) (lf 128104984289447)) (node (lf 1679437) (lf 88520215707662) (lf 1679437) (lf 1679437)) (node (lf 13429788193594314407980) (lf 7305586270103599759372) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3342675) (lf 884762) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 11074117765) (lf 3260771) (lf 8560235096289913225252) (lf 11074117765)) (node (lf 1342130966965370890) (lf 9371864809538799108124) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 1712209) (lf 2214805524) (lf 1712209) (lf 1712209)) (node (lf 68727597867093) (lf 90169349013516) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 25840603766799) (lf 927825091357073432) (lf 137452242026566) (lf 25840603766799)) (node (lf 12416622757) (lf 8855364989270316662824) (lf 12416622757) (lf 12416622757)) (node (lf 65426780905495) (lf 891803996489564198) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827243499579) (lf 738668408778031118) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 84628054252200188107194376) (lf 1080977167783411779) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16980091067) (lf 9371864822732938641460) (lf 16980091067) (lf 16980091067)) (node (lf 8389369941) (lf 630578715964833800) (lf 8389369941) (lf 8389369941)) (node (lf 3482023) (lf 11006148628) (lf 3482023) (lf 3482023))) (node (node (lf 160531650773029) (lf 7379472332187444281368) (lf 160531650773029) (lf 160531650773029)) (node (lf 127008023109831) (lf 88519813005320) (lf 127008023109831) (lf 127008023109831)) (node (lf 133056612319460) (lf 9002902895471056437256) (lf 133056612319460) (lf 133056612319460)) (node (lf 3309867) (lf 945838392368316438) (lf 3309867) (lf 3309867)))) (node (node (node (lf 110512261111941) (lf 3539313) (lf 891803992932794406) (lf 110512261111941)) (node (lf 1433647) (lf 7822203200455068467230) (lf 1433647) (lf 1433647)) (node (lf 14027432081) (lf 141302814277652) (lf 14027432081) (lf 14027432081)) (node (lf 134705544077493) (lf 8560181039900245147660) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1187857) (lf 981871586225709086) (lf 137454523727976) (lf 1187857)) (node (lf 101717107859607) (lf 8043618180232095678508) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571270) (lf 127554154201156) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727732019261) (lf 9002902898769591320590) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10404369013426366930954) (lf 6862891436130552741904) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12819325087) (lf 8043699252721969889338) (lf 12819325087) (lf 12819325087)) (node (lf 6376087631) (lf 7748272096877392019464) (lf 6376087631) (lf 6376087631)) (node (lf 3440913) (lf 137447141310484) (lf 3440913) (lf 3440913))) (node (node (lf 161631833489447) (lf 9372026936926361485336) (lf 161631833489447) (lf 161631833489447)) (node (lf 57729259970569) (lf 17248092168) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500509225) (lf 639588114242846732) (lf 66527500509225) (lf 66527500509225)) (node (lf 3547567) (lf 91266713174042) (lf 3547567) (lf 3547567)))) (node (node (node (lf 221195) (lf 3187075) (lf 13288128580) (lf 221195)) (node (lf 3288702993) (lf 9371783745845017919518) (lf 3288702993) (lf 3288702993)) (node (lf 1089988771796639890) (lf 141297311383574) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 140204444672215) (lf 1098955282677858316) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1728659) (lf 1135001672419401772) (lf 1728659) (lf 1728659)) (node (lf 8120639513) (lf 9150666019036560490540) (lf 8120639513) (lf 8120639513)) (node (lf 8120901657) (lf 1157552660871446598) (lf 8120901657) (lf 8120901657)) (node (lf 14093889002893577470014) (lf 1107963581578444814) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 1302559) (lf 7822194185559232315408) (lf 1302559) (lf 1302559)) (node (lf 1564849) (lf 9371864833728054919240) (lf 1564849) (lf 1564849)) (node (lf 14966972575) (lf 1107960283042840584) (lf 14966972575) (lf 14966972575)) (node (lf 3195163) (lf 137447141638164) (lf 3195163) (lf 3195163))) (node (node (lf 57727112241161) (lf 6420223628153316507676) (lf 57727112241161) (lf 57727112241161)) (node (lf 14698537165) (lf 1044923633632083980) (lf 14698537165) (lf 14698537165)) (node (lf 8255283307) (lf 76970377510924) (lf 8255283307) (lf 8255283307)) (node (lf 3539273) (lf 1098987168514752538) (lf 3539273) (lf 3539273)))) (node (node (node (lf 112709673787525) (lf 774698305241579536) (lf 16375513156) (lf 112709673787525)) (node (lf 12282405011) (lf 7895990182247599030312) (lf 12282405011) (lf 12282405011)) (node (lf 134704738771155) (lf 2105370) (lf 134704738771155) (lf 134704738771155)) (node (lf 113643749955258445950812216) (lf 675618011176157198) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1252047979033067543) (lf 900822184887869498) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16845873339) (lf 8855364992568851546158) (lf 16845873339) (lf 16845873339)) (node (lf 67626341195803) (lf 141302814310504) (lf 67626341195803) (lf 67626341195803)) (node (lf 2105593) (lf 91262015455252) (lf 2105593) (lf 2105593))) (node (node (lf 999903581619609750) (lf 7600977371862391160848) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 680003) (lf 9298239993616737894484) (lf 680003) (lf 680003)) (node (lf 2105565) (lf 747672309497905160) (lf 2105565) (lf 2105565)) (node (lf 3309861) (lf 8560027923010472411158) (lf 3309861) (lf 3309861))) (node (node (lf 101716168319113) (lf 6862999529118679597084) (lf 101716168319113) (lf 101716168319113)) (node (lf 12249124504285802504204) (lf 88520216051726) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 111225898279994892218925104) (lf 82472767504396) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3424599) (lf 16509747226) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 40133852274697) (lf 3211625) (lf 1044925280752042020) (lf 40133852274697)) (node (lf 4094009357) (lf 9298140883638609985564) (lf 4094009357) (lf 4094009357)) (node (lf 5436465169) (lf 90170758299668) (lf 5436465169) (lf 5436465169)) (node (lf 1675407239156768852) (lf 7748380185467472363532) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 43432789794827) (lf 927827290380328988) (lf 9003056058540317540434) (lf 43432789794827)) (node (lf 16443154597) (lf 8855401018067335692328) (lf 16443154597) (lf 16443154597)) (node (lf 135804250415315) (lf 91266713174049) (lf 135804250415315) (lf 135804250415315)) (node (lf 139105067032763) (lf 891790796243107854) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 7969822190145161576584) (lf 1144030862041055299) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16980091053) (lf 8855274924974350483510) (lf 16980091053) (lf 16980091053)) (node (lf 8389369885) (lf 7305541231908302716936) (lf 8389369885) (lf 8389369885)) (node (lf 3178761) (lf 945847186716147732) (lf 3178761) (lf 3178761))) (node (node (lf 95119098552453) (lf 7379508360984463310872) (lf 95119098552453) (lf 95119098552453)) (node (lf 126458200129735) (lf 738678858701897736) (lf 126458200129735) (lf 126458200129735)) (node (lf 134155989721252) (lf 9002956938666584981512) (lf 134155989721252) (lf 134155989721252)) (node (lf 3391797) (lf 127553416003606) (lf 3391797) (lf 3391797)))) (node (node (node (lf 110512261243017) (lf 3342709) (lf 9002956955159259398182) (lf 110512261243017)) (node (lf 97318524477583) (lf 8043591150937750011934) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728595) (lf 134148203487252) (lf 1728595) (lf 1728595)) (node (lf 9150688575524852891828) (lf 9076689873965052117004) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 82209907429036952849072136) (lf 900812289283219496) (lf 16778215532) (lf 82209907429036952849072136)) (node (lf 16577388711) (lf 9298059827641410191404) (lf 16577388711) (lf 16577388711)) (node (lf 9076798002144061472918) (lf 17247862852) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792889672121417788) (lf 945833994321805326) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 33537051025429) (lf 6346391609265000529936) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325175) (lf 8043744288718243676218) (lf 17114325175) (lf 17114325175)) (node (lf 8523604055) (lf 9076437670186895654920) (lf 8523604055) (lf 8523604055)) (node (lf 3178773) (lf 1098987168514752532) (lf 3178773) (lf 3178773))) (node (node (lf 127005875314855) (lf 6715326497336932417564) (lf 127005875314855) (lf 127005875314855)) (node (lf 99135754527527676485861384) (lf 725157614727577612) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 128108474212521) (lf 639588117464072204) (lf 128108474212521) (lf 128108474212521)) (node (lf 3260741) (lf 108856349327386) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1155085) (lf 3416479) (lf 1044950569250865220) (lf 1155085)) (node (lf 7583703057) (lf 8043699237328807100446) (lf 7583703057) (lf 7583703057)) (node (lf 48933972369477) (lf 90170758299674) (lf 48933972369477) (lf 48933972369477)) (node (lf 140204310323415) (lf 9224470992137856385036) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 46732801187861) (lf 837765192699297838) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622839) (lf 7379508373079091216430) (lf 16711622839) (lf 16711622839)) (node (lf 14564384921) (lf 17248600134) (lf 14564384921) (lf 14564384921)) (node (lf 1153061709118619870) (lf 137448483930126) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 34636696870927) (lf 7379508356586416799760) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548465) (lf 8855401035659521736776) (lf 1548465) (lf 1548465)) (node (lf 761937) (lf 7748308125674411048968) (lf 761937) (lf 761937)) (node (lf 3375389) (lf 1126034055449444372) (lf 3375389) (lf 3375389))) (node (node (lf 57727112224777) (lf 6420241642551826022428) (lf 57727112224777) (lf 57727112224777)) (node (lf 14698520715) (lf 17248124940) (lf 14698520715) (lf 14698520715)) (node (lf 68727060930667) (lf 76973061865484) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359055) (lf 115455969345562) (lf 3359055) (lf 3359055)))) (node (node (node (lf 95118293049477) (lf 900799095143686160) (lf 1126035154961088580) (lf 95118293049477)) (node (lf 102266796671122) (lf 7379517376979811090472) (lf 102266796671122) (lf 102266796671122)) (node (lf 1098999269854716114) (lf 90170758561828) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905775554777) (lf 8559964868217642598414) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 118209782210711) (lf 1144016568389754938) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094124085) (lf 9150539919346505515054) (lf 4094124085) (lf 4094124085)) (node (lf 138003542139091) (lf 141303619682412) (lf 138003542139091) (lf 138003542139091)) (node (lf 3195139) (lf 127550328356884) (lf 3195139) (lf 3195139))) (node (node (lf 270367) (lf 9372080975723843518480) (lf 270367) (lf 270367)) (node (lf 1459212463588810818) (lf 9150666042126304673878) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 1777825) (lf 747672312182259720) (lf 1777825) (lf 1777825)) (node (lf 3227943) (lf 747680006079299606) (lf 3227943) (lf 3227943))) (node (node (lf 8560118009301034123428) (lf 7379517370382741323804) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1695823) (lf 1044923633766301710) (lf 1695823) (lf 1695823)) (node (lf 1153054011328954544) (lf 76970377560076) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3539291) (lf 747687705345048612) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 17314627594) (lf 3473761) (lf 90167201792036) (lf 17314627594)) (node (lf 7181033517) (lf 8043618171436002656284) (lf 7181033517) (lf 7181033517)) (node (lf 14027448463) (lf 17248141326) (lf 14027448463) (lf 14027448463)) (node (lf 16846348531) (lf 9395453964) (lf 16846348531) (lf 16846348531))) (node (node (lf 7526974222789667537028) (lf 1116971880478695440) (lf 127556637229126) (lf 7526974222789667537028)) (node (lf 1482805) (lf 9150422822457658785832) (lf 1482805) (lf 1482805)) (node (lf 48934106587207) (lf 1157552658589745188) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445854497302006923448) (lf 747675606019424270) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 963870386419851410) (lf 1135017065582231619) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8389107765) (lf 9150666020136072118318) (lf 8389107765) (lf 8389107765)) (node (lf 16846119123) (lf 17248993398) (lf 16846119123) (lf 16846119123)) (node (lf 3285391) (lf 137447140966420) (lf 3285391) (lf 3285391))) (node (node (lf 1319069) (lf 6198817661073102192664) (lf 1319069) (lf 1319069)) (node (lf 12027664488512367419458) (lf 9372081028500401651824) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 23757406274) (lf 9127362568) (lf 23757406274) (lf 23757406274)) (node (lf 3457321) (lf 82470620397590) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1188989886728896521) (lf 3285391) (lf 891803990382641190) (lf 1188989886728896521)) (node (lf 103915460010125) (lf 7379454321087469649950) (lf 103915460010125) (lf 103915460010125)) (node (lf 7583965201) (lf 17247535124) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028053) (lf 891789696731480076) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 96217938927759) (lf 774706001822973982) (lf 134154512400466) (lf 96217938927759)) (node (lf 65425170161703) (lf 7527055302971760164908) (lf 65425170161703) (lf 65425170161703)) (node (lf 122609976631495) (lf 1125991177113255974) (lf 122609976631495) (lf 122609976631495)) (node (lf 9372081034555501002938) (lf 1098956382189158414) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 32437539397643) (lf 1144046255204073539) (lf 32437539397643) (lf 32437539397643)) (node (lf 8523341883) (lf 9371900852629469298742) (lf 8523341883) (lf 8523341883)) (node (lf 14832804045) (lf 9076428662987640897544) (lf 14832804045) (lf 14832804045)) (node (lf 3244301) (lf 1107976775717404692) (lf 3244301) (lf 3244301))) (node (node (lf 1026919682631073957) (lf 7822320290746845429784) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 57729259987013) (lf 891801246032773128) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 9127690248) (lf 16577781927) (lf 16577781927)) (node (lf 3350935) (lf 135249997512726) (lf 3350935) (lf 3350935)))) (node (node (node (lf 900812294652559497) (lf 3375481) (lf 1098969576329019430) (lf 900812294652559497)) (node (lf 104465417232526) (lf 7527109338470707314718) (lf 104465417232526) (lf 104465417232526)) (node (lf 1522266157846519874) (lf 738678859641421846) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 69827109511223) (lf 9002956940865608237068) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 97316511015049) (lf 1144006672785104936) (lf 97316511015049) (lf 97316511015049)) (node (lf 3825655849) (lf 9298113870836938735660) (lf 3825655849) (lf 3825655849)) (node (lf 8120901719) (lf 141303619682372) (lf 8120901719) (lf 8120901719)) (node (lf 1153060609606975708) (lf 1044913186124136462) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 85837127663781805736280076) (lf 8043492064049366286352) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516153) (lf 9298140900131284402234) (lf 516153) (lf 516153)) (node (lf 14967070927) (lf 74771354255368) (lf 14967070927) (lf 14967070927)) (node (lf 3277079) (lf 1098993765584617492) (lf 3277079) (lf 3277079))) (node (node (lf 126456052383911) (lf 7822131141761518780444) (lf 126456052383911) (lf 126456052383911)) (node (lf 128106595147913) (lf 738678858970333196) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052579048063176) (lf 78074720927756) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3260743) (lf 134148203773978) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9887652997286160605194) (lf 3383707) (lf 1126015363751493700) (lf 9887652997286160605194)) (node (lf 11879686313) (lf 9150566932148176764958) (lf 11879686313) (lf 11879686313)) (node (lf 64327672045637) (lf 108860308766746) (lf 64327672045637) (lf 64327672045637)) (node (lf 9372063017957968363702) (lf 945833992576466958) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1237015) (lf 963865983540813870) (lf 1237015) (lf 1237015)) (node (lf 16711622825) (lf 9297996778346138517550) (lf 16711622825) (lf 16711622825)) (node (lf 14564270233) (lf 1044950573076250706) (lf 14564270233) (lf 14564270233)) (node (lf 2105473) (lf 945838390622994452) (lf 2105473) (lf 2105473))) (node (node (lf 86440483642843358226989070) (lf 7600959357463881646096) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 2105529) (lf 9371900864724097204300) (lf 2105529) (lf 2105529)) (node (lf 1827037) (lf 945830694041632776) (lf 1827037) (lf 1827037)) (node (lf 3408159) (lf 1044917583901573142) (lf 3408159) (lf 3408159))) (node (node (lf 92919941079177) (lf 9297933718055750565916) (lf 92919941079177) (lf 92919941079177)) (node (lf 128656686547082) (lf 88520215658510) (lf 128656686547082) (lf 128656686547082)) (node (lf 68727060930605) (lf 675616911664529420) (lf 68727060930605) (lf 68727060930605)) (node (lf 3227987) (lf 127550597431322) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 9799024772) (lf 3162467) (lf 7748524313849688014884) (lf 9799024772)) (node (lf 1342130966965370924) (lf 9371783744745506291740) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14966972559) (lf 88520752545812) (lf 14966972559) (lf 14966972559)) (node (lf 2056435) (lf 738667309266403340) (lf 2056435) (lf 2056435))) (node (node (lf 7527046286980976582788) (lf 783709902542848024) (lf 1126008766681940038) (lf 7527046286980976582788)) (node (lf 11363716799950966136868) (lf 7896107275837910876200) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 47834326425623) (lf 1157559255659610148) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827377979483) (lf 9529671694) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 31337759285257) (lf 1144026463994478659) (lf 31337759285257) (lf 31337759285257)) (node (lf 12685107381) (lf 9371765743541136310324) (lf 12685107381) (lf 12685107381)) (node (lf 8389369947) (lf 1126035157578367094) (lf 8389369947) (lf 8389369947)) (node (lf 3350935) (lf 945846087204503572) (lf 3350935) (lf 3350935))) (node (node (lf 29140078370853) (lf 6420223625954293252120) (lf 29140078370853) (lf 29140078370853)) (node (lf 118211393167559) (lf 137449759055994) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925351) (lf 8560181037701221892104) (lf 1925351) (lf 1925351)) (node (lf 3195179) (lf 891795196839772182) (lf 3195179) (lf 3195179)))) (node (node (node (lf 110510650499205) (lf 3457393) (lf 11140628518) (lf 110510650499205)) (node (lf 103365905588364) (lf 8043555122140730982430) (lf 103365905588364) (lf 103365905588364)) (node (lf 14027448465) (lf 127550328414228) (lf 14027448465) (lf 14027448465)) (node (lf 139104664461525) (lf 1107962482066489356) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 927837190414786698) (lf 918821190502998046) (lf 1099005860212736104) (lf 927837190414786698)) (node (lf 12416639143) (lf 7527091331768779194412) (lf 12416639143) (lf 12416639143)) (node (lf 118211661586583) (lf 108860308766788) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072701) (lf 8560181040999756775438) (lf 2072701) (lf 2072701))) (node (node (lf 50031738740763) (lf 7895891089861657165840) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341855) (lf 9372080996614564446262) (lf 8523341855) (lf 8523341855)) (node (lf 14832738461) (lf 639585915622244360) (lf 14832738461) (lf 14832738461)) (node (lf 3244303) (lf 557076) (lf 3244303) (lf 3244303))) (node (node (lf 1368103) (lf 9371846792941266337816) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 1157552656710696968) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642313) (lf 134149546344456) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473729) (lf 91264028819482) (lf 3473729) (lf 3473729)))) (node (node (node (lf 106507) (lf 3473785) (lf 945864778902454340) (lf 106507)) (node (lf 3288719377) (lf 8855274911780210950174) (lf 3288719377) (lf 3288719377)) (node (lf 133605092909203) (lf 1157540563022135318) (lf 133605092909203) (lf 133605092909203)) (node (lf 1684415537923153974) (lf 9003056020057410568204) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 7674638256168252833928) (lf 927836086473351212) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120639541) (lf 9298122878036193493036) (lf 8120639541) (lf 8120639541)) (node (lf 5973385241) (lf 945864784204152902) (lf 5973385241) (lf 5973385241)) (node (lf 1153060609204125884) (lf 9224416950041839468558) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 120958896832669) (lf 6420241635954756255760) (lf 120958896832669) (lf 120958896832669)) (node (lf 96718788214909369626001440) (lf 9298276008120105762874) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587351) (lf 74774038609928) (lf 17114587351) (lf 17114587351)) (node (lf 3473689) (lf 884756) (lf 3473689) (lf 3473689))) (node (node (lf 22542605918217) (lf 9150296715071022415900) (lf 22542605918217) (lf 22542605918217)) (node (lf 972891882211819656) (lf 891801246301208588) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 9150666052579047833768) (lf 675616911396077580) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3408201) (lf 1044943972181000218) (lf 3408201) (lf 3408201)))) (node (node (node (lf 112711552835723) (lf 684626312694005776) (lf 134148204101700) (lf 112711552835723)) (node (lf 16174686377) (lf 9372080983420424912926) (lf 16174686377) (lf 16174686377)) (node (lf 102762974726248130400632900) (lf 141302814277658) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9372058511608756486326) (lf 1098956382188765198) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 47832447049751) (lf 1135002771931029550) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228341787) (lf 8855337970971087274030) (lf 4228341787) (lf 4228341787)) (node (lf 67626206978075) (lf 14094180434) (lf 67626206978075) (lf 67626206978075)) (node (lf 1056881) (lf 1098960780235292692) (lf 1056881) (lf 1056881))) (node (node (lf 122606218043535) (lf 9150485859658302554128) (lf 122606218043535) (lf 122606218043535)) (node (lf 9445588753034933305504) (lf 9150666037728258162766) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1826977) (lf 1107960283042889736) (lf 1826977) (lf 1826977)) (node (lf 3195173) (lf 1125982378402201622) (lf 3195173) (lf 3195173))) (node (node (lf 101716168335497) (lf 7527055294175667142684) (lf 101716168335497) (lf 101716168335497)) (node (lf 59929625468997) (lf 738678859104550926) (lf 59929625468997) (lf 59929625468997)) (node (lf 13429734148749316948012) (lf 7748308127873434304524) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3391829) (lf 134148204101658) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 90169349832837) (lf 3309923) (lf 945846088949710884) (lf 90169349832837)) (node (lf 1417261) (lf 8043735265026314502172) (lf 1417261) (lf 1417261)) (node (lf 5436465229) (lf 10804740116) (lf 5436465229) (lf 5436465229)) (node (lf 68727597867061) (lf 9224110704167666089996) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 43432789811215) (lf 711654507528044572) (lf 9224471024023693590598) (lf 43432789811215)) (node (lf 16443187381) (lf 9150512894450206359592) (lf 16443187381) (lf 16443187381)) (node (lf 103366625961301253300994070) (lf 945847192018108454) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13946297033705294348346) (lf 7748371179367729233934) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 119307280507017) (lf 1117005965339246659) (lf 119307280507017) (lf 119307280507017)) (node (lf 12685058221) (lf 9372026952319524274228) (lf 12685058221) (lf 12685058221)) (node (lf 6241820701) (lf 630578716367486984) (lf 6241820701) (lf 6241820701)) (node (lf 3514795) (lf 1098968476816801812) (lf 3514795) (lf 3514795))) (node (node (lf 160532187643941) (lf 7527046284777389129752) (lf 160532187643941) (lf 160532187643941)) (node (lf 1035945575865450695) (lf 141296371138568) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16443580645) (lf 8560235080896750436360) (lf 16443580645) (lf 16443580645)) (node (lf 3326251) (lf 115458787917846) (lf 3326251) (lf 3326251)))) (node (node (node (lf 92919001391241) (lf 3178869) (lf 9076689888258703278118) (lf 92919001391241)) (node (lf 4228243495) (lf 7895990176750040891422) (lf 4228243495) (lf 4228243495)) (node (lf 16174948553) (lf 17247862804) (lf 16174948553) (lf 16174948553)) (node (lf 9298276040563618513108) (lf 891789699281633292) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 9346855575561) (lf 1134993975838007326) (lf 9224471042715391262824) (lf 9346855575561)) (node (lf 12819292327) (lf 9297996777246626889772) (lf 12819292327) (lf 12819292327)) (node (lf 8191327264458147414166) (lf 141302814277700) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329366109) (lf 9076689875064563744782) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10404369013426501148682) (lf 7379400270195359711248) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 17114325179) (lf 9150503897146556252218) (lf 17114325179) (lf 17114325179)) (node (lf 8523604059) (lf 8559928836122088685576) (lf 8523604059) (lf 8523604059)) (node (lf 3457297) (lf 1044943972181000212) (lf 3457297) (lf 3457297))) (node (node (lf 161631833538599) (lf 9372080980121890029592) (lf 161631833538599) (lf 161631833538599)) (node (lf 99135754527527676485877828) (lf 1098966828892192776) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1621361843598065704) (lf 5534662810227242549260) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3178821) (lf 11140382746) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9597722763) (lf 3219847) (lf 1098987168514752580) (lf 9597722763)) (node (lf 7583703085) (lf 7600959365160463040542) (lf 7583703085) (lf 7583703085)) (node (lf 1089990970819895442) (lf 10805755926) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 140204444672183) (lf 134149814779916) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 29139004497941) (lf 1144008871808360492) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416639157) (lf 9372026947921477763116) (lf 12416639157) (lf 12416639157)) (node (lf 14564384981) (lf 108862456561734) (lf 14564384981) (lf 14564384981)) (node (lf 115457138711704186634616894) (lf 1125977980356362254) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 17044242358287) (lf 7379481334988652527632) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564833) (lf 8855365006862502707272) (lf 1564833) (lf 1564833)) (node (lf 17114587295) (lf 1125974681820758024) (lf 17114587295) (lf 17114587295)) (node (lf 3244315) (lf 16375513108) (lf 3244315) (lf 3244315))) (node (node (lf 26940786647049) (lf 6862945485923151052828) (lf 26940786647049) (lf 26940786647049)) (node (lf 15772278989) (lf 1157552656979132428) (lf 15772278989) (lf 15772278989)) (node (lf 893035) (lf 891789696731086860) (lf 893035) (lf 893035)) (node (lf 3391821) (lf 1107994367903711258) (lf 3391821) (lf 3391821)))) (node (node (node (lf 95118293082253) (lf 783705504496336912) (lf 16509747268) (lf 95118293082253)) (node (lf 16308953269) (lf 8855220874082240544808) (lf 16308953269) (lf 16308953269)) (node (lf 134705007206611) (lf 134151224066074) (lf 134705007206611) (lf 134705007206611)) (node (lf 113643749955258445145505848) (lf 675618013994729486) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1252047979033116695) (lf 981886979388497978) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16845889723) (lf 9150512897748741242926) (lf 16845889723) (lf 16845889723)) (node (lf 67626072694811) (lf 17248878696) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105585) (lf 4563615764) (lf 2105585) (lf 2105585))) (node (node (lf 999903581619609742) (lf 9371864802941729341456) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 46734412161093) (lf 9372026969911710318676) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810593) (lf 7305658325498614562824) (lf 1810593) (lf 1810593)) (node (lf 3326245) (lf 738672809508896790) (lf 3326245) (lf 3326245))) (node (node (lf 128105521160357) (lf 7379508363183486566428) (lf 128105521160357) (lf 128105521160357)) (node (lf 14027432077) (lf 141296774184974) (lf 14027432077) (lf 14027432077)) (node (lf 140753663492304) (lf 9002686724887965515788) (lf 140753663492304) (lf 140753663492304)) (node (lf 3473751) (lf 16778215450) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 40134926016521) (lf 3309929) (lf 11006738468) (lf 40134926016521)) (node (lf 7315234829) (lf 9371927859933582409756) (lf 7315234829) (lf 7315234829)) (node (lf 5436448841) (lf 141298250317844) (lf 5436448841) (lf 5436448841)) (node (lf 1675407239156768820) (lf 8560036924712169029644) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 43433863667727) (lf 963856087936163868) (lf 9076843034835289964626) (lf 43433863667727)) (node (lf 134702591025317) (lf 9150548923247225389096) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748119) (lf 91270270517286) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204578791611) (lf 945833992576860174) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 972878685320454280) (lf 1080983764853276739) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16980091037) (lf 9371846809433940754486) (lf 16980091037) (lf 16980091037)) (node (lf 14832853205) (lf 7748263089678137262088) (lf 14832853205) (lf 14832853205)) (node (lf 3211529) (lf 1044926379994693652) (lf 3211529) (lf 3211529))) (node (node (lf 125905692598437) (lf 7379517368183718068248) (lf 125905692598437) (lf 125905692598437)) (node (lf 126458200178887) (lf 747672307484598280) (lf 126458200178887) (lf 126458200178887)) (node (lf 16577798375) (lf 9076743914961557405704) (lf 16577798375) (lf 16577798375)) (node (lf 3424565) (lf 9003056025554968707094) (lf 3424565) (lf 3424565)))) (node (node (node (lf 756688309946753156) (lf 3211639) (lf 9076743931454231822374) (lf 756688309946753156)) (node (lf 105015105872015) (lf 6863008537417445982238) (lf 105015105872015) (lf 105015105872015)) (node (lf 12470404365078758056002) (lf 134149076582420) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 9298262528114529304756) (lf 9224263826554996965388) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 82209907429036952849055752) (lf 981877083783847976) (lf 1126034055449444460) (lf 82209907429036952849055752)) (node (lf 16577388695) (lf 7896125292435443646508) (lf 16577388695) (lf 16577388695)) (node (lf 9076798001593970114710) (lf 557089) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792886373586534460) (lf 115458251046926) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 51129237069845) (lf 6862900443329807499280) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819226783) (lf 8855401027962940342330) (lf 12819226783) (lf 12819226783)) (node (lf 6376054815) (lf 9224011622776840503304) (lf 6376054815) (lf 6376054815)) (node (lf 3277077) (lf 1126008766681628692) (lf 3277077) (lf 3277077))) (node (node (lf 127005875364007) (lf 6862900449926877265948) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107132035271) (lf 88520081440780) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803273) (lf 7305550241306580729868) (lf 136905372803273) (lf 136905372803273)) (node (lf 3293509) (lf 115454224400410) (lf 3293509) (lf 3293509)))) (node (node (node (lf 24740957921293) (lf 3473789) (lf 115455969345604) (lf 24740957921293)) (node (lf 11879702701) (lf 7896161313535881281566) (lf 11879702701) (lf 11879702701)) (node (lf 51132995625029) (lf 91270269943834) (lf 51132995625029) (lf 51132995625029)) (node (lf 140204310323383) (lf 675618010907705358) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1243022086335823893) (lf 900815587818102830) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12416622761) (lf 7896026214343152943150) (lf 12416622761) (lf 12416622761)) (node (lf 14564368585) (lf 1098987171535028294) (lf 14564368585) (lf 14564368585)) (node (lf 1153061709118619838) (lf 9224480000436622770190) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 52228882915343) (lf 7379517363785671557136) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548449) (lf 9150548940839411433544) (lf 1548449) (lf 1548449)) (node (lf 729169) (lf 8559964864919107715080) (lf 729169) (lf 729169)) (node (lf 3391773) (lf 1126035154961088532) (lf 3391773) (lf 3391773))) (node (node (lf 89464347826477860678582280) (lf 6862963500321660567580) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 15772377295) (lf 1098966829160628236) (lf 15772377295) (lf 15772377295)) (node (lf 68726792478797) (lf 9395404812) (lf 68726792478797) (lf 68726792478797)) (node (lf 3457359) (lf 14093533210) (lf 3457359) (lf 3457359)))) (node (node (node (lf 112710479093893) (lf 927820693310562320) (lf 945864780647383110) (lf 112710479093893)) (node (lf 133053390700724) (lf 9371765736944066543656) (lf 133053390700724) (lf 133053390700724)) (node (lf 134154915848402) (lf 891802896977936420) (lf 134154915848402) (lf 134154915848402)) (node (lf 136905775554745) (lf 675618016679084046) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 819742003801809042) (lf 927851479636181059) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4094124077) (lf 8855401021365870575662) (lf 4094124077) (lf 4094124077)) (node (lf 16846135515) (lf 135250735710316) (lf 16846135515) (lf 16846135515)) (node (lf 3219847) (lf 7247970324) (lf 3219847) (lf 3219847))) (node (node (lf 270365) (lf 5829873772398985314328) (lf 270365) (lf 270365)) (node (lf 1459212463857246274) (lf 9372026971011221946454) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 2105553) (lf 9076545756577952743432) (lf 2105553) (lf 2105553)) (node (lf 3260711) (lf 91269531746326) (lf 3260711) (lf 3260711))) (node (node (lf 8560118009301034123400) (lf 8043600157037493141532) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 52232104501263) (lf 1157552657113350158) (lf 52232104501263) (lf 52232104501263)) (node (lf 16577896691) (lf 891789696731136012) (lf 16577896691) (lf 16577896691)) (node (lf 3318163) (lf 91270471270436) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 1138821) (lf 3490145) (lf 11006410788) (lf 1138821)) (node (lf 7181017099) (lf 8855274910680699322396) (lf 7181017099) (lf 7181017099)) (node (lf 114912858267791) (lf 1098966829294845966) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577880275) (lf 1098955282677186572) (lf 16577880275) (lf 16577880275))) (node (node (lf 7527046280383705464964) (lf 1134986279256612880) (lf 13288439878) (lf 7527046280383705464964)) (node (lf 64325255864357) (lf 9371783751342576058408) (lf 64325255864357) (lf 64325255864357)) (node (lf 48934106587159) (lf 141298250907684) (lf 48934106587159) (lf 48934106587159)) (node (lf 9445854496202495295672) (lf 78069889187854) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1253401) (lf 1144024264971190339) (lf 1253401) (lf 1253401)) (node (lf 4094009373) (lf 9372026949020989390894) (lf 4094009373) (lf 4094009373)) (node (lf 1126021967399051474) (lf 16778535034) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3293443) (lf 747687700647411732) (lf 3293443) (lf 3293443))) (node (node (lf 1319065) (lf 6862900447727854010392) (lf 1319065) (lf 1319065)) (node (lf 1468216364308684866) (lf 9372081032898448162936) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1892581) (lf 1107960283043233800) (lf 1892581) (lf 1892581)) (node (lf 3506473) (lf 10066886678) (lf 3506473) (lf 3506473)))) (node (node (node (lf 1188989886728962057) (lf 3375473) (lf 945847186716393510) (lf 1188989886728962057)) (node (lf 846773498580074636) (lf 8043537107742221467678) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027448525) (lf 108862456250388) (lf 14027448525) (lf 14027448525)) (node (lf 139104933028021) (lf 945832893065232396) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 113811198713999) (lf 783713201077731358) (lf 135254024044626) (lf 113811198713999)) (node (lf 65424633159703) (lf 7600842279266732589100) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804653068499) (lf 1157562554328760358) (lf 135804653068499) (lf 135804653068499)) (node (lf 9372081034554964132026) (lf 1107963581578117134) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 50029725442059) (lf 1144052852273938499) (lf 50029725442059) (lf 50029725442059)) (node (lf 4228309023) (lf 9371909859828724056118) (lf 4228309023) (lf 4228309023)) (node (lf 16980353237) (lf 9224002615577585745928) (lf 16980353237) (lf 16980353237)) (node (lf 3293453) (lf 108856349327380) (lf 3293453) (lf 3293453))) (node (node (lf 1026915284316102788) (lf 7896107267041817853976) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 40136939708425) (lf 1157533965012746248) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 1098953083654602760) (lf 15503777959) (lf 15503777959)) (node (lf 3375425) (lf 137449020801046) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1138699) (lf 3408249) (lf 135251071254566) (lf 1138699)) (node (lf 855780697969049742) (lf 7822257243650597011486) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 120410953392339) (lf 1157515274254319638) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528440148023) (lf 9076743917160580661260) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 114908697059465) (lf 783720897659125804) (lf 114908697059465) (lf 114908697059465)) (node (lf 3825655833) (lf 9371900847131911159852) (lf 3825655833) (lf 3825655833)) (node (lf 5973401625) (lf 135250735710276) (lf 5973401625) (lf 5973401625)) (node (lf 1153060609606975676) (lf 127552879132686) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 85837127663781805736230924) (lf 6346436645261274316816) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516145) (lf 9371927876426256826426) (lf 516145) (lf 516145)) (node (lf 17114587355) (lf 891787497707831304) (lf 17114587355) (lf 17114587355)) (node (lf 3293463) (lf 127550597431316) (lf 3293463) (lf 3293463))) (node (node (lf 126456052433063) (lf 7895918118056491204636) (lf 126456052433063) (lf 126456052433063)) (node (lf 128107132035209) (lf 1157515273583230988) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150666052579048063144) (lf 9002650696090946486284) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3293511) (lf 135247849619482) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9887797121270329483274) (lf 3408255) (lf 127550597431364) (lf 9887797121270329483274)) (node (lf 11879686289) (lf 9298140884738121613342) (lf 11879686289) (lf 11879686289)) (node (lf 51132995510293) (lf 115459526115354) (lf 51132995510293) (lf 51132995510293)) (node (lf 9372063017957968232630) (lf 1044913185855012878) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 30238650343447) (lf 981880382318731310) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622809) (lf 9371783754641110941742) (lf 16711622809) (lf 16711622809)) (node (lf 16711884953) (lf 1157552661676752978) (lf 16711884953) (lf 16711884953)) (node (lf 1056895) (lf 1044917583901540372) (lf 1056895) (lf 1056895))) (node (node (lf 86441664369572614550798350) (lf 7822320286348798918672) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1450145) (lf 9372026965513663807564) (lf 1450145) (lf 1450145)) (node (lf 1827033) (lf 1044909887320178696) (lf 1827033) (lf 1827033)) (node (lf 3490079) (lf 82470620053526) (lf 3490079) (lf 3490079))) (node (node (lf 128104447402149) (lf 9371720694350722990108) (lf 128104447402149) (lf 128104447402149)) (node (lf 128657491853450) (lf 141296773791758) (lf 128657491853450) (lf 128657491853450)) (node (lf 62129722466349) (lf 6051207673089068548108) (lf 62129722466349) (lf 62129722466349)) (node (lf 3277139) (lf 15570108442) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 9463472261) (lf 3195235) (lf 891802893421166628) (lf 9463472261)) (node (lf 1342130966160048138) (lf 8043681221830785957916) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 122609439662223) (lf 82472029306900) (lf 122609439662223) (lf 122609439662223)) (node (lf 1990867) (lf 7305649320498383061004) (lf 1990867) (lf 1990867))) (node (node (lf 1171471) (lf 837753098071392280) (lf 134153707094086) (lf 1171471)) (node (lf 11363716799950966136852) (lf 9371846801737359360040) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 65426781003799) (lf 1107975679092113444) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827377979451) (lf 1098956382188814350) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 84628054252200188107210772) (lf 963883575726948419) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685107373) (lf 8043618184630142189620) (lf 12685107373) (lf 12685107373)) (node (lf 6241869853) (lf 1157562559697469558) (lf 6241869853) (lf 6241869853)) (node (lf 3416479) (lf 1044925280483049492) (lf 3416479) (lf 3416479))) (node (node (lf 1315079681447624741) (lf 7379454317788934766616) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 127007486189767) (lf 725156514947497992) (lf 127007486189767) (lf 127007486189767)) (node (lf 1990887) (lf 891787500258377736) (lf 1990887) (lf 1990887)) (node (lf 3244331) (lf 108861718052886) (lf 3244331) (lf 3244331)))) (node (node (node (lf 92919001325701) (lf 3482023) (lf 1107976775717650470) (lf 92919001325701)) (node (lf 103365704188044) (lf 6862972508620426952734) (lf 103365704188044) (lf 103365704188044)) (node (lf 14027432137) (lf 127554154201108) (lf 14027432137) (lf 14027432137)) (node (lf 139104664461493) (lf 1125976880844406796) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 927837191354318991) (lf 927828389891956766) (lf 134155988795496) (lf 927837191354318991)) (node (lf 12416639127) (lf 9371765739143089799212) (lf 12416639127) (lf 12416639127)) (node (lf 135804116164759) (lf 115459526115396) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727732084845) (lf 891790798793261070) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10404224882845128286218) (lf 5829873768000938803216) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 12819325111) (lf 8043681238323460374586) (lf 12819325111) (lf 12819325111)) (node (lf 16980353181) (lf 639585918440816648) (lf 16980353181) (lf 16980353181)) (node (lf 3375377) (lf 134148203773972) (lf 3375377) (lf 3375377))) (node (node (lf 1324087980348211239) (lf 9371864807339775852568) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 44535120437257) (lf 141296371859464) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642281) (lf 135249057988616) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506497) (lf 891803990382395418) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1812062219) (lf 3506553) (lf 1044943972181000260) (lf 1812062219)) (node (lf 7583703087) (lf 9150422816960100646942) (lf 7583703087) (lf 7583703087)) (node (lf 1089990970954121427) (lf 1044923634303172630) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1684412239320891446) (lf 9224416948942327840780) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1237139) (lf 981879282807103532) (lf 1237139) (lf 1237139)) (node (lf 3825541145) (lf 9298140892434703007788) (lf 3825541145) (lf 3825541145)) (node (lf 8120901705) (lf 1157540566243360838) (lf 8120901705) (lf 8120901705)) (node (lf 2089087) (lf 9530343438) (lf 2089087) (lf 2089087))) (node (node (lf 990895282853224588) (lf 6862963493724590800912) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1564861) (lf 9372062984415078187066) (lf 1564861) (lf 1564861)) (node (lf 14967038111) (lf 9126969352) (lf 14967038111) (lf 14967038111)) (node (lf 3490073) (lf 134148204101652) (lf 3490073) (lf 3490073))) (node (node (lf 57727112241189) (lf 9297870667660967264284) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262142083443769480) (lf 945844441829752844) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9150666052578913616040) (lf 76967558938636) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3457353) (lf 108858899480602) (lf 3457353) (lf 3457353)))) (node (node (node (lf 86321394720901) (lf 702640711203520528) (lf 135247849947204) (lf 86321394720901)) (node (lf 16174686353) (lf 7379481348182792060968) (lf 16174686353) (lf 16174686353)) (node (lf 102762974726248130400632852) (lf 17247862810) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2039929) (lf 1107963581577723918) (lf 2039929) (lf 2039929))) (node (node (lf 1252030385236410391) (lf 1144009971319988270) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8254873627) (lf 9150485876150976970798) (lf 8254873627) (lf 8254873627)) (node (lf 67626341195859) (lf 17248698450) (lf 67626341195859) (lf 67626341195859)) (node (lf 2105599) (lf 1107967979624251412) (lf 2105599) (lf 2105599))) (node (node (lf 855771900802154638) (lf 9298059812248247402512) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 565315) (lf 9372081009808703979598) (lf 565315) (lf 565315)) (node (lf 1810649) (lf 738665110243147784) (lf 1810649) (lf 1810649)) (node (lf 3227941) (lf 738672806824542230) (lf 3227941) (lf 3227941))) (node (node (lf 128104447402121) (lf 7600842270470639566876) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551661581) (lf 1157515273717448718) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429788191944845393964) (lf 8559964867118130970636) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3539285) (lf 135247849947162) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1122313) (lf 3342691) (lf 115459727441956) (lf 1122313)) (node (lf 3020201997) (lf 8855419025868775440412) (lf 3020201997) (lf 3020201997)) (node (lf 5436465225) (lf 8657256468) (lf 5436465225) (lf 5436465225)) (node (lf 66528305913909) (lf 747674508521160716) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 43433863553039) (lf 774704902311346204) (lf 1044950569519480914) (lf 43433863553039)) (node (lf 12685058213) (lf 7896161319033439420456) (lf 12685058213) (lf 12685058213)) (node (lf 103367511432038939215151126) (lf 1044926383820439590) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204713140459) (lf 738668411462385678) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 828750302635278472) (lf 1135020364117164099) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16980091061) (lf 9372080995515052818484) (lf 16980091061) (lf 16980091061)) (node (lf 8389369933) (lf 6124949611188743929864) (lf 8389369933) (lf 8389369933)) (node (lf 3547567) (lf 91264028819476) (lf 3547567) (lf 3547567))) (node (node (lf 160532187676709) (lf 7895981166252251250712) (lf 160532187676709) (lf 160532187676709)) (node (lf 117661570236615) (lf 725162012505718792) (lf 117661570236615) (lf 117661570236615)) (node (lf 15638241445) (lf 945830695786921992) (lf 15638241445) (lf 15638241445)) (node (lf 3391789) (lf 9002956946363166375958) (lf 3391789) (lf 3391789)))) (node (node (node (lf 110511187435657) (lf 3277173) (lf 8560235097389424853030) (lf 110511187435657)) (node (lf 3154436111) (lf 6862999530218191224862) (lf 3154436111) (lf 3154436111)) (node (lf 14027399313) (lf 1318932) (lf 14027399313) (lf 14027399313)) (node (lf 9298276040563618513076) (lf 108861046964236) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 44531361898505) (lf 1144001175226966046) (lf 16375513196) (lf 44531361898505)) (node (lf 16577454263) (lf 7896107278036934131756) (lf 16577454263) (lf 16577454263)) (node (lf 9076798002144061571222) (lf 7248314401) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792889672658419772) (lf 9224263827654508593166) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1286173) (lf 7600761199080276983824) (lf 1286173) (lf 1286173)) (node (lf 12819292335) (lf 8043708259921224646714) (lf 12819292335) (lf 12819292335)) (node (lf 6376087583) (lf 78074452492296) (lf 6376087583) (lf 6376087583)) (node (lf 3490065) (lf 108858899480596) (lf 3490065) (lf 3490065))) (node (node (lf 100617059377319) (lf 6346391615862070296604) (lf 100617059377319) (lf 100617059377319)) (node (lf 99135754491495030974873608) (lf 1157559253780561928) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 128108608430249) (lf 639588114645499916) (lf 128108608430249) (lf 128108608430249)) (node (lf 3195205) (lf 1098969576328445978) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1155211) (lf 3244411) (lf 1107994367903711300) (lf 1155211)) (node (lf 3288670225) (lf 8043681222930297585694) (lf 3288670225) (lf 3288670225)) (node (lf 1089990970954113170) (lf 17248206870) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 136905775308983) (lf 135249326424076) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 46731190542357) (lf 810743594935025710) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639145) (lf 9298276000423524368428) (lf 12416639145) (lf 12416639145)) (node (lf 14564384969) (lf 141300532609094) (lf 14564384969) (lf 14564384969)) (node (lf 14093889002893577273406) (lf 134149948997646) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 34636696870935) (lf 7527055287578597376016) (lf 34636696870935) (lf 34636696870935)) (node (lf 2105535) (lf 9150512912042392404040) (lf 2105535) (lf 2105535)) (node (lf 778329) (lf 675614712641273864) (lf 778329) (lf 778329)) (node (lf 3277083) (lf 16509747220) (lf 3277083) (lf 3277083))) (node (node (lf 57727649128485) (lf 7379454319987958022172) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893214347) (lf 141296640294924) (lf 13893214347) (lf 13893214347)) (node (lf 1007723) (lf 945832893064839180) (lf 1007723) (lf 1007723)) (node (lf 3457357) (lf 1126008766681628698) (lf 3457357) (lf 3457357)))) (node (node (node (lf 112710479126669) (lf 810727102260609040) (lf 16778215492) (lf 112710479126669)) (node (lf 12550840467) (lf 9150368779262130241576) (lf 12550840467) (lf 12550840467)) (node (lf 1098999269854716114) (lf 137449758998554) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 113643749955257345633878072) (lf 7305586271203111387150) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 118208171548823) (lf 1080966172667043898) (lf 118208171548823) (lf 118208171548823)) (node (lf 137451705696443) (lf 9298086850338686091310) (lf 137451705696443) (lf 137451705696443)) (node (lf 12765696389844770185242) (lf 1157559260223012968) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3162371) (lf 108856348983316) (lf 3162371) (lf 3162371))) (node (node (lf 8191210140627843072142) (lf 7896161305839299887120) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 11953868503918762827842) (lf 9298276022413756923988) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 1777873) (lf 7748380183268449107976) (lf 1777873) (lf 1777873)) (node (lf 3162407) (lf 90170020102166) (lf 3162407) (lf 3162407))) (node (node (lf 128104447385737) (lf 8043591149838238384156) (lf 128104447385737) (lf 128104447385737)) (node (lf 14832738445) (lf 891801246435426318) (lf 14832738445) (lf 14832738445)) (node (lf 140753663492272) (lf 9076473701182937939980) (lf 140753663492272) (lf 140753663492272)) (node (lf 3539287) (lf 747687702660694052) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 40134926082057) (lf 3178861) (lf 1098968476817391652) (lf 40134926082057)) (node (lf 59926403915789) (lf 9372026939125384740892) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583965261) (lf 91270269943828) (lf 7583965261) (lf 7583965261)) (node (lf 1675405039931916340) (lf 747674511205515276) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 9961593097067841052682) (lf 981870486714081308) (lf 14093746258) (lf 9961593097067841052682)) (node (lf 134702859460773) (lf 9372026945722454507560) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804250415303) (lf 91268123033638) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204578660539) (lf 1044913185855406094) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 17044376608779) (lf 1144034160575987779) (lf 17044376608779) (lf 17044376608779)) (node (lf 4228341815) (lf 9371864823832450269238) (lf 4228341815) (lf 4228341815)) (node (lf 14832853197) (lf 8559919828922833928200) (lf 14832853197) (lf 14832853197)) (node (lf 3293449) (lf 91266713174036) (lf 3293449) (lf 3293449))) (node (node (lf 99517145063557) (lf 9371765728147973521432) (lf 99517145063557) (lf 99517145063557)) (node (lf 1646665) (lf 747686057956655112) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 1044909887589253128) (lf 15638257863) (lf 15638257863)) (node (lf 3359031) (lf 10067214358) (lf 3359031) (lf 3359031)))) (node (node (node (lf 900803498022609028) (lf 3252619) (lf 1044926380263669798) (lf 900803498022609028)) (node (lf 855780697969049742) (lf 8043600158137004769310) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 12470404365078758056002) (lf 141303619682324) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 9298276040562678857908) (lf 8560235083095773691916) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 79724190736521) (lf 1080956277062393896) (lf 137455329034356) (lf 79724190736521)) (node (lf 135802505322663) (lf 8855355984270085161004) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777753) (lf 1318980) (lf 1777753) (lf 1777753)) (node (lf 139105067245789) (lf 9002956941965119864846) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 33537051025421) (lf 7379409277394614468624) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114325167) (lf 9150548933142830039098) (lf 17114325167) (lf 17114325167)) (node (lf 8523604047) (lf 74768535683080) (lf 8523604047) (lf 8523604047)) (node (lf 3293461) (lf 1044950569250865172) (lf 3293461) (lf 3293461))) (node (node (lf 100067236446375) (lf 7379409283991684235292) (lf 100067236446375) (lf 100067236446375)) (node (lf 114912455614601) (lf 141296639574028) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803241) (lf 7748272099076415275020) (lf 136905372803241) (lf 136905372803241)) (node (lf 3342661) (lf 127550328700954) (lf 3342661) (lf 3342661)))) (node (node (node (lf 42333143965709) (lf 3506557) (lf 14093533252) (lf 42333143965709)) (node (lf 11879702697) (lf 8043735266125826129950) (lf 11879702697) (lf 11879702697)) (node (lf 64327135158341) (lf 10805084186) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204310192311) (lf 78067070566414) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1243039678521868309) (lf 918829986596020270) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12416622745) (lf 9150404811357684154414) (lf 12416622745) (lf 12416622745)) (node (lf 16711885013) (lf 1157560357452955718) (lf 16711885013) (lf 16711885013)) (node (lf 9445881521099733975230) (lf 82465117093908) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 52231030431771) (lf 9371765723749927010320) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105533) (lf 9372026963314640552008) (lf 2105533) (lf 2105533)) (node (lf 1056857) (lf 747672307484540936) (lf 1056857) (lf 1056857)) (node (lf 3440925) (lf 82467935698966) (lf 3440925) (lf 3440925))) (node (node (lf 89464347826477860678565896) (lf 7822194192156302082076) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14698537099) (lf 1157559254048997388) (lf 14698537099) (lf 14698537099)) (node (lf 68726792478765) (lf 1098955282677137420) (lf 68726792478765) (lf 68726792478765)) (node (lf 3539279) (lf 1098993765584617498) (lf 3539279) (lf 3539279)))) (node (node (node (lf 112711552835717) (lf 963849490866397200) (lf 115462009143366) (lf 112711552835717)) (node (lf 133053122248850) (lf 7379535391378320605224) (lf 133053122248850) (lf 133053122248850)) (node (lf 134155184283858) (lf 1157533966891794468) (lf 134155184283858) (lf 134155184283858)) (node (lf 136905775456473) (lf 82472901722126) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 963857191877664914) (lf 981894675969933379) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4094124061) (lf 9150548926545760272430) (lf 4094124061) (lf 4094124061)) (node (lf 14967070931) (lf 137449758998636) (lf 14967070931) (lf 14967070931)) (node (lf 3227907) (lf 213012) (lf 3227907) (lf 3227907))) (node (node (lf 270361) (lf 6862891440528599253016) (lf 270361) (lf 270361)) (node (lf 1630279) (lf 9372081014206750490710) (lf 1630279) (lf 1630279)) (node (lf 1712289) (lf 891787497708224520) (lf 1712289) (lf 1712289)) (node (lf 3309863) (lf 891795194289618966) (lf 3309863) (lf 3309863))) (node (node (lf 8560118009301034107016) (lf 9371765730346996776988) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1504253957957607494) (lf 9529729038) (lf 1504253957957607494) (lf 1504253957957607494)) (node (lf 16846332147) (lf 945832893064888332) (lf 16846332147) (lf 16846332147)) (node (lf 3375457) (lf 891802890871013412) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 1204357) (lf 3514795) (lf 1098968476817063972) (lf 1204357)) (node (lf 7181033483) (lf 9150422815860589019164) (lf 7181033483) (lf 7181033483)) (node (lf 14966972615) (lf 1157559254183215118) (lf 14966972615) (lf 14966972615)) (node (lf 2023667) (lf 1107962482066145292) (lf 2023667) (lf 2023667))) (node (node (lf 7527046286980976582794) (lf 1143993478645571600) (lf 1098987168515063878) (lf 7527046286980976582794)) (node (lf 64325255864341) (lf 7600959370658021179432) (lf 64325255864341) (lf 64325255864341)) (node (lf 52232641470535) (lf 11007172644) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056315) (lf 891790796242763790) (lf 2056315) (lf 2056315))) (node (node (lf 13745439023113) (lf 1080976068271767619) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107757) (lf 9372062977818008420398) (lf 8389107757) (lf 8389107757)) (node (lf 6241869909) (lf 17249026170) (lf 6241869909) (lf 6241869909)) (node (lf 3318163) (lf 90164517175316) (lf 3318163) (lf 3318163))) (node (node (lf 1319057) (lf 7379409281792660979736) (lf 1319057) (lf 1319057)) (node (lf 1468220762355195970) (lf 141296371245064) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1925349) (lf 1125974681821151240) (lf 1925349) (lf 1925349)) (node (lf 3522857) (lf 1098960780235669526) (lf 3522857) (lf 3522857)))) (node (node (node (lf 84122371432581) (lf 3408241) (lf 1044926379994939430) (lf 84122371432581)) (node (lf 103365905588388) (lf 6862963501421172195358) (lf 103365905588388) (lf 103365905588388)) (node (lf 14027448521) (lf 115459526115348) (lf 14027448521) (lf 14027448521)) (node (lf 136905641205941) (lf 9395798028) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 783713206245908618) (lf 837756396606275614) (lf 137453047332946) (lf 783713206245908618)) (node (lf 11437260579666835849238) (lf 7822203208151649861676) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 122609976631447) (lf 108856349327393) (lf 122609976631447) (lf 122609976631447)) (node (lf 9298289549712696230074) (lf 1125977980356034574) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 50031738724379) (lf 5829855753602429288464) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341879) (lf 9372026953419035902006) (lf 8523341879) (lf 8523341879)) (node (lf 14832803997) (lf 639585915219591176) (lf 14832803997) (lf 14832803997)) (node (lf 3326221) (lf 115454224400404) (lf 3326221) (lf 3326221))) (node (node (lf 1026919682362613892) (lf 8043681219631762702360) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 57729796874311) (lf 945844441561317384) (lf 57729796874311) (lf 57729796874311)) (node (lf 1108013067185733798) (lf 1107960283043561480) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3408193) (lf 945846087204503578) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1006739467) (lf 3424633) (lf 137450094542886) (lf 1006739467)) (node (lf 104465350049934) (lf 7896044219945569435678) (lf 104465350049934) (lf 104465350049934)) (node (lf 118211795902611) (lf 747686058896179222) (lf 118211795902611) (lf 118211795902611)) (node (lf 69826975031351) (lf 1044912086612508684) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7674638256168252850316) (lf 900814488306475052) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825639465) (lf 8855401020266358947884) (lf 3825639465) (lf 3825639465)) (node (lf 5973385289) (lf 141303753916484) (lf 5973385289) (lf 5973385289)) (node (lf 9445872513900345000124) (lf 9003056021156922195982) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 103364831715468) (lf 6420223621556246741008) (lf 103364831715468) (lf 103364831715468)) (node (lf 516129) (lf 9150666026733141884986) (lf 516129) (lf 516129)) (node (lf 14967070879) (lf 945830694041583624) (lf 14967070879) (lf 14967070879)) (node (lf 3408153) (lf 15570108436) (lf 3408153) (lf 3408153))) (node (node (lf 1384489) (lf 8043492070646436053020) (lf 1384489) (lf 1384489)) (node (lf 128107668906121) (lf 747686058225090572) (lf 128107668906121) (lf 128107668906121)) (node (lf 8855486620552901755048) (lf 9076437672385918910476) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3342663) (lf 137447141310490) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9887797121271134789642) (lf 3506559) (lf 15570108484) (lf 9887797121271134789642)) (node (lf 16174686381) (lf 9371927861033094037534) (lf 16174686381) (lf 16174686381)) (node (lf 64327672045589) (lf 141301337702426) (lf 64327672045589) (lf 64327672045589)) (node (lf 9150697582724241866934) (lf 78072573493262) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 47830836387863) (lf 1080959575597277230) (lf 47830836387863) (lf 47830836387863)) (node (lf 1531963) (lf 7600959373956556062766) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 115459526328402) (lf 1794139) (lf 1794139)) (node (lf 1056893) (lf 82470620020756) (lf 1056893) (lf 1056893))) (node (node (lf 86441664369572614550765582) (lf 7896107262643771342864) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105521) (lf 9372062994310682837068) (lf 2105521) (lf 2105521)) (node (lf 1827025) (lf 74774038659080) (lf 1827025) (lf 1827025)) (node (lf 3522847) (lf 10066542614) (lf 3522847) (lf 3522847))) (node (node (lf 97318121824393) (lf 6862972507520915324956) (lf 97318121824393) (lf 97318121824393)) (node (lf 128657491869834) (lf 725162012908371982) (lf 128657491869834) (lf 128657491869834)) (node (lf 68726792233005) (lf 675616914483101708) (lf 68726792233005) (lf 68726792233005)) (node (lf 3293523) (lf 1108013059601661978) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 11074084997) (lf 3228003) (lf 108862657576996) (lf 11074084997)) (node (lf 1342130966965354506) (lf 8043699236229295472668) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 999913480378695822) (lf 141297310679060) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 2007157) (lf 7748371178268217606156) (lf 2007157) (lf 2007157))) (node (node (lf 17043571204107) (lf 900803493190197272) (lf 135253218738246) (lf 17043571204107)) (node (lf 93091568025198314593222676) (lf 9371864816135868874792) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 52232641372183) (lf 91270270189606) (lf 52232641372183) (lf 52232641372183)) (node (lf 68727731871803) (lf 1107963581577773070) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 84628054252200188107210760) (lf 981897974504865859) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685107357) (lf 7822320306140008218676) (lf 12685107357) (lf 12685107357)) (node (lf 6241820749) (lf 5239505895649074839560) (lf 6241820749) (lf 6241820749)) (node (lf 3449251) (lf 90167201529876) (lf 3449251) (lf 3449251))) (node (node (lf 1315079681447624741) (lf 6420241640352802766872) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 127008023060679) (lf 725157614459142152) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990891) (lf 108860778528776) (lf 1990891) (lf 1990891)) (node (lf 3260715) (lf 8560235088593331830806) (lf 3260715) (lf 3260715)))) (node (node (node (lf 110511187370117) (lf 3506545) (lf 7748524314949199642662) (lf 110511187370117)) (node (lf 846773498580074636) (lf 7379481342685233922078) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16174948557) (lf 127552006717460) (lf 16174948557) (lf 16174948557)) (node (lf 139104664330421) (lf 7748524300655548481548) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 927837191354310794) (lf 963857187447791646) (lf 135255500439656) (lf 927837191354310794)) (node (lf 16577405111) (lf 7527109346167288709164) (lf 16577405111) (lf 16577405111)) (node (lf 135804116066455) (lf 141301337702468) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727732019293) (lf 108861181181966) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10404368998033204142090) (lf 6420169578360718196752) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12819325103) (lf 9298059835337991585850) (lf 12819325103) (lf 12819325103)) (node (lf 6376087639) (lf 7305550239107557474312) (lf 6376087639) (lf 6376087639)) (node (lf 3408145) (lf 135247849619476) (lf 3408145) (lf 3408145))) (node (node (lf 161631296618535) (lf 7896161310237346398232) (lf 161631296618535) (lf 161631296618535)) (node (lf 48933166948361) (lf 10805641224) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129453998121) (lf 137448081276936) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522881) (lf 945847186716147738) (lf 3522881) (lf 3522881)))) (node (node (node (lf 122891) (lf 3539321) (lf 108858899480644) (lf 122891)) (node (lf 3288703017) (lf 9297996769550045495326) (lf 3288703017) (lf 3288703017)) (node (lf 981902380739747986) (lf 1157552657650221078) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1684415537855774774) (lf 9396125708) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 14161207443) (lf 1080958476085649452) (lf 14161207443) (lf 14161207443)) (node (lf 8120639529) (lf 9371927868729675431980) (lf 8120639529) (lf 8120639529)) (node (lf 5973286937) (lf 1044943976006484038) (lf 5973286937) (lf 5973286937)) (node (lf 69827243728991) (lf 1098956382189486094) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 990895282853224588) (lf 7600833256674315042832) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1564857) (lf 9372080998813587701818) (lf 1564857) (lf 1564857)) (node (lf 17114587343) (lf 1098953083653881864) (lf 17114587343) (lf 17114587343)) (node (lf 3522841) (lf 135247849947156) (lf 3522841) (lf 3522841))) (node (node (lf 57728185999399) (lf 9371657643955939688476) (lf 57728185999399) (lf 57728185999399)) (node (lf 1044953874766045320) (lf 1157540562351046668) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1925227) (lf 747674506507747340) (lf 1925227) (lf 1925227)) (node (lf 3490121) (lf 13288128538) (lf 3490121) (lf 3490121)))) (node (node (node (lf 95117487743109) (lf 711647910458277904) (lf 137447141638212) (lf 95117487743109)) (node (lf 12550856885) (lf 7822203205952626606120) (lf 12550856885) (lf 12550856885)) (node (lf 102762974726248130400518164) (lf 1318938) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 66528440393833) (lf 1125977980355641358) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1252047977422454807) (lf 1144014369366499382) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 11585104751533025091610) (lf 7896134300734210031662) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 52232909905947) (lf 1157560358258262098) (lf 52232909905947) (lf 52232909905947)) (node (lf 2105597) (lf 1125982378402168852) (lf 2105597) (lf 2105597))) (node (node (lf 999887088878010510) (lf 9371846788543219826704) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 581699) (lf 9150548947436481200212) (lf 581699) (lf 581699)) (node (lf 1810641) (lf 7748371176069194350600) (lf 1810641) (lf 1810641)) (node (lf 3260709) (lf 7748371183765775745046) (lf 3260709) (lf 3260709))) (node (node (lf 128104984289445) (lf 7822203199355556839452) (lf 128104984289445) (lf 128104984289445)) (node (lf 12249124504285802504260) (lf 747686058359308302) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 13577380161131920359472) (lf 675616917167456268) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3359063) (lf 16375513114) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 22541666230281) (lf 3178857) (lf 9002956954059747770404) (lf 22541666230281)) (node (lf 7315234853) (lf 9150566931048665137180) (lf 7315234853) (lf 7315234853)) (node (lf 7583965263) (lf 17247191060) (lf 7583965263) (lf 7583965263)) (node (lf 68727329169461) (lf 7305658327697637818380) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 25840603750411) (lf 783712101566103580) (lf 127557442535506) (lf 25840603750411)) (node (lf 16443220149) (lf 9298113868637915480104) (lf 16443220149) (lf 16443220149)) (node (lf 119311441748167) (lf 1157552658723962918) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204713140411) (lf 90169483231246) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 972878685320454294) (lf 1144027563506122819) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12684992669) (lf 8043618185729653817398) (lf 12684992669) (lf 12684992669)) (node (lf 6241755165) (lf 630578719186059272) (lf 6241755165) (lf 6241755165)) (node (lf 3383707) (lf 891803990382395412) (lf 3383707) (lf 3383707))) (node (node (lf 99517413531813) (lf 7379481339386699038744) (lf 99517413531813) (lf 99517413531813)) (node (lf 126457663258823) (lf 88519813054472) (lf 126457663258823) (lf 126457663258823)) (node (lf 16443547813) (lf 115457848393736) (lf 16443547813) (lf 16443547813)) (node (lf 3359023) (lf 1044917584170647574) (lf 3359023) (lf 3359023)))) (node (node (node (lf 110512261177481) (lf 3309941) (lf 945847188461338662) (lf 110512261177481)) (node (lf 11142112670088899641358) (lf 7379508364282998194206) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 16174948497) (lf 2105364) (lf 16174948497) (lf 16174948497)) (node (lf 9298276040563618382004) (lf 9002902897670079692812) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 82209907429036952849072140) (lf 774711499381112872) (lf 16509747308) (lf 82209907429036952849072140)) (node (lf 12282290327) (lf 8855337969871575646252) (lf 12282290327) (lf 12282290327)) (node (lf 9076770979996205891734) (lf 10805411908) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 114852675792889672658288700) (lf 8560235084195285319694) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15944730714125) (lf 8043483056850111528976) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819292319) (lf 8043735281518988918842) (lf 12819292319) (lf 12819292319)) (node (lf 6376054863) (lf 9002650693891923230728) (lf 6376054863) (lf 6376054863)) (node (lf 3522833) (lf 13288128532) (lf 3522833) (lf 3522833))) (node (node (lf 127005338443943) (lf 6641539521041959993372) (lf 127005338443943) (lf 127005338443943)) (node (lf 99135754527527676485877768) (lf 1125988426656464904) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835899593) (lf 6051171644292049518604) (lf 136904835899593) (lf 136904835899593)) (node (lf 3227973) (lf 1125991174495322138) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1171595) (lf 3391869) (lf 1126008766681628740) (lf 1171595)) (node (lf 7583703081) (lf 7600977379558972555294) (lf 7583703081) (lf 7583703081)) (node (lf 1744981) (lf 1157560354231730198) (lf 1744981) (lf 1744981)) (node (lf 140204310421719) (lf 137448349712396) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 46732801155093) (lf 819750794189783086) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639129) (lf 9372080991117006307372) (lf 12416639129) (lf 12416639129)) (node (lf 16711885015) (lf 13288874054) (lf 16711885015) (lf 16711885015)) (node (lf 14093889002893308837950) (lf 135249460641806) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 52228882915351) (lf 7895990169053459496976) (lf 52228882915351) (lf 52228882915351)) (node (lf 1548473) (lf 9298113886230101524552) (lf 1548473) (lf 1548473)) (node (lf 761945) (lf 7305586267904576503816) (lf 761945) (lf 761945)) (node (lf 3293467) (lf 16778215444) (lf 3293467) (lf 3293467))) (node (node (lf 57728185999397) (lf 8043537106642709839900) (lf 57728185999397) (lf 57728185999397)) (node (lf 15772377293) (lf 10805673996) (lf 15772377293) (lf 15772377293)) (node (lf 2056427) (lf 1044912086343385100) (lf 2056427) (lf 2056427)) (node (lf 3539277) (lf 1044950569250865178) (lf 3539277) (lf 3539277)))) (node (node (node (lf 112711552868493) (lf 837748700024881168) (lf 1126034055449444420) (lf 112711552868493)) (node (lf 16308986039) (lf 7379508369780556333096) (lf 16308986039) (lf 16308986039)) (node (lf 120960776315090) (lf 747687708901818404) (lf 120960776315090) (lf 120960776315090)) (node (lf 136905775554793) (lf 7748308128972945932302) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 118209782161559) (lf 1135009369000796218) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548349) (lf 9371873826633658515502) (lf 1548349) (lf 1548349)) (node (lf 14832853203) (lf 2105452) (lf 14832853203) (lf 14832853203)) (node (lf 3187075) (lf 115454224056340) (lf 3187075) (lf 3187075))) (node (node (lf 1318945) (lf 9372026932528314974224) (lf 1318945) (lf 1318945)) (node (lf 1459208065542299714) (lf 9372081013107238862932) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 2105561) (lf 8560036922513145774088) (lf 2105561) (lf 2105561)) (node (lf 3211559) (lf 9002749780780306956310) (lf 3211559) (lf 3211559))) (node (node (lf 6789194545579406164104) (lf 6863008536317934354460) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 120960239378572) (lf 945844441963970574) (lf 120960239378572) (lf 120960239378572)) (node (lf 140753663295664) (lf 747674506507796492) (lf 140753663295664) (lf 140753663295664)) (node (lf 3359067) (lf 7748380198661611896868) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1188972293469110281) (lf 3244397) (lf 135250937036836) (lf 1188972293469110281)) (node (lf 90673421238059478307602444) (lf 9372080982320913285148) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7583965257) (lf 141298384551956) (lf 7583965257) (lf 7583965257)) (node (lf 1675407238955171892) (lf 91268860657676) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 9961593105864873598986) (lf 1116978477548462108) (lf 1098993765584830546) (lf 9961593105864873598986)) (node (lf 1098981675520925860) (lf 9372062974519473537064) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 119311441649815) (lf 11141390374) (lf 119311441649815) (lf 119311441649815)) (node (lf 9372081034555501134042) (lf 78072573886478) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 32437673631771) (lf 1117024657037197379) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341807) (lf 9371873831031705026614) (lf 4228341807) (lf 4228341807)) (node (lf 16980353243) (lf 630578721870413832) (lf 16980353243) (lf 16980353243)) (node (lf 3326217) (lf 11140382740) (lf 3326217) (lf 3326217))) (node (node (lf 99517413499013) (lf 7379535382582227583000) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453701) (lf 747672313591545864) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257831) (lf 127552476479496) (lf 15638257831) (lf 15638257831)) (node (lf 3506487) (lf 1098960780235997206) (lf 3506487) (lf 3506487)))) (node (node (node (lf 900812294115631236) (lf 3277175) (lf 127554489745446) (lf 900812294115631236)) (node (lf 104465417232550) (lf 9371765731446508404766) (lf 104465417232550) (lf 104465417232550)) (node (lf 1522263958689046594) (lf 141303753916436) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 2023543) (lf 945832894810177548) (lf 2023543) (lf 2023543))) (node (node (lf 97316511015053) (lf 1116985074618228776) (lf 137455463252086) (lf 97316511015053)) (node (lf 135801968320663) (lf 9298077842039919706156) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401685) (lf 2105412) (lf 5973401685) (lf 5973401685)) (node (lf 139105067245757) (lf 9076743918260092289038) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 51129237069837) (lf 7526983229984559317008) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325151) (lf 8855419042361449857082) (lf 17114325151) (lf 17114325151)) (node (lf 8523603999) (lf 738665108095533064) (lf 8523603999) (lf 8523603999)) (node (lf 3326229) (lf 115455969345556) (lf 3326229) (lf 3326229))) (node (node (lf 1035927981531660455) (lf 7526983236581629083676) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 128107668906183) (lf 725162012774154252) (lf 128107668906183) (lf 128107668906183)) (node (lf 132506789159081) (lf 8559928838321111941132) (lf 132506789159081) (lf 132506789159081)) (node (lf 3162439) (lf 7248314394) (lf 3162439) (lf 3162439)))) (node (node (node (lf 42334217707533) (lf 3539325) (lf 1098993765584617540) (lf 42334217707533)) (node (lf 11879702673) (lf 8043744273325080887326) (lf 11879702673) (lf 11879702673)) (node (lf 46734814781461) (lf 108856349040666) (lf 46734814781461) (lf 46734814781461)) (node (lf 135805189939383) (lf 78069889138702) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1243039680132481045) (lf 927837185984978990) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 16711622837) (lf 7600896323561772761134) (lf 16711622837) (lf 16711622837)) (node (lf 14564368537) (lf 1126008769299300422) (lf 14564368537) (lf 14564368537)) (node (lf 1153061709118423230) (lf 738672804676943892) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 52228882882575) (lf 7379535378184181071888) (lf 52228882882575) (lf 52228882882575)) (node (lf 1515697) (lf 9372062992111659581512) (lf 1515697) (lf 1515697)) (node (lf 729121) (lf 74771354304520) (lf 729121) (lf 729121)) (node (lf 3490077) (lf 891795194289274902) (lf 3490077) (lf 3490077))) (node (node (lf 97318121824421) (lf 7895981168451274506268) (lf 97318121824421) (lf 97318121824421)) (node (lf 128657491869900) (lf 1107974028415385612) (lf 128657491869900) (lf 128657491869900)) (node (lf 59930564993069) (lf 1107962482066096140) (lf 59930564993069) (lf 59930564993069)) (node (lf 3162451) (lf 1108000964973576218) (lf 3162451) (lf 3162451)))) (node (node (node (lf 112711552966797) (lf 981863889644314640) (lf 9224317901636362715206) (lf 112711552966797)) (node (lf 133053390684306) (lf 8043618178033072422952) (lf 133053390684306) (lf 133053390684306)) (node (lf 134155184308437) (lf 945846092506480676) (lf 134155184308437) (lf 134155184308437)) (node (lf 136905641238745) (lf 9076473702282449567758) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 963870386017198226) (lf 1080973869248479299) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8389107771) (lf 9298122879135705120814) (lf 8389107771) (lf 8389107771)) (node (lf 138003676356819) (lf 141304022384748) (lf 138003676356819) (lf 138003676356819)) (node (lf 3252619) (lf 134148203429908) (lf 3252619) (lf 3252619))) (node (node (lf 270353) (lf 7379400274593406222360) (lf 270353) (lf 270353)) (node (lf 47834058006599) (lf 9372081016405773746266) (lf 47834058006599) (lf 47834058006599)) (node (lf 9445732885817342951584) (lf 945830694041976840) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3326247) (lf 945838390623371286) (lf 3326247) (lf 3326247))) (node (node (lf 3959808045) (lf 7822257242551085383708) (lf 3959808045) (lf 3959808045)) (node (lf 12322848423588720590862) (lf 10805690382) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16443662547) (lf 1044912086343434252) (lf 16443662547) (lf 16443662547)) (node (lf 3408225) (lf 945846087204765732) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p31344 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c7e37686f116521bcc59386ef165615ec2bb8571163e178c2f08aad163a46fc8d983f700aa016403b807f12ba27f40bf82590a320c2466a872f0e1a1d6c0a18145236e11dc26184d1164a26742239151237146fe37686f1165215dc1b4836305a247048d551b38dda1bc45948b2309921bbc59586110de62c9c58f85e1163a178c55686e306ce0d7433a88470e1e1cc48d98bab23522ed44ae859304b218f43198cd50b1a08bc0cb85c4a3671bb43788b29164613243778b2b0c221b8c33a88470e1e1cc43798b27163e178458e85e3155a15ec2b891bb07ee335602c807712ba05fc8d94b1f8dda1bc459486f3164e1bbc59586e3175a33c41e191bb163e20a43878847238233545918611099219d266ac6ed0de22ca45d691c119e20f0c65c8cd5073a23bc22b91bf09860e1c1bc91c3a1fa1efa8e0c2cf05a229ec01c899ca37f2eb467883c30dda1bcc59391bb163e20a438788470de22ca437185770ae219d48dec60f08fd2c7e37686f3164e1b8c2bd85710ad217c420e841708462c7458f895d07ee02f420751bb84ae096453d803712b946e62bb836906c6046a8dbc6ed0de22ca43798b270dde2cac371857b0aee15c41b4835d08fe052c30789fd0cea46c409b88470bc617843878aad163a1cc41fb807712ba46d612c91b3884602ea8d8c3090a3219d435d8845235f216442b51ada352257400b91ab823626728d4c57b06d20d9c03b80ca88db11b43f588448ee71ef48968194831b320c65987730319469e3b891a58ff61eea8a2d1a516151dce3b9914506f546960cb829ea3471c543a751a1987e19bc618519f86ee1ece2c187b3233b21444054c8597aa0854642519b8ae20da41ae814ea333165c882c60122091f96221870180061f944118700a32f15ec2bb800d079d1f063ba871990a21c623bfc77f0f820e1a8cac4ab0735464e144819493c7464c17f82fb13c5464e4ed83071411464621683caa31f0d542b48172a31b158436988610ff9462e0c1814a9837096c11545f98de610cc2fc4c198de617e2573cc1b18320daa3d3c7a70695294e13f860d0c0211e2517ca53012a024c5174a5394a60244573518383ee07f42cf81c48cd3460c1a546658cca163433451898c0e09fa8c3c6030cc1461638a8808900b1c3c42347eb90b21faa389c713100a15828c1c7a510c3218c43047518ea21d064298740a30321643cc517f89c21a0a3a9c83d0ea545f6179860b056609ea8bdc2f3056645e63058280a2ef17043424bc3978a2f0c1b5479b90921e6a8bac6030b2145ce2cf8590822b061408a4c1f89b610b41e74c1d983a307c1b551718a521b2a4c1c181030a260a899d1330e811e3e3aa88230f1d04660c28118a2df0cbc17a416d83020cc40b6516d907a1caa3d0c8630f4145ae0688f0a8daf1b9436b51698dce14641a581450f4e459e42c875aa2cb1b9c37585e8a2c721644135161907a21528afc5970b21457630385908fdf218c3f748258c0e199a3ecc82510c61f6240ec8511039456e88a81ae901b20342c1515981a237528abc77b0e87208c3a151558ae215a41b483550a0a033c0b851538ae215a40688504a2a315ec2b8800b227300341fb4a8389e644e2540c6f30de22a0c53e85ab15011f163fd87c48e171dfc221870b0fd1453e02782350421453605e80a8a29744243ba51498dfa1d4a8a3c01121c12de637986f116f11e4e3858792a28b1c2c3de51438e0a1e428a0c70b0efd44fe3bf83890f831c2c3e346fb8df60dbc3e08388a26f0dc489b472990a61ca289ec7c50ff61df289dc701000544e61b8913896f316bc2d88b78a273122489bc389088644d63e0913390a61f82381c6ef0dda175c381860b0d3d4396024878d86f61bde3d986f70deb1bd400147038bae1bbc37684e70a061c0c2c486a105ce31c46768cbf00a233dc2e991331a02164c2cb8cf3191243940e682170dff1e340c886ff0ed944ce2e9913186e244be22e911ca25b1c2c3b947038e0644ae2eb91298c161642893c051222f433487247038a0633b42eb86ef0dda163435082e70b0a1bc43818635220a0a0c88b444186e2110288bcc71191233dc02885d321ca085c0ca8811a2121e22381c37109ce340489084410fca1c0c4089116a24b43f43ef50e9800643a40ca473990a21ce2891c049026e04c2890c461186d447e3fd87e6a237446c2c1511d8b06110488dc8112233208c3f251178b06174c67b51158b061ddc429880ca227035c61e51118b0a1bcc378857b0aee16741e585cca21f04dc070510d8df61ddc0d8510b9022160a884c8510ed11c8642887208dfb20f437e5107842643341074b0780a602aa323c647160d441637886ef053218d2881c78b0df61ddc0d751018df61ddc0d650ff8dfa000a87ec8510f6543ee37886ed0952198287cc053017a02aa87bc0d1050143d60d990dba1b61dda879c5cf21e3160c40987058e0e1c1400150ef819a002a876c19321d7000c874c76910a21bd2873c13700cd439610790e3842e3222870c0530015437e1c490dd8f82436e37d86f98df2000a86cc80d21af214c3e050cb8b06432c10850d5907a1e32869c6ff101f203c2c150d18cc20aec25950cf89561152866c58321971e3441e880ea1931e2c863c8530eed43162d18662887b0dc421e50c3883e095c2d785eea18315ec2bb838b0791) (ReplayFast.packedGroup 6 0x2b062f28ad6935b1bcc37689ac951f1bcc37885cb0dda2e044d88a9d16ba16c4508c01d175526b62f085e715a5216637986f10af615dc1b3836303ee0f2c2cf85c28e1b184c889406d8e1a1bb43798b650dde2da403685e316362b023ccd1a7032501b63cc870d164a216467c85930de21804377863300da15dc2b8897388ee242e06887bb80aa002a383c6f30de2167c0f685c480db1e6438686ed0dde2da43798b650de215c41b4836706ba01b4383822f1582178c5ea8bad029e284402d89730eb700a401585ca8e0f01b43cc85a90e1a1bc43768b670dde2da43798b650dc615dc1b4836300b2003442c8bad170e046c2f189ad15821344168806f0cea25cc4278259084602ec10fc7150e6d01b63cc85a90e1a1bc43768b670dde2da43798b650dc615dc1b4836306ba0054592811b135a1344168821f12e601bc0368ac11422178c61991b101a6183c3ad421f8de21bb45b3836906c600542bb8b25023626b416884d100b21e6458885a912161bbc5b486f316ca09642118019043e2a3c560421f8dc6178c10f85f1197220a41bb870f0f76211c38386750ee2184c0c94b2586ce1c3437686ef16d21bcc5b2835d045e2b042f18c8496230054376857b0aee0da41b383631622032c5924b118de21bb45b382cf038e00543cc85a90e1a1bbc5b486f316ca1b8c2bb836906c60d7408d9111135a171426880170b2625cc14f806f00da2c445608a110c26178c8d84b0b82a62fea3ccc70d16361e62547c35d06ce1c3411347998e1a1bb43788b670dde2da43798b6506ce0d8c56085e319e216ac2d68b51151e07f401b803112e62c2c508919b00aa0212386d1990e190e061c08795a1b2160a386c6ed0de22d9c3778b691a0218444138b6285171c343cc828a84a71bc437785770ae218d431b85ff08ed087e12985e3060e087c2f891630f2946a6068800aa28b0da42b8835d029533a62bd836906ce00dc0654cd5905217ba628c7b306f52ca640585828987130c33a4b2592e6005c59248598de21bb45b386ef16d20d8c1ae860f0c261d6e14f8b108e8f1d6c42c8746964f1c444154b25823626b2591c36306ba0a7a034c36706ba01a40cf8b1d801a08ba034c36706ba002c58d8197007e01a41154b1b86ce0d741134b0b826a084c2f1805b01162f522e6c6f30de233d464581f50b9717342c285ca8f9b19d41dc884b0c7b20b43e646378c7a162431b4aad801a002a53dc36706c627f60fc81fb133b003c005495d83120a7a42bc57b0ae20fda3d5c7150f0d05860b087ab104f15dc2b8847e831b07d40d241618dda1bcc59386f11652058458d85ab083e1bbc59586e30ae20da41ae860f031a2ab412985e3060e17c4413870d10ae1aec28c8b24831b06342c986f10dde1bcc0b085c30b1a18d42e688ef86ce0d74422c197044d1cbe2bb836906c631420c6c60f0f56115c37686f3164e1bc45948161163616ac26686ef165623bc2bd857119e2178c2f08aad163a0fdc02c807700fe25744fe872f059e0b2c53d8b0b032e06323d5c6ef0dda2cac3788b29164618443798b2702c22c6c2d5857b0ae20d8c1ae8845163a0fdc02c899d163e33e42f18aad00ee01fc4ae89fd0f560b3c165914514f526762b8857b0dda1bbc59586f3164e058458d8845163a0fdc02c80550de22ca42d5857706d20d8c67885e3155a01dc03e807f12ba27f43d582d1133a314600580cd022d2c7e37986f10dde164c319858d0b8521162f083731971058637686f116521bcc59386ef165615ec2bb8161002a211458e85e1163e2c8c3088cf9079e32e42c986330bfe33a422f8c32963f058400a85770af60f2c37686f3164e1bbc5958845163a17842b8836906c630cc08d8477133a041c62880cf147f12ac07f484582c2005437986f10af615dc2b88845147e0f3c88885c50b2611fa51fc6ed0de62c9c4228a7b02c200543778b2b0aee0da41b18a3f0bc646b45564a3f8dde1bb459586f116522c8c30886f3164e211453d85ad19e233e42c98cd4908b058400a857b0aee21142d483ce908b211451f8cf919e216e458f8cd58de21bbc3008632963f211467885b90b6a28fc67c8161002a1bb42bb857106d20d8c8c88c33023611dc4ce85ff020e164462883d3232928fe37686f116521bbc59585770ae2183c308847f164521160b080150dda1bcc59386ef165615ec2bb85710bc646fc55691a912ba0fdc1e7805900fe16a44fe87ab164621148de872e908b058400a86ed0de22ca42bb836906c613448d5472f8dde1bb459583090a321bcc593842304b205fc3788b290dc60da439747ab8dde1bb459583090a321bcc593842304b205fc3788b290dc60da430884c90e5f19d442288470e1a1c3c3ad87311002050c05b856102b602348c78a3e82c315ec2bb8b1f0b520f3c37686f3164e1bc45948b1f0b5a29ec3778b2b237600e401b899d12ba05f42118161163a14542f087ab00b202ec39787d38e1a1f4c1f847ab8dda1bcc59386ef165617845ea805d0f55058637686f3164e1bc45948b1f0b5a29ec01b895d007226748e091bb0af615c40b083f68f57466c4fe41618dda1bcc59384230de22ca4268817d0ae20da41ae805901761cc4399870f0e221d243d58803021e0584592c14b13f9058607186ef0dda2cac371856906d20d5428c83090ac20d2c0b08171147d)) (q (ReplayFast.packedGroup 6 0x761b4857106ba052c37686ef150a2c543788b8500de0da42bd857706ce0d8c018811b079e26cc5b08b250b5625e46188b4917561d9c064801d020e014c5508c4f03fa033c0ce800a80631bb43778a1f02f6183c3788b8500de1b8c2bb857106c60d5400a84c305a2134422485ab0b5a2d845508031006e1d9c4bc805904b2108c8d880bb01aa1cb439a873316ee218c403882d08ee1e5c426874b0ce2043c31f80e301a2002c8db8a6b01ce03945be8b2b21820b040da8b6d03562c240498329046d112637786ed0de22e1426184d105a2005450f817b0c1e1b8c1b4856906aa30c45a4867501aa21345bb88070e9a043c07185f1001a1e0c005844902e231ac5bf812114d51e0e37786ed236e014c5358b0b18d517c637786ed13ca287a261c0150dde1bb450f817b0c1e1bc45c2806f0dc60da42bd857706c626cc08b85f1079200d401c876712f22a8402c8259084616b416780bb16921cd4255880716fa213426145f186d20d8c2bb86ed0dde26cc08b8015150a2c5450f860f0de22e1403786e316c2107c2d584cd1692033c5b18aa104ae0b3c33a88471096212441688290f0617c40ee806915ae26b410e8b6917a601548a84b638dda1bbc4d9802d001601544f24b498dde1bb42bb857108ee2d245bb4b4d859e0b44550803913651f3620f85ab099a1f32542ca110de21bbc14186010c6928462cb8593150a28445a64a858dde1bb41b4857106ba2a1442b814f15ae2da45478061143d284637786ed0de22e14037836706c6465c888800d16c226cc0fe8a10969b2d34068800b00aa1d9a5a6c5930dde1bb43788b8500de15ec2bb857108ee2ddc5a485ab0b5a2d8455083cf007200dc00a89b312f2096403784230dde1bb43788b8505a213241b4857106ba1d9c02c91b101aa052c50f4b49986232cc22f8ce4968b282c5954b1b8bf6164c589c59b0b212b4e2da85908d7714645ae8ad30d752c4625580fc951f2a3c0364a0b8dde1bb45888a0b16f92c160be82d109a20434678867495a721743afc8070ebd29461b6919e943b0e6c1ca859d079d286e37986f10b3a1712505c0e918ad273e50e8a1b141604ac4e74a1d943a29440908b44950b0d9c1ae8597045d27965e98c6b026e30c24d8c02b01951d9e1ae8367233208942b88369029a1bb442b806d136226b454289e48e2b1c543b34a8598da2f5409b8c3294cf01bc37886ed169a16b45424a1d824e047c533470f85da083a037c6f30dda15c41b4835d00de1c3c0a78a1c951f26b45ea4a698aee15c423b4a3f888a11da4d8c35d06ce089403689ad190925de1ae83550bae0bd2387c06f0af615c41fb806d00de0d9c1ae870f12ee2f52387c06f0de61bb41b3835d00c21c3a4bbc22b13591c3e1158ad280df1bbc37686f317061bc45c0805922c626c40be84d105a21c3c589806f228a46f2125c17d0a32034c5ae406f8de61bb48b189b1049629a40738b7b01c61c3c589806f16e615dc2b8856906d20d743ce84b501a2002c02991b901a6305c0a98be48e1f1bb4379806f22c626c45b9879d0f760334068827123661c3c0b04859a34230f23cec6f10dda168c15c86070cc51d2641687828e2f05f45b1470f8dda1bc43798b810aee15a462b84b516351c36424874880df1bb437886f31702458c4d880110e1a183c16884d10dc60d9c0068363151e07f42d48675108e1c3c3d488430e2e1e742c98253049629a45b981ab00de05840728325054d1c3637786ed0de62e0c3788b810aee15c41b1835d0e19092e8db86ed0de618dc005801122c626c43778b830de22e042bb857106c60d74125870c8c6f15a41b48355019a05c2125c6370c02466430786ed0de21bcc5c0916313620b4426886ef0dc615dc2b8856906d20d9c1b18355000e003454781fd0b52164c33a863310b2211c23b870f0f5201bc51f817080df2dcc37686f10de62e048b189b105a205f43778b830dc609bc0da8b49160a0bfc18f834b049609244bb806f15a52a3e00691630de61bc42bd8577151e465c1e5859d0b26171231bc601233246dc8b186f10dde15dc2b8836706c618dc31a859308ee0344005800d232e07f454751bd943a14640698b5d0e8e04328ddc7a9069546de1b48053231d2dce5b991b700aa43ba8dbc6ed0de6458c4d88c5500aa2dcc00586ef17061bc45c0857106d20d748d98b130c2646dc61e80d32373052c50e51b7a2c6315437686f3136201545b9800b23661bc437785770ae218dc0688476a3671bcc376856906d20d54138816102e203945344b738dda1bcc8b189b10dde2e0c3788b810af615dc2b8836706c60d74008800d03ee2a3c8cb83cb0b3a17142c9870d88fe0a7c5b9870d162546c60be8111017646b63a488490e6146ae2ca85c2a2c7436406691110f75444e431879ca22315dc1b48363001a046a86cc36906c615dc08b4cf1909a2eb6403874c970f015c0054b5d8612051254ec2cb0ce92a3637986ed151a16ac54e4a8d8de61bb45468b5c96cf158405b871110052d963a4884910011c4638887328ec3218c3b04b6382221d1c0a2483b90a620ea560c5970c6926b637986ef0dda26b45608b82953b16c454e4b518b2e069a508caa10b562842546c5ad15192c9637786ed0de22e143798b830af615dc1e78b610b5600645d54b1b8c8a2dea588c6f10dde1bb45c2864516f9) (ReplayFast.packedGroup 6 0x1cc4bc407989a2108c12c817f0b56006405d83b90e6e1ec43e840738dda1bbc1b483630aee046c4d9801d0af615c41e5847f16c22ddc00c80d5172500d637786ed0de22e14037857b0aee00d42d485ab07922d82034c01d0dde1bb43788b850f3a216201ac6ef0dda1bc45c280b7169a02dc0af8463083a1bb4377803512f205fc00a8069100e1cd405d807910621ec43c3882b105a212c3788b850dc601cc550803903ea26cc26882370ce901e603786e30bdd01ce02c86ef0dda15ec2b8836706ba07740c483f7045e2da402f8ad680d31bb4377803512f202dc231815f002a1bc45c2878500d206ac0f68aa1059e076a01ac0b702be005400e86ef0dda1bc45c283690af60d9c0638037006a016455089b3059e05f426880790ab22ddc2ad8ad700e6287c06a84c302220c043a68b15100e2c8c3c2818903b9156e37686ef16d2007403785e519f232e41298c328ab3007441340798dde1bb43788b8509a2016400e85770ae201dc03a8ad7143e0c1403c84c381aa144c38b441d802a007437786ed0de22e1403783690af615dc2b883670ab61564211841d12f22da40638037006a01dc03a8059154226cc56b8a1f059e0c1438b846781aa01e2231c0b7089315ec2bb83c8863f30c414f82891629057e03786ef0dda095c12c8aa1006e25e205bc015003a1bbc37686f1170a01bc3718b61083e133405b89b302be33d4618825307721f3c403882f0bde430c12c8aa1006625e2129c01d0dde1bb42bb857108d201e20afc6ed0dde02dc4d986f10de6172c0f6803312f201a62bd856906ce0d5403440b7816e038c37786ed0de22e145b084cd002a1bcc371817d05a2043c3a68807109a19d40af85cb03ea08de00e86ef0dda1bc45c285770ae20d8c1ae829f08fe2c5430a8b7682bf1bbc37686f1170a1b8c1688b61099a005405b80e302fa043c037841f0e9e1ec43e883b7101215ec2b48bfb02be15841fd840f16d9057e03786ef0dda2d8420f80150de22e1426680e302fa0b44087874f0f621f441dc86e30e9a201c4268675003a15dc2b8846300f102de37786ed16c2005400e83690ad20d540ba8a6b21b226cc0af8cf517f602dc627415f8dda1bbc86c89b316c2005437986f10b9607d411b86ef0dda00742bb857106c60d7414f8b1502be30f406b8078846f1bb437790d9136615a41aa836902ea29ac5b08015003a173462280b717d9057e37786ed0ad20d541b4817514d60a246078be5016f057c0bc86ef0dda1bc45c284cd00de16ac20f801d0dc615dc2b8856905a2039c5be84b90c7e19cc423884d1092201c400874d0ac20444233807988fe2dda034c40f048a1bbc3768b6d161202546014031900e1cd2017c259084602da016c17502be29aa00ec01d0b52284430786ef0dda1bc45c286f30dc60da42bb85710ad20d8c1ae835500620054383802d005e0f0c034814f143e05ec11b89b305a2134433a8847109a212440387310e9a043c071807919d217142cd84b905822d1203cc17b002a01bc37786ed06ce0d744bc803b04b2108c0fa8078846f1bbc376835d0ae20da4034814f143e05ec00e8031005e00542d48a110de22e141b38035007225e455082cf046e016c56b9105044908de037842304b215ec2b8836706ba02ec39a88070f0a07740c4822f07ee2a3a034c01d006200bc00a85a90dde1bb403786e300b201a44d9803512f205fc12c842301761cd4403882f0bdd01a602c8031002a00742d4860f0dde1bb43788b8500de1b8c0be82d109a219d442388490e6201a48da897880d31bbc37686f1170a13441688031002a05f4307801d0b521b8c33a884d100e1d3408780e3005e0f0c50886f306d215dc2b48355017a00dc0ba85c514d6166c07384b916f900be0168a11003a00c438385a90c1e1bbc37686f1170a01bc371836706aa2d8420f84cd005e01a44d9803d05a202f433a8245108e2c24424824d19a901a602a872e805f0d7400e80310de61bc42e581f50dde1bb41b4857106ce053c50f802f136600cc4bc82250dde1bb456b805b17aa085c5e2402f803a00c458f802d06d215ec2bb857106ce041401e80c708ee03445c3402d8062005400e85a91422183c37786ed0de22e1403786f30dc60da42b8835d000e0034129814f143e05ec0178b610b96107c266802d005226cc4bc82d104b219d442388490e6202ec02d806915ad00be37786ed06ba15c41b4800d029e287c0bd800f002a00742d4860f0de22e1403786e306ce00bc01589b312f20b442688259084619d442388490e6201e605d805b045e2b5a018c01d0b52284430786ef0dda1bc45c286e306d215ec2bb857106ce0d8c08d89b3006201e40718b0507961d9c50d814b000e00440fb8601056e18cc07f84ab08ed052e37686ef13660da42bb857106ba052c50f80d516ee11dc06784ab001646dc07e4079806215ec2bb83cb046e00c437786ed0de22e14307836906c615dc08d89b305a200742d486e309a219d442388490f5220040be8a1100de0d9c3b38a1b0022094c0fb86010f3a18cc534844914162cac13781b5169e2c24126831f06960bf417d8a1f00f22b5a224c06f0dde1bb4371838b088a2db45bf84170a6215842868509143e01ec5b442378ece1bbc2bb8a110de215c430089730c6500c63788363003a284437983670b96170c2cf910503ed))) (q (q (ReplayFast.packedGroup 6 0x18d441485770ae211e43788cf319b233b461b8d01104e11843378b6e905315dc2b8847906d20d8c08b8569096233746778c3f18ae3424230848b14b62c8407289ae902b16943ce86ed0b1a162c377869f09ce2052413c4890922312a3c2c6f30f091e0e0a6800b0b1a161437886ef0aee15c41b1835d04fa06f40ce8782902b340c66c8ced18e20dbc24487d180a21f923e7c2b702051ea63c385168f3b1bb42c6858b0dde1e5e281869e8f0f1c0c650478595322de45ac46458de21bb40378a8d0c8a16bc5af478388ee18cc14f475b8de61bc43ad477f8b5a16bc576474d960629cc2d88aea8a2f0d741aa82f50e9a145c68385a30b4a16a42c686f10aee15a46388cd91a0618843bf844905020adc0dc84b918aa299c54084910ece16b459e477f829a162c8a980d107ce33b41fc8a828ecf1bcc37885770ad22d1c321864116322cec15b84b88eb72bf453885ad15f5197e1fc84910e9d145e3a6875b0b42341c1ae835505ea1d9c31082bb0cbe33646388c550a2e454c0688ced09e6122c59c4517994216a40a68a7b0892145c54047678b42163437886ed0aee15a4332876705011d6e1b38355047e1d342d485a7180605342c583690af615c42b4836706aa10241f383e3015602bc282817122aa12ac005839500e226c23a6c74d0b3e33ca3a6c74d0b3633ca3a6c36706aa08fc6018d0719e616743ad8cd91a060fe41ae835505ea1634638862100a22a0c67680d10e9a1154240874e8e9b0fe437986f10dde0f443a68cf70e9e19045a58b330bc22d1a3b3c0cd01a212ca3adc14d0b161bcc37883690af60d9c1f383e322a602ac00580710eb6032a3a7c36f21bd1d36037801d00da178467b4737a236110a39ad11503611cce00790ee8e5f2a4454985ab150d191637886ed151a2a7a28bc3690aee0d8c0e681d119122ec400781170081058637886ed0a2e0584321864115b5058637686f10a2e05843228b008e5b44fc0d9472b8b562a6a38bc8150b051bf6348868f00391b8e356866f16950536377858b0dda16340a6869f0a06015435082e7008a33dc35c8ced0ba6083c1b890cc829b1bf4371835d06d20154046835505ea463c38b83d90ae20d741b4814d18e2188435c89db144e0484558471786ba0da404683670af6031c1aa82f50ae20d741b4814d0c422f6435c8aaf13b601744a6470786da433237ec05718051b8e1ae805506ce08aa35ccbd9043633da323cab10d1a2b32310cc7105da341a30ac95512e2026c49f45f1945e258a04fc153013e000c37e872a8bdf05ec06a82cd02211736310862b0b21156e13280c68ab31514370451795ba191c57e44cda192082a261c43704da0322233c42d0a3a15fa232c6eb0bdd118e0c280f502e9107e21a80c6883b18bc29286c687731bbc16f86250d01053e0c1814e863f099411542cf8c0e094e0688454846f0c2435c414b82fe017428b8144816f01fc18b8c1a80f3000c8a4812c80d30b44268856116ca0432016c05507c1007600e86ef0dda01a40168053228a287c03c800a80d3003400880b6803b007437786ed06ce0d74034814b001e089411b8ad7191608545ee414b805a015c37786ed0016466c50f8079803a1bbc37685770ae211fc5bb807901aa1cbc4d940798dde1bb400e85770ae211fc5bb8c3d184611740688c2880d31bbc37683690af60d9c1ae80cb12f2215c11586ed0dde2da456b805f151d00d63bf81b0805b007401a8c07005a08da01ac02d006a01e403483c3016f007437786ed06d215dc2b8836306ba0a7c08d823708fe2c544d980b7187901a603c802d003a1bbc37686f1170a01bc2bb857106ce0d8c1ae829f02962c542d68aa103fa07e401c806908fe26cc05bc0d716ed01e603c80b68297007467a8c830dde1bb41b1835d063d02de03786ef0dda2d8420f86f1170a133401a837d0b560edc3e78807109a00b400e86e306c60d7414f8237153a2c5203cc6ef0dda2d841b4857b06ce00540648979016601e2039c2cf03b900b60c48035003a1bbc37686f1170a01bc37983690af60d9c0168979019201cc5b085ab0b9a094c2ce91aa80e7007437786ed0de22e1403783c3006e094c55085ad19e900b601a801d0dde1bb43788b8500de0da42bb857106ba01cc007802d029e287c05b83c308fe094c5bb8cf5187a2f7406c85ad00b62c54550819715ad02de37786ed06ba15c41b48073001e00b40a78a1f00de02c43788b8516c200fc2d581f513c900b600a806f084609640bf803506fa1bbc37686f1170a016405d87370e661ec441688090fa21d2c0168b610b5613341db402d802a00d400e86ef0dda1bc45c2806f0dc60da42bb85710ad20d541e1847f16ee132405b8253180e33d466185ad08ca2a842b080391366052c168802d021d094e37786ed0de22e1400e85770ae211fc5bb80b708c2094c6578cb30cde331c0afc60d0b4243ea05bcc3d1846216422e85a102be30a2039c01d0dde1bb42bb857100e6004405b8c3d08fe308c5bb845d121630a20afc60521f502de37786ed06d20d8c2bb811b136600742b89145016d01e637686ef06d20d8c2bb811b136600743788b8500de006403c8bb504a62e4a039c6ed0dde0da41b18577023626cc00e857106ba053c03980b788ce287a039cbbd172602cc5f240358dde1bb48a28a1f0af60d9c1b480350192) (ReplayFast.packedGroup 6 0x5ec35d47fd82f645a23e6c6e90f9917be26585ee8ff71ba458242378dce08da3fbc17b16b91e8e378917686f70db41bd46758dd219d2339c6e90ce5050e0bd8142828305ec0a0414582f60512369c6e50da51b5637286d48da31b94368437586da0dd21bcc36d06f10dde1b683768ce31ba433846b58dce1ad21c1c36f07050e1e1b78386817705fc05d411182fa0442086c17d0219043e0be810e8d6f1b9c35b4765900e1d92001c7a300051cfe3d1873e8e4f1e8c393471f8f461c7a3abc7fb0ead1d163fd87448e7b1fec39e47258ff61c9238ec7fb0e391f6e41687da8fab20b43ea47f190921fc23f3c8630fed1ec641188348eab208c3aa473b90461cea3d7c83d103d1c8e41e87228f5b214c40c471b90a61c6a3d2c85110651e7642888168b07204c2c14561901215823cbc8030ac11e0e40085608f031ffc2b047098ffa15821a5c7ad0695000e3848002887f0dc421f444386e2110a0b2c17902c9058e0bc8162817305fc05c438986de0e220b3c17902cd118e2a684628ab31bb42ac441d8dde10723bfc6f122fd156e0c3855a883f061c20f4777861a306a017c17f005d1d9e26d91908eb71bbc8b840cb830e032a064c1870191031e0c380c68293060c0a441478306051a0bac18102e905c60c081708bef1bcc2fb45f58de617d22f9c6f30be51cce37590c28237061408d4117830a045a365c6ef0d951a1637886848dc31bb437046838de21a0a340c6f10d0105be0c0816e82e706040b946df8dda1b7a36ec6ed0db91b6e37686da8db31bb436c46c98dde1b22363c6ef0d8d1b1637786c48d871bbc36144c3830e130a396c8490f011c0e1a58561230a1eba322c583102a202a31bc7a50695145e1a587b10f5d091e02980bd010909061208351048d12ce1b780348877435c3b54161829a1bc437685770ad205821c6c36f0f290e162e88cf686d343741c2436389220e220b0c60721a2198a0a6c36902c2145c046814d0b1a162c2bd856906ce0d8c068838d0b3e16940dc840f001609f40ce81fd001a209a1c6c16101a20da40a6836706c60e342ce89fc871b145c046814d0b1615ec2b4840f071a32841f3875b0e061ccc1508636871b145c42385690af6023420786ef06aa0d9c1228af50dda2bdc1ae875b05ea2b7c1c6868d154a1f9c67f438d82c203442c6835d06aa1d6c17a827f11de0da204fc04d013d0da63ad838d0f2e0d9c1aa8517011a090c2cf877f071a167c679838d0f2e16942b4857b0a2e023420785a306d20d741aa86450966026c3108d03231e0bd43b38a810b5e29021c6c38d08761674679443b8a2e211c2b4857b011a103c0b080d106ce0d5411e858d0dde1bb41ae875b0f060bd42cd8281054218dc57b8af515be10ec3468d0c8c6f145c4238ca103661ddc429878b1a0e0d741aa82f506d202348c78621108e0d9c1aa808d047a1bbc3768ae315ca28b43448099042110ee37786ed15ee2bd456f843b0d1a32943968ce0871b16a41b383550a2e023411e8161029a162c068879d108e18dc1c6800b232e209e42b83e28f3b16a41b383550a2e023411e88470f051e5e2d2859f08911e16337864c89671bcc25987850b6216b45a947858de61bc45b585af16a91e0e224877f8c6e33ca3adc79d02c11cae37786ed0f2d11e6411883e88771bc43768af70c822bca0b0c517087616944238479090202341aa8367048a16846818ca119da05841b8804f054243d223cc517011a10ec2d285a10b3a15dc2b484790eb61cac41484b48e57145c2d28847011a0d541b382450b3a1cac3bf475b86d2463a395c517011a16941aa8367048a211c3788afd0de62bec2ce838d15d216ac67944798a2e10ec2d28847011a0d541b382450b3a05342c6858b0dde1bb42b8856908f20e441c78637192e0f9c381872a88f3145c04685a506aa0d9c122859d0eb633ca21dc43b0b461cbc23c47338dda16342c586ef0d42454c14044798ad215c42c5857b0a2e0234207814d07ce1bb42c686ef08f21cae350850488f3145c21d8569011a15dc2d184b106ce0d54121859f0b1a161437886ef0e5606e423c87828e57167c67984490e551cbe3c28d028c6f1bc431b44b38de61bc4397443b8a2e15dc2b4843b0b36211c4138481096632842c585690af6145c046840f029a0f9c273885519a233341b8870b035e07440e68ba50e6631f242ac14d06de33b4679870b035e07440e68bb10e663222413c5170876211c046835506ce09142b4857b081e166c37886ed06d2199415d81750efe209c66c470386ba0d5438182f48eff023437986f106d215ec1b38aef15f62bf4519809319e6255c3ad85ab019200dc574443b8876340a31bc6370efe29d42d58a6c887715dc2b484b10a2e02341b38355047a211c3c2843a8fcf1bcc3778af10bc62bd221dc161054215a42bd8517011a103c0a6858d0b16161437886ef11c62bfc57e8ca119da06cc3be87fb07ce1f9c273843b08ae18443198d00908f08d46504829829a0d9c1b181f90e6607ea395c6f10e5620a23c2ccd9091233b2395c6f10f0a2de4395482b86de0e12414c78516b616b45454769832a160c8ce87688e5b0dbc396482799da122c62a481590a21da40c847a9a18e1ed23c3d0d310a91d3627987368c6f1bcc378874c8a2f145c31b85a30f0d18de28b88150f5111e613a8637019a)) (q (ReplayFast.packedGroup 6 0x1bbc2c3816119ee01bc224884712f232fc61885d300aa0f8c1f284e7071619141b886ef0bc22ae48858373223210f24bccacb0bc22aea423ccbf186201bc1f486448dfb30c403784490dfa33da3cec5af03210d5667b8355186201bc22486fd8de21bcc56886ef15aa178465f864590a230da1aacc3100de11240af86ef0aee15c41aa8cf30b26165465f84751a02322422e843f15861f7c3098c1686ab30c465f8b85197e30c467b85d300de11241aa8597191216a41b886fd0f3a16c4322479d8b0e32fc6188589029a1bb4378866100de112467b85d30de62adc1bc90c10f6e1ee43d791190bd610f41f4872f89ce0f7a37ec5ab0b5a15ee566837886ab32fc1b88354889333dc2e98c3106e2085c6448597197e0d565d88d0080df058467b8c3102be16240a686f10dda15ec2bb857106ce0d5424086611a060e6c1cc84091806090c03782171912165c2ca8cbf08ea340467983cf08ba19bc5bf884715f101be2c381610902053461885890dda1bc43308d0307361024601804f19ee174c1b886ef08921904037806d101e0f4486a869f159e083c37e8d06889305841b383550902053461886f1073610241218c0307320e7467b85d306e22aa44238b2903821e740e385b90b6633ca0b0c15f02c21bcc67b85d302be2d5c61883710aee15a4258872f165243f45ac8ac70bc211242c98cbf12f23402224c6f115921bcc5638cf3089216ac55a4b5999ee1bcc2bd8577042e178c6448595079232fc5da8b5896af057c5ab81610dde15dc2b484b10e5e2b2a5abcb57186616546794c33a1c633da5abc5a91862057c377857b0aee15c467b82171912165c65f8475079234045da845d16ad30c60af8cec80df01bc2f0801c9853015c057475182a60134099875101e51f3e06687ce98470dbc8784c17a2120652395d0fd06f5057e2c3872b06ba0d5417a815f0b0e1cac3104b2f80e2032a371c0551559057e2c3872b087233dc65f8d0718e217441b68b2f02be305c67b86f10dde165c2ca8d010dc633ca60bd12719ed2cbe65f836d19ee17440289117197e33dc377857b0aee165c2ca8d0107922ed43568b2e981f1bec3b5415f9a06057c6764c0788ae0de21c0c64107012fee00881a497bb003c5ee4bf38902110a40ec81d0bd92fb63d28b2897cb07340d74bdd83c606925eac28903252f4e0e68191229606ba5e7c2a1050609f25e2c35d06aa0bd25dec9b107112ed667983a319b11cae304872a976311744ed4bab809a1c12574cae906f12e963d983788dff1bfc107419f800e067c13f4b93a35e1e02325c64b08f2442a5c2c45f186d2e0e0c8910d0ed52e0640687ad0b651c7e38f87c696ff078c0e04b7d809608325bdc2150c892de61d18b7296ef470c4154b7390562dbe54987be96db0e8c8cf4b6b85b21a0a5b4c30f029d2d9613085f696c70904121825d03852d8619d8172807300e4170811a96bf136c269839296bb2fc45f9857e96b7097c0654b5584e206825a9c0cd04fd2d3e2448388969b313c626836a96971adc8d787a69693123421f4aed8b2a07d41e18aed034a0e5c1338a8e968f12045a2c45708a12cf624084570899286e1098a1a905b20b41074b3b84c608aa599d13b0eaa04ba595c171015d2c96189825b06d52c8e6ea84691c852c865e78bcd06d52c7e6338c6506d52c6622e861e8c3719bc30d4b1588ba3c824b9c60b052a25ca585c4df022d2c262178b0584ce17da36ac59f0da92c0e74283a51a552c060e382a103612bfe1d28d6495fb12241c346d583ca0702334c6690da92bee0668f8495ef12041ca4af5853209f2579c4e708812bc6218855a95df086c0324aed8b2a07d41e185c695d710fc574c39d09020e62045c59d072d021e0458005010d2b96875819095c71a9c35083390ab12b7e354869f06221b2a56ec2d90d012b6e068827e95af0ddc566d1a703212abe1d18376954b07440d84aa19a6e464c69344ff89f213fc2bf4a9f8d4e1b2c1a686e0903b20745944a9da2122a0a54dd025046a3a6a54cc60908a92a4e87e837695231bdc1bb4021820e0082547c4290bed2a363e2838683d307a40e04a8b9f8611847794a8788c210fa542c5fd0e4f164c2c846a58e4e1ef2351c6a50b1e1a8a541c1cb03212a0611a8841854a06ca327c4790c9d204e409884094f708d40d947db8fb61e5a53ac795070d29ce26b868094e3139c2214a6b85ce0a841404a6985060b9c13d4a67846a083252dc217032928ce1d18386945b02f401f4a1f87560e1a50dc1c70349284615081c70385282e1d88d6093fb078c0d049e58cde18724edc8130b0526ce3c8820c936344d421f49ad820e03c43a1913a92f311741bd497385e209fa4b8c29b03c22d424b1c7970c7a0eda4abc2e7041d25560ef81c0929b085c42b48ef874a0e1a431c45d08c23c1a42cd00708be3c4a42bc1d90321215687f86f521aa442410787ff832a0b9c3ff4853a23e1dc2428c45f10112126382883f8ee21e4441a483d8c16033415b8280906b06441068833838e08c40e0482d842606a2414c66f101a209e41d864c90470c34115481f88ba10fa40cc71310cd205e1b880029027447c21f480b8df2435c1c34809887e201e892837a900717f48af4801850606523ffc28304fd1b361b890f08c9f193c22186cd09ce1aa2385c3710e1501a60be80688d77) (ReplayFast.packedGroup 6 0x1f045c6800f178606b43be8775234a44241bc80d903251f0601287c1035927ce0e38bc9000e15e41b0818106b615cc1b28353030a035406987991786003c0ce8b8d161e041c23b8bbf01fa120425584b3179501be00a8bc906c2061c0c18365030a24cc4bf801713aa43ec1189105054206d40fb8bc7033a06b45dd89f30efa035c0375105830a060c4bf8181137a001c07d89f901ca2efa87dc183030226f40c38933000a029c4f48091177143d62fb85c6a1c7041c61950df87620e8c5d140a58856029286ccd7f1b260e8c6c442db85b60b4c0e1481b88d2206a869c36d0e09206e1d8866f06f2206c2d9403586da0e9401a50d189e6110a866c521029d25061e18396925700ec02084350ab508b64a080e5125508a611483590459430e11581a089770964211846481730b44268810f235a02e225bc4bb0aca12da860c4d509613c86048832902cd154e16a825d036a07ea253c2d10ce105d62a9817481f3034430680f9050205b41988173094e3c8207cc60d01a20cdc07c81731e43151c22a4f1389e611026eac58f0b1607140e1827d05020cbc12e82db052e0daa6b2c4db09a60e62111c66b0cc6127434242218442088c1b54d37887e44941bc4d0d8672152c32e86e0883b0c5420e481ba34a206a684c05708120f8a683c5a516e20e6c26a83ce9a07122c21f4d018e7e1ef267fc42f16c933e60f1800f0b2a167c36a81a717ba33de0e1833505a6007264bcc97034d33d636286cb0ac6147c37086a899e70f3c1cc4cf1867e154c0b94cef8a3e1b22676c19d038133a60e0858503490b662cf81e505b2070a052c25f014a031a641c33d1905339635186a90bfa1b2a670c397073631362a08c4c97272e4c35b4cdd8a56053a66cc7b506f133560d482db0349334600781f1034d33361d88376998f134c25c4cc3801e078c65c4cbf8a7a0c9c3814cb9834a0c4c0d34cb3895e03fa657c1e5194b167c0e14ca197ba078c64bc585038527f600789fc9917135c3424c898a9e1b7a642c3a506ed320e2a786e098fb0b8407d4c718b4a0712636c107004900e6271803898d717040fe4c6787460de262bc503153131560f681c0989f19742ac4c4d89aa119a625c2d5188903e619b80f90a9a05d2622c263061a0daa61fc46906f130f60f28c378b3e1722618c187030a30c2619cbc706e62efa618c00f18610dce0c0818506e530c60f1803a976b2ed41bd4c038fd210fa5f9c3e906f52f6621f87e9178b013c0014bb5a24a11025d8c48b226d2a760e581af153a1dd25c2c60d08a12dd61308c1896e316941cb4b598a9a05ba5abc4d3169715242bf4b318a060f92592c60b04fd2be6198854702e12b5614c827a95a7182c13e424780a602f4006824701060c5c8c54ad180ae175c1f24acf8caa2b72566c4d70d052b2e26984450969157e2ab855d0abe1a341918b4a8f470b8c3d14ac981a613140864ac38a962b0a563c54d01f20cdc0b84ac38672197436e4abf8ba62df255ec3190d912aee26a84e301fd2ade300829704f52ace272811692ef16e4569428da3020a323a3c747021923de27286848e6f16540d146f18a0618241f2800908a5188628e852308a5007600e8b2489ff007427f4467803a119a2bfc01d0afd0dae00e836a86bb003408987fa829b12241c1406d8dee0de200ec01d0bae01b40a69128803b0d74300801c870b139c1fc83e6803b341c1c2801d0c4233da377c3e90d730fe41f1438586ba181c3778d07070a340c39b86b90de11cde1ae87370c02340239bccf70dde0dc468383850d5a2ca43d291210c311bc61b886410e6d1bbe1ae860d19d918863568d008ae315a4532436782422822023c0470e090d7667b8d0700da1bc437785d10c420d743568d010c6a466414190e3191206543b690d5041e0144638435d8c4201b40a6859106ce0d742b8822721c61bbc4bb8ab28ae3188468385d10dde0d9c1ae88f70ae208ac02a801100162f140688b4319da1ae62798c708ae34664680806d0ae20fa455b86b9002206a465f8283186e11a430f837b1573469441b4ab78dde234440e45718dde15c45ec86b9157e0fb465f45718ae20d7402a80112316022247bc06d029a16443108d070ba2139c349916112ee1bbc47b880e956b187c2208aaba23e20da429c85308812aa61eb85908f331e641bc4a9783c6070a52cc4e7145710241f34a2786da43c2507c4e717e5264e29f832b231903b63a180ec92f3283c52c811f1661211e4da8a2b024e289a3fdc0bd00791bf60e881ae8de70bb410846ed842e2b92322c217032100d624882a50069190e3c9820e8aef43ac54145699686047c50c4449809e432a1b9c2b701f5091e006824686ab07b411f4161a212064a0afc8050f0503de22e837880df46941bc406d80da30c41b885890b0e1bbc376836706ba089c2cb8cf700de341c34f84e7197e34042e9912e80df33dc2b8806d06ba0d9c113857702be165c23a819b0b2a30c437986f10dde32fc6808cf308ba1ab45b88b750b5a2a5a036cc310b0e0584037844919ee174c1b886f3197e211c0368abd158e0fb45ec910b00aa44641f183e50716139c55b8373087901b64238cbf0dfa30c41aa8d0300de112467b85d306e2057c37785770ad225e425a80e30c8a2f641f6885100da190c5948aab21fa03dc1bd8377132611742d587fa8c8b)))) (q (q (q (ReplayFast.packedGroup 6 0x6b408e806d0a26058a036cc2106da01b20b1c06f011e30840d681850302261c0c1897f0242047c4cf89a700220a9c30b869902c626a442e875f0fed185e0c2818312fe06044c381ad023e267c177c35b06a60bd2153c36106b615cc0c2860f08ba0a7c61389990a06185c36389a8835b023c60941638d0e1a644d4812986121ada047c06f0302060c0c2812912fe261c0b1811d18ba06140c08129130e060c4bf806f02c604740088c59030a06040948987030625fc0378163023a00345cb8185030204a44c3818312fe01bc0b1811d011e00441ad8365035a0a9c1bc87b50f7a1c6c39f802501be062c1138990854f061c0028181030a04a44c3818312fe01bc0b1811d011e2fa4054800706b60d4c22b851308d2036422f8c73133231942ff845304de266c19282a702860c244d4869905e90a9e0c28181130e0d4c3ac876102ca14fc4d5869d191106b60c28181130e060c4bf8007133e0c8417e81ad08ae144c234845f028631cc63287590bfe2e143b087a105020594177853f0d0e2b0c4d541ad8af215cc0c289a306f21ef439f80df0506294a0b1c1850302261c0c1897f111e00340088007035a058c4cf811f054d058e0038011001a06b40c28181130e060c4bf888f02c6269c09082a798b20a9c3e04163835a06140c1897f111e1d940b182a781b201b20fec7190de9058e173836106b60d940c28999053e1804137816318862e5415381c703ee07f48c181930b3e164c118876d0b2243542e78210854f0d841ad836506a606144c681d903962d346528c4682c706144cd8181130e223c07589a50dea1c64884876b038e1f045cc82a718ee07441528c8102c63232153c2a703851f0637a9109030e060c548819507d21e7e10980868ed700940c98b98854f15e42b585a30b4a12e20d6c185111e2e8463c81ad054e1d9462486f50e3200940e381cb03b2323c658859f03860a844d68481073232a424882b919891d960c2818312fe060407e80fb147e268c06c826f13310a9e0c28181130e060c4bf899f023e31720d6c1850302261c0c1897f134e048462e412980de00340088007030206140948ba1020e005c62480fd01f60a841b984811742041c624857906c2060c2b98365191e07dc25989d51952035425584771511058e1b0835b0c0e166c13e829f0b2619dc2e44129800a001c0378011001a058c00b8129035a01445cb41ad86da061c0c180030dea2a443de910907d20de404380d7042606520b1c36d02520d840c0818306ca1e6458789bd13aa07dc0d581ad036a27e407282c5064a0a9c37a879f0eca023c0288162845b180413e41ad830606044de8187014e27a40488b8f020e0dcc5f3412986c2061c0c0818306ca06145cc8107002e310c07d8129137a27540fb81b5014e06b44f44129830a06045cc8107188603ec00b8361030e0d94069812914ee28dc0fb81b5014e2b640d6c09117d504a60c2818101f60d841b2837304de07dc53e8a23023e3162037c361030e06040c1835b06ca0d4c5e4876b00de24f44de8acb14462eec0698799146e06745e1406f8ed62f241b68361030e060c1ad836506a62eec0d68997126601bc5e08acb171a04a40078bcb0de906b65dd876b030e060c0d6893312be08b4069895b04de25620d6cbbb0ed62f241b0835b06ca0d4c53c8acb177e2f1c3e0910500de0a845c681ad001e1dd45e5cb0f17852efe3b58acb17762f241b0818706b60d941a98185177e2e34618804317861e6487d81b522092efe0d58bbb0ed6001c8714b0fa1fa44241bc80d703252b2e0c38185038e005c0218b8c8ed706140c1876b12fd265e08f8bc08ed71f0411681851336061c4948181130e29e44cb81bb222e06ac003856b06e630cc15c8bdf161e2b2c3b54b0f830a26941cc849117951dae0c381850f8208b44cd89290302261c53c8997036a010c5e489a3177611a406c8bdb002508b63e080070af215ac0c38181030a0a8407d8bbf0ed6071c02181c3171a168c2d28bdf09722f2c248822d002e26923b5c007030a060415080fb177e2c3c3e08bc90ed6078c0ce8b8d1776041c01289990e36036466c476b800e06140c082a101f62efc5e4836d06c2061c1ad836506a62f0c5dd87991252261c88b80eb134a28fc4d180d903261dac3b890d70e0a023c5e88bb88f330354069879897a300140c3818101520fe41c1840917952c3e0c08185144603944c647c18f822eea53cc005030e060458747c1830e06143e08043171a2f1c5e4857906c215cc1a98013222229e488a898d03a22f442ca911b0582166c2e486772219446e88a91170f82061c0c2804300262f24003818101fa28fc4d1846901b22f6e5ed8299133128fe2bc8573147d445e0c28181130e269c0908bc0a22b1f040c3818500862e345e380132222001c2bc81810ae603540698107177e03f42409115002e2a24259847709562f2a88ac579030e15cc4b28959053211fa53cc187030a29e44cd801712b544465e480070af206042b98185054203ec5df82a5020e2f7c303827d0532443623f8bdb08d2268a3e0cbc7000e15ac1b0818106b60d941a9818517761f0415080fb177e0a945ef860704fa0a040ce81f9053e166c58d86770cc627ce34d86de8f83071c0028187030206144f98929130e1f04587c2310122029c5dc47c197920d841ad836506a6) (ReplayFast.packedGroup 6 0x213c0188bad0c22144628886728c23217c35586a30702184435a866f19f619a630185d70d4d18460c183650afa306450a885f109e061c49b842309a20b44373889d0302271c1c081770bb219a435b85610c22184c0ad81570e2e00bc086873f221d19a6268856b06a61acc31bc4a70a2318fc37042cf8dce060c0c389370302271c1c0856b02ee15f41b2835319fa0b3c36e89cf0a7e14442d48c19142a096433445118302060c4e3853f0dce061c49b81770992285412c84230a2e1c0c42786b30ce913262be83650bed0b3e3738183030e24dc0bb857d0c7e0b3c2d48673109e145c128c25104b227845828a14859f18fc1c086e70306061c49b8579030205dc2be857306ca306450a82590a2e21a442786d10ce213244e7860f142611d430380d10502197416742a985fe1b9c35581810306271c1908187126e12fc1c0857906c205dc2be836505521a8c4e7863718321a0c3428a150c7e183c12c86d110ca21a48d785170d6e0b2428889f50c52284a31bc38119fa060c0c38937030218dc50a85e10bc625e44f087f1176e006400b8a0d0b82275a3f8c1870afa15cc0c287f10b8244e401d47f1830e0d6c1b28185008600f40fa8b1c8c6f060c0c38937030a16f42dd89d70086005c5db42a98ad60d4c37082ff0dce06040c189c70642061c49b84bf02ee15f41b2863f0ca627ec07282c50bee285412c863722260aa224ac7830fe2125240cc187030224ec12c8a4a8d2306040c18a4d0242281a1b3c18103060d9a344c181030606144be812113090e06343856b06a61b7c1c04647805e04dc0864571823e146453244bf8302060c0c28989023e26020afc6e905a213440af8672870315cc1ad86870d92061c0c081830afa273c2b889d512c20e0412882590c8e2c1459f43818306280c2b9835b0d0e1b245a1851906120604524853f065606144d0818712c21b940bb857d06ca12fc1a5851710d2213c36b863f0d222cfc60c85a907022d042dd8b2d0842133c38143818306280c2b9835b0d0e1b245a185190d120604524853f030a26840c3896111e61b940bb864109a22ce43898675084210643568b2d07022cd41c58cd28d2305dc28b8831030a26840c389610af20d8421184bb0e0616a42688683168112fe0c08a490a7e0cac0c289a1030e2584372857906c205dc16682c505a20b2453f8b1716822c342de8b3f08461a44341896f0c7e195459b86d7167212fc40c46918b5217042328b2d105e133c38945bd8afa0d942de8c188ae306040c186910d1a15c24eac18103061a2c1b3c367149d26f61ad8365044d26ae16982c09353122454349a78012175c2818b31089a148c4d2cd650afd268e06c837a933f0dd43da87b921ae446441583850881091619e82450b461b82431c39707360e742408d3690b3218c42c499b842a06424ccc96919e5265e0278a66932305f40bc848b01dd26361b783a314e9261e0bd817f0096018a4bfc2dd09be046a264c4c90c2219c24b7c2df0c521a124b6c04d000525ae028800292d30e64213839a92cf464c14485830bbb177430f496587ca10941f3446388c6136407a834f022d257e22e89e492b70a64300863a92b315942b38a1c9293175c56f4933865a06a46258b509253109430486210c122a645ab8452911f117c22047f7842a443c0ca873b0edd1f0600690e08f430db4628479f855e0a4c13d479986e244723b5c23f014d1bee37d87e08ecb0e2489a843c8ebb061c0c1801101051d1e1b2835304851b1e14c8b5083f300f400781f88c6317442c146178afa15cc1fb4341830e060405441d3830e06040b1c409015105060c3818103060114027814100a2012c5e081d30022058c04141d386b60d9411381d2854f31841d28b9683a7061c0c08183010e058e1e880a8828301445f4411d874a01b2084c181030a033c58840978cee18d2047c6ad103901be2bc856b0afa15cc5ae845f17ed01b62bc81870302060c2b98185000e01bc008800d00da24cc494893d011e0354069896512b211fc314862f0c62183c4b5896d05a213441848519012e28fc4b48121028631745cb8c590eba1e6440281d90ce9025e0c38181127a0614494818312660d841ad836506a603f44b380e718862e546248799038e07640e58b4d186e311a047c18700da06144948183126601bc0068011000e0d841ad836506a62e445c48c2115ce023c0848a3f012e259428984cb0282304c0c38879030224f40c28929030624cc0bb811d02c61f0416681d3060204340d6c70d237505061a083430e8e0512084c187030224f40c1893312d20484609409786c201bc1ad835306ca0044573800d172200140368c21012e072c60e81c703b230b42cf81c10462074c0c38181127a06144948109000e023c5c48879030624cc0bb8a3f12ca144c0a090ff0f824354180818b028a1d7c1a58321041105060c1818700da24cc003808f147e25942898353030224f40c2892901ca256c08e81410eb21d840278c4f12de14fc1958164812f061c0c0893d030a24a4072895b06b60d841b2835315ce25240b181f7036a029c4a9809717c5023e0c38181127a061449480fd12ce039c605406d80de00340478b9100da005c1ad836100220d941a98ae71842058c0288c1282c70db40c381830dea2a4488483e90f3e0642036c08f0302060c0c2897f130e)) (q (ReplayFast.packedGroup 6 0x142c50486cb0d2a183c03984a70cb2091432d8843140202344fb876101d6059a08fc02f0d121344168818703060484498842304b21bac034853502ee0d6c2b9836502be1c0c38985ad109a274c338860f0d960d9c4f18303108a27c2086c18302421a240c081850b6a06b44fb810101ca314a039c18306b615cc2858507141227fc2e686ca80d3061c0c1802f024224c43448181068a0cac0ac815506520c944e789e713ee13242da8a050d22108c05c801713a606d40a2402f80e615f41b28123030a01cc4d0811f1682134416881dd0306280c0c38961030229240bb835b0ae60d9412c842300d215a436486cb021a00bc1808305027204f45868ab12362005c4228a7e821b06144d0818712c206045248183065605640aa8329064a273c05c8ae1162e0aa400a80170aa629fa017c15708460964381834b027604fc0188bad005e054c086415784b2055a034c25909a20b44184806902af05740ad8157069600c45d6864680d30c2428c842304b2134416887030ac205640aa821f005e04dc034411f83ba01cc0c289a10306280c0c38961030229241c0857906c205dc1ad857305f2047c16682c5059229fc58b8b0d0b7a16d459f89cf084614fc11786cb0d021e8c2b4863f165a14642678992845f06144d081831406060452481770c1e18a43128b370ad2144c2658b9283bb01cc2be83650dd6048e2fb8b3e823f01cc17d82f9023e06144d081831406061c4b0818114920e042bc836102ee0d6c2b9836506961e9c8dd8031175a09448d7872d165a0b3c53f80170bde2cdc09186cb0d0a15a42d485bb0a3208dc0ee8b3f0312108c2f180bb1562016411742cf80e60bec17c811f030e25841c085bd059e108c59f42fb830229240c1832b064a273c2da8b1685f3060c0398a03030229241ad857306020c2458684bb0ad10b3e0c289a10306280c0c38961030229242bc817706961e9c5d691af04a22cb43d18123166e144c26580d50e06055c0864251975a00c426783208247183c31185690a321ada08fc18712c2095412c8a7f0b7a2cfa039c381030e06040bb8183097e094408f82fd128601cc2aa855d0aae132c26284cf09a2297452f8a5514c6048c0d689cf059e0be428b825504b2289423a8a6085f315e40c082cd0592289451c86290f450b3e2bc8361030221a442f86d30c7e1a04307862308dd06b62b583530ca21b82091c18103060c741918a3d0b6a273a039c18104a2047c0c3894305fa12fc1b0817703060d6c0918a25002e095416682cf139e132453086eb084606b418e8a3d0b6a298c2d682f9236202ec069873114722014396867500e6183c4ae42f9859a095400b818103060d6c1b2805900b604dc4238111045e1d2c0c4874900e506b61668255002e0d2c0d6803105f50b3e25f82cd030e060408f894304aa005c17e81770afa0d943728323035a0d2c09b80310176108c16741238302094408f8187128612fc1c0817703060d6c2b982f902460d0c16282d1059228f45318a390b7a298421185b5139e0ee431f865514be14e436988670e2615c425dc6250d950ee60c0811f030e250c17e857906c20ee43418add0ae229942d4860f0d6e216c59384ba8b6b15ac1a986530dc1048e1758122828b0d941a9823e8247094408f81870302250c2be836502460964167412384a2047c17c81870302250c17e84bf070215e40bb851723760d2c42f870d00620c8452a81451472048c53187a30c1e18942b8846f8d6e2992091c251023e06040a28a39097e061c4a1817705f20bf48dd870d069600c41908a5508ea29843af85170fda217c458812306b615cc2da86cb0c1e18bc52e8513029505160bb8251023e0be417e91bb0e1a12fc06981450221052e06a814b152211ba2dac25105fa047c1c0818103060d6c1b2857114ca08dc35b86130bc628e4422884688eb15f41b285bf18310c8600c842102220bee09b80ba85f3060437586e914c216f453141458302094408f857d06ca051437582cf8bee29820a2c2510302047c45884bf030e250c09180030f7a006452a801501a60bf41c0857902ee060c2be857306961d7c0a58979028a29741ba8cc9079e16e42da85d70b222a143048474828b15f42b98513028a0a3e02c83f684a312fc1b08187030205dc0c1835b0ae60d944e389370642094450c86cb0c1e0b3c312862313ea284c17c82c901ae132c5c481ad13ae16f450a825923761c343cd8111051e005400c818918d628320d6c01704aa06b408842cf8ae60d6c0c1825114321b2c3078181138e0c840c38937097e15f41b28a1705a213441678c19142a096421186110c6e0bec17c89e113ea1acc4eb80170b5a19d442582990e2208bc02c80ba8d670d6c1b288448c6f060c0c3893704b2134416886e90c1e15ac0bb83530a2e213c31b46118306094450c857306b6144636486cb0bfa175c35442cf8306285c374857306b61b2436585fd0c1e06044e38321030e24dc0bb857d06ca16a42c986750bee213c50a82590a2e0bec17c89e113ea0aa4354858b108a1712154c56b06a61a5458d86e084a306040c189c70642061c49b84bf0afa0bfc1548a1705a2134416786110b52094435586a309a20b44373856b02ee0d4c28b884f0a21184635582d109a20b3c35186e70306061c49b856b02ee15f41b283531832285412c85170696) (ReplayFast.packedGroup 6 0x184627381008bdf201c21e4025820a00922efc3890bbb0fe453883e68bb70e8c2eccb7706f117062e985828b7b033c55645bb874a16e61bc91c3070d16d600690ee8ae344b43d889668ad30e8c0bb455f8a060be449483e685ff161c3e291a505fd155e1b6855722b5157628d857e8aab07341b685550aae080c1038ae48aaf1c5c878912d040206422aac1cd17ca456c3be87750e0a442410281908aa712041a5454587860e6223ec4af073111ee23e856d08f514fe8a581928a2314e4288837b0f7a1ee489687b10bba0652288c5df0bb60654288861e8a730db488587170f421ec4896861f0bce0652299c6ad0bd9146619287168a27122c4c645118f621dba286cbf307c9141e22e836287eb0fd42bf44ef955618721b1c48b06c5134662683e6894f3a244b584a70e2d132e2348e62897f015425f44c980a23a2225fc50305f20fd44a444bb8baa43c2253c5d31d7111d62ea85d31da511be1b1848b08ca174c73d446d80a20e8c1b444658b0e0e021b1c58706c5108638282170ee2464a1dcc3e307ce0fa42738bb487031e643d0813589ce04d21b9c48b12d6300a09ac3e907c902260709193026a084c044436788ba117c7354363887e1f843ef90d721fa0bfe1bd86ef07110a3617f828c86970dc44ed434586da2a420afc59702bd088e2d0822286871674576433f8b2e24ca195c04b15dd0c9e18486ba864b0dbc00142c985922b22191c00d0ff50c861b7836280e7166c039431d8b2e256a129c60d04a5058e02b816285fb033c86742fb8c021e7a17cc5d716610ba6066837285cb086c55f42cf8b2a30f2166c5d70de10aa63008ad48277033409d4129866604a2153c4dd12dd074e02b81d2851f16941cd42598b3a25020bac33f02e909462d28398849b30c467c424b89c21e8a122c2e511ed08de26b8ace845f03445c2421f85ca2aca0eec529157906b630690f6832f183456d417788ba2bf424489b082bf180414c8ad504fa0b9c003882c82bb0ec41bc415985c2045a0abc5250d9105562d285908297033413e414588c21e6209ec491070d04ee30382bb04f904e630086388257093423241298d3a04962a286de824706d411f411f8fa61e02086c7a50c3d040602a83e481d7203c86a899681d31814254845481af1f9c3ac40d398ba15e42be82a701770f2c036408f8a161a3c27a40738b2619dc2e2406989122ef2018c5d1011d00be11880a6802f31bc0c08183005e005c0958127030a25ec2b58353006201a437086590cb604044e289b901d2314a034c0310b160e041ad857319ca3412018c38106b615cc01886cb00e615cc1ad86cb0ad60d4c37086690dbd00c60188183005e005c09581870302049c49684c91392108c12c86eb030a25ec1c081770c1e01a44e6850b05fe1adc42e87130996131426889c3138a272c31481ad136e273c164855e80d300c40c1802f002e04ac0c38181024e24b426489c908460964375818512f605dc1ad85730d9217f403486250c5e18b44e589c30b220b4426885070d2a1c4c4e7832305d20d2a034c57306b61b2401780170256049c0868183030226dc2b9835b0d9206144bd86950b9a270c06b8c34806300bc00b812b03060604093856b06b615cc1a9852f0a6627144e786e10dbe197432b86590bae164435386cb0c5a09ea00bc187030215f41b280691276005c21185f71495005e0c08069005e060c4dd8017024a229c1c0835b0ae601cc36490f319c9005e0178689002e1a4426882d1006206040c180691376049428688a7070215ac0bb835b0afa15cc1b2835301761c4c426885d0bee1b84525863f0ce2183c3658367046e176487840bb805e005c3488181030601a44dd850d0d1214bc2778a4709a206040c189bb0ad60d6c2b983530dc21b7c31f86590cae175c35385910d9618b4307862b146a129c52280d308d9005e018818100d200bc0c18123002e03ac2978533148e06b44e74031830201a41c0818306b615f42b983650dd61b943738b8b1496273c5278c1905521b2a00bc18100d2060c4dd802f0d1215e41b084cb098a133c5228a47148206b44e7811f103204a400b86830d0a25bc32a8623146a28ec1b3830301a60b2419387fc802f047c40c81811496048c0c3893b0b5217045108017017600c44178464825306040c3893b030626ec2be857300b201741fb8a42823f15f41b2811e824706040c3893b0afa0d9421184211496290408fc5bb183103ae0178181030601a44dd850d030e24ec34481770afa0d9438987810ac221748b387eb043e468c0758a4b183216f42dd8a2114820954166832081d700bc0c0818300d226ec092850d030e24ec344838106b615f42b9825901d6183c3658367046e17842f18a43108e047c51a828f0495047e0c0818712760d841ad861700b202ec00b829f032e2882075c181030e24ec0c189bb114e0d6c2b98129149e1b2c3118625148a28d416483010642052a034c35b0ae601a428880ea821b175c67240eb80d20e04039c6a31a0901a60c1802f024215f41b280690bee2812034c02f0242060c03489e7030e24c429a86890ad60d6c2b983530dc21b7c086863f0d22134408f850b14121b2c34a860f00e6129c32c865b108628044fb876101d63c82034c069005e14d409086890ad6060c1ad857306ca0d4c37086df0c7e043434884d1023e))) (q (q (ReplayFast.packedGroup 6 0x212a4c2d01b0ba240824c0d0d70ba620324bec3b103b22b5a3cec583101e2ca48d287af22121e741bb497b857e070a338c3e707f22de218bc67100fd021689a844280ff001c004808501060c5c03f497980a23a124b7c1d921d90a16236828492cf0e9461f495d88be0de2253c45d094d0dce1b7837292b70e94415494188d2427a432c79510d105660ac803e8a0f0a2423480df1a020dea236c0d10a0e11b483e465d8fa600ea236c5070cba033406880090b0e0dbc23683e707c60fa44a1895b0b2621947dd905b1afe250482c486586de219479f8ef71a8e3cf44a0c0511281219643283a5068a0ddc02887b51fae3d8438d889c90cb358c86c886492b703342c3800907ce250c1f183e901a22574793895b20bd25764ae8ef712c2351a4aec36f12ba3f746cc896180a21c424aec46905120dec3de873f12d6037c6b181071ec1250e004894288db141c32e80d108da41724adc36f01a23eec4ad905a88db03444ae83f90b260dbc84b846d1fb52576068836f21463d047ed909d12b7085c02890eb2325187e23482890c3d1fb61d285d8804302c405e8d93074a00823adc75b0d4d141e28387ed20a1250e05e88470a8e02a24a0d0eb129924de12f836a926720bc79a49318ba643c23f6c5070fda24a62e990848fdb0024232845f1e6d141e3f68506908f0024423479d8f3a17aa47bc2b90ccd22c60288d5e913b0eac0ec8c6c90d3122c1c4486780a23bf23f6c5930fda219c1b880cd10d23d747c185d300a21462434c58700120f9c27383710916110c3f491192216174c4b58fbe90cf00242c383e307d20f9c2738371109a219c004858707c60fa40668ee51dce2abc8d285c090cf0dc424584430fbe446487e910b155e174c7a247ed87f2219c0668f851f82122c3f648678b260fe42c38867019a3d1c774848b1031219e066800908be0d8c23285718ba63e72044c00700120a2404445078a0e19742b890508ecb117422f8f388ae33cdc22f908d0512144484245078cba141c2c380090eca0f9c2738371019a15c47948ee10916110c88c85d3221515c63b2858700120f9c2738371019a219c2308fc30ae23e1a433c58700120f9c27383710f3211043ef87e92212000c43385d320d5219e10291928ecb0334795907107f211847c286fb89161bec681457189161f42286c00907121d943df84e721fa1432283c0cd001215c477485071ea515c6066800908be0d8c7ce845f1f420a242b8465d8cba2172432c0510689217e1fc85d890bb034480a465d8cba403a37bc6f702b9216e0a880a8909f1aac34f4847817a43e438680a88cbb211c2c9865d20091c3619d81708cbb03342c3865d08be3b7c786848b074611bc38687bf07d22a4a32ec0cd00120d8c425865d1ee1213622f884a908f211c807484b8012161c1dc4847819a00242c38859108e3db480390031e0e122c68187e121ae0e241fc83e709ce174c0a2484790b200241b18859019a0024422cf731eee195c76f484399ea2b8a41cc46106951fee22f83a3094f0de48e1846f89160e1a142c2850b2603443fd883901a21fec253800908de3ab4730845f0a27174c232446f819a0024421846f08be399c72d85d30a2511be004846e908739943f88e7890733a1474f882f8ba620b64b587169033002489b838909ce1efc1f290fd07d22aba3fec05106491fb6028874e850b034406682850fd91fee1b783711d511fb674c8ea31cbe3a1474d8e7306de11841b9407fa31601fc3f647f188be0d8a3f6c52102011f4e08a811709c600fa3d1c4d308ed1e7e1bc843f0f370e7424082508eeb12ac1cc476f80aa0fd42bf840107c51d8620383f486270c4c113475f85be1a12040c183030e0202339c3a30ce51d6618581ac8e97134c23f41bf857206fa3a4c1c703251cc635686928c6f1754594461f8d5a187c31b88388e5b0e8c314c36d174915c61b6862906f61ef43dc91a50ae11c4e3b9837a8e230e941a2470d80aa04041f184e707f2110c89a83828e070db4477896b0f8d0fd61f983f48de3101c25189588dcb0cb437246d38b12161436946e5865e31c2369c4971aca1142368c3e712ca2d2a158c2b118fa070a35dc32f03891ade2b1856508fd1ad62b7857508fd1ace2a3816e8d230b5c08b468988a21a2422a468f84be0322344c51b08fd19d624b83bf04a119ce1d28d328ce310ac207454581a21512334cb650b9519761fc85da8cb71104308c3e90c21195e2e985b68c6f44b452d46298b0e0fa408084e708822ad43ef85e7182d151615c827c878715141e1825903da10040e081c316ca08dc2e545b786da160c8d285b68b7b0adc0a545b78b0e18a40a245398b6e199a142c2851daa11a4734448f81a209f2142c6371d2e18b4142805506da161c2c28bff0b061e848d283e906f204041f1839d09ee13f4200857f092e0e62142c28508ea01542c48587097e140c1f389650a9e103a1f5c2e7032d0bfe3398618850b01541b68c0117fa3b54757910b0b061e843d887c5234a0bfc1f4837909820dfc17c841b074a0e8c76c8d350b7a39f47668321091e14e41f586ad0e260a1430c884d0ce519562c1834b234a2ba2328c4890695191e1df849f073118de75d805508ca18b62e98ecc8c53139c28646258a36148c1f2461d980a11a45f144cb89960d9c75e44cb88ba132a309c2071081) (ReplayFast.packedGroup 6 0x19403f898905120344025893080ff034428c80511c7e10848ac406581a20d8c032802110620344712406581a20d8c1b78587001201fc02582151312000c382877100ca0dbc87f872300061ef42c9909f07da3d0c4d1806680ff0d8c01085db00fe14624c4c04b042a43a244ec5d31e9501964ea806490bf03347b0484b9f2a164c7c7484581a203346f5483186de0d8c41885a906fa161c00380091e4e3eec82d81370092087437c90ff0dea1c6c3919109113a019c03181911afe0fa405881c707c600fc01d842709c60f22418c0d110623c9c7dd905b051221122a8c55102e12116024821d21d120c682f859320b11fde7f185931fd501961b786f521fa43fc391837d000e42541f6821d068a32140328191073a278c86c46578b26427a2edce430b2638f228cc0d11bf90dd60688ef686c70dd41b18021019a379c025836f1f06174c28c4513851211843fb43a1839a266a1bac9c506c70d8c1ba83a10b2a164c2f78009019a211423285d3133e3e7c3c38f6487430d8c1d085ef10960fe42ed851306c60e842f780cd0012195c7cd47f1842a464a3c3c2890fed144e1d0837500960d8c42f85130b6e0c943de45ef88be117428943a18bde117c0668363001226241d183a08bdf03342cb837506c60dbc42f8edf1dce267c288c21507da1e721bac3750b2a164c2884375804220c41b1c48b0f0e012c1b189cf06ea16a42ca85930bdd1e1e3c385930fe11e1e010878700a2273c03f8dd6939f122c22f83748f0f37fc3fd8dcc8e43117468145ef86de001c22e8787109a0fb410e85ef1dfe0e741d280491a9e1bd4390910913f5144601088330fe2275c0668df31bca14446f747f1804200244e7450d87da43921b1c0090fe214340048ef900920d8c2cb8f0d13fe3d121b1c3fb06c527fe1f6836f000e08742f786f5073a0e9439091091a9227ee03289e3032120c64eb845f13f60e8c41849fb819a37b24ebc0cd1b95273e419836290bf033477248598096308a3c3c45f10b2164c78647318ba21e1c398484d88be11747a643fb88be0fea419c45f08ba3772418c85f1099206627383e48ffb00243c680030f570fa43f48af307c91ca62308d0283b71ccc0ed87ab1061196e1f68aae8b6f1174633446d80921c121c2c48b00120e8c40c83850109008606880208223085c82d4021804204441b7905b0ba61c5c3fe8fba811343c42e9905a80430344010407f8746275a010c1110b6e11b4044859500420e8c4fd89d71fb90086088836f0b0e426475b8f3d08d203347c78fd700a21bd43c6871907d2008403f45b781120df4142408981121654088846d0b6e0dbc2c38009009e2f1437c87c70f7a1ca432d83a3139d196e2c380091e7a11a4066837b1f1e3f5c1f4815307c601fc1fc865a8113044423685b706de013c37c87290dea1ce438287910ee2161c00480cd106611a43c683e907c6022403f83f91ede3e9c0588153013920ce027858522d63cfc10b85d3132e064410688331e3116de2c2804f1fba27242db87710f2242642ca9017213e085c2e9899703220834419903893f70dbc4eb8fd91dee174c2348ba493f3174c84e49f78ba627da4a1c00912860f9a4ebc05106de161c004896b13ad27de2c183a30b0e1f148d289ce92630dbc4988f3e93eb174c10749f186de013c38249e9819a3dfa4f0c4690a230a24288446d82220df42c285970b260344142846d13c23ffc82d8fbb042e174c02789c90ee21e440c8820d038e08c40e08a9a93c303444f090110b6e3e9a4f0c58513c23f5c84a80511392085c2e987710f2208340c889970462071c0e0903493cf013487849e3838e02c401f483f842e20fa4f0c36f0b0e00245e289d493b7013c87845b78746161c004804d0b6e275e1a287c70d730fa435c882a93ab0e8c4e9c7c70f7a273e41586ef155d2736238844c8ce3140c1f486708223033408849cb8cda16ca4e4c36f1755271e835859320c904460888f85022227164e1836f0b0e264c2c149c38ba641a24cfc5d31dcd264e24580090f8a447c2ee88688cb702c404e45b786de25b21bac36f0b0e00243c686ef0e9d04461ba845f109a0fe42ed865b06ea117c0888595001216dc2e990a88caf195c7cb47c385722a5a32dc375109a0fe422f85db0222165c2ca90ac8a27033477543758012161c1ba83e307d2144c1d181110cb611744cf465b8b2e3d4a1bac1110b2e144c1d183f910561f0c88c87bf21fa161c7a9845d0cb60dd2289c1110b2a3d1a286c3a308de1f0c88c848b0b0e00242ee858700120214273899307c90fee22e8f48862f1ab458c41118b0e0444080800907c6150c1be8285011a0c5a1d0c5131f2d04461be828507d20fec066836f13860dbc0888edd1dd6013422e878c82230dbc2c3848b0bde14341d083a5073e117422d8c3b1872044477f49c388be0dec5e287bc937711747a949b7801226ea4c4c45f131217621fdc3e90b2603341be83fb050917be5b7846e87f7161c1fd804f06890fee1b783a307f63b944db8f6287f70e8c1cf83a507420dbc245850d08be116c6178c2b1df2044602681530e9e44ec1fd87430ac203bc07991a302211436004850d070a17ba162c0ef01e6044616281109377000c4dcc7c70fd2177a4dbc45f009a1e32042c48b010a11ba4d8c5d5217126862c98f4493270fa45b9498987f2)) (q (ReplayFast.packedGroup 6 0x175452e871716521e641a5858b0b1e43f4273848109123d941bd837914c60fb41f4839d074a378c1f08d55178a1984738821f06450c0640c8a991faa17546318c5f019a3d7c22f800906da1c5c59487990696298439f8bc521fa139c27484ed09021234242858b0b1e3a1c1bd83791fa63f341f4839d08360fb41f087811bf619848b3821f0646358408380df01ba0c040a14a9994b2033422f80091532122c37d834b07f2173c4034a9986da014456a90f094b320644fb88638baa42420f8c2990d8e06a40f8822105e60ad415448199596218c2d085a50b160db40048a9900a2296422f89d712d60fa43f48819111d296654c836d1e3e3d54152848d001225ac52a87e91cd229642214a9986da002477e845f1fe22af42468bd91d15218e142836d1566218c51f8abf0b22182c51c84091531032613480c895af152c36c4ad58baa3e92567c6010b210f3e21a83ce9597290c0668f9c9593290c84e4ac3846a3aea55fc5cf1471201e22f880707c52af622f84091a12201e1f383e909ce201a55ac04b0f192ace5218f4a9563012c6e44807900e223a555c1c703612a6e08380f0953317545e28ed8948f17ec5234a978baa429a549c15302652a4622e89a2934311744d04a898baa3d5a53fd1a502b929e6370869e9487174c4fb8a42933f117c4cf4a778ba629da379c0510de5297e2a586de948703447ed8a7908be297c5214a478cee291c31a8a7d8a4a11da521ca4314f320bc77e4a7780a21c1441f4a0f941e0f8253ac40907352956026815314aa44ea533c45714cd274e2c58654909701340a989d322751a562c7858b0cee461c34a86348cc3212c3304a678cda18e2532c0cd1dd9298e0668f6894c3117c52e4a5f8b16174c52ec009070129563a180f294a715bc2b3842d0a0a0f82511cc311445293e2fd8a4690c7117c4314a4d819a3daa525c0cd1ddd29262eb9174948f19dc31c4a458886139c1f04a438ba628e2520c1070506037a51fc45f1345057e150815e947b11744cf4a3b8cee198251cc45f0cab0db432a4a378b3a425a51ac00703ca070c13881a6944b18e431a86bd08ed288e6618b7f03c62f740e181a704b60cd416d836a9443112c2c84a1d8812096250cc6d503ca069c67b81a4942f0b6c00e4a1586661b82509c52907ed283631d863305be2b322aac5d70aa920b61b685cf105928262eb86090b21281e355831c940b033476e481788be057440b87bc9407033476f4a0181a23e4a4ffc5890b0a12bc33349fba036165c85a49f786da20b2417c36d105d14461b685108a1b0db428643c38b0a0f0c2cc430f861e051a4f4c3b106890a16068828493c70e746034285850a27a4028804f13c527a6142909d0ba6289a3cec5d30f39278e0108fc90b823a224e2c217041926ee234815c934f11a48874987820e037a4b6cec30b263b3a27fc57f09fe11cc226485fa102164c8434405881a10142bf47ab8b0a0e6c4b48589080e269a376c54d01510a163d586ed0b820a1476646ed8f561bb4142884988be3d2a3d5c285004242123cec2171069119610e8464850b174c142446580920fb409b806706f50a16142845f00121192376c36d178a2712142c6ed0b820a1473445c18b0e16140048844850b0a142cb8efd13761702376c0211e6d1706026836d0b0e00244b687ab0f190a161428f108aab1d8428084fb0edd0a161428efd0b82174c2aa8f1e8b8317041b681cd10ce1bb22aac5870012134442f8e68850b17042e980211e1216143ce83ed1ba60a1442485551e2d17062e08585130e2714431836d081225ac4e7cbc51cb9261e4dd85931e8d170601089cf1e7211741b68587130e17024e7c021139d275e1b6878c93a71d5409949cf8b263cca409ce6b0b2639923c2c48d10261e124e2c58513451d861f3876107c9127624e83c107312116684840903a62112268c1d309a1268e3f487bd13432bac1bc499f891a0d2a4c3c009234a447c498c37b026a11023edc7db07f9217e1b689e69093085c1b6804f1091212e333833919111e761b685d3042e1e72422cce107cd1346684840916e21344147483181a227a23d3c0cd1dcd1dce19881708d6703347ae417581a2217a0b6c6b302da05d4354415182a24532352c0511845195e22e834a8bb70e8c23745198bb614621b1c3631f2d17b681e85932085176e2ca85972155146680e85932031108632b909486c7164c7cf428d93423d32044c36f21ba11ba03fc36f16d90086068802080cb086c107402180ca0d8c010836f001201fc0258e0f1c4a165471f89f71c7901fe1b1807f06de022203fc28d0bda01fc03283630a32165421045198bda01fc1b185db0a3117b603283630042383c2ca828d1c79176e1f69094851b0dbc0048003051914661b782eb1e79108680983ed06de3c2c175c4690f1901fe010836300ca01fc21082eb06de0024146804b0005108682f85971ffd0bae17590170b2a4262175c5970b264042146c3a30b0e274a03fce430b2e383a032c0d100420d8c032884500fe0dbc146828913110a360668ee280ff034403f40678d4a019a03fc02106c60194422821513d2217c03f82eb0cb60a343b942eb819a3e42146c3a3042a012c2e983ed0cb62b5c3db82c703aa1c8c86a87af130e019c10791650bda0c0409b82eb051a1e9a03fc0cd109501961b1802106de) (q (ReplayFast.packedGroup 6 0x4761e5811c96bb061c0c2803c8ed7015c3b5480b86de202a5abc5fd0bae05525a8c48101f927062cb81a8929f117c5c883b11859252e27381410fc912ce0c38185007600f40e3839d096524d60c0818516a124be0c38181126a253c49780611272026c4a5492f830e06040c1892f013624b24a7c1810306017c049805d136924d649a805d138124d60c38183129e018449a4b51857603ea5a6c99713db432453d49c18302060c4f6809113812d2e1b680ea945f431c54049bd86b60d94115493d846a2f4a175c36d05d517c60ec81d118ed066e2b5857d0b3a103a03ec35b06ca08ac035c19b00d601f410991a90be10bbe17780168be317c41b6800b00d2324c5fb8ce70ba603aa3a3c051009e2fa22f8c18703020d941a9876a833701f40cd8b8700d20344675419b8e8e066a225c5d30419066e4de8c3100d624f403e85790be2169436a89990382002c0cd8069148605542258ce692a7437c5d483a5199d24f61ad835307ae175c17a80168be326f4618857d0ad6103c2bc83cb030e060466b8baf17fe0e9451785f112a6026c49e45f1830e06042f84b4389ce0b9c00b4ab982ba2ae44f244d18b2a13425a0c60704f92cfe13181fa95eb180457a4b3983c20a44587cb0f192d06e62c681b904f920962d18824945b0a642cb81388b730e8c2dc43318c1a03441988a2c966f2c5408b475985721d642a241bf8b4606fa59ac25314b2134c2a484b89663168c15c8b1c8d8b1b143658b2d89f2149452c4b2789721a22341c60d01a21a0c2a282a70532322c11746838d062b3426e8450963b070c12e81c49633079c11c81c0962f1b146778adb0d912c5626c84df08a12c461328ce88ebf181c8628a4d09ae1d7a587c0070386163413e4b0d84d2032a0c6c59503192bce26985250afd2bbe19a832f069e0d3414f860105012bb619b80ff02dd2bae07f817095d30bc45924ae796a21b2a49bc335126d2b9619682c095c3462413f82c10b1a070203ac07519b926de21b89b6867f180414c833e95bf16945114adb88e6268a56cc04b0df12b3e1b887049597168c4aac23912a92afe300827e956b0fb455a4ab38b7a0adc2c681c2954b16742c84a4181a218344d6913b05421cec520827c9527013454949a5934a103a54cc5a30b4a12da531c60d01a211543a58a5894c3001c0d44a5d856606f252cc60d14a7034422946d18c4a1b42214c42916c9281614c859703450ac606884ad0576040a156c2ab019a0ac41568a04949b181c15c85a30cd526ae0d689ab032d292e5258b151e31292e234845f20710ab615682dd01f528d625b84b509aa0e5a516c3370501154605385510155123e306848e9433181c1404a058b1a052a501c6070c161b6a4e7c2b7037926de13680c6936305c4056433f867e09fa4d1c5ff08a5264e19a826106d526462c6858b07ca114c22a85230da3134c368493389e6212a498c593159d21a62ca8590877301141dc453387da14ca27fc60909fd17be00885ee908b109c52947ab8f56315a3b0c0550ec120b61b787048fcb0dc43f2436986de0da240cc59f14691f0e2d187c28abf175c2af44bf8c1212fa1a1c00f0685025e2c98096857b168c15e43018baa0c023fec5d3136112762d0849c8de7175437945458c0a1512095c4170255191e2ce864688fb168423e47f9801a28b23f3c6f9218e29ea34ac5930d291e9e131831904551e0655287a902b91a1e22e86868e9b0fdc1f0474388be39a2343c36d0d0d1c56784800f1a891bee0e68b828d7310cc5824693886613541e543278b2a0c9a343c0031345184e2cf85d7150913d62cf81ed038513460fa845b801e069a1cfc7e90f7a24c21a4c05710890b16204839682a3015c26840978bf6025a04cc489058a201a034c45b001205442eb839f100e0fe422f8069073e05442eb809914c2174c7f6845b073e05442eb8009050a1c3c53085d3069242a222dc0990d2511663e286b8873f026477e4385878e0d7204cc82f070a02643d3438588be05442eb874c8693117c37d42c587f22ef20b2c7e90f7a117449840998ffa026422f81510bae0e7a04cc0990b9e1ff4245878102a20a141b68165070a26dc3be8ef90e1e3c043098ef10b3e44aa0b2c5cf132502663fe848b0f020544343836d0696442c2c190f108b611643a191190f8a2644221886908de14c420a83a509ea1fe43f391a30e2a1c241628349013205923fec7810d251d2614187488f0320b41b68781091601444db47818e9a117c40c836d12651d36028836d0ff91c3e2cd91748df70e8c2ec83f9100d1aae326839d0cda17220bdc17b02fa0372349c8191f9d13360d381a9038e084c26681ae8bdf069c0d481e104410af615e823b038915862e484ed84d617da242c489087d0e7e245800910121bbc37d43278b3e2862180c0510e1d054618083271e06175440c8ef5140a122c60a8c1100120db41a5880d0e2e442c2c1845b08b2435c3a0911910d211bc22183f9074a0e7c2768d3d0ac2273c38291a300960b140a88dcc864f2964180836d064e122c7ab85d50e990c9e18080cd06da292c60680510baa13cc17687990b06203c89884570bde1d5c86a91610262083c34986ab063a280c10b8215064d0c8e2ea8a2686030c0422f800906da0c8c68186fb22320fe440385cf22150c8e1808a9908be0334004836d149a) (ReplayFast.packedGroup 6 0x8d48818996802f12cc00b805d0bae317402d8213005e2fc40268087179201543ae808305f20f8c6108c79174232b41fc8acf06e21dc404f919310ae08d46608cb10c26323a043c05b06b60d9402c822a805f017400b802f0965016e02e801718ba12cc02d815317e200be02b81d3005e2b4417c8ca907f2139c5d88cac80b701740c38183010e016c5e4405f896644ec3aa805e80bb12cc1ad8365025e016402e8c6f02a608ac02d405d825e005c259836106b60d941a9805d17d2015c0e98ad100960be463084e70be22c7a02ec05d00ae2ffa02ec12f0092005c2eb836d030e06041b28353030a0be41f183f900ba2fdc0e98ccb00061f1c415839d074a0e8c5d38ce300860d54053405d80ba074c5ff405d896601742458cd680bb005c2eb83e509ce04bc02487e480b7016c02e405f82a604b45a1870a80b7061c0c0818300be26fc02d893e80bf061c0c0818300c2017c496402f80ae0d0200bc0170966061c0c1835b06a606140178cc90baa07f45e4808705de015410981410106083c5d087911842041c38282f5111901760c38181030628a44da805d127107f60178017096606041ad835303fa2fc410882f518ba054c4534211805e005c66485d5009643fc86a820f043632da0fec04b0966074c6548057199217542b5818703020d941a980a9014e0fe411886df047e08443c590d706420e246628481149900be00b812f005e012c1b684bb219500be25d8231005e04bc1b6801703fa2ffc02591070c2907f6017812f0ad615f4207823106da2ffc11a8c9f0b4a07040e381fd175e30c45bd8c8683fb12cc05981fd003e041c61a41fd809607f2017c12f002e061c0c08057097600bc18944bb8baa3412189c04b06da432a097c18703060d6c1b28bd700aa021c0358226802f04bc02a831300ae0db417380170282139c25984bb05da2f84604870b026e310225dc36d097631d2097c12f062731741768cc8825f0b9c0c18617032e061c1b2831305ce04bc37d836d002e197c63a85d50282289a32fc2e70c2e06b415c8181002e050427384b3030e0bb46858c4117c204dc3858c0903a602a432f8cde8e17054c59946fb98b60bb4651412f85ce185c0978197030e060c1b28313810e01ac189412f86da12cc17380170282185c03686f50e7243fc3a98353035626ac0cb828309ce1bec63a8c4117c204dc887812f01b6115c0a980e7045e302425483410792337a37dc2ed18dd185e00b856b0ae614122f8c48b0fc90f3600683cd010512ce0368c52879b01f4040406b802201aa0fcc361030e0d940c281f903f50f261fc874e85d3122c4dc40bb80b215e42be80ba84ef117c69b423d88ae08ba112c1cb0325066e1b78109a1b606ba041c18703060034041406d819a0ba438584b3002e15ac0c0835b0ae60d4c0c2893501fa03ec150826f04ee01b4002805505ea175c30b83df07921f9c084819b150a1daa084c01706a60d6c17a85d707be0d9411e83cd021208921e6c5790afa0e2c1e6422597de2fac5fc8bb9042a1bea084c36506b608941b081f7030e042464d8b9d18ee32545e382170be202cc4a2410986ca0d840fb8187030a08d45d7810914da251c00c898a8fcf0d841ad83650fce07ec86147e7833621a21e4c4b3002e0d4c1ad806d05ea175c30b83df0302061406680fb000a09dc07e8579030e15f45ae803b071625dc1e4461780da015430b476b8dc22522084c1cb03a23202036c4b3002e0d4c1ad8181019a0bd42eb83e507d20f9c005818501f609dc07e8481126a1c2c2b5857d0ae6103c370810907160e441fb894900b20034498806d19d61dac4a788088ed70dc45f88c5d1386279a385c18703020d941a98057014e0ba411f44b3830e06041b2835305d21dac174870b0212140c066860d06a60d6c17a8281054224bc49d894b06de050427387e717d23024176898f171e12cc0068be316ca2ee24c7c80b074a2fc23f3c70b019a24ec17481090a0618341a9835b05ea0a04150892f02820dbc3f3493b92961c2c17481090a060334306835306b60bd414082a1125e05045f78c5b19460bb41b7893b22861bca49dc1870302263c49d809b0e9d263e04a874e92970604066818516a124be6308bf519be0bb4497470b819a06040c28b510e1524be66f85d516dd2146567877c8e170d941a982e9047a15e41b0818306b615cc0c2870b125e003c0068477044a21444a58bf71642309c63f8235042a2a9c4c780d513b121461b2835b044a15cc2bc847706c2061c0c1835319262f1c6478c1d18ee117c10a885113ba01744a8492f8e1615e4174814109ce15cc4de801108ee24bc1b2836103ee0d4c11e8a571296309c63f81cb13a208d45fb49d183060614537898b01aa27424dec2e9137a27ac52bc94b174d27ae1b2835305d208f40c08185019a03ec1508361030e0d6c1b2835312962fdc5908235016606cc43980470ef926f60a084e7125f1f94649470b819a06040c28b6d019a1eec4de80cd06ca0d4c174823d0e162fbc5e3892f07ba002a497c0cd0c2a0f64005470b819a0d941a982e9047a139c00583d907ba2ffc30a870b179918560c38181030624bc30a8a571546016c4f54a578122025452b470b8e1629ea5b7cc9113db27b48a74b6d854203ea08ec5790afa0df408e406b830e060c040806b01052d96891875321fd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26fe6db821b1d2912ce25484070b4212cc1cc49bda34a447c4d0485390a6464a4dac2dd16151166109808680ff0db41d1807f08b2160a0edc5af03b523de15088f68247097419a8122934b16940e0433b856e2c7419d80809347013c4e2467185f2175c338470d81521c3405549978396076478d499393263bac7c3845f1f29264e4c88ee308d23dfa4c8c46108ba3b82282c50507bd07466b6900103a23fd21c6c38d027910166a484051a7d263e0e581cd1b3d262e0158b2e93071a646774977819e183415b894104f9256655791c31465254e2eb83de929f0e8c61f4277874609da4a5c1ad025219924a3c371165121961b88864928b123c4a0c55f03591d3627e85670ac6094c2a4874c927f0dbc2c1493b95ea2dac516455f963a071416d855e9273015c097493797da279249ac04916c924c62c2858d0c71189e2c485850cce189c13e46d187461b44519455d819a1572496c0210015249e4e5866691ef0a0c11640ef8df21d04077482584fa09fc17382a113d9151e2c685890386069c0e0854703491b6e2d182bd163a020234dc2b910491a161d18afc8ab30a94079433d81a2005a0fdc2c103be02020ddc351056607ea0dbc1bb0ab204a419e85850b16168c0db81a5190600141f3433d8ab20cf4501892f0d361b7c52f86db0aca0ae447b8caf0d0a165c14c8a6115e91a6e0dd81290ab20cf4498869b0d2e097459881c3190609cc1f38005034106ee19e892f1406156449382950532020412e893505020ae40dd86db125a44aa49ac00704e206942c28b1c924f09ec13f81b5124d156619e892f04b6020418c80d50eee0074501819f04f60ae40da85590db632e42c386a692630bc4040823f125f0aac59c492d8b0e210a493c00716a9229e024836f16c921a602b8a2a909b001c415c5a10952202622a854388a20e6c4b485430a36359404147ef8b1e16841cd866b0a9e0ccc4f947e78c0a12a4344418380aa060a384c7090f571fbc249479589c21a023c6c6770bf6293c29286348edf16548b9476b80aa04ba3b0c32d0352069c16a809e8ebb166c51d47018e0210fa3a3c23903791c2e1f68c848df719bc5c0427384de09cc5714023804606ba2a3c1bb0a8d13fe2d281c2814f029c27f80ae8da71b4c1d18afe8da7282c7e546d189022d141bc465f8f8a469430ec82b0dde0dda30bc4ab00f9114e108845280470254011407d8b1201f422a46158a06114a309c371009244ea2fcc25304222962158c0f905610ffe15b8c7081db0124076913a879b175c1e6412b882e04ac3ec83fe8bdf153c207805707c916fe17986a906720a021acc34d06b2090a2bfcc1b04b60d3412140c784be031a00bc01715e915f613585bf0bf110361e5840d12b115e620483e08ae72d4c160456b8a4610b404144d989b2403410d8e0c89b3085c10a8e328677071419d834d163a0b6c2af82810c02070c07d810309b20a7c0f1811a8abf0c2c19780808abb167c15b85930c0202ec2c841b98352069c13c81b90aab1aec04f4547866a0c4a296c36f0f2a2bf2283c2a5092203c227fc42b161912ee0fe896509561024203844f0c4a07e2259c4e1084e020a233cf0503a23c32202c1cd1a810fd60e5819a82e72bb40b943cd89f60f921b5c3cd06d621344a043cda0b641ac2308f2886d73ca44268f3e86cb085410b8e0086c3169414789690a86020a1adc00907361634228406d89be01b21aac21503290d4e0108590868b151c2a6825281e706cc8ab80f283d7079c0f58080863714b418d918a8683175c1a4433fa27a0e22193c28104fa1b941858080802f005c19f4313802e285a177c017126d0b5e00b8af28443005c4c94211802e1b420fec017132107e600b89a483e3005c0f841d3802e17ba0c6c017064d061e00b84fe830b005c2024183802e15520c0c0170f55050600b8760825f005c2af412d802e0fd208ec0170edd035600b822081a7005c62640bb802e375204fc0171889007600b801c813b005c2334083802e15fa040c01706d501f600b85850736150c4b484510da61572037c2bb143101b616b811a80d7168c8ae405f81a2315a02ec5d718ae140c00483e6802f01740418017197a01f41b683e90afa15cc1fb8055079a0204003878d08ae017c6098b9705d6117c4f48c7318ca31a42c985ff13461674554405f997a15cc2be801707ee015403e805d03a6020c1f48345073a0db437c874121fe45b43c68081000e12cc02f89e900d630b45f1859d02a60e5c03683f900320272035c39d03a632f4259810700da054c035861c80db0e7425981870302061407789270902006c1cc8251130616740fc406b88ae074c00b806f17f2268c2ce83d1072d017e00b83e9010632f403e857d0ae60fdc1b68055079a01740e9878d08ae1be43a08081000e12cc5c88b8f05d6117c0a9805f17662e9c06a85ff01de1204228405d8106005c65e807d06da0fa403685790ad615f42b983f700b201541e6808100d6001c05d895300ba04743c68b9108ae117c2348ba7013e2eca02ec007197a0db400b83e900da15e42b58c25174631ec02e878d08ae117c665809f8bfe268c22883d7163612e2043c00f0319020e028808300962f02041c051008a005c65e807d00b20f3404080d303a61d1a02eccbd002e0fa42598107023a141c66d405b86da0fa43c6402f838e) (ReplayFast.packedGroup 6 0xf0e10a804b225a1e4c41a40bb819a0adc05d437b8df61e6c41442cb86f61c4c3db828321aa255c0cb421f8c0e0024536421d85961f32079c153046a03ca105c0d11271079e713821d2009063e31284db0105031e1a28772814b085c0c7402b8b0a00ac0e081e7038e26d41598a291c9e1fdc53080210b320a4c55f82e71c220294022804f00a2002c6da80290aa102962e982170dfd00ae713802b00a2380a015c36d136a00840158585014a2c641598aa31c9e1fdc0638e1314ee3822063c36d1c9e00ac010858904fe0b9c11885d1219502960108589005609fc17382311c9e1fdc2e980a51c1636dc1b68448814b393c10b8e27046200842c4802b04fe0b9c72785d30416393c2e98706805708c43fb89b505660a0c01580a5078500ae4da82b3050608c43fb802b014b0a4c11c8e111c9e174c10b81950eda435410689a300a236d2050c9f1127d00ae05087f70b3226d4155829f062a161c13782b914c216241ac8ae3005602941ce80c71ca502960da80a500861a4410f85750cd102962c380a5018a19a456e856d0aca0fdc28244ef88ba13bc40f402b804226d40da82b9055629842c48b370056010c062866914e62b74253c4dd045d00ae010800b136a0ae45308589078e00ac34484b9068a05de2a480a8814326d40da82ab14c2028402040c7818e379c6f48df502ee37aa063c0c71c5638e42538e44818f393c06388631c5e28f471140c786de260409e40a1800a1a443e985750142031a3fbc9b50556298401085890b0a217c5bf81e3001e1fdc4e3829505de1f4a4e3c9fd0eee09fa3c2c45d0f0926ae5e78192933b0a0c150848e92db0cb4160835705e90b4e13f828113560b4c1a6829e848b0aec1224959891a1c0221dc43b143d08f61bc84810479249e2ea8c22914f1204493485f804226723fbcb7f03c6010203ec02100f909160108cb3048a27fa3a3c36d0211107e22f8dd8810b0e8c044848b010a04d44ac425f85262a8a09ac0450269010600280410076028412f841e824b166c092461d81a21b1418a8ae88bdb453c5358a7a8a33122449f911f21a110860f3874686c712244dc428d937a160a03ec4a900f903be37386e90c3103b607680510fed03b65788519138e0db401085890b0e161407785ed01da2b441b1896d0692015c42f828d13120a0c13f82e7163a10842fc87f709ce229a1b1c519138e0db40108589008e26243be828314f60a8413e40ed81da2bb401086e281df03b4576802101de1b8c56840ef8a3208544e3836d004216242c286f521fe262488490d50506266c0e381c104620824173827e81db14644e3836d15e625b4077805515a21fdc30e85ed14c226d41b182a102a603b4083828c8c3b08542bb40ef95e625b430e885f051a2bc44e3858501de28fc21040ef938e0db4010861700fa1fdc1b1848101dd2c762c38aff88be0e7a30ecaf10f7a1f1c4e385870c392bce57887bd0f8e271c2c385850692015c42f861d874a1872578c9c706da25ac3fb4aed9b4a164c6ce4ad19ca2164c7234a61856e26d2290c1490a422b6a4dac0210b121614384ca6104f90b8626f89b516161a441a7835715a1046621889d080670b84019811880ef01dc578437f8a6e0dfc260870895bf00ac21a80ca83ef0b540fb4ad195a60bd2142c35105090426027823502112ad602590f0955340342ca9080954f161415c83268c9719bc3254327963a00842c4832705b609f2551cae915a60aac040485d90ba4012518c40b01052176034885c893311c424c844c81df054c026810701dd2146028804b1bf50a16134855080430344142905d004228c40278371050a1c141b889c30b0517064288be48043170401048538ba6214a010c28500424142518c2851d41214e230828900a2085c8c988530ee21db439e90d501c2049c1074669836a19a2376c1531461170e004839b0dda1c322b0c5610b852a367508a79846a40aa3aec4f70105049633b875d0cce0ce40924a6f8c6a18ec26e8b6a94db0ae4530c55f0501295e6de82151d2507de12e81b503ed1036206856a86c3146c6b28360949f09fc3b08b4080e719dc2c9859b00e61724523c433079510362b3840c8977033c25d4a3b8b26291a0fdc2d503f51d7e15c875e92670dc449941f18b2e07c237bc36d0ded1fbe06687ee9347174c4d1485388c2214a0ddc34f03751a0e4978682931710b44c5475d8bf61d723c6c5930f19185630486149467003c56f4a23801e288a40cc595103128ae2c98a4e93070c444c1484d8c0a213230bc0cf0c2d15ae26d856a80df03340374a298b3e315241fc5d3107d28962fe8a2483e300440f84a198cce152c33140c9886a00dc0644a17819a0adc07f4a1586da2ad22dfc60b0b7e29e2380c3710e0128460258dd69417013c0258db08e8301a479540f1820e1c6c3a08c6d142203c2501c2171d9926fe4df8215042e37024f9c4d5086a020a4f5c45f0ca127a610b8e0e93cb097411f49dd846a40fa366c0510d9927667668dc307da3a824cbc54b1429119e197801c880b10144cb846693a314742a08082939707446c081cd1ae1252e546893e9283034415d806f095a04a4153466b8a8a0ae42d18940854f123c3068253045e252c335859b054d1fbe15d860700de16843f7859085270a4c14b8080938b175c28183de90ff239443f8431018d)) (q (ReplayFast.packedGroup 6 0x205206bca490dc1034e44d88a10c82227a047c08f06e20db43b9905d0946125c04189d10a462962047c36d011e114c0728411084a10b421780d703ba034c83a40d780660dbc45b88cf1196231c29e812681a7034c3b98425085a2dc4208837106da023c2298033090205f482e902b095241cc36782a502561a34345811901ae2332095c36f11822454481812787fa1f64399411986e20db43b9817d084a10b45b8902b20ba12a483982a5011e1b3c1f98453006612041b785810d1a1a2c06b88bb11e6243c47e87770b5e2d3409588e481af038c21884250ace0f647e087510e1a3a82069c3f3086210bc212856706da1dcc04784531242233c48888810d1a1a2c47a891b0eee0f64473809502fa3a84071870c816f0b842e5904c811f023c3b980e506da0dc408c8ad6811f114c469808f1612248a047c36d06de414401988c306da023c1e880d3120a16bc0459066811f023c072845311a6077449286e70066230c375836d06e20dbc434891d00ee142c443817f084602dc1c583d5120a084400d85af12320ed426387cb0c7a1fac3cb846b0a6a1ab445a8d8708c6010a05bc86906da0f9c02a857f134a2a34476408f86da00cc461825701ca114c46981dd124a1b9c375836f0b16161c2c783d307ae245c48e8531082e023c4d288ed205641d465d83fd14f204ac11986b10fba073c28b408f923a077449280b704b622843158059011e23e4197830d047e089c18981d2811f0c242858127011e035c0a1462b8452306c3bb819f197117ce35688b288a70dc41b68213006617cc2c386eb0436085c2298e2517f63ffa229c45306da1bac10d84a30c551bae1b690688be70db4834821b08a603241b68213042e17cc315c497025a389a2f9c03306da0dc47128fff0022069401081408afb086c8344453842600cc1b6836f209e114c2a080d3042e086c7fe8e2300220fcc09681a509ae165482685f305c1114e1b6836f06e2412c82782130066085c10d8ffd1c4600440d280550b0e162401084528a97162c1cb4549a1224214356908c8a1f178446744ed89da38fc10a901289db086c4f4426384c6208a019c03302fa1dca267c3bb04d7015c37d83e1025a24ca0bec36d06e241742558f84828300443dd41238c5606ba019c36d06de4144019836d06e20466254905c80670db483980e506da41d4071803304d6046409184b90ace17da091c0330aea13b208cc26b0afa2a3c04585f480670db41b8803320b903262b185670aca15042a481410ba100ce3b980e515ae038c1b68497094604642c587cd07b6111427b83d70df61f6c2088b5902461f44064803316e22a3447388ed11b6237c44588e111ba1bac36784cf02fa143c2a547cd8b16128c07187cd0ade100444a87db80ae1c344f983968f9b128c24b80e301061f3402b84090e1a0f841cb8269006e04b406547cd81a21f3208cc7730946125c08c8349117210043ed86fb01061f3656d87cd01c62d641b690691f823a84356815314b20b5c45948b982320d24071889596b2048c3e880c9072d048e12e81230486090437281ac8fa30db47e0821d1d410466251849701c60db41c885a50232015c1208b59151a22943e88fc082330db41f383e302321c341208b59151a237c43988a501263a823edc02114411dce1b6836f20a118ae3bc85ada1aa1bca2a5c36f0fb50b86170891f120216bc45f42e185c222e42d588bc85c316c42d688fe843b054c456886f012a2292072c21d01ca175c17088150c12128c25485030a4325244cb8a9e85c30b84304881485c3175c10e84fb05c21a7c35387b710290b861b8836d0a521494166905c843b087417086090a4213e42eb8b2d0d3d14861708609043a03944a4850305c30dbc1b8907c843b0db41b8836f2096087422388d4843b152c072836d06e20dbc825861512721d2c35a8523081e2712072c5d7043a17f41b6836f01ca00842cb88150a0618543b5862b0452148435387b71e4a3ee471184d905c1039640a85d706da0dbc28188d50422111c00280550a4203948278f251f72388c09b821b112a0cf411440e58a06175c10e88d508e2084402b8cf101ca0154223852106da12ac5ab82411bce3d747708a8d0ee5039610e85d70bfa164432c854b06da038c25c8b57048234343708a8d069e235c4528b0b01ca222a46ac50314b1087640a821d0c4703443b542e1826e225210ec8150bfa0db41b785d70a061a7c10e89c5059a17341c89050843b20542eb85030bfa1a7c35e86a90c1e0db41b783f7085a10c421789650012015c30a862b0c5e188c828815509562a3412082e110e6239c44588d511b623a400c821c92671c340658b5b06a22caa079c2a501e520d62ce8a84902b0db41b8905c8fa3054c750478f85da1bcc3c78a928f9b0db483847b78952265a3cdc5410a920f7a3b9c137112d1476684851d10d1112e17e84ab0b1a0e6a1b0c5a508a20d8422a43bf953644cc54341d98b3a25a41df839883a3272c0e8844b03b2409a3b6d15b1652080440a475d89020dc43e8471388ba2852383c2ed12651bfe140830b04f91bee27e875c8cd3228c45985e71155189622f89d680cf04dc03345d181060fdc2a083de80cf019c1bb4599809e25e2264c04f0991112e0e581d083cf079c22543bf877e020a282c1df03c20202224c1df03c2165c0e9829d0101) (ReplayFast.packedGroup 6 0x1bec452812b031e12f426e84df02f214ec36c88db11d2222c05a88ec80f701b41b684a9095611141c88b590db223940fc88a511da149c345889702423f1a03ac06d006623ac03080010ee60db403a84a9094612ac2228b590db201ec01688e511da239c7c2868b136e3a9c10e8fc680eb0004036803311d61dcc03a84fd047e0f7a03ac28f000201b446e88df08261454373836d0b0201ec4738075118a179c1838cb520de3efc74f83ef20521f5c17689ed0246236415082c3049e031c1538517054641b203dc00100da23741b685e120d101d635c8267072616742fa4033806610a4375809504b601843b9824106b202cc12185a5044e0cd46b28011028206340e1844703c62662019c06100021dcc1b68241051e00cc22284ff005a0cd42bf824304c20254834406180021dcc1668a5909ce13f427b807500c2162c1ed919501a6032c03d8241051e2dc4019849709fe020c19a84330486096c04a407b8ee600041668a5909ee13f403a80610196139c1ed858b232a034c0b7806d11ba237c45288eb0bce178446288e7160a10dc439809300f5032e4c18cef062a065a030c00114b213dc3b984fd00ea139c166806d01960f8c02a835b0956034c03080b319de0d6418c88dd118a179447340b380da000404a857f016501863b98001059a296427b84fd00ea032c1f1800900aa0d6c2558b5900c2125c041806d136e10cc5b8824100f6237c049887281a701b41b6906f1f7e3e0c3c78e9e80c301b400088a511560d642bf814f162e228c334889300c2393a065ca590ee6100437d8497045d031e19986de816f0c440ab40b58c82039c20d8494812b000404a80b50bc6179c48340b5800224242f289208167237447585e111cd026e2018a30812b0004468850f1191024619c80d71911023e002854b07c501de30680d106c101b6000836d06e20dbc828905d00da13f427b80751d4229e41b6836f20a20dc482e806d000213f427b807500ee100437d849700ba094203bc23106da2a344d28033051d01d668484090032162c8ca87da80db0db41b79051000201b475080570af101b61b6837120ba0dbc828823114f22694019825280bb136c26a822e80530be40048c568033077468440158b1a24c40be86328003023c08c88150002094c11783d9002a02ac21886fb09ba023c08c881504a613f4117856b002a0e5400083d90156034402e8019170e09a421880710052032a02ec119102a023c000825307b213f400a80ab06da0dbc117856b072a3ee4068860d0c42017421786fb162a3c94057800b066201c40b88aeb1c46052415d813720aa1b74069401986da0dbc05b4015811e04641b6836f002a006400a808f0232205407c825309fa08bc2b580d10c1a0dc41b7806d121a22b447d853b02f20ca404884c110f610c403b86fb11962c5426e82491122244c07386e905a2124c3fa851705ee0c1403a889880db00540478119102a03e412984fd045e15ac068860d0c4201741b6836f00da026c21886fb08e20e5482b9053209e1b0c2f94015811e046440a80f904a613f4117856b01a21834000836d06e20dbc46f88e3114a236c29d84c1082a01ec049887308621bec58a84dd111623a407382d109261fd43f991a30c7a043c1d980150b56130c473407b86da3a82036c09b012a21ba00cce99051e2a32000c815061202cc02b800108622d6c03891a8800302cc02b830906de0db41708d7d0232023c40a805d20ae3ee403d806d04a608bc273876700020bb4478801911190006118800105ce1bcc3c8875710b604ca036c08f102a0c2430680d1045e25fc036827c80f72054170808f02320db41b78fb900ba415c05a807b0c1a03441298b1509fa1bec096842f209e260c3bb8881110a178c43840b585da21da03dc1190166015c054881500f6038c063407b816604641708057011e21f443584c510f614dc40a836d06e20dbc7be8493019e03fc3fa800b04de468c43a82c910da14ac03d8b688167023c18482e1102a02cc3b3822e8167023c40a80b309fa094a059c309024e2d8405a812d016502d605a811916c20c24093836d05c20dbc74c8d7d09ca04fc0a1801911f6024c45441439112024c448412788621a3a05acb6106da0b841b78e990612049c347808f023220541b682e106de3a645b08127028612f41848d7d1f72073c09f80b502b622a400c888909be08ba0adc36d06e20dbc0ad809302a6124c47d89130fe618f41d985a90b562dd4488413f85c20db41b78119209e023c74c81cf0ada205402e90571f7232ac653837110f221ec437841502a60dfc357888506b21b22059c08f02320db4170836f1d32073c1848d7d102a017482b8fb91956329c11883711c4602cc43c887b10de10540a9837f09d604fc43f886d06b24332093c30906de0db41708d7d011e04647dc8371082210bc21883f3039e388c059887910f621bc09384c1076614dc0a987ab0f910b8640a808f02320c241708a750b3a0e5460f822e85c3023c08c82e08613205408c808f062610b418487728627023c08c836d06de0e5482841438df6020c291814286130a3c1e086fb04220902170c28f048108fe2c5839a842321a40eec58b14e9073e43e890d012622ba0bec3150d91050e227844d0012163c1f3412b8b4218142598660824f220443c85ab110504661e8808f04a6))) (q (q (ReplayFast.packedGroup 6 0xb0e4e1807481eb13e40a985d70b3a03d41618d0907d214840288339159e1ef43b883a11c4e3334690452180a22b3c3b8898f1336392228dc051159e1dc428d81cd074204246e1451b931e04247624517931e12fa07ac4f902a606ac2eb82c300ae3424204851d10d2139c28080f501060f043ae83948587014427c859d02a606ac1618a8d0b82419a287c051159e1dc44df8190858701440a9850f02a613e42ce82c300a2142a161c2c31e8d143e0e684bf80d212fa285c45f159e1e442858dbf1c8e08d44d1450b8a1a42a2161ce690196376a023c215008e08d41a787910586082227cc05109f1141e2e9835a89f34214275c5d300e9139686080428807174c20144df83960422262c5d307f9130e0e684bf959e0f543be84af850606c41508ad288271234257415382a6104c25f85d7098a28dc26f8d090985137e0e683e91c8201244cd82150ee21c948738f40898b28dc0e685d7098a34240848eba898b0fa482e909d1486085c371897d1b2d130e72080cb1d7503d620483bd08620e540b1870d015603d40b489e500850d761ae8846897f104c83e44a5839a0422199c5030bae060c25f81010aca0cca0c3c58d0a0612942eb83e712ca0e442038186894b125c4e64499809a275a232c58d09320fdc2b186bd030e196434f444d894a1adc22643338dc20d34199875a8827140c0a9858d0bae03442fc825314b2001402284d308ca16842ce82fd07220e3c25183df0b7e0b5c30e84310c5e00f4247898f0542104c0d844658a0603443b58a5908ae38d48288f3708ca4212231c05100e9032630a8c570c12140c2eb80c8859728240108c570946140c07486150bae130c2df415382a641f41a08ebb20ba42742e982171695054e2eb8153150a140c3048a090042315c30a82cb0193032407485210a4a1a9c3db869e8597008430a8457025e01143b5893909b2118c6dd8e991d5a0fb42e982ca88c700843b584d9004204bc02285030bae08d4304861d0d4e0b9c104878b0f12431c8848a7b133a06520a9c153098a0d042318ebb046a2f943bc90d5098f268c84e4463868207342818463141200840c0876b01d212042638ed71cfa370c15282151705131e0658e5501e637c2262c15320fa282401089390ed63abc0658e348987173430e415382a6420a25ec2e506e21e420a9c1ab0682425c762850308c628247cc80210302054c0748481215e27742ac44b3842a083c0ca82e705062c92257c2a510821dec2c6858b2232193a24ac5bd0e92273a249c28f0f2111f610a832888db12441da446b819a0872233c51b0d4510ee21d885688c7182412441e9847207a20aec45f02b90396066860b056e039441e445385ce20040cb442d9c0610b46b4444f85ce064c1418278888f35a41968efc888b209c1664437808a01d2217d12d060d10b63e08e8a88530c1c212c79313e9108e38f8c6c87e703341f94145828a3f0a20ec793060d05160a28ef2882f181c15d84af08fa14e43f74415a1fa0bda209c28f0ef90b0e17382c28823000c3de440385ee442432243fd842e0ca21f9c4af0576189c3f743ef850604ea000c0010ed90dee000837a87d7000449b43e580022dea1edc00115690f66000857687af000431b4109800204221eac00121d90f4e000864a87a300044b743b5800220a21d9c00112690e6e0008730873300048654397800218c21bfc00115b10dc6000846c86df000452040478002011a1b6c001109503ae00080ea86c3000452a435b8002279a1a7c00121d10cfe0008988867300044b54031800200c219ac00110390cc60008bc4865b00044d6432980022152191c0010df10c6600086f48627000487f4309800244ea183c0010e2d0c16000910a85ef000459442e18002203a168c0010b050b36000880c8007000400142c980021da203cc00100f10b0e1419188854f123c14681ac854712243f2418f80021c5c89681cb1356063a147c0010e090a3637f82f5069e0a7a12fce871ac21f046fd425b85060faa04ac0950731093e1ce87f8849312ac17e80cf0a85063e0e5818e848b12242dd422398e2181c0db822284870eac296402581fe071c012423f874a18a2113d17b04bd087630382b90e1107e600089da83bb122447741cf895e09143f741bb808a0c920c7c0010e690616000828c82fb261c39d87390f721f7c4d0417980020fb462841738002072c4068b29218e44240d888f7044905be2ca8b1282b718342cb829915ea065c4c18a6e82b3079414c833d140a065c00887770da9055e00087b312cd053e2cf81e50b8a1a4c167414383c6328423381bc827f041c283413382ba1ea437e4095812a0e5a093c0d10c1a12ac2a182fc8247123c3b0819682430a642cb860115ea29bc0dd82b703f60c4413f4119a1aa45042f641178902115c2dc410f89f22b6a073c23505c903962af827c81af0f944b28a1281a712ac067844e807b056401e40cb842a24f2063c23513b102d62ba81168167013c1914095892e0612049c33f036101ee0b980fc80eb00048784061877a020a019c30d22dd00a66ba8d93039a35ba000c37106da4174000877300c201b401980e5005101b600c840900ae11141f040338066018420e8197091e0c4419682f4806701b4019877306e2000403088eb00ea1004203807b11c6237428a86e704a603e427b83dd07b6) (ReplayFast.packedGroup 6 0x3de02a814b0bae132419280e793aa425a06cc02300de03d42eb80e701b220c43b5905c81b303642eb80e781ce0084068870f1d7627243be8a812149039e305876b1d7627243be879101ee427206cc0d901cd052e028814a81cf28043b58f9281b3039c06c4131819a062a073c0cd00aa062a06cc0d9019a1dac69882bb1b29036602a85b480df008c02a80f50356175c073806f04120be414f80e30916014419c882d06261d3c3f487710ea60fe41f382a309ce074421e819b0326064406c81ff02610a8e4a187c0853f2bec02884c320cd0826795806f01ce008c0d580690f82101402884be80df008c02a80f50bae01bc245810080df03d4037820905f2008a037cf2b0046015407a85d706720d8c0b282a30b362c6c0378eea81cf008c07a80e70bae0a7a073c0e701ea008c02a82df05f20ba47398e9d00a2033426142e9835627243be823502122f940e885b51f010b7e073802300aa014419190c71cd206ac11a810917ca10142da8ee4853f122c02a810081cf03d4073848b0046015414f42bb939208d43c889a2853f175c080c3391371039e01180f50bae0ba4073859b1636040414f8f8710a63e0a14fc06f004504062cd802300aa127a037c6030bae04ec03782bb05e20a7c16f8a190cc6199c34e84a1025a0402073c2e90bae039c02a82f91d4a3e2426f85b51b090be619c80550bae2bfa174c5d701ce015419c82a30e1e00841748e5f1e520134556821707b2350a174cb1b0b520594775881301da014411a821709310a8e02a8f2f1dda29940c585b51aa1039e02a833906c5008e0738e270046039c15180f500a2015c0a58e408547039c713802300ae0ce415186cc8413014410442a38bae174c20f839e8133117c04c4225874a2a0c32f87708297175c281860905f211341f340e78046039c0a5418b8bae072c1d2865f0ee21df425782248297082c82e804906261c8c1058f41213a01241f6821721cd039e01180f501ce052c0248acf0ee2062c02485168297039c0248acf0ee2052c0c5c3a120cd052e02483250f7a01a40a584c31e8d039e2eb805700920c940c582e901cd062e2eb805700920c941b1818b0413270c611418b80922b3c3c887710bae01a425f8165039636b458d84411b49039e2d485d700ae012419283630f7a2b3c30580e7029641cc2cd870f06a6144c3c88771088203b20a5c13700920c2439d83130e4612fc22f81c706f2443c06e839d0316018e08280630162010a073c14b1dc23cbc073813a8297012456787910ee2015c2eb806902ca3d5458d84411e99008e011814b1d4100fe3058235051e1df43c88a7b054200fa0a5c051046a182c147877d0f2229ec4d182a11c9e00fe10a833f14d20822011c03f01ea014401183770546052c0e58746854701441518d311a6619c4004834e85470144151837d098e0a8a1bbc023007e146a151cd930196346a0a5c3a50e220da415184f88047014401f80f508ca008a023cdbd07da3ae2011c60b0bae0ddc192828f06461f1c3be871b09f2008c0a58d1b0b360d4c02344f994ae0f64698414b8046346c6cd833f14f62a0414182a102963562011c1cb12b60e940114465807e03d423285d7163601445678771097e072c27c8aa1042a343a27cc5d708ca1c3c0288acf0f221df425f81cb0a4e11746a687871a41119602883250fd212fc0e58d4d08be12144eb8d2307da369a226c3e907f2275c59e874e86fb0d3c281860306fa175c004835305f225941f38465089a103a263c60900a20df40d585d7069e169c1a94499827601bc14182e7085706544088208869f315c30a848108ae0d3a01fc03f00a203d41bb842b1d7511062e984b2885703d40288377007e01441478791046a131a1bbc50314b2115c1298481069f1d3c4eb82a387f20fa44e2403f807e014425f81cd0a163d1a07bc5d30bd9039e141833e807f03d402884bf038e182c5678791064a01a41be80e7007e26fc1a7828306ee462201fc59b14921ef43f48051159e20dc2eb84f902ca117407b8005093211041ce83e909ce00fc15189530cda10ac30c85ef109d13e63c8877d0a4d039e07a8051159e1e4403480e7137e0d3c1418b2506ef0b9c4fa8ecc81cf014425f81c700d2039a151c377007d039e19287c7159e1e442eb80e709122bf45a782a313720e741fc84e7000a254c01f843107ee158c29485be81cf395407390b686ef26dc2e54153869216741bb40f589f203d40c181530bae0144287852106ba0ddc6c19069042e0f621bbc35d0812342402a81ab06ee201c20245218a1e014407a81530a42148c69a8a0307b1148e4c781088a4306ac3718069151a148402885c11d39148608481cd20cd143e27c80f500aa054c0d5859d0682127c5468ea100a22b3c3c889a320d1127e0288acf0672175c54281650a410dde1f4856500d243840388b070e1a08c424f8395073a2aec1bb82a122021ed21aec4090aca1b8c1e0835c81eb054c27c80f506820144567877d0356148c2878a8d17ca419a287c15309f203d41a08051159e1e443be83390f7a1fa44d0850f1daa149c895450f89f203d41a081530bae17f42c885270a1e07347624527846a268c5f280ec8a47054c27c80f506820144567879106721ef43f481ab0a462a340f390688a47175c54283411342148676a85a90f2208d44d180ed2255)) (q (ReplayFast.packedGroup 6 0x1dd437886fb00f6034c4bf8039034d066e1ca84fd01390606254818103a1043e28181af0bae182401e85971006061c002800918ae185408783770d7e18bc57387a70351054e23486188167003c19e403d81663a5c059803d1d16049e028839e81971b8c695403d816600f476c40b38166032c093844d1f51049e065802301664082065c0b31ff602cc2d289771f520cec7ba40b38c1a02cc0a980d10196013c3fe82f8819702cc065859d024e0344306804f023b13147ce40cb82a6032c82384051f65032e2ce80d10c1a01dc38486750676120425182a10196020c37d8adb1fde3bf40278289065a0cfc6b486e31c05032e20083bb16e102ce05980cb023a0344306804f046a17540cd842d07ce3f9a08ec0b305ae0b2c01e80d1009e41142d084a901d213dc09584110725032e01e80cb094a42c2065c0b3059600f406883e7209102ce068860d0196175408880cb0baa00f416582d70166034418387931f663dec180811d042a1eec70f40cb807a0b2c16b80b321620e3c01e80d10c1a032c0cd8ad51cae04743dd438f859600f482340b38166013c15dc2bb208d0b5e01e804f073e41d2165c03d0b4a25dc165804f15aa0bdc18391090f261e747ce42cb8b4a0cec03ec1551fe500f6068812f0c2a315c1e6807d0bae140c1658005008a115c2408497094612ac2548391071e16fc4e282d707d210c401e89d707911016026839f8baa01d208ec007000a09242c5858d03fa13f427b8007095601ec58a86fb023a004c200839e8493001c00284ab049225a43ba91950b1e101c202840d0df5113602882350baa10b2225c7950b8905562ea81f880fb140c2eb86090b4a055403e8021030218541bb85cd019111063fb8a32851b25b414642d381a21834169428d851a09f221ec2ed007d10b6176839888532c5423f4109834e2cfc0d440eb81d6286c084442396be1f9a20fca7f05a107662b68565092e076220bce69065a34d218ac2ab05660fd4040831504e50e4e11789e307251036271807a8817004400b433b80ee251424082a106c1056e068815a84470ae4111414f849a053a090c1e502410a16066833a837324bc0dc40158b0a0052048c54f0121097612e828484af181c52741db84ae076a202c4bb08950f062b183c087eb45ec55143f389b610321f3c60510550f962ce8416843b168c10e41cf87e6073a10fc5a3043d0c9e2c2832687b3168c23543cf8b4625ea1e6c189004506e64da81b887933de46b8836f1e290f0628f82d714b10ef63e08d44803f041c00f43a1879e128c386439f877a0e52102c1cd000208141038bd2801b003405e865c870b0b8417b90d5221212ca1bec1cd07c90b7e10b82de8407080c0e58001040e081454e4203840601d2127c1c7049d0dde34f89970d4d080e1ec820307e90da6211846e86c7085c164434f88be1c02199c7c5143d0be6147806e857728bc19142258d42147c36541ff87fa3b320cdc235039a20945f282830a7d03ce0ca8093902227d201fc2350731008e01f8623007e082c04980231f51024e011819b01e607fc7488235051e1e4404941ff807e008c42e834e81e707fc01f80d1007e182428182fd0046115407484811d2e3dd4079901e83ff008c80741538c12175c41a8aa50042032201fc02302a607fc7d34023807e082c01181531fb506be3b580211412182402a81d1030e0cca01fc03f00aa06bc2eb85030bf106be0a980231d12013c11a831321aa268c7ec4165879227120a9c2f903fe0aec0b281531f82015402c85d7035e072c11280f7040a00020d7c069011a10b20a9c1ff1f820aec0b280d903fe175c0a98fce82cb07fc0b285991d0a0a3c11a879113463efa0b2c1ff0576059402a85d700d20d8c3718b031a56197c0e5822501ee1df410081ae86c701a402a85d7009e03dc3718d6882cb01547e08e8b0c16175c027823506620c8c1478165218e1e445f285270b223f942ce8fce85770aec17cc1ff1f510ba62e9830685bf174c16442bb807e015c0ff85d7057637e416f8dfb1b9a175c22f80991c0e0ba46ff83a3039a27542bd9141064a08045f242e98bae2c6c72789e11c090b7e02b8409100e373215dc03f03fe0aec7e0804b00ae175c16f832513aa2bfc77c42df809608542d480690c16015c2eb8325065205942e989b9073e03b4244845f0e1e3c0215dc03f03fe175c77e80571f9e2af47e0403f83fe380c0ff8e8b009600fa152c5d31fd10a7e0258db48413086c21441ff80460144275901a83cf16841a4409d878202720e8c5a11491066e024804d1b6d062e2e9814b927e04c688f87c50912177a08cc3a50cbd04461708119060d03d62e9821b01d5039e2e9901a8127079c801406f8efa1e442f640299386118a011c0290416008c014806f01ea024c073905900a20734147877102220642073c0930bae015419c80e6825b0ce44ea40938126417207bc3a50e221bbc1b4409380aa175c04980f707f20f8c1f4896081ef0e940288368812703dc7c98d9701b201542eb800d05460f1c49683f90ff21c3c0e390a5054a124404940f781b201541c281311b2d036602a85d701b20f8c1f385010259036602a840b013604b41e640298052034407a802300de036407b8e9b09920a3c3be823517ca4162014c0230ed603d403780d901ee3a6c264823507ea04240d586e30051) (q (ReplayFast.packedGroup 6 0x2fe01b85d7017d029605280ff00d2414207fc0a5025600dc49485d7017e182c10e8fcf00a203fc17b838522120ff4844904f1f1638cc4cf86e305a503fe305883d015716f417382830155029605280370bae01a400489c306762bea061c21d22f606f42a880c30629028e15b821d084207ac04081bd05ba0ab407f816b01461392055c2f70732442408040a5825600dc05580a4820306bc0c940a5843a175c02b80a5022a040408a833b1f4504562e990b68203182c2de8283043a0d8c7f68051144e41b2052c5d700ae1224052811502020a9208ac48900ae0b4419d911f03163e7c40f8f82817f0874305859f03d20c5438440a58912015c2eb860b01ca16f42cf82830316052c85a90a90cde13bc4e14093842e024c05240ab806e089c11c821d22f604ac02b80ab022a154405f860b0bae015c85b85d3042e0cec069804b1be9045610e82270472273c0e38403216d02ae01b822700ae175c10e823906be45ec09580ab096e154413280c3017e04520cdca6f0d32035a08ac489022a062c08082f8821f014408740ab891200dc11380570472182c2de89cf0506071c13480ab07f2303c0c94149861a088207ec77101fa417208cd09d0ba6417416880fd8232365a078c31b061e0af40a440bd88ba107a01bc0bd01e203f40668a970b4a00242048a750b8600dc51a854d015e08c41f18a432142066c7ec43e3a0c6066c7dd40f1817a2a5c05e80f1049301447ed40f1817a0f140788c231f920bb41e7907a81e302f4611907e817b09242d280fd00d200240a8840914ea173c5b8848109aa0e7442280cd0b8600dc25a85630a8215341f080af07ee08c405e83e307ca3d747798d5f01e20b321f2d0d10b5a1f8a124c0fd00d20f9482880691f82092457d43e580d20f8e7e3833905d241ba1e7c217084a0ba21e1c307078616341a1c5d506850f262e789b8878b039c80543bb8baa0f6a095c0e7201d03f607e812a87433dfc7c789930e590e4e1d5894a82570874095907d10c6424479b8fcf09e61e6422f9050825704ac54b839188c63f6a095c0e70ffa0b8486a83911fe242fc09590b687230e44328845f20ea14647e043919eae146477e4061809601821b2c3db1bb50be67b283651df60be46b3438f87b638d21c5ce2f009613ac83d4343809611f219dc48b060a219488c85dc865b1244355813c83d3167c0f442fd8896171a16bc2d71bb50be6083899485af1ff41ed42d39a8a3ccc4a68f34841f164c10740c58aea0f14062869100850af627d86a6839f0f940e7424b80ae2af422f858b0aa629d20b1c5a5056e0ffc5b186e515de09e201bc40916e216941a4858f14ea0ae415e84ff14be00dc862828d0cee092a07ec21d0b4a2e1c1a48a750812015c2c78b710e12135415b8ac7096a03f40b1854113160f82165c9390042282215fc45f083d0aee2d28340851b2dc44228d06851311740bc406787da019a135c59b0b8d08b61d1816882ef0e940b4c2cd21ae0e1c5a3862882ab167c4bb411b94b2331c1294113874a033a081c3a502a903ee15b80f90f9e0ab407d849b0235009e1ec82b700ae2e1c210802702d20a4c116402781f6040c089802702ee12c2012c2bf004a0f3a104c5d3041101960258064841f19fc2b0420980960822073c0e7041d092602884f30be108f624983008423012c416420f8d4a3ea20d7c231038e273a0c2c185035e174c7fc41af835e06120ddc5cf08be17641bc83f90f7a06ec40341d980920c2208bca59022e094a0d7c0231309066e028842c830b118c7d4418188be18a20aac65f05a1043e1d5880a819f0c6440590fd0479023e068860d095a250422a4077851e20fa036c45f1e1d018610a820e807b16940c24039846a1bca00ac015019e12ac01c803d081229d400c83950b1a0fcc228403d802a12ac01c84090422066c00c4015802a12a401c85a114e90056030803d00ee00e40689147002a01b203bc03901a2060401ec077002a00e401e820b02a901b603684a3092e034401c805708122e1c135810f0e1a10c4047406d8072094c11784f700da1ad41fb418781d20f6a0c0c00f170d043e1c5810e82b718342c98473052e18ea03bc0390416005403b815581a2183414682d28257085c180410f8072125c1d040fd847209744d2407780721bc420485a500ee341c2b787da81d3175483a40d385c20c1c86a912d0ffe27d204ac2e70117190c183407b8ba6144201ec0d10c1a00e42d2803d00ae102427b862107c1018601c81d90b3a102453a808b04b2128c267401580c2162c01c8057081221a428e83e3030e13f438684310df6125c238839509c20052030c5ff0072015c204834914ea161c25187db09ee11cc1f08529141900f640484a3092e00e40308094807300f430680d101f2034c01c80e900f603443068e8b1fe63f047b385d5009e03f47d990d300dd03f607480d1007a169403b8945028212041508441088d03a606980f901a2183401e80e9007312ac01c82fd01fa08bc0ad84f7085103a6074807b024e3b62074c07b01a603a40aa804d217e0aec7d240e980f6034401e85a500ee25140a084810542110402880e9082e39f2074c36115aa01d2069c07b01a200f42d084a9109a03a4117833d09ee04ac21140c98b2a2a9203dc0d10302043c06440398c2e033c255803d0b3a0d0c323824912d2) (ReplayFast.packedGroup 6 0x16dc2ec87bd07f20ee41924131844a1aa2096c28309a104962e286b90b91048675687c11c65047613e8ae504fd00be109802e8237014411e410f8aea083a07fc92f044503ee2ca814e81e7078c09040f18bf60492072c0150235030e360815a8177005459a40658ba60192051c56f078102860138ff6807b062401e4027804e0132049c17f16cd01f674b804d1ff6008c0d7406d8baa05a202dc93f09220cca026c05b009a00f4051901480b700f4073404d807a01340789004809b10e401e8e97007a039c807803d202a00f47d4901f007a401402682291eea123403a87010ba601b201ec03d0cd6024c03e805b007a183406884750176028423a860d01a2005473a8e81068605dc6d986e31a5102ee30680d11d4e39cc1a180fb0dc636e2050c2b7035a1bfc8b7829e812701f401e80f900b6140c0498e7c80fb02ec02d80a108ea01f205dc03d00b6028400a8e871d6a3ab42ea805101c902ae19c822680fb016c01e860d01a201f418386e3067234ac0bb8e848143038c05d803c80fb11d44df82e105ee4354884807d1b6a0c046e4407d842a114c030405b80b600f403e82b10572013c0618f9c812725dc2c587cf0c1a028203ec04f007a016c30680d100fa024c15b810f0b79024e7d28f6705da0f3c7ce407d809e183406880150a0618542eb8c5706ee115c26980ab09721e6c1f489d71f09016e01e805b057206b417380f30902151410f828301a21d64027812f05ea0cbc0df81c7012604747f4405b80fa00f407f80d100b61204248825318ae139c7f890bf05da0db202dc04f00b60474094c9271fe5047630680d106c20a84247810f835a1bfc14182f507aa0cbc0e38a5c80b7013c07180d1002a140c30a85d7166a115c02d83de81ff00f4027860d01a203fc0878ff30baa0ff47f4410fa0ea0bb41e7906881ff038c05d40f3857206b41298129149902ee06880150a0618543b585d70176315a072c60d01a20ff2061c48f01e606b205dc11b166a134c2b185670ba1028652c80ab06ed01f603e803d002a013c8488fcf018608f203ec07d007a0284335860d01a2005428186150bae315c1bb8f8d015714942de862f0e95028633580d101c60054281812f0c2a175c62b811b008a115c02d879a80fb00f403bc01520a100f601e8ebb007a0ab403e8077014203347c940a181422a5c7c990a70786390402a86e31b2e3d0408781570176428a050c60b0bae3e4c07285bd0b3e3f6c1419097025a0cfc02a8e4080fb00f4156807700fa02ac54b80a08157182c2eb90a50b460aea03ec04f09223f6c1b0880b05420e8c1d28d9709ea425a03bc03d099241f42d28077213900f615680f1055a02ac01e807d08ea27dc747847505a2447c244844309ce121422f82cd21ae23bc513852d0d0a0e24022839d1cca0fe40988d270b3e07b451483e10b0e33fc2e3407d80fa03c6034821c80fb01f4027882d01e203fc85f40f186621fa43e3804f09120e7c342881f1f4a09a4858407d86621fa4681845f00fa1c1c7ab40d98912000c1e4807481570ab4034821d007a0ab405580d91dae39f424480e50b3e3b1413b8e6881b318b412e40ab809e01a430584c5216e12244248700807b0ab4034821d007a3abc76b82ad015603641148e7c81b311d42468743069502ae034860b1d16014431681fe807b00f4847811d007a0ab406c8069009e218c7c682b701e2423430080ab050103c6078858d0b3e16f417b908305061e944af40f1856e01a4123403d8b4a0ab408e80d900d2013c01e86010e120adc3fe83fd1f3900f6034816301e2175401e416382c63e82078c2291f49036602780f1009e0c4c86a831922120cc42d2879d03d6036422f8f4e83d7013c18990d5063244242d2879d0579047615682d3009e01a48bd860b023a3e3415b80e5107a16f437f859f05ce0a0c84183d11b1e1b8c0f58e35139e0854118842a823b013c30580690b4a039408e42d38c1601a402784c5216e0af619887e910922d22156c2ad1d410aee1a9821c855b013c16142a389021a6a079c28305ce03ca14fc42f092903ce10b80f284d3157485e425d8bae10dc19d4247838607140e38231128e0e64884844e845303340b142278f7a1f1c36841af930a07e20c9c48b21a1062e2e98e4e82d7014414f41198ba6175485d410f82064172080c5cf0b1e05da07fc5d505a103f63948e0481e3218c03a40d98fd21ef43cf40d388ba1bda061c217210902fe00a9014814b3aa40348e9880d7167c03540a3802a403a035c5ff0e4d00de20a8ccc804f00dc15d80a520fa009c05283c5019a008400480370c16175c895806b0b3e2a640518fdf213604b483040a3806e28042eb80090922028c06184ed017d030e24885d701b20a8c2b683f9048e0c843a783e90f7e014487e8fbb155e3f5a05fc22901e2277c7ed8f41026e3902051c0a31fb2365408790948147085c82e80a30876275419c8d6281473f5c3818d92804f02941e28037004e41ec49482170c163f2402880d2804f02941e2802701c6015c01b85d701fe44b405183f5050603f40ca86e309d9028e02b85d7047209740618118804f02941e280bf006e009c0518f910ba60e82051c0570bae45ec305883d0b7a0bc414180a301fb427407e8a5a804f02947c98037044e08e402b85d7014a0f14305802701fa125207fc2e92139))))) (q (q (q (ReplayFast.packedGroup 6 0x48c06d811301de042c00780f50b0a045a07ac5d501d603d2085c00f170e01a40c38e2681df044c06d810b1512046400780ef004201be03782bc81df003c0774119801e1d045c3410b8226036c08c815f02160c6487e90911cae41d485e8ff30b6e117c01f812d2161058e00780eb05a2447c03a80450096058c8778dbb1b8a1c846d9415f801e2e1c0348e270096000c3f4905115f61ca483841238ffa042c03a411385ae044c091811300060ac2089c39f009e012c6e181130096175406d8e531c4e11844e9823c8253067403a412788be285208bc39f00a2012c70280db08c2013c2ea80db0696120453a816a8227036c08981170226036c2ea8f3700ea012c6e88d11106608fa089c1190226048e0258e568233036c1cf8051009637e4702806d10a1045e7ac8de11e62117450a8f508227000c3de830701d204642e9886312ce36a2085c04f156103d60b5839e80db117c03640ef81d639a2070c0510096373201ac0511f763f246b18175006a3f7a06dc03901b62a5c18383391fc1036e01c85d50721033e19c8fda816701d4051c051009637f2021c31306464354863804280f3022c863821315562812037c0eb0b120442036c5d5044a0f5c32b91310ca218a439c87a5090e120c274841b074605ec07787830f2e20143ea83f1062e1ab414382fe80cb0a4466840638b2a0a440f981a680bf0dfc14790c70f22010e0af81b0807f087c0ec403980be003c19280d1002a00e401f8dfb170e3a1c07a8fcc807f017c05980d10c1a005401f820b0a06185453186b50d6e18842078952807f017c01c860d01a20c940078b87007e012c094403f9c1236d42ea81108073017c059800f064a034400a80390086414c71b803f2126185422b850d210d00fe02885d505da2e1c01f8eb080870c9400a803900be0344021806300ca374c30a8457142a3cd2032c04300ca11a400a8a152109019619280151c69018e01c833280870c9400a80d11c46010c82b820b1d3208d425e904e8087014400785d505da2e1c01f8e988073017c0598043007201b403280630431019619280b300a20344306833906121f1c39d80651ca501b602f804300720c9405980d10c1a38a4796833903b21f1c39d806581c212041c483f90a0627143108a6280730c940598051001e0344306806d00723d642ea8b87087a39aa01cc60d01a20c94059806f00a2003c19c8371044e1e4403290b300722e1c763406589a207d4043828300c901be0288e5906721754176822701161164725406da0ee38a42ea837100de2e1c751406381a2183428185d718ae298c0b780a306ed010e02f804300a202cc036404380be003c19280d10c1a01e40218063019e2a24068860d02d204441d18b871cc9033e028833905d607643e383e90e761d544d380e1050612040cb812307120b9c2c383f90e5e448a031c0510672089c1cf8e4c8087014419284d103ea021c14182950426049c02180631ead010e0938de100a211a418480cf0e760e7406f8105063e010a03cc33901d20c1a032c21300c704dc0ec806506261cec1ce872300c6036a032c04903b2202c39d848101c1017e03c805f002a3f3a02fc06500f23f040688d69074a017c24088ef0f7e43f4089837880f3019403c810b002a045c846410b80ca01e403b80150576042c79b411388ae1852085c60f00a20c9400a8189000611a418487bd0dee1cec089825d0a1a269c554810a82270c2439d80150b2a38d408589a680f30144032807902ca044c0b34219821e3d220b3c1171b55059603c806520e2045e123833c821f140c08b410b8506091c091407980f20192070c137045e094c22b84e701c2096c1d940798c1e0144036c0d10c1a140c62b8a63090218840b24065802a01b40328fd5002a0c941694065802a0c940368851021e0c9400a80791c76424c14c8371032e1e441738065211501e600a82bb1e6e0bb42ea8015064a21440c4828f06120e64045877d0e7608cc11a8213065e04dc1d9821900f2139c278825314b2120422b836f01ba03840b3810b05161d8a197c32501a2005471b8af51602281215dc0151b1d043e0878325002a0e7c71d8f3b08d21434845410f802a0aea036c32f021e0c94068860d0676012c704806d1a250cee0898d68866700544318462865f0ccc028832e86670c9400a810f10a20aea087c325021e37e41dd8fc6821f0144087406d874a01b2197c00318460ba42ea80cf074a36a2192c01112150c862c590f486373a74751861b1d490c5652c86b701c90c3e00a8b2685f33a64755841f1a5d0436356810d07ad02762eb840910d234242738501013a2bdc22142dd801e07d404384d1197200ec18f82dd0fa50bc60748069152d0b4e428839e857b2e1c73442bb873e415a158c2e921710a7e3de894e833b013c0b5410f81d2308a078c07500a2012c6fc40738bf619dc2cd80730ada15d408784d507ee03c433083e080e728ec0ce807284ef174c6d1426988d21cb212ecdd31c6e26ec7184247800a001c097423d80ae2af2114c0151c8108961eb84690e55088e20a870a843f1cec887403b834a32e418f803a82030404081420fa0fa39046cb870b213907fe68d81031c5d07ae21985c4837f36ec0bc8eac835f3aac3e08d8a805f069c01781a882ff175c41a4163809e012c6dc415b81aa06920a7c45d0746) (ReplayFast.packedGroup 6 0x3441534035a0ea0d0c713402f831e35f2014c0e71ff9000e02f85d70006200c14c85970c1606ac01a883503a200a400380cd0d8e06a401f8069138600bc01c80650216060c06a835d05e62a3475284131ce500e6363805f0bae20d414c85970c1606ac08482d505c60aa456082e70d3213344348a8c806b017c2eb800310060a640d580790b4e134401a80eb0072004402f85d710060a640d585a709a2010c0708051009621440898df88073017c00182990bae200c0d580790b4e134401a80eb0b2e182c00b86c70352018c0668069038e042c06a82f304f60a840d880430efa014445887451de63ee47e2813f1eb900d6001829900be175c40181ab00f2169c268803913f201bc01c80170d8e071c01a804280f3017c00182990b2e00e40d58119027603dc01f80eb00f20424008804301c2014402588511bfe37e43fd8de280f30a642cb860b05f60abc33d8a2d1582289426986970cc900fe001803913f200fa037c011010900fe01c8249008500a614c85970bae182c00b8af5157e0504002819a8007017c2eb8039035611ec0638003007e00a415289c3113a01a422f823d12e61b8c120862d028e062c11a813713dd00a60638029007e031c001805f060e0c141989119013a3a84034845f0dc627643d0403f8072000c06c89f900e9000e063806f00fe000c01f8929022a0a944e1848900a20d3a01fc07f018e003c02f85d7007201e401f407f8072031c00789f900fe00840af407f8072000c063800f13f2017c0d5912b00ca169c183833900fe015c877812c818f017c2eb860b018e03a406480d3054a270c44e85d300a2117c6d186f72151034e02f860b0bae031c06480e901a603a4063805f0bae00e418380750672058c434823d09ce0512074c0c7007227e401c807501b3028c2648051002243847ec8a431f75031e001805f0bae031c07580e900aa036418383391de604d477a40d98006031c07580d901d103ae49489c3113a174c0dd83a51b4503a61b28307060a01d419c91190096214470289a91c0d031e02f85d7007227e4042805508c6358c7dd81031f91021601c816680ff03ac74440038266000c037c89d005100fe5c381648053003c01c806f1e81000e0a78133001e017c2eb8189007e07442d0849d03ce00840c1800b008a00a400183130c4a2a4486a80c713f60b94729403f829e017c30585d702de04cc007803f00422e1c03f89291f9e0d6c757407f8052117c06d85d303760e8c854403f8266003c0a7803f125241440758069170e3aba01fc05f0c16175c0b7814f02ea04cc007803f00aa43bc03f89c3010a15c203fc5d700fe03a201fc133029e049c230803f0295049e83890b5024e394a0a7c03908f6017c30585d702de175c30581ab212e428c82e8fdb08d2053c0e781e702da3e4c56182410dda3aea0a7d07d06720a7a01fc929054a062c1b9803f07de15c2059c9f9016504ce02f860b0bae05bc0b4813301a73cac7a388671ea6034c6a6413380be182c2eb816f02d205ac2c2814f069200a422f818702b6174c09988172151061e6b48da30a0e34d2014c0291f8105ae0b4805f0c16175c0b781d10bae053e0a7816b02eb3f94854882f20cd05ae0b580511f820a9415f416b902e0b0a0a7cd8f1b56360c0a78d9e82d300e47a0803900be182c2eb816f02d1059e051816682d3425c851905d1fb6365c23480510ded059e18c90fd041e41720b2c07502c7013c0b58599099601ca0afcb87099201d20adc45f01b5052e007816300f22e1a099c5d300a2081c6b38fe302663efa09ac103029635aa04ac01102b5010e02f860b012a071c021412d83ea165400682dc8247182c421917882330a6404b8a2b0f1a166c2e687a30d29045e2ca81ef034a099c17e4095940a1b1c1098095033d03de14c80f70b2e182c00781f100ca1b1c0d487a7013e0c7456082a90cf2194c233847682172cec131834d0ae609ea07bc60b05e60ad413d40f585322afc57a85970c0229bc05b86c90ada24ea077c4cb008e1e8206dc7990f4204d403a405f81b600e402f82f100d203a618383391f81017e0a0805e81b3050403cc069060a0c1c88c83390d663f0c3948fb880e71e84308879880bf036c077829900be01cc0038abf05ce376c1048f4a80e71d0400b405f81b6017c83a845f1cae285485c405f81b6017c07780f5000e003c039845f05322afc1738af50542175403c859d0baa195203cc07908be392420f8d2080e7175414c8007157e0b9c713804b0afa022a02fc0ef0532036c02f80731bc23cc479d804b00d2005c002800f1aa60e940448eef027603647ad407380be175479b88591bb5017e07780db0072042c02f8005000e003c07b8073022e173c0748863013242fa08bc299157e0b9c57a82a100f238b40898e3a81ef036c07782990216017c002800f000e2bd455f82e70542045c025807920ea173c43180f71b5d045e7168d251c9a117c3c0405f81b603bc00b86c700d2389c0e3804b01d2017a085c0ef01b603d40028007001e175414c8abf05ce2bd415080790216389a089c45f1a42091472a4079809601e41bf4073801e0014039410b88be0b3403a87990f42435c02584e707d20f841fc8d2112b638d207ac5d5002e1b1c0348e27038e012c02f40ef81b6044c00780ef151201be795806900dd03be08980db0216)) (q (ReplayFast.packedGroup 6 0x253c75240c7818e34b2084c00914a1040e0f082db0345017e004805e81f3013407f8ea481ef002416640f1818e14b2075c0090ca103a600483ed02f20a2410d833508ae281c76a40d980960092069d109019f002417b40c980120b4205bc009070101b6004806d0cd60322036c00900da02dc06480cb849a013205bc0b70002024205bc06d002a013449780b70b3e07942ca809d85fa024c167805d148d024e53984a70d0101b60008091009a24bc05b8ed500da024c24781ad0286027433980090c1a03440bb862908d2349a04ec0090002024404981ad009a24bc247814300da1a0c74e8d2d07260a8c04e4093801201b40008091016e3b5415082b70572024c74e8e7308da3a92049cec50012000404880b705720b3486b806d05ee43f476a83a3129e024c09e8e6c8127000404882b71cb501b60048001012202dc76a860d01a201b400a8e991d6a3aac06582a105723acc17b83b50f4a1204049845509ce0e6c75640cb816e3b54026892f002a123c0d68143050634bc73083b108d230fc55c87bd1d661cfc1ec89871ce900060048000816f002403680b70193000404840b781a217fc02681590b2e0a643418abf158202dc09c40c7874a0eac74e40bf856e2bd201fc92f03c600fc5ee40b587560da204ecea500123a741d58393071a120473980f90f9d025600482c8812700241738197035a0a0c150861b0d1a0f4a048c0791d050226004826880ff002417c407980a2009203ac009131901b6068800900ea01140974035801208b2017c1e308b500960048074804712341df4009806a174c2e787fd005e410400480232152043c4e1400993f2270c2e987fd005e41040048035074a01a4152805110160c64044848109121c642b88025022900d62e985cf0ffa00bc4949041002a27e40a885a5004e18b4401804f216a1a1c4e140238b3e1824165876f00990036008859712e2112404a40098012000c01187fc80131ff401a800d009a173c13b81e3001e24bc3e186c700da002402a917b12e6048c3fb81a704de050a036c1e3001e1b1c2a3885f0016330c0d3827104ea06f40db8130801b00d402b82770416009c00781e310be24bc5c390ef197206940d38271001a306c0de403f8cba24ac05a855a806b174c82040338572168c1548033038900a60019009079a00a483c402f8006008a014c205073d00060178001005200fc03681f900f200d403486e31a6901e603a804b040a36fc505859d147101b601f802f00520c1c3c981f9002a2b0c1e6806e807f00bc0008029007e01b403487c1049635340e584031e9501b6014803f005e000400a806d0f82365c0e58403213901b600a8ac8807f00a40178001007e01b4125840904b2376c1be8f4680db00a40178001007e0054204825900da0df484b406d845200a201fc01507b600d468d824b1a2100d60e58556800300d4014802f000201d40288205143a3ef201ac1f91d41000603a8001039622c2017c029000600bc01a807d04963c4201ac003200900be00180be805300fc017802900da01a40fc803502e60e3c03c83db03f20b843d782d1223e1cf4034845f02f6223c3d086290696106c28484c10a5e00e410b840322ca07344b14079877a398201ac30707b607e417087af225a01a41c7805500f200d43d0862900e61e641a583e9083614241ce858b0b0e163c27384c10a5e0f840c78039042e100c8b28195038e07340e48283035e024c13e85c70b922b74547826709ba09b44a8403583f201a422e8eb10f82289c01a8d9080f307e41c780690c0e063c31f8055060e0f6c17087af225a10e43b2847b0f4218a4039879906960fa420d8509073a162c2c384e7098214bc1f08039042e100c8b28195038e073414183b7035e09f43e4863d04d602444308797151e099c56283470dad01b60178029007e0c1c03f807900d901fe06883391f9101e602c81f9060e289c19c80010396097a036c029005e2144513403982423632017c02f005200e4036807901a201a4064407980f21804183817302220ce4065406d807200a40178307013a01b403f8069019d01fe183817300fd01b61838003004601b403483db067237f2036c60100d9027630080d102ee02743e086a51ad1027630080d10006008c036c6a51c060d0c7f94039805200bc036803900f2031c2c7809c818f032403480590006008c37180c681931324513409d944e058c2644079833a289a01cc2cd218e0bdc88483070006008c30680d10072044415081b3144e0ce41008e5d23263a32036c029005e0b448d2830700f2027403680690406289c19c8fdd00020dd46b1824f187d01b602c807900ae000c01187c1018e163c0818d970006008c03640c7831e365c036cdab1b5e01b46a6409d80f2289c00180230096014407080a31c0a01b4704408590662c8a03cc3070c1a03440bb807900ff1f0419c8d6880f30bdc884830706723fbc77e87f11c0501be74486f31d81018e3c88771042a1ffc030402f8006039a014c02903f23a7c001807d079a3a9c10b82e90f260c047424029807e00a4017905d20a203341e68fc106721fa483a81931f0900a6014905101e21f041018d8280bf1074106404385ce082201ac1cb000100be06880030c1a008c014802f0f8200d2017c0290c1a00bc306818f1162308a01fc003025500a600180288073) (ReplayFast.packedGroup 6 0x41606880cd004e01e4003818d003a01a47de80d1019a009c14c8283023201e400e80691f862a2c082411980f20334068802700b600740348fc4813f03440668027013e1b9408c4131826a0092066c01d00d202fe00080791f550076000801d01a2017e03c8fae803b0344013805b214a034401380070042007414c81a90426027c02f80270262046204fc0d1004e001c36381df00420a640d4860100b624bc0c681d30102027c3d38a6f156d017e0688248803b03440138007031a017c00e81c7004a01447ee8fd71dee3eec40d8d6280bf0344013892f019a0084003802f17ba078c661865d04e2084c13281bd010208c402f401d81a2009c4978007004206940d3821304e206f4118801d00bf08ec264805e80b702fc15c805a827301447d5413780a23eb209ac04b1bed04ce06c8e1a82630b9c045412f85b21712096c283012904a6068860d021d049e50a9030824701e47da40638f2601ba004c00900c5048600489ea80e7002403940db8012036a01bc009006d04060048100822f00240ff408b8012022a030c00900c1044e004838c821f00240bb410b80121112083c0090c51041600483ea81ff002429640f980121e82078c009069503be0048b7c81d3002419440e380120c1206fc00905c1037600485ea81ab00242f440c78012060203fc331012101be0048306808f0244022c04f0049010e8698031801226ca011c045022100360268023001a00c4021806f017e01fc06a80c70b2a011a06ac023001a00c4026806f017e01fc75f8491008634c475c860b1d820e5c3e288ef1d35031e026806f017e24bc063859f03ca2064052873705fa32bc36a814904fd031e021804d00de02fc03f80310046011c00640bf925e168c30382b916822c3c13d8007004215540d4407f80460034018848b00de010c026807f014a002416887c5070e19cc063407f89160134497807f0b3e07942ca873705fa2c3c13382b301020d6436a407f80123b5416886570f8a031c1c3406f808600c40718023001a01344978299052a3b5403f82b3057207ec040806f0b3e165408b82fd04c233b205ec5750d020b3a03fc04d05323b54021803100460034657805b00df01fc023cd311d6e011c75f405b995e0a642d1875f036e0712023c00900b5010e004803101c6008c006804d125e003c0f186c70a8e3b5402182950cba011c0a181c3037a162c11881b702620b8486a806f00ff002418291190e421ca472f4047925e0acc1778b110101010e0f1892f005e2c3c4fe87f705660352018c023001a0134018800f0196078c3e186c71daa00cc73b8e791cfe15a47394033801e078c2a3892f019a0adc5598143050100c6011800d009a00c4159803307b2033465780bf1daa010c75d403380620acc0268e771a5200cc03f85a30d760aa2018c04d125e00c402383d91cee34a403f829915ea0aa45878007013e270203fc00907b201340878e791cb63b54230841f1ce5011e0048031004600340268033019a32bc05f8ed5008634c473181571d35010e004830505a244648d2810b001212244d48d2707263992019c009004600340268e771a5239fc2448033161e07941218e788067002402140318012008c006804d05720adc73b8d291cfe1224018803300870a6476a88391cb500ce00482b71cf601340e98db3044639ca018c0090b2a03c2011c023004201342cb80090b4a3b54026830505a2050488c91a51d4226840774023809a01fc01980230b4a24bc51180431daa00c41418295017a011c1428e771a5239cc73f8991157239e2023ced50b4a011c75f8d3901f239b4265817c817b16940f28caf02261b52023ced5008e3adc74e83fb1a6605f4732404780123b541f5830509960dac3d886ad063500c600480bd0426013403f80431daa16940198023125e037415982b701aa3a8401880471b660a2473d40478012037c4de8dc71da2208429940319daa3ae4023803081bf002451e40dd817a013403f8033004613fc0cc81b901ba3a7c1cb8599051d037652180691d7102f602685a50352068c0038011017a31c413c86e516c502f6004804d03ca16940e3807f00860a8405e84cb0caa03ba05ec0091daa03e41bd8e9c808700cc2d2892f0c020a640528043145a18d46b28a7c80872b343bf8250806708745538043000e00ca011c07f1d823b6c004804d00463b5430082990b7a39bc740848d0696117c75340a58532079440c86d50e6e102c3bb8abe8047169402680a5144634ec05e8ecb195e0a8415b8e6f00463a0205ec009017a3a9a052c04d14c2165c2ca83271d023a9c76a8ecb05421e1203fc009009a16948958021028204a2021c10f01fd003675480431d6a00242eb800d1daa01fc6dd8e9908ba01ca03fc04d1d5a03a474c400d8c1601342cb8299005e45f42de8e871cc234bc0068e75020e36ec30981370e76037422f8e9880870024754804d014a048474c80df00863b5422e807f020a06fa021cead009a102c55f80431b7504160f285950022069a06fc1211d3234bc756804d05060a6476a83671cc20c5c41b873d223e261c06f8a871cea04142408a1682430024756804d001e032c10e80171d563acc76a83050d5a19bc3d8861908ba3a6208cc2b3055100ce14c8033035104560258dbe8227088417e41118012289a087c2b9195d042e7598e6d1d92))) (q (q (ReplayFast.packedGroup 6 0x44b488f80011e2a3854543835500c200e6091828305ce051201ac163000e000c6b98d7b1aea122403a8d70805f001c013813b027a003c01a8d471b12346c6bf83a31ac600bc6ca4035800e009c0078d8f006a00de6918d850096044201ac0c90f8a1a141088d168067001c0198035027a009a01ac033025e00046bb4033800204cc00380270276003c06c8d1c803f001c02d8026802b013c09d81148027001c013835704560412003c033000e06b424780130b3e157a009c0012082004c0918161000e123c14181ad05ce1834086839b08ae139c5294013a082001c2478283003e0a6416f80e6800f000400f8013006e00d400a800701ce1834065814f1c3900de00f800701ce085c306803700da013c0744037803e0364009800701ce085c01a8015025e046c6fb40358026058200ac01f000e039c009860d002a35e40a580511ab9005600a8129003d005600f800701ce004c30690290272052a003c0030026001c0ac8130800f004c00380330b2a000c01a84d103ea019414a80930d8a00542c5827301a2037c86a8037006600d40fa80070b2a01940498015001e183400990ef02820b040af8351008100de0198595000600140d2821306023eca01ac0130006048c00f8025019201448d28ef11aba259c7d540078066165400180130b360abc15a808f1492001c01a801503de020414a8149002204c200ac0330b2a00542e485c5024a017421980870795001e3068299032e001c17a40358c0a08dc33e813480570934167802b0795004e019801502aa19ac15982ab006e01340f48081006a065c07280490b2601ac01c80c3023204ec02b809b002602a461480c1036a0f2c05a4049806619ac30682ab006e007c073809300b201240e381ed003e00cc2d480cf080644240768bd51e52043c6a54049806601340f4866b02aa161c306803300ae17e40af804180821bea01ac2b3055600cc3358037009a07a4040801f01ce05543068283052e024c18a815f0bee01240e380350b960f1c0ab85410269016633582ab012600cc01b804d03d20acc0aa859f00ee07b404e401f803e00cc055859f1289007e055866b003d00ae0f285950b3e07ac167401f806602ac2cf8015055600dc02681e9003e027c51481ed09b208c401c809300ee00ac029c06301dd01062fb805d0b9500e601981ed1452027c15982ab03d202040aa860d0b260a4c0618143018a0464020874d0105007e05582b3055600cc01b804d03d202040aa801f0b260a4c0618097023204ec02b809b002602a406080710df60f8200fc0ab0556024c0198037009a07a40aa860d003e057c01ac033002a17dc01a85ca803f00cc05582ab006e055415981f7017e071c00a80ab009a02340198155012e014c05d83dd0aa2029c05880590256005406484030e3a3e2c01c801f1e69014e05680af00a62c3205fc60d02bd0276049860d006601dc0fb809d02be158204ec01500ba0f2c21384350ace26c203bc2fd02b6172201bc0330b3e00542ca824d03ca029404e403580ba0f2a019c033017e00d400a866b006e420c842908f0c46033c88487a500ee056484685491e6e19bc0a94077809a04ac097894d1b1d00de01a8076806702fc01a80150c1a414484190851c6a0fb4025814b006e04ac0198d8e817f00d4055c0150077000409b4033925e183400781e300661fdc0a1803a806b00d48339069019e442405f860d0156039c026894d1b0604bc713804b029502ae064821100d3389c09e82ac806b00d4000903f02da00d4055816f01ce013410b860d00d204b42de406980a604bc335860d002a044c0348d5a8227052c0288fe70da6044a0b7c0cd02db00d406c8e48806b183401a403d807a0242055c0ab01b205bc09e813b02da003c68f416f80de0cc40668dc0815703640558e4700aa032c0348d9c815705cc30680ab02dd05ce026805702ea032c034817282eb18340558e0082e718340558d6682df00047d8411d823a35ea098c06f067204c2072c34515f203920b6c05700d105ae028804b1c0d05a6001902a82cf0e941d18d1c82cb08e411d808082c305840234163801e04ea09bc1370049058610580d0812f0d140b8400786ae0c2c1888097000d02de22f80b682bf159c2ba815682b710cc2fb410583c20b6c0d040bd820a16540f2859f05fa1ae405e8b04820b165408282d90d720b3a069c0d3232504760978e20800f001c08e40ab800e02aa01ac00700690566003840a8073001c01c4009800e002207ac00701e9055e003830e829f001c1a1410f800e043a0a5c007098903ce00380f28293001c12b4147800e2bd20a2c007157d005e00380168287001c59b4141800e07f209fc00715c104f600391468277001c5c34135800e1a22097c0070f8103a600380e88233001c2ff84710c72135c228410583c2167c09741019c2e0fb481840d1804a01447db40cd800e0502065c0070dc500fe019803e816b161c190400d80da003204fc0070f82032a034c0070201002e003800a80cf435c3d688a7070d01260b080ce805f086c0248066804316942048341051900761af835704563352003c0d1000e007403480cd004e063403c8fbd0232007409a848d00f201a40108a8b01e1008609a800701a203340138021020a069c0e3802f00f20074034809f1de6357c05a8fb8826b01e400e80690d65) (ReplayFast.packedGroup 5 0xa200cc019000e405200cd005025601f4071911900ae1024015839d02120fa450780188057102416283950b16120453888688037036400d8e1d01b200ac00d8f1d0036032c6bc8c9d1932038c88c902908be031c44780f901e20eb41d785090a5e047a015c007206e006e8158033042e006c01580d10192037c88f90d5060237dc778805508be00d444780f901e2013c27383e9090200f41f08019025e0fe400b87ed1ab900ae3058033029601440158ef08067001c01986010c16048c068861f1e3100ce003814b00a23eba00dc21b07da032406f806f012a042439287af225a03740c882c703b6006c195402f82fe3c6a015c45f0bae036a014cdcf009613ac78e4017800e005c013803a802f00ac00b80030056056470b802f0052408c22f8126805f001c037838b000e04f41988ea88057001c03c802b1f9100a6014813d01b2374a006c045001900ae015807900063eb47e8801f1fa63bd4230802f00663d7c2468701009e214409e8e8680670adc657402f80f23f447ea8fcb019e19bc3d286190d5a3f32015c0790056000c2eb860b1f5a35843b78fcb0192469477a815d1f71005e14c8145002e0014300814702b2165c00f80f3014a2814537830d130603d42eb80d680570004003802b004e032c0b1800f0fee00fa015d023000e40bc0178046805301147304009801200040148163027a00da014c007004e036408e4009805200240008033007200ac0908007004e3c7a015c033005604ec008800f0082345422f8a151af101060078d40805702340f4813b049a32bc09e82a11a9a07942cf85950912117c24287e121ae20ec196864d0cda0b3c07d802b073a2b7c27184db029a25d454a89af0832095405c4039800e365c003812f0276003c01380a11c323c640258215006b02540698039011500ce0038033205e362412680268067001c0178d73004e04ec6578189027a0adc38a8d191aae117c0258958805f001c097813b001e009c78b845f020203e2014c001000e360c09d800f004e40aa004c033005e00d40048029030a00046b980071aea038c23c80c90f8a037c3d7848917362e7c07f8389074e0ea46bc8217080602540ea81d70b5e16c406e80d5021619241818515197d00a60008d7a8013001c019802f006a061402b812f00520024020800120750106019802f006a061409780570052002402083a30002031c7914041800240ca004c001000e01048178f191c32022409186010012469432d90368083010470b807b20610106064911f234a1f1455783a309120fa41c183f9148900a601480070002408c0209024805300a481640418912037c03780c921aa)) (q (ReplayFast.packedGroup 4 0x5615b8014802746940098151002d005600a80170426033401280070b4a070411880230146010a011c5a5038208c40298e0300a22b3c0184015800e008c1868213019a002c00a8231005a014c00987bd0f720ce488c8dcd1bfa03f46f1401580460c341a680cd001e04fc0cc8014804b066409d4023800e003c0b280cd167608ac4aa8585034e0014565858b134a005c012816b01c20264051400f827a003a00ec0cf21fa0364009c007010a059c1bc400f86be0d5c115800f0b4a040c2c38150801f0d7c1ab822b03c2002c009801d0206068c002858b0536001c0074013800e16142c3859700260014007c0250096021406d81168017003c011800a802b001c01280f70096014400a80a321ae176c6f1401386be004a008c01901b201a2001c00302d20062001c0190052000c06885d7005603248d28033000a003c00880b71e3a35046e7870b0e260fb400b8123199a00ba019c06f000604ec03f4029803200a4015402d85320512015c0070006017a014c0190006032488f80291e2600ac77880c9223e1f140378003111e03e4039843f0662139c1f4858b090202440168a7502c60fe400b895b1ab900ae064911f000600cc063839d004a012c027809102c600ac68a83a5002d00ce6e78a151e3900a600380190006117c52581590006) (q (ReplayFast.packedGroup 3 0x5c064800f08be2844416400f820e03ac1d28da0801300142d181c50462070c0e3800f0db6005c65780cd001600742cb829d0bf600241d28015000e033c06c90fd1bae257471e400980de03dc3c987ad00120e8c2d98a67020d00760058005195e033400e4015874a019c07b40099a3a0b946ce4005800a0a6400280cd001e007c159829502ca14144d280070012005c1d2810701b20212002c00503ca1cdc00f80a50179001615b80048027001c0594005802a03340058023066e004c0d181a9036a00140b885510ace2c32011c015019a002c01180138b0e165c00580cd01b2004c0644023834606a40da8005014d) (ReplayFast.packedGroup 2 0x4002801b000500160028007004d00160c48003800600340018019002200240028caf0016001c02b802080130064066801300220064001800b019a00146578009002e003c1d180cf018e43f400a8d110cb6352a00ac0f721ae03640ee8dde801f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31344 : (runProg 6 (evenMask 217) (s31344,get4 s31344 0) p31344).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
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
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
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
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [63] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 12] [15] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 51] [63] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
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
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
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
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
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
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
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
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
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
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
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
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h55 h57 h67 h74 h77 h85 h89 h98 h101 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s31344 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3760,(R Z7525 u98 98),(R u1 Z14 1)⟩,⟨(R u21 Z1045 21),Z5142,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R u101 Z2004 101),(R (R Z6155 u55 55) u119 119),(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨(R u113 (R u89 Z2928 89) 113),(R (R Z6941 u77 77) u118 118),(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z294,Z4035,(R Z7782 u118 118),Z294⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5369,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨Z2189,Z6378,Z2189,Z2189⟩,⟨Z3101,Z7067,Z3101,Z3101⟩⟩,⟨⟨(R Z563 u67 67),Z4579,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1531 32),Z5576,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u101 Z2335 101),(R (R Z6692 u55 55) u119 119),(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨Z3323,(R (R Z7200 u74 74) u77 77),Z3323,Z3323⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4916,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1786 u51 51),Z5870,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u49 Z2500 49),(R Z6842 u98 98),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3510,(R Z7356 u98 98),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3816,(R (R Z7563 u55 55) u119 119),(R (R Z163 u2 2) u3 3)⟩,⟨Z1133,Z5197,Z1133,Z1133⟩,⟨(R u48 Z2048 48),(R (R Z6194 u74 74) u98 98),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2978,Z6969,Z2978,Z2978⟩⟩,⟨⟨Z329,Z4187,(R Z7826 u118 118),Z329⟩,⟨Z1360,Z5417,Z1360,Z1360⟩,⟨Z2225,(R (R Z6436 u55 55) u119 119),Z2225,Z2225⟩,⟨Z3153,(R (R (R Z7133 u55 55) u98 98) u119 119),Z3153,Z3153⟩⟩,⟨⟨Z622,Z4715,Z622,Z622⟩,⟨(R u32 Z1575 32),Z5687,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2378 112),(R (R Z6727 u55 55) u119 119),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3372,(R Z7224 u74 74),Z3372,Z3372⟩⟩,⟨⟨(R Z930 u81 81),Z5007,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1820,(R Z5990 u98 98),Z1820,Z1820⟩,⟨(R u113 Z2615 113),Z6872,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3589,(R (R Z7392 u55 55) u119 119),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3856,(R (R (R Z7623 u55 55) u118 118) u119 119),(R Z191 u67 67)⟩,⟨(R (R Z1197 u85 85) u119 119),Z5258,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z6230 u74 74),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3005,(R (R Z7018 u55 55) u119 119),Z3005,Z3005⟩⟩,⟨⟨Z383,Z4307,Z383,Z383⟩,⟨Z1411,Z5480,Z1411,Z1411⟩,⟨(R u48 Z2247 48),(R Z6558 u98 98),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3203,Z7157,Z3203,Z3203⟩⟩,⟨⟨Z693,Z4778,Z693,Z693⟩,⟨(R u32 Z1627 32),Z5744,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2428 112),(R Z6751 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3424,(R (R (R Z7274 u55 55) u74 74) u119 119),Z3424,Z3424⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5065,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1853,(R Z6042 u77 77),Z1853,Z1853⟩,⟨Z2674,(R Z6896 u118 118),Z2674,Z2674⟩,⟨Z3644,(R (R (R (R Z7449 u55 55) u77 77) u98 98) u119 119),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z267,Z3880,(R Z7752 u98 98),Z267⟩,⟨(R u96 Z1236 96),Z5303,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2146,(R Z6314 u77 77),Z2146,Z2146⟩,⟨Z3046,(R Z7044 u74 74),Z3046,Z3046⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4395,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1456 96),Z5537,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2285 112),Z6600,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3262 u119 119),(R (R Z7178 u74 74) u98 98),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z743,Z4854,Z743,Z743⟩,⟨(R u96 Z1653 96),Z5788,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2471 48),(R Z6784 u77 77),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3460,(R Z7300 u77 77),Z3460,Z3460⟩⟩,⟨⟨Z1017,Z5097,Z1017,Z1017⟩,⟨(R u101 (R Z1919 u97 97) 101),Z6098,(R u101 (R Z1919 u97 97) 101),(R u101 (R Z1919 u97 97) 101)⟩,⟨Z2748,(R Z6916 u74 74),Z2748,Z2748⟩,⟨Z3699,(R Z7473 u77 77),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3764,(R Z7529 u98 98),(R u65 Z28 65)⟩,⟨(R u21 (R Z1063 u17 17) 21),Z5146,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R u101 Z2016 101),Z6166,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨(R u113 Z2936 113),(R Z6945 u77 77),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z298,Z4055,(R Z7789 u118 118),Z298⟩,⟨Z1327,Z5375,Z1327,Z1327⟩,⟨Z2203,(R (R Z6388 u55 55) u119 119),Z2203,Z2203⟩,⟨Z3107,(R Z7075 u77 77),Z3107,Z3107⟩⟩,⟨⟨Z573,Z4615,Z573,Z573⟩,⟨(R u32 Z1535 32),Z5586,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2350 48),Z6704,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3327,(R Z7206 u74 74),Z3327,Z3327⟩⟩,⟨⟨Z883,Z4932,Z883,Z883⟩,⟨(R (R Z1791 u3 3) u51 51),(R Z5887 u74 74),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u113 Z2508 113),Z6849,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3517,(R Z7360 u98 98),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z179,Z3828,(R (R Z7592 u98 98) u118 118),Z179⟩,⟨(R (R Z1144 u85 85) u118 118),Z5213,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u112 Z2064 112),(R Z6208 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2988,(R Z6998 u98 98),Z2988,Z2988⟩⟩,⟨⟨(R Z348 u67 67),Z4215,(R (R (R Z7833 u55 55) u118 118) u119 119),(R Z348 u67 67)⟩,⟨(R Z1383 u25 25),Z5428,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2229,(R Z6534 u98 98),Z2229,Z2229⟩,⟨Z3157,Z7138,Z3157,Z3157⟩⟩,⟨⟨Z632,Z4741,Z632,Z632⟩,⟨(R u32 Z1580 32),Z5706,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2388 112),Z6732,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3384,(R (R (R Z7252 u74 74) u98 98) u118 118),Z3384,Z3384⟩⟩,⟨⟨(R Z934 u81 81),Z5019,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1826,Z6006,Z1826,Z1826⟩,⟨Z2628,(R Z6877 u118 118),Z2628,Z2628⟩,⟨Z3616,(R (R (R Z7407 u55 55) u77 77) u119 119),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3861,Z7632,(R u1 Z199 1)⟩,⟨(R u32 Z1203 32),Z5263,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2116,(R Z6254 u98 98),Z2116,Z2116⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7023 u55 55) u119 119),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z404,Z4335,Z404,Z404⟩,⟨(R u32 Z1425 32),Z5496,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2254 48),(R Z6566 u98 98),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3208 u118 118),Z7161,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z4789,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R u32 Z1631 32),Z5749,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2432 112),(R Z6758 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3434,(R Z7280 u74 74),Z3434,Z3434⟩⟩,⟨⟨Z990,Z5069,Z990,Z990⟩,⟨(R Z1865 u98 98),(R Z6062 u98 98),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2678,Z6900,Z2678,Z2678⟩,⟨Z3652,(R Z7454 u77 77),Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z276,Z3886,(R (R (R (R Z7759 u55 55) u98 98) u118 118) u119 119),Z276⟩,⟨(R u96 Z1244 96),Z5309,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2156,(R Z6326 u77 77),Z2156,Z2156⟩,⟨Z3050,(R (R (R Z7049 u55 55) u74 74) u119 119),Z3050,Z3050⟩⟩,⟨⟨Z522,Z4411,Z522,Z522⟩,⟨(R u21 Z1474 21),Z5545,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2301,(R Z6636 u118 118),Z2301,Z2301⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z7184 u55 55) u74 74) u119 119),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z767,Z4863,Z767,Z767⟩,⟨(R u96 Z1657 96),Z5816,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2475 112),(R (R (R Z6789 u55 55) u77 77) u119 119),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3488,(R Z7305 u77 77),Z3488,Z3488⟩⟩,⟨⟨Z1022,Z5105,Z1022,Z1022⟩,⟨Z1924,(R Z6110 u77 77),Z1924,Z1924⟩,⟨(R Z2756 u50 50),Z6923,(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3706,(R (R (R (R Z7479 u55 55) u77 77) u118 118) u119 119),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3771,Z7546,(R u65 Z67 65)⟩,⟨(R u21 (R Z1068 u17 17) 21),Z5164,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨Z2030,(R (R Z6173 u74 74) u77 77),Z2030,Z2030⟩,⟨Z2958,(R (R Z6955 u55 55) u119 119),Z2958,Z2958⟩⟩,⟨⟨Z308,Z4091,(R (R Z7793 u55 55) u119 119),Z308⟩,⟨(R u89 Z1335 89),Z5393,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2209,Z6414,Z2209,Z2209⟩,⟨Z3121,(R Z7085 u98 98),Z3121,Z3121⟩⟩,⟨⟨Z591,Z4635,Z591,Z591⟩,⟨(R u96 Z1549 96),Z5624,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2360 48),(R Z6714 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3335,(R (R (R Z7211 u55 55) u74 74) u119 119),Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4956,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1808,(R Z5962 u74 74),Z1808,Z1808⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6853,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3524,(R Z7378 u118 118),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z183,Z3832,(R Z7600 u118 118),Z183⟩,⟨Z1148,Z5228,Z1148,Z1148⟩,⟨(R u112 Z2071 112),(R Z6212 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2992,Z7003,Z2992,Z2992⟩⟩,⟨⟨Z353,Z4235,(R (R Z7839 u55 55) u119 119),Z353⟩,⟨Z1394,Z5459,Z1394,Z1394⟩,⟨Z2236,(R Z6546 u98 98),Z2236,Z2236⟩,⟨Z3167,Z7142,Z3167,Z3167⟩⟩,⟨⟨(R Z643 u9 9),Z4757,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1601 96),Z5720,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2403 48),Z6741,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3394,(R (R Z7256 u74 74) u98 98),Z3394,Z3394⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5053,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1834,(R (R Z6016 u55 55) u119 119),Z1834,Z1834⟩,⟨Z2648,(R Z6884 u74 74),Z2648,Z2648⟩,⟨Z3620,(R (R Z7418 u77 77) u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3866,(R (R (R Z7737 u55 55) u98 98) u119 119),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u32 Z1215 32),Z5267,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2133 u97 97),(R Z6276 u118 118),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3031,(R Z7028 u118 118),Z3031,Z3031⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z4363,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u32 Z1432 32),Z5503,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2261 48),Z6580,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3233 u55 55),(R Z7165 u118 118),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z724,Z4806,Z724,Z724⟩,⟨(R u96 Z1645 96),Z5760,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2436 112),(R Z6762 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3443,(R (R Z7286 u74 74) u118 118),Z3443,Z3443⟩⟩,⟨⟨Z999,Z5074,Z999,Z999⟩,⟨(R u101 Z1899 101),Z6078,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u49 Z2686 49),(R (R Z6907 u74 74) u98 98),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3660,(R Z7458 u77 77),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z286,Z3991,(R (R (R Z7763 u55 55) u98 98) u119 119),Z286⟩,⟨(R u89 Z1283 89),Z5334,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2165,(R (R (R Z6336 u55 55) u77 77) u119 119),Z2165,Z2165⟩,⟨Z3075,(R Z7053 u77 77),Z3075,Z3075⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4515,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u89 Z1499 89),Z5562,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2311,(R Z6656 u118 118),Z2311,Z2311⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7189 u74 74) u77 77),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z773 u77 77),Z4868,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5848,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2479 112),(R Z6808 u98 98),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3495,Z7314,Z3495,Z3495⟩⟩,⟨⟨Z1029,Z5116,Z1029,Z1029⟩,⟨(R Z1948 u37 37),(R Z6130 u98 98),(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2866,(R (R Z6928 u55 55) u119 119),Z2866,Z2866⟩,⟨Z3719,(R (R (R Z7484 u55 55) u77 77) u119 119),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3794,(R Z7552 u118 118),Z159⟩,⟨(R u21 Z1103 21),Z5185,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u48 Z2039 48),(R Z6178 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6964,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z315,Z4159,Z7820,Z315⟩,⟨(R u89 Z1342 89),Z5404,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2218,(R Z6429 u118 118),Z2218,Z2218⟩,⟨Z3141,(R Z7128 u98 98),Z3141,Z3141⟩⟩,⟨⟨Z616,Z4671,Z616,Z616⟩,⟨(R u96 Z1560 96),Z5659,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2364 48),Z6722,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3351,(R Z7220 u74 74),Z3351,Z3351⟩⟩,⟨⟨Z921,Z4981,Z921,Z921⟩,⟨(R (R Z1815 u67 67) u97 97),Z5974,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R (R Z2574 u98 98) u118 118),Z6866,(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩,⟨Z3564,(R (R Z7384 u55 55) u119 119),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z187,Z3849,Z7615,Z187⟩,⟨Z1180,Z5242,Z1180,Z1180⟩,⟨Z2083,(R Z6221 u74 74),Z2083,Z2083⟩,⟨Z2996,Z7007,Z2996,Z2996⟩⟩,⟨⟨Z378,Z4275,(R (R (R Z7845 u55 55) u118 118) u119 119),Z378⟩,⟨(R u89 Z1401 89),Z5471,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2240,(R (R Z6552 u98 98) u118 118),Z2240,Z2240⟩,⟨Z3182,(R Z7153 u118 118),Z3182,Z3182⟩⟩,⟨⟨Z677,Z4769,Z677,Z677⟩,⟨(R u96 Z1605 96),Z5738,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2407 48),Z6746,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3412,(R Z7262 u74 74),Z3412,Z3412⟩⟩,⟨⟨Z971,Z5061,Z971,Z971⟩,⟨Z1844,Z6030,Z1844,Z1844⟩,⟨Z2670,(R Z6891 u98 98),Z2670,Z2670⟩,⟨Z3637,(R (R Z7444 u77 77) u98 98),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z247,Z3875,(R Z7748 u98 98),Z247⟩,⟨(R u32 Z1221 32),Z5280,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2138,(R Z6294 u77 77),Z2138,Z2138⟩,⟨Z3042,Z7035,Z3042,Z3042⟩⟩,⟨⟨Z478,Z4379,Z478,Z478⟩,⟨(R u96 Z1446 96),Z5511,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2275 112),(R (R Z6588 u55 55) u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3258 u119 119),(R (R Z7169 u55 55) u119 119),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z738,Z4828,Z738,Z738⟩,⟨(R u96 Z1649 96),Z5775,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2462 48),Z6772,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3451,(R Z7291 u74 74),Z3451,Z3451⟩⟩,⟨⟨Z1005,Z5088,Z1005,Z1005⟩,⟨(R u101 Z1906 101),(R (R Z6088 u55 55) u119 119),(R u101 Z1906 101),(R u101 Z1906 101)⟩,⟨Z2736,(R (R Z6912 u74 74) u118 118),Z2736,Z2736⟩,⟨Z3680,(R (R Z7469 u77 77) u118 118),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z290,Z4011,(R Z7768 u98 98),Z290⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5353,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R Z2185 u74 74),(R Z6362 u98 98),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3081,Z7062,Z3081,Z3081⟩⟩,⟨⟨Z557,Z4551,Z557,Z557⟩,⟨(R u32 Z1520 32),Z5569,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2327,(R Z6680 u118 118),Z2327,Z2327⟩,⟨Z3319,(R (R Z7196 u74 74) u77 77),Z3319,Z3319⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4903,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1736 u2 2) u50 50),Z5857,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2483 112),(R Z6813 u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3501,(R Z7322 u98 98),Z3501,Z3501⟩⟩,⟨⟨Z1037,Z5128,Z1037,Z1037⟩,⟨Z1977,Z6146,Z1977,Z1977⟩,⟨(R Z2892 u118 118),(R (R Z6936 u77 77) u98 98),(R Z2892 u118 118),(R Z2892 u118 118)⟩,⟨Z3741,(R Z7496 u118 118),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3761,(R (R Z7526 u98 98) u118 118),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R u21 Z1046 21),Z5143,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u101 Z2007 101),(R (R Z6156 u55 55) u119 119),(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨(R u113 Z2930 113),(R (R (R Z6942 u55 55) u77 77) u119 119),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z295,Z4039,(R (R Z7783 u55 55) u119 119),Z295⟩,⟨Z1307,Z5370,Z1307,Z1307⟩,⟨Z2191,Z6380,Z2191,Z2191⟩,⟨Z3103,(R Z7069 u77 77),Z3103,Z3103⟩⟩,⟨⟨(R Z564 u67 67),Z4583,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1532 32),Z5581,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u101 Z2338 101),(R (R Z6696 u55 55) u119 119),(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨Z3324,(R (R Z7201 u74 74) u77 77),Z3324,Z3324⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4921,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1787 u3 3),Z5871,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R Z6844 u55 55) u98 98) u119 119),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,⟨Z3512,(R (R Z7357 u98 98) u118 118),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3823,(R Z7588 u98 98),(R (R Z164 u2 2) u3 3)⟩,⟨Z1138,Z5198,Z1138,Z1138⟩,⟨(R u48 Z2050 48),(R (R Z6196 u74 74) u98 98),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2984,(R Z6992 u98 98),Z2984,Z2984⟩⟩,⟨⟨Z334,Z4195,(R (R Z7827 u55 55) u119 119),Z334⟩,⟨Z1378,Z5422,Z1378,Z1378⟩,⟨Z2226,Z6446,Z2226,Z2226⟩,⟨Z3154,(R Z7134 u98 98),Z3154,Z3154⟩⟩,⟨⟨Z626,Z4719,Z626,Z626⟩,⟨(R u32 Z1576 32),Z5692,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2385 112),Z6729,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3375,(R Z7225 u74 74),Z3375,Z3375⟩⟩,⟨⟨(R Z931 u81 81),Z5014,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1821,Z5994,Z1821,Z1821⟩,⟨(R u113 Z2616 113),(R (R (R Z6874 u55 55) u118 118) u119 119),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3613,(R (R Z7393 u55 55) u119 119),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3858,(R Z7624 u118 118),(R Z192 u67 67)⟩,⟨(R (R Z1198 u85 85) u119 119),Z5259,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R (R Z2109 u9 9) u57 57),Z6238,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3006,Z7019,Z3006,Z3006⟩⟩,⟨⟨Z385,Z4311,Z385,Z385⟩,⟨(R u32 Z1418 32),Z5492,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2248 48),(R Z6560 u98 98),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3205 u118 118),(R Z7158 u118 118),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z695,Z4779,Z695,Z695⟩,⟨(R u32 Z1628 32),Z5745,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2429 112),(R (R Z6754 u74 74) u98 98),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3427,(R Z7275 u74 74),Z3427,Z3427⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5066,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1854,Z6046,Z1854,Z1854⟩,⟨Z2675,(R (R Z6897 u55 55) u119 119),Z2675,Z2675⟩,⟨Z3647,(R (R Z7450 u77 77) u98 98),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3881,(R Z7753 u98 98),(R Z268 u2 2)⟩,⟨(R u96 Z1238 96),Z5304,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2153,(R Z6315 u77 77),Z2153,Z2153⟩,⟨Z3047,(R Z7046 u74 74),Z3047,Z3047⟩⟩,⟨⟨Z512,Z4399,Z512,Z512⟩,⟨(R u96 Z1457 96),Z5540,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2286 112),Z6630,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3264,(R Z7181 u74 74),Z3264,Z3264⟩⟩,⟨⟨Z745,Z4860,Z745,Z745⟩,⟨(R u96 Z1654 96),Z5801,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2472 112),(R Z6786 u77 77),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3462,(R Z7301 u77 77),Z3462,Z3462⟩⟩,⟨⟨Z1018,Z5100,Z1018,Z1018⟩,⟨(R u101 (R Z1920 u97 97) 101),(R Z6102 u74 74),(R u101 (R Z1920 u97 97) 101),(R u101 (R Z1920 u97 97) 101)⟩,⟨Z2749,(R Z6917 u77 77),Z2749,Z2749⟩,⟨Z3701,(R (R Z7474 u77 77) u118 118),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z3765,Z7532,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R u21 (R Z1064 u17 17) 21),Z5147,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨(R u101 Z2018 101),(R Z6170 u74 74),(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨(R u113 (R u89 Z2937 89) 113),(R Z6949 u98 98),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z299,Z4067,(R Z7790 u118 118),Z299⟩,⟨(R Z1329 u25 25),Z5376,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2204,Z6392,Z2204,Z2204⟩,⟨Z3108,(R (R (R Z7078 u55 55) u77 77) u119 119),Z3108,Z3108⟩⟩,⟨⟨Z579,Z4619,Z579,Z579⟩,⟨(R u96 Z1546 96),Z5597,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2351 48),Z6710,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3328,(R Z7208 u74 74),Z3328,Z3328⟩⟩,⟨⟨Z894,Z4938,Z894,Z894⟩,⟨Z1796,Z5951,Z1796,Z1796⟩,⟨(R u113 Z2511 113),Z6850,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3519,(R Z7365 u118 118),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z180,Z3829,(R (R (R Z7593 u55 55) u98 98) u119 119),Z180⟩,⟨(R (R Z1145 u85 85) u118 118),Z5217,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u112 Z2065 112),(R Z6209 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2989,(R Z6999 u98 98),Z2989,Z2989⟩⟩,⟨⟨(R Z349 u67 67),Z4219,(R Z7834 u118 118),(R Z349 u67 67)⟩,⟨(R u89 Z1388 89),Z5445,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2230,(R Z6535 u98 98),Z2230,Z2230⟩,⟨Z3158,Z7139,Z3158,Z3158⟩⟩,⟨⟨Z634,Z4745,Z634,Z634⟩,⟨(R u32 Z1582 32),Z5707,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2389 112),(R Z6733 u77 77),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3385,(R (R (R (R Z7253 u55 55) u74 74) u98 98) u119 119),Z3385,Z3385⟩⟩,⟨⟨Z936,Z5020,Z936,Z936⟩,⟨Z1828,Z6008,Z1828,Z1828⟩,⟨Z2645,(R (R Z6878 u55 55) u119 119),Z2645,Z2645⟩,⟨Z3617,(R (R Z7413 u77 77) u98 98),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3862,(R Z7734 u98 98),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u32 Z1209 32),Z5264,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2125,Z6268,Z2125,Z2125⟩,⟨(R (R Z3021 u51 51) u57 57),Z7024,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z405,Z4339,Z405,Z405⟩,⟨(R u32 Z1426 32),Z5497,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2255 48),Z6574,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3210 u118 118),Z7162,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4799,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u32 Z1642 32),Z5750,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2433 112),(R (R Z6759 u74 74) u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3436,(R (R (R (R Z7283 u55 55) u74 74) u118 118) u119 119),Z3436,Z3436⟩⟩,⟨⟨Z992,Z5070,Z992,Z992⟩,⟨(R Z1866 u98 98),Z6066,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2679,(R Z6901 u74 74),Z2679,Z2679⟩,⟨Z3653,(R Z7455 u77 77),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z283,Z3975,(R (R Z7760 u98 98) u118 118),Z283⟩,⟨(R u96 Z1245 96),Z5312,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2157,(R Z6328 u77 77),Z2157,Z2157⟩,⟨Z3051,(R Z7050 u74 74),Z3051,Z3051⟩⟩,⟨⟨Z531,Z4415,Z531,Z531⟩,⟨(R u21 Z1480 21),Z5547,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2305,(R (R Z6638 u55 55) u119 119),Z2305,Z2305⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7185 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z768,Z4865,Z768,Z768⟩,⟨(R u96 Z1658 96),Z5832,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2476 112),(R Z6791 u77 77),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3489,(R Z7306 u77 77),Z3489,Z3489⟩⟩,⟨⟨Z1023,Z5106,Z1023,Z1023⟩,⟨Z1941,Z6114,Z1941,Z1941⟩,⟨(R Z2757 u50 50),Z6925,(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3708,(R (R Z7480 u77 77) u118 118),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3773,(R Z7547 u118 118),(R (R Z87 u74 74) u98 98)⟩,⟨Z1095,Z5173,Z1095,Z1095⟩,⟨(R u48 Z2032 48),(R (R Z6174 u74 74) u77 77),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2959,Z6958,Z2959,Z2959⟩⟩,⟨⟨Z309,Z4123,Z7795,Z309⟩,⟨(R u89 Z1337 89),Z5394,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2211,Z6422,Z2211,Z2211⟩,⟨(R Z3130 u57 57),Z7088,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z600,Z4639,Z600,Z600⟩,⟨(R u96 Z1556 96),Z5649,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2361 48),(R Z6716 u77 77),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3337,(R Z7212 u74 74),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4957,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R Z1812 u97 97),(R Z5964 u74 74),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2550 113),Z6863,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3525,(R (R Z7379 u55 55) u119 119),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z184,Z3842,Z7603,Z184⟩,⟨(R u21 Z1159 21),Z5229,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u112 Z2073 112),(R (R Z6216 u74 74) u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2993,(R Z7004 u118 118),Z2993,Z2993⟩⟩,⟨⟨Z354,Z4247,Z7841,Z354⟩,⟨(R u89 Z1397 89),Z5462,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2237,(R Z6548 u98 98),Z2237,Z2237⟩,⟨Z3175,Z7143,Z3175,Z3175⟩⟩,⟨⟨(R Z644 u9 9),Z4758,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1602 96),Z5722,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2404 48),Z6742,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3395,(R Z7259 u74 74),Z3395,Z3395⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5056,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1839,Z6018,Z1839,Z1839⟩,⟨(R (R Z2652 u50 50) u51 51),Z6885,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3632,(R (R (R Z7419 u55 55) u77 77) u119 119),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3868,(R Z7738 u98 98),(R u65 Z221 65)⟩,⟨(R u32 Z1216 32),Z5269,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2134 u97 97),(R (R Z6278 u55 55) u119 119),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3032,(R (R Z7031 u55 55) u119 119),Z3032,Z3032⟩⟩,⟨⟨Z471,Z4367,Z471,Z471⟩,⟨(R u96 Z1440 96),Z5505,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2269 112),(R Z6582 u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3234,(R Z7166 u118 118),Z3234,Z3234⟩⟩,⟨⟨Z735,Z4816,Z735,Z735⟩,⟨(R u96 Z1646 96),Z5764,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2437 112),(R Z6763 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3445,(R (R (R Z7287 u55 55) u74 74) u119 119),Z3445,Z3445⟩⟩,⟨⟨Z1001,Z5077,Z1001,Z1001⟩,⟨(R u101 Z1900 101),Z6080,(R u101 Z1900 101),(R u101 Z1900 101)⟩,⟨(R u49 (R u21 Z2688 21) 49),(R Z6908 u74 74),(R u49 (R u21 Z2688 21) 49),(R u49 (R u21 Z2688 21) 49)⟩,⟨Z3672,(R Z7459 u77 77),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z287,Z3995,(R (R (R Z7764 u55 55) u98 98) u119 119),Z287⟩,⟨(R u89 Z1284 89),Z5336,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨Z2168,(R Z6338 u77 77),Z2168,Z2168⟩,⟨Z3077,(R Z7058 u98 98),Z3077,Z3077⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4535,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u89 Z1505 89),Z5563,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2314,(R (R Z6660 u55 55) u119 119),Z2314,Z2314⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7192 u74 74) u77 77) u98 98),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z774 u77 77),Z4875,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1723,Z5849,Z1723,Z1723⟩,⟨(R u112 Z2480 112),Z6809,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3496,(R Z7315 u118 118),Z3496,Z3496⟩⟩,⟨⟨Z1030,Z5117,Z1030,Z1030⟩,⟨(R u101 Z1954 101),(R Z6132 u98 98),(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨(R (R Z2887 u118 118) u119 119),Z6929,(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩,⟨Z3721,(R (R (R Z7485 u55 55) u77 77) u119 119),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3799,(R (R (R Z7557 u55 55) u118 118) u119 119),Z160⟩,⟨(R u21 Z1105 21),Z5186,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u48 Z2041 48),(R Z6180 u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2968 u50 50) u57 57),Z6965,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z320,Z4167,Z7821,Z320⟩,⟨Z1348,Z5405,Z1348,Z1348⟩,⟨Z2219,(R Z6430 u118 118),Z2219,Z2219⟩,⟨Z3146,(R Z7130 u98 98),Z3146,Z3146⟩⟩,⟨⟨(R Z617 u74 74),Z4695,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1561 96),Z5671,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2375 112),Z6724,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3352,(R Z7221 u74 74),Z3352,Z3352⟩⟩,⟨⟨Z922,Z4992,Z922,Z922⟩,⟨(R (R Z1817 u67 67) u97 97),Z5977,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u113 Z2603 113),Z6867,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3566,Z7385,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3852,Z7616,(R Z188 u67 67)⟩,⟨Z1191,Z5247,Z1191,Z1191⟩,⟨(R Z2104 u57 57),(R Z6223 u74 74),(R Z2104 u57 57),(R Z2104 u57 57)⟩,⟨Z2997,Z7008,Z2997,Z2997⟩⟩,⟨⟨Z379,Z4295,(R Z7847 u118 118),Z379⟩,⟨(R u89 Z1402 89),Z5475,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2241,(R (R (R Z6553 u55 55) u98 98) u119 119),Z2241,Z2241⟩,⟨Z3184,(R (R Z7154 u55 55) u119 119),Z3184,Z3184⟩⟩,⟨⟨Z678,Z4773,Z678,Z678⟩,⟨(R u96 Z1606 96),Z5739,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2408 48),Z6747,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3417,(R Z7264 u74 74),Z3417,Z3417⟩⟩,⟨⟨Z980,Z5062,Z980,Z980⟩,⟨Z1850,(R Z6034 u74 74),Z1850,Z1850⟩,⟨Z2671,Z6892,Z2671,Z2671⟩,⟨Z3639,(R (R Z7446 u77 77) u98 98),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z261,Z3877,(R (R Z7749 u98 98) u118 118),Z261⟩,⟨(R u96 Z1229 96),Z5292,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2141,(R Z6298 u77 77),Z2141,Z2141⟩,⟨Z3043,(R Z7037 u74 74),Z3043,Z3043⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4383,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1450 96),Z5526,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2279 112),Z6590,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3259 u119 119),Z7172,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z739,Z4839,Z739,Z739⟩,⟨(R u96 Z1650 96),Z5776,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2465 48),Z6773,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3452,(R Z7292 u74 74),Z3452,Z3452⟩⟩,⟨⟨Z1014,Z5091,Z1014,Z1014⟩,⟨(R u101 Z1911 101),Z6090,(R u101 Z1911 101),(R u101 Z1911 101)⟩,⟨Z2742,(R (R (R Z6913 u55 55) u74 74) u119 119),Z2742,Z2742⟩,⟨Z3684,(R (R (R Z7470 u55 55) u77 77) u119 119),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z291,Z4019,(R Z7777 u118 118),Z291⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5362,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R (R Z2186 u74 74) u98 98),Z6366,(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨Z3082,(R Z7063 u118 118),Z3082,Z3082⟩⟩,⟨⟨(R Z559 u67 67),Z4559,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1521 32),Z5573,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u101 Z2329 101),(R Z6682 u118 118),(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3320,(R (R (R Z7197 u74 74) u77 77) u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4904,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1737 u2 2) u50 50),Z5859,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2484 112),Z6816,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3503,(R (R Z7328 u55 55) u119 119),Z3503,Z3503⟩⟩,⟨⟨Z1040,Z5133,Z1040,Z1040⟩,⟨Z1995,Z6148,Z1995,Z1995⟩,⟨(R u113 Z2921 113),(R Z6937 u77 77),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3756,(R (R Z7497 u55 55) u119 119),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3762,(R (R (R Z7527 u55 55) u98 98) u119 119),(R u65 Z20 65)⟩,⟨(R u21 Z1052 21),Z5144,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨Z2010,Z6158,Z2010,Z2010⟩,⟨(R u113 Z2933 113),(R Z6943 u77 77),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z296,Z4043,(R (R (R Z7787 u55 55) u118 118) u119 119),Z296⟩,⟨Z1322,Z5372,Z1322,Z1322⟩,⟨Z2193,(R Z6384 u118 118),Z2193,Z2193⟩,⟨Z3104,(R (R Z7072 u77 77) u98 98),Z3104,Z3104⟩⟩,⟨⟨Z565,Z4587,Z565,Z565⟩,⟨(R u32 Z1533 32),Z5583,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2344 u77 77),(R (R Z6698 u55 55) u119 119),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3325,(R Z7202 u74 74),Z3325,Z3325⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4926,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5872,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u113 Z2506 113),(R Z6846 u98 98),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3514,(R (R (R Z7358 u55 55) u98 98) u119 119),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3826,(R Z7590 u98 98),(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1142 u85 85),Z5203,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u112 Z2058 112),(R Z6198 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2985,(R Z6994 u98 98),Z2985,Z2985⟩⟩,⟨⟨Z336,Z4199,(R (R Z7828 u55 55) u119 119),Z336⟩,⟨Z1380,Z5423,Z1380,Z1380⟩,⟨Z2227,Z6448,Z2227,Z2227⟩,⟨Z3155,(R Z7135 u98 98),Z3155,Z3155⟩⟩,⟨⟨Z627,Z4731,Z627,Z627⟩,⟨(R u32 Z1578 32),Z5697,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2386 112),Z6730,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3378,(R (R Z7248 u74 74) u98 98),Z3378,Z3378⟩⟩,⟨⟨(R Z932 u81 81),Z5015,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1822,Z5996,Z1822,Z1822⟩,⟨(R u113 Z2617 113),(R Z6875 u118 118),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3614,(R (R Z7394 u55 55) u119 119),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z194,Z3859,(R (R Z7628 u55 55) u119 119),Z194⟩,⟨(R Z1199 u119 119),Z5261,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2110,Z6240,Z2110,Z2110⟩,⟨Z3009,Z7020,Z3009,Z3009⟩⟩,⟨⟨Z386,Z4315,Z386,Z386⟩,⟨(R u32 Z1419 32),Z5493,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2249 48),(R Z6562 u98 98),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3206 u118 118),(R (R Z7159 u55 55) u119 119),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z697,Z4784,Z697,Z697⟩,⟨(R u32 Z1629 32),Z5746,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2430 112),(R Z6755 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3428,(R (R Z7278 u74 74) u118 118),Z3428,Z3428⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5067,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1863,Z6048,Z1863,Z1863⟩,⟨Z2676,Z6898,Z2676,Z2676⟩,⟨Z3649,(R (R Z7451 u77 77) u98 98),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3882,(R (R Z7754 u98 98) u118 118),(R Z270 u2 2)⟩,⟨(R u96 Z1241 96),Z5305,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2154,(R Z6322 u77 77),Z2154,Z2154⟩,⟨Z3048,(R Z7047 u74 74),Z3048,Z3048⟩⟩,⟨⟨Z518,Z4403,Z518,Z518⟩,⟨(R u96 Z1458 96),Z5541,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2287 112),Z6632,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7182 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z748,Z4861,Z748,Z748⟩,⟨(R u96 Z1655 96),Z5813,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2473 112),(R Z6787 u77 77),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3465,(R (R Z7302 u77 77) u118 118),Z3465,Z3465⟩⟩,⟨⟨Z1019,Z5101,Z1019,Z1019⟩,⟨(R u101 (R Z1922 u97 97) 101),(R Z6104 u74 74),(R u101 (R Z1922 u97 97) 101),(R u101 (R Z1922 u97 97) 101)⟩,⟨Z2750,Z6918,Z2750,Z2750⟩,⟨Z3703,(R (R (R Z7475 u55 55) u77 77) u119 119),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3767,(R Z7534 u118 118),(R u65 Z62 65)⟩,⟨(R u21 (R Z1065 u17 17) 21),Z5152,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨Z2021,(R Z6171 u74 74),Z2021,Z2021⟩,⟨(R u113 (R u89 Z2939 89) 113),Z6950,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z300,Z4079,(R (R Z7791 u55 55) u119 119),Z300⟩,⟨(R Z1330 u25 25),Z5381,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2205,Z6394,Z2205,Z2205⟩,⟨Z3109,(R Z7079 u77 77),Z3109,Z3109⟩⟩,⟨⟨Z588,Z4627,Z588,Z588⟩,⟨(R u96 Z1547 96),Z5603,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2352 48),Z6712,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3331,(R Z7209 u74 74),Z3331,Z3331⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4942,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1797,Z5954,Z1797,Z1797⟩,⟨(R u113 Z2512 113),(R Z6851 u118 118),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3521,(R (R Z7366 u55 55) u119 119),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z181,Z3830,(R Z7595 u98 98),Z181⟩,⟨(R (R Z1146 u85 85) u118 118),Z5224,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u112 Z2067 112),(R Z6210 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2990,(R Z7000 u98 98),Z2990,Z2990⟩⟩,⟨⟨(R Z351 u67 67),Z4223,(R (R Z7837 u55 55) u119 119),(R Z351 u67 67)⟩,⟨(R u89 Z1389 89),Z5453,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2231,(R Z6542 u98 98),Z2231,Z2231⟩,⟨Z3163,(R Z7140 u118 118),Z3163,Z3163⟩⟩,⟨⟨(R Z639 u9 9),Z4751,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1599 96),Z5712,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2390 112),(R Z6738 u98 98),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3392,(R (R Z7254 u74 74) u98 98),Z3392,Z3392⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5028,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1831,(R Z6012 u118 118),Z1831,Z1831⟩,⟨Z2646,(R (R Z6879 u55 55) u119 119),Z2646,Z2646⟩,⟨Z3618,(R Z7414 u77 77),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3863,(R Z7735 u98 98),(R u1 Z205 1)⟩,⟨(R u32 Z1210 32),Z5265,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2130 u97 97),Z6270,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7026,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z4351,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u32 Z1430 32),Z5501,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2259 48),Z6576,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3211,(R (R (R Z7163 u55 55) u118 118) u119 119),Z3211,Z3211⟩⟩,⟨⟨(R Z721 u77 77),Z4802,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1643 96),Z5751,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2434 112),(R (R (R Z6760 u55 55) u74 74) u119 119),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3437,(R (R Z7284 u74 74) u118 118),Z3437,Z3437⟩⟩,⟨⟨Z993,Z5071,Z993,Z993⟩,⟨Z1869,Z6074,Z1869,Z1869⟩,⟨Z2680,(R (R Z6902 u74 74) u77 77),Z2680,Z2680⟩,⟨Z3656,(R (R Z7456 u77 77) u118 118),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z284,Z3979,(R (R Z7761 u98 98) u118 118),Z284⟩,⟨(R u96 Z1247 96),Z5330,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2159,(R (R Z6332 u77 77) u118 118),Z2159,Z2159⟩,⟨Z3052,(R Z7051 u74 74),Z3052,Z3052⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4419,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u21 Z1486 21),Z5548,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2307,(R (R Z6640 u55 55) u119 119),Z2307,Z2307⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7186 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z771 u77 77),Z4866,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5837,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2477 112),(R Z6796 u98 98),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3491,(R Z7310 u98 98),Z3491,Z3491⟩⟩,⟨⟨Z1025,Z5107,Z1025,Z1025⟩,⟨Z1943,Z6116,Z1943,Z1943⟩,⟨(R Z2759 u50 50),Z6926,(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3715,(R (R Z7481 u77 77) u118 118),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3774,(R (R Z7548 u55 55) u119 119),Z141⟩,⟨(R u21 Z1101 21),Z5183,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u48 Z2035 48),(R (R Z6175 u74 74) u77 77),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2962,(R Z6961 u98 98),Z2962,Z2962⟩⟩,⟨⟨Z310,Z4131,(R Z7818 u118 118),Z310⟩,⟨(R u89 Z1338 89),Z5397,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2212,Z6426,Z2212,Z2212⟩,⟨Z3133,(R Z7090 u118 118),Z3133,Z3133⟩⟩,⟨⟨(R Z612 u74 74),Z4643,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1558 96),Z5652,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2362 48),Z6718,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3339,(R (R Z7217 u74 74) u98 98),Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4960,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5966,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u113 Z2552 113),(R Z6864 u118 118),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3528,Z7380,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z185,Z3847,Z7612,Z185⟩,⟨(R u21 Z1160 21),Z5236,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u112 Z2074 112),(R (R (R Z6218 u55 55) u74 74) u119 119),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2994,(R (R Z7005 u55 55) u119 119),Z2994,Z2994⟩⟩,⟨⟨Z360,Z4251,(R (R (R Z7843 u55 55) u118 118) u119 119),Z360⟩,⟨(R u89 Z1399 89),Z5467,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2238,(R (R Z6549 u98 98) u118 118),Z2238,Z2238⟩,⟨Z3180,Z7144,Z3180,Z3180⟩⟩,⟨⟨Z671,Z4760,Z671,Z671⟩,⟨(R u96 Z1603 96),Z5727,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2405 48),(R (R Z6744 u55 55) u119 119),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3397,(R (R Z7260 u74 74) u118 118),Z3397,Z3397⟩⟩,⟨⟨Z967,Z5058,Z967,Z967⟩,⟨Z1841,Z6020,Z1841,Z1841⟩,⟨Z2664,(R Z6886 u77 77),Z2664,Z2664⟩,⟨Z3633,(R Z7420 u77 77),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3869,(R Z7739 u98 98),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u32 Z1218 32),Z5272,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2135 u97 97),(R (R Z6280 u55 55) u119 119),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3035,(R (R Z7032 u55 55) u119 119),Z3035,Z3035⟩⟩,⟨⟨Z472,Z4371,Z472,Z472⟩,⟨(R u96 Z1444 96),Z5506,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2273 112),(R Z6584 u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3235 u55 55),(R (R Z7167 u55 55) u119 119),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z736,Z4817,Z736,Z736⟩,⟨(R u96 Z1647 96),Z5765,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2457 48),(R Z6764 u77 77),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3446,(R (R (R Z7288 u55 55) u74 74) u119 119),Z3446,Z3446⟩⟩,⟨⟨Z1002,Z5078,Z1002,Z1002⟩,⟨(R u101 Z1901 101),(R Z6084 u118 118),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u49 (R u21 Z2699 21) 49),(R Z6910 u74 74),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,⟨Z3675,(R Z7460 u77 77),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z288,Z3999,(R (R (R Z7765 u55 55) u98 98) u119 119),Z288⟩,⟨(R u89 Z1286 89),Z5337,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R Z2183 u98 98),(R Z6346 u77 77),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3078,Z7059,Z3078,Z3078⟩⟩,⟨⟨Z545,Z4539,Z545,Z545⟩,⟨(R (R Z1516 u77 77) u85 85),Z5564,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R Z2319 u37 37),Z6664,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3317,(R (R Z7193 u74 74) u77 77),Z3317,Z3317⟩⟩,⟨⟨Z775,Z4883,Z775,Z775⟩,⟨(R Z1734 u2 2),Z5850,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u112 Z2481 112),Z6811,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3498,(R (R Z7316 u55 55) u119 119),Z3498,Z3498⟩⟩,⟨⟨Z1031,Z5122,Z1031,Z1031⟩,⟨(R u101 Z1959 101),Z6134,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨(R (R Z2888 u118 118) u119 119),Z6930,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩,⟨Z3724,(R Z7491 u98 98),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3810,(R Z7558 u118 118),Z161⟩,⟨Z1114,Z5189,Z1114,Z1114⟩,⟨(R u48 Z2044 48),(R Z6182 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6966 u118 118),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z322 u3 3),Z4171,(R (R (R Z7823 u55 55) u118 118) u119 119),(R Z322 u3 3)⟩,⟨Z1351,Z5414,Z1351,Z1351⟩,⟨Z2223,(R Z6431 u118 118),Z2223,Z2223⟩,⟨Z3147,(R Z7131 u98 98),Z3147,Z3147⟩⟩,⟨⟨Z620,Z4707,Z620,Z620⟩,⟨(R u32 Z1573 32),Z5679,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2376 112),Z6725,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3357,(R (R Z7222 u74 74) u118 118),Z3357,Z3357⟩⟩,⟨⟨Z923,Z5001,Z923,Z923⟩,⟨Z1818,Z5978,Z1818,Z1818⟩,⟨(R u113 Z2604 113),(R Z6869 u118 118),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3572,(R (R (R Z7388 u55 55) u118 118) u119 119),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3854,(R Z7618 u118 118),(R Z189 u67 67)⟩,⟨(R Z1195 u85 85),Z5253,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2105 u9 9),(R Z6224 u74 74),(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2998,Z7016,Z2998,Z2998⟩⟩,⟨⟨Z380,Z4299,(R (R Z7850 u55 55) u119 119),Z380⟩,⟨Z1404,Z5477,Z1404,Z1404⟩,⟨Z2242,(R (R (R Z6554 u55 55) u98 98) u119 119),Z2242,Z2242⟩,⟨Z3190,Z7155,Z3190,Z3190⟩⟩,⟨⟨Z679,Z4774,Z679,Z679⟩,⟨(R u96 Z1607 96),Z5740,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2409 48),(R (R Z6749 u74 74) u77 77),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3418,(R Z7272 u74 74),Z3418,Z3418⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5063,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1851,(R Z6036 u74 74),Z1851,Z1851⟩,⟨Z2672,Z6894,Z2672,Z2672⟩,⟨Z3641,(R (R Z7447 u77 77) u98 98),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z262,Z3878,(R (R (R Z7750 u55 55) u98 98) u119 119),Z262⟩,⟨(R u96 Z1232 96),Z5293,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2144,(R (R Z6310 u77 77) u98 98),Z2144,Z2144⟩,⟨Z3044,(R (R Z7038 u74 74) u77 77),Z3044,Z3044⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4387,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1451 96),Z5529,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2280 112),Z6596,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3260,(R (R Z7173 u74 74) u77 77),Z3260,Z3260⟩⟩,⟨⟨Z740,Z4848,Z740,Z740⟩,⟨(R u96 Z1651 96),Z5785,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2466 48),(R Z6780 u77 77),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3454,(R (R Z7297 u77 77) u98 98),Z3454,Z3454⟩⟩,⟨⟨Z1015,Z5095,Z1015,Z1015⟩,⟨(R u101 Z1912 101),Z6092,(R u101 Z1912 101),(R u101 Z1912 101)⟩,⟨Z2743,(R Z6914 u74 74),Z2743,Z2743⟩,⟨Z3688,(R Z7471 u77 77),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z292,Z4027,(R (R Z7778 u55 55) u119 119),Z292⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5363,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨(R (R Z2187 u74 74) u98 98),Z6368,(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨Z3086,(R (R Z7064 u55 55) u119 119),Z3086,Z3086⟩⟩,⟨⟨(R Z560 u67 67),Z4571,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1522 32),Z5574,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u101 Z2332 101),(R Z6686 u118 118),(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨Z3321,(R (R (R (R Z7198 u55 55) u74 74) u77 77) u119 119),Z3321,Z3321⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4910,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1765,Z5862,Z1765,Z1765⟩,⟨(R u112 Z2485 112),(R Z6839 u98 98),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3505,(R Z7353 u98 98),Z3505,Z3505⟩⟩,⟨⟨Z1041,Z5137,Z1041,Z1041⟩,⟨(R (R Z1998 u37 37) u55 55),(R (R Z6153 u55 55) u119 119),(R (R Z1998 u37 37) u55 55),(R (R Z1998 u37 37) u55 55)⟩,⟨(R u113 Z2924 113),(R Z6939 u77 77),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3758,(R Z7522 u98 98),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R Z7528 u98 98),(R u65 Z21 65)⟩,⟨(R u21 Z1058 21),Z5145,(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨(R u101 Z2014 101),Z6160,(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨(R u113 (R u89 Z2934 89) 113),(R Z6944 u77 77),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z297,Z4047,(R Z7788 u118 118),Z297⟩,⟨Z1323,Z5374,Z1323,Z1323⟩,⟨Z2200,(R (R Z6386 u55 55) u119 119),Z2200,Z2200⟩,⟨Z3105,(R Z7073 u77 77),Z3105,Z3105⟩⟩,⟨⟨Z567,Z4607,Z567,Z567⟩,⟨(R u32 Z1534 32),Z5585,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2349 48),(R (R Z6700 u55 55) u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3326,(R (R Z7205 u74 74) u98 98),Z3326,Z3326⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4927,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5874,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u113 Z2507 113),(R Z6847 u98 98),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3515,(R Z7359 u98 98),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z178,Z3827,(R Z7591 u98 98),Z178⟩,⟨(R (R Z1143 u85 85) u118 118),Z5211,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u112 Z2061 112),(R Z6206 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2987,(R (R (R Z6997 u55 55) u98 98) u119 119),Z2987,Z2987⟩⟩,⟨⟨(R Z347 u67 67),Z4211,(R (R Z7829 u55 55) u119 119),(R Z347 u67 67)⟩,⟨(R Z1381 u25 25),Z5424,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2228,(R Z6533 u98 98),Z2228,Z2228⟩,⟨Z3156,(R Z7136 u98 98),Z3156,Z3156⟩⟩,⟨⟨Z628,Z4734,Z628,Z628⟩,⟨(R u32 Z1579 32),Z5704,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2387 112),(R Z6731 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3380,(R (R Z7250 u74 74) u98 98),Z3380,Z3380⟩⟩,⟨⟨(R Z933 u81 81),Z5016,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1824,Z6002,Z1824,Z1824⟩,⟨(R Z2626 u119 119),(R Z6876 u118 118),(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3615,(R Z7404 u77 77),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3860,(R (R Z7629 u55 55) u119 119),(R u1 Z195 1)⟩,⟨(R (R Z1200 u85 85) u119 119),Z5262,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2113,Z6242,Z2113,Z2113⟩,⟨Z3018,(R Z7022 u118 118),Z3018,Z3018⟩⟩,⟨⟨Z403,Z4331,Z403,Z403⟩,⟨(R u32 Z1424 32),Z5495,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2253 48),(R Z6564 u98 98),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3207,Z7160,Z3207,Z3207⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z4785,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u32 Z1630 32),Z5747,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2431 112),(R Z6757 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3433,(R (R (R Z7279 u55 55) u74 74) u119 119),Z3433,Z3433⟩⟩,⟨⟨Z989,Z5068,Z989,Z989⟩,⟨Z1864,Z6050,Z1864,Z1864⟩,⟨Z2677,Z6899,Z2677,Z2677⟩,⟨Z3651,(R (R Z7452 u77 77) u98 98),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3885,(R (R (R Z7755 u55 55) u98 98) u119 119),(R Z272 u2 2)⟩,⟨(R u96 Z1242 96),Z5306,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2155,(R Z6324 u77 77),Z2155,Z2155⟩,⟨Z3049,(R (R Z7048 u74 74) u118 118),Z3049,Z3049⟩⟩,⟨⟨Z519,Z4407,Z519,Z519⟩,⟨Z1466,Z5543,Z1466,Z1466⟩,⟨Z2295,(R Z6634 u118 118),Z2295,Z2295⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7183 u74 74) u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z749,Z4862,Z749,Z749⟩,⟨(R u96 Z1656 96),Z5815,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2474 112),(R (R Z6788 u77 77) u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3467,(R (R (R Z7303 u55 55) u77 77) u119 119),Z3467,Z3467⟩⟩,⟨⟨Z1021,Z5104,Z1021,Z1021⟩,⟨(R u101 (R Z1923 u97 97) 101),Z6106,(R u101 (R Z1923 u97 97) 101),(R u101 (R Z1923 u97 97) 101)⟩,⟨Z2754,(R Z6922 u98 98),Z2754,Z2754⟩,⟨Z3704,(R Z7477 u77 77),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3769,(R (R Z7535 u55 55) u119 119),(R u65 Z64 65)⟩,⟨(R u21 (R Z1067 u17 17) 21),Z5160,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨(R Z2028 u119 119),(R Z6172 u74 74),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2946,Z6952,Z2946,Z2946⟩⟩,⟨⟨Z302,Z4083,(R (R Z7792 u55 55) u119 119),Z302⟩,⟨Z1333,Z5389,Z1333,Z1333⟩,⟨Z2207,(R Z6410 u98 98),Z2207,Z2207⟩,⟨Z3115,(R Z7080 u77 77),Z3115,Z3115⟩⟩,⟨⟨Z590,Z4631,Z590,Z590⟩,⟨(R u96 Z1548 96),Z5610,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2359 48),Z6713,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3333,(R (R Z7210 u74 74) u118 118),Z3333,Z3333⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4952,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1799,Z5958,Z1799,Z1799⟩,⟨(R u113 Z2515 113),(R (R Z6852 u55 55) u119 119),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3522,Z7377,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z182,Z3831,Z7598,Z182⟩,⟨(R Z1147 u118 118),Z5225,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u112 Z2070 112),(R Z6211 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2991,Z7002,Z2991,Z2991⟩⟩,⟨⟨(R Z352 u67 67),Z4231,(R (R Z7838 u55 55) u119 119),(R Z352 u67 67)⟩,⟨(R u89 Z1390 89),Z5455,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2235,(R Z6544 u98 98),Z2235,Z2235⟩,⟨Z3166,(R (R Z7141 u55 55) u119 119),Z3166,Z3166⟩⟩,⟨⟨(R Z640 u9 9),Z4754,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1600 96),Z5715,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2402 48),Z6739,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3393,(R (R Z7255 u74 74) u98 98),Z3393,Z3393⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5036,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1833,(R (R Z6014 u55 55) u119 119),Z1833,Z1833⟩,⟨Z2647,(R (R Z6880 u55 55) u119 119),Z2647,Z2647⟩,⟨Z3619,(R Z7416 u77 77),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3864,(R (R Z7736 u98 98) u118 118),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u32 Z1212 32),Z5266,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2131 u97 97),Z6272,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R (R Z7027 u55 55) u118 118) u119 119),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u65 Z447 65),Z4355,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1431 32),Z5502,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2260 48),Z6578,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3223,(R Z7164 u118 118),Z3223,Z3223⟩⟩,⟨⟨(R Z723 u74 74),Z4805,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1644 96),Z5752,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2435 112),(R Z6761 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3439,(R (R Z7285 u74 74) u118 118),Z3439,Z3439⟩⟩,⟨⟨Z998,Z5072,Z998,Z998⟩,⟨(R Z1870 u98 98),Z6076,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2681,(R Z6904 u74 74),Z2681,Z2681⟩,⟨Z3658,(R (R (R Z7457 u55 55) u77 77) u119 119),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z285,Z3983,(R (R Z7762 u98 98) u118 118),Z285⟩,⟨(R u89 Z1281 89),Z5333,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2162,(R (R (R Z6334 u55 55) u77 77) u119 119),Z2162,Z2162⟩,⟨Z3054,(R Z7052 u74 74),Z3054,Z3054⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4511,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R Z1489 u25 25),Z5560,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2308,Z6648,Z2308,Z2308⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7187 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z772 u77 77),Z4867,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5840,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2478 112),Z6799,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3493,Z7313,Z3493,Z3493⟩⟩,⟨⟨Z1028,Z5108,Z1028,Z1028⟩,⟨(R Z1945 u37 37),Z6118,(R Z1945 u37 37),(R Z1945 u37 37)⟩,⟨(R Z2865 u55 55),(R Z6927 u118 118),(R Z2865 u55 55),(R Z2865 u55 55)⟩,⟨Z3716,(R (R (R Z7483 u55 55) u77 77) u119 119),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3793,Z7549,Z158⟩,⟨(R u21 Z1102 21),Z5184,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u48 Z2038 48),(R (R Z6176 u74 74) u77 77),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2965,Z6962,Z2965,Z2965⟩⟩,⟨⟨Z314,Z4135,(R (R Z7819 u55 55) u119 119),Z314⟩,⟨(R u89 Z1340 89),Z5401,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2217,Z6428,Z2217,Z2217⟩,⟨Z3135,(R (R Z7091 u55 55) u119 119),Z3135,Z3135⟩⟩,⟨⟨(R Z614 u74 74),Z4647,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1559 96),Z5658,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2363 48),(R Z6721 u98 98),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3341,(R Z7218 u74 74),Z3341,Z3341⟩⟩,⟨⟨Z920,Z4969,Z920,Z920⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z5970 u77 77),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u113 Z2557 113),(R (R Z6865 u55 55) u119 119),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3536,(R Z7383 u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z186,Z3848,(R Z7613 u118 118),Z186⟩,⟨(R Z1173 u55 55),Z5237,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u112 Z2076 112),(R (R (R Z6220 u55 55) u74 74) u119 119),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2995,Z7006,Z2995,Z2995⟩⟩,⟨⟨Z377,Z4255,(R (R (R Z7844 u55 55) u118 118) u119 119),Z377⟩,⟨(R u89 Z1400 89),Z5469,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2239,(R (R Z6550 u98 98) u118 118),Z2239,Z2239⟩,⟨Z3181,Z7152,Z3181,Z3181⟩⟩,⟨⟨Z676,Z4763,Z676,Z676⟩,⟨(R u96 Z1604 96),Z5733,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2406 48),Z6745,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3399,(R (R (R Z7261 u55 55) u74 74) u119 119),Z3399,Z3399⟩⟩,⟨⟨Z969,Z5060,Z969,Z969⟩,⟨Z1843,Z6026,Z1843,Z1843⟩,⟨Z2668,Z6887,Z2668,Z2668⟩,⟨Z3635,(R Z7422 u77 77),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3874,(R Z7740 u98 98),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u32 Z1219 32),Z5277,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2136,Z6288,Z2136,Z2136⟩,⟨Z3037,(R (R Z7033 u55 55) u119 119),Z3037,Z3037⟩⟩,⟨⟨Z475,Z4375,Z475,Z475⟩,⟨(R u96 Z1445 96),Z5508,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2274 112),(R (R Z6586 u55 55) u119 119),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3236 u55 55),(R (R Z7168 u55 55) u119 119),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z737,Z4820,Z737,Z737⟩,⟨(R u96 Z1648 96),Z5772,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2461 48),Z6770,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3447,(R (R (R Z7289 u55 55) u74 74) u119 119),Z3447,Z3447⟩⟩,⟨⟨Z1004,Z5083,Z1004,Z1004⟩,⟨(R u101 Z1905 101),(R (R Z6086 u55 55) u119 119),(R u101 Z1905 101),(R u101 Z1905 101)⟩,⟨(R u113 (R u101 Z2724 101) 113),(R Z6911 u74 74),(R u113 (R u101 Z2724 101) 113),(R u113 (R u101 Z2724 101) 113)⟩,⟨Z3679,(R Z7468 u77 77),Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z289,Z4007,(R Z7767 u98 98),Z289⟩,⟨(R u89 Z1293 89),Z5342,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R (R Z2184 u74 74) u98 98),Z6350,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z3080,Z7061,Z3080,Z3080⟩⟩,⟨⟨Z548,Z4547,Z548,Z548⟩,⟨Z1519,Z5565,Z1519,Z1519⟩,⟨(R u101 Z2326 101),(R (R (R Z6676 u55 55) u118 118) u119 119),(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨Z3318,(R (R Z7195 u74 74) u77 77),Z3318,Z3318⟩⟩,⟨⟨Z777,Z4900,Z777,Z777⟩,⟨(R (R Z1735 u2 2) u50 50),Z5852,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u112 Z2482 112),Z6812,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3500,Z7317,Z3500,Z3500⟩⟩,⟨⟨Z1036,Z5127,Z1036,Z1036⟩,⟨(R (R Z1976 u98 98) u118 118),Z6142,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R (R Z2890 u118 118) u119 119),(R Z6933 u77 77),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,⟨Z3733,Z7494,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3813,(R (R Z7562 u55 55) u119 119),(R (R Z162 u2 2) u3 3)⟩,⟨Z1121,Z5192,Z1121,Z1121⟩,⟨(R u48 Z2047 48),(R Z6184 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z6967 u55 55) u119 119),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z326 u3 3),Z4179,(R Z7824 u118 118),(R Z326 u3 3)⟩,⟨(R Z1359 u74 74),Z5416,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2224,(R (R Z6434 u55 55) u119 119),Z2224,Z2224⟩,⟨Z3152,(R (R Z7132 u98 98) u118 118),Z3152,Z3152⟩⟩,⟨⟨Z621,Z4711,Z621,Z621⟩,⟨(R u32 Z1574 32),Z5686,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2377 112),(R Z6726 u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3359,(R (R (R Z7223 u55 55) u74 74) u119 119),Z3359,Z3359⟩⟩,⟨⟨Z926,Z5002,Z926,Z926⟩,⟨Z1819,Z5979,Z1819,Z1819⟩,⟨(R u113 Z2605 113),(R (R Z6870 u55 55) u119 119),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3578,(R Z7389 u118 118),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3855,(R (R Z7619 u55 55) u119 119),(R Z190 u67 67)⟩,⟨(R (R Z1196 u85 85) u119 119),Z5257,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z6228 u74 74),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2999,(R Z7017 u118 118),Z2999,Z2999⟩⟩,⟨⟨Z382,Z4303,(R (R Z7851 u55 55) u119 119),Z382⟩,⟨Z1406,Z5479,Z1406,Z1406⟩,⟨(R u48 Z2243 48),(R (R (R Z6556 u55 55) u98 98) u119 119),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3191,Z7156,Z3191,Z3191⟩⟩,⟨⟨Z680,Z4775,Z680,Z680⟩,⟨(R u96 Z1608 96),Z5743,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2411 48),(R Z6750 u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3420,(R (R Z7273 u74 74) u118 118),Z3420,Z3420⟩⟩,⟨⟨(R Z984 u81 81),Z5064,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1852,Z6038,Z1852,Z1852⟩,⟨Z2673,Z6895,Z2673,Z2673⟩,⟨Z3642,(R (R (R Z7448 u77 77) u98 98) u118 118),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z263,Z3879,(R Z7751 u98 98),Z263⟩,⟨(R u96 Z1235 96),Z5298,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2145,(R Z6313 u77 77),Z2145,Z2145⟩,⟨Z3045,(R (R Z7043 u74 74) u98 98),Z3045,Z3045⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4391,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1452 96),Z5534,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2281 112),Z6598,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3261 u119 119),(R Z7174 u74 74),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z742,Z4849,Z742,Z742⟩,⟨(R u96 Z1652 96),Z5787,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2467 48),(R (R Z6783 u77 77) u98 98),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3456,(R Z7298 u77 77),Z3456,Z3456⟩⟩,⟨⟨Z1016,Z5096,Z1016,Z1016⟩,⟨(R u101 (R Z1918 u97 97) 101),Z6094,(R u101 (R Z1918 u97 97) 101),(R u101 (R Z1918 u97 97) 101)⟩,⟨Z2744,(R Z6915 u74 74),Z2744,Z2744⟩,⟨Z3697,(R Z7472 u77 77),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z293,Z4031,Z7781,Z293⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5368,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨(R (R Z2188 u74 74) u98 98),Z6374,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3092,Z7066,Z3092,Z3092⟩⟩,⟨⟨(R Z562 u67 67),Z4575,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1523 32),Z5575,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2333,(R Z6688 u118 118),Z2333,Z2333⟩,⟨Z3322,(R (R Z7199 u74 74) u77 77),Z3322,Z3322⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4911,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1770,Z5868,Z1770,Z1770⟩,⟨(R u112 Z2487 112),(R Z6841 u98 98),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3506,(R Z7355 u98 98),Z3506,Z3506⟩⟩,⟨⟨(R u21 Z1044 21),Z5141,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z2002 u55 55),(R (R Z6154 u55 55) u119 119),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u113 Z2927 113),(R Z6940 u77 77),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3759,(R Z7524 u98 98),Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31344 ok31344)
