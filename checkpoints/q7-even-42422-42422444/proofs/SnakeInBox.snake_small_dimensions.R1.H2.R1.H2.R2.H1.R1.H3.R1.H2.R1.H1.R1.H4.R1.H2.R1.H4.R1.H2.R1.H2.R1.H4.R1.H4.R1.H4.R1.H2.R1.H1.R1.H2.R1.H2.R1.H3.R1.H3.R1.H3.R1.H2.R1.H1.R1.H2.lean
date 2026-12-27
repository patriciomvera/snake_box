import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s16003 : Store4 := (node (node (node (node (node (node (lf 17314136068) (lf 9002812823478508863496) (lf 17314136068) (lf 17314136068)) (node (lf 12416622761) (lf 945864780647383110) (lf 12416622761) (lf 12416622761)) (lf 24025546790) (lf 7379409283991684235292)) (node (node (lf 14295441541) (lf 108863597101106) (lf 14295441541) (lf 14295441541)) (lf 1613893) (lf 2072701) (lf 9372026945722454507560)) (node (node (lf 122606218076303) (lf 7748326147769501958166) (lf 122606218076303) (lf 122606218076303)) (lf 13893165199) (lf 3260709) (lf 725157614459142152)) (node (node (lf 105015105872015) (lf 747687705345048612) (lf 105015105872015) (lf 105015105872015)) (lf 14564384921) (lf 3244397) (lf 945864784204152902))) (node (node (node (lf 4764803079) (lf 82472901722126) (lf 4764803079) (lf 4764803079)) (lf 103366643826842) (lf 1639378441399271468) (lf 8043618171436002656284)) (node (node (lf 118208171548823) (lf 13288554566) (lf 118208171548823) (lf 118208171548823)) (lf 5302198343) (lf 2105473) (lf 9372080991117006307372)) (node (node (lf 1315079681179164676) (lf 801723204292198422) (lf 1315079681179164676) (lf 1315079681179164676)) (lf 1522266157846528083) (lf 3277107) (lf 13154656324)) (node (node (lf 1466419) (lf 90168141365284) (lf 1466419) (lf 1466419)) (lf 122060489244826) (lf 3506553) (lf 84671522357256))) (node (node (node (lf 110511187435657) (lf 108861718052886) (lf 110511187435657) (lf 110511187435657)) (lf 16980091037) (lf 68727329169461) (lf 8043555122140730982430)) (node (node (lf 50029859676187) (lf 6051225688587089690638) (lf 50029859676187) (lf 50029859676187)) (lf 14027399367) (lf 3318163) (lf 9372080996614564446262)) (node (node (lf 1384489) (lf 738675006250450970) (lf 1384489) (lf 1384489)) (lf 134704470319301) (lf 3293509) (lf 1098966829831716886)) (node (node (lf 12148170917) (lf 945847189400862758) (lf 12148170917) (lf 12148170917)) (lf 6376087639) (lf 3506559) (lf 9002650693891923230728))) (node (node (node (lf 96216999387275) (lf 107763145932836) (lf 96216999387275) (lf 96216999387275)) (lf 516153) (lf 17047683254) (lf 9297996769550045495326)) (node (node (lf 10478164998020239958042) (lf 9002893891570336563214) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 44535388921925) (lf 3408153) (lf 9298276018015710412876)) (node (node (lf 4094009381) (lf 891797393581326362) (lf 4094009381) (lf 4094009381)) (lf 14430134423) (lf 3424597) (lf 141298385125414)) (node (node (lf 12282388631) (lf 945853785531105330) (lf 12282388631) (lf 12282388631)) (lf 778321) (lf 5829873772398985314328) (lf 6125057697579801018376)))) (node (node (node (node (lf 2483101701) (lf 9002893888271801679880) (lf 2483101701) (lf 2483101701)) (node (lf 33539064487963) (lf 108859839316038) (lf 33539064487963) (lf 33539064487963)) (lf 16711753897) (lf 8855148809891132719132)) (node (node (lf 116558702772356) (lf 134152364916786) (lf 116558702772356) (lf 116558702772356)) (lf 1459212463857270853) (lf 114852675792889672658288700) (lf 9298059827641410191404)) (node (node (lf 1318945) (lf 7231862349700968775702) (lf 1318945) (lf 1318945)) (lf 7583965261) (lf 3309863) (lf 1157559253780561928)) (node (node (lf 3288719405) (lf 801730898591891492) (lf 3288719405) (lf 3288719405)) (lf 52232909905995) (lf 3408241) (lf 141300532723782))) (node (node (node (lf 2617434119) (lf 97866064740366) (lf 2617434119) (lf 2617434119)) (lf 8389107771) (lf 17114734767) (lf 9371783744745506291740)) (node (node (lf 117658348617879) (lf 999498) (lf 117658348617879) (lf 117658348617879)) (lf 47834057990151) (lf 1056881) (lf 7600959373956556062766)) (node (node (lf 98967322140804) (lf 7748515298953851863062) (lf 98967322140804) (lf 98967322140804)) (lf 120410953392339) (lf 3359035) (lf 14094180434)) (node (node (lf 168229171806259) (lf 7748434242956652068902) (lf 168229171806259) (lf 168229171806259)) (lf 8389369941) (lf 3244411) (lf 107761266884616))) (node (node (node (lf 900803498022609028) (lf 10067329046) (lf 900803498022609028) (lf 900803498022609028)) (lf 8523341883) (lf 139104933028021) (lf 6862999530218191224862)) (node (node (lf 1270064576834289691) (lf 7748371179367729233934) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 13490512009) (lf 3449251) (lf 8043735281518988918842)) (node (node (lf 92919941079177) (lf 738675009471676442) (lf 92919941079177) (lf 92919941079177)) (lf 14832804037) (lf 3244363) (lf 84670582890522)) (node (node (lf 16443154597) (lf 7748515314347014651954) (lf 16443154597) (lf 16443154597)) (lf 8523604055) (lf 6862891436130552741904) (lf 6124994647185017716744))) (node (node (node (lf 927828394321764490) (lf 11006738468) (lf 927828394321764490) (lf 927828394321764490)) (lf 1564861) (lf 2039929) (lf 8043699237328807100446)) (node (node (lf 14832345243) (lf 891790799732785166) (lf 14832345243) (lf 14832345243)) (lf 59928820162629) (lf 3244315) (lf 9372026969911710318676)) (node (node (lf 11812577444) (lf 891797396802551834) (lf 11812577444) (lf 11812577444)) (lf 5973401685) (lf 3539287) (lf 97861501337633)) (node (node (lf 7010591510958326464662) (lf 891820486546735172) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1827025) (lf 7895918115857467949080) (lf 738665110645800968)))) (node (node (node (node (lf 11074084997) (lf 9002902895471056437256) (lf 11074084997) (lf 11074084997)) (node (lf 8254906427) (lf 8188166218) (lf 8254906427) (lf 8254906427)) (lf 16644636840) (lf 6862945485923151052828)) (node (node (lf 30238650343447) (lf 115461874925636) (lf 30238650343447) (lf 30238650343447)) (lf 1459212463857246212) (lf 140754468896956) (lf 9298077842039919706156)) (node (node (lf 270353) (lf 738672810448420886) (lf 270353) (lf 270353)) (lf 14027448521) (lf 3195179) (lf 17248206870)) (node (node (lf 7583703057) (lf 882795691884707876) (lf 7583703057) (lf 7583703057)) (lf 50033349713947) (lf 3178869) (lf 10805526602))) (node (node (node (lf 13745036271623) (lf 115458251046926) (lf 13745036271623) (lf 13745036271623)) (lf 12685107381) (lf 17114456239) (lf 8855419025868775440412)) (node (node (lf 1253401) (lf 999532) (lf 1253401) (lf 1253401)) (lf 117661570236615) (lf 2105585) (lf 9298140896832749518900)) (node (node (lf 3691372583) (lf 945838390623420438) (lf 3691372583) (lf 3691372583)) (lf 14631485651) (lf 3440961) (lf 1319034)) (node (node (lf 12483723443) (lf 882796793678037030) (lf 12483723443) (lf 12483723443)) (lf 14832853205) (lf 3391869) (lf 9127690248))) (node (node (node (lf 10403045515) (lf 107762474844186) (lf 10403045515) (lf 10403045515)) (lf 8523341855) (lf 138555110105268) (lf 7379535385880762466334)) (node (node (lf 120407194820747) (lf 7305712371992677990414) (lf 120407194820747) (lf 120407194820747)) (lf 14027399305) (lf 3211529) (lf 9298140900131284402234)) (node (node (lf 11342766217) (lf 801725403315453978) (lf 11342766217) (lf 11342766217)) (lf 1761367) (lf 3457359) (lf 1157533966891794468)) (node (node (lf 30239992635415) (lf 7748524321546269409330) (lf 30239992635415) (lf 30239992635415)) (lf 14967070935) (lf 8043492064049366286352) (lf 7748308125674411048968))) (node (node (node (lf 26939175854089) (lf 107763280150566) (lf 26939175854089) (lf 26939175854089)) (lf 1548449) (lf 2040053) (lf 8043744273325080887326)) (node (node (lf 34636696870935) (lf 78073513459726) (lf 34636696870935) (lf 34636696870935)) (lf 120960239378628) (lf 3391773) (lf 9298276025712291807322)) (node (node (lf 1433647) (lf 945840592331096090) (lf 1433647) (lf 1433647)) (lf 8120901717) (lf 3408225) (lf 1157540566109143108)) (node (node (lf 3825639449) (lf 107760327409732) (lf 3825639449) (lf 3825639449)) (lf 2105565) (lf 7896134288639582126104) (lf 747672309900558344)))) (node (node (node (node (lf 13221798021) (lf 74774978576392) (lf 13221798021) (lf 13221798021)) (lf 8254873627) (lf 62129722466349) (lf 8043564128240474112028)) (node (node (lf 47832447049751) (lf 13288161350) (lf 47832447049751) (lf 47832447049751)) (lf 112163609419908) (lf 1720445434923532350) (lf 9298122878036193493036)) (node (node (lf 1319057) (lf 7748380190965030502422) (lf 1319057) (lf 1319057)) (lf 14027432081) (lf 3326251) (lf 17248321572)) (node (node (lf 11879686313) (lf 891802893421166628) (lf 11879686313) (lf 11879686313)) (lf 122610245066907) (lf 3408249) (lf 134148606820385))) (node (node (node (lf 79791760605864921497911300) (lf 90170020102166) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12685058221) (lf 2007157) (lf 9372026939125384740892)) (node (node (lf 10268893321) (lf 6567716508253387145230) (lf 10268893321) (lf 10268893321)) (lf 1646665) (lf 3252619) (lf 9371900852629469298742)) (node (node (lf 100617059377319) (lf 6125057707475405668378) (lf 100617059377319) (lf 100617059377319)) (lf 64327135158341) (lf 3547567) (lf 88520216494094)) (node (node (lf 64324987412517) (lf 891803993872318502) (lf 64324987412517) (lf 64324987412517)) (lf 14832804045) (lf 3359103) (lf 5682236760618164142088))) (node (node (node (lf 43432789811215) (lf 10335649818) (lf 43432789811215) (lf 43432789811215)) (lf 17114325179) (lf 17114800311) (lf 7896044219945569435678)) (node (node (lf 981886983952629915) (lf 9002812826777043746830) (lf 981886983952629915) (lf 981886983952629915)) (lf 181424653697099) (lf 3490065) (lf 8855419052257054507084)) (node (node (lf 19998916652) (lf 7748515301152875118618) (lf 19998916652) (lf 19998916652)) (lf 119311441748167) (lf 3277139) (lf 1157559255659610148)) (node (node (lf 105015642841239) (lf 945853783786209330) (lf 105015642841239) (lf 105015642841239)) (lf 14967038159) (lf 8043618164838932889616) (lf 7231817306008113594376))) (node (node (node (lf 82209907429036952849072136) (lf 11140956198) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1450145) (lf 69827243499579) (lf 9371927861033094037534)) (node (node (lf 52228882882575) (lf 78073513738254) (lf 52228882882575) (lf 52228882882575)) (lf 52232104534031) (lf 3408159) (lf 88520216551438)) (node (node (lf 11142112670088899641358) (lf 7231871364596804927524) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 8120901657) (lf 3514795) (lf 107760327360545)) (node (node (lf 8120639513) (lf 945864778902487110) (lf 8120639513) (lf 8120639513)) (lf 2105553) (lf 6346391615862070296604) (lf 7305712368694143107080))))) (node (node (node (node (node (lf 1138821) (lf 801715508650328072) (lf 1138821) (lf 1138821)) (node (lf 12416622745) (lf 9002956972751445442630) (lf 12416622745) (lf 12416622745)) (lf 16712081609) (lf 7600770212876601507868)) (node (node (lf 14295670937) (lf 11945984050) (lf 14295670937) (lf 14295670937)) (lf 46734412161093) (lf 68727732084845) (lf 9371765739143089799212)) (node (node (lf 8191075032088930599054) (lf 693636813235109910) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 999913480378695822) (lf 3309861) (lf 141296371580936)) (node (node (lf 12819226791) (lf 747687706284572708) (lf 12819226791) (lf 12819226791)) (lf 14564368585) (lf 3309933) (lf 141300532609094))) (node (node (node (lf 1543626759) (lf 84671925010446) (lf 1543626759) (lf 1543626759)) (lf 104466155454618) (lf 1974479) (lf 8855274910680699322396)) (node (node (lf 118209782161559) (lf 14093533258) (lf 118209782161559) (lf 118209782161559)) (lf 5839069255) (lf 1056895) (lf 8043618181331607306286)) (node (node (lf 1315079681447600132) (lf 9002812831175090257942) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 185823237144659) (lf 3309875) (lf 17248583748)) (node (node (lf 32439284441139) (lf 945846089889234980) (lf 32439284441139) (lf 32439284441139)) (lf 8389369947) (lf 3539321) (lf 90169080578056))) (node (node (node (lf 110512261177481) (lf 10066935830) (lf 110512261177481) (lf 110512261177481)) (lf 4228341815) (lf 1675407239156768852) (lf 6862972508620426952734)) (node (node (lf 50031738724379) (lf 7748326143371455447054) (lf 50031738724379) (lf 50031738724379)) (lf 114912455614601) (lf 3326211) (lf 8043681238323460374586)) (node (node (lf 22542605918217) (lf 7748371185964799000602) (lf 22542605918217) (lf 22542605918217)) (lf 14295916741) (lf 3342661) (lf 1157559254720086038)) (node (node (lf 134702322573477) (lf 1098969576731738150) (lf 134702322573477) (lf 134702322573477)) (lf 6376087631) (lf 3539327) (lf 639585922064695304))) (node (node (node (lf 113810124955787) (lf 108862657576996) (lf 113810124955787) (lf 113810124955787)) (lf 516145) (lf 16644751542) (lf 9371783745845017919518)) (node (node (lf 10478164998020239958042) (lf 882783600478027790) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 59928820162635) (lf 3424537) (lf 9372062994310682837068)) (node (node (lf 7315234853) (lf 7748524308352129875994) (lf 7315234853) (lf 7315234853)) (lf 14967038151) (lf 3539285) (lf 1157559255793827878)) (node (node (lf 105015642742935) (lf 945853786470629426) (lf 105015642742935) (lf 105015642742935)) (lf 1056857) (lf 6862891440528599253016) (lf 6567779555349635563528)))) (node (node (node (node (lf 4630585349) (lf 882780301943144456) (lf 4630585349) (lf 4630585349)) (node (lf 8254890043) (lf 1098987168917782598) (lf 8254890043) (lf 8254890043)) (lf 16644964552) (lf 9150296715071022415900)) (node (node (lf 116560313417880) (lf 11946377266) (lf 116560313417880) (lf 116560313417880)) (lf 11953868503918762827780) (lf 114852675792889672121417788) (lf 8043699245025388494892)) (node (node (lf 270367) (lf 7305649325995941199894) (lf 270367) (lf 270367)) (lf 5436416017) (lf 3424553) (lf 88519813840904)) (node (node (lf 3288719401) (lf 7748434241857140441124) (lf 3288719401) (lf 3288719401)) (lf 67626341195859) (lf 3457393) (lf 141301337702474))) (node (node (node (lf 4764917767) (lf 107761669537806) (lf 4764917767) (lf 4764917767)) (lf 4094074909) (lf 16174932143) (lf 8043681221830785957916)) (node (node (lf 117659959230615) (lf 14093746258) (lf 117659959230615) (lf 117659959230615)) (lf 5839052807) (lf 2105599) (lf 9371765743541136310324)) (node (node (lf 98967590576260) (lf 882787997585014806) (lf 98967590576260) (lf 98967590576260)) (lf 119861130461395) (lf 3350935) (lf 1319020)) (node (node (lf 102816619602099) (lf 801732000385220646) (lf 102816619602099) (lf 102816619602099)) (lf 6241820701) (lf 3277179) (lf 108860778528776))) (node (node (node (lf 900812294115631236) (lf 90170288537626) (lf 900812294115631236) (lf 900812294115631236)) (lf 4228309023) (lf 136905641074869) (lf 8043591150937750011934)) (node (node (lf 120407194837147) (lf 747675608435441678) (lf 120407194837147) (lf 120407194837147)) (lf 14027399365) (lf 3482023) (lf 8043744288718243676218)) (node (node (lf 11342766245) (lf 7231925402294775332890) (lf 11342766245) (lf 11342766245)) (lf 16443482325) (lf 3260747) (lf 84671053381658)) (node (node (lf 9002857885867424759972) (lf 882803390747803698) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 6376054815) (lf 8043483056850111528976) (lf 6567716504954852261896))) (node (node (node (lf 927837190414786698) (lf 134151425392676) (lf 927837190414786698) (lf 927837190414786698)) (lf 1564833) (lf 13872528070710125068344) (lf 7896134291938117009438)) (node (node (lf 990895282853224602) (lf 945833992576909326) (lf 990895282853224602) (lf 990895282853224602)) (lf 120960239378628) (lf 3277083) (lf 9372026971011221946454)) (node (node (lf 12617908397) (lf 84669643702298) (lf 12617908397) (lf 12617908397)) (lf 8120901719) (lf 3178841) (lf 141299190431794)) (node (node (lf 3825655833) (lf 945863679390859332) (lf 3825655833) (lf 3825655833)) (lf 2105567) (lf 8043492068447412797464) (lf 738665113867026440)))) (node (node (node (node (lf 13221568645) (lf 891787501197901832) (lf 13221568645) (lf 13221568645)) (node (lf 3959840795) (lf 134148606820426) (lf 3959840795) (lf 3959840795)) (lf 136355549610152) (lf 8043537106642709839900)) (node (node (lf 47832447000599) (lf 13154222148) (lf 47832447000599) (lf 47832447000599)) (lf 117111747322053) (lf 140754468700348) (lf 9371864818334892130348)) (node (node (lf 1319071) (lf 6567788570245471715350) (lf 1319071) (lf 1319071)) (lf 14027448465) (lf 3244331) (lf 10805788698)) (node (node (lf 11879702701) (lf 882795695105933348) (lf 11879702701) (lf 11879702701)) (lf 67626072694811) (lf 3309941) (lf 141301337915474))) (node (node (node (lf 13745036271621) (lf 9530343438) (lf 13745036271621) (lf 13745036271621)) (lf 12685107373) (lf 139654084542638) (lf 9150566931048665137180)) (node (node (lf 10330573028833030774806) (lf 16375562356) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 13826064583) (lf 3162371) (lf 9372026952319524274228)) (node (node (lf 3154436103) (lf 82470620446742) (lf 3154436103) (lf 3154436103)) (lf 1744981) (lf 3473729) (lf 2105466)) (node (node (lf 12483739827) (lf 891803990651093030) (lf 12483739827) (lf 12483739827)) (lf 14832853197) (lf 3416479) (lf 134149546344456))) (node (node (node (lf 10335928459) (lf 108861986488346) (lf 10335928459) (lf 10335928459)) (lf 12819325111) (lf 136355885252788) (lf 7527109338470707314718)) (node (node (lf 120409073901723) (lf 801718803963985934) (lf 120409073901723) (lf 120409073901723)) (lf 14564270217) (lf 3211535) (lf 9371927876426256826426)) (node (node (lf 11342749833) (lf 9002812833374113513498) (lf 11342749833) (lf 11342749833)) (lf 52232641470487) (lf 3162451) (lf 141298250629156)) (node (node (lf 12416639155) (lf 891810590002561074) (lf 12416639155) (lf 12416639155)) (lf 14967070927) (lf 7527046280379342618640) (lf 9002686722688942260232))) (node (node (node (lf 44531361898505) (lf 108862791794726) (lf 44531361898505) (lf 44531361898505)) (lf 2105533) (lf 69827377979483) (lf 8855419026968287068190)) (node (node (lf 52228882915351) (lf 9002956941965119864846) (lf 52228882915351) (lf 52228882915351)) (lf 1695823) (lf 3440925) (lf 9372063014101892137072)) (node (node (lf 3288719375) (lf 1098962979259252762) (lf 3288719375) (lf 3288719375)) (lf 5973385241) (lf 3440993) (lf 107760797450308)) (node (node (lf 8120639541) (lf 945863681135755332) (lf 8120639541) (lf 8120639541)) (lf 1810593) (lf 8043744270026546003992) (lf 9002758780282980319240)))) (node (node (node (node (lf 1006706695) (lf 9002956938666584981512) (lf 1006706695) (lf 1006706695)) (lf 94905178124558541550665754) (lf 68726792233005) (lf 6863008536317934354460)) (node (node (lf 10256777031044749778950) (lf 115462009143366) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 116561655931012) (lf 14093889002893577273406) (lf 8855419034664868462636)) (node (node (lf 1351717) (lf 747680008763654166) (lf 1351717) (lf 1351717)) (lf 16174948497) (lf 3457327) (lf 11141390374)) (node (node (lf 16174686381) (lf 9002902910864219226148) (lf 16174686381) (lf 16174686381)) (lf 122060556427474) (lf 3424633) (lf 134149076631668))) (node (node (node (lf 79791760605869319544422404) (lf 91269531746326) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 16980091061) (lf 68727597867093) (lf 6862945487022662680606)) (node (node (lf 7969822190145161576584) (lf 675618014397382670) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 40136939708425) (lf 3260675) (lf 8043744286519220420662)) (node (node (lf 11678318759) (lf 6567779565245240213530) (lf 11678318759) (lf 11678318759)) (lf 12544308438262711230532) (lf 3178821) (lf 801723200399745046)) (node (node (lf 64325524299813) (lf 945847186716442662) (lf 64325524299813) (lf 64325524299813)) (lf 16980353237) (lf 3383707) (lf 6124958618387998687240))) (node (node (node (lf 43433863553039) (lf 10335764506) (lf 43433863553039) (lf 43433863553039)) (lf 12819292335) (lf 16711868599) (lf 8043618172535514284062)) (node (node (lf 981886983818403978) (lf 801718807185211406) (lf 981886983818403978) (lf 981886983818403978)) (lf 181425459003467) (lf 3522833) (lf 9298140910026889052236)) (node (node (lf 19998916654) (lf 882790196608270362) (lf 19998916654) (lf 19998916654)) (lf 14564384967) (lf 3293523) (lf 1157532867514368038)) (node (node (lf 12819292339) (lf 97863783235634) (lf 12819292339) (lf 12819292339)) (lf 14967038111) (lf 7600959357463881646096) (lf 7305604282303086018568))) (node (node (node (lf 10035389090458612408328) (lf 134151559610406) (lf 10035389090458612408328) (lf 10035389090458612408328)) (lf 2105521) (lf 1702429936701104186) (lf 9372026940224896368670)) (node (node (lf 86441664369572614550798358) (lf 1098956382592204814) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12322848423588720623686) (lf 3490079) (lf 10805583994)) (node (node (lf 97318524477583) (lf 7305658340891777351716) (lf 97318524477583) (lf 97318524477583)) (lf 103972048106303450790821912) (lf 3539297) (lf 107762945048644)) (node (node (lf 12416639157) (lf 108858899513414) (lf 12416639157) (lf 12416639157)) (lf 1712289) (lf 6420178592157042720796) (lf 801715505429102600))))) (node (node (node (node (node (lf 1130628) (lf 882780298721918984) (lf 1130628) (lf 1130628)) (node (lf 12416524441) (lf 945864781586907206) (lf 12416524441) (lf 12416524441)) (lf 16712081577) (lf 7895918118056491204636)) (node (node (lf 14295670941) (lf 115460666966066) (lf 14295670941) (lf 14295670941)) (lf 42336097181701) (lf 68727732019261) (lf 7527109346167288709164)) (node (node (lf 8191210140627843104918) (lf 9002704744784033169430) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 5436465169) (lf 3326245) (lf 1157540562082611208)) (node (node (lf 11745419407) (lf 7231925407792333471780) (lf 11745419407) (lf 11745419407)) (lf 1794139) (lf 3342701) (lf 1098987168514752545))) (node (node (node (lf 2617368583) (lf 90169483231246) (lf 2617368583) (lf 2617368583)) (lf 4094124085) (lf 1974447) (lf 9150422815860589019164)) (node (node (lf 118209782210711) (lf 884810) (lf 118209782210711) (lf 118209782210711)) (lf 4899528711) (lf 1056893) (lf 9297996778346138517550)) (node (node (lf 99517413531813) (lf 801723205231722518) (lf 99517413531813) (lf 99517413531813)) (lf 185823505580115) (lf 3326259) (lf 13288874054)) (node (node (lf 168228903354419) (lf 90168141643812) (lf 168228903354419) (lf 168228903354419)) (lf 6241869853) (lf 3187075) (lf 91268592222216))) (node (node (node (lf 110512261243017) (lf 115458787917846) (lf 110512261243017) (lf 110512261243017)) (lf 4228341807) (lf 1675405039931916340) (lf 7379481342685233922078)) (node (node (lf 50031738740763) (lf 693632415188598798) (lf 50031738740763) (lf 50031738740763)) (lf 14564270279) (lf 3350935) (lf 8043699252721969889338)) (node (node (lf 31338833158153) (lf 738675008532152346) (lf 31338833158153) (lf 31338833158153)) (lf 16443416787) (lf 3342663) (lf 88520753365014)) (node (node (lf 16443154611) (lf 7305793456577180106802) (lf 16443154611) (lf 16443154611)) (lf 8523604059) (lf 7895891089861657165840) (lf 5682272789415183171592))) (node (node (node (lf 113811198828687) (lf 11006459940) (lf 113811198828687) (lf 113811198828687)) (lf 466993) (lf 139654621479094) (lf 7600959365160463040542)) (node (node (lf 1279072875734892573) (lf 891790798793261070) (lf 1279072875734892573) (lf 1279072875734892573)) (lf 51132458688581) (lf 3490073) (lf 9372081008709192351820)) (node (node (lf 103365905588388) (lf 891797395863027738) (lf 103365905588388) (lf 103365905588388)) (lf 14430036119) (lf 3359063) (lf 91270270631974)) (node (node (lf 12819292327) (lf 97864723038258) (lf 12819292327) (lf 12819292327)) (lf 106390194915959185433296928) (lf 8043483061248158040088) (lf 7231862342004387381256)))) (node (node (node (node (lf 4630814725) (lf 7748524298456525225992) (lf 4630814725) (lf 4630814725)) (node (lf 34638576115739) (lf 115455969345610) (lf 34638576115739) (lf 34638576115739)) (lf 16644964520) (lf 9297870667660967264284)) (node (node (lf 116560313417860) (lf 108864805060676) (lf 116560313417860) (lf 116560313417860)) (lf 1459208065542299652) (lf 114852675792886373586534460) (lf 8855355984270085161004)) (node (node (lf 270365) (lf 738672807227195414) (lf 270365) (lf 270365)) (lf 7583965201) (lf 3506473) (lf 10805690382)) (node (node (lf 3288719377) (lf 801730901813116964) (lf 3288719377) (lf 3288719377)) (lf 67626341195803) (lf 3482023) (lf 17247862858))) (node (node (node (lf 4765048839) (lf 108861181181966) (lf 4765048839) (lf 4765048839)) (lf 4094009373) (lf 2089167) (lf 8043699236229295472668)) (node (node (lf 963870386419859607) (lf 134154512400466) (lf 963870386419859607) (lf 963870386419859607)) (lf 12027664488512367419398) (lf 2105597) (lf 8043618184630142189620)) (node (node (lf 1368103) (lf 882787998524538902) (lf 1368103) (lf 1368103)) (lf 14363033811) (lf 3375425) (lf 2105452)) (node (node (lf 102266796671155) (lf 882796791396335654) (lf 102266796671155) (lf 102266796671155)) (lf 6241755165) (lf 3309947) (lf 9127411720))) (node (node (node (lf 900812294652502148) (lf 91269800181786) (lf 900812294652502148) (lf 900812294652502148)) (lf 4228243487) (lf 139104664330421) (lf 6863008537417445982238)) (node (node (lf 102814874558603) (lf 7748380186566983991310) (lf 102814874558603) (lf 102814874558603)) (lf 14564270277) (lf 3514795) (lf 8855419042361449857082)) (node (node (lf 11879653543) (lf 7305712378589747757082) (lf 11879653543) (lf 11879653543)) (lf 16443416773) (lf 3293515) (lf 1157516374705487908)) (node (node (lf 1499191) (lf 882803391687327794) (lf 1499191) (lf 1499191)) (lf 6375989279) (lf 6862900443329807499280) (lf 7231799291609604079624))) (node (node (node (lf 927837191354318991) (lf 11006853156) (lf 927837191354318991) (lf 927837191354318991)) (lf 2105535) (lf 1693423836756377656) (lf 8043708244528061857822)) (node (node (lf 1302559) (lf 78072573935630) (lf 1302559) (lf 1302559)) (lf 120960239378628) (lf 3293467) (lf 9298239996915272777818)) (node (node (lf 12617883812) (lf 945840591391571994) (lf 12617883812) (lf 12617883812)) (lf 5973401625) (lf 3318163) (lf 1157533969039278148)) (node (node (lf 8120639543) (lf 107759387885636) (lf 8120639543) (lf 8120639543)) (lf 1826977) (lf 7527046284777389129752) (lf 6567788562548890320904)))) (node (node (node (node (lf 1351813) (lf 945830694042025992) (lf 1351813) (lf 1351813)) (node (lf 8254873651) (lf 115456909082706) (lf 8254873651) (lf 8254873651)) (lf 68727060930637) (lf 8043555121041219354652)) (node (node (lf 30238650327047) (lf 134153572876356) (lf 30238650327047) (lf 30238650327047)) (lf 117111747289221) (lf 1153060609204125884) (lf 7896134299634698403884)) (node (node (lf 1319069) (lf 7231871356900223533078) (lf 1319069) (lf 1319069)) (lf 14027432137) (lf 3260715) (lf 17248239642)) (node (node (lf 11879702697) (lf 891802891139465252) (lf 11879702697) (lf 11879702697)) (lf 67626072629275) (lf 3252619) (lf 141303619682412))) (node (node (node (lf 22541666230281) (lf 9530458126) (lf 22541666230281) (lf 22541666230281)) (lf 12685107357) (lf 1974385) (lf 9298140883638609985564)) (node (node (lf 84628054252200188107210760) (lf 5682272792713718054926) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 14362935495) (lf 3195139) (lf 8043618185729653817398)) (node (node (lf 3691307015) (lf 82471559970838) (lf 3691307015) (lf 3691307015)) (lf 48933972369477) (lf 3506497) (lf 801718802353233934)) (node (node (lf 1482805) (lf 891803992932794406) (lf 1482805) (lf 1482805)) (lf 16980353243) (lf 3506557) (lf 9127804936))) (node (node (node (lf 1171471) (lf 10335371290) (lf 1171471) (lf 1171471)) (lf 12819325103) (lf 138554908508340) (lf 7600896314765679738910)) (node (node (lf 837756402579759242) (lf 7748434229762512535566) (lf 837756402579759242) (lf 837756402579759242)) (lf 7969930299079227113608) (lf 3440913) (lf 9372026963314640552008)) (node (node (lf 6789194545579406164104) (lf 801725404254978074) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 47834326425623) (lf 3195219) (lf 1157540563961659428)) (node (node (lf 101717107859607) (lf 9002902918560800620594) (lf 101717107859607) (lf 101717107859607)) (lf 17114587355) (lf 8043555114444149587984) (lf 675614719083724808))) (node (node (node (lf 44533509398537) (lf 11140677670) (lf 44533509398537) (lf 44533509398537)) (lf 1515681) (lf 69827377979451) (lf 9150566932148176764958)) (node (node (lf 34636696870927) (lf 945833995261329422) (lf 34636696870927) (lf 34636696870927)) (lf 44535523139599) (lf 3473693) (lf 9372081028500401651824)) (node (node (lf 3154436111) (lf 84670583504922) (lf 3154436111) (lf 3154436111)) (lf 8120901705) (lf 3473761) (lf 141300398391364)) (node (node (lf 3825541145) (lf 945863682075279428) (lf 3825541145) (lf 3825541145)) (lf 2105561) (lf 9372026936926361485336) (lf 747672313121783816)))) (node (node (node (node (lf 1543577607) (lf 945830696726446088) (lf 1543577607) (lf 1543577607)) (lf 104466222637234) (lf 1639378441600868428) (lf 7600896313666168111132)) (node (node (lf 10256777044239291965446) (lf 13288439878) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 116561924366468) (lf 14093889002893577273406) (lf 9298140892434703007788)) (node (node (lf 29140078370853) (lf 7231925400095752077334) (lf 29140078370853) (lf 29140078370853)) (lf 1728595) (lf 3162419) (lf 17248337958)) (node (node (lf 11879653521) (lf 891802894360690724) (lf 11879653521) (lf 11879653521)) (lf 122060556427418) (lf 3449251) (lf 78074452492296))) (node (node (node (lf 110512261111941) (lf 97866601611286) (lf 110512261111941) (lf 110512261111941)) (lf 12684992669) (lf 68727597867061) (lf 8043537107742221467678)) (node (node (lf 1269787) (lf 7748308128972945932302) (lf 1269787) (lf 1269787)) (lf 13490512069) (lf 3285391) (lf 9372026953419035902006)) (node (node (lf 12215189671) (lf 7231862351899992031258) (lf 12215189671) (lf 12215189671)) (lf 134705007206611) (lf 3195205) (lf 141297311105046)) (node (node (lf 11363716799950966136868) (lf 1098969576328740902) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 16980353229) (lf 3441023) (lf 6567680476157833232392))) (node (node (node (lf 43433863667727) (lf 91270471270436) (lf 43433863667727) (lf 43433863667727)) (lf 12819292319) (lf 17114521783) (lf 8855274911780210950174)) (node (node (lf 981886983952621706) (lf 882783597256802318) (lf 981886983952621706) (lf 981886983952621706)) (lf 181425459019851) (lf 3211543) (lf 9298239989218691383372)) (node (node (lf 1417261) (lf 9002893898167406329882) (lf 1417261) (lf 1417261)) (lf 14967038163) (lf 3342675) (lf 141298384846886)) (node (node (lf 100617327796375) (lf 1098976173398507570) (lf 100617327796375) (lf 100617327796375)) (lf 14966972575) (lf 7896134284241535614992) (lf 7748326140072920563720))) (node (node (node (lf 936845490254913678) (lf 11141070886) (lf 936845490254913678) (lf 936845490254913678)) (lf 2105505) (lf 13946306041455445753914) (lf 9371765736944066543656)) (node (node (lf 86441664369572614550765582) (lf 6051225692985136201750) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 14027448519) (lf 3178789) (lf 10805641224)) (node (node (lf 11879702695) (lf 747687703063347236) (lf 11879702695) (lf 11879702695)) (lf 14564384981) (lf 3424615) (lf 107760797564996)) (node (node (lf 12416639145) (lf 1098987168514785350) (lf 12416639145) (lf 12416639145)) (lf 9445732885817342951584) (lf 6641539521041959993372) (lf 7748434226463977652232))))) (node (node (node (node (node (lf 1089541) (lf 882780301003620360) (lf 1089541) (lf 1089541)) (node (lf 1531963) (lf 1098987168515063878) (lf 1531963) (lf 1531963)) (lf 16174882985) (lf 8043492070646436053020)) (node (node (lf 98966516727940) (lf 11946262578) (lf 98966516727940) (lf 98966516727940)) (lf 46734412128261) (lf 68727329366077) (lf 8043618180232095678508)) (node (node (lf 8191210140627843104910) (lf 693636814174634006) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 5436448841) (lf 3211559) (lf 141296371859464)) (node (node (lf 855780697969049742) (lf 7305712384087305895972) (lf 855780697969049742) (lf 855780697969049742)) (lf 67626206978075) (lf 3285391) (lf 1098987169387544646))) (node (node (node (lf 4764852231) (lf 91268994875406) (lf 4764852231) (lf 4764852231)) (lf 4094124061) (lf 17114734799) (lf 9297996768450533867548)) (node (node (lf 100066162573463) (lf 16375513162) (lf 100066162573463) (lf 100066162573463)) (lf 5839118407) (lf 1056889) (lf 9371783754641110941742)) (node (node (lf 94569275629700) (lf 882787995303313430) (lf 94569275629700) (lf 94569275629700)) (lf 185823505596499) (lf 3424565) (lf 1318986)) (node (node (lf 168229171789875) (lf 7231925408891845099558) (lf 168229171789875) (lf 168229171789875)) (lf 6241820749) (lf 3219847) (lf 97865662087176))) (node (node (node (lf 756688309946753156) (lf 10067214358) (lf 756688309946753156) (lf 756688309946753156)) (lf 4228341791) (lf 139104933028053) (lf 8043564129339985739806)) (node (node (lf 1270064576834273307) (lf 9002704740385986658318) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 119310502125705) (lf 3416479) (lf 8043708259921224646714)) (node (node (lf 10920724719606218129416) (lf 9002749782979330211866) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 14564368581) (lf 3162443) (lf 1157533966220705818)) (node (node (lf 16443187381) (lf 882803388466102322) (lf 16443187381) (lf 16443187381)) (lf 6376087583) (lf 5829873768000938803216) (lf 6051207670890045292552))) (node (node (node (lf 783713206245908618) (lf 115459727441956) (lf 783713206245908618) (lf 783713206245908618)) (lf 96718788214909369626001440) (lf 17047404726) (lf 8043681222930297585694)) (node (node (lf 12684861595) (lf 9002902898769591320590) (lf 12684861595) (lf 12684861595)) (lf 59928551710789) (lf 3522841) (lf 9298140914424935563348)) (node (node (lf 103365905588388) (lf 9002902905366661087258) (lf 103365905588388) (lf 103365905588388)) (lf 8191327264458147414166) (lf 3424599) (lf 1157532868319674418)) (node (node (lf 12282290327) (lf 891820485607211076) (lf 12282290327) (lf 12282290327)) (lf 1827037) (lf 6862900447727854010392) (lf 7305649318299359805448)))) (node (node (node (node (lf 1122437) (lf 891787500258377736) (lf 1122437) (lf 1122437)) (node (lf 4228341787) (lf 115456908869706) (lf 4228341787) (lf 4228341787)) (lf 16107765928) (lf 9371657643955939688476)) (node (node (lf 1237015) (lf 13153943620) (lf 1237015) (lf 1237015)) (lf 1459212463588810756) (lf 140754468896988) (lf 9150503889449974857772)) (node (node (lf 270361) (lf 7748371183765775745046) (lf 270361) (lf 270361)) (lf 14027448525) (lf 3162411) (lf 10805755926)) (node (node (lf 3288670225) (lf 7305793448880598712356) (lf 3288670225) (lf 3288670225)) (lf 67626072694859) (lf 3506545) (lf 141303619682378))) (node (node (node (lf 1122313) (lf 9530064910) (lf 1122313) (lf 1122313)) (lf 8389107741) (lf 2089135) (lf 7896134290838605381660)) (node (node (lf 117659959279767) (lf 14093860946) (lf 117659959279767) (lf 117659959279767)) (lf 118211393167559) (lf 2105593) (lf 9371864822732938641460)) (node (node (lf 3691323431) (lf 891795196839772182) (lf 3691323431) (lf 3691323431)) (lf 14631469267) (lf 3408193) (lf 17248977012)) (node (node (lf 12215287987) (lf 7748515307749944885286) (lf 12215287987) (lf 12215287987)) (lf 8389369885) (lf 3342715) (lf 115457848393736))) (node (node (node (lf 900812294652559497) (lf 97866870046746) (lf 900812294652559497) (lf 900812294652559497)) (lf 8523341871) (lf 138555110105300) (lf 8043600158137004769310)) (node (node (lf 120407060603019) (lf 9002758783581515202574) (lf 120407060603019) (lf 120407060603019)) (lf 13490495625) (lf 3547567) (lf 9150566947541339553850)) (node (node (lf 12416524455) (lf 7748434236359582302234) (lf 12416524455) (lf 12416524455)) (lf 9003002018649834406084) (lf 3342667) (lf 1157532867380150308)) (node (node (lf 34638307680295) (lf 891810587720859698) (lf 34638307680295) (lf 34638307680295)) (lf 8523603999) (lf 7379409277394614468624) (lf 7305586267904576503816))) (node (node (node (lf 927837191354310794) (lf 97867675353126) (lf 927837191354310794) (lf 927837191354310794)) (lf 1548465) (lf 13872528070710125068344) (lf 8043735266125826129950)) (node (node (lf 17044242358287) (lf 1098956382189207566) (lf 17044242358287) (lf 17044242358287)) (lf 14765654221) (lf 3326235) (lf 9372026973210245202010)) (node (node (lf 103365905588388) (lf 9002956948562189631514) (lf 103365905588388) (lf 103365905588388)) (lf 5973385289) (lf 3375457) (lf 141300398112836)) (node (node (lf 3825639465) (lf 1098986069003157572) (lf 3825639465) (lf 3825639465)) (lf 1810649) (lf 8043618169236979400728) (lf 7231871349203642138632)))) (node (node (node (node (lf 1613957) (lf 1098953083654324232) (lf 1613957) (lf 1613957)) (node (lf 67623924949019) (lf 134148606820460) (lf 67623924949019) (lf 67623924949019)) (lf 68727060930605) (lf 6862972507520915324956)) (node (node (lf 47830836371463) (lf 13154336836) (lf 47830836371463) (lf 47830836371463)) (lf 116561924391109) (lf 2089087) (lf 9298086849239174463532)) (node (node (lf 1319065) (lf 747680006481952790) (lf 1319065) (lf 1319065)) (lf 16174948557) (lf 3309867) (lf 11007172644)) (node (node (lf 11879702673) (lf 7748524313849688014884) (lf 11879702673) (lf 11879702673)) (lf 121510733439131) (lf 3375481) (lf 10805526636))) (node (node (node (lf 40133852274697) (lf 84672461881366) (lf 40133852274697) (lf 40133852274697)) (lf 16980091067) (lf 1657395039200477232) (lf 9371927859933582409756)) (node (node (lf 10330573028833030774792) (lf 6124994650483552600078) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 14362984647) (lf 3227907) (lf 9371864823832450269238)) (node (node (lf 10846928735012546469894) (lf 82471560249366) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 51132995625029) (lf 3522881) (lf 801718807654973454)) (node (node (lf 31339638579237) (lf 9002902911963730853926) (lf 31339638579237) (lf 31339638579237)) (lf 14832853149) (lf 3539325) (lf 5534662808028219293704))) (node (node (node (lf 25840603766799) (lf 115459056353306) (lf 25840603766799) (lf 25840603766799)) (lf 12819325087) (lf 17114800343) (lf 7822257243650597011486)) (node (node (lf 981871590655615114) (lf 801718806245687310) (lf 981871590655615114) (lf 981871590655615114)) (lf 50033081294923) (lf 3457297) (lf 8043735291414593568844)) (node (node (lf 19998818348) (lf 7305793443383040573466) (lf 19998818348) (lf 19998818348)) (lf 12617996333166656897046) (lf 3227987) (lf 141298250907684)) (node (node (lf 12416639143) (lf 891810590942085170) (lf 12416639143) (lf 12416639143)) (lf 14967070879) (lf 7379481334988652527632) (lf 6051225685288554807304))) (node (node (node (lf 10035389090458612408334) (lf 115459861659686) (lf 10035389090458612408334) (lf 10035389090458612408334)) (lf 2105529) (lf 68727731871803) (lf 9298140884738121613342)) (node (node (lf 52231030431771) (lf 1098956382189486094) (lf 52231030431771) (lf 52231030431771)) (lf 43435743043599) (lf 3490077) (lf 1319041)) (node (node (lf 4228243471) (lf 1098962979661971482) (lf 4228243471) (lf 4228243471)) (lf 5973286937) (lf 3490145) (lf 1157559257807093828)) (node (node (lf 8120639529) (lf 107760327688260) (lf 8120639529) (lf 8120639529)) (lf 1777825) (lf 6198817663272125448220) (lf 7231925392399170682888)))) (node (node (node (node (lf 2617319431) (lf 1098953084057321480) (lf 2617319431) (lf 2617319431)) (lf 104466222637210) (lf 1639378441600868396) (lf 7896044218846057807900)) (node (node (lf 100615985504407) (lf 134153707094086) (lf 100615985504407) (lf 100615985504407)) (lf 1630279) (lf 1720445434923302974) (lf 9372026947921477763116)) (node (node (lf 1315075283132653572) (lf 801723202010497046) (lf 1315075283132653572) (lf 1315075283132653572)) (lf 50033618231379) (lf 3227955) (lf 11946696754)) (node (node (lf 16174686353) (lf 945846087204814884) (lf 16174686353) (lf 16174686353)) (lf 120960977617050) (lf 3473785) (lf 82472499068936))) (node (node (node (lf 92919001391241) (lf 107762206408726) (lf 92919001391241) (lf 92919001391241)) (lf 16980091053) (lf 66528305913909) (lf 6862963501421172195358)) (node (node (lf 32437673631771) (lf 675618017618608142) (lf 32437673631771) (lf 32437673631771)) (lf 110514274869385) (lf 3293443) (lf 9372062982216054931510)) (node (node (lf 12215238823) (lf 7305649328194964455450) (lf 12215238823) (lf 12215238823)) (lf 14832804051) (lf 3227973) (lf 88520753250326)) (node (node (lf 12416622771) (lf 91267652993062) (lf 12416622771) (lf 12416622771)) (lf 16980353181) (lf 3473791) (lf 639585918843469832))) (node (node (node (lf 9961593105864873598982) (lf 97867541135396) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 12819226783) (lf 17047683286) (lf 9150422816960100646942)) (node (node (lf 1286173) (lf 7748515294555805351950) (lf 1286173) (lf 1286173)) (lf 1679437) (lf 3277079) (lf 9372026965513663807564)) (node (node (lf 3288703013) (lf 882790197547794458) (lf 3288703013) (lf 3288703013)) (lf 14430134471) (lf 3391829) (lf 1157540564095877158)) (node (node (lf 12282388647) (lf 97864722759730) (lf 12282388647) (lf 12282388647)) (lf 778329) (lf 9372026932528314974224) (lf 693629117593239560))) (node (node (node (lf 936845490254913672) (lf 107764085456946) (lf 936845490254913672) (lf 936845490254913672)) (lf 9445588753034933305504) (lf 1702428837122097210) (lf 8043618178033072422952)) (node (node (lf 87421577519247) (lf 7305604289999667413014) (lf 87421577519247) (lf 87421577519247)) (lf 14966972615) (lf 3227941) (lf 17248092168)) (node (node (lf 11879702671) (lf 7748380198661611896868) (lf 11879702671) (lf 11879702671)) (lf 14564384969) (lf 3178861) (lf 141300532330566)) (node (node (lf 12416639129) (lf 108859839037510) (lf 12416639129) (lf 12416639129)) (lf 581671) (lf 6862900449926877265948) (lf 801715507710803976))))))
set_option maxRecDepth 524288 in
private def p16003 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1ca038c3f907e20bba022c4ab096200bc0f686e9008a17d425686f5075e08bc0f984af0de60de407e404583e612b425584b10dea08bc1d7810d095e1bcc25083f907e209ec1398a7101061acc07084f309ee132426685270b6a0114246811b02de01c20f9c03f011e12c425583f107d609f413681f283db00fc04784ab09620fc41f5827d04da07b40f9c0bd020a19ec060839d0ddd07b625584af09621bcc1b884ad0dea10ec11783af021a0fe41f880e109e613242b0833b05020bb40dec6e50e5d03f608681f9016e16cc07040a3801e0012050c0170009027e34980738d3e1cb2038c2ef0d3e1a4a022c43d03e606f201fc03f098e12ac25884f1095a1bd411783af00830434072403f895612c408684af0de6138401f85f506f207e4059403f895612c403886b30b3212bc379827b04ee09cc136803f14c6020c374837106ea07dc34080450d0500fe25584af09620fe413e827b00e6177c03f803f0082104a039c4ab095e12c437980a10dd60dac2b884f9095a1bd41d7810d0942028c13081ed0752027c05c867b07960f9407e80730dfd028e2cc84ab096212bc37980a10dd60dac0514375895612bc25886f301471284538846e814312ac25880710d66166425786f30942028c1d481ed14e2020c54486e880e313e427084ad095612c437a810d095e1bcc1fc827d04f610f454a85f5152e0f7c1b583710dd61ba41ba80a1014619ec1d4824b01fa015403e80710bbd0dd63a186e5069a2a3a038c4ab096212bc3798a9706ea1b541b586eb07be138454a85f503e614bc27c84ad0dea08bc08684a10e220284051867b0752092c13380fd031e01c434080450dfd2a5e25584b1095e1bcc0f984ad0dea10f42cc84a108dd2a560f9810d06f202ca549c4af0956077c23044e38b3a138a298c53104cd29be25884ab07f229bc2194a91821e02dc03d84d589c6167426a40858dd202143594a71895a12ac25886f5095e1bcc21d843d0dd2020c35940e394e2038a547c3f907e20bb2272c57909c92a3611780e489af138c2ce85728997132c26b40d181a2001251cc4af095a12ac22f846108a20d440e681b5064628e40d246b78d6e12bc255827704da07a41b2845e8d430ffc3c1469f896212b4255869f0d421bd2372c693095e12b422881c90e5a09ec139816f0d3e1b92543c38f15012a0e1c98a808d43106435046e5895a12ac25886f504f609cc0b786a108321cb234fc4b10956105420d869e8dbf12c425783f907ea0b5420546c1869a19f2357c2cf0531136e25884af02a21032267c4cf09b51a4e13d86af095612b437284b10dbe09cc0b786928d5f2a1c25586c10d5e12b437284b10dbe0494349c6bd0d251b8e25884af02961032360c4af09561b8c25686e5036a10f436084510f291b06139827b095612c436f84ad0dca105c0b586928d7f0a34541811e8b6713c42d984e08b17132c2c546bd882e1cb235cc4b1095e1034022840a8d6f12bc2558460875312c425783a908151a0e25884af081519f600b829c875312ac1d486830d6d0ea61d4867d0f2a0fe41f8855f095e12b422746ab80160a3233ec4ab095e1afc25686c107f20fc421d86b90abf0a4c17843a987f20fc417884ab095a1b0433e84af0d7e128414082930d7210ec1b883a908de1664263855f06751a0e25584b10d7a12b436084150e5919f625584b10d7a12b436084170d0612bc35f827b04e607dc0f9867d02ca1aaa545c2cf05e12a261b8846e8b6316cc2d84a85801a2a141484a87895e12c42064a858a8614140914a838a0615062b6854089cf133c2734a81842a28ea06ec05101b929fe1938559800215642c384ba94fb12bc255845e94f701440024a79871e0c9253bc199024a0552537c3eb060503360668004819f033c002472387ca29bc19d449b87ca126c2dc856e81d7045407546a98e421c8c13f46658a5e099a322c66500b6016432246658cca015c35445bb8b76099a53ac215035129ce267857a8b3713242cd4a7187ca13c42d9857094df15c4536c5b30abd15de266857707c929ae133849f0b7714b42dcc5bb0b7113762d384dc94d3268c1c889a094cf0c94064855709d316542744a65833208e40b2c12502c9298e08b80bb07ea09fa2a4c3270a921372530c5870a29297e0e0808694bb0b64513ca2702b102ee08b80ba94b70c9452cc2db14af144c2ab4a558ada16b2294c5bb0a51294e527841e893f128c24f4a518b6613c2527c4a9086e099c2c5858d0a6529361a1832e897b032427584bd0a960b72525c5570b5316542d445658b7615922bfc5a50afd29260e4812a89bf161c26f4a2b94560b72523c4c102b512de25b80008a3305d40ad44c5898a1462260c517097f000426084be948b0b74513815a89a7169c2694555802a00122a4c5a70aa9144e2ca85488973144c08f84b909fd14162628504948713f42874a418a76154a50dc0011436048a51fc1a714720c922adc56d0ab528f62c3855894770c9c0d48a398ab615b42914a37802a023251ac51d09fb169427e4a338372069a518c4af095a0d142274a2f8b0e1482516c2db145700042a48595096d28a6006811e838712bc25681c308a1288e511828c944f145c512c56d0a99288e2a3853b8b4a14ea510c4af09560d7c22f4a1f824228760008a1b89fa16942594a198b2a144a283c5a70a0d) (q (ReplayFast.packedGroup 6 0xa3a38cca2f0349193651382da8127196432680930bcd08b639681630e3104360088afa81c7043411680e295fb0d441934afb8292049a57cc3ff0efd1db6293876d07fe1d6a35fc00d0d7d2bde00684b895eb1dfc1ff875c944700345114af38a4a28ca578c4f10a292bbe157840a95d7156c2a08aea95db0ce41904aeb86720a3c55e832085db28a428182ed09fd2ba651282da95cf16c429a4ae58a56145a2c0c2df06661602571c38f064d0bb65128a1905ba0bb40ac4ae19432056a2b7c69308e60b6a132c1110ade15ac26584e300f2099405b4adf87620e72032c06504bd2b7600c829884bf097c083417f82fe01ba56dc01f00521f3a35ec1710d792b660ae81b515492b5e1738291154f0b6c1998aa695ab073409e4ad389820562568c14b02792b3e0b88acd839a153254dc1c10361064e11c819304fd0a26144853f0a260b641798a9b056d2b2e0948127036a05740d2852102ad2b260a981288b7716ec24e4ac78a260b6a379c6f30a2e148c2ce428985120ae415a8a9b86a22a6a562c5570aba2864292859c9587002c37f4ac182a60b242074abf86462af615c835105692aee0a5813a89f313e409f4ab98426153255bc00b0fc129261678a48956b002c00e84b695670b9c1484ab1896e1bfc2898628955f06a4556ca2f09752aae50e811e9553084c0d444138856104a553c385065d0b0617e82c105652a960ac8521034d2a8e15e82988c5318a416c4aa1867e0cba54fc34106592a760a7813a95370c8c2ab85530a2614ec16c862905112a6652c8326952f002c3d146ff8dfe0a320eac14f03aa04f254ac2b9052d2a3e0be814d829a04ea546c00d11192a2600487a894ef0b2c1774a738ab20c8a538c3330649299615b82b505e60ae4531ca2305b1298615e82b28da7050c3694a5589760ccc51e83229493004c14d4a3980421f2251ac0090cf11fbe15e82b48e870b9c438472f82c619ea0bfc06902fe01fa36fc6df03611c5605c800f00991c4600680090fdd1bfe29d80008deb05d40ab46f38032156c512839105b60c9416f833305391bbe00d84be8dd712fc29181a48dd3130c2a782d88dcb162c21b46df898a1b6610381588b3316642d884888d570b9c35546d58f8e002c48446d38012047a35ec1cd027d1ace2b686af85ba1a7e1a882f3056d1a0e1c882b3056a0bcc1a882dd14ae15b2340c2e70af70e442bd467b896e000450c84fd0aeb056409182070ae916962d2811e8cf3007425f4663830a04ea31cc301056512e609f813d02e2050425c45f58bea048c0e684ff027e28640b881568c6f0e442b682130aae28ec50c81cd02b605c409f462985720bcc15944b98972055a307c1b90beb069451a81228bbf084c29645db8a7e15cc21045a782ae16960a08171027516761098595834e05640da815d02551646119816a8b1b0ce4191441d890210d420e458782f2146c259458180320a722bec019025515ee52c856c8af30e4410982dd035214942a74575836a06c22b6c391064d14ae51282dc86d7043c1b540e1821a038212bc37304ad11be252846e88db129c236449d8946127224cc4a3093111ae253846a80f7044403d4077822201da05bc10f016d02ce08780b2816b043c05a4489894a122227dc57909f5130e29584c28a4b14ac29244ef8a5613ba276c56d09d915462c685508a37163428d44018b3a10022b3c59d0acd13ae2c384ea8ae716542c044d18b4e13421bdc5a506f515c62d28590880315f420043e58af60f922b7c57507c915ae2b983e48a6b15c41f245338ade0f921bdc56b06f5099e29a8266896714cc133400189660002261c4c3000112d625a800081f7042c07d4079822201e22d9c019053516ae00a8a488a6f080453b407f823201fa03ec11900f904160898104892b12b424a41038226040a083c113020d124e2568492892312b4248448f895a123a285c59d0a1514b60d4852102b114a613383e514e614da10dc267043614a429645618a5a099a29cc2670a7214da2a6c1a902b6148653085208a5f0c0415b40dd81fe0372293c4db0dbd13e60e681a889ef29542a644bb89760002279c3ff0f11110e241844289e3161c2d544d984e609b410f403f896212b401f86ed08ea1b3226bc39505b90bb623c82ec899b0fc413982ed07d609b410f839d09b2135c26684e18e2a0e5439944cd896212b426644d987e20fac1ce84ad0e2a1ccc1ca84c889af1c5410c8732899b1b3435e86d089931a1c23a869c898f016402d8646891b1b6c36c84170d15122e32285da84af04340fa80b683b307640d98257014d0c5618a83b307f910de254843688df08bc24543cb80261aba1d4c3e707d20bba1bac0150251039608883ad01c90dc61a2832e86d707e41bc83e509ae02ca176c3f907e209ec139816b05de027a15fc2bd0d0509f61818187086507de2c781f38af21362070c3af151a038424641ed80260afc14c41bd947203f6199844e81c316d4047c57909ed01ce03986370c520314307407380e6198c06086d2810b07140d84073818602fc33c407184320562022c2bf009100fe1f8803f07f20bba01fc1bd095612c401f8639095a1bd425786f3087610f4042403f895a12ac25886f5095e1bcc1fc827d04f609dc139826d007e023c022807f14c6177c2fa80710d261bfc01a86810dca1cbc21e86b314ca) (ReplayFast.packedGroup 6 0x128c13984730cb6176436886210bde0f3c1d784790322063c0c686cd0cfe070c202840708561b3c36186c706f200dc185805904c911e608a862107e609c424986d1075e08bc089865b079e0944251810914d6044c32d83cf022e17bc08c85d9094604240fa81f90cfe1b3c20286cd061a102421b86c30b1e0ddc2bb447580f2132c25942738226045423c847504e511ce089811508e609b6136866089c30b2434144db876e03aa26cc16302b113560f383ea86230ad418882b6899b290c09144b18a9e0b72257c51f0aae069c19281b5066602320fec253025607f409444ad86be0ada255c325149611fa250c113022e0d94054449b86720fe4576448d87fe1c6a22ec47108a110fe2718530840308bc24441fb840207ec09e432783820dd2137c393064d05b616482b282d305a4137816c8867009c17b86e8883706441868436883307e41bc80b509aa01e2172c2e105ca15aa206c39306490e0e1c1837d05690ff619183f994820a3a12dc2b708ba10ca0f1c1e3027d05261aa8322821b05240088abb0252043401cc13d04b607ec01c41ff83fe04f21fac3b5092509ee1e8827a87e32b9c24443eb830a04fa1a7c3b904d108e60938239025108ce1c78232867f054409d427b86fe09ea119c2dd14ae0c9a0fec1fd033208cc11143158232045c0088149008d0bb600a8115022e297a175c21d01a90b5600b8088857f045408b8088820b046408981170be2171402c85e8814b0d84196406b80da01ac1ed80a504ba0144082419f833e01fa13fc365056d09f611d849283270cfc0468089040602ea0a7c14f03ae04f201cc039032509ee01c831484d300e41fe4223807209fa110c22104d2088a13bc505145109ce585867684db0304313422d842a2b320e1c6a50d4e11cc35141bd8ab6164a0b3c525034d05561e78251093504463168669017e1b1207ec5f90c82030c31f403980721cca01ec17109f100e626d80fd02aa0b9c01c83f907e200f415f82eb095a0fac13d827302ce0444348816314420e6c0de875482ab12bc258840d04f6102c01e82c904ee00e40aa80fd057e136c1f883eb04e609b43a78a2115260e6c3b88767043a059c1c7821502c61a1a088c03904f600f426d80fd05ce120c08883f907e20afc175869308e60fac1398167091a28c41cd4111896212bc20582b9081a05043ac8b030d7d00e608886e301fa0fe41f8803d057e0bac25884af08160b2420684db095a0fd41f580390eee2884241839b069e1dc41c786db0dda1bc43738419087e1a7429b86b08073136c01e82bf096212bc205840d02820ae41fc83f105d603f43718111095a0fac17381c300721d8c5108483073606f43af41c387f20fc401e82bf05d612c4257840b0592136c25683eb0e122884241839b0e0a06f61c786da80730b9c00586ab003e14f429f84d10a2600ec01c856f096212bc25686dd0dc207e41bc830d032211b421b858b0b3d044601e86e303861ada07ec1bd0f2603f411681c302221daa116c4db0f260e3c1f883eb073600f415f877507f20bac1fa8795069e0ce439686d681fb1e4c01e82bf0eea12c4257840d02821d5c07e8503045a28a207ec4db095e12c4205803d05920afc3ba838f0e0e002c15c84ad0a822bac14780fd0f2906f6510803c822312bc25681bc813f0b741798afd056d00fe2d48a1902b2106c23f403d822200f404f84db07e20fac16a84d9073a09f40b883ff095a1e0c3c4874704320e54368815b007e145c20a8ae884fb12c4255827d05e610ca13ec09f05da09f435042ed89e6027a13ec4db013e044401e82d507e20fac1ce84d9095a0ffc3a38219072a1b4401f8417082a2972088c09f025a12c425583f907d609ec136827c807b027c26d803d025a12c4257827b04ee103420583ff028205543c187510f120b3c0b182ed0ed900f604f812d096212bc1f883eb04f609dc206840b02aa00f453d84d9073a09cc13d8167013e04b426d84b1095e12b425083f907e209dc206840b099a055435c82cf05d61cb411685d30bda1a2c34986850d1e1a443468111060a06441bc81f907860e8c12482290a51133625884af04f609dc206840b0086055216ac0510aa9027e399871d07f20fac39e830304f609cc16a86e30a4e059c04f84c980a2028204fc3f907e20bbc26d84ad07d609cc136821f073a027c27084c885ab12c4257840b081a0fe41f5873d0606136c1fa827b04e61d340a982d5003200140b5805109991c7638e86e304591cf639e871c8e9b1d8425884af08160ae4206814104f609dc3a6815502c60b3c583875a8e7b12c4257840d095610cc09c84608e0707440d244db8eba1cf43bf84db0e0600843718753001212c4257840d02821e340b18aaa8ebb12c425784ab0eba2bbc219475d8f1a1cf425884af081a1b8c15f81390ea61dbc0b18af68e7b12c425784ab04f609dc136875d14de05c457a8a7d14420d94206840b057e0b243c5873d0282055415c876f0e0600a40058461039a07a409b81c30a121e3c2a08a2694df29bc3ae84b1095610cc1808af894df09ec1368187096212ac5378433096212bc2558aef95de117a585c6d1017e18d2584c2150a99123625884ad09191cb613d827704e609b435482e70e592c1e17386be960b13f40904b0382c61e52580c39106492bfe006828c95f7166c2b54a278672))) (q (q (ReplayFast.packedGroup 6 0x19240b7811b024a18ec01a81f5028d015e08981190b9a04542ff827107e608043308495088e112432b864903e208ac13280e48063046408a808f018217240368623061a0644089805700e600c41e3805900eb127437285be80db044c08a805700e6128c0188119011e03042e483c708f2016408b80b5093a09b42de85c10b860e8c3cb859b00da132c202840301261842036c119022a172408481f906f211ac2bb8487060a14e430e818d0856185a02bc119022a023c06085c900b2044c03a86230852109c30b806d00ae1ce203ac115011e030423c80590226045c05684cb08b2115c03a861a815b046408a80c10b920c340c884a9078e11e40848379015a045413883f30746124c31340ad8aee00ce2c784368063046408a808f0182172423c80590226098c12880f501e2093412580730c2e186c21484590c46132c1868419006200d401984bf0c22142409c81370ec9023e0898115011e196c05986cd015a0944126807308521a8a056c115011e1884089865b01661b3405a8b0b045e0ebc08b85ef015a1b3c1bc81f9017e04642ec80590212044403983cf093a17042e185770a720c140c686c708561a8a088c1190bb2044c32d81090852109c35186c7031a0f34182852881ef166423540b3822e023c2f780ad0d9e02fc08a862102321764089865b021209c41f980b309262c2a059c19106f207e4117811101ee03cc13384e50165044611783af061a06441bc81f90a5203c41b540ad817e023c08b85ef022a188408c85d90226196c02c810904e20fcc08880ad03ea07ac0f8867f0d6a1ab420284590d9a01cc18683cf02ca12542048b0b0d860ebc1bb815482cb045c2f781150c42044c32d81090872112c22486c916160eac1b983f0817f016437d40ad811e070c08880ad022e17bc08a862102321764089865b00b2042413883f304f2099c332853109ca05942d8850b0d86063c33f803504ae1b2405f84951616100c1d7846f028e1b3408d841702de1a1a0c7c08f03860444056818e8387044c32d811504a2092c03984590d69044608a808f0c42044c32d827107e608ac11786ad02222c2a0c7c1170bde04642ec810904ce059420486c282cb13941bb8264817f10e42238b0b075e1222056c1190bb2063c0c8867f080a1b32047c0590232044c084811504e602b405f82270ba2023c1ef83e306da0ddc1bc86710cce19d40b2845700e6070c1218539031e064431e84070ce5090e08981f5081218f20e1c5c309390596089811504860924327845900e5023e08980ad017e04642e8822704e60454047863d006a063c0fa816500e6070c339830d1521070e08c81130ba2042421384290cda01b43238305098e091437c847482cb09cc0fa8119022602fc2e882270212128c12481c2811f044c05680bf0232174413980590212045413883f3048e023c13081eb03f207c432786750c961014339830d08b201cc22d8671079212742e0857708e604462248494811f02b405f8113022a023c12282490c8e10bc039408f815a02fc08c81130ba2023c0c681910c8e1094339408f815a02fc1238119022617441138273021214c427182650cce023c2048674811f02b405f81130222192c13981190ba2042412382270a62138c13382650cce101c339808f0a72158c2db827107e6059424a8439089a19bc1d580e48223042405680bf048e089c29884e304e6044405b40e5816e039419d803100661bfa0b2c0ad044e02fc02c8113022a09c413c84730cee11bc244843d082e192c0b280fc84cb00dc05b4247822612a42538673080a19d2088c113015a02fc13883f3022212942498676822302b408980bf04e604642e880310066130c2a180370cce06d4113805902120454133808f01ca0444123866f05160a4c3bd4247822a045c199808a838700d40c7843f016d02b608a80ad0c6a02d61f98271092502b608981150c0e091c1398229015a18cc0fc8379094a045408c85cb00b2044c084846d0b2e168c2dc8539031a064430c86310852126403940ad84e601643cb81150232172c08980ad0c62105420b81110c2a02d43858037006a18ac2048612816b0fec1f98a8b023209c413c8117009e054c0b740ad822a04642e58117080a100c3098093809e00d43854075815a02443a2405980b2070c22c845700ea08640898117015a0fcc13884930cb61b4436586b501321cfc24184710e8101d61f982710926044c0848117070e0e4c1c6826508f209b42528075018212cc049865906da15ac2b3835680eb12940898117015a046408481150bfe172430d861f012207ac125836d06ae1cfc2b48565090a139c2b0853300ea02d2132c113022a11da0e1c05907e609c42498113022a070c1328477818a030c23b860c84cb046408a84cb04ca12cc06085c9061a0c1431184270c390996132847889e7046408985cd03221972265c113022a197c060862484db044c08a826c8967046408985cd061a0c1432e84270ca911e60898115022e178c06085e684cb0e341c3810904c9070e02c83f304e2124c10c81c288e702fc1d7867684e7044c08a81170bd602fc2f24265894e07e41bc8afb08d9070e08c81130212045408b865b0bb21b4431085ef0d9e12941d781f906f211b42cf85a10b16106c36684270d8e0f34182857680b30fcc13884930232044c08a811700e6) (ReplayFast.packedGroup 6 0x14ba1b9c02506e5059619c81648877084c1c8863706a20adc17985790d7a29120b3c1b902ce093a21bc35104dd10d62608518807b084c01e442f804a130a215c1d10dd510a6109842783a22aba212c35f14c9094e1298378883305d420bc16302ad1056282852502dd104e0a08b0484a70b9c1294405804612fa201c2b90d050e8e1d181a881b3036414843f1872215742a786b286c70d8c17f82b686e712fc1b943e785ce0a220cfc19f01e90f9628d84f4808714bc180818507d6198c035804305650f8e064809903510f8627580c887bf073455c43cf81de299a1e6c4c3049f15742a1824e86b7008c26142c5858a0d6c15a41f186b607c21e4c2f7063612c21e3c56d054e0b721e2c3550ad90f0e10a815a87830ce405a43bb872229641d7c33916010eb60a886628557079c25c42a585560a941fe4075833a01d20a3c1b9028d0e960b8833e874703242768522874307341f5439f804200ac3e9438d804e0e1e25f814687071204113428b80420a2a1c0c5170a4600f601e815a86f3058c28185170b4e28a21b9c5170de90db60b8805882cf084c0b3436b92be084c4e64359804e12fa1abc1d103510cee1aa802b14fd0c861098a330a42136218dc02709850c1610981588487079c12142f182a209ca163c2130587054409e8acf02750abe1aa8a808527008415d8ac2851700ac3e5427d86aa29fa139c1e7027909b629285ae84cf00ac1aa80b081670e440594265855a130c2a24263804200ac3e842618ab20c8212bc3d315bd094e2a08a250c522bfa0cfc16d02a204ec09e845b033d09462a0855b049f2afc147424b8a82289456b424985ce2ac2123c1631435080e10183810175037e06f80c68487058c25c423f805612fa117c39114b508ae0a4800b05760fe2114c48308fd089e09184210ae613fa112caad034d08060f281f9830604fa0fac21302c612e40e6852c818b084c06241f382a204f20dec253037907c616382b483d70d641c1832c8387084c0d341bd84aa04fa043c117022a021a0cfc2af0825063e09087190a0106360b88ae082fb125c230416f837204e20b2c391042628fa0aac39105b5051e2818523027304840a08ad5034904960ef81ae822315742a1832305460a3a086c2c3056502c6261855d0ad900ee058803a82130bcc0b640fd876209a207bc4fd0a3a28ca061c0c3034903d616482b481e30e4451640e583721c0a071c38f01c32acc17380d9958e14fa062c163099a1362061c1cd08c503060dc80b6817f06f422240b7842e0e4c51f40b580560d5453940b38ab20c92056c3ad01c5024e11780e0811f005c1a6829a80f70c5408640778636067a03ac31300f901ce11f83bb092501b61d083e7073d016e0be813e80b3079c09f405783c206ba027c365056900de0898117015100c6089811501b200c4389403582a6049a019c471081500c608c8113022a01640478031018a030c2e380330c1206441868035006e01cc1248074806f00d408a808f0062031408c81130186171c0198609061a12a4084827107e600dc20d858f0aee0e8c249860c806f045408981170bc20db41bc860508ae182a01ac115011e00c406180c502260fcc01a8229044a183413e85fc806b00c404780c50186044c08a83c500e60f0c30184310bf6091408b85e10782181422b860b03f204642e380330c120c340c88109149d00ce047803101860314089811500660f141e18073084e180a019c08f0062031406180570066044c08a80b50c1a0e8c25281190b8e045c2f0805902120f9427380350c0200dc02d860b080a013c385405b8226045c08a85e103f202da01ac0570226045408c85c7022e178420184070c1617dc0fc8035016d015e0898117022a17841bb83790c02100c30540338062044c04780c50186045405a860d0452129408c85c7022e178402c810907c20c1418586030c02109c215840300e617ec3058249031a07e42dd4031811e016408c81130212045413883f308f200c42ff85cd017e00cc26581f900ae0f8418683050cba1954213842b092601cc321826d049e063411785ba80af023c23c803309960de40fc80bf0226045401885ff074a04642e6810900b601cc1e283e509ce015c13280930ca200d4203863a80b702fc04784790066132c1bc8113022a00c42ff83a5021201ec1f284cf023217340368655015a10a4321818d00b601da056c113006202fc04784790066132c1bc81150bfe0e94084807b0aee163c32e84f3086d024e27380b680f700c4089808f07861954036c42700af00c4089865d011e11e401984cb06f207e408a85ff074a04642e68059016a106c1368589045e16c407b846f087610f420a84170cae1924329809301f900ce05f81130062023c08a806d0066015c1e083c50cb2115c0394033822600c4047847906ee194420184f30226197403681190b9a102431d803500f607cc019406d822604642e6830d06161974201865080af023c0898115006217fc1d281190b9a11e408485770a6a0f942da850d14a229b427380570cba1014201863b0ca207d41324057811e044c08a80310bfe0e9408c85cd08f2016413883fb07e610d40c8805708721254136846f082a105c32980fd00da195c049864903e209942af8650812709c41fd83f304f205bc17881250526103a036c1130232173413882790882)) (q (ReplayFast.packedGroup 6 0xd1c1a482688387096410f41bf870a0dc20dbc1df00b5059624883f502ca124a0cec237043d01fe0ce807e831b086410a893a820709740558102831306244b0849d13f106260c18a05072a258a0c1c391071e25a20bec025097d059619e832e82ab074c0df81ae8253060c0f140f3868a114a078c0f11292250c1c7894081e329a41ca8393133d03ae00c812881930ecc1ce40c586c20784057409d8a920272061c3bf01d5030614d829d04f60cba05bc29b05320df41a74093894a024a022c013008902d61a882b9056102c61998448812b05d42a64043816a002c00680b100860d5405b80c1029604f404a8aba818318dc3f440b58086030411f80b50a460ccc22981b503850306021826700560d5405a8a7f06720e4c50940b7858e02c602180b1000e002c1ff80b70186054c06040c38fe22b141e240c1800e04a409381b502ba084c0d3851f14320c1205bc3ff001a0d544be8681130102ce006885c8163010c058843900560d5405a8a7f06660e4c25940b18086099c1e080c4813328743694097958a0eba04ac17107bd010e02180970876025c02180950162002c0598099018202dc06083910ada0c941a8833301ea114c0e487ea816f155c2ae8a190a2614941c880b681830e4416040b38086025c058809507220ebc2ab855d1432144c29280b3016f002c16e82f302da13343f540b3875e1574292821706ae02da04cc0991386074424a40998722085c04c828702aa152c2758a2f147a032425381a88133026454181d110f502c604a839107f202c4059833308a609b40da842b0392260a058c0c10852270a04ac391001a03c404a847101660ccc229826d036a10ac07987f5003a121406180b081e703d416483510822104c2b640b382fa02cc014801d09c21fd2078c00d07f102560068095066e0cd4060879b0f32270c01481d1084e10ac05884bf041a08240db835106a6140c28480f5103e050c369813703120b8407840c18722085c21383e309c21fca04ac391064a02cc2ab855d005213a429280951385025e02183910182059409680970016133c10b80b7079e227a05bc391042e0ce41d783bb0956026405b8a670aa60a14252843d1506042c079809106f61004172409782ca0e440c6809705660ccc229826d03922672159c17d01660074267418d87220ce41d780b30aae157400e84e90a4a0254267416587220594003800b031a0acc160c17d066609b2159c3e51339063644f8339075e1574292818d0352085c450418d83a2137c4dc416587220b041598339075e02cc2ab855d005213a42928095137103060218391001a03040b28097058a0ccc22981b504da084c1f181a71026147c0a8818d02750b161c883250426128c31b40c386a2148c06140979416085c1f1881102a204f40e68a830352148c2768097097d030600680c105660b061c882c10666114c0da842b137209b610b826c858305f416040c1801a0ce406082c1816600a44dc42b3941611444db41678672059a062c4291379010e15989ff0f2211f45098497085226fc16282c106c628441348043049e0ccc229834b036a03144d0404386b6130c00e8042892f003400589a1103207241bac15306e911f619c847d0a46125c4df8213035228cc0e68ad11341125e0e88aa888fb156c191835101ea121440c42b3842e0e4c15983cf879e05f623882170726103405b85570aba06d42d4852508ba06a424081cd02fa11f21e7c33304d90ace26c82b3092e0ce445342b3842e0acc19c89bd03a22a0c0d483510a4603d424288168567085c1c9840d079e157429281a903a226f446583010a5e05b415983510fe20ae4005849a89b3085c4fe84d90672103405b855d036a14940d4837503a2052c4d944df842e10342ae85250352074443944d9932a03044fe43cf842e0e4c1e744b3897628bc259426d88a612c40da8481034e09b423f44cf933a01ec40940998726085c206855d0a4a06a404c8a66899b001c2ce4095842e02521fec00d07f9132e25f8378898f28645178594830307940c0813e8983058c1c782e70c9912ce1098429034e11244e143e583922b24409404187ca0102258c471089d111651784f1088a069a253c09904dd1116222847e8947155c2ae84e9012e130a24ec39313fd104e20985528933007c3de40439032010c4784497881a156c01e4415801a0ce420a824e892b0e4410985790d3e28ea244c01f001611da215c0290855121e10a8426890b002c33c44278052109a214c029085100f6291851700790f8e00e8ab5097629fc2748a2f07c511e61c78477898629fc2a786ae88eb00a453f42e185c214a2239c215155d11be1c78215148905960dc816481830ce40604403826206a21fcc40307f110d6012821508690fe619c83f9075d0d2e0e4834a88db050c3ef4097812e03220fac00d03e90d2e1a5845288bf117c25d446b82c6177a228c02903a21142224c1b508a50f8601180ef07c212ea1c1c1b50705101e18086630892101c159445f89be027222dc467085a0ada22cc175097e2b2c2848141026d114e238845288af11c422f4451842e2aba226c5170a3101ce238812b08a601cc228424980520922211c16d08462b02225c30102d900e655d814b025200e40934095819202540d444498602061412d83ea888f0b9c5324445890206d422a443f86ca) (ReplayFast.packedGroup 6 0x224046403385ce2acc1468333057200ca081c36504fe02a405c83dd020504160f380ae815b0054056404d8026013201ac3e9006901f6082807c80ef0d3403b40fd839203f2122c00d051d08ee238844f0476114a10dc00d02c6140c28b8a29024605640ab81ef031606e40dd824504350ac61098a46812b074404a42ad87fe2272152c16310cd0a761718a4e806712c420e8032850b153c262854709fa058c2ba41e583c2116a061c4c30a8a153c061811083af07940eb806881130224196427b801e29ea138c33904db0a94261811084d7072451b40038172000a024c0090ddd000e001804884af0c1c1d3825684d322940b1886484c30ef424940ad815a2a6a040c1e7010202aa12fc2e714460b6a12dc017015b070405681ae84b30d0414b8285053507f615d800b00420ab416e8351070a0a3c199832a83db0e640fe410f803200e2083c2ff020d042e0e280568137043c085802b06aa12d426e809a83d707140d74125838a04920efc391144a156c1e341b7801a2a5a075c00d01d62a5a0aac2db09ee08a209fc215154903ae00380388097054402540cd87ae097a061c2ad063e0b7205bc155024a077c0db81b303d604fa022c35f008901f61ec80b680c3004c07a8a4903da05b41be83b907b20414048404b82760b3c00983cb00960c64002806100f9020e3f78a61057a0f6412c407788aa005c0d8808d046e0334061406b860201ac03b825a809b03ac02680830b65096600b829905360c3c06a42038a060a5206cc38501b1065e1cb8aa08113080c0444045808a0cc203ec19700f902d619c8323016a0a3a0fbc37f012101e620d81f700f1095e1b782830e450956166829a80f30c3403c422390c6058c44e41fd86ba0cc20f5c23104aa01a20f4ca2f147a13c40d38325088211fa035c30100d614ba03fc31300fd029e07f80a683a7058c20f410785fa0242081c103020d06ae0068ab283230b24027417f90c20b9c432411982c625ca08bc3ff10c501e60c880788063005c1a1803081a3079c1b080a5015602bc198808101a1034e0628361006e034c198411587ae0f6c198411383ce0d9415b82b5027e04f4204843108c902a605c80a8820b0c3c165829882030cb412b833081fb005405640f985ee08ca018c031065903060d981af037a08c403440318062030205bc031016d035601881d2807300c401c40ad806207f2048c03104d101a6018822280bb0ce406c40478672296a022c031056e0f4c188832d03d603f201bc1e1036500d6028810102fd00c6023870d0062011c12c826d017a00d4159803707ee0fb408c811507f61c9437b805d01f20114394836706aa130c14e83030e4e151408282f708660ab434a862f0bba0c2c1bb80ac80bb01a40f480310e4a011c159803707ee0fb408983fb0e520d9c1aa83030e4e0bdc335403180ba0a7c0188727071e1cc202ec06903d21ca2023c26d00a2044c08a80d704da0e1413d8031808e00d4261803100ba15740348115022e005c0f4878114e2022202ec06906a21fba018c031008b07a40344031822e01a408c803707da0fdc0188367008a0fcc1cd826d0226045406b82b10006035415f83330e5200d4130403187da0fcc1cd803104e209ac10e81170be60acc089867101221aec01881ab00b909d617b82d8841b06d42be4127871e0b6a02ec12700d100d602e80690e2e002410686fc8023004401a40d581aa0aca104c171040e291a023c2b300521c6c12c82090566007437e80030232045c02342598566008c38640d5803a008c3804087872a0f82034c72101aa021c13a825900d21c3213dc05104121232034c119022609b43938051056201a4033838505e605c45224275801a09d212cc2b306b6153c398872704f6096416d427b8e4e150c2a7838f0e522b5c39540d5810e035413ac2ed0e2d0356103803101aa1c840018385022a045c006872701120ccc06c825985ce1caa06ac113022a081c06a871304321cc20e5c2f31455021e38f825904e209ac10e82750226045413680d504f6000c04381b503961c34390873105aa08540d386fd0a3e0c5450c85190e350966136827b05661c3438f87210e62008c163800d04b21c5a163c215056612fc16342d78d7a29d216ac2150566121400582c78a2e148c213815b14ea1af438d42c586662a52159c0370e1d049e00b8086806f00dc093871e8563044c08a82c4841b004c167820c852b0034090427b80a209ea0f4c115022e0d0c16a403783d20d8401b4285852a0cba13cca3300122ab20f4c1a10509061e15e829a80bb0bb402e82b0824f044c08b82b280bb0bb41f9827107f60a74001826d05de014409383ed022609e41358117050a0874018814b030e0b1c18181e9015201720f4c115022e0ca4044405d84ea09ac0f48463006a102456e805d04ea09c413c826b0dfa1c9415d86a880bb017438642c784ea09ac250835f03d2116a162c05101ad0b0616b8a7e8567078405342b184f609b61f6827107e609ac136429d84e209e40b5428587da09c41f9826b043a0e6c018427b82260454138826b05d509b610f839d006109765728156808f05440234099803e026212cc0150392021a02ec11902260172106c119022e012202ec645041a175c02e85ce841b0464089848a84130464089818500cd078e52186f4813f156c512809e83a7)))) (q (q (q (ReplayFast.packedGroup 6 0x2451a85030a4604040b7897681e7241c47f80f300961f12064c125009604a410a80c9005600c43ee8279020225ba094c03112e103264b187db0192007413c8966824b241c48088ff042a012c06487c5120a008413c410d809e02dc42740af842a089a032c5030a2e0a3202dc023009e215402c811502e20194057805b021a0494094817b009601640b887df08de0bdc26a87b882f703cc42d412992d20a940c183c30a2e14542ad81e914f2259c1998444824b258c092804b0fb904960798970821b016c42740af80ca01640b88949128624fc057810d08dd02be05b893a80cb01640f3827f015e0f740324111842a002410d40f3842a002401081e280bb020c011c85102f6003401180f3009e02dc088800d09aa061402e833f005607da088c111033a01760a78a8f00ba075c0fc8068822309cc02c81d5025206540a8806900ba008401387b880bb130c0888333067208ec4a9820312ed008e079804f10aa05ec006802312ca060c173805d12ce04944b482a50981008e42a804f02f6003408981c3080e06340118ab105ce21620bdc28501e505360bd814c84930aec0614227803600240f141c384a6240a0c6c253118903ce42b818d12be24f40e1894b12b60acc14181b501e6257210dc01d03c507de01087c4831b013c42a8115031a07dc0e1800d106e00ac15b895112ea0c340f14203842a078a0fbc04510aa02dc19a41e388e6076e35e8a46831b013c0228855129224fc18981c3127606340ed82c301d5076e15b8944838702dc027419d8056009c45a411586c2045208cc24b06f1040e0dc838c81c7056405fcaf10451013e027884c8113005c1a18a4d014a0cb4044835d0205013e02780e307fe215408c80bf030625a44b2816301321f6c0a1ca49060e0f2a05fc04f01c60ffc42a811900c20a643ef80bf0131046642a8949053224fa080c6c1069a08ec13084b081c7013c1ff80311286258c03082bd0fba18e40a18009118625b40b181e3023d03261a080c909620b2c54f832f076a07da05fc16312e9013e0808855009e24f44af829712b6058c04c87d900af05b418280f4809f040402b828510aa038c19b800d02320e3c0278249067a02fa027c00d04fe013c17982b9087e0b742a3854f0a76289c21788c6823300344aa8977037210ac483836501ea11b410140e3850a215419b8855001a02d419480bf861a25442138902816b09fc1b2842d08ad015e142800d10aa02d40ce81db071e046419c805701c60b94113827d12c9015e02b803703c206d411881c308ce11841a88469017d04661ff8966816b00340f280b5071e1d243a58975120e0cac4bb8029097e086a05ac1e5001a06741a38227005228ac33d84c305e604642ae85430169089e48189050906089a1a3c97512ee0cf6173805c86570ca44ba42cd8ab229e2142c31d10aa03c44a48285127625141738047128e063416d854b147a29c42224285928a0b9c023819d128d0406142895902020a5a142c855050a250c4b882cd12d907961b281e4859b058c166896f0506120c113894e850b2154142804506560cde1ff833592d225944a6816305060b344b3432b90aa0ffc0d88964850b0a1442a41db87fe25a2080c35f020212b20cec085038a07ac22e81db03390926006897304922412194c163059904be0068a1f025e1baa172c029005a23fa062c36101890a164a2828505ce0d7c07a842500161f5a166c2e7001a0b9419982cd150a12040da845c8617058c04c429787fe255a142c3ff127d09de013830a84b30b7c33e40c98682096454f829707a203220d8c16305ce00341428aa7036102ae0b18277036500ee055814100750946199824e84070ce400681b904a2080a192c1c9069a114a12dc25b1535045605281e70662119c1ea8ade818b0cc4196811501890c5615d824482070edc1ce40a9802a00e2031c36504fe040c03180a8862700ac010802d11fa1f5c1788938821b0bdc26a88c0820f0244083810c800f001c23b431195e615720fbc3d103ed0c3e0b18886861b0c3410a821312e90c364f2821912a10c2e17b826485330e3c15e80170532061e0c3830785be0ccc16d8a5714f10c161a882f30465045608a8ade815f0d94057430393be120c4ed42a5854a084c10c89d6854b253410a896883330a9445540df83321642046c0df01190c061998a7883f70b7c199867c81b302941b0833301b20cc20d9c54f03f502660048098835f06cc11881ae85ff003443342fd86d6086410a894a812b085404a42ef95122182176c86b06722182175c2bd0c71089e0b1800d05ce089c14881b50dbe1612172c453070612c2148c2e7084106c61488a850a7e06d450c86d9036104fe0ae81b5027d0b8e4c48941133e010c48642e192d624cc4ed8043141902fe19c80bf0b190b66547806885af0ffc44642d5804620ca166c1ab05ce176a163c025005a20b203bc1c500ed0a0e0dc82b283bb030c141811080b7077402d42b7896e130c28981fb8a862b5a037c05100dd03064268051104d016e02d80c103f606ba04fc38f013e145c29182d707850ad600487a6840b081401482b4840b081445b801f0f6d08160128023056d07fe10281fe857f0afc4f1839513b10afe1c8839313bd0ade00d87c8856b008c00e87ba8567058c09f428f80121f32146c5a5082d08be16f822e8113) (ReplayFast.packedGroup 6 0xc3c25c407f897e0192037c36d123901b6004807e80d30034004880480830b9c149403f941e011c4f14035806a00fc0118041016e0fac0e6888508d622aa020c035007e008c1f581cd016e268c10c898b033214b201fc407016e00d4036818507d6088401181cd007e01a40c482a50d462284020888080d301a401f803500460fac0e68221030a01b403784d50726003419d883d042e0104351406f80d200fc01a802309aa0274037800d04ce20f204ec06f13bd022e01e807f804212fa034c0b7080e01fc01a806900da008c1c983eb039a061411082190d460104441888110fe135441e826700960ad2020c21907260154096803d074614b4276855b049a05840af80c7081a05e41d5804080ff00d4011888b00df22a406e88a080d3101c01fc03500d20fac26a81cd01e2008c0378193007d01be4ca8989055e243201fc03f130d01a64ce894907d6079c0cf4035816e00d2033c167131500d620383ad0069014610a82c2806b00d4442803500a20284033817d115e226c131820280cf03fc0c28066806b101c01a401d9326242400e87e4806b0eb402880a1006a22040fc818500ce03b426a828b07d6073441e835508bd00d61d68069070a0144050803509aa06141f5866300ce07340a080ed019601fc0da81a50a46147427e806f01160a54446408b931e1f9c242890a80df05f404e818f00dd01fe1cd83ef076202ec045406f922202f4239406980a2028405a817d00de01fc0c283eb0cc62a740e68141031e06d40dc889f030201440a6845d00d208dc12080da80ff26743f3801d121501be03780510302028405a817d029a053c03480e701b6081c118823708ba0fac33181cd028206a40c7852303720e7c25f406f80a2028405a817d017a0fac0e68aad0352081c06d80e7151e075a01ac3d30069019e028806f00ce01fc09d403f842a29d4291851f144a0b6c01f89988327217c0c98838833f26344d0891103270d5431b40dd83be00f205ac0ff00a202d406e4191871e29d41018a870a460aa4295417f840600843cf40d7804200ac3ea409d80560d5404e40b581ae08d405a4167808e267a086c01f08ed04260f68090820f130c082c5450a9e150c0fe40cd86c2016407480cd020902061b08081014903d601084b504ca00ee268835103ce00ec13940e986c20cc205ec02100561f1a05ac1bd0439028e0b8822c808f011443380a3008e01140cc8045013221da051c083008a028c12988908147011445540478342011c043c0450f5d003e007888300eb003c02180f502da0d4417982331115010e0228884801f108c001c061008e2194023804310aa01d4001800d010e003c53d882e810f10d44544003800601d6023819f10e9011e03084230086011c04380a3016a01d407a816d06a20bcc119827b106901d60ba807510da04242374075801a01d2051c423010e011c02282ff115e085421381911089021e2118047000702f444b800f14f6021c001883e810f085404a81f7084d011e0cf80a3017a03a443e838f042a08bc43c864d008e05740b1887b0b56021a074c04510ed02f602180b58846008a051c19f10e1021e00781f110da0e3c10a8363020e03a4257851300c70b6c0bf886880bb0b54423404380c2010c02e88828087010c031842300ba02f4022819105c5018e021805d010d010e0218063001a084c0518093826a04cc2a6406380c6017405e89f105fa03d41a8809304de0c444f7409380ba010c049844b11b9024e10d80b5124d010e0318093008600340b340438086017405a819f1379010e031804300ba02f4022891703ea0b82049c05d033e26b2043c4231321018e030804500ba27644f5819f1376018c211899e80c701140068a0f08a20644498405d80c2112c21180450496017415f819f09c201144c589a911aa0034086405d8496067c27080bd008a01744bf88c91346064c031890e80bb003402e8395042e021c13f836505e6111c16e854b09d628bc27880c71466024c23f4087842e00340228087119a109c45e4087872a0034022808712320436012810c80bb003402288f500ba2702125c19f09c202f402289f511be27244d7819300c624a20c9c1d1032508be3a18878844f058c03841ff82c61ffa05dc1ff0175086e4e3809513e1014e00587ac800b014c00241cb839621fa106c28f0da906760ce887083f307e4006800b0fc507e64c280090fed0656388819483ef2094006882a83ab2094004879c8397002c3d341c38fda002c4d341a38f6a002c44b419d801603ac3d24195956e25e20c9c0ef042e0e541d1418d89060a4200ec01d0405060e2918517042a05640d3815d041905ee1738a6280cb058c03240d387de05ea062c0d3018905f60db82ee82f703a40c9401380a2004a08ec3ff1135028e10984bf0562148c201404f8372013a03ac175004a05f41b98a470a1204bc08e81a3026d000e051816d0592000c03a871482530ffc4404125801a21fa091c00d05ad04360e5816c81ef0bcc12e40f380c20b3c0478a02811b0f2c0468a4881930e441e4408d866608ba031c063014501760be82130899016e199831f0119013e07b81228027004c00240238046013c42a805b1096017408680c901e6012c092838f025200ac1aa827d01f22a1c00483a10f7104a610a804b0fb6007413c810112cd049602580f30fbe)) (q (ReplayFast.packedGroup 6 0xf0a01fc0d504aa024201ec03300770114431403380020ffc42e400390ba000605b80030002217a001c001104a000c000803b007a03ac028800110d9000e0008033000500f64c98215058605f201dc03100060004433886505ee21b407c8355107201640b8846e8067009c101886c800300ec000803302490006000803b0066014405e403b807a00ec019882b105e0464419403d80760004001803d11aa236c469838f067600fa01ec03d00760004001804900a223d2024c1f3039a20bc0c8827111f60ca447c403f85e222e201ec03b006620aa01dc03d0076000c019803f004e0d64281852302de012417b8a2b070a0dc41018a168093080c508403f807e01fc013820313ed00ee01d803d80660004001803d110e00fe01384ca807b272c0b183590a2e0e940ab403b800600cc000803b007a009c1ac84c30a9e09d401f82e70406285201fc06513e500f64f580a1141900ee01384c30a9e00ec01e82f703ba09d201ec4cb114900ee01383590a46140c0b784c30a9e15742c1851700760bdc13a8a2b0712019404f809b02a209cc495403b93da0e9420b40338096000600082b5006605f400040338002002408087b10f6a0a0c3d94001807620a40008003004e00ec01f82f700661e9c01e8107139500f6000803b000600fc3d3808b10fd00ce17b8027006600f44e5824913c100f617b808b139227341c782dd0676153c51284c500dd00ce3fb87ff0ffa0b9c13a85470a7615fc0d5803306722002000c101007a000400b80d10686034c33e8a77053500fe01d8882807b00ec4428003007a00ec17b803f009201b40f3809c80db249449089230e76120c1c7816305ba038c12e8547041608440b984fd0afe047c05d841f028a0a7201fc7ff048600fa024c027097610cc51e82df00e100fe40187cb06aa08ca01ec03b13b600ec442803b000627741818163007a0aac48f403d86b615742c2814903f602ea01dc03b007e00f4001804900ce1e74418802100da01a4471406d80420aec0618293054e0b0201dc03d0076019e1a280ae807700fc01e800300921efc47588dd00760ccc229823b0402071c16c403b85760084115824507fa22ec01d853c807f00f40018067007e0bdc01381bf145500fe01e80670006009c01884c306b2150c291803f00d902be238844f04760592033c003007a019c05782f7004e1ba416f86c1004e080c40e8a15011627d2057c02709860bdc515838f07121ba416f855d08720774360877d0ef2202c04d892d01ea0a8c12b832281370d5404d814904ae09da04fc4a9094a074c3b9407186aa0524162827680cf000c013806680db027c4f8824501620e1a033c8a9042a09a45694049820200f6024803d0002000c0368071037217d40b180d111f20854519852300ce12fa038c7c1004223dc15b803111c101b647788f1050623b2024c0030206000c01e8049004e0bdc5158385149a009c17b84c3112a0414101881e807b000c01e882f00e201b43ce40718f8223cc01088fb00d312ec51e838f15c60a9c515404980060d64291850302de229a01ec0030206000c45382f7004e28ac459838f1159000601e82b5007a213c01e800300021ef401084b71432236c11388d68003000401e8003015e0c6c1ac854f0a2e00c405a816300e2273419489de800300f400180490f7a008409684b71432000427e88d90e6a1cdc03488d6809300f400180c7009202ba045c2f7057605ea024c31b0a8a153c2a180c901160bdc02481fd1399022e06483590a2e140c18d85850a86009c3b489dd138e0a4c18a808b13b5032618d854f0ff6012440140c7811202ba05ac9db00922792057c03d0006220c06488848117058c123841705d2047c0f781bb088205cc0bb8a5280ff009c03f406982c6091c0ac8157023e07bc0dd820f0316161a01ec03d011601a40ea408b807a00243d04069807a00340018213015e022c018806906e20bdc1c28a45097a05c40778059041902be004800d015e20241908806815f00c4045c0c701ba032a01ec03d104600f4001808b0f3900f6001802306b200f2033c23f00cd01b60368146813f206415d89f080cf00843db404985ee135a001c00310c6000c42f804500060124033809f10c90126001886c807f08540ed8a748007000c4408003105a00fc028803f000602bc3d5403f9142000e00188290006011444280b50036222c00782b508f2220a001c03f0092000c3ce811102262082024c835007f0114001803f0092011c0578814809300fc057803f042a000c024800d0702044c202879e8093027c0418804807f000c022803f01b6003420a87b50036012426185030a46093c09c8333036a035a06dc0db00120124041806513ed036e00180831015035e22988b2816b003c3d340ab84f2281a00ec035003a02d406b80db0cc60504092887f0156221a06dc01d10bd035e0188034816b220c00ec185067e007410a80b50056036c0be81e2816b00d404080db02fa05fa00ec185067e00d400e808101ae039c06d817d016a22c2073c7d5001212fc0328936817b003444b4081822a020453d401d830a0cfc26a80bd01b605f400e80e709aa02f443282b70069039e10189a481b700d42648088819700243d640c780121eba05dc163084102d611f8064814300340b18379097208fc0f3893080df0de40378416813b) (ReplayFast.packedGroup 6 0x68400787a480e300f4022897a80d70b9c54c8abd04bd014e029802b14710196005808a80bb058c43c4059816e014441340438086016402180010026233a02cc019000a00e4467404391c2010c46780050006003447d804980b2001a021c0a90001009606880cc803f009400f812d0092112c0214025804a01cc007802903ca22fa028c1a1000d0126007843f0091010e0d0805d0fe900fe0c1838f00fd00de0068862800f0174441803700d6017400380430012007c23b838f1115001e02e8037001e01ac40180450ffa00fc1c7800500e201943de800700a207e40ff837280e3011400787fd000a14bc175843f06a207e423a87ca80bb01dc035803700e2003404381e5012201744588479114902460b1872f06e600a44104087808a0014418819906e501c603880870012007c002809902c609a423c88b0810f021c038c07100261ea44478893112e20ac0b6838f02c605d407b407780ee00dc035852f06a2021c004801f000a026453f872f04d20e3c4584087808a00140cc809880ef01ac01b80770896021c31c82b90f5a1ed41c7825f0f61021e22582eb0f5101de01b844b010d01c602287af008a0184448406b800a217c01b80050006112c03b8005000606dc048801f00e207ac042820900d501c60028865008a0014038828105da0f9c4344091800a1e8a03bc00500060bac4304071800a219a01bc3ff11020ffc44c807107fe01e401b8329113900de048801f00520b1c3d5884103c200dc05c81af00ed0246048800d1136227c450889906720b32048c0c5001a2104014872f113901e61ff800510c501de0ec80a7043d01960128498805b00b401288e480a700b456d4049803e00a43ea4033872a014a002c0ad00660114009806507fe00144e289e90023004409f8374800b0ffc032803300ae011400289d713aa00444e9815d139e06341738585009213144a686f504f620a2002c3ff00ca00cc022800504f60a940088ad906e900160328033002a054c008823900f201dc0024079833605aa03bc40f05a20b4c0cb810880cb00cc022801307fe22341ff8033008a01943fc801f0016274c15b89ce80cb00cc03b83ff008a019403c87cf090e204a03cc3ff008a007c44c82b7125e121c504407787fe0114032807707fe011444c82e701b101de1ff80451139015e03b85ab06e2015c11e84da80ef00541b880cf00ad01ce012801f0f8501c61ff80131119019600587aa80c712ec25b8215098d00ce01981c9002a01ca029c2e702a900ce0568032809308641ca864c806700cc44483ff0066012444280130672220c4458881001e072c3d3801f059900ce02483ff006622b445388b3113e0e3c00784890f6500ce02483ff00a6226c457800f0066016610a8093042a11cc0988a4680a70054009812d0672014c04b80591142216c031800f14f621240d18205106a074422c406386720164450843f0672016441a802500c5016610a838f14f207a42ae85150a4a01641e140639142003c0d183cc80a72264454800f042a014c2138435108610fc417404980260ffc02489c5139a271c4e4800f071e1fdc0e5810c80930ffc024801500262234448889714f6214456280628093004c44a8013111e224444b80491055017e1c280e880af0d14135403f801e1fea019c00b0f5d004e01880130236015c03840138066020c02f803f07fe004c50489fb00ca2802009c01313a2281414180f280270b3c047807907960b7c0468023002601dc20c8517144a049c450403f8066020c02f83ff007e274c4078a090202085400f80aa807f0404185803e80f3273c4ff828313f901de47388d1050623a201fc8110ff20a0c409403380ee020c0b48091005e0b3c1e58a4907520ccc1a4803f07360c6418b83ff0816088c234803300aa004c0c485d500f21a6a019c083113a017c41684190066143c4ff89fd0ae2110a048c08300be0ffc11180990f5500fe00b803e80e3020c1564049842a0e3c0f485150091017e041811680af015c038805e809b054c167804c80ff28942ad82db0b0229e2038c07101060472038c083002e096c1ff882d14f6226444086f310a5018e21b852e80bf0404041805f07fe265202fc08300be01c401180f107fe265c4cd8219090608a425585ad0666289403140718992000a02fc3ff133901660988a7480af0154001805700be0c94041807100b204a202fc175004a005c0e08327025605040ae81570a22141c09b81cd01be06b202cc3ff002e226c0ba821502b614545178095034e2c240da81cf0256057444f817502b61454278850f0afe144426980250906016423d8421083e0e2c1c9849f061216fc2e0855109f60bec07d805e80e30ffc038405787fe015c041889a80af096c19283ff02ea005c0388051071e220421a821503060164512855b0f0e1e1402b407181062282037c281045d01b60598870807b00d44bf401d803a000201ac035000100ce00181630832026428b850f144a156c2bf803d002e00cc16f8aa3079619f4180880c807b228403087b4806702ec16d8483071e03cc40d4003904a00f443380330005015e1c7846f05b629e457182f905ea0e9c1b482870e4500ce019805710c501961c7814280c7096416d4059817e146202bc865010621b402c805702f901661c780250986153c0314051871e061c551404982ea))) (q (q (ReplayFast.packedGroup 5 0xa84151869700fa1a62004c001009621d4017803d0116023401140038002005c01c80030012004c43a801310ba096c437803f10f9002600180130f4a00240418873004221f40348874800700040098876800300741ff80250032000c022800100b223a414180670085000600e8003004a00040b1807106e5009600c801d0006046c022802d004a2824472800702ea085452380370026279a012c3ff003b000443a8019104e00c40018045004a26d44d8802705ee003400e807f1355009600088750032209c0018031004a003417381b301b200a41ad8086804b00040188870803b00a402f8a2a800700640018031000a01040568001000a007443a8005000221c401480e9070a0294199800500020384008c00b00210076002801c803300640028045004a00cc446803700770124450403387fe0062012c013003300c4012801d00020064438885d00fe21d2012c001003201b4029885d00ba013c01d4019804a010400c8053000221f402b887b00aa21c42aa80c1006621d200cc019009a29ec044405380020242012c02502a60c9c00e4041800221e2012c031000221d400088790002009405689a6804b00040ce801d018a009402982b6804b0004020401d90de000605b80010cc6018c0a5801c800301dc0008025005202dc43f4001804a00a405b888700c600040128029016e20a403d87a700ca220a03bc10f0001018e0128029016e0114440403b80ce21ea012c081004900a60d08029007602a400e403b805200ec0228093114100ee01d806303720114033889e80c7019c022889f006200a403181cd027a05040228a8d024214045178a33042a2282031c0310236011454682230c1d01060228872805301140318873008200a40e8800500c6011403884bf0a4629d403b80e510c501de0228067141501c60028045006e004c546807080c70ffc020806700c600c443a809100da21ec01582250372025a031c063002321f400887a480c7019c0208077012a00ac04c8015000a018a04cc04100ee02540188005005e067204ac3ff005e00ac04a80970062065204bc981098606cc0188978812b0ffc43d802b04f2024610a887c808301040488077008202440d0801d012624d2020c095013201ec04b809101361f54020893681370264049809480c7018c43e4099812a001441d4097812e025400280311229025e04b8095012624b204bc10f012b02441ff81a10122007441d409395a2028c55d4091808a2102038c045063a01c4009898e8117000c13d87e0810f001c48989150362246a03fc1a1000e06c443c4059808a01644684053853e014a03bc3ff10e900e601c803480e7) (ReplayFast.packedGroup 3 0x240088013002e21d40358878802f21d41c7887c8027000443b4011800621c400380090342003c002800302fa012444b4009801201e4004800302460ffc01d4009800621c4004886f000221dc0098873002209c443d81c908a60ccc13640118022004e0008873000621d443b887110ba01b4138887b065221e2004c05110e60004004808503d603f408581c500a2000c438885d001a21dc41d845300560d5452a400980060144438800100a221cc43b887b000602b403682708007004c001804b0012018443940098006013400180130012004c001804b059e023c524834902d2005c02e887910f621f424784830d12)) (q (ReplayFast.packedGroup 2 0x3409a81331612007a006c011001600240068007000a004c024812f098606d40dc825101ad004e00080471145002e00b8875003221bc00180090022006442e80130016007400a80730aaa2ac4144801b0672030443d857b07e2084c0e484ef00b5002e03a800b00e6070a00ec06f00210066056885d002f) (ReplayFast.packedGroup 1 0x8003015200d2001c0090016014400780050006001c0be804910d9001e00580070012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16003 : (runProg 6 (evenMask 217) (s16003,get4 s16003 0) p16003).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6249 := (m.poolC false [10, 24] [15] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h5 h6 h9 h21 h50 h51 h57 h67 h70 h73 h74 h85 h116 h117 h119 h121 h123
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u52 := (R u116 Z2628 116)
  have u118 := (R u119 (R u117 (R u113 Z2708 113) 117) 119)
  have u125 := (R u119 (R u117 (R u113 Z2718 113) 117) 119)
  have u101 := (R u119 (R u117 (R u113 Z2719 113) 117) 119)
  have u55 := (R u119 Z2787 119)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s16003 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z6836,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u96 Z1450 96),(R Z7777 u118 118),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R (R (R (R u51 Z2600 51) u52 52) u55 55) u59 59),Z5063⟩,⟨⟨(R u74 Z500 74),(R (R Z6983 u6 6) u70 70),(R u74 Z500 74),(R u74 Z500 74)⟩,Z1712,Z3158,Z5414⟩,⟨⟨Z765,Z7300,Z765,Z765⟩,(R u119 Z2022 119),Z3493,Z5958⟩,⟨⟨Z1191,(R Z7496 u118 118),Z1191,Z1191⟩,(R u112 Z2275 112),Z3813,Z6574⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6885 u6 6) u70 70),(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1517 u85 85) u125 125),(R (R Z2759 u50 50) u53 53),Z5143⟩,⟨⟨Z545,(R (R (R Z7008 u6 6) u70 70) u125 125),Z545,Z545⟩,(R u51 Z1771 51),Z3264,Z5508⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R Z7348 u118 118),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,(R (R Z2105 u9 9) u33 33),Z3559,(R (R Z6062 u6 6) u70 70)⟩,⟨⟨Z1254,(R (R Z7545 u101 101) u125 125),Z1254,Z1254⟩,(R (R Z2347 u101 101) u125 125),Z3863,(R (R Z6716 u6 6) u70 70)⟩⟩,⟨⟨⟨Z185,(R (R Z6923 u6 6) u70 70),Z185,Z185⟩,(R u96 Z1561 96),Z2965,Z5217⟩,⟨⟨Z622,Z7068,Z622,Z622⟩,(R u116 Z1850 116),Z3326,Z5707⟩,⟨⟨Z989,(R Z7403 u101 101),Z989,Z989⟩,Z2170,Z3639,Z6282⟩,⟨⟨(R u74 Z1341 74),(R Z7617 u125 125),(R u74 Z1341 74),(R u74 Z1341 74)⟩,(R u48 Z2402 48),Z3885,Z6745⟩⟩,⟨⟨⟨Z329,(R (R Z6949 u6 6) u70 70),Z329,Z329⟩,(R u32 Z1628 32),(R u123 (R (R Z3047 u115 115) u121 121) 123),Z5266⟩,⟨⟨(R Z694 u10 10),Z7134,(R Z694 u10 10),(R Z694 u10 10)⟩,Z1925,Z3433,Z5814⟩,⟨⟨(R u21 Z1100 21),(R Z7453 u101 101),(R u21 Z1100 21),(R u21 Z1100 21)⟩,(R u123 Z2231 123),Z3710,(R Z6432 u118 118)⟩,⟨⟨(R u123 Z1402 123),(R Z7713 u118 118),(R u123 Z1402 123),(R u123 Z1402 123)⟩,(R u48 Z2458 48),Z4904,Z6793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6845,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1472,(R (R Z7790 u118 118) u125 125),Z1472,Z1472⟩,(R u116 Z2674 116),Z5069⟩,⟨⟨(R u74 (R Z507 u73 73) 74),(R (R Z6989 u6 6) u70 70),(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,(R (R Z1733 u33 33) u50 50),Z3181,Z5471⟩,⟨⟨Z777,Z7310,Z777,Z777⟩,(R u48 Z2044 48),Z3505,Z6020⟩,⟨⟨(R u32 Z1203 32),(R Z7514 u101 101),(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2306,Z3827,(R Z6600 u125 125)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z6890 u6 6) u70 70),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1523 32),(R u119 Z2822 119),Z5147⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R (R (R (R Z7015 u6 6) u70 70) u101 101) u125 125),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,Z1783,(R u48 (R u32 Z3284 32) 48),Z5543⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z7355,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,Z2110,Z3589,(R (R Z6074 u6 6) u70 70)⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z7581,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u48 Z2360 48),Z3869,(R (R Z6721 u6 6) u70 70)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R (R Z6931 u6 6) u70 70) u125 125),(R Z189 u67 67),(R Z189 u67 67)⟩,(R u32 Z1576 32),Z2985,Z5236⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z7088,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,(R u116 Z1854 116),Z3333,Z5733⟩,⟨⟨Z1018,(R Z7410 u125 125),Z1018,Z1018⟩,(R u74 Z2180 74),Z3665,(R Z6345 u125 125)⟩,⟨⟨(R u74 Z1353 74),Z7690,(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u48 Z2407 48),Z4757,Z6766⟩⟩,⟨⟨⟨(R Z348 u67 67),(R (R (R Z6954 u6 6) u70 70) u118 118),(R Z348 u67 67),(R Z348 u67 67)⟩,(R u96 Z1643 96),Z3052,Z5280⟩,⟨⟨(R u74 Z704 74),(R Z7144 u125 125),(R u74 Z704 74),(R u74 Z704 74)⟩,Z1936,Z3445,Z5849⟩,⟨⟨(R (R (R Z1144 u70 70) u85 85) u118 118),(R Z7460 u125 125),(R (R (R Z1144 u70 70) u85 85) u118 118),(R (R (R Z1144 u70 70) u85 85) u118 118)⟩,(R u48 Z2243 48),Z3724,(R Z6501 u101 101)⟩,⟨⟨Z1407,(R Z7740 u125 125),Z1407,Z1407⟩,(R u112 Z2474 112),Z4931,(R Z6798 u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z6853,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 Z1481 21),(R (R (R Z7811 u101 101) u118 118) u125 125),(R u21 Z1481 21),(R u21 Z1481 21)⟩,(R u116 (R (R Z2678 u114 114) u115 115) 116),Z5077⟩,⟨⟨Z518,(R (R Z6994 u6 6) u70 70),Z518,Z518⟩,(R (R Z1737 u33 33) u50 50),(R (R Z3206 u118 118) u125 125),Z5479⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7319 u125 125),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u112 Z2061 112),Z3519,(R (R Z6040 u6 6) u70 70)⟩,⟨⟨(R u32 Z1221 32),(R Z7523 u101 101),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2313,Z3842,(R (R Z6626 u101 101) u125 125)⟩⟩,⟨⟨⟨Z146,(R (R Z6894 u6 6) u70 70),Z146,Z146⟩,(R u96 Z1546 96),(R u119 Z2833 119),Z5183⟩,⟨⟨Z565,(R (R (R (R Z7030 u6 6) u70 70) u118 118) u125 125),Z565,Z565⟩,(R (R Z1812 u97 97) u115 115),(R u112 (R u96 Z3310 96) 112),Z5645⟩,⟨⟨(R u51 Z954 51),(R Z7370 u101 101),(R u51 Z954 51),(R u51 Z954 51)⟩,(R (R (R Z2135 u73 73) u97 97) u121 121),Z3616,(R (R (R Z6098 u6 6) u70 70) u125 125)⟩,⟨⟨(R (R (R Z1305 u73 73) u81 81) u121 121),(R Z7592 u118 118),(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,(R u112 Z2375 112),Z3874,(R (R (R Z6726 u6 6) u70 70) u118 118)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z6936 u6 6) u70 70),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u32 Z1582 32),(R (R Z2994 u114 114) u121 121),Z5258⟩,⟨⟨Z659,Z7119,Z659,Z659⟩,(R u116 Z1863 116),Z3352,Z5745⟩,⟨⟨(R u116 Z1025 116),(R Z7439 u118 118),(R u116 Z1025 116),(R u116 Z1025 116)⟩,Z2189,Z3684,Z6368⟩,⟨⟨Z1374,Z7698,Z1374,Z1374⟩,(R u112 Z2428 112),Z4779,Z6772⟩⟩,⟨⟨⟨Z359,(R (R Z6961 u6 6) u70 70),Z359,Z359⟩,(R u96 Z1650 96),(R u123 (R u116 Z3080 116) 123),Z5298⟩,⟨⟨Z736,(R (R Z7151 u101 101) u125 125),Z736,Z736⟩,(R (R Z1976 u70 70) u118 118),Z3452,Z5866⟩,⟨⟨Z1148,(R Z7473 u125 125),Z1148,Z1148⟩,(R u48 Z2254 48),Z3759,Z6544⟩,⟨⟨(R u32 Z1425 32),(R (R Z7747 u101 101) u125 125),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2479 112),Z5030,(R Z6810 u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R (R Z6862 u101 101) u125 125),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1486 21),Z2750,Z5110⟩,⟨⟨Z531,(R (R (R Z7001 u6 6) u70 70) u101 101),Z531,Z531⟩,(R (R Z1761 u97 97) u114 114),(R (R Z3233 u55 55) u59 59),Z5497⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z7325,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u112 Z2071 112),Z3525,(R (R Z6048 u6 6) u70 70)⟩,⟨⟨(R u96 Z1238 96),(R Z7534 u118 118),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2334,Z3859,(R Z6705 u125 125)⟩⟩,⟨⟨⟨Z164,(R (R Z6918 u6 6) u70 70),Z164,Z164⟩,(R u96 Z1556 96),Z2946,Z5189⟩,⟨⟨(R u74 Z593 74),Z7057,(R u74 Z593 74),(R u74 Z593 74)⟩,Z1818,Z3322,Z5692⟩,⟨⟨Z967,Z7398,Z967,Z967⟩,Z2144,Z3620,(R Z6166 u125 125)⟩,⟨⟨Z1316,(R Z7604 u125 125),Z1316,Z1316⟩,(R u112 Z2385 112),Z3880,Z6733⟩⟩,⟨⟨⟨Z309,(R (R (R Z6941 u6 6) u70 70) u118 118),Z309,Z309⟩,(R u96 Z1602 96),(R u123 Z3032 123),Z5262⟩,⟨⟨(R Z667 u73 73),Z7125,(R Z667 u73 73),(R Z667 u73 73)⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),Z3397,Z5807⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z7446,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,Z2217,Z3703,Z6392⟩,⟨⟨Z1398,(R Z7705 u101 101),Z1398,Z1398⟩,(R u112 Z2432 112),Z4854,Z6783⟩⟩,⟨⟨⟨Z378,(R (R (R Z6966 u6 6) u70 70) u118 118),Z378,Z378⟩,(R u96 Z1655 96),Z3121,Z5306⟩,⟨⟨Z742,(R (R Z7166 u118 118) u125 125),Z742,Z742⟩,Z1992,Z3462,Z5883⟩,⟨⟨(R Z1173 u55 55),Z7491,(R Z1173 u55 55),(R Z1173 u55 55)⟩,(R u48 Z2261 48),Z3763,(R Z6565 u125 125)⟩,⟨⟨(R u32 Z1432 32),(R Z7769 u101 101),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2484 112),Z5058,Z6830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z6838 u125 125),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 Z1451 96),Z7779,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u116 Z2671 116),Z5065⟩,⟨⟨(R u74 Z501 74),(R (R (R Z6984 u6 6) u70 70) u101 101),(R u74 Z501 74),(R u74 Z501 74)⟩,Z1723,Z3163,Z5453⟩,⟨⟨Z772,(R Z7302 u118 118),Z772,Z772⟩,(R Z2025 u101 101),Z3495,(R Z6000 u101 101)⟩,⟨⟨(R u119 Z1192 119),(R Z7500 u125 125),(R u119 Z1192 119),(R u119 Z1192 119)⟩,(R u112 Z2279 112),Z3816,(R Z6584 u118 118)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z6886 u6 6) u70 70),(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1518 u85 85) u125 125),(R u119 (R u117 Z2816 117) 119),Z5144⟩,⟨⟨Z548,(R (R (R Z7009 u6 6) u70 70) u101 101),Z548,Z548⟩,(R u51 Z1773 51),(R u48 (R u32 Z3274 32) 48),Z5537⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z7350,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3560,(R (R Z6064 u6 6) u70 70)⟩,⟨⟨Z1255,(R Z7551 u125 125),Z1255,Z1255⟩,(R u48 Z2351 48),Z3864,(R (R Z6717 u6 6) u70 70)⟩⟩,⟨⟨⟨Z186,(R (R (R Z6924 u6 6) u70 70) u101 101),Z186,Z186⟩,(R u32 Z1573 32),(R (R Z2967 u50 50) u57 57),Z5224⟩,⟨⟨Z628,Z7075,Z628,Z628⟩,Z1851,Z3327,Z5712⟩,⟨⟨Z992,Z7404,Z992,Z992⟩,(R u74 Z2171 74),Z3641,Z6284⟩,⟨⟨Z1342,(R Z7631 u125 125),Z1342,Z1342⟩,(R u48 Z2403 48),Z3886,(R Z6747 u125 125)⟩⟩,⟨⟨⟨Z341,(R (R Z6950 u6 6) u70 70),Z341,Z341⟩,(R u32 Z1629 32),(R u123 (R (R Z3049 u115 115) u121 121) 123),Z5267⟩,⟨⟨(R Z695 u6 6),(R Z7136 u125 125),(R Z695 u6 6),(R Z695 u6 6)⟩,Z1927,Z3434,Z5815⟩,⟨⟨(R u21 Z1102 21),Z7454,(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R u123 Z2232 123),Z3715,Z6440⟩,⟨⟨Z1403,(R Z7717 u125 125),Z1403,Z1403⟩,(R u48 Z2466 48),Z4910,Z6795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6847 u125 125),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 Z1475 21),(R Z7795 u125 125),(R u21 Z1475 21),(R u21 Z1475 21)⟩,(R u116 (R (R Z2675 u114 114) u115 115) 116),Z5070⟩,⟨⟨(R u74 (R Z508 u73 73) 74),(R (R (R Z6991 u6 6) u70 70) u125 125),(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,(R Z1734 u33 33),Z3182,Z5476⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7311,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u48 Z2048 48),Z3510,(R Z6026 u125 125)⟩,⟨⟨(R u32 Z1206 32),Z7515,(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2307,Z3829,(R Z6604 u101 101)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z6891 u6 6) u70 70),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1531 32),(R u119 Z2823 119),Z5152⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R (R (R Z7017 u6 6) u70 70) u118 118),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,(R u51 Z1785 51),(R u112 (R u96 Z3300 96) 112),Z5597⟩,⟨⟨(R (R Z934 u81 81) u114 114),(R Z7357 u118 118),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,(R (R Z2131 u73 73) u97 97),Z3613,(R (R (R Z6082 u6 6) u70 70) u118 118)⟩,⟨⟨Z1281,(R Z7583 u118 118),Z1281,Z1281⟩,(R u48 Z2361 48),Z3870,(R (R Z6722 u6 6) u70 70)⟩⟩,⟨⟨⟨(R Z190 u67 67),(R (R Z6932 u6 6) u70 70),(R Z190 u67 67),(R Z190 u67 67)⟩,(R u32 Z1578 32),Z2988,Z5242⟩,⟨⟨Z648,(R Z7099 u101 101),Z648,Z648⟩,(R u116 Z1856 116),Z3335,Z5738⟩,⟨⟨(R u116 Z1019 116),Z7434,(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u74 Z2181 74),Z3666,(R Z6347 u125 125)⟩,⟨⟨Z1355,(R Z7692 u118 118),Z1355,Z1355⟩,(R u48 Z2408 48),Z4763,Z6768⟩⟩,⟨⟨⟨(R Z349 u67 67),(R (R Z6956 u6 6) u70 70),(R Z349 u67 67),(R Z349 u67 67)⟩,(R u96 Z1646 96),(R Z3075 u59 59),Z5286⟩,⟨⟨(R Z721 u70 70),(R Z7145 u101 101),(R Z721 u70 70),(R Z721 u70 70)⟩,(R (R Z1971 u101 101) u118 118),Z3446,Z5859⟩,⟨⟨(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R Z7463 u101 101) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,(R u48 Z2248 48),Z3725,(R Z6516 u118 118)⟩,⟨⟨(R u32 Z1419 32),(R Z7741 u101 101),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2475 112),Z4932,(R Z6805 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z6855 u125 125),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1483 21),(R (R Z7816 u101 101) u125 125),(R u21 Z1483 21),(R u21 Z1483 21)⟩,(R u116 (R Z2679 u115 115) 116),Z5083⟩,⟨⟨Z522,(R (R (R Z6996 u6 6) u70 70) u118 118),Z522,Z522⟩,Z1749,(R (R Z3208 u118 118) u125 125),Z5480⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z7321,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u112 Z2065 112),Z3521,(R (R Z6042 u6 6) u70 70)⟩,⟨⟨(R u96 Z1229 96),(R Z7530 u125 125),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2314,Z3848,(R Z6636 u118 118)⟩⟩,⟨⟨⟨Z152,(R (R (R Z6896 u6 6) u70 70) u118 118),Z152,Z152⟩,(R u96 Z1547 96),(R u119 (R Z2838 u115 115) 119),Z5184⟩,⟨⟨(R Z588 u10 10),(R (R (R Z7035 u6 6) u70 70) u125 125),(R Z588 u10 10),(R Z588 u10 10)⟩,(R (R (R Z1814 u67 67) u97 97) u115 115),Z3317,Z5649⟩,⟨⟨(R u51 Z955 51),(R (R Z7372 u101 101) u118 118),(R u51 Z955 51),(R u51 Z955 51)⟩,Z2136,Z3617,(R (R (R Z6100 u6 6) u70 70) u125 125)⟩,⟨⟨(R (R (R Z1306 u73 73) u81 81) u121 121),(R Z7597 u101 101),(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,(R u112 Z2376 112),Z3875,(R (R Z6728 u6 6) u70 70)⟩⟩,⟨⟨⟨(R (R (R Z244 u70 70) u85 85) u101 101),(R (R Z6937 u6 6) u70 70),(R (R (R Z244 u70 70) u85 85) u101 101),(R (R (R Z244 u70 70) u85 85) u101 101)⟩,(R u96 Z1599 96),(R (R Z2996 u114 114) u121 121),Z5259⟩,⟨⟨Z660,(R Z7120 u101 101),Z660,Z660⟩,(R u116 Z1864 116),Z3384,Z5746⟩,⟨⟨(R u116 Z1031 116),Z7441,(R u116 Z1031 116),(R u116 Z1031 116)⟩,Z2202,Z3697,(R Z6372 u101 101)⟩,⟨⟨(R u123 Z1390 123),(R Z7700 u118 118),(R u123 Z1390 123),(R u123 Z1390 123)⟩,(R u112 Z2429 112),Z4804,Z6776⟩⟩,⟨⟨⟨Z360,(R (R Z6962 u6 6) u70 70),Z360,Z360⟩,(R u96 Z1651 96),Z3108,Z5303⟩,⟨⟨Z737,Z7155,Z737,Z737⟩,Z1977,Z3454,Z5870⟩,⟨⟨(R u21 Z1151 21),(R Z7480 u118 118),(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R u48 Z2255 48),Z3760,(R Z6551 u118 118)⟩,⟨⟨(R u32 Z1426 32),(R Z7749 u118 118),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2480 112),Z5042,Z6815⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z6866,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1489,Z2754,Z5127⟩,⟨⟨(R Z534 u9 9),(R (R Z7002 u6 6) u70 70),(R Z534 u9 9),(R Z534 u9 9)⟩,(R (R Z1762 u97 97) u114 114),(R Z3234 u59 59),Z5499⟩,⟨⟨Z883,(R Z7327 u118 118),Z883,Z883⟩,(R u112 Z2076 112),Z3540,(R (R Z6050 u6 6) u70 70)⟩,⟨⟨(R u96 Z1242 96),Z7536,(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R (R Z2342 u101 101) u125 125),Z3860,(R Z6707 u125 125)⟩⟩,⟨⟨⟨Z165,(R (R Z6919 u6 6) u70 70),Z165,Z165⟩,(R u96 Z1558 96),Z2958,Z5197⟩,⟨⟨Z616,(R Z7060 u101 101),Z616,Z616⟩,Z1822,Z3323,Z5693⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z7400,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,(R Z2162 u10 10),Z3632,Z6249⟩,⟨⟨Z1325,(R Z7605 u101 101),Z1325,Z1325⟩,(R u112 Z2386 112),Z3881,Z6735⟩⟩,⟨⟨⟨Z310,(R (R (R Z6945 u6 6) u70 70) u125 125),Z310,Z310⟩,(R u96 Z1603 96),(R u123 Z3035 123),Z5263⟩,⟨⟨(R Z669 u73 73),(R Z7127 u125 125),(R Z669 u73 73),(R Z669 u73 73)⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),Z3399,Z5809⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R Z7448 u118 118),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,(R u123 Z2223 123),Z3704,Z6412⟩,⟨⟨(R u123 Z1399 123),(R (R Z7707 u101 101) u118 118),(R u123 Z1399 123),(R u123 Z1399 123)⟩,(R u112 Z2434 112),Z4860,Z6784⟩⟩,⟨⟨⟨(R Z379 u6 6),(R (R Z6968 u6 6) u70 70),(R Z379 u6 6),(R Z379 u6 6)⟩,(R u96 Z1656 96),(R (R Z3127 u53 53) u57 57),Z5309⟩,⟨⟨Z747,(R Z7171 u125 125),Z747,Z747⟩,(R Z1998 u55 55),Z3465,(R Z5951 u125 125)⟩,⟨⟨Z1180,Z7492,Z1180,Z1180⟩,Z2266,Z3764,(R Z6566 u125 125)⟩,⟨⟨(R u96 Z1440 96),(R (R Z7771 u101 101) u118 118),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2485 112),Z5059,(R Z6831 u101 101)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),(R Z6840 u101 101),(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97)⟩,⟨(R u96 Z1456 96),(R Z7781 u125 125),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u116 Z2672 116),Z5067⟩,⟨⟨(R u74 Z504 74),(R (R Z6985 u6 6) u70 70),(R u74 Z504 74),(R u74 Z504 74)⟩,Z1725,Z3167,Z5455⟩,⟨⟨Z773,Z7304,Z773,Z773⟩,(R u48 Z2039 48),Z3496,Z6004⟩,⟨⟨(R u119 Z1193 119),Z7512,(R u119 Z1193 119),(R u119 Z1193 119)⟩,Z2295,Z3817,Z6589⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z6887 u6 6) u70 70),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u32 Z1520 32),(R u119 (R u117 Z2817 117) 119),Z5145⟩,⟨⟨Z557,(R (R (R (R Z7011 u6 6) u70 70) u101 101) u118 118),Z557,Z557⟩,(R u51 Z1775 51),(R u48 (R u32 Z3280 32) 48),Z5540⟩,⟨⟨Z920,(R Z7352 u125 125),Z920,Z920⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3561,(R (R Z6066 u6 6) u70 70)⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z7560 u118 118) u125 125),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u48 Z2352 48),Z3866,(R (R Z6718 u6 6) u70 70)⟩⟩,⟨⟨⟨Z187,(R (R Z6925 u6 6) u70 70),Z187,Z187⟩,(R u32 Z1574 32),(R (R Z2970 u50 50) u57 57),Z5225⟩,⟨⟨Z634,(R Z7077 u118 118),Z634,Z634⟩,(R u116 Z1852 116),Z3328,Z5720⟩,⟨⟨Z1003,(R Z7406 u118 118),Z1003,Z1003⟩,(R u74 Z2172 74),Z3651,(R Z6290 u125 125)⟩,⟨⟨(R u74 Z1343 74),Z7688,(R u74 Z1343 74),(R u74 Z1343 74)⟩,(R u48 Z2404 48),Z4745,Z6764⟩⟩,⟨⟨⟨Z346,(R (R (R Z6951 u6 6) u70 70) u101 101),Z346,Z346⟩,(R u32 Z1636 32),(R u123 (R Z3050 u115 115) 123),Z5269⟩,⟨⟨(R (R Z697 u6 6) u10 10),(R Z7140 u118 118),(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,Z1929,Z3437,Z5816⟩,⟨⟨(R (R Z1142 u70 70) u85 85),(R Z7456 u118 118),(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,(R u123 Z2235 123),Z3716,(R Z6446 u125 125)⟩,⟨⟨(R u123 Z1404 123),(R (R Z7726 u118 118) u125 125),(R u123 Z1404 123),(R u123 Z1404 123)⟩,(R u48 Z2471 48),Z4916,Z6796⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z6849,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1478,(R (R Z7798 u101 101) u118 118),Z1478,Z1478⟩,(R u116 (R (R Z2676 u114 114) u115 115) 116),Z5071⟩,⟨⟨(R u74 (R Z510 u73 73) 74),(R (R Z6992 u6 6) u70 70),(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,(R (R Z1735 u33 33) u50 50),Z3184,Z5477⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7312 u101 101),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u48 Z2050 48),Z3514,(R (R Z6030 u6 6) u70 70)⟩,⟨⟨(R u32 Z1209 32),(R Z7521 u125 125),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2311,Z3830,(R (R Z6612 u101 101) u118 118)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z6892 u6 6) u70 70),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1533 32),(R u119 (R u117 Z2827 117) 119),Z5160⟩,⟨⟨(R Z563 u67 67),(R (R Z7019 u6 6) u70 70),(R Z563 u67 67),(R Z563 u67 67)⟩,(R Z1787 u33 33),(R u112 (R u96 Z3306 96) 112),Z5603⟩,⟨⟨Z936,(R Z7361 u125 125),Z936,Z936⟩,(R (R (R Z2133 u73 73) u97 97) u121 121),Z3614,(R (R (R Z6084 u6 6) u70 70) u118 118)⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R Z7589 u101 101),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,(R u48 Z2363 48),Z3871,(R (R (R Z6723 u6 6) u70 70) u101 101)⟩⟩,⟨⟨⟨(R Z191 u67 67),(R (R Z6933 u6 6) u70 70),(R Z191 u67 67),(R Z191 u67 67)⟩,(R u32 Z1580 32),Z2991,Z5247⟩,⟨⟨Z652,Z7100,Z652,Z652⟩,(R u116 Z1858 116),Z3337,Z5743⟩,⟨⟨(R u116 Z1022 116),Z7435,(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R u74 Z2182 74),Z3668,Z6352⟩,⟨⟨Z1360,(R Z7696 u125 125),Z1360,Z1360⟩,(R u48 Z2410 48),Z4773,Z6769⟩⟩,⟨⟨⟨(R Z351 u67 67),(R (R (R Z6958 u6 6) u70 70) u125 125),(R Z351 u67 67),(R Z351 u67 67)⟩,(R u96 Z1647 96),(R (R Z3077 u52 52) u59 59),Z5287⟩,⟨⟨Z724,(R (R Z7147 u101 101) u118 118),Z724,Z724⟩,(R (R Z1972 u70 70) u101 101),Z3447,Z5864⟩,⟨⟨(R (R (R Z1146 u70 70) u85 85) u118 118),(R Z7469 u118 118),(R (R (R Z1146 u70 70) u85 85) u118 118),(R (R (R Z1146 u70 70) u85 85) u118 118)⟩,(R u48 Z2249 48),Z3756,Z6536⟩,⟨⟨(R u32 Z1420 32),(R (R Z7743 u101 101) u118 118),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2476 112),Z4957,Z6807⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z6856 u101 101),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u21 Z1484 21),(R (R Z7826 u118 118) u125 125),(R u21 Z1484 21),(R u21 Z1484 21)⟩,Z2748,Z5097⟩,⟨⟨Z529,(R (R Z6998 u6 6) u70 70),Z529,Z529⟩,Z1756,(R Z3210 u118 118),Z5482⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z7322,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u112 Z2067 112),Z3522,(R (R Z6044 u6 6) u70 70)⟩,⟨⟨(R u96 Z1232 96),(R Z7531 u101 101),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2315,Z3854,(R Z6680 u118 118)⟩⟩,⟨⟨⟨Z158,(R (R (R Z6900 u6 6) u70 70) u125 125),Z158,Z158⟩,(R u96 Z1548 96),Z2840,Z5185⟩,⟨⟨Z590,Z7053,Z590,Z590⟩,(R (R (R Z1815 u67 67) u97 97) u115 115),Z3319,Z5658⟩,⟨⟨(R u51 Z956 51),(R (R Z7376 u101 101) u125 125),(R u51 Z956 51),(R u51 Z956 51)⟩,Z2138,Z3618,Z6125⟩,⟨⟨Z1307,(R Z7600 u118 118),Z1307,Z1307⟩,(R u112 Z2377 112),Z3878,(R (R (R Z6730 u6 6) u70 70) u125 125)⟩⟩,⟨⟨⟨Z300,(R (R (R Z6938 u6 6) u70 70) u101 101),Z300,Z300⟩,(R u96 Z1600 96),(R (R Z2997 u114 114) u121 121),Z5260⟩,⟨⟨(R Z665 u73 73),Z7121,(R Z665 u73 73),(R Z665 u73 73)⟩,Z1866,Z3394,Z5785⟩,⟨⟨Z1036,(R Z7443 u125 125),Z1036,Z1036⟩,Z2204,Z3699,Z6376⟩,⟨⟨Z1394,Z7702,Z1394,Z1394⟩,(R u112 Z2430 112),Z4808,(R Z6778 u125 125)⟩⟩,⟨⟨⟨Z372,(R (R (R Z6963 u6 6) u70 70) u101 101),Z372,Z372⟩,(R u96 Z1653 96),Z3109,Z5304⟩,⟨⟨Z738,(R Z7157 u125 125),Z738,Z738⟩,Z1981,Z3455,Z5871⟩,⟨⟨(R u21 Z1160 21),(R (R Z7482 u118 118) u125 125),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u48 Z2259 48),Z3761,(R Z6552 u118 118)⟩,⟨⟨(R u32 Z1430 32),(R Z7753 u125 125),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2482 112),Z5053,(R Z6817 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z6868 u125 125),(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z1514 u85 85) u125 125),(R (R Z2755 u50 50) u53 53),Z5140⟩,⟨⟨(R Z538 u9 9),(R (R (R Z7004 u6 6) u70 70) u118 118),(R Z538 u9 9),(R Z538 u9 9)⟩,(R (R Z1763 u97 97) u114 114),(R Z3235 u55 55),Z5501⟩,⟨⟨Z894,Z7343,Z894,Z894⟩,Z2083,Z3553,(R (R Z6052 u6 6) u70 70)⟩,⟨⟨(R u96 Z1244 96),(R Z7538 u125 125),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R (R Z2345 u101 101) u125 125),Z3861,(R (R Z6713 u6 6) u70 70)⟩⟩,⟨⟨⟨Z183,(R (R Z6921 u6 6) u70 70),Z183,Z183⟩,(R u96 Z1559 96),Z2959,Z5203⟩,⟨⟨Z618,Z7061,Z618,Z618⟩,(R u116 Z1847 116),Z3324,Z5704⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z7401,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,Z2168,Z3633,(R Z6264 u101 101)⟩,⟨⟨(R Z1333 u10 10),(R Z7609 u101 101),(R Z1333 u10 10),(R Z1333 u10 10)⟩,(R u112 Z2388 112),Z3883,Z6737⟩⟩,⟨⟨⟨Z320,(R (R Z6946 u6 6) u70 70),Z320,Z320⟩,(R u96 Z1604 96),(R u123 Z3044 123),Z5264⟩,⟨⟨(R Z670 u73 73),(R Z7129 u101 101),(R Z670 u73 73),(R Z670 u73 73)⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3424,Z5812⟩,⟨⟨Z1095,Z7450,Z1095,Z1095⟩,(R u123 Z2227 123),Z3706,(R Z6420 u101 101)⟩,⟨⟨Z1400,(R Z7709 u101 101),Z1400,Z1400⟩,(R u112 Z2436 112),Z4877,Z6786⟩⟩,⟨⟨⟨(R Z403 u70 70),(R (R (R Z6970 u6 6) u70 70) u125 125),(R Z403 u70 70),(R Z403 u70 70)⟩,(R u96 Z1657 96),(R Z3128 u57 57),Z5362⟩,⟨⟨Z749,Z7293,Z749,Z749⟩,(R u119 Z2009 119),Z3488,(R (R Z5954 u6 6) u70 70)⟩,⟨⟨(R u119 Z1181 119),(R Z7493 u101 101),(R u119 Z1181 119),(R u119 Z1181 119)⟩,(R u112 Z2269 112),Z3787,(R Z6567 u125 125)⟩,⟨⟨(R u96 Z1444 96),(R Z7773 u101 101),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2487 112),Z5060,Z6832⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z35,(R Z6843 u118 118),Z35,Z35⟩,⟨Z1466,(R Z7788 u118 118),Z1466,Z1466⟩,(R u116 Z2673 116),Z5068⟩,⟨⟨(R u74 (R Z506 u73 73) 74),(R (R (R Z6987 u6 6) u70 70) u118 118),(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,Z1730,Z3176,Z5459⟩,⟨⟨Z774,(R Z7306 u125 125),Z774,Z774⟩,(R u48 Z2041 48),Z3500,(R Z6012 u118 118)⟩,⟨⟨(R Z1195 u85 85),Z7513,(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2305,Z3823,Z6591⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z6888 u6 6) u70 70),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u32 Z1522 32),(R u119 Z2821 119),Z5146⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R (R (R Z7013 u6 6) u70 70) u101 101),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,(R u51 Z1782 51),(R u48 (R u32 Z3283 32) 48),Z5541⟩,⟨⟨(R (R Z932 u81 81) u114 114),(R Z7354 u101 101),(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3566,(R (R (R Z6070 u6 6) u70 70) u101 101)⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z7578,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u48 Z2359 48),Z3868,(R (R Z6720 u6 6) u70 70)⟩⟩,⟨⟨⟨(R Z188 u67 67),(R (R (R Z6927 u6 6) u70 70) u118 118),(R Z188 u67 67),(R Z188 u67 67)⟩,(R u32 Z1575 32),Z2984,Z5230⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z7079,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,Z1853,Z3331,Z5727⟩,⟨⟨(R Z1015 u52 52),Z7408,(R Z1015 u52 52),(R Z1015 u52 52)⟩,(R u74 Z2177 74),Z3661,Z6316⟩,⟨⟨(R u74 Z1349 74),(R Z7689 u101 101),(R u74 Z1349 74),(R u74 Z1349 74)⟩,(R u48 Z2405 48),Z4751,Z6765⟩⟩,⟨⟨⟨(R Z347 u67 67),(R (R Z6952 u6 6) u70 70),(R Z347 u67 67),(R Z347 u67 67)⟩,(R u32 Z1642 32),(R u123 (R (R Z3051 u115 115) u121 121) 123),Z5272⟩,⟨⟨(R u74 Z703 74),Z7142,(R u74 Z703 74),(R u74 Z703 74)⟩,Z1930,Z3439,Z5845⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z7458,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,Z2237,Z3719,Z6496⟩,⟨⟨(R u123 Z1406 123),(R Z7736 u118 118),(R u123 Z1406 123),(R u123 Z1406 123)⟩,(R u112 Z2472 112),Z4926,Z6797⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z6851 u118 118),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u21 Z1480 21),(R (R Z7802 u101 101) u125 125),(R u21 Z1480 21),(R u21 Z1480 21)⟩,(R u116 (R (R Z2677 u114 114) u115 115) 116),Z5072⟩,⟨⟨Z512,(R (R (R Z6993 u6 6) u70 70) u101 101),Z512,Z512⟩,(R (R Z1736 u33 33) u50 50),(R (R Z3205 u118 118) u125 125),Z5478⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z7313,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u112 Z2058 112),Z3517,(R (R Z6038 u6 6) u70 70)⟩,⟨⟨(R u32 Z1218 32),Z7522,(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2312,Z3831,(R Z6620 u101 101)⟩⟩,⟨⟨⟨Z141,(R (R (R Z6893 u6 6) u70 70) u101 101),Z141,Z141⟩,(R u32 Z1535 32),(R u119 (R u117 Z2828 117) 119),Z5166⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R (R (R Z7021 u6 6) u70 70) u125 125),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,Z1796,(R u112 (R u96 Z3309 96) 112),Z5624⟩,⟨⟨(R u51 Z945 51),(R Z7365 u118 118),(R u51 Z945 51),(R u51 Z945 51)⟩,(R (R (R Z2134 u73 73) u97 97) u121 121),Z3615,(R (R Z6092 u6 6) u70 70)⟩,⟨⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z7590,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,(R u48 Z2364 48),Z3872,(R (R Z6724 u6 6) u70 70)⟩⟩,⟨⟨⟨(R Z192 u67 67),(R (R Z6935 u6 6) u70 70),(R Z192 u67 67),(R Z192 u67 67)⟩,(R u32 Z1581 32),(R (R Z2993 u114 114) u121 121),Z5253⟩,⟨⟨Z653,Z7104,Z653,Z653⟩,(R u116 Z1860 116),Z3339,Z5744⟩,⟨⟨(R u116 Z1024 116),Z7437,(R u116 Z1024 116),(R u116 Z1024 116)⟩,Z2183,Z3670,Z6364⟩,⟨⟨Z1371,(R Z7697 u101 101),Z1371,Z1371⟩,(R u48 Z2411 48),Z4774,Z6770⟩⟩,⟨⟨⟨(R Z352 u67 67),(R (R Z6960 u6 6) u70 70),(R Z352 u67 67),(R Z352 u67 67)⟩,(R u96 Z1649 96),(R Z3078 u52 52),Z5293⟩,⟨⟨Z735,(R Z7149 u101 101),Z735,Z735⟩,(R (R (R Z1974 u70 70) u101 101) u118 118),Z3449,Z5865⟩,⟨⟨(R (R Z1147 u70 70) u118 118),Z7471,(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,(R u48 Z2253 48),Z3758,(R Z6540 u101 101)⟩,⟨⟨(R u32 Z1424 32),(R Z7745 u101 101),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u112 Z2477 112),Z5007,Z6808⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z6860 u101 101),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1485,(R (R Z7847 u118 118) u125 125),Z1485,Z1485⟩,Z2749,Z5104⟩,⟨⟨Z530,(R (R (R Z7000 u6 6) u70 70) u125 125),Z530,Z530⟩,(R (R Z1759 u97 97) u114 114),Z3211,Z5486⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7324 u101 101),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u112 Z2070 112),Z3524,(R (R Z6046 u6 6) u70 70)⟩,⟨⟨(R u96 Z1235 96),Z7532,(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2328,Z3858,(R (R Z6686 u118 118) u125 125)⟩⟩,⟨⟨⟨Z159,(R (R Z6917 u6 6) u70 70),Z159,Z159⟩,(R u96 Z1549 96),(R (R Z2865 u52 52) u55 55),Z5186⟩,⟨⟨(R Z591 u10 10),Z7055,(R Z591 u10 10),(R Z591 u10 10)⟩,(R (R (R Z1817 u67 67) u97 97) u115 115),Z3321,Z5679⟩,⟨⟨(R Z957 u17 17),(R (R Z7391 u118 118) u125 125),(R Z957 u17 17),(R Z957 u17 17)⟩,Z2141,Z3619,Z6127⟩,⟨⟨Z1309,Z7602,Z1309,Z1309⟩,(R u112 Z2378 112),Z3879,Z6732⟩⟩,⟨⟨⟨Z308,(R (R Z6939 u6 6) u70 70),Z308,Z308⟩,(R u96 Z1601 96),(R u123 Z3031 123),Z5261⟩,⟨⟨(R Z666 u73 73),(R Z7123 u118 118),(R Z666 u73 73),(R Z666 u73 73)⟩,Z1873,Z3395,Z5797⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z7444,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,(R Z2212 u59 59),Z3701,(R Z6384 u118 118)⟩,⟨⟨(R u123 Z1395 123),(R Z7704 u125 125),(R u123 Z1395 123),(R u123 Z1395 123)⟩,(R u112 Z2431 112),Z4816,Z6779⟩⟩,⟨⟨⟨(R Z377 u6 6),(R (R Z6964 u6 6) u70 70),(R Z377 u6 6),(R Z377 u6 6)⟩,(R u96 Z1654 96),Z3115,Z5305⟩,⟨⟨Z740,(R Z7164 u118 118),Z740,Z740⟩,Z1990,Z3456,(R (R Z5879 u6 6) u70 70)⟩,⟨⟨(R u21 Z1162 21),(R Z7487 u125 125),(R u21 Z1162 21),(R u21 Z1162 21)⟩,(R u48 Z2260 48),Z3762,Z6560⟩,⟨⟨(R u32 Z1431 32),(R (R Z7762 u118 118) u125 125),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2483 112),Z5057,Z6829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z6882 u125 125),(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1516 u85 85) u125 125),(R (R Z2756 u50 50) u53 53),Z5142⟩,⟨⟨Z544,(R (R Z7006 u6 6) u70 70),Z544,Z544⟩,Z1765,(R (R Z3236 u55 55) u59 59),Z5505⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R Z7345 u101 101),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,Z2084,Z3557,(R (R Z6058 u6 6) u70 70)⟩,⟨⟨(R u96 Z1247 96),(R Z7539 u101 101),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R (R Z2346 u101 101) u125 125),Z3862,(R (R Z6715 u6 6) u70 70)⟩⟩,⟨⟨⟨Z184,(R (R Z6922 u6 6) u70 70),Z184,Z184⟩,(R u96 Z1560 96),Z2962,Z5211⟩,⟨⟨Z621,(R Z7067 u125 125),Z621,Z621⟩,Z1848,Z3325,Z5706⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z7402,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,(R u74 Z2169 74),Z3635,(R Z6274 u118 118)⟩,⟨⟨(R u74 Z1336 74),(R (R Z7611 u101 101) u125 125),(R u74 Z1336 74),(R u74 Z1336 74)⟩,(R u112 Z2390 112),Z3884,(R Z6740 u101 101)⟩⟩,⟨⟨⟨(R Z326 u5 5),(R (R Z6948 u6 6) u70 70),(R Z326 u5 5),(R Z326 u5 5)⟩,(R u96 Z1606 96),(R u123 (R (R Z3046 u115 115) u121 121) 123),Z5265⟩,⟨⟨Z671,Z7130,Z671,Z671⟩,Z1924,Z3427,Z5813⟩,⟨⟨(R u21 Z1096 21),(R Z7452 u125 125),(R u21 Z1096 21),(R u21 Z1096 21)⟩,(R u123 Z2229 123),Z3708,Z6424⟩,⟨⟨(R u123 Z1401 123),(R (R Z7711 u101 101) u125 125),(R u123 Z1401 123),(R u123 Z1401 123)⟩,(R u48 Z2457 48),Z4900,(R Z6792 u125 125)⟩⟩,⟨⟨⟨(R Z405 u70 70),(R (R Z6982 u6 6) u70 70),(R Z405 u70 70),(R Z405 u70 70)⟩,(R u96 Z1658 96),(R (R Z3130 u53 53) u57 57),Z5368⟩,⟨⟨Z761,Z7298,Z761,Z761⟩,(R u119 Z2020 119),Z3491,(R (R Z5956 u6 6) u70 70)⟩,⟨⟨(R u119 Z1184 119),Z7494,(R u119 Z1184 119),(R u119 Z1184 119)⟩,(R u112 Z2273 112),Z3810,(R Z6572 u101 101)⟩,⟨⟨(R u96 Z1445 96),(R (R Z7775 u101 101) u125 125),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u51 (R u49 Z2591 49) 51),Z5062,(R Z6834 u118 118)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16003 ok16003)
