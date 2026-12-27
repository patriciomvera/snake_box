import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s40002 : Store4 := (node (node (node (node (node (node (lf 1335435) (lf 3539273) (lf 1107993268392067108) (lf 1335435)) (node (lf 11879702697) (lf 918834390481076278) (lf 11879702697) (lf 11879702697)) (node (lf 1062970472097464516) (lf 9150404811357684154414) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507057660081) (lf 13557047370) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 97316511015049) (lf 3473785) (lf 9002920942854914785348) (lf 97316511015049)) (node (lf 12416622745) (lf 1080981571400237142) (lf 12416622745) (lf 12416622745)) (node (lf 65426915254343) (lf 8855419042361449857082) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528306077785) (lf 7453232278088559411208) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 981886983818403978) (lf 981874339165716504) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12819226783) (lf 9371873814539030609944) (lf 12819226783) (lf 12819226783)) (node (lf 8389369933) (lf 141300398063649) (lf 8389369933) (lf 8389369933)) (node (lf 139104664527069) (lf 129749620244492) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 97318121824393) (lf 1080956280485314600) (lf 97318121824393) (lf 97318121824393)) (node (lf 99135754527527676485877768) (lf 7822203205952626606120) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1925283) (lf 1157552657918656538) (lf 1925283) (lf 1925283)) (node (lf 3375389) (lf 8707745986390446866446) (lf 3375389) (lf 3375389)))) (node (node (node (lf 109961364504713) (lf 3408215) (lf 1044926379994791974) (lf 109961364504713)) (node (lf 3959873587) (lf 954865386523361338) (lf 3959873587) (lf 3959873587)) (node (lf 114912858267791) (lf 9298113871936450363438) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846348531) (lf 17249026170) (lf 16846348531) (lf 16846348531))) (node (node (lf 116560313417880) (lf 3359103) (lf 127556637229126) (lf 116560313417880)) (node (lf 94905178124558541550665754) (lf 1144050657881211000) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973385289) (lf 8855401035659521736776) (lf 5973385289) (lf 5973385289)) (node (lf 9445854497302812360920) (lf 8707745983091911983112) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10551960982613844549646) (lf 918823944650850332) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1564849) (lf 7822203199355556839452) (lf 1564849) (lf 1564849)) (node (lf 6376087631) (lf 9127862280) (lf 6376087631) (lf 6376087631)) (node (lf 140204310257855) (lf 1107996566926999564) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 19998916652) (lf 954870334929666092) (lf 19998916652) (lf 19998916652)) (node (lf 8560262142083443769540) (lf 9371846801737359360040) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835670185) (lf 141304022384676) (lf 136904835670185) (lf 136904835670185)) (node (lf 3326245) (lf 9003056021156922195982) (lf 3326245) (lf 3326245)))) (node (node (node (lf 25840603766799) (lf 3228003) (lf 129753513033766) (lf 25840603766799)) (node (lf 16443220149) (lf 1080973872671359048) (lf 16443220149) (lf 16443220149)) (node (lf 5436448841) (lf 9371873829932193398836) (lf 5436448841) (lf 5436448841)) (node (lf 1135043461982863540) (lf 882780298318807048) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10330573028833030774792) (lf 837759150552727568) (lf 134155988795496) (lf 10330573028833030774792)) (node (lf 8389107765) (lf 8043492064049366286352) (lf 8389107765) (lf 8389107765)) (node (lf 9150562459341049888920) (lf 9372081008709192351820) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 13946306041455445950522) (lf 78067741605900) (lf 13946306041455445950522) (lf 13946306041455445950522))) (node (node (lf 1319069) (lf 810737553727979550) (lf 1319069) (lf 1319069)) (node (lf 1663171) (lf 9371927859933582409756) (lf 1663171) (lf 1663171)) (node (lf 17114587343) (lf 141300532297740) (lf 17114587343) (lf 17114587343)) (node (lf 3219847) (lf 693632411296284686) (lf 3219847) (lf 3219847))) (node (node (lf 129754989985965) (lf 927848737299611694) (lf 129754989985965) (lf 129754989985965)) (node (lf 129206375243915) (lf 9372080988917983051816) (lf 129206375243915) (lf 129206375243915)) (node (lf 1639378441399271468) (lf 1318962) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3227955) (lf 7453367395972985421850) (lf 3227955) (lf 3227955)))) (node (node (node (lf 113811198697611) (lf 3375473) (lf 1107994367903711282) (lf 113811198697611)) (node (lf 1515577) (lf 963883580894396494) (lf 1515577) (lf 1515577)) (node (lf 8855378520966094717072) (lf 9371900852629469298742) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140204444672215) (lf 7305604282303086018568) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 6107160603) (lf 734173610880778264) (lf 6107160603) (lf 6107160603)) (node (lf 4228341807) (lf 6420169582758764707864) (lf 4228341807) (lf 4228341807)) (node (lf 138003676356763) (lf 9372081013107238862932) (lf 138003676356763) (lf 138003676356763)) (node (lf 2072701) (lf 111055640756236) (lf 2072701) (lf 2072701))) (node (node (lf 819750800968704162) (lf 783718705078321192) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 179226167279687) (lf 8043708244528061857822) (lf 179226167279687) (lf 179226167279687)) (node (lf 1827025) (lf 17248141326) (lf 1827025) (lf 1827025)) (node (lf 3211535) (lf 7305658328797149446158) (lf 3211535) (lf 3211535))) (node (node (lf 96768768655502) (lf 900827139937992756) (lf 96768768655502) (lf 96768768655502)) (node (lf 51132458639373) (lf 8043699245025388494892) (lf 51132458639373) (lf 51132458639373)) (node (lf 7583948847) (lf 1157552660737228868) (lf 7583948847) (lf 7583948847)) (node (lf 3506497) (lf 91262820859940) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 22541666230281) (lf 3293515) (lf 1107994367903711268) (lf 22541666230281)) (node (lf 11879686289) (lf 963870386754863158) (lf 11879686289) (lf 11879686289)) (node (lf 44535523106831) (lf 9371783754641110941742) (lf 44535523106831) (lf 44535523106831)) (node (lf 1153054011597390000) (lf 1157559258209747018) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 792721505079378056) (lf 3219847) (lf 134153572876356) (lf 792721505079378056)) (node (lf 16711622809) (lf 1080983768276009050) (lf 16711622809) (lf 16711622809)) (node (lf 14564384967) (lf 9150666026733141884986) (lf 14564384967) (lf 14564384967)) (node (lf 113643749955258445950812216) (lf 9002758780282980319240) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10478164998020239958042) (lf 1144003925751349272) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 516157) (lf 9372062965723380514840) (lf 516157) (lf 516157)) (node (lf 14832853197) (lf 141303619682337) (lf 14832853197) (lf 14832853197)) (node (lf 9445872513899808129212) (lf 909834881834975244) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 128104447402121) (lf 1135014319756378152) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147973) (lf 9371729708147047514152) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 108856349065249) (lf 1908841) (lf 1908841)) (node (lf 3490077) (lf 8560181040999756775438) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10403045515) (lf 3440987) (lf 7453367402570055188518) (lf 10403045515)) (node (lf 11289920815357227335731) (lf 1080966176089964602) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 122609439662223) (lf 9371909855430677545006) (lf 122609439662223) (lf 122609439662223)) (node (lf 68727597867061) (lf 1157562558757945448) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14429708441) (lf 3506559) (lf 137452242026566) (lf 14429708441)) (node (lf 137451705696443) (lf 5829855753602429288464) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973286937) (lf 9371927884122838220872) (lf 5973286937) (lf 5973286937)) (node (lf 9445854496202495295672) (lf 8560199052099731406856) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 105014032031887) (lf 954870333855924252) (lf 105014032031887) (lf 105014032031887)) (node (lf 1548465) (lf 8043618171436002656284) (lf 1548465) (lf 1548465)) (node (lf 8523604055) (lf 1157559253780561928) (lf 8523604055) (lf 8523604055)) (node (lf 1153061709118423230) (lf 16375513100) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 7315267629) (lf 1080958479508570156) (lf 7315267629) (lf 7315267629)) (node (lf 8560262142083443769480) (lf 9298086847040151207976) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136355079848104) (lf 11141390374) (lf 136355079848104) (lf 136355079848104)) (node (lf 3309863) (lf 1062934181702828058) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1215997190170869775) (lf 3178857) (lf 8707908129171172032550) (lf 1215997190170869775)) (node (lf 34638307680295) (lf 1135017070347386952) (lf 34638307680295) (lf 34638307680295)) (node (lf 5436416017) (lf 9372026952319524274228) (lf 5436416017) (lf 5436416017)) (node (lf 2023543) (lf 1044909887320064008) (lf 2023543) (lf 2023543))) (node (node (lf 1777817) (lf 927848735286345744) (lf 137454792163436) (lf 1777817)) (node (lf 12685107381) (lf 7600842263873569800208) (lf 12685107381) (lf 12685107381)) (node (lf 67626206978075) (lf 9371909873022863589454) (lf 67626206978075) (lf 67626206978075)) (node (lf 140204713140459) (lf 9529573388) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 29140078370853) (lf 900809546275553310) (lf 29140078370853) (lf 29140078370853)) (node (lf 178125984563269) (lf 9372080982320913285148) (lf 178125984563269) (lf 178125984563269)) (node (lf 778329) (lf 141302814277644) (lf 778329) (lf 778329)) (node (lf 3416479) (lf 8559982882616152113166) (lf 3416479) (lf 3416479))) (node (node (lf 401455) (lf 963877534318641198) (lf 401455) (lf 401455)) (node (lf 8634004080183119200394) (lf 9371729710346070769708) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 130307900154029) (lf 141303082745906) (lf 130307900154029) (lf 130307900154029)) (node (lf 3424565) (lf 9224263834251578359834) (lf 3424565) (lf 3424565)))) (node (node (node (lf 927837190414786698) (lf 3482023) (lf 1126010965704917042) (lf 927837190414786698)) (node (lf 8120639543) (lf 1117005968225271886) (lf 8120639543) (lf 8120639543)) (node (lf 1531274456747122756) (lf 9372026953419035902006) (lf 1531274456747122756) (lf 1531274456747122756)) (node (lf 140204310192311) (lf 882780298319003656) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 102815008792731) (lf 878296495538143256) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228309023) (lf 7600761203478323494936) (lf 4228309023) (lf 4228309023)) (node (lf 1126021967399051418) (lf 9372081014206750490710) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 68727732019293) (lf 135247849357324) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1384489) (lf 837761900606865448) (lf 1384489) (lf 1384489)) (node (lf 113263121064130) (lf 8043744273325080887326) (lf 113263121064130) (lf 113263121064130)) (node (lf 1810641) (lf 1098956383061966862) (lf 1810641) (lf 1810641)) (node (lf 3375377) (lf 8707610878401625505806) (lf 3375377) (lf 3375377))) (node (node (lf 1450033) (lf 954862087988478004) (lf 1450033) (lf 1450033)) (node (lf 100344827939109294114897932) (lf 9371873825534146887724) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 201218144714798) (lf 1157562556342026308) (lf 201218144714798) (lf 201218144714798)) (node (lf 3195205) (lf 1062940778772611108) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1188989885655154697) (lf 3490125) (lf 15838576676) (lf 1188989885655154697)) (node (lf 16174686353) (lf 1116992774085738550) (lf 16174686353) (lf 16174686353)) (node (lf 6375989323) (lf 9371846805035894243374) (lf 6375989323) (lf 6375989323)) (node (lf 7986913395) (lf 17248878696) (lf 7986913395) (lf 7986913395))) (node (node (lf 936845490254913672) (lf 3342715) (lf 9003074065242245660740) (lf 936845490254913672)) (node (lf 4228341811) (lf 1144034163059310682) (lf 4228341811) (lf 4228341811)) (node (lf 16577716439) (lf 9372062984415078187066) (lf 16577716439) (lf 16577716439)) (node (lf 136905775554777) (lf 891787497708077064) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14832345243) (lf 878296495806578716) (lf 14832345243) (lf 14832345243)) (node (lf 499769) (lf 8043492070646436053020) (lf 499769) (lf 499769)) (node (lf 16980353237) (lf 1157509775756574728) (lf 16980353237) (lf 16980353237)) (node (lf 69827243728991) (lf 1107993268392067084) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 1044936280432255142) (lf 819749701120606252) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 128107668906183) (lf 9297978760649094119464) (lf 128107668906183) (lf 128107668906183)) (node (lf 66527500509225) (lf 1056804) (lf 66527500509225) (lf 66527500509225)) (node (lf 3440927) (lf 111060204470286) (lf 3440927) (lf 3440927)))) (node (node (node (lf 24740957921293) (lf 3408225) (lf 9002893904764476096550) (lf 24740957921293)) (node (lf 64325524299827) (lf 1144016570873266234) (lf 64325524299827) (lf 64325524299827)) (node (lf 999913480378728590) (lf 9372026949020989390894) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 139104933028083) (lf 1157560360539963508) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14362591384) (lf 734172510832263184) (lf 127556905664586) (lf 14362591384)) (node (lf 137451705688218) (lf 6862873421732043227152) (lf 137451705688218) (lf 137451705688218)) (node (lf 16711885015) (lf 8855365009061525962828) (lf 16711885015) (lf 16711885015)) (node (lf 69827377979451) (lf 134149546344456) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 14966579343) (lf 1116982328255512604) (lf 14966579343) (lf 14966579343)) (node (lf 1515681) (lf 8043699236229295472668) (lf 1515681) (lf 1515681)) (node (lf 8523603999) (lf 141296773742604) (lf 8523603999) (lf 8523603999)) (node (lf 1056893) (lf 1099005860212703244) (lf 1056893) (lf 1056893))) (node (node (lf 7315365933) (lf 1144008874291871788) (lf 7315365933) (lf 7315365933)) (node (lf 181424653697099) (lf 9150548923247225389096) (lf 181424653697099) (lf 181424653697099)) (node (lf 1941613) (lf 1062940778772611105) (lf 1941613) (lf 1941613)) (node (lf 3162411) (lf 91269800181786) (lf 3162411) (lf 3162411)))) (node (node (node (lf 87420906365067) (lf 3178861) (lf 13153894450) (lf 87420906365067)) (node (lf 12416639143) (lf 963882481382768716) (lf 12416639143) (lf 12416639143)) (node (lf 16174948559) (lf 8855337975369133785142) (lf 16174948559) (lf 16174948559)) (node (lf 69827109511223) (lf 6124958618387998687240) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1269787) (lf 1080953530431176720) (lf 9003074085033454960744) (lf 1269787)) (node (lf 12685058221) (lf 8043681215233716191248) (lf 12685058221) (lf 12685058221)) (node (lf 67626072629275) (lf 9298239990318203011150) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204578660539) (lf 84664811470860) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 160532187676709) (lf 963859941058854942) (lf 160532187676709) (lf 160532187676709)) (node (lf 954875284611965122) (lf 8043555122140730982430) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 761945) (lf 141304022384652) (lf 761945) (lf 761945)) (node (lf 3547567) (lf 891790796242845710) (lf 3547567) (lf 3547567))) (node (node (lf 4228243471) (lf 1080971124630487086) (lf 4228243471) (lf 4228243471)) (node (lf 44535388921925) (lf 9297969755648862617644) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104127393965) (lf 141304022384690) (lf 139104127393965) (lf 139104127393965)) (node (lf 3522871) (lf 129752707727386) (lf 3522871) (lf 3522871)))) (node (node (node (lf 26939175854093) (lf 3342709) (lf 16509747250) (lf 26939175854093)) (node (lf 3825541145) (lf 963886879429279828) (lf 3825541145) (lf 3825541145)) (node (lf 14564368581) (lf 9298059835337991585850) (lf 14564368581) (lf 14564368581)) (node (lf 1144050661371592886) (lf 1044909887320260616) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 120409073885339) (lf 819744752580083736) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341855) (lf 6420178589958019465240) (lf 8523341855) (lf 8523341855)) (node (lf 1810525) (lf 9298276025712291807322) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658288700) (lf 1044926379994693644) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 57727112241189) (lf 918841537642201128) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120453701) (lf 9298140884738121613342) (lf 44535120453701) (lf 44535120453701)) (node (lf 2105561) (lf 1157532866709061658) (lf 2105561) (lf 2105561)) (node (lf 3490065) (lf 882783596854001678) (lf 3490065) (lf 3490065))) (node (node (lf 7583703087) (lf 981891933230809140) (lf 7583703087) (lf 7583703087)) (node (lf 130305886871749) (lf 9298140892434703007788) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584194641) (lf 17248600134) (lf 7584194641) (lf 7584194641)) (node (lf 3162439) (lf 129749620244516) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 110511187435657) (lf 3424597) (lf 1062977062656868388) (lf 110511187435657)) (node (lf 63225610018867) (lf 900822190994817082) (lf 63225610018867) (lf 63225610018867)) (node (lf 6375989263) (lf 8855364992568851546158) (lf 6375989263) (lf 6375989263)) (node (lf 7986896947) (lf 17248977012) (lf 7986896947) (lf 7986896947))) (node (node (lf 14295670937) (lf 3441021) (lf 111063962566726) (lf 14295670937)) (node (lf 3959840795) (lf 1144046257687216240) (lf 3959840795) (lf 3959840795)) (node (lf 5973401685) (lf 8855365006862502707272) (lf 5973401685) (lf 5973401685)) (node (lf 136905775325369) (lf 7305793433487435923464) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 52231030431771) (lf 819744752848519196) (lf 52231030431771) (lf 52231030431771)) (node (lf 401441) (lf 6862963500321660567580) (lf 401441) (lf 401441)) (node (lf 16980353181) (lf 1157533965012746248) (lf 16980353181) (lf 16980353181)) (node (lf 115457138711704186634616894) (lf 13556596748) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1044936280432255112) (lf 918828892922937388) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 114912455598217) (lf 9371783751342576058408) (lf 114912455598217) (lf 114912455598217)) (node (lf 1621361843598065704) (lf 141303082745892) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3178789) (lf 134149948997646) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1206988891270283277) (lf 3514795) (lf 9076689888258703278118) (lf 1206988891270283277)) (node (lf 11363464596172608782372) (lf 927851487487967304) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 5436465229) (lf 8043618184630142189620) (lf 5436465229) (lf 5436465229)) (node (lf 139104933028021) (lf 639585914816921608) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1253401) (lf 783715955024183312) (lf 137452510462026) (lf 1253401)) (node (lf 4094124061) (lf 6641539514444890226704) (lf 4094124061) (lf 4094124061)) (node (lf 14564368537) (lf 9298140910026889052236) (lf 14564368537) (lf 14564368537)) (node (lf 69827243696219) (lf 9003056017858387312648) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 270365) (lf 1144021518205829148) (lf 270365) (lf 270365)) (node (lf 2105505) (lf 9371900838335818137628) (lf 2105505) (lf 2105505)) (node (lf 14967070879) (lf 3355713548) (lf 14967070879) (lf 14967070879)) (node (lf 2105597) (lf 1126029657402867724) (lf 2105597) (lf 2105597))) (node (node (lf 90673421238059478307602444) (lf 900815593925050414) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 129206509478091) (lf 9298140890235679752232) (lf 129206509478091) (lf 129206509478091)) (node (lf 68726792233005) (lf 141300398063666) (lf 68726792233005) (lf 68726792233005)) (node (lf 3326251) (lf 10335174682) (lf 3326251) (lf 3326251)))) (node (node (node (lf 113810124972175) (lf 3244399) (lf 909835981346619442) (lf 113810124972175)) (node (lf 135802505322663) (lf 1135019267223158860) (lf 135802505322663) (lf 135802505322663)) (node (lf 14027432081) (lf 7896134305132256542774) (lf 14027432081) (lf 14027432081)) (node (lf 69826975031351) (lf 8559928836122088685576) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 3959660571) (lf 1135014318145765392) (lf 3959660571) (lf 3959660571)) (node (lf 16980091053) (lf 9372062961325334003728) (lf 16980091053) (lf 16980091053)) (node (lf 121510733373595) (lf 9371909876321398472788) (lf 121510733373595) (lf 121510733373595)) (node (lf 9372081034555501002938) (lf 1125984577425457164) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 161631296618535) (lf 1116982328389730334) (lf 161631296618535) (lf 161631296618535)) (node (lf 1630279) (lf 9297996769550045495326) (lf 1630279) (lf 1630279)) (node (lf 729121) (lf 1157516373229092878) (lf 729121) (lf 729121)) (node (lf 3293449) (lf 1062927584633061390) (lf 3293449) (lf 3293449))) (node (node (lf 97318524477583) (lf 1144009973803499566) (lf 97318524477583) (lf 97318524477583)) (node (lf 42336231399437) (lf 7527172396562072010796) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135037413930401964) (lf 1157536168062566468) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3375425) (lf 9003074042152501477402) (lf 3375425) (lf 3375425)))) (node (node (node (lf 82208726765350394861289480) (lf 3375481) (lf 1126034055449444402) (lf 82208726765350394861289480)) (node (lf 12416639145) (lf 1117009266760155220) (lf 12416639145) (lf 12416639145)) (node (lf 16443482325) (lf 8855364999165921312826) (lf 16443482325) (lf 16443482325)) (node (lf 66528440393817) (lf 1125974681820889096) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 120409073868939) (lf 918823944382414872) (lf 120409073868939) (lf 120409073868939)) (node (lf 17114325179) (lf 7822176175558769311768) (lf 17114325179) (lf 17114325179)) (node (lf 6241869853) (lf 9372063014101892137072) (lf 6241869853) (lf 6241869853)) (node (lf 139105067245789) (lf 108856349179916) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 57727112224777) (lf 954870334661230632) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874311) (lf 9372062969021915398174) (lf 57729796874311) (lf 57729796874311)) (node (lf 9445732885817342951584) (lf 10335035418) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3424537) (lf 1044913185855258638) (lf 3424537) (lf 3424537))) (node (node (lf 3288670225) (lf 1144013272338382900) (lf 3288670225) (lf 3288670225)) (node (lf 8707854109071898132676) (lf 9372080991117006307372) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129722695729) (lf 1157560357452955718) (lf 62129722695729) (lf 62129722695729)) (node (lf 3293511) (lf 909834881834975268) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 1597579) (lf 3162443) (lf 13288128548) (lf 1597579)) (node (lf 11879702673) (lf 927841589735833654) (lf 11879702673) (lf 11879702673)) (node (lf 1062970472298815684) (lf 7600896323561772761134) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 132506789224625) (lf 17248632906) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 114908697059465) (lf 3506553) (lf 9224281871739832057924) (lf 114908697059465)) (node (lf 16711622837) (lf 1117010366271782998) (lf 16711622837) (lf 16711622837)) (node (lf 1540295950055702615) (lf 9150566947541339553850) (lf 1540295950055702615) (lf 1540295950055702615)) (node (lf 66528306077753) (lf 91268592222216) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 981886983952621706) (lf 1080953530968047640) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 17114325167) (lf 9371900836136794882072) (lf 17114325167) (lf 17114325167)) (node (lf 6241755165) (lf 141300800765985) (lf 6241755165) (lf 6241755165)) (node (lf 139104664527037) (lf 134148203626508) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 128104984289447) (lf 1080971124227833896) (lf 128104984289447) (lf 128104984289447)) (node (lf 99135754527527676485861384) (lf 8855220874082240544808) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1990851) (lf 1157554856941944858) (lf 1990851) (lf 1990851)) (node (lf 3391773) (lf 9076680867865308987406) (lf 3391773) (lf 3391773)))) (node (node (node (lf 109962438246537) (lf 3424599) (lf 1062940778772709414) (lf 109962438246537)) (node (lf 63225878470707) (lf 963872585778118714) (lf 63225878470707) (lf 63225878470707)) (node (lf 122609439695047) (lf 9371900848231422787630) (lf 122609439695047) (lf 122609439695047)) (node (lf 2007157) (lf 1157554862176436328) (lf 2007157) (lf 2007157))) (node (node (lf 14228553880) (lf 3383707) (lf 129755660517446) (lf 14228553880)) (node (lf 138001394393243) (lf 1144052854756982908) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901717) (lf 9150548940839411433544) (lf 8120901717) (lf 8120901717)) (node (lf 9445854497302812360888) (lf 108860778528776) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10671579279) (lf 927831143905607708) (lf 10671579279) (lf 10671579279)) (node (lf 1564833) (lf 9297942725255005323292) (lf 1564833) (lf 1564833)) (node (lf 8523604059) (lf 1044909887320236040) (lf 8523604059) (lf 8523604059)) (node (lf 1153061709118619870) (lf 1126010965704917004) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 19998916654) (lf 963864889196724268) (lf 19998916654) (lf 19998916654)) (node (lf 7969930299079227113608) (lf 7822347321140702724136) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136355549880520) (lf 1157532867514368038) (lf 136355549880520) (lf 136355549880520)) (node (lf 3162407) (lf 9076897040647423164430) (lf 3162407) (lf 3162407)))) (node (node (node (lf 43432789811215) (lf 3260771) (lf 134151559610406) (lf 43432789811215)) (node (lf 134153036562613) (lf 1080973874818842696) (lf 134153036562613) (lf 134153036562613)) (node (lf 7583965261) (lf 9371900851529957670964) (lf 7583965261) (lf 7583965261)) (node (lf 1117027414004367540) (lf 891787497707765768) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 10330573028833030774792) (lf 900809545336029200) (lf 135255500439656) (lf 10330573028833030774792)) (node (lf 4094009373) (lf 9297870661063897497616) (lf 4094009373) (lf 4094009373)) (node (lf 1794139) (lf 8855401038958056620110) (lf 1794139) (lf 1794139)) (node (lf 13946297033705831219258) (lf 747675606019325964) (lf 13946297033705831219258) (lf 13946297033705831219258))) (node (node (lf 1319065) (lf 819744752982736926) (lf 1319065) (lf 1319065)) (node (lf 1613893) (lf 9298239962830412316700) (lf 1613893) (lf 1613893)) (node (lf 14966972575) (lf 141300800765964) (lf 14966972575) (lf 14966972575)) (node (lf 3252619) (lf 7305604285601620901902) (lf 3252619) (lf 3252619))) (node (node (lf 15839232173) (lf 954858789453594670) (lf 15839232173) (lf 15839232173)) (node (lf 129207314800843) (lf 7600842279266732589100) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104396091627) (lf 1056818) (lf 139104396091627) (lf 139104396091627)) (node (lf 3326259) (lf 107762474844186) (lf 3326259) (lf 3326259)))) (node (node (node (lf 113811198828687) (lf 3408241) (lf 1126008766681628722) (lf 113811198828687)) (node (lf 3825655861) (lf 981897979403911246) (lf 3825655861) (lf 3825655861)) (node (lf 1744981) (lf 9371909859828724056118) (lf 1744981) (lf 1744981)) (node (lf 140204444672183) (lf 84671522357256) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 50031738740763) (lf 878288798956634136) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341791) (lf 6862891440528599253016) (lf 4228341791) (lf 4228341791)) (node (lf 138003407790235) (lf 9150666042126304673878) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727732084845) (lf 294924) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 95668787273890) (lf 878297596123529256) (lf 95668787273890) (lf 95668787273890)) (node (lf 179226167328839) (lf 9371873817837565493278) (lf 179226167328839) (lf 179226167328839)) (node (lf 2105567) (lf 1157552657113350158) (lf 2105567) (lf 2105567)) (node (lf 3244303) (lf 7453232281387094294542) (lf 3244303) (lf 3244303))) (node (node (lf 104465417232526) (lf 918833290969448500) (lf 104465417232526) (lf 104465417232526)) (node (lf 59928551661581) (lf 9371864818334892130348) (lf 59928551661581) (lf 59928551661581)) (node (lf 8523472943) (lf 1157554859760517188) (lf 8523472943) (lf 8523472943)) (node (lf 3522881) (lf 882796790993436708) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 40133852274697) (lf 3342667) (lf 13556596772) (lf 40133852274697)) (node (lf 16174686381) (lf 981884785264377910) (lf 16174686381) (lf 16174686381)) (node (lf 52232104534087) (lf 7600959373956556062766) (lf 52232104534087) (lf 52232104534087)) (node (lf 1153054011328954544) (lf 1157560357721391178) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 936836693155233928) (lf 3244411) (lf 135253084520516) (lf 936836693155233928)) (node (lf 9150418326558640242840) (lf 1080983770423492698) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 16577667287) (lf 9298239979323086733370) (lf 16577667287) (lf 16577667287)) (node (lf 113643749955258445145505848) (lf 9076545756577952743432) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 85837127663781805736280076) (lf 734173611149213724) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516153) (lf 9372080980121890029592) (lf 516153) (lf 516153)) (node (lf 16980353243) (lf 141303753916449) (lf 16980353243) (lf 16980353243)) (node (lf 9445872510601273245884) (lf 13153894412) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 128104984289417) (lf 1144006675268616232) (lf 128104984289417) (lf 128104984289417)) (node (lf 110514274869385) (lf 7379517376979811090472) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642313) (lf 141300532297764) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522845) (lf 8707754993589701623822) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13624270987) (lf 3539291) (lf 107763280150566) (lf 13624270987)) (node (lf 1482805) (lf 1080971125435793466) (lf 1482805) (lf 1482805)) (node (lf 999913480378728646) (lf 9298140893534214635566) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 66528305913909) (lf 1157559260491448428) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14429905049) (lf 3539327) (lf 8707908146763358076998) (lf 14429905049)) (node (lf 1126004373065261210) (lf 6346364587667236257808) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8120901657) (lf 9372026963314640552008) (lf 8120901657) (lf 8120901657)) (node (lf 2056315) (lf 8707773004689676255240) (lf 2056315) (lf 2056315))) (node (node (lf 122606218076303) (lf 963859940924637212) (lf 122606218076303) (lf 122606218076303)) (node (lf 1548449) (lf 9297996768450533867548) (lf 1548449) (lf 1548449)) (node (lf 6376054815) (lf 1107974028146950152) (lf 6376054815) (lf 6376054815)) (node (lf 1153061708849987774) (lf 16509747212) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 4094009381) (lf 1116987276527599660) (lf 4094009381) (lf 4094009381)) (node (lf 8560262142083443753096) (lf 9371873823335123632168) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846266603) (lf 17248337958) (lf 16846266603) (lf 16846266603)) (node (lf 3326247) (lf 1098962979258662938) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1216014782356914191) (lf 3211625) (lf 9076843010646034153510) (lf 1216014782356914191)) (node (lf 65424633258023) (lf 1144024267454660680) (lf 65424633258023) (lf 65424633258023)) (node (lf 7583965201) (lf 9372080995515052818484) (lf 7583965201) (lf 7583965201)) (node (lf 69827109511283) (lf 1062924286097981448) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 14563877001) (lf 954852740864573456) (lf 135256305746036) (lf 14563877001)) (node (lf 12685107373) (lf 9371729694952907980816) (lf 12685107373) (lf 12685107373)) (node (lf 67626341195851) (lf 9298140911126400680014) (lf 67626341195851) (lf 67626341195851)) (node (lf 140204713140443) (lf 1044913185854963724) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1315079681447624741) (lf 918823944785068062) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 178126521434181) (lf 8043537107742221467678) (lf 178126521434181) (lf 178126521434181)) (node (lf 778321) (lf 141303082745868) (lf 778321) (lf 778321)) (node (lf 3449251) (lf 9224065669270903930894) (lf 3449251) (lf 3449251))) (node (node (lf 4228243495) (lf 981880387217866798) (lf 4228243495) (lf 4228243495)) (node (lf 8634058123378647646346) (lf 6862999537914772619308) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 139104396091597) (lf 141303619682354) (lf 139104396091597) (lf 139104396091597)) (node (lf 3506485) (lf 111061009776666) (lf 3506485) (lf 3506485)))) (node (node (node (lf 927837191354310794) (lf 3506545) (lf 15570108466) (lf 927837191354310794)) (node (lf 3825639465) (lf 1135020366734786638) (lf 3825639465) (lf 3825639465)) (node (lf 1531287651155116117) (lf 9372062982216054931510) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 1144050661371822294) (lf 891787497707962376) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 120407194837147) (lf 783715955561054232) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341879) (lf 7895909108658213191704) (lf 8523341879) (lf 8523341879)) (node (lf 9224371956933029609626) (lf 9150666044325327929434) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727732019261) (lf 137447141048332) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 26940786663461) (lf 900812295390167080) (lf 26940786663461) (lf 26940786663461)) (node (lf 117661167575234) (lf 9371909846634584522782) (lf 117661167575234) (lf 117661167575234)) (node (lf 2105565) (lf 1157559254183215118) (lf 2105565) (lf 2105565)) (node (lf 3408145) (lf 9002758783581515202574) (lf 3408145) (lf 3408145))) (node (node (lf 3288719405) (lf 954870335466537012) (lf 3288719405) (lf 3288719405)) (node (lf 114912724082885) (lf 9150539918246993887276) (lf 114912724082885) (lf 114912724082885)) (node (lf 201219084238894) (lf 909835981346619425) (lf 201219084238894) (lf 201219084238894)) (node (lf 3227973) (lf 108856349179940) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1188989886728896521) (lf 3359055) (lf 16375513124) (lf 1188989886728896521)) (node (lf 8855234388183685070992) (lf 1135007172595253302) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 52232104534031) (lf 8855355985369596788782) (lf 52232104534031) (lf 52232104534031)) (node (lf 8255348851) (lf 15839010924) (lf 8255348851) (lf 8255348851))) (node (node (lf 417819) (lf 3375485) (lf 9076861041537218084932) (lf 417819)) (node (lf 67624193450035) (lf 1117024659922944112) (lf 67624193450035) (lf 67624193450035)) (node (lf 16577650887) (lf 9372080998813587701818) (lf 16577650887) (lf 16577650887)) (node (lf 136905775554745) (lf 9127215112) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14832607389) (lf 783715955829489692) (lf 14832607389) (lf 14832607389)) (node (lf 499745) (lf 9371657643955939688476) (lf 499745) (lf 499745)) (node (lf 14832803997) (lf 74769206878216) (lf 14832803997) (lf 14832803997)) (node (lf 69827243728959) (lf 13288128524) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 1044931881915957384) (lf 837764099630121004) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 119310502125705) (lf 9371765736944066543656) (lf 119310502125705) (lf 119310502125705)) (node (lf 1621361844068098120) (lf 2105380) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3473695) (lf 8707773007988211138574) (lf 3473695) (lf 3473695)))) (node (node (node (lf 42333143965709) (lf 3440993) (lf 9076680881059448520742) (lf 42333143965709)) (node (lf 64324987412517) (lf 918844286085726280) (lf 64324987412517) (lf 64324987412517)) (node (lf 999913480378695822) (lf 9372062977818008420398) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 139104664576213) (lf 1157562559563251828) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117659959279768) (lf 734173610343907344) (lf 129755928952906) (lf 117659959279768)) (node (lf 1548349) (lf 7379382255796850196496) (lf 1548349) (lf 1548349)) (node (lf 14564384921) (lf 9298086866831360507980) (lf 14564384921) (lf 14564384921)) (node (lf 68727732068443) (lf 135249057988616) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 8191210140627843104910) (lf 1134996726765027356) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 2105529) (lf 9298077833243826683932) (lf 2105529) (lf 2105529)) (node (lf 14967070935) (lf 84664610144268) (lf 14967070935) (lf 14967070935)) (node (lf 1056889) (lf 1108013059601661964) (lf 1056889) (lf 1056889))) (node (node (lf 7315234829) (lf 810743601377476654) (lf 7315234829) (lf 7315234829)) (node (lf 181425459003467) (lf 9371909852132142661672) (lf 181425459003467) (lf 181425459003467)) (node (lf 68727060930637) (lf 1157554857747251238) (lf 68727060930637) (lf 68727060930637)) (node (lf 3195179) (lf 9224119719063502241818) (lf 3195179) (lf 3195179)))) (node (node (node (lf 96216999387275) (lf 3244397) (lf 1044942872669356082) (lf 96216999387275)) (node (lf 135802102669479) (lf 981896879892283468) (lf 135802102669479) (lf 135802102669479)) (node (lf 14027448465) (lf 9150485880549023481910) (lf 14027448465) (lf 14027448465)) (node (lf 66528440148023) (lf 639585917232857096) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 2080612379) (lf 1080971122617221136) (lf 9224471044914414518380) (lf 2080612379)) (node (lf 12685058205) (lf 9371873810140984098832) (lf 12685058205) (lf 12685058205)) (node (lf 12765696389844770185242) (lf 9372026966613175435342) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 138004481663163) (lf 84665750994956) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1315079681447624741) (lf 981874339568369694) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 112163609419970) (lf 8043591150937750011934) (lf 112163609419970) (lf 112163609419970)) (node (lf 761889) (lf 693632416597884942) (lf 761889) (lf 761889)) (node (lf 3383707) (lf 909805195020763150) (lf 3383707) (lf 3383707))) (node (node (lf 516143) (lf 1116988376039227438) (lf 516143) (lf 516143)) (node (lf 59928820162635) (lf 9371765739143089799212) (lf 59928820162635) (lf 59928820162635)) (node (lf 1135039063399416012) (lf 891820483057057825) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3359035) (lf 134150754304026) (lf 3359035) (lf 3359035)))) (node (node (node (lf 44531361898509) (lf 3211639) (lf 16778215474) (lf 44531361898509)) (node (lf 8120639529) (lf 981901277938794580) (lf 8120639529) (lf 8120639529)) (node (lf 16443449557) (lf 9371846811632964010042) (lf 16443449557) (lf 16443449557)) (node (lf 1144050111280234678) (lf 1062924286098178056) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 102815008776331) (lf 837759151089598488) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819325111) (lf 6862900447727854010392) (lf 12819325111) (lf 12819325111)) (node (lf 6241869909) (lf 9372063002007264231514) (lf 6241869909) (lf 6241869909)) (node (lf 114852675792889672121417788) (lf 1062940778772611084) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 57727649128487) (lf 927833893154439208) (lf 57727649128487) (lf 57727649128487)) (node (lf 48933166964805) (lf 9371927861033094037534) (lf 48933166964805) (lf 48933166964805)) (node (lf 1777825) (lf 891797397272313882) (lf 1777825) (lf 1777825)) (node (lf 3522833) (lf 891790796242960398) (lf 3522833) (lf 3522833))) (node (node (lf 3288703017) (lf 1080962877555081268) (lf 3288703017) (lf 3288703017)) (node (lf 130306960629963) (lf 9371927868729675431980) (lf 130306960629963) (lf 130306960629963)) (node (lf 7584161873) (lf 1157552660871446598) (lf 7584161873) (lf 7584161873)) (node (lf 3211591) (lf 135247849472036) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 110512261177481) (lf 3490133) (lf 1108013059601661988) (lf 110512261177481)) (node (lf 3959857203) (lf 900827140340645946) (lf 3959857203) (lf 3959857203)) (node (lf 100948774286038799349235726) (lf 9150512897748741242926) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8255332403) (lf 16509747233) (lf 8255332403) (lf 8255332403))) (node (node (lf 14295670941) (lf 3473789) (lf 8707773038774536716358) (lf 14295670941)) (node (lf 8254873651) (lf 1144046259834699888) (lf 8254873651) (lf 8254873651)) (node (lf 5973401673) (lf 9150512912042392404040) (lf 5973401673) (lf 5973401673)) (node (lf 136905641238745) (lf 7453367386077380771848) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10551960966121102983182) (lf 837759151358033948) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 96718788214909369626001440) (lf 9297933718055750565916) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 9298154428528259072156) (lf 1157536164036034568) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 140204578889951) (lf 1044946171204288524) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 3959808045) (lf 918841537910636588) (lf 3959808045) (lf 3959808045)) (node (lf 128107668906181) (lf 7600959370658021179432) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803273) (lf 141303619682340) (lf 136905372803273) (lf 136905372803273)) (node (lf 3195173) (lf 135249460641806) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1207006484530069517) (lf 3539297) (lf 111061815083046) (lf 1207006484530069517)) (node (lf 11363716799950966136882) (lf 954873083104755784) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5436465225) (lf 7600959377255090946100) (lf 5436465225) (lf 5436465225)) (node (lf 136905641074869) (lf 74769206706184) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1261038684137005064) (lf 878297594512916496) (lf 9003074068540780544074) (lf 1261038684137005064)) (node (lf 8389107771) (lf 6862900443329807499280) (lf 8389107771) (lf 8389107771)) (node (lf 16711885001) (lf 9150666036628746534988) (lf 16711885001) (lf 16711885001)) (node (lf 69827243696187) (lf 9076842994153359736840) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 270361) (lf 756694358199435294) (lf 270361) (lf 270361)) (node (lf 9445588753034933305504) (lf 8855419025868775440412) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967038159) (lf 8657453068) (lf 14967038159) (lf 14967038159)) (node (lf 2105593) (lf 1108019656671526924) (lf 2105593) (lf 2105593))) (node (node (lf 12617908397) (lf 900827139535339566) (lf 12617908397) (lf 12617908397)) (node (lf 113813212455051) (lf 9371927866530652176424) (lf 113813212455051) (lf 113813212455051)) (node (lf 1639378441600868428) (lf 141300532297778) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3391789) (lf 1062934181702942746) (lf 3391789) (lf 3391789)))) (node (node (node (lf 113811198713999) (lf 3285391) (lf 13288128562) (lf 113811198713999)) (node (lf 16577454263) (lf 1144026466477916236) (lf 16577454263) (lf 16577454263)) (node (lf 16174948553) (lf 9150512902146787754038) (lf 16174948553) (lf 16174948553)) (node (lf 13798732086666477846582) (lf 8707502788712033533960) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 6107144219) (lf 1144003925214478352) (lf 6107144219) (lf 6107144219)) (node (lf 16980091037) (lf 9372080975723843518480) (lf 16980091037) (lf 16980091037)) (node (lf 138003542139035) (lf 9371927890719907987540) (lf 138003542139035) (lf 138003542139035)) (node (lf 9372081034554964132026) (lf 3355738124) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 161631833489447) (lf 1134996726899245086) (lf 161631833489447) (lf 161631833489447)) (node (lf 47834058006599) (lf 9371783745845017919518) (lf 47834058006599) (lf 47834058006599)) (node (lf 106390194915959185433296928) (lf 78073983025166) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3178765) (lf 1098956382188896270) (lf 3178765) (lf 3178765))) (node (node (lf 105015105872015) (lf 819754099167117364) (lf 105015105872015) (lf 105015105872015)) (node (lf 59929625469003) (lf 8855337969871575646252) (lf 59929625469003) (lf 59929625469003)) (node (lf 1135039063399170220) (lf 13154656324) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3408193) (lf 9224434971037418749978) (lf 3408193) (lf 3408193)))) (node (node (node (lf 82209907429036952849072140) (lf 3408249) (lf 108864805060676) (lf 82209907429036952849072140)) (node (lf 12416639129) (lf 1135023665269669972) (lf 12416639129) (lf 12416639129)) (node (lf 16443416773) (lf 9298086856935755857978) (lf 16443416773) (lf 16443416773)) (node (lf 66528440393785) (lf 747672308289945608) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 837756402579759242) (lf 927831143637172248) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12819292335) (lf 7600842268271616311320) (lf 12819292335) (lf 12819292335)) (node (lf 6241820749) (lf 9372081028500401651824) (lf 6241820749) (lf 6241820749)) (node (lf 139105067245757) (lf 111055640870924) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 57727649128457) (lf 963862690173468712) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729259986953) (lf 9372080983420424912926) (lf 57729259986953) (lf 57729259986953)) (node (lf 2900082) (lf 10805788698) (lf 2900082) (lf 2900082)) (node (lf 3473689) (lf 1062927584633176078) (lf 3473689) (lf 3473689))) (node (node (lf 7583703081) (lf 837769597188259894) (lf 7583703081) (lf 7583703081)) (node (lf 990906280989769924) (lf 7379508373079091216430) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 111225898279994892218925104) (lf 1157562556476244038) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3342663) (lf 13153894436) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 13020446858) (lf 3195211) (lf 1044943972181000228) (lf 13020446858)) (node (lf 16174686383) (lf 927848737836482614) (lf 16174686383) (lf 16174686383)) (node (lf 1695823) (lf 8043618181331607306286) (lf 1695823) (lf 1695823)) (node (lf 1153054011597586640) (lf 1157552661139882058) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 114910844559503) (lf 3539321) (lf 127556503011396) (lf 114910844559503)) (node (lf 12416524441) (lf 1135024764781297750) (lf 12416524441) (lf 12416524441)) (node (lf 12618104422856315822150) (lf 9298140900131284402234) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 66528305946681) (lf 8560036922513145774088) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1286173) (lf 1116982327987077144) (lf 1286173) (lf 1286173)) (node (lf 17114325151) (lf 8855419023669752184856) (lf 17114325151) (lf 17114325151)) (node (lf 8389369885) (lf 2105377) (lf 8389369885) (lf 8389369885)) (node (lf 9445872513900345131228) (lf 135247849472012) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 101716168335497) (lf 1116985077504344104) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912455614661) (lf 9150368779262130241576) (lf 114912455614661) (lf 114912455614661)) (node (lf 1990819) (lf 1157562553523453978) (lf 1990819) (lf 1990819)) (node (lf 3440925) (lf 7453376396575170412558) (lf 3440925) (lf 3440925)))) (node (node (node (lf 109962438312073) (lf 3359067) (lf 1098969576328544294) (lf 109962438312073)) (node (lf 7717969971) (lf 981886984287633466) (lf 7717969971) (lf 7717969971)) (node (lf 113813078204559) (lf 9150548926545760272430) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867123) (lf 1157559260223012968) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14228553884) (lf 3408255) (lf 134153707094086) (lf 14228553884)) (node (lf 138001528610971) (lf 1144052856904466556) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973385241) (lf 8855419050058031251528) (lf 5973385241) (lf 5973385241)) (node (lf 9445854497302812229816) (lf 8560181037701221892104) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12819095707) (lf 927848736091652124) (lf 12819095707) (lf 12819095707)) (node (lf 2105535) (lf 9371729701549977747484) (lf 2105535) (lf 2105535)) (node (lf 6376087583) (lf 1044909888998539272) (lf 6376087583) (lf 6376087583)) (node (lf 1153061709118619838) (lf 15570108428) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1417261) (lf 981879287706239020) (lf 1417261) (lf 1417261)) (node (lf 8560226109437932765320) (lf 8855364989270316662824) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136355549880488) (lf 1157533967026012198) (lf 136355549880488) (lf 136355549880488)) (node (lf 3211559) (lf 84665751076890) (lf 3211559) (lf 3211559)))) (node (node (node (lf 43433863553039) (lf 3309923) (lf 135251071254566) (lf 43433863553039)) (node (lf 1499191) (lf 1117002669690388552) (lf 1499191) (lf 1499191)) (node (lf 5436448785) (lf 8855419039062914973748) (lf 5436448785) (lf 5436448785)) (node (lf 1135041812513849524) (lf 909801896485683208) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1253513) (lf 918823943845543952) (lf 137454523727976) (lf 1253513)) (node (lf 8389107757) (lf 6862963493724590800912) (lf 8389107757) (lf 8389107757)) (node (lf 67626206978123) (lf 9150548944137946316878) (lf 67626206978123) (lf 67626206978123)) (node (lf 13946306040905085960250) (lf 78068681129996) (lf 13946306040905085960250) (lf 13946306040905085960250))) (node (node (lf 1319057) (lf 837759151492251678) (lf 1319057) (lf 1319057)) (node (lf 46734412161093) (lf 9372026939125384740892) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587295) (lf 1318924) (lf 17114587295) (lf 17114587295)) (node (lf 3318163) (lf 7453178238191565750286) (lf 3318163) (lf 3318163))) (node (node (lf 129754989985965) (lf 954870335063883822) (lf 129754989985965) (lf 129754989985965)) (node (lf 129206509461643) (lf 8855220876281263800364) (lf 129206509461643) (lf 129206509461643)) (node (lf 132507057873069) (lf 2105394) (lf 132507057873069) (lf 132507057873069)) (node (lf 3375413) (lf 8707745992987516633114) (lf 3375413) (lf 3375413)))) (node (node (node (lf 783713206245908618) (lf 3441009) (lf 13556596786) (lf 783713206245908618)) (node (lf 3825655849) (lf 1080977171206242382) (lf 3825655849) (lf 3825655849)) (node (lf 64327403610181) (lf 9371927874227233570870) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905775308983) (lf 747672307484622856) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 6107389979) (lf 756694357796782104) (lf 6107389979) (lf 6107389979)) (node (lf 8523341883) (lf 7379400274593406222360) (lf 8523341883) (lf 8523341883)) (node (lf 1126021967399051466) (lf 9372026971011221946454) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 68727732084829) (lf 127550328438796) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 100066833784994) (lf 810740302842593320) (lf 100066833784994) (lf 100066833784994)) (node (lf 118211393167559) (lf 8043735266125826129950) (lf 118211393167559) (lf 118211393167559)) (node (lf 1826977) (lf 1062927584633036814) (lf 1826977) (lf 1826977)) (node (lf 3293455) (lf 91268994875406) (lf 3293455) (lf 3293455))) (node (node (lf 855780697969049742) (lf 918841538447507508) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 100344827939109294114947140) (lf 8855364991469339918380) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 201219084517454) (lf 1157559257807093828) (lf 201219084517454) (lf 201219084517454)) (node (lf 3547567) (lf 11140382756) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 40134926016521) (lf 3391821) (lf 1062960569982205988) (lf 40134926016521)) (node (lf 11879653521) (lf 1080963977066709046) (lf 11879653521) (lf 11879653521)) (node (lf 5302214727) (lf 8855337970971087274030) (lf 5302214727) (lf 5302214727)) (node (lf 9445818463007429755056) (lf 1157562556744679498) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 936845490254913678) (lf 3277179) (lf 137452107808836) (lf 936845490254913678)) (node (lf 1531963) (lf 1117012565295038554) (lf 1531963) (lf 1531963)) (node (lf 135804653068487) (lf 9372026955618059157562) (lf 135804653068487) (lf 135804653068487)) (node (lf 113643749955257345633878072) (lf 9224119709167897591816) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10478164998020239958028) (lf 756694358065217564) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 516145) (lf 6346391615862070296604) (lf 516145) (lf 516145)) (node (lf 14832853149) (lf 74775447830536) (lf 14832853149) (lf 14832853149)) (node (lf 2089087) (lf 1062957271447273484) (lf 2089087) (lf 2089087))) (node (node (lf 128105521160329) (lf 783720904101576748) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107132035271) (lf 8855256902879259574312) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642281) (lf 141300800765988) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359007) (lf 9076689875064563744782) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13624369291) (lf 3318163) (lf 8560172046994641551398) (lf 13624369291)) (node (lf 31339638579237) (lf 1116994973108994106) (lf 31339638579237) (lf 31339638579237)) (node (lf 8191291231262545068174) (lf 9150666020136072118318) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727329169461) (lf 1157560360003092588) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14429905055) (lf 734170311808974864) (lf 9003056051943247773766) (lf 14429905055)) (node (lf 1126004373065261210) (lf 6420151563962208682000) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384981) (lf 9372062992111659581512) (lf 14564384981) (lf 14564384981)) (node (lf 69827377979507) (lf 127552476479496) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 122608365592731) (lf 981874339434151964) (lf 122608365592731) (lf 122608365592731)) (node (lf 2105533) (lf 9371783744745506291740) (lf 2105533) (lf 2105533)) (node (lf 8523604047) (lf 1157560353292206088) (lf 8523604047) (lf 8523604047)) (node (lf 2105473) (lf 16778215436) (lf 2105473) (lf 2105473))) (node (node (lf 3020201997) (lf 1135001675037114412) (lf 3020201997) (lf 3020201997)) (node (lf 1663051) (lf 9371900844932887904296) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 1044926379994693665) (lf 15906726091) (lf 15906726091)) (node (lf 3424553) (lf 1125984577425539098) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1216014783430656015) (lf 3228009) (lf 891820483057057842) (lf 1216014783430656015)) (node (lf 11437512784544570728498) (lf 927853684363739212) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 14027448525) (lf 8043618185729653817398) (lf 14027448525) (lf 14027448525)) (node (lf 66528440377431) (lf 5682236760618164142088) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 14564139161) (lf 963859940119330832) (lf 137455329034356) (lf 14564139161)) (node (lf 12685107357) (lf 9371765723749927010320) (lf 12685107357) (lf 12685107357)) (node (lf 52232909840411) (lf 9371927887421373104206) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204713140411) (lf 1062927584632881164) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 160531650773029) (lf 927831144039825438) (lf 160531650773029) (lf 160531650773029)) (node (lf 178126521466949) (lf 9297915704756752678942) (lf 178126521466949) (lf 178126521466949)) (node (lf 1056863) (lf 141303619682316) (lf 1056863) (lf 1056863)) (node (lf 3482023) (lf 747675606019506190) (lf 3482023) (lf 3482023))) (node (node (lf 3154436111) (lf 981891932828155950) (lf 3154436111) (lf 3154436111)) (node (lf 8634058124478159274122) (lf 7822230229749414133804) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104396091565) (lf 141303753916466) (lf 139104396091565) (lf 139104396091565)) (node (lf 3359031) (lf 8707773014585280905242) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1187857) (lf 3539313) (lf 15838576690) (lf 1187857)) (node (lf 3825639449) (lf 1135020368882270286) (lf 3825639449) (lf 3825639449)) (node (lf 12544308438262711230532) (lf 9372080996614564446262) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1144050661371822262) (lf 909801896485879816) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 102814874558603) (lf 878297595049787416) (lf 102814874558603) (lf 102814874558603)) (node (lf 4228243487) (lf 8043483061248158040088) (lf 4228243487) (lf 4228243487)) (node (lf 1126020867820175514) (lf 9298239996915272777818) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 114852675792889672658419804) (lf 909818389160312844) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 31338833174565) (lf 900827139132686376) (lf 31338833174565) (lf 31338833174565)) (node (lf 117661570228418) (lf 8855419026968287068190) (lf 117661570228418) (lf 117661570228418)) (node (lf 1810593) (lf 84671052791834) (lf 1810593) (lf 1810593)) (node (lf 3440913) (lf 9076545759876487626766) (lf 3440913) (lf 3440913))) (node (node (lf 3288719401) (lf 963869287243235380) (lf 3288719401) (lf 3288719401)) (node (lf 130306155323595) (lf 9298113870836938735660) (lf 130306155323595) (lf 130306155323595)) (node (lf 1974385) (lf 1157536168196784198) (lf 1974385) (lf 1974385)) (node (lf 3293509) (lf 409636) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1188989886728962057) (lf 3457359) (lf 16509747236) (lf 1188989886728962057)) (node (lf 32439284441139) (lf 1144014371850010678) (lf 32439284441139) (lf 32439284441139)) (node (lf 5302214671) (lf 9298077843139431333934) (lf 5302214671) (lf 5302214671)) (node (lf 7852679219) (lf 17248911468) (lf 7852679219) (lf 7852679219))) (node (node (lf 12147990681) (lf 3391869) (lf 9224434994127162933316) (lf 12147990681)) (node (lf 4228341787) (lf 1135039058432458864) (lf 4228341787) (lf 4228341787)) (node (lf 1108007568621101254) (lf 8855355999663247949896) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 136905775456473) (lf 1044909887320375304) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 990895282853224602) (lf 878297595318222876) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 466993) (lf 8043537106642709839900) (lf 466993) (lf 466993)) (node (lf 16980353229) (lf 747672307484598280) (lf 16980353229) (lf 16980353229)) (node (lf 8523800671) (lf 1062958370958917644) (lf 8523800671) (lf 8523800671))) (node (node (lf 1044936279962468488) (lf 900814494413422636) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128106595147913) (lf 8043618178033072422952) (lf 128106595147913) (lf 128106595147913)) (node (lf 1621361844068098088) (lf 127550328438817) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3490079) (lf 127552879132686) (lf 3490079) (lf 3490079)))) (node (node (node (lf 42334217707533) (lf 3473761) (lf 108862791794726) (lf 42334217707533)) (node (lf 64325255864357) (lf 918844288233209928) (lf 64325255864357) (lf 64325255864357)) (node (lf 999912930287337614) (lf 9372080992216517935150) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 134706483601589) (lf 1126035157578367094) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14362787992) (lf 756694357259911184) (lf 134153975529546) (lf 14362787992)) (node (lf 4094124085) (lf 9371648630159615164432) (lf 4094124085) (lf 4094124085)) (node (lf 14564368585) (lf 9298113888429124780108) (lf 14564368585) (lf 14564368585)) (node (lf 68727732068411) (lf 137448081276936) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 1318945) (lf 1135014318951071772) (lf 1318945) (lf 1318945)) (node (lf 1450145) (lf 9298086840443081441308) (lf 1450145) (lf 1450145)) (node (lf 14967070927) (lf 17247272972) (lf 14967070927) (lf 14967070927)) (node (lf 1056881) (lf 1099008059235991564) (lf 1056881) (lf 1056881))) (node (node (lf 33538124849165) (lf 819750800632234030) (lf 33538124849165) (lf 33538124849165)) (node (lf 181425459019851) (lf 8855419032465845207080) (lf 181425459019851) (lf 181425459019851)) (node (lf 68727060930605) (lf 1157559255793827878) (lf 68727060930605) (lf 68727060930605)) (node (lf 3244331) (lf 891797393312727066) (lf 3244331) (lf 3244331)))) (node (node (node (lf 113809185431691) (lf 3342701) (lf 1062957271447273522) (lf 113809185431691)) (node (lf 16577405111) (lf 1080976071694614604) (lf 16577405111) (lf 16577405111)) (node (lf 14027432137) (lf 9371846809433940754486) (lf 14027432137) (lf 14027432137)) (node (lf 69826975260727) (lf 7305550239107557474312) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 32437673631771) (lf 1116982327450206224) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091061) (lf 9371900831738748370960) (lf 16980091061) (lf 16980091061)) (node (lf 104576584825608357357895706) (lf 9372062995410194464846) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9372081034555501134042) (lf 10334978060) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1368103) (lf 981891931754414110) (lf 1368103) (lf 1368103)) (node (lf 116561655931074) (lf 8043600158137004769310) (lf 116561655931074) (lf 116561655931074)) (node (lf 729169) (lf 1157509776159227918) (lf 729169) (lf 729169)) (node (lf 3178761) (lf 9529753614) (lf 3178761) (lf 3178761))) (node (node (lf 385039) (lf 1135002774548742190) (lf 385039) (lf 385039)) (node (lf 44535388921869) (lf 8043618180232095678508) (lf 44535388921869) (lf 44535388921869)) (node (lf 1135039063399415980) (lf 891820487016497220) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3391803) (lf 135250265948186) (lf 3391803) (lf 3391803)))) (node (node (node (lf 26939175854089) (lf 3252619) (lf 1108013059601662002) (lf 26939175854089)) (node (lf 8120639513) (lf 1080980469741125716) (lf 8120639513) (lf 8120639513)) (node (lf 134705007206597) (lf 8043699252721969889338) (lf 134705007206597) (lf 134705007206597)) (node (lf 2039929) (lf 1098953083654012936) (lf 2039929) (lf 2039929))) (node (node (lf 120407194820747) (lf 878304192119652376) (lf 120407194820747) (lf 120407194820747)) (node (lf 12819325103) (lf 7379409281792660979736) (lf 12819325103) (lf 12819325103)) (node (lf 6241869901) (lf 9372081016405773746266) (lf 6241869901) (lf 6241869901)) (node (lf 114852675792886373586534460) (lf 1107976775717404684) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 57727112241161) (lf 927848736896958504) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259987013) (lf 9298239963929923944478) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105553) (lf 1157533966220705818) (lf 2105553) (lf 2105553)) (node (lf 3375385) (lf 909805195020877838) (lf 3375385) (lf 3375385))) (node (node (lf 3288702993) (lf 1116991674574110772) (lf 3288702993) (lf 3288702993)) (node (lf 130306155323589) (lf 9372026947921477763116) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584161841) (lf 1157554859894734918) (lf 7584161841) (lf 7584161841)) (node (lf 3227975) (lf 137447141163044) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 110512261243017) (lf 3539285) (lf 1126029657402867748) (lf 110512261243017)) (node (lf 63225878454323) (lf 918836589504331834) (lf 63225878454323) (lf 63225878454323)) (node (lf 114912858300615) (lf 9298086850338686091310) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577896691) (lf 16510099574) (lf 16577896691) (lf 16577896691))) (node (node (lf 12080873624) (lf 3506557) (lf 9002920943954426413126) (lf 12080873624)) (node (lf 67623924949019) (lf 1135043456478969976) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901719) (lf 9371873840927309676616) (lf 8120901719) (lf 8120901719)) (node (lf 136905641238713) (lf 107761266884616) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10551960982613844549658) (lf 900809546141335580) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1564861) (lf 9371720694350722990108) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 9127075848) (lf 1826911) (lf 1826911)) (node (lf 140204578889919) (lf 1062960569982205964) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 163831125229612) (lf 927836092177694764) (lf 163831125229612) (lf 163831125229612)) (node (lf 128106595131529) (lf 7896107275837910876200) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803241) (lf 141303753916452) (lf 136905372803241) (lf 136905372803241)) (node (lf 3227941) (lf 137448483930126) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1207006484530167821) (lf 3162467) (lf 8707773021182350671910) (lf 1207006484530167821)) (node (lf 11363716799950966136868) (lf 963880282359513160) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 7583965263) (lf 7896107282434980642868) (lf 7583965263) (lf 7583965263)) (node (lf 139104664330421) (lf 747672307484426248) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1261056276323049480) (lf 810737552788455440) (lf 9224434997425697816650) (lf 1261056276323049480)) (node (lf 4094074925) (lf 7526983229984559317008) (lf 4094074925) (lf 4094074925)) (node (lf 14564270233) (lf 9298239989218691383372) (lf 14564270233) (lf 14564270233)) (node (lf 69827243499579) (lf 9224416946743304585224) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 270353) (lf 774708756708950046) (lf 270353) (lf 270353)) (node (lf 1614019) (lf 9150566931048665137180) (lf 1614019) (lf 1614019)) (node (lf 17114587351) (lf 107762944606220) (lf 17114587351) (lf 17114587351)) (node (lf 2105585) (lf 693632410356760590) (lf 2105585) (lf 2105585))) (node (node (lf 129754989985965) (lf 918829992434565166) (lf 129754989985965) (lf 129754989985965)) (node (lf 129207314784459) (lf 9372026945722454507560) (lf 129207314784459) (lf 129207314784459)) (node (lf 1639378441600868396) (lf 141300800766002) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3506477) (lf 1107970178647736346) (lf 3506477) (lf 3506477)))) (node (node (node (lf 96217938911371) (lf 3309935) (lf 1044943972181000242) (lf 96217938911371)) (node (lf 16577388711) (lf 954876381639639118) (lf 16577388711) (lf 16577388711)) (node (lf 14027399313) (lf 9298086854736732602422) (lf 14027399313) (lf 14027399313)) (node (lf 13798705064518622036022) (lf 9002650693891923230728) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 50031738724379) (lf 734172511369134104) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 5829873772398985314328) (lf 1564735) (lf 1564735)) (node (lf 138003676356811) (lf 9372026969911710318676) (lf 138003676356811) (lf 138003676356811)) (node (lf 9298289549712696230074) (lf 107756703219724) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 161631833538599) (lf 1144003926154002462) (lf 161631833538599) (lf 161631833538599)) (node (lf 1468220762757857351) (lf 8043681222930297585694) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1827037) (lf 1157533965415399438) (lf 1827037) (lf 1827037)) (node (lf 3293453) (lf 747675606824828942) (lf 3293453) (lf 3293453))) (node (node (lf 855780697969049742) (lf 837768497676632116) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 59928551710733) (lf 9298059827641410191404) (lf 59928551710733) (lf 59928551710733)) (node (lf 8523751503) (lf 13154394180) (lf 8523751503) (lf 8523751503)) (node (lf 3440961) (lf 9076897047244492931098) (lf 3440961) (lf 3440961)))) (node (node (node (lf 82209907429036952849072136) (lf 3424633) (lf 9076689904751377694788) (lf 82209907429036952849072136)) (node (lf 16711622839) (lf 1144030864524427348) (lf 16711622839) (lf 16711622839)) (node (lf 1098999269854716100) (lf 9371873833230728282170) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 66528440295513) (lf 7231871349203642138632) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 981871590655615114) (lf 954852741401444376) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12819292319) (lf 9371765728147973521432) (lf 12819292319) (lf 12819292319)) (node (lf 8389369941) (lf 9372081032898448162936) (lf 8389369941) (lf 8389369941)) (node (lf 139105067180253) (lf 409612) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 57728185999369) (lf 981877088682983464) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259970569) (lf 7379481348182792060968) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990891) (lf 10335821850) (lf 1990891) (lf 1990891)) (node (lf 3490073) (lf 7453367389375915655182) (lf 3490073) (lf 3490073))) (node (node (lf 7583703057) (lf 900819991971561526) (lf 7583703057) (lf 7583703057)) (node (lf 1062963875027697860) (lf 7822239238048180518958) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507057856721) (lf 13556596769) (lf 132507057856721) (lf 132507057856721)) (node (lf 3457353) (lf 1044942872669356068) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 1122313) (lf 3244363) (lf 1062958370958917668) (lf 1122313)) (node (lf 11879686313) (lf 954863187500105782) (lf 11879686313) (lf 11879686313)) (node (lf 44535523139655) (lf 9297996778346138517550) (lf 44535523139655) (lf 44535523139655)) (node (lf 1153054011597586608) (lf 1157554860163170378) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 114910844559497) (lf 3187075) (lf 129755526299716) (lf 114910844559497)) (node (lf 16711622825) (lf 1144031964036055126) (lf 16711622825) (lf 16711622825)) (node (lf 135804250415303) (lf 9371927876426256826426) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643749955258445950943288) (lf 8707610875103090622472) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 51129237069837) (lf 1134996726496591896) (lf 51129237069837) (lf 51129237069837)) (node (lf 9371806279240076607646) (lf 9372026936926361485336) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14832853205) (lf 141302814277665) (lf 14832853205) (lf 14832853205)) (node (lf 9445872513900345000124) (lf 137447141163020) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 128105521160359) (lf 1134999476013858856) (lf 128105521160359) (lf 128105521160359)) (node (lf 119310502125765) (lf 9297942731852075089960) (lf 119310502125765) (lf 119310502125765)) (node (lf 133056612024482) (lf 91262015537185) (lf 133056612024482) (lf 133056612024482)) (node (lf 3473693) (lf 108861181181966) (lf 3473693) (lf 3473693)))) (node (node (node (lf 900812294652559497) (lf 3391835) (lf 1107976775717503014) (lf 900812294652559497)) (node (lf 7718002739) (lf 981891933633462330) (lf 7718002739) (lf 7718002739)) (node (lf 122609439694991) (lf 9298122879135705120814) (lf 122609439694991) (lf 122609439694991)) (node (lf 68727597867093) (lf 1157560359734657128) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282224793) (lf 3441023) (lf 135253218738246) (lf 12282224793)) (node (lf 104466222637210) (lf 5756068777307456864272) (lf 104466222637210) (lf 104466222637210)) (node (lf 8120901705) (lf 9298140907827865796680) (lf 8120901705) (lf 8120901705)) (node (lf 9445854497302006923448) (lf 111059801817096) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14966579355) (lf 954852741669879836) (lf 14966579355) (lf 14966579355)) (node (lf 1548473) (lf 9371765730346996776988) (lf 1548473) (lf 1548473)) (node (lf 6376054863) (lf 1157552656710696968) (lf 6376054863) (lf 6376054863)) (node (lf 9445881521099733975230) (lf 15838576652) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3288703013) (lf 981891932693938220) (lf 3288703013) (lf 3288703013)) (node (lf 8560262138234951729288) (lf 9150512894450206359592) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 131957033337000) (lf 1157536166049300518) (lf 131957033337000) (lf 131957033337000)) (node (lf 3227943) (lf 10335059994) (lf 3227943) (lf 3227943)))) (node (node (node (lf 43433863667727) (lf 3342691) (lf 137450094542886) (lf 43433863667727)) (node (lf 31339772796967) (lf 1135017068199903304) (lf 31339772796967) (lf 31339772796967)) (node (lf 7583965257) (lf 9371927873127721943092) (lf 7583965257) (lf 7583965257)) (node (lf 1135043461982617780) (lf 9126903816) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1515673) (lf 927831143100301328) (lf 135255768875116) (lf 1515673)) (node (lf 8389107741) (lf 9371720687753653223440) (lf 8389107741) (lf 8389107741)) (node (lf 51133398212635) (lf 9298122896727891165262) (lf 51133398212635) (lf 51133398212635)) (node (lf 140204713140467) (lf 891790796242665484) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1368227) (lf 878304192522305566) (lf 1368227) (lf 1368227)) (node (lf 1459212463857270853) (lf 9372062967922403770396) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 778333) (lf 2105356) (lf 778333) (lf 778333)) (node (lf 3350935) (lf 84671925010446) (lf 3350935) (lf 3350935))) (node (node (lf 1433647) (lf 963865988708352046) (lf 1433647) (lf 1433647)) (node (lf 8634058124478226456770) (lf 9297942734051098345516) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 139104127639757) (lf 141302814277682) (lf 139104127639757) (lf 139104127639757)) (node (lf 3391797) (lf 108861986488346) (lf 3391797) (lf 3391797)))) (node (node (node (lf 927828394321764490) (lf 3457393) (lf 1062960569982206002) (lf 927828394321764490)) (node (lf 3825655833) (lf 1080977173353726030) (lf 3825655833) (lf 3825655833)) (node (lf 64327672045637) (lf 9150666024534118629430) (lf 64327672045637) (lf 64327672045637)) (node (lf 135805995245751) (lf 74770146426888) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 87421711769739) (lf 774708756306296856) (lf 87421711769739) (lf 87421711769739)) (node (lf 4228309039) (lf 7526974227183351070744) (lf 4228309039) (lf 4228309039)) (node (lf 999920078253801626) (lf 9372062999808240975958) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 68727732084797) (lf 129749620129804) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 100067236438178) (lf 819747502097350696) (lf 100067236438178) (lf 100067236438178)) (node (lf 963883583378350274) (lf 9371900839435329765406) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1810649) (lf 1157554856136638478) (lf 1810649) (lf 1810649)) (node (lf 3326223) (lf 8560036925811680657422) (lf 3326223) (lf 3326223))) (node (node (lf 104465350049934) (lf 927840490224205876) (lf 104465350049934) (lf 104465350049934)) (node (lf 100344827939109294114947084) (lf 9298086849239174463532) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 201219084517422) (lf 1157560357318737988) (lf 201219084517422) (lf 201219084517422)) (node (lf 3178821) (lf 1044926379994693668) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 40134926082057) (lf 3457357) (lf 15570108452) (lf 40134926082057)) (node (lf 16174686377) (lf 1080971125167358006) (lf 16174686377) (lf 16174686377)) (node (lf 43435743043599) (lf 9150485876150976970798) (lf 43435743043599) (lf 43435743043599)) (node (lf 1990771) (lf 15570575464) (lf 1990771) (lf 1990771))) (node (node (lf 7674638256168252850312) (lf 3309947) (lf 9076843027138708570180) (lf 7674638256168252850312)) (node (lf 4094124083) (lf 1135026963804553306) (lf 4094124083) (lf 4094124083)) (node (lf 14967038151) (lf 9298276008120105762874) (lf 14967038151) (lf 14967038151)) (node (lf 136905775554793) (lf 882780298319118344) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12684861595) (lf 774708756574732316) (lf 12684861595) (lf 12684861595)) (node (lf 1056831) (lf 6862900449926877265948) (lf 1056831) (lf 1056831)) (node (lf 14832804045) (lf 141296371073032) (lf 14832804045) (lf 14832804045)) (node (lf 8523833463) (lf 1098986069003108364) (lf 8523833463) (lf 8523833463))) (node (node (lf 828759099802173576) (lf 810742501865848876) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 114912455614601) (lf 9150404808059149271080) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129453998121) (lf 294945) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408159) (lf 9224263827654508593166) (lf 3408159) (lf 3408159)))) (node (node (node (lf 111061010333835) (lf 3375457) (lf 8707745999584586399782) (lf 111061010333835)) (node (lf 33538661834789) (lf 1135009371618508858) (lf 33538661834789) (lf 33538661834789)) (node (lf 936862535504150670) (lf 9298239972726016966702) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 13724918087124272185396) (lf 1157562559026380908) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 12215107736) (lf 878285499884830736) (lf 9076843028238220197958) (lf 12215107736)) (node (lf 137451571470490) (lf 6641512492847125954576) (lf 137451571470490) (lf 137451571470490)) (node (lf 14564384969) (lf 9372081006510169096264) (lf 14564384969) (lf 14564384969)) (node (lf 69827377979483) (lf 129751499767816) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 12819095695) (lf 1080953531236483100) (lf 12819095695) (lf 12819095695)) (node (lf 1515697) (lf 7822338307344378200092) (lf 1515697) (lf 1515697)) (node (lf 6375989279) (lf 1125988426656464904) (lf 6375989279) (lf 6375989279)) (node (lf 1056895) (lf 1062977062656868364) (lf 1056895) (lf 1056895))) (node (node (lf 7315234853) (lf 1135014320024813612) (lf 7315234853) (lf 7315234853)) (node (lf 50033081294923) (lf 8855401018067335692328) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846250187) (lf 1157552658723962918) (lf 16846250187) (lf 16846250187)) (node (lf 3522857) (lf 747682203894595610) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1216014783430770703) (lf 3342697) (lf 909834881834975282) (lf 1216014783430770703)) (node (lf 11437512784544570728486) (lf 954875282128011340) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 14027448521) (lf 9371783759039157452854) (lf 14027448521) (lf 14027448521)) (node (lf 69827109511255) (lf 639585916293333000) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12416393353) (lf 981874338628845584) (lf 137455463252086) (lf 12416393353)) (node (lf 16980091067) (lf 8043618164838932889616) (lf 16980091067) (lf 16980091067)) (node (lf 67626341195803) (lf 9150666037728258162766) (lf 67626341195803) (lf 67626341195803)) (node (lf 139105067032763) (lf 1107963581577674764) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 160532187643941) (lf 954852741804097566) (lf 160532187643941) (lf 160532187643941)) (node (lf 117111747322053) (lf 6862963501421172195358) (lf 117111747322053) (lf 117111747322053)) (node (lf 778273) (lf 141303753916428) (lf 778273) (lf 778273)) (node (lf 3514795) (lf 78068681310222) (lf 3514795) (lf 3514795))) (node (node (lf 385063) (lf 1080959579020197934) (lf 385063) (lf 385063)) (node (lf 1679437) (lf 9150395803058917769260) (lf 1679437) (lf 1679437)) (node (lf 132507057627309) (lf 137447141163041) (lf 132507057627309) (lf 132507057627309)) (node (lf 3424567) (lf 127553684439066) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9346855575561) (lf 3195253) (lf 16375513138) (lf 9346855575561)) (node (lf 8120639541) (lf 1144027565989544014) (lf 8120639541) (lf 8120639541)) (node (lf 134704738771141) (lf 8043681238323460374586) (lf 134704738771141) (lf 134704738771141)) (node (lf 1117028513516011702) (lf 9127100424) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 120407060603019) (lf 810737553325326360) (lf 120407060603019) (lf 120407060603019)) (node (lf 8523341871) (lf 6346391613663047041048) (lf 8523341871) (lf 8523341871)) (node (lf 1126021967331803290) (lf 9372026973210245202010) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 114852675792889672658419772) (lf 11140382732) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 22542605918217) (lf 918826693899681832) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646665) (lf 9150566932148176764958) (lf 1646665) (lf 1646665)) (node (lf 1777873) (lf 141297579343898) (lf 1777873) (lf 1777873)) (node (lf 3457297) (lf 9224119712466432475150) (lf 3457297) (lf 3457297))) (node (node (lf 3288719377) (lf 981883685752750132) (lf 3288719377) (lf 3288719377)) (node (lf 121509793849541) (lf 8855419034664868462636) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584194665) (lf 13288874054) (lf 7584194665) (lf 7584194665)) (node (lf 3342661) (lf 127550328553508) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 92919001391241) (lf 3391829) (lf 16778215460) (lf 92919001391241)) (node (lf 3691421747) (lf 1144021519950659638) (lf 3691421747) (lf 3691421747)) (node (lf 5302181903) (lf 8043708253324154880046) (lf 5302181903) (lf 5302181903)) (node (lf 8255365235) (lf 16375881844) (lf 8255365235) (lf 8255365235))) (node (node (lf 14295474329) (lf 3416479) (lf 9224480030123436720196) (lf 14295474329)) (node (lf 8254906427) (lf 1135039060579942512) (lf 8254906427) (lf 8254906427)) (node (lf 1777753) (lf 9298077857433082495048) (lf 1777753) (lf 1777753)) (node (lf 136905775456441) (lf 1107960283043086344) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1302559) (lf 810737553593761820) (lf 1302559) (lf 1302559)) (node (lf 466977) (lf 9371702679952213475356) (lf 466977) (lf 466977)) (node (lf 14832738461) (lf 1157532865501102088) (lf 14832738461) (lf 14832738461)) (node (lf 8523800639) (lf 1107994367903711244) (lf 8523800639) (lf 8523800639))) (node (node (lf 8560118009301034123400) (lf 900827139401121836) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107132035269) (lf 9297996775047603634216) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621357445551554600) (lf 141302814277668) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3522847) (lf 129751902421006) (lf 3522847) (lf 3522847)))) (node (node (node (lf 42334217805837) (lf 3490145) (lf 8560181054193896308774) (lf 42334217805837)) (node (lf 64325524299813) (lf 927851485340483656) (lf 64325524299813) (lf 64325524299813)) (node (lf 1712209) (lf 9371765743541136310324) (lf 1712209) (lf 1712209)) (node (lf 139104933028053) (lf 1157562559697469558) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14362787998) (lf 774708755769425936) (lf 135253487173706) (lf 14362787998)) (node (lf 4094124077) (lf 6346391609265000529936) (lf 4094124077) (lf 4094124077)) (node (lf 16711885013) (lf 8855419052257054507084) (lf 16711885013) (lf 16711885013)) (node (lf 68727731871803) (lf 8707908112678497615880) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 270367) (lf 1144003926019784732) (lf 270367) (lf 270367)) (node (lf 2105521) (lf 9298113862040845713436) (lf 2105521) (lf 2105521)) (node (lf 17114587355) (lf 141298384551948) (lf 17114587355) (lf 17114587355)) (node (lf 2105599) (lf 1108015258624950284) (lf 2105599) (lf 2105599))) (node (node (lf 59926403915789) (lf 837765199141748782) (lf 59926403915789) (lf 59926403915789)) (node (lf 120410416455883) (lf 9150566937645734903848) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129722466349) (lf 1157562554328760358) (lf 62129722466349) (lf 62129722466349)) (node (lf 3309867) (lf 909811792090644506) (lf 3309867) (lf 3309867)))) (node (node (node (lf 96217938927759) (lf 3211631) (lf 1107993268392067122) (lf 96217938927759)) (node (lf 12819292327) (lf 1117004868713644108) (lf 12819292327) (lf 12819292327)) (node (lf 16174948557) (lf 7822347328837284118582) (lf 16174948557) (lf 16174948557)) (node (lf 65428660084791) (lf 78074452492296) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 50029859676187) (lf 1134996725959720976) (lf 50029859676187) (lf 50029859676187)) (node (lf 12684992669) (lf 9372026932528314974224) (lf 12684992669) (lf 12684992669)) (node (lf 138003542139083) (lf 9372081009808703979598) (lf 138003542139083) (lf 138003542139083)) (node (lf 9372081034555501134010) (lf 1062934181702746124) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 30239724216359) (lf 1080953531370700830) (lf 30239724216359) (lf 30239724216359)) (node (lf 116561924366530) (lf 8043618172535514284062) (lf 116561924366530) (lf 116561924366530)) (node (lf 1056857) (lf 78073982910478) (lf 1056857) (lf 1056857)) (node (lf 3211529) (lf 1044913185855143950) (lf 3211529) (lf 3211529))) (node (node (lf 3154436111) (lf 1135014320159031342) (lf 3154436111) (lf 3154436111)) (node (lf 59928551710789) (lf 9371783753541599313964) (lf 59928551710789) (lf 59928551710789)) (node (lf 1080994218401956012) (lf 1157533969039278148) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3350935) (lf 137449289236506) (lf 3350935) (lf 3350935)))) (node (node (node (lf 44531361898505) (lf 3277175) (lf 1126029657402867762) (lf 44531361898505)) (node (lf 12416639157) (lf 1080980471888609364) (lf 12416639157) (lf 12416639157)) (node (lf 14832804037) (lf 8043708259921224646714) (lf 14832804037) (lf 14832804037)) (node (lf 66528440393833) (lf 1107960283042971656) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 120409073901723) (lf 900809545872900120) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325087) (lf 8043492068447412797464) (lf 12819325087) (lf 12819325087)) (node (lf 8389369947) (lf 9298276037806919712880) (lf 8389369947) (lf 8389369947)) (node (lf 139105067245805) (lf 107756703334412) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 26940786647049) (lf 954855490918711336) (lf 26940786647049) (lf 26940786647049)) (node (lf 40136939708425) (lf 9372026940224896368670) (lf 40136939708425) (lf 40136939708425)) (node (lf 1712289) (lf 1157536165243994138) (lf 1712289) (lf 1712289)) (node (lf 3408153) (lf 9529868302) (lf 3408153) (lf 3408153))) (node (node (lf 7583703085) (lf 1135006073083625524) (lf 7583703085) (lf 7583703085)) (node (lf 130306960629957) (lf 9298276000423524368428) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722695761) (lf 1157559257941311558) (lf 62129722695761) (lf 62129722695761)) (node (lf 3260743) (lf 891820483057057828) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 92369178460297) (lf 3359063) (lf 11140481062) (lf 92369178460297)) (node (lf 7717953587) (lf 927843788759089210) (lf 7717953587) (lf 7717953587)) (node (lf 114912858300559) (lf 9371873826633658515502) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846332147) (lf 17248993398) (lf 16846332147) (lf 16846332147))) (node (node (lf 14228357272) (lf 3539325) (lf 9076707920249398837318) (lf 14228357272)) (node (lf 8254873627) (lf 1144050655733727352) (lf 8254873627) (lf 8254873627)) (node (lf 5973401625) (lf 9371900862525073948744) (lf 5973401625) (lf 5973401625)) (node (lf 136905641107641) (lf 8560172030501967134728) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 86441664369572614550798350) (lf 900827138327379996) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1564857) (lf 7600842270470639566876) (lf 1564857) (lf 1564857)) (node (lf 6376087639) (lf 10805641224) (lf 6376087639) (lf 6376087639)) (node (lf 140204578693311) (lf 1098989367538040844) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 19998818348) (lf 954857689941966892) (lf 19998818348) (lf 19998818348)) (node (lf 128107132035209) (lf 8043681228427855724584) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789159081) (lf 137449758998564) (lf 132506789159081) (lf 132506789159081)) (node (lf 3309861) (lf 8707908115977032499214) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1171471) (lf 3195235) (lf 127554489745446) (lf 1171471)) (node (lf 16443187381) (lf 981894680869027912) (lf 16443187381) (lf 16443187381)) (node (lf 5436465169) (lf 8855364995867386429492) (lf 5436465169) (lf 5436465169)) (node (lf 1135043461982863572) (lf 74770146230280) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1261056277933719577) (lf 819744752043212816) (lf 129757942218856) (lf 1261056277933719577)) (node (lf 4094074909) (lf 7822131135164449013776) (lf 4094074909) (lf 4094074909)) (node (lf 16711884953) (lf 9372026965513663807564) (lf 16711884953) (lf 16711884953)) (node (lf 67627683373115) (lf 693632409685573644) (lf 67627683373115) (lf 67627683373115))) (node (node (lf 1319071) (lf 783715955963707422) (lf 1319071) (lf 1319071)) (node (lf 1630403) (lf 9298140883638609985564) (lf 1630403) (lf 1630403)) (node (lf 14967038111) (lf 141300398063628) (lf 14967038111) (lf 14967038111)) (node (lf 3187075) (lf 6125012664882062114830) (lf 3187075) (lf 3187075))) (node (node (lf 15839133869) (lf 927837191689322542) (lf 15839133869) (lf 15839133869)) (node (lf 120410282221707) (lf 9372062974519473537064) (lf 120410282221707) (lf 120410282221707)) (node (lf 1639371844329504812) (lf 409633) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3162419) (lf 1125984577425653786) (lf 3162419) (lf 3162419)))) (node (node (node (lf 113810124955787) (lf 3342703) (lf 1062958370958917682) (lf 113810124955787)) (node (lf 1107989974287311014) (lf 954876383787122766) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16174948497) (lf 9371873831031705026614) (lf 16174948497) (lf 16174948497)) (node (lf 13798732086116386258998) (lf 9224011622776840503304) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 3959676955) (lf 878287699444989976) (lf 3959676955) (lf 3959676955)) (node (lf 4228341815) (lf 6346382606463792283672) (lf 4228341815) (lf 4228341815)) (node (lf 122610245001371) (lf 9372062998708729348180) (lf 122610245001371) (lf 122610245001371)) (node (lf 9372076526007534436538) (lf 108856349065228) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 100617059377319) (lf 774711505823563816) (lf 100617059377319) (lf 100617059377319)) (node (lf 179225630408775) (lf 8043699237328807100446) (lf 179225630408775) (lf 179225630408775)) (node (lf 1827033) (lf 1157536164438687758) (lf 1827033) (lf 1827033)) (node (lf 3326221) (lf 7231871352502177021966) (lf 3326221) (lf 3326221))) (node (node (lf 104465417232550) (lf 900818892459933748) (lf 104465417232550) (lf 104465417232550)) (node (lf 44535388872717) (lf 7600977387255553949740) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523751471) (lf 17248583748) (lf 8523751471) (lf 8523751471)) (node (lf 3473729) (lf 9224470999834437779482) (lf 3473729) (lf 3473729)))) (node (node (node (lf 82209907429036952849055752) (lf 3449251) (lf 111063828348996) (lf 82209907429036952849055752)) (node (lf 12416622761) (lf 1080981569252753494) (lf 12416622761) (lf 12416622761)) (node (lf 1761367) (lf 8043735281518988918842) (lf 1761367) (lf 1761367)) (node (lf 66528440295481) (lf 7305658325498614562824) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 981886983952629915) (lf 963859940656201752) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17114325175) (lf 8043618169236979400728) (lf 17114325175) (lf 17114325175)) (node (lf 6241820701) (lf 10805583884) (lf 6241820701) (lf 6241820701)) (node (lf 139105067180221) (lf 127550328553484) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 89464347826477860678582280) (lf 981891932425502760) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 99135164195684672269221896) (lf 7600842277067709333544) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925315) (lf 17248239642) (lf 1925315) (lf 1925315)) (node (lf 3522841) (lf 107761669537806) (lf 3522841) (lf 3522841))) (node (node (lf 11879702701) (lf 900827140072210486) (lf 11879702701) (lf 11879702701)) (node (lf 1062970472298815690) (lf 7896026214343152943150) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 132507057856689) (lf 13557309514) (lf 132507057856689) (lf 132507057856689)) (node (lf 3490121) (lf 1062957271447273508) (lf 3490121) (lf 3490121)))))))
set_option maxRecDepth 524288 in
private def p40002 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15ac2b18b930c46189c3148c61186e11f404c809b07e22bf4593813b0a0a0b1c8e887490f06225408486f301a2139c63291d389a2380a8e8c7370e7631ac13a813b0eee02fa5c9c2930b621cdc39d8c6b0e7a31a439c8c6d0e5a15d419c833723a62c9c28282c723a21bd418a827304ea22545c98afd0e92218c2fd844708963154566801d0121474e39e82930b621cdc39d8c6b18d21cb48e9868d10f621f444187490e961d3c44a88650efa475c57e813b0186001c8e48acd23b307f422585faa3af1ce439b8c6d0e5a025c04a8c61186e13f48eac2c10de9474e13a826f15fa025461b51d1858e141434686f5239f21ec8e6c8971129472e87381a0a39315d419c83370121470e31384a309fa1a34235917710f5318e1a687ef0f420542627d13d02b5285e3cf87c7905a1fb23bfc7510efd0a4e14987370e7a31a439d8c6b0b1631548df85b10e7231b439683330baa174c8b28c370c520b043e38343069e318425184fd0dea22643a5881908d91f1e39b873b18d61cf4634858b18aa16345c985890aea15c42b5847d07561bbe00e80a285271cdc8df85b1142a285c63185870e6e1cec635873d18d2162c62a858d172615d42c485710756007457e84ab04ea006c56681fd027a001c311873918da1cb42b58339065a470c31a8c370582030c3bb87790e921d2c3e388950fba08ec37a86ef0636141427b8293164e319462780f10229470e39b873b18d612ac13a813d0c461ce46368c6109fa030c3bb8749102e11aa631c73d0e7246fc2e9873718d21cec635858b18aa16345c985890e5a15c42b58563066e0ccc1a183f1069e18fc630861d0c3e13940cc8c6500360e2c5668495027a112c8bd8c62a37f16b42be873d0e761ce42ba856b066e0cb40dd85db07f646fc23d863ea37f46fc39b873b18d61ce46368333065a470a8e3ce330536372a8e2c57b0fce221c41e51c38c52090c61b4d999a9606b46cc51bf9a9a1cdc19b832d237e366a8e0c1e302cd46fe0dd81ad17a546f60e78db2a37710346fd51b98052040a898c2a902051d5644387548f571eac8988360a36f00a400251b58e6e15042bc51b38a1a03bc08a51b185ee03cc09951958b3a1aa258dd19123292c6658c82bb056e2c6a58ccb19058a2caa8d7c733093a147c2ad51ad893a1ccc13482e70ca60c6c34591810fb90db619f836ca34311548d051aba2fe04328d4c3250ac604ca076c0ed000945e62ad917908d9469e2ad871922ea20ba8c6c1410a1a4632450c8a11146224a8d2c141059a0bcc19d50d7865e0c7c86b51a38c3e161a8d0c34f0745463629a85789a7f0cf42278535233646342bc83b7096a0d5a306c73d08b6183269ecd3d1a7e0cea8cfc34f0a1e0fea8cec73d0c19466e283850906ad46663ed831aa1cb15ec872819ea32f17bc2f4518d889e46342bc519582ce063a8c9c33d06a946460a3818ea31f1874336518d870e10b28c5c33f00094626310866aa30f1cbc3998b08a30b1d4441d51838e5e1ccc5df51818e9621f28bfc55b0f06225c418517b89e645ea3ddc8970f7545ee28f917a84730b7c11c517d8282145c08a517b8932156c234c46922f320c48bbc897102d20de3a788370ab51ef616287bc9023157c21647bd8a0216e40dc83e90f7a20e440851759146228211cc2b504c6085418d82390f8e225c3ed517389761a9a8b8c5ab0bb145be2d086a8a2db16ac2eb516b840e0b440dd4d9f9b3e368419d5169821a08f43c287c990fe1f228b3c6210b0d45961688242a2c70b44103833aa2c311541a783aaa2bf16ac2c3515d8f120c6c3a787e0a2b70bcc153488f905a223a3d2c57b0f4a05628acc04f0ec61fd28aac2c722a9455e02787a70ec721d43b147d391461f4a8aac7310a0a0c6c08687db22a7225c3c151518636219c43487dea29f21d4445514d8ab62094451882e903f228c40f48139146204a8a5c7b110a3221c4285107a20e0eca8a4c73d0e721cdc66b85df19a1305639c8bc71829451e895835e8ff320b43fc47b588fe02da3a1c7430f6945160e381a2a28707340d1514182b244fe0a7913da22a1e8a89dc0c5013d449e39e873b224d1d1e3a387b8a2730ed489bd10703454406880835ea26b1d1c3d551338f560d8c898c7470ff51d864448760a25f103c885512d8e7a1cec2d185a506de05a41af815922571fe441687a8a2530dbc1ba83531bcd319e39e873b0b1e164463351278b1e1644671510ba21615ea403c875100d1e863a387a0a24b0544891d1150f61436686c8dc4a2430e242d1511f839e067a88ec57b0f4b1e94444883ea237075c0ae5119881a37e288bc37506bd44564438798a227221c3ad50dda1ba0eca888d0e3100d443e32c8c32a21b194c66a510b908a43ee88283b4978f1cf439c90fb178d442687f8348a20f1edc882c82d10114376404857b0e8a21123a0c1cf0e824372881c40d076a0d8c880c7f3100943fe40190fd910e1f9a87dc73d0e7216dc2dc8c2ea1f318646de4bc7978e16cc5e247418f661d043d28158a1ef0f5c1a650f5907e1fce44487f28f6b1ed40d050f38af643940d150f190ea1ed2877c74321db21042bd50eb8b6e16e467650e9a1ba439e2bd90e58f6a438e43a8840a1c31ecc86fc8890f4943760e781a2a1b7073c0ae50d9812635fa6d5c1cf1b55435e0a381dca1ab0cdc199815f0321) (ReplayFast.packedGroup 6 0x2fc58446858e6e1cb4255868516132c0c04a80a901562ce45b38293058e0ba418d43118e6e1cb43f38c4317421bd418882c70d1a2ce42558b0897431cdc39685510a0a1a3459c82751613025458147e78c5209bc3f685510d191d1612e866c8ccf0b1c0864357881611a4333858906861cf439d87390aea15c42b5856306720cdc1ab91a117c6176c2e985010b5616b421585a509ca2c243f387491062218c048849d0e7a1cdc39687450a4e156c09e83190bf62b5a3a2cccd15a604f43a247e79612140439b872d101a22543f687e707ca0ebc8b58c4096131cf439b84430872334a3f3c73722d6311a1abc33d0e7a1ce439b872d0aea15ac2b18339066e33741ab83f101222b5409e844b03fa17ec43188670e921d343c188350e8a336c27284e70b561b5c06880f11672141416381088ccf162439e87390e6e1cb42b8857d0ba617548d091c919ba2b5422581fd0bf621943a5887d0cce1f9c66c46678e6e1cb42b8856306661254324866722ca0a4c62182690c521a1a3f6c62923a91f9e39b872d066612748b28c430c5209bc346474589ee46ba234c40b0e7a1cec39c87370e5a15d42b8856b0ac60ce419b91fb08d20cf423d83f106aa337466f863f01220ea430e861f15aa162424a84e5027a112c0fe85fb19b2336c43384f70e9a20d48d744698e761cdc2ba8571074647a439f846919591cfe8f68d171bae0dec6f04469a3d20cdc19981990ae215d41d191e90e89102e2ba8571081611a439f83a323d247443a2caa11c211cfe23484a30c4e102c8fd83cf08c615d42b8873f07421f9c7128de51bee2a841ba8d9b02d213f439683490fda1d143cf920d02991f9e39d87390aea15ac902863f0b0a1f9a39fc73b0e7215c42b18333064a32fc39f863f0c3a480239fc3cf1bca1cfc6fb47e7818a2c2239fccbf1b6a34242c4873d0e76168c2d2836f02d2366c1a487e70fda1cfc3a287a30fe21e7c0ad815906c2053c0a681eb058246b25bcc73d0e761ce431f857d0ba92a8639e87371542162c8fc4aa18e7a1cdc5d08caa88d3102c2348aa0968f1e344174aa1a3f61cdc39d8aa1153e118c2ba856b16130fec56cc56b06720cb48df809e902f1de443f883288d31cec39b8aa1153e102c8fd85750ad611a45a38005018a205a3b7c74d0edd205e1fd873b0e6e15c42ba83a3195a00b440b8d711aea0ddc688482b8ea220aa40bc0d10e761cdc19c83bf005633cc8d480d716f111a639d873715422a7c2ba856b06720cb400283fb005a0452205c4630e761cdc2ba8339066e0cf41aa840b08d204ec09e8b0915b2006404844698e761cdc205833d08c60d5423485490aaa12642528ce71612484c06887370e761cf467c872d0aea15c419c8337018a02ac054809107520a4c5bc8ad90b120ba440b52138e6e102c39d84690932339c2528b090aaa152419e846306aa47ec1f8856b0ac60ce41968115168e139c39d873719e61cdc39d873d19f21cb42ba857106720cdc06280ab015202441d4829316f22b642c482e901ae205e0fe85fb023a21843c6c8a30f1911a639d873708162a7c39e8cf923f60fc41a1833d09fa1cb42ba856308d2484c40b855aa42747ec19e834307e2102c2b58339065a152c90a81152425485639d8737153e15d42b1921519e6485c5bc852f243310ac66a521781ea001290ac73b0e6e2a7c2ba85630a42149466a8b79085a017c00252138e761cdc2b585632426139c679521388c61cec39b872d22f614946738b790152027a40bc43d0896335456c842d00aa0012234c4fd08d11d4e2ad882f0ea61e3408e440b88c647ec1f88343079e13f439e873b0e721cb419b832d0c4e128c236881710321d243a5883111321bd418982c7058a102c31f857d0eb706ec2ea440b8e5a37dc7048d4d08160ec4401873f0eb600f2205c4070816156a908c33d06ad483e3cc873f107b20f42bd520d858a1bd4905c89924131d2c40c846a90e72224439520786720db4058805f01ce46a2902c73b0e72160c31f52038e761cdc249866aa403125412f91ff818a02d28fdcbe323be47ea8fec5a3032147ee5c991eb1c29479e19e91e6a3db345c1be91eca3df1cf439d85a2a3d71cf439c873723d647bc67d51f98b222ef28fbcde707ae382a5d0c58d174147d639d8739012e025432351f38e761ce439b8cfd0ca633a28f8c09b0c7d47be2db8bf8a3d71cf439b91eaa3db0ddc6f951eb8b6616e45fa51e98e7a1cec2ba85710746168a8f3c47b06ad47963be80bea3c70e741a94a17942e053a65fc73d0e7606242d24be3866e1cdc8ef873919821cf465f832d038a2f8c2da8d98a2d304e48b451e19b8e024c6c051118af644441d851df8e721cf48eb85daa3bb1cf439d87390c8215f42e951db8e9a219a8ebc337065a06ea68bcd191a2e0dd46934881910230de43487fc97a704ec61b88648f5f1d443d7429397a60a4c70a51d1866e0ccc0cc51bf822a31ae016800498cb01fc62ac76d186f1d2c3bc80c097a71cdc39e8c690e7231b42da8bd305262e4e19b832d03892bf61a58acda1fa1fc2149c293237e16c439b873b18d61cf4634873918da1cb42b8856b0ba62e4c2a885550946129c2558c6118aa2bf41a7847d0c46025c59382c70dea225406287492392218c56681fd0bf52e4e39e8739237e174c2d887370e7631ac636872d0ae2)) (q (ReplayFast.packedGroup 6 0x2fc433868c960f141416386f502122b6644e878990721e2256bc61d0b0d2a6e39e873b0b491e0e3c18b41165a038c589478395362d6c06b8c86861b1e0c14f82991ba100be017802b06191f6e39c87370fb52b2e2b5856309cd1d463a887968f07361414d8d6e878300ac19f85750ad60ce419b83ff17c60c548f5809100aa381c6a5836907b20e2c6f143bb8e7a1ce42ea402f8ad60cb419c8783022a1cf439c8575066e0c9404691d7005e0c541dd83c103c62b5c2ea8aca95af15ac1968339022a01c439c873715ae2d242da8b1c95af0ce42ba8337011a01c439c873715ae16d456d8c3519ae00c40228d3095af01c439b8be90bc22f22565c337064a078c2ba8339011a1cdc6a58d6703aa2b2c592803117910c5639e873917c6176c8f5831495ab16341398ac7a2a217ea55ac0710e761cdc648858d17312a6e06e80d516e5225614f81a08f0700b418643158e6e0cdc1968d4b03820c5455a8037158d0c56019803516390c362ba856b066e0cb48fd83ff07f611ec44a40718e7a1cdc2ba856b06720cdc1968a9b153201c45a28115062a1e0c8fa91fb061a00140148ad5011a102e1c58020861b0cb42b583390e6e1cf40388b450f0647ec08a8a990e7233ec54d8575000a0c340168ad507fe11ec2058cdc8f070cb42b583390e6e1cf40388b450f06045454c873919f62a6c00280ed061a46cc6468e2b19de1adc71987db8b561b6a18ac783062a1f6c6a64315a3f61cdc39e8a990e722a6c39d8ad70c8e11ec18a4ad78e6e1cf40388b45065a15ac8fa91fb15322a6c2ba833701362b641ff889583762de23edc7370e7a15d419b833901222b5c3c18d2900de35ac39b873d067215ac1968071168a04540148a99153600123c1c7370e7a01c45a2873919f61cec67c86270c522d9a3a4c5db23d6352a188c5b1062101de16385050de2473c34440718e6e1cf419b832d00e206ec5fa40718e721cdc39e8cfb0a0a04e403887490f06225433387db15322a6c2ba8339066e06940188ad7011a01dc00247db8e7a1cdc19b832d17c6477c0e28bf523d600dc6a5431595aa0012186c5b10aea15ac19b832d005a07041ff91eb17c501de39c87370e7a33ec16385050e5a15d42b58563065a0c94014802b07fe16c42ea86f30b5613ac1568c4280eb0b1c282807382720432038c7370e7a04e439d8cf90eee01c458384ab04ea02fa038c7370e7a15d419c833700e22b5c062809080e31cdc39d873d19f201c4672849d10621e3c39c8cfb0a0a04e43968075061609a414980a7018a2ddc295855b024201dc0398d0e80eb21ec39b873d0e7633e40388ce5093a01d441887db0f1e1ce467d82c70a0a04e4396832d064a0c6c58480c50d12194c14980a716ee14ac171855b191a0a9c0688cdb023601dc68740758e7a1cdc18a81f9177a1cdc39d873d19f21cb458480c500ea1a32038c7370e7a01c4624887b0fb61ce467d82c702721cec67c872d0aea0ce419b80a901562ddc149826905d20c6c58480c50132024466e8ad7094607e43468bbd00eb16248e840718fb61e3c3bb87390e6e1cf467d82c702721cec67c872d0aea0ce419b826f19a62c1c66c8549093a339405480ab16ee0a4c174831b024200fc0468ad700ea1cf439b830d00e204840548b7680eb1cdc39e873b19f233642538cab093a33942a4877719a62c1c13787db0f1e1ce467d82c702721cb405480ab16ee0a4c174831b024207e403a8bbd003a343a66dc8310f1e1ce439b873d19f6141409c873b19f21cb42ba8339066e194c14980a716ee14ac2ad811b007e01cc0468ad699b31cdc39d873d19f209bc39c8cfb0c521cb443d868d0eee334c5838cd90b121cdc39d873d19f208ac082857506720cdc19980c501222b5c0198be319b606645504cdb8aea15c41d5834f014933662c487370e761cf467c826f0e7233ec31482c70a0a0cdc1999169018a343c0cc81791779334e1378139095602fa64fc73b0e6e463a632c31b01821f743bcc87f0ef1311e3ee831a9887323435b8cee988304ec6324ba18ef221fc3b6474f8276220c3a791e496cf337404d8c4890371d3c40d4b098e721cdc39e8cfb0e7633e4313862919ba026462447d18ea21f423e6c8a30f992c0e8bf810a95ab1cf439b85750ad60ce419b832d07f60efc015802d077633bc04681152352334c56b8b4516ee010c06b8d5490fb09d434480c310cf220c3f3c8390ef91d360f885fa88d311a41ab83750e97073c6d74357839e3692188c73d0e7615d42b883110746168c1ab4469839e368a1abc56b062211a42b88737081615d41d1873f08fa327a188c73b0e6e15d42b8833d06220ea41a983f106ae32b4708874d1a321cec39b85750ac61d2c90c474d86f637c21abc33d0aea15c418883a906a60fc42b1842b062215d42b883a9067a0cdc19c835301220fc4199819906ad1d2e1bd840d1a351a166f9840d1c090d5e2ba857107521cdc5508df31a4e38142068c9d1756003456943118e7a1cec2d1840b0e7a1cec39c87370aea15c42b585630622337c8d08be30ba616ac2d6842b09ca335467983af1c050c462c4840b0e7a1cdc39685750ae20ce419b835723be46840488cdd19b22b5409e844b03fa17ec431886510ce1d243a5874d112a1de443e87df0fce310c1888685161209d41348b0301560a4a584c7370e5a) (q (ReplayFast.packedGroup 6 0x1c466a858d17552e7e6078cc896fb1cec5be4b9b8e7a1cec5cd4b8f854e138c36a4b858e762e7a5c1d0e722852df65c18b8f170a162c5be4b9f976a2edc2c58b9e975f1cf439c8c190b6a30725cec73b175e2e72673c36319cb1fcc3d94ca3835e06825d8c415082e37b25d7c73b175e449c5d84b9d975e328c2c68b9c998b483c0a84cada3a635fa5ddc73b0e6e01c4679858d1775329639e873900e233b43588c8090830d8c2f48c7d0fe91b0e30986e30af61b0c8a78840984b1cf439b8c249943451c0ae473f80421cfa629cc530fe931f643a88588f33221c3cc814c9117185c387888a98cf47141a64c5989a20ed2445c6c521de222a5dac73d0e763294675859117692e0e39e873b1705054e0b8815298a721d442c85ea98a3335460d85df199d303e62c865119892ebe39e8bae977f1fe41b14baf975e449c6504aa18e761cdc0388aa1177e163c6564b8f8b1a163c6074b83985a2e0c2c88c0c971b048c05b489198961cf439b8c790bbe31f23dcc7b90d8a1f5c4484843908615ea5c5c73d0e762e2c6338c510b1a314a5c5c73d0e762e345c7858b17152e9e88e815a974b1ce439b8c1f183a1ac4357913897372e945d3858b17352efe39d873715422efa605c70f0bd52d0639d873716812ffe39e873b183630642c58c0a96832d0467286510c9e2ffa672c7370e762d0414986531851337e091806a99b720142f588579112215a66cd13302b92ec62c58bb099a744740ae4847908e15ea41fc83f0af5333630b861b1b99332e35e86b703c91ad635d86b503c9330663b8ccd0d62332a659c3cf21b932be2068df498f70f3c1d94c778e721cdc63b8c7d0d5e31ea655c3d71ae12f162b5856309c92f0e5e285dd1785325e39b8c9717d1325664a83b0992f1cf45f285df17853256404882d0f6e324e0ea819e991b07540d14c6d86ea0d2262ad1070341312e2f185e100e1312665c8cb70b6a2f82621c57b21ea0d7a5efcbe30e7a1ce465885dd17be16d46594c25981632742ef8c989803325c5ec85b51929030e09c8271018518ce319858697f31cd40fd858f0bf52fd6104808c973317a41d8885da20a21725b3c5370e552d1e29e8494968330048878c24819f033c05143a788be084404743a5874a15bc1d34b2d85b61c22585c4550a1215e2584c45d01192b6e39c82830c721a92565c2c70de52a96257853b089e15e254dc59b0b3a008a415c34508820fa240bc55b168e04823edc139057203740844797823a134c41587968ee3127c05f410d827a00cc281810c8e9304e4161803102190ce639884fd0c5a1bd218ac2750956156c40b80be83cb15ac2ba831506720fec0f2802b0fb50f0631086d68673079439c873715462a9419c856b066e0cb466091df03822fe43a48037169246dc08a43158e6e1ce42b581e50fb600a41968339022a2d242ba83370e761cf41e0802b1536024456d8071027200fc3968589062a16c48ec886b10721dc42fb803117f200cc6608b450ae22b2c2d291a122d6029218ac5750ad60cdc19681c107fe0c52565d1ef07812a6e1ce85a28ffb1eac0ad43c187821f6e39c873715462a9400243c18782079401f87390e6e1cec67e8071067215d42b8856b065a00a408a8b4902721ff42c5858d195e2f041d4801b000e2cb400e8adb1616112c13a84ab18aa01f21e0c1e50e721cdc5518aa5067215ac19b832d064a0014014802b022a0a9c649830d0fb607041e047db95961f6a3fecdc703ca1ce439b832d064a00a41538d810532324a0f2c1e51ac10efe0dd83fb0bb507965a087390e6e1cec19c8575066e1ff45848395011e2b6c1df81e50152029c636867123e634b40378d4e83cb2d043fe8b09072a0ce439b87390aea0cdc0478adb064a2dec0208c3503ca1ce439b8b7b0ffa2d042ba833706722c241ca808f15b6010c66b8365016e010461a815f15350efe1998b410ffa2c241c483bf065a15ac2b8847d0486028a584c7fd0e721cdc39d8cfd00e22d9c2c68bc1066e0ccc0cc8b410e6e1ce400e8191077e2a8c552832d064a00148e090d51612090c1b2920701392d9e1df8e251b2e1ce439b8333065a090c6e3823318951ff65a083590e721cdc39d8cfd00e232bc223858b094e2d9c1c087fd10d21dec8f78d0717322c2c13a80c297331cdc39c80710e7633f4657858b16ce47bc0628d2696cf1ce439b8caf0e761cf419c8575066e0ccc003808f15b600345e085a303312d161c491ee96830cdc19285750ac610cc0f18b08900310346ae47738ee61f944004b2d80e21ce439b81fb03fa2f0400d8ada96131ce439b8cd700e2178461a477d90d620e43b845f783fa112c03d45f1910620e43be80c1827603021dfd1d723f62c242f891d7005e47ec39c873715462a94038873b0e5a15c42b58563068611ec6708b790c7e0d5430f861d073a0efc24a8cf519d238546828e110bee45ea2f8c02f0e721cdc55285750ae217c41d48caf0e7e11ec1aa45f1a3ae00bc39b873923f62a8c55280710e761cb42b8856b0ac647a41a1847b19c22de431f861f0c3a12546748e15077e33d468285f122f50efe27283bf00092c9623d809e8ccf14143338ad90de900be19f873b0e7200bc8eb91fb161211ec31f858500091d2639e87390e922f8a58ec33f07160d4a584c5750ad60fec20185ad0775219e09d82750956) (ReplayFast.packedGroup 6 0x57c6d7522185aa1c2a90fc27d0d4948760498fec912f0e2444b8368a437103c45152198e861e72451c8a306bd485e071804ea42b024c7d3521388fe0d823cbc5250f2d36d68c2857b080a1f1c6da4acb86de2b2a906c8511079481e0b88e48912f101444b5205a0560e241a95201a07e43bc74151fba05607347bf51f9847e190a8fac36f06d147ce0d98edaa3db15ec2078bbea3d7061c1288164a3d3103488851e588ae18228f1c5a323b3114430451d782d2474a8eac1af107a44540a68169035e43b48788d2d033d474e2f78596a3a3060c0b151c985b61b728e1c7650f6d37868768de110790d1e1b78346a3830d2401d875f0fdd46fe202836f1b0146ce10181de8bcf17bc41f857b21da215c88290f1108a179c1d981a30b761c34261828d0dc21b620bec83f21da20ec42b90f1108a05f28d8c747033d46be1c59192a35b0e141b446db87120da236cc6db0afa1b628d5c029193a303c09184e100ca114c21551a9835e439687690f1223d30de0b7814c86ff0754872417d8bde0dfc61b81a903620f6c0be4c3783a61c5c2f3437f8bde06840cf85bd0b7e0b840e48501057605f61e987e3106619fc61b85930b2a05f41bf51a1881a0d8a1aec40d06b9467e1d885e10b7d466e3ca831aa32b43840cf518f87120daa8c2c3d72221326e8e28c9aa2ff12c43524897912e0ec28bed1cd10c545ee1198150a2e70cf42c3516f818a009287fd0ff076145a612f916384f602c28abd0ed039a43c40cf515582de1e928a8c1cd033d4526202836906de326a8a3c24502d20592317c6770c5d44ce0918064a24f0a8c152833aa21f12fc051510d8d8e161a884c87b239a1bc2883c3dd21eb01bc01d50ef835e438a565cacb06d1438e0bc814ca19f09140b34e2b88fe3896202836c9bcb07c46234de1a1e244546b54dd782d2058a6dac36906de0d226d7c16702ca071c0b4819f1b47448c0a64d9b8c3e1be436e4d858f3e1edc6b54d81a2120ec26b8c7eb108a17026b7c7471ad705346aac19f1a9b05a4696c1c702c534a619e80049a4f0cf48d14d1b8cee20fc439865c8bf317e40d485be960f20dc4544ad583660f742e04acb880a0ec2451c3b106de225e1e7835291130f741d84887a3b620ca43fc019011d1e5e09b879690fb07ec56a4875827246aa03bc73100ed0c5609d83148ccf04e433348698e6621f2433c139160d214e39891c2909704e48aa40c3894a030a424c73310cd1dc609d8770905713ec41548398e622b2a3f6c7330fd91d3639a874c86230c440f2482d8e7646523ffc27f22c51f9639d916e8d1b1ccc346468b8e661a2a343c7330d0d042e09c810a821304e408447198e5e1c6203cc13d00f11a26399868880ff04f403f407b827a01ea2fdc7350bf502f609d80bc817f04ec05f40bb827602ea378c7310de11bd639886f48ddb1cc437646f38e621bca3c5c7e50f151f5e41c87fe8f2b20e43ca47c38fae1f0a3afc7d70ebd1d76416875c8eb320b43ac481590d22052407c869101d208e43f8822903321fc40c47cf90fe1f3a413c897104d203644b880c8fab225c3ea482591462092422c87510a520ee444884a8eaf22243ab4835910e21222bdc8450af5156e41d855a906720d42ad48319066156a417c8310ab51f86417855a86371f8418d47df8fbe0c6a08dc1370235047609b811c823f04dc08f407d827a01f2090c13702412ede2d78bb697f3111c5fc4b678e6e2d9a68cc73b22e52cb639c8b2c97eb05145fa4b09828a2c2219cc2c1067117de09e85f68fb713e43ed4d178e6a4762688c33d2335343e25a91a09a1304fc8d84d0588aa467a67ecc4b229102460a28090811705140454089828a0222047c145011d0d4e19e8352811b05140464115828204521e4c3410791182e39e860a8c131cf430446078e7a181a302c73d0c090d4619e835086d70cfc1b54367867e0d9a1b4c33f06d10f1e1a083c6879b0d041e64161828e05820b1c14702c50f2e1a083ca8e171ce438546a98e761aa20b2c14702c9059e0a381668e571cdc39546a78e761a9a352c73b0d491a8e39d86a28d431cec3504133827e04ca394c7370e511c9e39b87268e4b1cdc39247238e6e1c8a384c7390e111c1e39c87068e0b1ce438243a7828a0e9a67cc33d23c51f7616b917c8f5b05fc18d87dd10fe1eb23f1c31b0ab646143f14cf5835e2e7a3ecc31b05421f4c3ec4cf38fb20c6a675c31b0fca1f8a66fc12300cd330610d8150997f05c40ad4c9d8052337a42cc859219e186c83848598c32185c83944358af6438c42c442f839e3d9a0f3c4350ac210ba0f0c1e10642079a64dc3d706912d0665f91e885270a4c6258b40973f483c0a6429385261cec39b8b9e911f1cec39b807119aa162c64e48098d8a223c4044bb1976210346af4c998c36371257ecafd06bd2b36566834887831ce439b83c098ef31dc6658c9898f301c439e873918f1326639c8737198131e663c86b119a1316e3878070981f048c8dc4bb78e721cdc27186210da9052e119814a8ecf1f5c3b34aa1a2ae05723b2c82d0ec921de43b8aa085271cec39b8bb7221a0a4a5dbc64f0cb2316a5cec5ef1be92e6e33b865c97171cf45cd8b8b0b22163464c4b8b8e7a1cec667858f193521de5c58b9c90b7216c43b488d90b622325c5c65917152dfe39e873b16fe306c2c68c18976b)))) (q (q (ReplayFast.packedGroup 6 0xf3c2ed81a5033e177c2c9836f06a5104639e87390c2619ec68588470e8e305c6258c2d0822068c3418681052e17cc35885f58bba30ba2f9c72d00e207942fa85f30dca1b9c3f14c178af6441442387470e7a1ce488883b5079e332c90285da8cf7184c33b870f0cb6216c42146798e5a341c7028e271c52185c387884300e2079442d86e50dce196c32f867b0cf211fc712861721da31f42bd910522220ed460584430996074c0e487e2982311ec8c94b89968a1cec39b8c3300e20cdc199858d0b162e2491a8c10981b1ac46154c03876e13925ffc49306d92fa6249836a97931ce439e857d24d12f0e70f870f1c412ec6627814c8037006c39e873b0b460dbc93585750ac610ac39c8337065a2c7c0dd85db06ae0f3c5d88bb5881a2e925d8cd8b035a35025d2d1010761200620a880096ff07540e78d58963f49ac70143578e7a1cdc5e440f9834a067a00dc73d0e720cdc196875b24d615d42b1842b065a0c942d591df0b92006c612819b0552224200dd26b06ae16ac7068e050aea158c215873d0e72006c6068bff185a162c038927b185d006e93585750ac610ac93983571a86477c2e48b1f0b56383419e857107520d3c00d80f916f201a470480290c2635dc5bed0ed053e49e258fc73d0e6e058c6d38d8d039e06b45e140f99c1a37b46af8bb103aa03e2580c3cf0bb50e0e261828d0db10d5e939833d06ae1054625840d1aba0e0c569c0050faf1cf439c8337065a16043ad4383a4d615ac2b1832d064a00a46ba9275237613ac15684d1053e30121abc73d0e720cdc19683570b561d6a1abc383039e15d42b1926b085633f42b88357181a0ea439d87370fae058c3a58db71a4e2ed23ebc1d5039215d42b1926b085633f4003801b003a1f5c693873b0e6e01c466a8ad31602112c57dc07d04ea12ac3b68ac98ef203023ebc737066e0cb466185df1aa206ec6d081ad17d10e0e93985750ae2158c935842b06ae30341d48007067a1cf439d87390e6e1cb460f8c19183a306c1c18b7f0bea006c00e8ac915f604f413a84ab24ea03e43eb8c0305760b9463247d7937e0cf41968325051a0ab40d180ed0f6e2c7c8828d5100660ec207cc739183a1cdc60f89bf065a0c9435886af1806305c15680f900090e0e2ba856324d610ac3eb4357a4d615d42b1842b06de0d5c206838317fe1f5e5d292751c510e0e1ab840d24e60d0c2ba856324d610ac67e8b7d0e96058c1c18071187e31e21c1c5b10e761cdc22385df0e9a335443584a70fae0e0c003831098f338a4196832518f12df62ba856324d610ac67e8357081a0dbc9398b7d111e177c61f8cc31a4f1ab4357910a99871cf419b832d1aa206ec6d081ad17c930fe39d873d199e299419e87390ae2158c2d585d51a4e161c310916b092a30fc66186290c9e38c21abc36f24e60cf42ba856324d610ac39e873b1be649f45ff888f06ae177c0a38ccf24fe16ac69385871bee188433b8df8a4ff0cb41928dfb18f30aa463c527d8e7a1ce46258c2d0b1601c461792751bf649ee35686b121e549e687881a2a4eb1cf439c85ab0ba617541e781a524ea067a616cc4b0e7a1cec39b8c2d0bba30ca93bce051bda0dd46ec52758e721cdc3db90f1220a43b41d9860f09861b526f4cdfb1bd20dd47145273a4d60efa938c8070d5a43b2359c6b30d7207921dfc73d0e7215d42b58337065a0efa5e4cc2517872f0c5e4526f866e0ccc19683251a9235041ba8d3c984b312c39e873717ca177c5f44b7d96fa312c5c54c0d8e7a1cdc6128c4b181a17746084b9f835a2e7a936c02b06820012935c5ad0e7a1ce4934c337065a1d6a566c375159a0d7a933c5ad0791499613e86a6a4c70234045820d0049498608a82d30145497e289925d859a045292dc2050c1149661808132a4af0e1c8c94de183aa378292ac36f0b4d378687690f1100e31f46f0525385f6494613d825ea49f01ac033924d84060242925c09320a1433e0e390cea49310341d852478a8210aa922c75f1015490e0e787a4a48347348cc4de19bc2067a91fc04500f948f6125815aa4770bdc1534d7f85920a9a6a3c2d103fe0cea6a2cd471a8a0cea6bdcd7f1af60cea91cc63d0db948de22b919ca46b0e2c0cb5233892a02c2918c3dd07ae3bda917c20b0c11486e876857b100e1fe490d514da29a134a916c0931df948ae0498f76a40b06940d05201881e0ec28eac0c5004146c62288368a33f06cc01d50f5836643d28a4d1b1101537861d885b70bd1225e1b6847f0cbd05f66f0817d112e400a451c19f10bf1d1c42f4897881a46147fd867da1da15ec40387f9114505f66f0857b0f8e05f47fd9149230905f641f883b21da31f44038de106b2363c6c88343233e225c80785ef0bce17a4202841106d205f41b7867d0b25467e1a1883f10e620ec87688071bc2467c7f283591b1e36440e3816302ce05a412291d508fe197432f85e30e2a0ec444b900f0cfa05f28ead18f06d6403c1b791d2a33f37840e790e7033e06cc7714de1a1da201c0d7884521e2067c8cf83d7039e47546f0902aa3ab43b440381af21e2067c0ea81cf034248048ea828d1eca40d420683b5203e130c14c8c0f1f6148068768807035e2114878819f233e0f5c1e781cf107a44546f09205163a4802914c39d232536d61eb8db4a44f0bec0f152258dba1b5c17f8b66a447) (ReplayFast.packedGroup 6 0x223c70f48978e7a0cdc199814703222602447c5bd0c1e480a389c4e722b61b62375c01b0aea15ac6fa83ff0b9116f600d85bd1c0e0dbc375857b220a15f41da46eb803637d465985c88b7b162c1b7833706660cb419286eb107a21442dd85bd079e0d4c0d98e0307ae34f2375c6eb0b72380c423857b0e8e441444b819e8dd7437470146e586de006c39e85750ad6158c35583c100e20eec44786af0d5a1b8c37286eb07f2139465b46eba32611ec86e8e088dd31d6c3c046e5911e0f0403886b10d561cf439d86e90dca3222374c88f078201c435786ab0ad6158c19683250dd2034427582ab19491ba61b783c1079e223c1a980710dd214b437580711a4e3762375c3bb07ae0f8c6a146e987760dbc1e7888f06a62c1458f84a708821ba4396882f0e26454c3754b1f9a020f5c6814b05995635da375c56b0d56158c1b783c1077601c444786af0dd21bac27283cf0e7a2cec1a9810b07c60f746ec47138776223c37484a70e5a11043f0878d106e0f3c37183c100e21abc355836f0e7a15ac2b18b0509ca32941a980e923ee2db4389811c960b220c355856b0ac61924344827504de139439e8b05012a3112447c3bb078201c4355873d0e761ce4396856b0ac633dc25384e519da1acc6658523195a20f464580d110a216ec2de844109ea2b4c5a180e9111e2dd2569c139058600dc581488f826e0bc43a9475b8f1a0472372c32d064a0aa22e4c36f00360dd41a98de28afb10141b443c18bde0eee70a801ba4d6006c70143118536068a017c613005d0ab689b83b081f305c40ac401b855a006c5dc80f90aea49ac2b1843100c2462a07cd1f501f10ab600d81c7055a0c4493a8dfa86230ab461683111be6184c30b8df7077637e2156c40d0036071c39e8739178a2eec00d8337064a1d6c0f18147062203e41b781c7065a15fc2d583c1034a17240cf83530f6e37a488283b5098631dc8db82ac878316ac5dd875b0036071c39e87390bb60f3c61583b1100a202c42b8747034615f40d683c08afb0c4407c836f1a92354444786bb0dc90f062d5857d062203e41b7801b038e1cec39b8d9717920f045c5475ba4d615d42b1842a862303e41b791ee81f31cf439c8337065a1d6c07c92730e7a1cec2d1839d0b4a49ac5a2801b0e6e0cdc192857d0b56077c0af866d15a6382c706870f06212b4e39d87370afa1cf407c85a500360cdc19281df02be19b458f873b0e6e15f439e927301f2169400d8337168a0c940ef815f0cda16ac5698e331c6e46ec6194ad3a4e603e439e873b0b4616945bc916b172d03e607c8ad300360cdc19281e300524782628c7f506bd2b4e939833d15a530ce30886e4978b175461985d2963f333461646b58c2215ea07cc0f9163d0f060af866c81f303e45e28c510d6a0f04710861b18591ad6935832d064a0aa435a8e0298a30cb41928c51055249ac35a8dbc98a32f1407c926b00361cec39b8337064a0f046e88c5103be057c3368dbd0c1e30b2628c3c124d615ac2b184e515692f1607c801b0e761cdc19b83250afa19b412e81de877749ac00d8337065a0c9464f83bb0b56077c0af82a9178a31421ddcc9f0b1249ac00d856b0ac6435463884e524d60eec7014c718e72187439b832d064a1b541548c51956a388261fc171029a30be89e8158909f44d442746e58036071c39e8739108e44443a386e481f303e47108b1f0d6b006c0e39274877716ac00d81c70e7a1ce439b861f0776174c36a81a5079e130c8a483b281f330bc93980f9051a33348739145003503e6666926b01f230b470586770e1e1ad2619c3cf034a30ae8a483b081f3333407c4b978e761ce48ee834f0c8d03e6935801b038e211c61687471c1203e45bcc73d0e72176c1a78b788d6b49ac39d873719220a6c35a8c2d1b792ad65cb8ab4977730ac00d4bb9866e0c940a381de956b2ad46658bba972f1cf439d87391772332c3578c8b191e16345cb4bb98e723294619858d17721ac45ca4c338e761ce467886b119050676873819c985f1aac935856b0ac60cb419284e5185e0aa46194c2f8d560cb419282a919961ce439b8c2e98671ce439b8c6f19521ac46534c2f98e61abc6384c2d8af6211c88287470036071c39e8739033e068c0d28ccb18f6176a615c337064a077a60dc73b0e6e484c3354bb7865a0c945db4b8f971e1b5a5dbc3c1176e0a9a60bc37518852f266ce8c0b1b411f5e0d6819e8f731ee40d1402f8c36372a00dc02f0b5a2f2400d833f0fae161a5cdc611173530360eb8158971326044c585df12c10efe4ec85dd139d00be01783be9603073c0ac489798960ed23becda303411b9e1968325015a44c2372c6e5033d17ce39c8ca50bbe17cc60246e5834a2c02341d1cd105d1a0668b877d0bed19ee8e2834a8be7177c6064411a1f61eda017c6830dca19ec12284110e1e006c2f9802f1c1119ee0b386830dca185c340801b067e2f243eb85870e1e2e2462581cf0cf51b9600d833f17921f5c2c385ab1c411046341864908211a0e70f8bc92406006a340c01b168a384233dc5ab1b6e305c6d34679985a1cf439d873718a117ce38786170036305c421840510b6225a208c01b067e2f243eb85870b562d1433c84111c1619ec706441180360cfc5e487d70b0e16ac39e8739082238dc3088677108e210c41e8c2d0e8e216c41a91110cb6)) (q (ReplayFast.packedGroup 6 0x1cf439c90eb160510b62f78c5a832f05d40ac402f805e1acc66590ed21e2068400d8582805f1aac2b5856309ca380c00d87390aea15ac01783f9032e0ecc5f192711971065e01788a31c0500be216801b066e0cb41dd802f03822c0a017ce110b7a065c1a7802e832f065c70183570e720da465384050d5900be70190dd0e761ce401745bd9c22065c701873b0e721cdc5f18ca9069e4374017c60f0c7e00ba216c3bb1c060cdc199832d064a0f746a24383853e068a1bcc2bb0fc50d5e1bc835721b205542ba8563066e0c9421581df19390de61ab8e030aea158c21683790706055419b832503ba006c39e873916fe44b460c8c1d1bea16d45c543839002380a1bcc35702aa0cdc19281dd0aea158c21683831c06006c71186850e962ebc1bc43578aea158c21583570b790de600d8e23066e0c946b181e306f116f639f85bd00360e0c7118e030e7a1ce419b832d037a2f9c5f285b3184a30aa39fc3830d0916f600d83831c4606cc6a4437983aa2e4a1abc3571c06006c6d985bd06ae369439d873d1c06168c1b78bb486af0cb419b801b037a1cf439d85a51c060de4657873f035e488c1ab43799c061cf439d85a306de0cb419b801b037a0de46fa835f0fea43c42c18b9686f32d041a1873b0e7a16940b483790fea1e741e98d8b035e05321e9c73d0e76168c1b7835e86f30cb419b801b037a1ce439b90f1100e0ec41da83dd07a6130c3de828d19961b641bc8b97984a067a3dec1a3034207ac67e81af0f792e4e39e8739183a2e2e61585b318311b9600d86e4970b0a6c8794b83835e36ba5bcc02919bd2d6e30b857a96870a6c30d8b82967f124c12f4b1f990a035459f4b0589a20a7c89c4b038e7a1ce462446ad8d5a444255ac1b31855228e19b8333065a0c9445183dd1a7a0f5c451c01b1bc60f646a5489788fa028a447c5750ac60cdc192843103c60d5a3b9c773070121e6907814e90a30f64888473f9b1a10346c5472d9816185c21a4717835e472a389d20d0b811bae39d87370e891b9671681af1b3917d60f2873d0e7217d460e467f80e216cc0f246799b8a186470f4625a23a446a2fcc7650f3d179e0d191c3009d17263578b5a8b77006c19b832d0382325c0ea8bae8aff103c5d24523879e2e921c1c52307760e0c00d85750ad6158c21583ff0b7615fc1ee8d408b770cdc196801b038210345ef873d0e761ce42f7840d199e33442dc862521da31f42dd91968aff006c39e873b0e722e7465d8cbd19621b8c3128c4b0bce46ea291c3830776148c00d873d0aea15ac2b18df70afe10ac2f7840d07fe32c22bfc5750706148c6fb83bb0e7a1ce42b1842b0bde103466885b90b76228c8cb4523803638542bf85750ac6148c307842b21da43c42dd819e8a471cec39c863f0b1215d42b8852308f60e822ddc01b066e0cb40e08c248a47065c291801b0e7a0cdc19681c117b5148e0cb873900360cdc1968523038a2f72291c01b066e0cb42d98523038a2f62291c73b0e7218fc00d85750ad611ec1fc43838706382c87c8ded0706382c41f87f31076006c70381970bde01c42c9864f06c10e0e6f6801b1c0e065c2b58563065a0c941c18c1b0c1e188441f8e0d0552139441d91d715690e0e39d87370ff61fcc89a883f0c1e19b4122838321b6369a1c1c73b0e6e183c3a241978a4617240cb873b0e6e15d42b18337064a10ac33c81df070618843a243838b92065c2ba85630856006c29185890ad60e0c1ff85ba870719e40e3801b0e7a1cec39c8383195e446420685ef1b7633dc30c90ed0bce43c42dc819e870719e40e3801b0e7a1cec66785ef1c5a372430c83828b93380c1dd819706de17243078dc50c32480c70f45c98bde15f4876883f100e31f441d91970b2a071c0b48163039e0ec42dec3dd1a6d0e0e39c8737108e15ec3a3910503460e0c1da437980360cdc199832d064a38bc0d78d9e832f0de41b783690aea158c2188379067e065c26185890b16164444b86e50e721cdc71086d9065a0c948db82a68b0736642bfc1af036634d2234c2c700662c0a1bcc5890b161cec39b83790a46188433686eb003615d42b5825d07fe0cdc19281df06de006c39e835308d22e4c5e38c128a471b9471043798dca0dbc2c483791bd238dc8c9867708f638ca1bcc3790b06187c2de86771c310de639c819709861cdc36c828d0b1601c439d86d50afe16f433b86510c960de46fb86410456211c3e182291b750de62bf85bd06f2162c038864b0cfe1ce40cb84c30e6e1b6414684a706de1624423883d0af61d1c42891050a4617240d08353036649ba2ddc36f06a649da291c0710a46006c39683cf2492381c68185bb0bf216fc38b84f7058a1f8a2dec5750ac610ac2c58071032e148c25386e50e7a1ce43968d0b1c1637e488c8379225233441e784f7173220dc17788a90e31065e2c58071003615d42b585bd0c96223c0cb8df906ea379c19e83ff2251065e44785890dca0dbc00d85750ad6065c6f483ff06a51b4e43c91750e31065e2de860f0e6e1cec335866d111e16242c58591112e0dbc39e8337066609740558713032e1b4c0c889828da70cdc19285870da6077c8d5801b0aea15ac19b83ff011a0dbc1a9873e832f162444b873d0aea0cdc1998a8b170a065c01091b701191c4e39c87370ad6158c1968712911f16f42c580710c96) (q (ReplayFast.packedGroup 6 0xe2c1b54c4588c60292619c1bf133130be2a28726985b0f4c612c5350795306e1c485a6967f0cc409f8323028602bc59f80b0983304fc0a1825d015d30561b781690b51304e0a2813f181710940334c0982de30bc61b4c07a27a0532602c68f0c812fce37186130e251ba6374810897e304fc0a180b097df02fc3bc8c4697cf14c4178811e97c70b1c3784be18d1e16a25efc779017d2f7613d8164968b114c5a24bdb8a0e14cc27341c3872a0da20dfc1bf0652070a5ecc3d923812f5e012801f095e11740a54bc9882e445a5e3c33f068211442154ba181822e8403e4bc5895e12525e1c04105da04825ddc2750d112ee625a84ad06d52ede17f853d0cd21caa585c02b084a0f221aac33f06ca2c2c1a9850f06a92ebe43b91b10c152e9610285f510ee0da25cec25702cd2e5e026876318a12e4e1d5836a969f2d3c5c7c415082e41625c5c3050a8a04ca5bfc50b0e112d462298090969f3dcc2068f74968b080c02d808c968314dc368872696630c0c39d4b2b85fe1c9a586c20523392c2e199853b06aa12b40a546e78a661b9a581c3d906912a9629f9258942f1a0c37848a387b2224687f834c911f0df41a4487788b6182a3ffd05d06ee414a3f2c50f02951d1624980b48803113421843fd880215a41fe473fa4623bea39ec5410e511cee2a0872a8e730a1405747378312058a375c66916cd1b9e25783368dcb10541da46c587f6175a361c50907f519fe1f78387029519e610382cb00e117d622882050c1517ce2ec85d508ae182a2dec45b0c09164e29d814a8b070f5c1d8457d8cca487a2bcc4b10d4d15d614387e48ae30b7c13191988ad714148e691530de60a7c08545638a0a00dc2dc810b15b21bca21ac26f0c521a22216c53d05fe19a439343d387e2499a1e2c2d90ba21c221e1c21101210f0625784bd01690ef625f86a88777061c12981648037006c6a3433b8036449a19bc01b16150cce00d8aa4865b006c69f432580364632158c01b0ffd0abe00d91a48297006c2bc407180360cea017c2af063a0ac200dc02f00e216bc19b8df10ac615c45db8495065a187c70c801b1c2a19e441f88571076387c0a58e110cee1cf439d8333064a0f042ca859319c605a41b7835b10ee465c696825e866f00bc03885af065a187c70c801b1c2a2edc33c883f10ae20ec70f814b1c2219dc1e0859306de0da42be8425232e07546b0414b8e761cf42d28169003600bc03885af1c2a0cb430f8e19176e371433c88470f42364c0d7814a865b00bc03885af0e721cdc1968325171d0796672835e833b1e840a7407180e2388400d819d077600bc39e8739066e0cb41928e151786187470c82a91b8a1b8c14d86c3191615ec26185df0bba0f043fc8c77180e38440f1842507a637c2038c1e500e2388400d8737066e0cb41928e150b6a0aa46e2829b037a2f5a1dccb1f16e10d1e06b8b2a833b0d1c00d819d1c420cb41928dc905520a6c448801b033a38846e4829b077643ca1a3c01b033a38840178341065a0c946e482a905360d1c0a3858707860ee40ea8d670126303c6c143b9805e0d040a38587078a0f0c202819d0036024c6c18e2105361cec39b81a30f66215c6058e2d0cd61b9c3364347803600bc1a087390e6e0cdc19281df237a30244db8c070d5e161c1e185f2861b10d42f54293a43205420cece21005e0d0400d873d0e720cdc19683250526332c0ce8587037a0aa44c98a290b6a28ba0cece210526332c1dd802f065a0c9418686af00e216f42da83b9055222440ce430d9c420a4c66583bb005e0cdc1928347077a077c18683b9182a06940ce43bd868e38841498ccb0e761cdc3a28e2103ca1c3c1dd86e503390d1e71081e50526332c39e8739065a0c942ef82a919150c3667e85f48527388414986c305363712149c32d064a0aa4710873b0e6e0c3433582931b9a0a6c5e1802f06821cdc2de8a31190e0ef42c342938e6e1cec335802f06820cdc19983250e1e01c40f285bd0b6a0d1c12f81df05260ee41db8a910b0d0d1e017834100361cdc19b832d028e161c1de81bd17e50c3639d8739061a15ac31f84631c420d1c216829b0ae910b62b885631b9a36e421685831b8d0d1e71083bb0e7a1cec2ba857b05361f1c6e6842d0e1e371c33f83470b45160e5a284948aeb0eec71090ed229e2f0c362456b9c4238c48e3888a861b386439d87370cda0cb419282a90e7215ac2b183370c7e190437581df015a36ac2ba84e9061a30122bac02f005a026c07d43bb993238820e0ca17069500be0e0802f1c410d5e2f785be83830eec1ab8e0300360cdc1968575038216140de92030b0619e44cc83dd111d07061ab833f000a0704014873e911f380c1dd817d1a9d1cfe2b183250e721cdc2b5832d0e7d15d62ba856b00360ffa403c987130216d44af48018a620bc48d347bd8a620bc43f145bb96622d7c06a8c7483830cdc196801b03820eec2ba8563064a10c40f185bb1a6206cc44745bb8776380c20a85ba8e972c345a880dd169d1cfe15384e70db11ace2c085850daa03dc36b46ad821617dc342c76f0f0d197641d88730b32451c32e402f805e0eea2dec67f17c500be01785750ad6006c1ab8b4507f21aac2b18337065a1a140de84e50e7a1ce42de8be117e216cc5f7468586ae00bc5a2873d0e76168c1b78e030d66326c6ef45bd834a) (ReplayFast.packedGroup 6 0x15f21e1c45f0785285e17c8b40878b14541e249558a322cb23c1c37d06951d2e229808c8cbf0cfc0a3858689df185c32f44ed89de1574276471584ba059a36cc4a70b161a2a33bc2d505061c1c2b386a88b93142c38345c5856a098c3ef415f84020bec0af81dc8b77030412787cd0ee90ee613a868a81ff0adc0fa8cea818703fc06180e5018603fc06d83b88ad7030423691770eed0ee607f80c3027e05040708b0e820f12ac13a8c64818705040618b2901fe04fc58840c381fe2cf41dc80c3052a041a20cc15f03bd030e0a2813f01fe2cf406a8ac101861cd43988b1516e2172c5af803319fd0ee60a2813f01fe2cf406a8ac1018615940a0832303ea07f43a58b150b8a17341dc87290e56188436e43b9828a04fc07f8b3d01aa2b040fe8b15018605040fa874b0b9e2d7c2e68caf07720ae42d885c9107222743c4810c820f04fc07f8b3d01aa0ae457b813502820cac2b681070a92154424f84a5095612a45b48b650cee2d746678cd10f0633ac65e86ab16b218dc3834107827e03fc59e80d515ee030c2d88141020e099c13a826d16aa19dc5a98cc30f0610641dc8caf0db22d6441c889d112645d42b5852916d219945688715162915ae0a2813f01fe2cf406a8ac1026a20dc2258719162a19245684419818615cc195856d15b618e463a8706820f051409f80ff167a035456082b915ee030c2d88573026a05042bb919906361f9c65d8b5d0ad6041c20c87e3195e140c27f85bb01822d942e58007069e2c541d58589158d106607f8b3d01aa04fc5ae803f027e03fc59e80d512a625540618565028215dc191841916c210c421985ad06ca2da429487830e521cac3108c390db9041e09a8b3d057246642b58ceb113e1f7c3b78145027e03fc06a8ac1018616c42b281410646041c03d8547006200cc3a585bb0ba20ee437986ab142d15ae0a2813f01fe2cf406a8ac10572030c2d88141088a112c2dd8b150b96173c1dc874b006215aa083c7df0fc61dbc083807a9697141437a4b3d81fe04fc0698b56958f07f42258ac6967713dc37648878896221c68b4b15827e050459d80d516d92b4609f814101fe159419187270f0615cc19886a715ee05140a1859d0b36009c58a8b3d0012003c5684b15827e050458a80d516952cf6697870f1a5519de07f867719050ee607f813f02820ee233bc13f02822cf232ec6770cb931360d68cc4987316ac8864bf18f2a0472363c6c722e52fbe0e390f297ab217c2f54b9595b2042a32fc70f0cbd2dce2498bf0963f18648764aff8d0a01fa19ac4f70d6e1352061c0c301ff04fc0a080ff06692b3e34785a2944f105464a433586460cac19883351af5285e39485c98b921adc3588b728b9317245ab4347863607163c481088187071407280c2838b030c09f8141038a036c58741c581c2030e6598577066a030c5ea4119a2121a32061c14319662bfc0618c83095609d466a814116520514567813f16ae04d4195856d066a046458f87090e16285c1a382c30389285e5128a27027e2d5c0a082f1196e1e0a1a3c1fd17dd04660fe84ab04ea0b1c1a3811917dd0d1e282844b0629030e66a8cb302862bfc0a08b29028a2b3c09f8b57068e15cc1988135065615b466580c304e2099c1368b95189a30e46568cc319021e0c2258531142e1c2c3528575163e192463785050952200250bc14315fe0504594813f16ae04d4311863b0c7231fc58f84ff094a285a66accb30aee0cd439a8bd58c123202061ccb319ca332c66a814315fe05045948145159e04fc5ab83470ae60cc409a832b0ada0cd418d91990fce32ec8e68c6f19c62e5400480c318fe337c38586a9163e166c2828839190216d40e2c1c517a9338e6598ce5199633541a38ce299cb04fc5ab814105e20ba43c18cc31899332e0a08cb3165204fc5ab832b0ada0afc1638c3919962c7a671c14315fe05045948145159e04fc5ab8573026a0c6c8cc87e7239a32ec637857519be31fc25280be99771f9c2548cba99bf188c31b8b1f0a0a1bc266ac145159e07e40fe8b95195a3202668c573027e09c41368b4b16a618ec2ba4cbd8ae60cc409f88ab113e1c6432486a50c4618dc65e4ccf8aca0c8c666c6610e5532e61388cb8999718e43854715827e050406a8cc30f060514560844b057215cc09a8adb243e32bc5b886d90c4638d4378889d0e2a20da661c5650646198c3954cbd8de22dc265dc00b018132ce06c8cb2997300240fc8c64996f159419186c915ae1caa659c13f02822c4606f8b10849b33cc3e6824c996320c45b7c82309050d1e355856506461ca41a3477f8efe02fa59ecb3d01aa2dba657c0d50a0a2dc257bc13f0282050c57b80d515d932b62bb83350b3a46721a3c13f02820d1c3c14cab8ede1f7a1a3c56d06561aac3848b59068e04fc5ab814101a62ca2654c267194f466c0904b59827e050435e86b107710d1e09f81410d5e0d1c5ac4ca58a12366a64fc1ad02992e4e63c8b929937326c69181711a29326e0b781791b5932660ea85e8992f128c3138688992303ac647c50d0229322e24d85270ab53226012808e990b0a0c31d86a888eb0824048446f88de11d40a54c7b87e20f2a63cc36b089e0db263bc2d903fe06ea63ac6210b561b7a639c3cb089a0f32638c5ab0c3e1bdc36e4c5b8a120ffa628c83b0f35312e228860a9893))))) (q (q (q (ReplayFast.packedGroup 6 0x7a3e5c17106ea2b341af8afd0fe21fec27d9115106a44d40a7859902b60af413484a30c56085c11d87cb103611aa8d5c2ed023d32b613b8caca34f1bdc2d58c710dae14dc28384e69b27364c0cf434b8eb21f1c00a834b0172118c0514bf18a5e2fc418d51a5813a028c2898114a28305bc8a0503d9f864234268907ea0533e9c80b84d120153bb681e902907c63bb28d1d0471f62134481d512d978e44b28c6c45124b545c629a84009f573ea43718faaa2930ad48a4515988be182a8a5c51902291f463e888aaa29309ac6795147842202328a2c2fb040a01c289ec61f0c8a18fc25d82830d4d44de2eb85d305b244c62888706a25b12b42c951298a0e12b4299814aa24f45ac2d3512594b230cc88cc5b514a9445e258869121fd44361ec83b2a20316a42d1820f232143fe34f84bf016a02c487dc2fd04bd43e62398642a1d731cc8da83cca1b709dc13e8640a1b300bc15482f701f91fae258853d0cc2052c3f58494a1ab14f436f50cd84fe0a0c2d4505d93be279c1ad89eca0b30b5412147e5a3260d4c25687e4a0a70e348d885a29fc303ec29c81009e8b273c4c685b513a93d0e0a3800499a7073c6694b5585d22d526e5c02d1b95221e09e8886958f1cd456348018e5e200273cc14722cd38de0a38ad69b570d046d546678e62199a59ec5ad167935860168d609a4700b46914e35838e0132719c4c3051a040a718c281048538be26f83cc9c5b187c2d5865e9c530b2c1534e278dee1b52712c1711761388e1ca85a89c4308ac05c80a29c3f0d040a385af234538660c481649b6f070c1ca8db695ef00ac2128af69beb051c9364c058c3a30126f4cde91be9385637b91709c231bdc2ea4df58fe6437c1af8df502b135862d78d609a4716bc6914e0d895a19ba705c25903b6059a704c4571c09381e2d48e05841e1822701c61d0d1e18fa6fdc6f70ba537e629e87229b9716b46e547b98e1e1ee26fbc45d075537d60b492549be709e412f4df1860a1caa6f6c025004208340c84de98bda17a26f3c61f22bd378e0d285d69bbf1b5436e82f9054d367e37b8d9f18e1376637b86449baf092c88d4dd182d2056a6e6c3cb01860fcc0a54869895621a26e5c41d0846052c1f984d9079531561ec81ad18a937261ca8e6296bb207c24242ab864615b419582ab16b9371e30c90449b8b10945ff4cb7996e05326dec29f18a936ee29e872895ef0da457b836c9b7308cc5b64d4f9a9e19aa68ac22b1a2936de3478acf0b52083c8ec44ef9086216c2774db3853639e25acc61d16b136b63a888aa9b5716bc8b34b598d1e190a57bcaf7084a2d645854da788f219126d2c68f0cd5368e30c90149b430a6c7d94d4b8cde19ac6a5836c9b3f1b5417c872a9b3b0a0c2bc4d9b9faa366630b8fd69b2f41c4308906e84a30c0c39e418584a20612440c7290ce503fe13280fe87031a2c44083809b27452c2df4d8d9b06341a6c5c1af033d361677e8d31835a0f64565879f0f6e34c2628cc5123a5360e1eb8aca8f171e2c40e4d7b885210840a54d77891a10a41b64d7582a235ae3cf8acb8f8e441456583489acf10548854d6395b220e26b0c4e30795357e0d78d6a9abb1bc456c8074980f05c40e78c069ab30e4c1b54d5585f607726a8c1af1a05353e3378d4b85fe1cf26a4c3911a8f121c1b54d4589ce1b7a6a1c6070b7a084410780229a8309f435445f18be20ee269fc80b2491301e60380f89a7b09746d74d2b9a5620f269bc20d0e9534d600f8b09004934c66aa8c9e90db05fc3d7886c9a5f45641af4d2ba1fa31b2693c6150c364332691c4e30799345637085c09a1741ac30d90c49a0f06bc6c24841882e2102681c299034134061ba8e7099ff3fbc0ba8fe099fb0ddc1af4cb7996e16fa67bcf7719e3186c7ce4ced8aba15a42154ce586ee2bf2671c20300e1337e0b8816f1cb1335616881bc99a3090c667c2d3013d332e12e8b82998705e40a780150eb21e7a65ec2c9048532ee140809e8f7b04dc3de4cb9881a442a2e0c1510b8232de422879c99672d9c36b4caf860619b2656c2f300e132a61c7802099470bcc17a8166992b1e840e38dd7029d322e06280c7015605940b38201033132161eb91e88b270f3463985928e73094439c8164830b06140b24c839e8a10347a14c81881a2bf263fc40d1f2531ee0a18141013931be12e816498cb080c04747eb889a0da23a1d0f70e861faa61cc3030e5130be385915b0dad30b62598024982706240124c0b86ee0d2a5f1c39109120daa5e3c5070a1e0f2a5ddc39506d52dc6119814e8cf70dd433d4b6d85362d7a5b4c29b03412d960b8837503812d860498f3e96bf06bc8928ca296bb13a40614b598dce0f325abc20503b91976308865c8f7b1cbc3de4b55827632a2443c735110d041e09d8106958f04f45634b53827a32e2400c13710012b4e2818ad290fb1ccc43e45c585be171207fc13d01fd2d0621d8c8a8ae30ad42b8467f870a19fa317c6110c5d0c5639983148ccf0b1c3334869827621a259ec3f11859158e162856290cf1cc443346778c7219da1dcc4ab07712cb62828be2832b16b463d4193832a0cbc0c94b2989562eea58ac02b18152c460d9819e8dd70bfc37548398a0a20e2416c28710592c3e25b8c8495ef00ac6094adb8a822f1a568c305185d15d625d8574877b0a241de457d8962) (ReplayFast.packedGroup 6 0x383e0fe807c9bff0db463c8535029537be09180b09bd706b40a84de381fa0b341544ddb818a02c26e5d0bb046640326e0ceb91ce208cc74a4db1889a0e5c1a94da98a760d4c22687e49af70e540114d65864e09fc8d24d338a86016422981330642023268fcfd705363ee2684c1cd0bcd0c5e18b80ef109228b218bcce3062e066c42489aa99c723ac42489d2946b16bc57b47eb946628d42c340c381861faa55cc0c315711f9606187e488e3030c238481b8186206a656c0c3228931ee061912c98d7030c87545938186164a62cc0c3225130660618cac9827030c6e54bd9818635ea237c0c308dd2f5e0618bd68dcf030c373435581860d5233cc0c30cf119fe061867e8037030c00d433b81860cea19bc0c3066d0cce0618332865b030c1964b87818646d2158c0c30561052e061814a80e3030c0384b73818a304a59fc385164b0fac1a94af587e24842579c20b10ed2bc639782eb188d2bbe63e90f1082e075464c819f0bda378a576c0290256493a575c5ab1cf12ba62068c5895cf0fc42d685d295cb069470a4ae190160ec256fc6210cdd2ad630a883e8f57118c57e46358f5605722bbcb871752011c5a64573835e1c4a2b6c6f70c8115960d6829286632b848a140c381863702195c3f106a505160a3917281870cc419580c3048631ea0a1c41706bd0506255813f84ea1d3c34440c381860d6456f813f028602bc058866508fe091460c80c306b205046d481450aee347a191c58d10910aae2d58ad6818737bc59f8b731c3a051c19f8ab50282050c1558323013e31ec31a85870aca030a191c5730ada11f40a08143013d0aae19881410656050c63d809f08f6090a061c2ab027e0504195832301860aa401680fa8acb38b42d78e1302fa37fa155c56505552ad630c8ab51c3a347c0a2c13f028602bc058824504ba11fc2498da91bde05140a1801f004205a41b787fc956b185470b86191c3a04fc0a08143015e02c4122825d08fe124c3328da90aef2c946f780070ae615dc1d18ddb06ee1ff40b481750b52383a521c3dd039a2ad251cca391376178452147b98c2e1ee2571d15115c3438488d40c38aca0cac2b68323055213940614adf8ae6159409f814324651046208819e95bb063c2d34ac1839a30fa55ec0fd054d2aee0a3918a9563073c2068c2a955b0324239809e88e311c423b814a955312dc8874aa782ca08040b348f58b564892476c18103b2058a474d2110741237e1068090915f3d8c2068f6091430a7c14d8fa4903712b4288814a8f5f0bf405a423b84c6085411d47738a521ac438c88a10de11d2e253800d0b221dcc03e4135889a0fec1fe85150ba903d684c90a909a23f1a079c34118d503b61d784f5105e209c26a40e7818a039c0768139027604dc56e80ad15d60bf446e813d154e237c00280f315be0824046874b1612158422c8ae906ce2b940998ae706b600b407a8deb075e2bb2079c13b0272039c46e88df026e2b740768005027a2a9c09a845d011a0ca41018ae103362b8c079915a826b04ec09c80e711ba237c09b8add01da001409e8aa7004a08340af8ae103362b8c6848561011903b609c813b01ce237409e8aa7026e2b7446f80510009039e07682fd115e0b4c09a827700e2206c04088e901ce2ae410491bd0f5e04ec47148e98266157408a481b8f5e03b4169813b027a46f417e813504ee01c4556881b11d922be3d780ed027604f447488f5028e2aa41668ab1157622bc5604abb95622aa41668abc95632aa4166832911d21ebc07682fd027604f455d815f15612b0e073813295771ebc69a48f58f5e03b455d88f5157623a43d780ed027604f41668abd115e22b4560c8ed00ba001255ec8e90f5e03b409d805700a2238a55dc8e90f5e03b417e813b027a2aa419482cd1aaa2ac6476808d0ac204cc07388e2955303b455488e90f5e0bf409d813523ae469403880e701de0c5c1018aad8402007a554c7af01da0cbc19382791a6a23d609191a491c703bc18bc31711c60012476caad1556066c55848e98f5e03b417e813505ae206c19781ba8f5f029c076417f82fe1ebc44248e391ce066c475431791d2066c47640ef91e623d400240ed862e043c18b80c5026e04ec47188e101da0c5c062813702762aec55f8aef027a2aa447188e1026a2bcc0cd8af1157209e455e8af5161203bc8dc4abd86de009255dc13d026e04ec0628aa90412080c5778af103362bcc18b81370276031447188e101d92ae617d8ce2956f11641fd47c9841206ea077c0ef00090c5e0628317026e04ec47188e100090c5e55c813b026a04f409b8317018a2aa4040805315e2066c57982cd195a473a11ec8990f9208f218bc13b027a04dc55d8aa9156e0b5c3ee831715792aee55c808115762afe16b81ba957704dc09d80c515dd2ae606291ba928f25144a380048aa736c40e68d64862f04f409b8c8f022a025404b8ac10a322ae455f8ac3062e456c55d43178c5a15642a983170626153c09e86b70de2224c44c88250f92206411d846d05320d146998bd9066946ee09d813d026e2aa48dd82d717ea15a408a51bb827a04dc09d8aa915de46ec579819b15e20bec8efc20303c5477616682a6a3af03a48e7d25f0145471e8e7868ca38b145c1ff51c18e5219aa8a3c45f228d206e16b8071040e206a8dec0e923770b348ad481b8412)) (q (ReplayFast.packedGroup 6 0x704817800123ea14245478101134a28940a39205119e00c40fa8ed501aa254c06280a7031e282c4be82df04ca212a902c56923ad47d6791809f0502090c16481c123ea481490681b31db73b6c775520d945e16e450e4edb835e0a6c76d52098dc63c0a775c1af1dd53c0e378829b1e0548168fa8581205e07042ec8f23013e0a0412183290ad226644d692038b6647de30489a8a3eb160481781c10bb20a74791809f0502090c16483290ad247d44cc899f1326373401988b7012200644ca8345212b425414d9054a3eb160481781c10bb23c8c14e809f0502090c164832923ea42ec50e51f58ad2373401891e9806e23148ebc0c501213eae09180fa9b9b3ce414d8f00853b03fc791809f0502090c1648329063a07048178581121e24b448d85091a2217644908e1d162a0a743c284d920190a76068829c962b3444585c4d720191e1640c8fa8853b248404f8b0b188e24743c28fff1e720a747804b0ba12a0a7482a4785924216043c280c5121615a42b3814701220e8c4588b15006a077476688538082244a3c2c5690ace157409980c516160e8a07fcf23013e0a0412182c905660ca40e0902f0ad2159c2ae84f10b0a051c000858109861b7408087850b6237348148853121e24cc48d8e1b0e621adc07186f31216227c06280a7031e024448c890d11620b7c07f48538b0a3c8c26185810502090c16481c10dba051c2b48567000215746e691a3205240bc194831d1fb2264c70d80d710a6251c35280a9014e220270dc1ad1da91e160008f23013e0a0412182c9098604040e0832923ae0a042c08243059216140e084c30dba1e147ec8a2e8f0b0a042c08243059216140e084c30dba40bc7ec899301b6386c7d587850dc63f428ebc4c30b02161436e809f028e24cc48d86b7018a063c4869047202e05bc75a4fd981ba347a70dcfdb035e3eb265dca2f145a189c5104853828e000406b80dd128e0314053818f145e28b451089fb12d209a40b888528f0b06bc7ec41c19e460b5428c81c11976090a0e0c50b0b02000428a83cb1e46146416a902f045613c431186390e021be411f809f23ae07043c280fd05ee04023c2c3212422051c0179029234640f470d88190f0a246c62380e3123a242c8f082fd06023b5e486891902ae244a3c2c2c301ba28745168a21006e128c1a2878500e5386e4cc890f133e26ac4c9834523d107062788f23205e0b5428585150a32188c31c86f90e0208fc04f91d7000216041e59211028e01c415481012052468c81e81c1188e3b5c4cc8345133d311e4938345124107062c28f230a16145490886f909e240bc16a85190c4618e4380823f013e475c2c0800107960aa4080903d028e468c814807103d208ac8fa890f1262249c48d88190e66128c15b80e30382242c05380a9123224ac337826905be194c70d8c46a3eb3b5c4cf89ab132647a625187db0f0b07043c24ed7a3ea037440cc1ad035e3b5a0e0c819230247a423581c0a3eb0b0c50e8a2d144200dc25180730f0a46048f48969040247be0e789b6a3d309cc0b8868ca3af26945468a7314a624b416184a3006e04e403987850f0e1e248c0881923b611b41a28a3f23d20aa48eb8a24a3d31ccc16e832123c225f40f982730635478600e9190a3af051c03881e923ae09cc4be820d003a083c10088cf03262a244e584450b1216dc3a651d78e66051c18d868905be192412f8a0aa37b00c40198998a377275454a85e114d5420e2c091bd037d40be168855d0b0245ac0df87c9037616c419081e9065e07fc10582430c461c042e985170a120fdc1f9902f21062a2454789cb10ce03441538ca50bbe1ca4548508385a245ac3e481bf0b6206ec19081e903fe082c19782430c461c042c085d30a2e14241fb83f3205e04e4791809f09e2000406d8867130e29ec46b89d5152a112c39a90831426055c8dd80fd239e02a454251cf8a3e12649048830a377051c2c082a7194a468a841c9d511ae0004053806501fa256c0208f46a05f15a42b3855d125a24cc48688b1122624bc887844b1676226c3b791db17f21d342f0891d0b12248c1d58431000e00fc03e4f238b02143c288902f21063c8c8dd81bea37b46d42e95083a37a16c40df9082a37b144428785811e4e17648ddc5d323730b448dac20b037545ce2909145887203b2887c6ab0d6e0aa448d502f8ad215742384f23a21e144c487850f133200cc45b90830a0e26942c085110bb200040a38f2307b20ebc817899d168a26340e68f8100b224f407e80d71f893c8e2c08001178e144428785d9210642ca5afc5850b023bec5b68b5f1e460a3436e5083a21e14444d685070a1e26640008581178e08ac2b4855d08f211c48418f1907ae3c2a841c5850b020f8c1ee8ff921022d7c371828d0dba420a887c50f0a22443c896c1b3225306bc771500d9e4e3ffe0d68fff07b24032887c5810bb243ae79381ad2021358e6b18108a17700dc7934eb9835a40a270ec9330b72248264bc7db0212264c0688b2985ee35fa1c9c4891772051c1b58393097a064c4af80a307820dac25e88e7097626ac13a839306da2ee44cf84970ade051c13b80b105fa097c3248e1d116e002406087e71106325c59489ad0c46416270ec0590115385e7428ebb04963a526c3c589028e039c64d8d8702ea344a345c2730b1a1a2a709c4b70141) (q (ReplayFast.packedGroup 6 0x40442c085850daa188c2ea8211040a083c6cf86631dae00c443388d68e7f135c14e85090232157428d873f17ce3b6c64b8e1d1d721adc496878501aa2b644a94785853a14245f38e1d1d721adc08c892d0e7e000428d810109ae01d431187850b62219a75cc119053a142426b851b0e7e2f9c76d8c97000204042ae8a2512363b7475c83f30f0b06cc3c24edd944a000406b8ad9128d325e0008101126e2a4451880dd0d6e325a76dcbe702320a74284851b1c3a1ac43578a249c3b135c39f800102320a74284851b0202325c70e8a25036606b481483f3203938760d682991fe9325e0d68fac97cf070414e8509151e000408c851b020228bc7ec89328e7f000408c829d0a12146c08081c10e7e24cc5178fd9151d1cfe39f800102320a74284851b02022c2c48d473f8e7e325c0008119053a142428d810109ae01d431186670b623874512894501ae2f9a70ec6b712a603545f34c978e7e0a74284855d192e1adc3588ad91521325e08c829d0a12146c2ae8a250d5e28c456cc3050e511cfe26b82c500ea188c2788d5c89af0a742848119038240bc4d6873f09ad212e56c8b2c8a37000428d473fa05e07044d68119121e0b1c14e8509134a161403a862309e200042c086ab194a1b5459682c905f222741538789192e03f226bc00109ae264c28dc2c921b1135e4d2890f00020a3406e86b702023f5a14ec119038240bc79185690b02484428d85d9053a212c4cc89ad121e264c39f8033116e135c2d989a909b3084430444d789ae42541ec8e1d20ee419c14f84d91f75387614d82991fb6136485e44d789ae136c70e8ed905323f141ec8fcc9db341541ec90669c3b0f8c1ee904f05323f0239fd02f0382212c4d68119121e0b1c14e89931e4626642c085d90a36484403a862309e21cfc3558d5c8e7f0b1c2788dcd1616034426c810b0f122274378829b0e7d2c2e5858f0705323b62585c29f05363b4a425c29d0b0240bc0e085d902323c8c28d9211109624cc52c8a2f006e2c2c68884d909ae2f9c14f8eea9a2306bc76e83d71dc12f9e40c8ed0961737345af84db0f09212e14e8581205e07042ec8b0b143a2f9c6888dcd10960a6c0d68ff09a232f9c14e8b0b03663b6c50e4be7853a2c2c50e8119124213c479181c100ea188c81785810bb2146c68882c50d56136c596889d0f122f9c0d9807297cf1e1406a894b17162d7c8de88c500ae066c4de4b5f85323c02585c581205e07042ec81191e46146c90885b9161613c403a8623058a16e437a889d0f123c8c0e08119205e16042ec851b053a48445af8be71b9a3ffc26c829f0f09344616285850b021b5c58a85b90dea22743c48b5f1a2224dc51880371b99344616286b117cf246c01b807296bf212c79c803712352c5650e8a5b0d62212c0d98eea909737340d6901c853b160481781c10bb20464791851b24220a7401784d910962c544908e1d20192c5642582c9053a0aa417a82f90642070479181190a3600bc07b80d100ea188c2b484f1058604243c0878d162a2d7c551895b13aa2f9c01f8041011a235a5afc5b910cd2c5652d894b137a2f9c01f8041011a2312425c2c9053a0aa417c82dd03823c8c08c851b005e03dc068902f09e226b448789b1127a0b1c29886e8853b0b242c0902f0382176479181190a3615a436884db054e0c8417a829d136226342ef91f6853b0b240e08f230232146c26d82a705ea0c8416e915b09ae1aac04f8581205e17649088569053a06cc7ff892114b228044de8139058620e48de873103d6227c4628ceb0122099400b896e853b0b240e08f230232146c26d82a706421aac03a8581205e1764311856909e23c9c70e82c300e61e2444e829d165a296214ec5b70b720a7208cc58503823c8c03a8623205e08ac278858105a6145c2868111012a0464153802f05f21b5208cc58100020f2c2ec92110b0a1b7408c8a251326287490687851ffe3c742688f38823316042ec9211023226b45af8b14823316042ec80010796484408c8b1510963ffc75c8a5282330aec4d288e7133e1adc25280ffa4161bc203ac1c1205e3c8c11584f10b0a051c000858100ea0b4c28b850d0222025412185d907960c7c130828304fe0a9c36e80ff135a2694473899f132626ac4af91a320521adc25282bb0c4e05c408c40ff8b02161436e8001079648440a38d11162a2d7c07f884b11323ffc3bc8a4f14a623e44b791a3205212940b780c096bf160400083cb14b22a3c7ff81b720512c562c08001079637347758b1514b22a3c814903d07ae2d7a58ac5b9162934469088a1d241a32ec7ff8f3481ff160400083cb056e03fc4258fff0de62c5635b8a529097160400083cb036e16e48148a5281ff0adc6e68f030dc63baa03ac1c1205e3c8c2b485850b02027c140824306520b2407f86dd0a12176403a89ad14b22c542db829d8c122a5203ad02f0b023c8c04f828104860b242c281c101fe1b74284829d065215a4425889d0f1201d48de91e90ad2475c45b484b8b0240bc0e08f23013e0a0412182c90b0a03fc36e85090bb21aac14e83290ad220e442592031331212e2b485b90b6a182452a40ff853a03fc791809f0502090c16482b30652070481784f11096344490883f7151e26945129205119e00c43a48dcd0f123bac44e920890970a7407f8f23013e0a0412182c90652) (ReplayFast.packedGroup 6 0x71444e40798886036c03a855513ee01e42b38585028e16043228eeb13d2199c10381bb17ce0c74193819110c6174c4f1882d0b3e27d44ef81df0c4e0d144d981cf2061218e03a850910c5199e03a855513d2161422180db0c8a27dc03c85670b0217544c7882d035a27d4313866697cf081c43dc2cb0375218e4f78585000216044ee86dd02023f622aac0db00ea16146d3855501b601d42b4855d0002160443180a5178e143c23887ed8fda08cc6e590911e6a06b41ec8c3290c701d42c084d70ba51fb678081ad1db230ca2aac44301b601e40a3820f0aaa1fb414291e12322064452380170b12167454e84a704de235c15f84f110c61a3443d9153021a1d2452c89ad1593173c0df486391ae08cc3158a7b0a1e29640198efc8fdb01d404e455580f2083c03a81470aaa16243f6455580f2083c03a81470aaa1fb60c88285013915563988079041e110c06d80750b3a167c3f68a450aaa218c44c889b113a1de44078ac909ae295a564c789057e04e42b484f1088220dc56483e7021620ac2668a790a0e2a32564c03311aa237c0038017120a09b40604863857e13c40008581067220e437a8a790d5608cc5e3850f0a0e0d4c52b8a8d0d6e28b45fa82cb0bb23b643ed455588860afc06d807902d215a42788555093612842548a8314f2241462c850f050a2a3452b9191000e005c46a803310c620e437a86ab0d6e08cc51687db05962fd2431c033113622743b7878900fe042c0fa80dd0ef91fb615f84f10fda1d3444e84a70956128c3c488f714760a1428791911466005c08688c2888701e403a84f1122e110c06d893310c616242ce859f12622474253874c90c701e422180db17ce141c4968075122e24cc1608863041e13c40a3819103260c7c1308287050a001c887893111ba1bcc2558ac911312f9e499820f00ea245c2b384f10b0a051c3228927105a0ce4498889904de128c3bc874d0b1206440c98285000e030446e4863841e01d448b84f1028e0c9c0c885890b3a167c498891d094e1d345f389328e9b09bc3f68629238d110e03a891700f21614000858101b624cc22185d30baa143c28482070c8a249c49681bb0c5a0b2c36e810112363f4c35b829920f1110e03a891701b624cc160892f00f213c40a380010b0202945e3850f0a0e24846e7892d08860c7419483272322064467c85890e9a218c8e686f30dea1adc119891b1db20b2c3ed474d828e1d340ef89129b9f01d448b80db126601e404e80a508f20a14283892d1b9e2fd448d86b720ee08cc8694dcf8b0a051c2c086dd0daa0be433c8071121e08040d68913039e3bca03cc07500f22f9e28880a4852b0b642e681c1841606f206dc51117cd01e603a84f1000216040e08be7178e143c28380db051a0a544fb891712ca278c4f782c7027205ac0b6816f1b9e3b5c0178bf501a203f416581170bb2263c0d68f1d02160ebc3c38d0913ce1dbc03c8ecd00b222f276bc07513ee1cc42788585028e160435586d50de60be444f8ceb0396077c4d94dcf80ea245c190832917ea1cfe15380d10e7d0a5606d8be70a0e143c2c081c109e20a540b5816d029204642ec89ad121e266439882c102723b5c17c8dcf06522fd415386ab01a21bcc44e889f0f1233ac08581cb0066263410188b69daf26944d685850b0226c436a86af005e41dc068823310cd373e17c814703be35b60e7898c852f073c4ea42958b0a16044c3890d05820a5414b87db05962fd435586d50de60be444e82a70f1203440854bf5800243623edc5810bb23c0214bc1ad0232257a06dcbe70a0e070403a85850002160436e810101b625944c3890d12d225f406e86b71f7e0a561198ed681b7141c2c085850dba143c03a816b02da036c2ec829502920a5c4c9429593ba263c0d68dcc81b705b40b5850700ea13c406d89f7122e277416387db05220a5206dc50f0a0e05ac0b6800102020a5c517891b144a28741608bf504663ee406d891a97eb04e4398856909e2000437a866710ce227c01980d719d623044a381cb17ea015c4db42978002141c08085810b0a1b7427882b5052a08cc14c829b08f23f7a14ac001020216042c286dd052a0a5c39887db125a1adc3798dcf24811f6e3988139233247348a98839053e042214bc933151e04e406e87db1ada457214ac295052e3efa775c3f724213b760a381ff03bd3b6e1ca8be89daf261c4868c970cce034414c81ad12d2257c1658eb9854e1e1619081ba8e7f01d44f189f70d560a8c2b19083131d070603a814703821cfc052809308f2409239fc147208216043c285d90e7e051c80f473f80ea0a64119811913b9070603a8585028e00042c081c10e7e1e1484182cb17ce141c36e81011f663ebc14d8e1d846627725f3c07501491e1603a84d68e7f01d40a385810e7e06b44c789ad046618b4811899f0a1e176239fc075028e160477985d909af143c052429d83421ec488a917a838301d40a380a508f2410a08cc2cb210501d62c281470b023c8c81781c100ea188c31f828302320a7428484d70e7e329436a82c905f20a9c03880d10f0a2f9c0d78e1d0baa17fc1078c971dde05c47924e1d97ce135c0d787851e4d325e4c3886712192f9e77187859e4604642c281c100ea18fc141829d0b021cfc65282c90a121b5417c8071054e135c817855d028e06cc0d68fe501a2)))) (q (q (ReplayFast.packedGroup 6 0x22b4193832f120e0fa4306c1bb11cd0fa61e78581034a052401a85b90bb23b9a19acdf71e3e1a4c34e869f0c46051c143828304fa0a241308327065e36cc19a896712ca25cc45a843f0376257c15e81f50c1a25bc01a80a30c6e261c1f485b91de63c041258f368c1b01d422a814b07560ea41a7836d12ee1b9c29f853d094a25f449d898b09e61ef21f4c5b1079e16042e983e9130d0cd619a8db31bee1a74141827d064e0cbc18f80090c1a22fa1f4c2c10a02116c37a83ab11360d0c40783e88c1b22f403a8585028e06ec45b814919fe085446082a70552348c30688c508aa34146ec83fe8c1b22dc0a383cf1c2a183446885b7203205d47f443359b663c7c349869d0d3e16140008581050e0a0c13e828904c20c9c197831f0146027423d86370756158422a845b0792174c05781bd01761dd48d28c91104a034407486dd0e4e0cd47338a0b162a3bb450189e7042a287a58ac999162a2962776c3af1dd9282e50589ef042a2892776c1471dda3aa47fcc1711cd90cd64b9898712de25f44b483af066936ce6088db29f7f002c45a4e919d1e0dd47484e17828e385a73ec1711cfa0dd473f4d019cd634047344e679f7e399a6d9cf1f0d261a7434f8287050609f41448327065e0c7c05186371fbe36ca11cc239042a3efa6d9c075029602741b48ff9022a16142c081bb1b66138436e4ff9813a0a9c07480ae9fbf0da47ef4ff592e625ac1ad897a9fd7002400788c29bef3c7c349869d0d3e0a0c13e8289065e028c23d8df706d202447efc561092a02d27edc53d0da93f667e687ff1f7d36ce1548fd913b625944ee89df001e36cc7df8e8d02e2092c75d4e8d828e0a6c7464fbf828e3efa7eccfc112ce25ac4b482150ffe3a3c74883751d291ffe3ff837b06fa41327e6ce671fd60dec7f74fc1828e3f044c989fb143205240078e671f8b39dc1258e649f83051c7e08fb3001e08544ca814919fd3f060a38db30292264410a8fbf9cf605c474a4db39b66399a7ddc961029226327d9c967001e27f27d7c0751e12052a7d6c53f09293ce64ce835b13453cd648e892b06b6248a791c8e502ae23aa78fc289050e1a7c13e8075004a007c22e814b1e1f02d4784c53f015d37ce0a38df29b5b04746d687189e071cd40fd8cf29dd714ac2988a869db318ac13786889daf06bc6154de3816e02c417992509bbf000401782f51bc5373e0a381e09b9710344df4da7981a358e3d190df222a2fd60a7821f107d2f1e064814a914301d41b5848917b1218e13d82ff04bd20b60a380b124a602da3f6c147000e002c00489df12ca1f6e2d081928ed71114280807b0de647343b54743953a29ec31589f68e7f115422b85a28dc70e94289873f1cd239ac1ba86e28e7f051c28981751fc60df4371ca450b1a2902289c981130a162c4b54507840e4642089ca6906b6291206dc7af026501e616782a880eb141c2c080750a22143c06d81130bb201e4808807508ee036c0898581000201d45e3850f00f206cc4cc83e307ba3fe2283c0791dc511e651885e3136d044e03a85110a1e046206dc581000201d45e385130a22141c03c858502021b7406d84d7144901d603a874300ea029403c851724223fec23c85810a2e01e408990830bb2404223cc50d0b02000428b83cb00f2402c2c2851700ea191423c807907ae2964527862d202511e63ed807900ea1614000858108f2145c28683cb13de04440898ddf205111e603a84790149135e4508ff505323eb223cc07900ea161400085810a0e144c23c89dd0dc6040436e829905363eb223cc0750a26245c287850713ee160423c873f0bb111e603a8513122e143c4f18079037e263c2dc80371dcd036e2c280010b02040436e902880f301d403c85b101b606bc0df898e81b701d426b8079035e036c11985b100ea16140008581037e30cc3ed89ad0b6626a43f684792422191443183e3105a4202431c0750002160478f882d8796143405244798b6230cc0008581178e20b41f184791e3d20b62d881bf0a26243c2c08001178e15a441691bd116e08441e1919d19f211e4840482d9e3e11ec78447ed80f216c40df81af1866036c3ed89ad045e08cc03a84f10cce0f5c3f685070a26269448783af00e626743c4889d165a1aac14d86af132626c417c873c8fdb161490886451e1d1f6e03a87da81b701d406d87db8a221d0e28c80a489af145c26b46e393ba245c4fb8585000216044f781010dba037435b8fbe8ccf16c40db83dd186515562688443853e289206dc07900ea00042c080db014a044c28b850d210648441e58443035e266206dc0db0a1e16040008bc700f215a42ae847908e241bc3718a59088748c483240db80f206bc283858100022f1c23185690aba1614238907320ca414436e828d0e8501e62c080790a2e146406d85d30bb2082c55f40db80f2145c2c080010a1a0f2c2c28513242201d428c86450fda01d40df898f035a3c9a03cc075014a01e422180db00ea15544fb82c70aba13c4287850713de199c39f898f035a1f6c4168789113a20e435586af17ea27e418e8728905b024c085466793de27dc2c280010b02277436e810101ba1adc7ed40798aaa110c06d858100f2143c28385d90cce1cfe2c2858105962fd436a82f90e7d199e03a85550886036c03c850713de27dc16384f113ba037435b8d62838b) (q (ReplayFast.packedGroup 6 0xd6c2424de58e6a3792707c66122fd37de2258e0e9b6736cc80381b31dbd36ce0d781ad1e291eee259814a8bb70f3c2dc83450bb60d4478641b9829246643dd81b89a0b11341924cff8652063a65bc2c905ea01c2426c1b707ba17bc65b45bf8bde474c2df884510990cb61e98195065a0caa56ac1b315aa314635b81a091bf05e462890ee912f10340e7913882bb46540ae454d88a6237a05dc27d05123c3c05d41778976113c0a540bb817605dc03a8283051215340a5844f089a0d4c03a8896974323bc48188f70b1e37025a9cfeb1a0a22b2578c1fb03e626a2505c9bf14ca177c53748e3969e085423c489f8b0200041e68a6314162d3a3ffc00111c51fb65018157137d1bd679188f0817702ec37a424d891a0db2118c2b5058228ba05dc24d05060a2405d823111de1fb400788bd08ba277a05dc289050e15242b7824d02ee01d414180bb0ffe277c44f845f08b227cc2d3835313c6163c74f834508fa27a244fc28905060a1c2a480bb11de1ffc4ef84a904fa276c21b824d04c222f43d681f921ae00fc5d047ff85120a0c1438549017609f44ed824d028e0cbc18f845d03be1eb645e89e7028e00044d9806902ae0114728473b863e077a2a4c01f08ba0092118c28904fa0a1c1268549028e08c410b860c8e1b003c7f589b908be178452046a191f6003c51b469991d6002445c423185120a1c126832f063e051c0ef827d0a9208c400085810d320dbc22e8455071a01a41e486a10f7a085c5a746a1828e002447d869711d51a660a380010b02169c1b4845f08ae3fac03483c911f623ac4568697808a22ba2a4c8f11f66002422e88be84633c8c0ab800f001226e422e88b8817709f414480bb016905ce0e789b48177158418f8173199a051c197831f0176077c4ec4173828e05dc0b98561049a0c7c0ab8ccd04fa02ec50a41738d2e39ea05dc177049a051c13e828904c20cbc18f85491b82399c34b817102e6344c73a8231028e077c0e788eb136a2bc43bc80ba8d2f3a241198e648a931cbc0bb824d028e09f41448261065e0c7c2c481df0a9226fc50188fb05ce07b40ab813b1cf63a2411887ac8a931cbc126817700ea09f414483270bc6177447589b5139e0bac22f859b0bfa22e44dc870b095227541608b52849b051c143832f063e09342a489730dea158438645498a9a0934143817704fa0a2439d856f089e11442d386a0849b0934143828904fa0c9c19786990d2e1cec2298451089a007c2a44697850e1a64141817700ea09f414480a3016a198450b80af0a7e052c22b845b06a611f2126c2870512239409d828312ca09f44b38261064e0c7c37a869d12e6227c32486970ffe117422a845b116a25bc4c081fd0e6a285c330897b093e33fc4b4821505be0ad41264cff854e0aa436880d10d5645cc4be4a17930225cc2ee898a8fff239434e89730276259c1b4896b0952002c45a845f08b226044b783530e6a1ffc10a8969054e0aa406886ab22e625f407b80ae913f0a1c14488e50dea1a744b98561028e0cbc18f870d83be1cac4b085e313151bd6144827d016a1534144827d1f5d1536144827d066b12c405a417780ea0a1c13e82890d3e05dc19a88e50a9a1bd434ec453089e22d4349c00b12d5153614481770d3e01d413e854d0296114c19a828702ee3c7c193832f08a211342a4c1bb082725bc4c088b50b02257c2eb80350b6e392a19ac3350e1a05dc78f86930d3a1a7c03a85850b020a1c141827d05120c9c197831f0a921cec2b0844f08a2113420980b5015e028c04e86370ba612540de8bd90266324407486d51f81152603a89db11de1bd4229844f08a23fac4ef854913e50cd60bb869f04fa0a2419a873b80ea1bd60a5854d8a8602ba19ac31f04fa0a1c34e86931e3e05dc19a856108a6113c22884131fd61cac5258a99142a15262c78e16882705dc226845305121bd447c43358e76262a0bbcf1f0d261a743118287050609f41448261063e0cd428e85470a9205dc209896512e614b4290898b12fa1c9c50b86cb0d5625a44c382b50de22f7c44c44138d3e01d419a851d0296153c2a685470d26188c141827d04c20c7c20989db13ce14b4293852113f227b44f78727142e1b2c35589dd13ee0b7c15d86f1092a227c1b48ceb08ba07e445e4413863e0984144827d05060a1c311869d0d263c7c19a81770d3e01d428e814b064e36cc67f852d082533fe7338a03042a287c04e82a701e203a453185251299104e34e8f1f04fa0a1c34983350d3e01d428e814b063e098414482830c4605dc6d98e670a9615240008581064e0cbc2908df708ba115467f83c903f203043bd81bb0ede01f401f8413008a435c7dd8e6c9bef0cd413e86930d3e01d428e814b05123f7a6d9c147001e002430687bd0a5a148467f845d1f66292c51f8215142e286267fc8bf11b6233c10a8a1711811ef651b845d118d183667f816f02f240820bbc54f0a9a151c28e8147000223c447788e511f614b4290890912021c9c50b86cb0d5603bc483821505be0ad473386f119fe227c0bb8cea866b0a24193832f066a1ef43064d05801a23da3dec289066a37dc45686f511f20a1c472828311de09f44788f1f0d261a7434f8585028e05243de864522c20da447b800d1f8a3f323dec28905061ef237ac289050e239414188ef0dea1ef631b80a28deb) (ReplayFast.packedGroup 6 0x1740ce8c1123263f4c30a823321a6398c0628bf51bb600940108f47022e05a4036814f0bf201220cec05d01263e9c2128fc706aa16241b7819d0ac2157c1d48ddb022e04c47a384171a5d067604983ab1f863e9c21287570fee01741aa87a31faa216c231847b08e23f4c1cc862f1cc621c40bc819c90b7484404f87fb8a2e49823fbc0930fed1d5e1b7809307563f0c2c480b9019203141d48e6308aa330c90882330ead1e8e0498fa707563f0c05a825d1f6205c407c87a3222a053c3fbc22b0466028c3abc47b1fa501760498fa7084a3f1c1aa83ab1f860cf42c4847f0eae0dbc25783610fee1fec42d913501f23ec40a3800510de125438a825d19162e74057805d026521be257847f0b1215742b0849107523f540628f09048a2e6c7e9847b21211d5e23f8093084a3f1c1d58fc306a630448c98fd308c6185411987570fca124429f8fd50c5e21bc3f9887306c22e6c1bd82451cc61d8e06280ae8eaf0fd476a90bd1fa1109604983ab1f8610943b18489091e0da41b7838b070a398c238814b2422145c3ab809e8ec70db4212c09307563f0c3b1848f08491d8e214836f070a11c490883870296145c1c5809f1cc61d5e05c80c91986052c1158517014910a61a99193089a11c2212c40501260d5421484230a863d1c7e58ddb016202dc73180b9084a3f5430c872d163e359c888876318fa13d402785eb05e21e5a212c17906aa024c5f4825d06de3ec4661821f0f490d5604983ab1f86071c5778fc706aa0d4c9088b1d06de0e14231847b1cc611c47e9848f1f4e08cc3ab8cc31faa02e45ff854301610d5604983ab1f862bbc7e38425069e0da41b5844d06a91d5e04982330c5e21c43d0814f02d237240b18fb0884b024c1d58fc315de3f1c8c99257235e0dbc1c28e63084a3f4c3ab85170296123c7d38233198602e405a80a304ee3342212c09307563f0c5778fc7235e398c8c9836f084a1d5e052809f045602e46618fa6884b024c28b8fa7084a090408a442581260eac7e18aef1f8e46bc731817923260dbc05180b9002a1d5c2124aef812607547a38aef1f9637d46364aef838e024c0ea8f4715de18647ea871518db073c7d84aef95de310a5fac0c51bb60084098808308e12bbe04983ab1f860dbc1bd8c112326398c7e980c50c2a00840418471026202bc6ed824508fe124468d8fd4828720fc3f981428cbb07545c243ab81260eac7e38c870cba16bc2d68fd71fa2186c68f8b85182e43b469591cb0bc6453c2dc86c08cbb024c1d58fc706ea2bbc202835f0fe21fec88a91350cba3ec45fa8fa68cbb024c1d58fc715de10141ba835f0ff2197464383411cf23f5430c857a95df197404983ab1f8e321c1a08aef18da1fa43f790fd21be1e847d38bf51f6239e47ea8fdd8c3220f25faccbf02e2085a577cc87079e0f24000834115de183c2c34aef8126321c1e783c91daa0f8c7e8802b1e8e0eac7e38aef21d9197604983ab1f8e321c7eb861b182e101420b8d2b1e8e0f3c01583c8884b1e6c5fa43ab8126321c1a185890cba1014211841d084a3d1c0ea8b851fae3f747d887271faa2fa42498dab0c420eac03a8b8b02ee19aa7eec093170a3f5c64383430b12051c6d5917f1faa3f4c7ee8b1f107e43cc3b188730442013c5cd811708fe48125c2c61b170919760498c8717fe3f5430c883f0e4e3ec41b6836908fe0dbc32e8fd322fe3f5c68f84ef219e43ca8bfc5af0c3e197a393c6190e4d321e0498fcb22fe3f1c64391bf1faa186483c520587560daa643c093240a3f2a393c24b19a50eae6ed80b101920eaa388c25d0e2a496405b44cb8a3a1c9c2658711190d19764398093173619741258fb0a2ff024c8bf920587b23b528dfcbe9237e2ffa901c3c1172537461228dd09fbb186430a8fdca3ef01942a6806a973b2e7412b8301015d37260b8816f23ee37247e751f782d205bc8b78e62a3eb028c04f818d23e9085e10b814e99a3334405151f585a6090a8f4c1710496313a8ebc3e3036e17028e9c1ad16d1313e627814ea38f06b48e5519f835a35d28ccc329065e090a8cac277015d45fe2068acca2f7498c0105179882a3e1a621c40d18854586249825d016a0ef4337515da226467a6acc4891ab144861e78d60a21f400c11990a4a1b3075487950d382f221e282ac7570fe60dec82a835ea17b06dc6625091a4c2027a840c3d920f32b2c2bd50778966027a82ac04500252fce1ee8bf29f6714a47d94e758a5239d2827c20f04f201c257fc5b10c111a2e3a4803115fd093e1328157049d05fe2c6817f0d1521b64368d16a09b2fe4006858f10d940c6142818e82171414163810aa05f0ba42978120a053002c13384a901814096101808ca0470e2436d918f17c614ec20e846f02960fbc1a84c778ba631dc2eb4287a242306c143917f231d408629b84e4a03b1cd43988a9696970b1c5a546838272141434188388b3f083c2cf8876a01b12841a29178a00f166c68c4fe98c6e1aa27efc329063a1ca437f86089f9b1a6c0a54fc585b602727e0c5cb0c113ece32787189f5318dc3524ed190323b440d98fa899ff0c9c67f4faf80823b660f7807c8947128c76c4f23826e10fc0218f1e9963147c6584f1f8a5e205a776c14b17b2123c1b64ad381aa14ac5694edf88aa052a23ac45908e93a2625f82890d4939d632c87189cdb))) (q (ReplayFast.packedGroup 6 0x38543068e270a1227c42d586f70baa115c0a5861f1bb2138436b82c913d52b7e59a8b490bc62c8a4f8c61f0dee18fc70a860d1c4e16ac36b85ab0baa115c25f850915be4242306ce150b561bdc2ea84570c3e18fc6ec860d0a1214dc0a584b10d22161c0a390fe8c1b38542d586f70baa115c141861f18e20b2417c80710bfe18346cf869113e118362af860c95bf1384078814b097e027a50dc14b09c227aa4ffc07118320bdc05949f1829601d42c349eb8c160c8415349e58b561bdc30f89e509c214dc36b82c922b52796141855f1c4e31c417f871b1832499412f85ff0306169a3a7c1f7088e17ea1dcc3b909561d3a12ccbe90926097438a8c6f016e1684180867084a70964129807093c33b040d98f5893770fc419584b52421269e20a92170dc926861f883d3167a266a364c66316551b1e36486c6933748441a9844f08e1200e44483dd00de4574401441984020bec20c467197fe124c56f873d0ce125fe60690e1192525e658090e1223d1be637b86f907fd25c620b8c0d03ae1e9c63e85e892db0e2458e485f8dee0d4c70a8af30ba5207635e85ea8eff0754649885f232d1c0e88990fd007a0d340828c448e0306dc88346a3914e208c242467784da11ac3bf881c8c730b1416082bb179517362af85671805142e224882e888b059c0c8427d84fa111427e84ff1665111613e8b2f0a0a32d213ec4fb0a02140c59b40a183722aa413e82cf01420cf40dc8511088a142c05182890922029401780e9016e096c154450b8cee142a28cc13d106d142e050833d13351116050833d0296146428881b9014909f60508341067a265c0dc85cd067e000c31c83a1088a14444b689a104fa052c28585190e021be40808b0d233a40f40b1821113e225fc4d3802302921a8a13ec639088a028419f833d074209f4011821122b109f631c89a10c4602841a0833d132e14444b6844504fa0cfc84289710e0634024b8c51d067a3a7419e833f02f20dec4bc89711ba637541f349a181420cf431c899b8a2206e41de80a28a2318dc288847c932f14546c4496d8c72111413e80a1067e0cf41d081b90b9a25b44cb860b040a08440b180231055173610585cd2339265e4b68997029227ac1a289e4932f26841a2899a92db25e41a289708e070cf419f837b06fa3fda306c71b226a1a9a13ec0a1067e0cf431c83a10372278450d827d13fe0854222833f067a0e844f089ff12da05943068703233a17344cb81491fd91c0e4b68205042226ec01181571cf509f6050833f067a18e41d08a1b04fa49943548703041608144cb819b13751c0e13e87028c7306e455440a1814206e616a86388143028405d80750b0a2aa43538fe90296028c0528bfb037214fc0538672837302ec55486a71fd206e43544d898b960fe2689c14714762be44cf470384b61c0a192c13707cd06e603a814b014a2fec16d851d028e2abc14a80010c16181419081e9040a08442d885cb0dee4844154914b02060c94299836d11d230f40dc898b12e6178c4b04c3d93f2279c2f189b28373008c1b68585028e16041358c3b105626545258a3b11861fac4dc872f05de06e261dcfbb029226c42f1899c97f70b6c03a80010e3614dc2a287210552040c08a4af9829220aa559c0b9015d2abe1078190955724f45e188b68e074674381807090571a8c680837d06ee4012407c1ed001248fa351ce691ffa05d47f1465f9c763924720817106ea38f432f8e428c6304f409d8aaf15562acc0a48d951a260dec1b58d888b8712842548af8888b083c3054289897e0a2435343e7888213ec80641b9827a13ec22280350b860f9c24c8c3d057a06e21f3c035088a04f441988370ede203c645807b07ce2fec01f8045075a079c61d45c389f61284419880f1055028635180a10c42182c194832f0c621aa42b385c30e1519de37b860481431a8c33b913f0c3a0ef4050832705b6384c35440a1877a19dc38385110a3202822e1c5c30b0d3b8678e81af1dc11a8e89a86a30c6318c489fc5870b86181289ac32f0c15171e28a85c70e112dfe3678b7e8c730a0c31c824290970bc438c42239096042a10cc21904460a4a869c3c909ba05da867c53d1c4d42f622b814aa04b20143f991a09e130fac0a54dd98c3e3762627c171189d39e629a853900d5389e30f85ab1c4d1a2e0fa868a8ad712942b54e0d863e0c9c1544de1889e11740334dc98922052a5dfc57b082e2efa58ec36b06d236c458e4d2f8972052a0cec19d1891216e229885a9a5732dc18080fa9a37103c6f04cdb88b2175a661ccdb0dc920462b7881090e3062443847b5822e1ed22b8c2b5042a15c43ea82a0991707cc15e831a90eb13fc01882c310e9321e06b810898db07d4282868a98330b2460c44698e6210e42344c658d96462219cc535089a052a11ec62d047a0ce258ec53b0fc9143e5dd9229163a070c256850f0a7636c40a54bf58d1e18745ac85110c812e6e19f858695df12dc7064367891e108c1b3487182c60cf41ce8cf9004611647a18053204921be207835e8d3f187c34f847323f10796649841703c9216e02d8c648fef09dc12f87a3863a090a3abc20d011118be30c8615219517e610b80f9043e44fa10bc171107e20f486f9115042e056a212c0bb04aa19ba1d5c3d91b010d561b5819d891e10a41b4405d86aa024c1d58fc31f4e) (q (ReplayFast.packedGroup 6 0x18362268339170e389a18cc61f0dee18fc059869b0b5613c418c85870aef1bdc2d585d300ea169c22a86e7219e052a18cc0b30b1213c430f86f70b5616c431186ab0b0e25cc4bd898712ee260421e852709b61bb418c889b23b617ea152c5ab0c3e1b0a061c2f304bd006e17a801a81671bdc6ec861f0c7e0a0c06186a7051236742af82a51be21cac17f80b28a2f0c14035440985da3c8a152c61f1bb21bdc31f8283000616ac2e980c31b3a1a9c36b913d054a0a24168851713fd0a9671384e318222322127c0f10fb9030e37b85ab0ba6376400182d10c3e18fc141869111b2030c038871d0dae389c152850909ce376430f86f70c7e0a0c00184f10b5638dc2e9869111b2030c0c882d100e21c7436b82a50fba389c284833905ee32dc60c82dd0c9216c431186ab0a3a14cc2bb87cf122a183424c8adf027213fc127840916f630d467d80470e6a10f478f44098e5e1c6445388a910461e5441b8485081210f40908b74849f317466b8c1d0e321f44127460d89321bb444991750f1a1f3440f8719124a247c09b81210c1a12141278409183d247e3988b1316ee247c5b149258e62317c593891f18d12456168828300e20b7431189150dda224c8ba878d0e3233245b58c29008e048248acc2719d2178c66348bb83fa22ea3e7c2d1050601c416e891504ca249438c8b391846338466e82c7049e1f3c09c8de4924b229445391cd0f9e093c5908839184124566308bfd0bc6315a2bbc915124a1c6445288a9239a1e543768b91169a15dc8178ba8924b2ecc5e08bab177a2c5c24c8731123f10f43414915975a2e042f18ba291b30fb41f9814b09ba1c6c71340c380060c8430f86f70c7e1a442d585d301860fdc1fa814b0e361b5c71384e11c51221e72884171cfd030e00181ff0c3e1bdc31f86910b56174c2788dd90b62188c06186dd0dae329429b83390cc2198c273858701a202d404a878510ce46ea3c2c92f1226178449144db89321832061c00303fe0c8430f86f70c7e16ac2e984f11bb20b442d8862309b61e1408b858700ea0a9c1fd80d1089a11544438665018602bc04a88d8910f29fc4e385e114c11e1626d86f70b56174c001832109e23764168861f0dee18fc2d585b10c46161c03a82a707f6034422a878510ce221c330895101d224aa443c0d10dee16c43118e27143603c4443478580ea1bdc542895b0186286a26dc00303fe187c37b863f0d2216ac2e984f10b62188c355878509b61c6c331858700ea052c22687b5237603444338915093213f490586ec922b253c0748926922313cc8e744db8006187c37b863f01a207fc34884f10b56174c2d886231c4e136c07883390b0e2366469886714d62a8c2f189d491a724dc48985e31245221e4ad886712151bb627e86ec8c1b1cc427e860c8f0b000c28bc3211c5113c6001861f0dee0d0427885170f0a221a464c5670ade0fea443c5ab0dba1b5c29b84e70ad214242e9882f8416182a3c2cdd9000613c41688eb88e3f14c41f3460d905e473437645179bb2000c16891b50a2d142e09e849b0a15145e37b85ab0ba6187c31f869b1c060cf41a080031bb2145c30685a7073e0fec361c55d0a12367a306c00322d6376228bc5ab0ba6449c19e833f08aa0e8a278c33d0682376400182d10c3e1bdc31f82830b5618342e9871f0d86145c8b584f10f0a380c1fd855d0e55145e181801a89e3187c37b863f1bb20a0c00182d10b5618342e9871f0d860cfc5798623067e40741a0924711b20cfc19e83a10b621aac51c84f114be25d453384fd17f245f437644f188760cf41a085b10d561e1427883fb1392145c24d85270d062452278c33d068216c435583fb09e21574376872b0bc2224c3248663141e260c3e682e7049d1b0e19e83410d86389a38fc6f70b56187c31f8dd90506000c168860d0ba603442d88623089a1c7c36b8e27054a03c400d88d910ce24e448a85e312491c7e2d585d308aa1164226856f086e15a480e82d1050616c4061871f0562006c03885a7004607a4353866311b228e44438a05138225d44648a67117709940ab904c910f221c36888d30bc227244e289cd122222ea469ca7711a62a04545891189fa04f48e7488782c6221c4c185e112c5221e19e833f1056326c48889c9138a22ec4e8849b0a4e13f42c78886922317845158a0f14ee2a0415d82e104ca13f46758b4091b32a5c53685e113ad1c7e141871d224e1a9a306c5ab0dee187c105833b00e21b7436b871f0e3a136c07f856f0bfa1a9a07fcfcd0c15000e30f86f70c7e16ac70a85d508ae18341a089e51436151418280030dba32940a5869116cd000e4f28e150c1a0d0450d83050a8a16ac37b85d515b6187c31f8457067e0cf40018dd9050616c431186ab059201c42ff820f040a08441d08df100d21a44099814b01a203a427888d91252244449a891f09420b1407f48d990ce292453689af1312236421f8b1d801a1a2a50dc5ab0dee187c36b8e270a1214e407b84e693cb187c37b863f1c2a16ac2ea84570c1a0cfc5798dd908ae16ac37b861f016e02c425f89e50dae389c1648c190a1217fc50d49e585060bfc331900713ca1caa579c4b113d6389c3308b4693d71424299814a874312ec1d0460d9c2a16ac37b85d508ae187c31f8dd90c1a389c28489eb0d36166c0a589e50a7227c629980b693d7) (ReplayFast.packedGroup 6 0x824449811b13f2276454c89b10f2a09ac176873519151a5622980a104221a54038814b05e614d463a454b9dd6057c8c485850ce6192403a80010b021aac1ac836b02ee14d436f82f3054e034407e80b111262a1c4ec82ed023a1e444118485093210f604b8a7c87d3462411e815f07d205a47758137037202ec32480750002160435581e70a960f2c21e86cf21a615bc22985a700463fa4374872f05e2212c45491750f2a07ec5e185df11a11ba61a98a5b149629f42a8c3450aed152e775813702be462411e81b90b0a19cc32485810d560edc36f82f3054e034444989f913b22a6413582ed0e6a04743ca8c8b136214b62e881be87d301d422880a10d1e166c385836b0b9610f20afd189047a06e405d85850ce6192400085810d56057c36f82cf05e60a9c068852d00d60fa461e81371dd6224c53789d905da011c08e87950a96262c135891f052a26c461d8d571915152e17985508a5b051c0008ab900ce07821f4c94d12ba178c49f415f8b0a19cc12d815e83f726cc4b086e903f607cc4e782951319057e11e86cf231206e405d85850ce619240a386ab07d214b409b8eeb02be152c39782f1109622a48ba8795024200fc0f088d3187a0b6c03881e90dd2178c50f914912e51ba64db914912c1152e51889f9126e262c17182b505b609ac2a58295195a1a8e4d88575833627622a5ca6f026e051c54c8f030f1a048401f804703c227620afc52d047a462405d85850ce61aac0af893705b6152c038415f9dd61614339864905e2212c4548795024200fc0af88d305b61546827891e8a5b462411e81b901761614339864900021aac4a3895112ba242c4a6894105ca14a416d871900e245d4296893b0a97413c100891e8a5b07a439782e5229204f42ee88b30422255a270c1470fb50fa68c480b1047a1b3c0dc864900021aac082813907d21384397854b0a5214b42ba894705ca1c648ba8551014915d632481470d560bc442580d51152287c3ca85e3024226dc01f81e08aa312fc05d86371fd202642ba859b128224ec4ab81fb229114b635586490a9614a41f4836d0002224c4a382b905ca1c6445291531bb6042428184ff1296343c4a744e1847a1b3c543895d146214ac17182b901aa13842a886e889c31b3c51880d505c62a1c295811d0f22208c324848287d30fa4543895d146229bc525852b05c603541ad849b023a1214411879087d314b42a583e9143213844a4454b92a2288c270c0d511250fa6000849b07d2251c4a682e506b61a8c38c43e98936224c42580d5114e287c4118e6c847b46242c286730c9201d42c086ab0dae1b5417980b1097e0fa419c836d047a151c270852d122a152c5238a8512b629ac24d835b0d46212a48ac90b125614b479a891d1096126c351454781e24772296c5470a59152e11e80750b02161436a91890ce61b5c17980b1097e0fa419c836d0c921aac28284e112ea14b62a585290a5a245451e4975a31216042c286d70daa19cc17980bb016212fc1f4807506720db42708505058e04e411e872f0c921aac49c889305e2212c45288a9239a1e5459686f30242188c35480d1054e38a4194803f0b62051c6aa91e51e8a169c2f18041031e005c463493992a2253444c894889c302ec2c28455066e138426e82a71c520b2449c86a907420d3c322493988aa16042cd85d518b508f603a85810b0a1b548c4867301761b5c17980b1097e0fa419c836d0c922a1c4ae8aa314de14ac09b873112720a9c714832905660b2416689b113f224dc2828899149611548f0898b04d605244ba823d14fa0d3c23e8da5074125d62d885b51532166c91b489989360d6c21d889892731cc403a833914de13840788337029624dc52584370a0a126c1ad889996ba1f821f4c5850ce6160436b82f30daa1924355811907d20ca415380d101e224d444c8893136224dc2b18aa2926b252c52d88939dd60bc46d643e98b02462405d85850dae1b5433982f30232176405884bf00ea051c1578c1903be224c48f8535029605dc63c845306a60fa434787d0925316dc2dc8a9487d30d4c0a381910046249446c85df14b60fa44fc48d991b226f2492c147130229044d48af913e5247e50583bf877e178c2f08a98922b29844a68a6f093620021f4c98b13622a8c1f488da91b325844d9898d11720fa44ea4899927a256c2b1890a912701d40008581067618248ec856110eb0f2427347d188fa02923e7c4a1093629c23e6c5010a0624ca3b8d11d197d1bb652c899918da2482361c8d10b16235234dc7350e662a4a306d2110aee311c2818441068a267c58e88ca8aef051c415857702f205bc8164577828e006c74f44f192d625bc4bb893b116a25ec4c2890d12be1104295873310e910f60008581086630940f34319a22e052a152c30305ea1b5a00dce7d1a01000e001801b23723762141c53905ee03dc09940b385ce0bac618401b8c3e16ac27885870dee16ac2e9861f0c7e02cc34d8e03054a18346ec800322d60c642c482d1050616c431185770b4e11540a5851d09b6006c3e4843d2375136e36e85370dad10f635586c31136476c21e88c71a2e299221ec6ab0d86226c8ed88990ef21bb426d81fb0879136e4978a7f11a229d409c843f09b51bb63ee8095067607a421e890314fe09c43b8443d887a17ea361cb3b0dda2d2c539824f124d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10f43ef8ceb0ede2214374874f14fe1a8c36c875b1bc228f23a7d15910ee233451e800d1f5d1ba62d4845b0b4916f64e385bd0dd225ec3a7875b0c0616923adc1d50e97051c3a5817502f23d323a7c001010a01923a5c1471eae05bc7b346e98652271c4a8814700021604827820d040e064c53f88cd00ca268c39f804114a2175c2db80351d9916f619489c718f209144a88147000216f40b4904f041a064c46680650b4601041b78e510ffa39522dec9c718f225440a3800112f61a8c30186010b7a114422b8a3d14c201ac1a9801b008e3962351c97b1506051c53f85a50b1a194e0e78e84894f10dc12281470002071c0f0841903be080c102803f1bc2019c4bd81e9119a29fc51e840504e61d2c253800d19b205fa172c1d505c9152e0a381df010e051c00081e10402378401145198b0a0b4c8f88242887b051c0f681df138d0ae600082c9012a2af2039c073087907ee4ec864f13a50436518864f145901ce28c82b900e63bac0868585028e160441680b7016209ec061825f0dae0b7418e83210ca61bdc0de854b051215d435181b903f62772351c575045607ec4db84790bbe287c8ec8a2883f71cbc2c48137053204743c9878d0ede476c35181fb131a46448f080170b3a001c4dc88b9139e1d3c0fa8449036601fa351c19b0bc6177c4ce91d9135115d63518a308a97152c374864f0aea28c2374ca2d0336274a329c147021a02dc058827b04be0c8416e80c3105a146415c80731dd604dc74487f70d9e376c0c786e90e5e193c51689d3130a0a6432946e9826e28c44ec8a9f13160a64399865383da1d6c8a44519857204340a3843d105a02dc058827b0186097c18e83210a32376c32946cf93f2193c4fa4653828e407c7f6818f1d26194c0b7898a8ca7193c0e789d28a9726c432789aa8a3316042c286d7028e3a2437b906d037a3fb480f81af1ad913fe3278653142911b654f86591421057e1b584bb02bd10f6543810d0b0a160441680b70162271c13d80c30dae288c0cd89a3052a177c53f43df819202c2172c147039e3d7215cc0b7021a0ae40a3902700e61aac41680b104f6030c17280df23dd0b960a380b104f6097c16e80c31dd600047de8893023a03ec518878f012a1f544fc82b505410ae6086811b00e60434355800101263f5444980fb146202c410d809513f108f604b80fc82bf01d46ff407380e6253c4ae89510a5204342c285810d5620b405b80b1127e09ec25c82ef01861b5c7d489590c9e12747d98b6f114d01ce08685850b02057c039811b0dbd057e08685850b02046c36b40c3828e030a08dc1471bc501ce4a8849912ba1cbc29480010d561b3c4a382e5023625643278fb3114a229c454915322ee4604251894101620b5403a8281012a090c48586230dee04e415c84ff106e01cc236843707be0d0c201894a8237257400086cf128e254408681470176046c32c894304be20b4058831d064224fc74486f7037a066c49e411b8d5625744a8852900021b3c4a382e50e3222a424c872f021a20b4058893f097e14642f1894c821b161400086ab0c9219cc8c4823d02be046c4a8895d0a521cbc086894f093210f4367894705ca1c6445486e90a3314d403a83390296252c21b845309f61464459443d8932257429485850b021aac36f8953059e0bcc15384f301a2134c5b78828821b046c4ae89510a52057c11e91890b0a19cc32480010b02043436f82cf05e60a9c07e80970161043625b872f0372250403a80010d561b3c29a8339128e052c4a582e5056a1144229871912ae22cc45288ab03fa04f48a98ceb021a09b4485809711c1046e0af823d231202ec2c286730c9201d4355811b016212fc3ed854b087a14d40bb814b08a20fa44008a7d09ce03444494801816212fc05d8fe90b4e376c1009190887b19242c28673231202ec11e815f02360bec05884bf0fb6152c00085810d561b7c16782a701a203f4449843c8fb70bec03a85850b021aac21b814b0a6a1b7c16782a7157232b406888931532112c46d454b8b0a19cc8c480bb02360bec09b823d0c921604355854b0dbe0b3c1538cad01a2224c5438a911532126427987351961152e8c4811b016212fc775813702be08f432480750d561b3c29a8339029611441f484e701a2224c49a8a8714622a6427d849905c61cd43a943e9828e107c0f0411b82be462411e858500ea051c2c0811b0df60b3c36f80b10a6a12fc1de8177029611442d380c519fd046e775815f047a462405d85850ce6192400086ab02360fa436782f3054e01c406880fd0162152c4498a9113b2262c176820d023a01943c781e7104e0eb426a84f308790fa608d9189047a057c03a85850002160436f853502ee0dac374814b06721144229835300ca079c27185111712057c2c085850dbe14d403a814b08a210dc19c918902ee08f405d86730c921aac12d8071040e452c1f48a8714622a644d88a5b14fa24dc24c873515a50fa644983e91442035449343e987d2200434ac4990f9e28f21f4c4ff09f6248208dd189047a057c0dc80bb0b0a19cc324807500021604355854b07d200fc03284530d2a369434880a10296046c29a86de8d2b057c000854b231208f41f4806508a600fc0dc80bb0b0a19cc32480750d561c2c34a811b18ea14d40a586e9897e02c208dceeb026e0bcc153807101a2) (ReplayFast.packedGroup 6 0x404365827d0c9a00343e786ed1002268c4ce89ad087a243a400c45b08a231e421b8db30d163cd2326c5850b0226543f5891d0ac6291a301c00108be1144034845708b60d4c2c083c918f216141058601041e180c30682310fbe06dc4ca87eb146e19344dc41b78b0a051c2c0800d0aee20ac73e865f1d4a3adc7428ea9036e0f8c55847fd828e164441581af1d6d1f7e4bd895f12e6156c4b547db88be116c01084570b0201c48c886e90c0e1bfc2ec82d105ae02723eac147040a077a3e9c0730ac237c23e2c0c7016a1e0613b80a28d2f051c34b475380e601d42c285810e1636cc79a811519221d4607486dc8d2f0a14344c02103251a0e4d485b31359193601a80451a223b322acc58100020f243268995135626744c68f39008a3e347c585591f0919361a9858100020f242c28db30c9a1fac1ad8a4c8c9b00d46888f268c1b233445b88c71186156e1ad8db28ab319340be4557917e22f4460823b856a08ea278ca0114aa287427889e28aa708ec150c919038a284a11dc2df047608543e287d30541152e2ab855908d113de5018a65143e279c278c73508d30b7c2b8443d8a4e11a2204c0c503250f7e1248caa8703048c03941c5965a14140e243258402077a189c313127e01144594313808e010c45c430b95662392160c0bb028e0b02184c45f0176051c1188a9b155d0b062ce8aae8573051c0008581128624fc0ab82b908ba113c22a88b3129a0f2434b42b992ae051c4a485a70b1e07547b3423188be116c011410586b60e0203bc00100ca114c03540738faa10f463c843707be01cc2c281470b021aac05b80b105fe09ec12f8663020a0c2436e823105721cc41608953151a27bc09b852b093a10d41378629110601dc41b892d09fa025c53942c1886e051c000851f09ee0c2c189849d09320cdc1608de108ba1e040f088d50f1a2f0c4e94313826e13dc3988cb0858313dc53c89f50582025c6438930861725644a0849d058210d43149108861316040008c7305fe10dc03a8585028e1aac3668103064a0c24228844f08a6079c34d83530b460cdc01f806508323b740ef854b0bae0ca4385914b0c460c4c28f84090616252c4a488b3127a24ec263c0350947003432f440989f213d4490430b826e20c440b918106160b8c3448a2c8627254c5128a53134a2b4c4964309864a0004081858118e610dc2de806b0612117c22d82950626254c5318a3f119e294c4d2835b008600d47634313800201ac3fe831312b2252c4a4894d11661ccc27a813d11310c4e19b83130e6628b408980e31ae50c263fe80010b0231cc21b8309093a0f9e4e9837994d2178454943098d3600040818309000201ac189894d12ae178449f4313826e0c4c50f8a4d01c60b8c27a8752862704dc18989b7137a038c07643258b0200046398437089a115422b84590e7e16f41928337893a126c52243258d36000403587fd02060cdc5468959064a29a219bc00100d61ff40818309066e25244a68957116624fc2c5835b008a3e2219bc325143e231c4df8a65146e038c020858b1e910c9618989b71172038c0218c82862704dc1768047102e320c2638f908613298c54485e1139508c621b8a8f153a1ccc24e8231089a115c2de91ba8463256c09b8a5909ea32c2082c073016e051c17f80b104f6097c33187d5087a158421b83df00ea00042c086ab0d961b443ed8801061208c408280fb09ce0f241f48451089e114c3a781bf0d360c4c4ad8a2f14b22b4c4d64313820a09f4189852b129e252c4a488b3127a00cc2ed43138272156c34187511e8a2aac2dc9118861320042b78561086e0cdc226845708b216f43fe869b23760c244a788b309fa04f449c4309826e0c941848a7506262992192ca3b137228dc46184fd08110c2609b8309138626fc189c4fd11310c2609b82ed0bc2297446384fd0082205a118c801016e02c413d84370462256c53d8933153a296409b852b09f61464399883113ee46042514231900202dc058827b0fbe08c429587fd12b2242c4a58451089e14644ab8949128216cc2c5874c84631f7c39880b7016209ec63c8561086e01d40a380010b020c2406884e707920fa4228844f08a61d3c20f85a30626376c0c982311296295c4de8a55143a278c09b82ed04de07c41bc42318fbe1cc40a3832504620f9c2d986f3037e227446c8553106d0c9639889f513d225044ef862706490f9e39889571526290453a81370c520f9a189c5850c7e02dc058827b028e14648cc91651bb6248448e90310c1a13c2184c5850c7e00042c083090a32459407d85d91da2243a184c7df061204dc1898959129e250421a86272211200624e849914f11ff6295852712990c2639887df0ab620c441b8751230222741848959086a2502184c11d06120b8c65d86f08fbf13f42808a4e8fb7158403a80010fb6139c04b80fa8fb715bc2b080750b0a00042c080990c8211f41f5899b07911f5603981470c9202dc43180b08e9f160422684510ba51c6e10181dc887b10f405b46a386ee25aa2dec1470002077c0f0820300cd129e0a38dec887b458c03982ff00ea051c12f80b10e362f1a1efc07300ea051c05b80b105fe09ec12f871b087a0f7c0a5443d80e602dc058827b1bb6254417f814704be19243318a83094e271c17684370e6604dc00085bd00e2063c159897b04e6)) (q (ReplayFast.packedGroup 6 0x78405a889f010e08343c388290b8a10dc2a78589081113de463813d09ed17160f38a65141a28a44f98215169d153e39a85fb10c2476c412854f0b8a27a22a7c4f30d2a1d442a784d28ea313dc29088328b8b232c5108a07027a1712043c0bb060a0b6c03881b918f215bc21b85810426117422c80870b4e175c1a98757012e1aa449287510c461cd43e68d1313d11f360a389111936363a3c4c07304fa048c3b54787817615bc03a86371fd214443858db1072e0fd4230476b85b6452a2a8d211118a230c2a888ca8ea348445288a3d0aa229c2341c37702de40da13ec58500e60c142c0827d098e2e2c34191dd0db91a0e2b0807500021604341845908a621d2341c56100ea051c00081150652077c273841f00d118e603a8147000211342b1c06903be0ca408a44c78b0a16040758750852f42ac1bb8eb684fb16143e9866f047201cc13e8297037e1aac03987d304721614337827d0c720a5c0b48563089e114c2d384c7094646f433cc7491189128e0b480230b4e0d4c2c285810b6616e460084a3118916e649486828b67051c7798ee702de392a263c16900460d4c2c285811162243c49084c71239158e35580730fa608e42c2866f04fa18e4000829718f216041e4867908ba1f6c2b188b1121e248c4998db3006a0b14770840f102d158e2c0800107921f6c3a487cd0b0200041e487db0e921aac2d985630b72024c78045b38b0200041e487db0d5622dc4d4899d008a16cc3688f1d075e26923a4d1bd006e22da33cc27d02d245bc35580730b0a1f4c33780bb047209f431c8c79052e10f42a9856f02d2169c35486230cf21bc62828623058e1bc444d91db02d2169c1a98461060a31e40e280d11716021402b8071048224943a4899d0bc226323a4c0370b6a2fe451946798a0a0b1c6ae4639852e05a405d8c790ade113422a84590b4e1aa431181bf0c1a154c21e87310a0a2cb444e91cd0f121d24150c9a30c72267214bc16901760c142b780010b0216c43a785d30baa115422c8edd0b4e01a435487851716188c0688867152a235c5238a131176275213ec5850fa619bc05d823900e60c142b785810d560a8414b85d30baa1154714867901a209f214bc58100020a843688c730b0a1f4c33780bb04721924039830518f21aac14b844d08aa116418480691716034419d81e9021731e421b81bf0aa6183409c843d0e62141408589a3133a26542938898821736cc018810b1dc110f60df843d14d5042e018810b0f0e1e243b7889d00f620e420785b514c90a5e05d81bf0eae0a5c4628a5514b2248461985b5237a3c9a14bc0bb00021d5c2c08c7318f21f3c41881e7007e018c14b890f126607d44948035058a1daa14bd1bd052e26a44d681fd0b660b1c3b54297828e07d449482c31de61dac14b4831817600043ab858118e611844148973121a257c4be83af237a3b82414c4e1003a02d23abcc7908ba114c37687df016a005c3ab47cf91a2235c45888b70b6642ea150c5850fa619bc11c8073060a31e403a81470002160435586dd05421174227845521a6174c3ed8045116a0c9440040458b02174c0df8045121e248c6d980350ea501162c085d3037e46f402287cd935a1f3c53540458b02174c0df81470f9a00fc0f08b8b01a2158c4ce804513191f6e2c085d3037e23145268921186646f43e7cdb30ea7103477042a18b0a160436e823918f201cc35582a1089a114c3a78753007e018c3ed87cf143a26f40cd8c328f9f06fc40087cf121e2c644998035102d1f3e0df91bd0f9a26b4517892916be3b423e6c1bf237a1f3416388171352264c3e785b316bd205e0fa89290ed520060df88b91182066c45b47db80e60a8463c85850b021b7409187528f9f26a448791bd0d591eb645b800b11cd1d4e5c584e303cd0a862c287d30cde02ec11c86490542116405a8753130225ec4b7897312d6243439a85270f9a04e444c4753828e083400b818e8ddb31e40428083232206fc3ef42a198f201cc1828239061200040348b8b01a201cc63c830504720c2405a80c5054118e64ca85270a15154e4878f351b650c260a3858103be3b7410085d50fbd0a862c287d30cde02ec11c8073060a31e42b78437028e160435582a100e207a413e8193040e1a3c2ea91990c1a04f427b843d0c720c243a9890e887b2a144d6855b148d0c2628281090f0e1e243b7889d0de63d1402285e100f600c44d4427d8176169c48689870d520b1c13e42a181760ca415991910b4e24344c386a904fb188c0e242398fa601cc18285850002114422b845f08b61f540348b8b01a2180c212807106760a8433782c1021e0404365823912f622d44b7897312d624344c3849b027a1f3421e4239800201cc22f8451060a1f4c3ea80691716180c212833b00e21614150866f0612043c08086cb0986115c15980d108b60d4c2c083c90d5609f416881bf0bfa08e2150c3050cc6029c3ed4239884a31e42b785850cde1aa431182a10aae08e450c855313bd08e60fc813d0b0a051c2c0800d0aee20ac73e865f1a4a3aa43d6823918a910962c2842484fb01cc18287d50c06115c22d83530ade01d42c0827d1c2a176423e86ff0f8a01c213ec4570002117c0b487d300e60c143ea860308a201a45c580d108b60d4c63c856f086e01d435586070c1a1ba409e80bb0d1e01c419d847d021e) (q (ReplayFast.packedGroup 6 0x1524043844f01ba16942c2866b028e09cc54c8a7f11a2240c3278009066e39dc0b88e8a84e701142a48087089e03741b785a50b1a09cc19b89090bba23ea19bc0091d5909ce46d85dd0f79037654f8a930bba29a2043c549008a021c06e823982fe2a4c2c78a4482ff16342c88a4081bb01142a4808716a6169475640878b4a1614335898b130a22d44bd88e50a2625ac327800b1d7501160398075028e000418287d30c9208e40438663008a03745c580a7084a09cc0bf8405066e158a1dcc275077117ee0a38b530832103473f8ea502e239aa20cc1471d523fe47404337880a15242d28c790b02117422c808500ae2afc2eb86ed01da1c3420285fb1ccd09ce0a3841904e6117410691fc84e7051c0008069089e168c344417f82fe00fc63c8437000216942a483370ca601a41398985116a260434e81fd15f5194e0318694866f021455f855a84e700fc21b8147000201a42278feb04e6230c45c86c30ca509ce13881f900fa2bec3b68a830ef20cdc060417f828e23fc482890311f61274227845300c6168c01088ad11d6064c0fe88e516a609cc0e7817e81bb01cc09180dc8de31134371c69d0825156e2d2858100da117422c84530f7a0d4c2eb8a6912e62674204c00f0ff903b647f88f70ab6239a06ec04500e6131c16d8581000203ac63980d104721f4c04386630d3619241828c79086e051c35581e1014e079c212807101ba082429682070d2a19e407688ff120a22b448088f9093a1022076c69b02761b8c5418a57151a127c29380ec8dc709c425583b9017e16343bd88d1139e1dbc407469594d223ec532897304e616341dc4679930a22d4472896f12fa12ac20440dd808a01cc26382db060a1f4c2128071010e029c07480eb01a2198c11c86490ade01d42c086ab0cf2175c63883f501b919e62c0800118e631e40f3814703c21a6c03a870b0c460ff40e283170b121524109845d06a6144c3718d8702e205e413e888711f50ff622a8c1107f90c5e0a381c50b12064c00380e704fa23fc48288fb12020c5c47c427d90d22a0c534827d14ad0c5e24e917284fb2a3424f917284ab28b442488f2838b000418b40458fa6021c3318245047231e403981470002160435581c5008a1cfc37485a3073e09e420c844f072e141c1e480690bae2e2c08587db061216e4288828d087a0cc4779410b80020952022c1c5047201cc18280010b0209f40228edd037e0fd42e983530d961b34227810100d22e2a022c27d038a021c11c87d300e631e40a38045089a11541f583f5014e00840c987df15e22d4c733810b0bf7024c7688e611e722652085c7d3038a08e432480010d56034408582558d961b340804045860a051c00085810d560d4c2eb844f0732095402281df00d22e2c19d81010d960c22022c147032616042eb921100ea1aac194821303c2048c8ad804508f61c2a2b8c9810b6e257a022c58100020f242eb87db0b72144402285b3116909f60e287d3010e08e40398c790ade01d40a3827d089e11541d28255014e15240c8820701ba02742a7c5810bae00041e481470456027c231863d0fb616e42888f2f1de63b9c7868b651e29144624c8749121d10f67c98f8107b23b32184c58100020f243ed8045100109f604380730ade01d413e847d014a09dc0538cd084fb021c039827d0543029c04e427d8c46071411c87d3010e198c34d8073060a31e421b81470b021aac13b80a70042064c13e824100e2084c04f81e100c618f42ea83090c1a154c21e8b5318da141459691cd054109f60a381c5010e01cc18280a70042064c311823918f2000476e81bf0b621bdc3a780690f0a2e2c0688c9710ce2d4c53589d5039e221a0e2c7d3010e198c0e286cb0d5601cc11c827d08b211741a9851084fb1604000845908a60f242e98c7908ba168c2b08075028e09dc21e81bf014e154c25381930fbe139c229845908ba034409180892332188c3788222838b08e43e980870cc6117422c835308a601cc1828c790b0a1604355827d0ba61b740df8553087a0b1c2888c1923320b2431182a701a20712288c56f00ea161432087d084fb1f4c043845d08b20d4c03983050ade01d400086cd02022e2c0538425010a01c437d80dd88fa3342043c7d30ade1614337827d0372021c06e845d08b20d4c28880a481bb09f436586cd010e16143e9866f037208e435585fb01ba0b642a740dd8ae219e42268923118e299450f8a0314c6279c09c81f50e6a03742344571935226444878993116e263c4d2873503fa0b7c09c80dd0ae119e62c085d7093244a479345fb80e60c14000827d0d961b340438101171616143e9866f037208e40a3840500d2077c194854f8f0e029224cc499006219e224cc8b1006a2482043c581000209f43658c730b0a1f4c33781b90d9a02ec11c8073060a31e40a386ab05b601c40f4878903c22e2c0f380d1113e171439a808704121e1c27b8b4f0a5a153c2fd813d09e245cc2f089c70932270a2fdc8bf042a23022a7c9ed117a278c4f48499081304f48b9408798f21f4c11c827d0d9a161433781b90b0200043658c730f12079c44f8073060a02d40a381e101760b6c0388087041a20a43c38461232610242d883fc88131aac11c827d0d9a16143e9866f037202ec039830505b601c40f4858100021b2c6398c790f12079c5c580d1028e) (ReplayFast.packedGroup 6 0x3a946e0905c8b6b0cbc18f814703ba10cc395891e8adb16a401288e512ca25ac28988b5001637022a9c5850ad90a864b98981065e0c7c0a385e103be2582141c90311ce16d448341c18ae225ba076c5850b0214e42a286de8167263c48b896513e627dc45e80310b6a16ca043c279016901160398075008a021c228845708be116c07682a101660c9c05d828303821c2c3bc84990aa6167613f809c8aa7008463c81470dd21f7c5a9846d9c7a481c71d40b3810e117c22d82a1004213fc076845706a6160400084510792011463c8073028e46442368553052a02cc3bc87df1fd612642d98e451c82390c71e8e3b0ab306bc1eb8ab08aa7021c27f84570b02000422883c9008a158403a85850aa511b615080ed0b020114039858508da1b5c36a82f7197a151c04e446d80ea1c2c9108fc48543021c27f80ed08ae116c1a9845f08a2011463c856f00e601d42c2814700020a84236859d052a1c2c18e82db0c1a12640ef8069014e19cc352847d0ab20c9451e8a5114e20d14788459d810e117c2288045023201ca236c2a1010e13fc2c0800108ae11441e480450ac201d42c2846d0aa71b5c36a833b09cd11b6150808709fe03b402280730df61de423644ff840a180a236c45708be070424c800108a217b463c8585028e01c417e83010ce601a4303846d02d216741928ef51e2e25c4767446d8dd206e431b80a4854303b4043845b08be115c228804518f201cc03a8585028e0cbc19380bb04f60a140de866b064a1ba43ef82830e161de424c8ee91dea05c47994283864e0c7c2c285810dae1b5407b82a681db03b40638045010e17f4039845108be046437b80ed077a1614335846d064a115c00082950dfe18042c083c900e20bdc18086df00d204942618c8f09323cec7828f211d9e18546b340ed80e60114043845108be046437f86f701da090c0b9c277016904662c285810dae0bdc0b940ed828e021c22f845b0c02115c1a98451008a15bc2b0807300ea000437b80ed063e077c03480db0de21f42076c0870dfe180403987af00e10376378809c816703b447d4087808a01cc27f8073008a021c05d856f0b0a051c2c080b30b121a9c354867305fa029c06e82a105061b5c36a81730a8e04642278499094e128c0c986e311c90a0e03980450ade021c05d80b30b1216143538673014e0a0a150c073008a15bc04380bb016616242c286a70ce60bf4053844d02e60a0e0dc8fe9014505ce2c281470002160436b86d501ee0a0c91d80690652077a06ec5810f0a144470840b380e6011404380bb0ade16142c080b301ba0fb40b985110baa06e437b86a5054219ca288c5850b02174436b86d505ee03dc7144173889a01142b0807300ea161400085810de205cc034813305ee35120b9c073008a1bc42b080750b0a051c2c0830103be0ca491d8d4481bb02cc22a844d00e6011404380bb18f215bc0df860d02e6144406e85a70d521de42a980310ac726c44d485dd1339144602280b3089a247a0b9c17301ba247a0b9c1bf028e169c01187df1dca39240b78ef0816701cc0228087017615bc2c286ab0c7219cc35287850ef231e40df84990a2236cc2c28673086e158c48f844f02e61e1c54c8a7f11a2290452a8a0d016624bc3978529027a126c73a8503160d1e1e2db8a5b0bbe26f20b9c1471e6e3bcc780824b02e5158e0a380010b020784333803f07923b8420688c714ca29342db86808a2326c44d485630bba199c4ce4499893214444cc477980ea16142c086f1022a1bec16686d68c73021c05d856f00e6029c31c8779089e008428385a70d5206fc3c2c5811bf51de60398045010e0bf431c8edd014e1584000858100d204cc37881bf0ba61db60dc809c8eaf248c463803314991bc62c2858101d603a436f463980e60bf4022856100ea16140a380010b0218e41e486f100d2048c0ef832922b63512378c639008a1b0e0a3869d83c2247a31cc07305fa31e42b0863903ce3584099463980e6021c05d82fd014e113c01085810bae051c12f804500ea161420f8123083236942d3818f065230ba20cc44f004216042eb8147032609245a986390831199e0a3869c8c7339c472486671d6d0926227845300461bc44724087808a01cc2c2866b010e11b40a380010b021aac124891f0602077c0f083290c7211541e486c28ea305c4369474994d2163453246c3808a158403a85850b022e341538d448c7301cc02285850cd6021c236832509fe1aac124891f01ba169418081471dba07842308023171a18e436187490a2605fc54f85dd15251d260a3904b20363aec79986ed82de1b4e0d689788d87248c4638a3714d229944ce80310b163cca124c5850cd611b463c8147080a113422782490d3b018c0f042498b460d4c19285850cd6051c124904b206640e41ba868994962904329c5df137109261a983250b0a19ac1248653200240241ba81cf137109262d183250b0a19ac83a81cf13b2271c4e989cf136a26e4294826904921b4c36c46538b460d4c2c081710a260a1422282070bae158c6d987cb212606cc7884563936226a42ef898c88db051c17e9250864b0c942368a82810f0114039808709ff114c48f8337828e0c048d940878b0a01143358073010e09cc05a432589fe2a1c3288a0884e70bf46f940dd828e0c041924087808a021c2278a17008a)))) (q (q (ReplayFast.packedGroup 6 0x16e40c985b3020903b6092822b008a02a42c0800100ea0ccc29f84af029611541e4845b028e188c11f82410f0a01c40df80ed178a0e141c68193044609bc13e826d11aa22d419188d084fb26ac4af8323135109be52b8a55064625ba136c147032606fc0898571006a3cdc7738ef31e0247a47974223837e239c47288f9022622b2076c1bf024601140548581000201d4199853f095e052c22a83c908b602fc2c281470c9219b40f082130326162467180ed01d60de41dc88fb11ce240447c88ad006a0ebc77040ed81a21aac24c810b0b1a0ee4076417f8d2600042c083c9020a088c0bf811311aa22b446788c7095645ca0bfc9ab11ce05fc45b422394ae23e4462817f801221a209cc63b0372131c04f4113806a34442d941058cf225ca076c90704462372073c1470602077a05fc0ad0089021e4b991830cf101ce2108368808b01cc04380ed008a01d40a5863904fa161405f836b06da2ee41c884bd0976036c3358a3500b2139c34980e70e66334408286230ada23fc47e88ad1202112c48140e78b0a01cc04380ed008a01d40a58639017e0dac25d866b097a2ee40828904817f01cc04380ed008a01d40a5863904fa161429685530cde029c073810508e604e413e80730a5a0c142c286ab010e03b40228075029618e42a9866f014e062c073810508e612d45c58649092e051c2c086dd09ce0eb40898275077202fc2c487e7094e064c441826d148e25ac21a817f13be4664305426d8b12162c2c88981130e182c21a919912c9044e01f8a83148a28b454e82bb04da02fc3ba877b10261dbc089866700b2274c46a844900163b62089ca4514d2044c21d8527083509b60a3826d04e227d44c2809b2332111c0c880070b12168c57f831683170a9c16682c9013904e609c9059013904e603a82db022904160398585010e03b40228075029618e42a9866f014e192424b8cd10c4618fc365813f151a29e42798a830a3e0412073c07304fa161404380ed008a01d40a586390aa619bc0538649092e23fc07384b519a223f4311863f0d96240428f84f3020b120c23591771041039e18280a7120a1ccc47f8b8b00ea052c24b84c111ee11c42398139088e008425380e70316041469985a300e209bc47d8fdf11de149c28c89071132141446e413991ee24140a380250b5223942c88fd90aee20ac33188ef048632f404d916523320acc16a81df0c1604e2331cdc104660ddc856410591ee001c01084a700b2162447d843b0209111e0a391910326083c2d14139920a23ac47b88dd11ca240c47982830272111c170887c8aa712fc33180b48a5b01cc04380ed008a01d40a586390b0a19cc8c480a709ab12dc1c9c69119a10e0650189b50bc6285213ec073024601cc1c984c7070214b46b0827d008a03b42184393808a01d4076814b0d2a12d41c9809e890b048c2194393808a01d40768bc6870303b40398123008a09f42198381008a01d4076814b06d62ee425e809e8703011403a80ed178e01cc3788305010e03a4075827d01a2011403a80ed0296125c0a386ab0d2a12d41c08553016a0d645f1839304be19243338431075a13540cd8a231442121451244d5938e272c4e184858a3e13cc24284d5104e2082349c13d0d251a56039827d06d6048c2a94693827622b22a9c0ed008a10ca13ec073024609f21fcc2db098d0e96000820903fe01a213ec04500ea03b40a580c90d26348c02280ed010e154c13e83a50ada16241fc458d953a088c498456d808a01d4076814b0c0a11cc00143f9808a021c0768d230d2601cc0a38305016a097c331855304fa0e9403a814b07f211cc26043f980e61a4c05a8147010e0c1412f8663008a03b4691855304fa0e940f0862300ea052c2c284b5000618fc91786cd03890e9603a814b0b02466412191650c123f7c66884711192176218bc0bd07721ddc54e8931239a1414379427d8aa6051c349808700e60c1405a825f03c2198c691836d008a01d4076814b0b021aac13e9199048632f48b282d305aa334423885d5096a0fe42d18309094e024213ec0730d2602d40a38087060a097c331869b03c21924691836d01a2011403a80ed0296161435586230ada1304001863f18ca1b3437c81bf24220c5c0e285a5074a001c073827d120a23942c689028adb01d4239814a8aa7051c349808700e60c1405a825f0cc6011403a80ed0296161487c804500ea03b40a585b500e61a4c05a8147010e0c1412f86630c92348c1b680d1008a01d4076814b092e1aac260809d08e20fec07584c7021e01c4385856d228e0a5482785ff003e154c4c289730e6619e22b6c5810b46175c2538209040e15b42fd86948d27011403a80ed029601cc3788693231212fc371c4b7013d1a4e039804500ea03b40a580870c73180c318c0c90169180e0a390fa81db01cc2c285810a72151407686d505ee0b3c09382a6810f180c043804500e601d4066860d824e052a301c087064e01140398075247603b4066814a82e72d4c45a869311c9021e0438327016a09dc8d2408782e6021c022807300ea049c0a585b5896a028a225c4f30896473a043c0bb008a01cc093832f010e048c21285a906d6182c2da45538aa60344039863116a6180c30684c7013918361b58585028e160435585cb0d960d4c00d8a3d148a1fac51f8a370a4e1ccc8a2460386d6) (q (ReplayFast.packedGroup 6 0x46c474842b1a19a4402145ce711d3e3adc8eb8e4884fb051c0c988e512ce2614289827505863a12111c223008909be0a38ec31d8a092c76742238a7e122c39540ed81da028a0bfc5a30d2d0506182827c81db01a40a086f1060a03b416d80dd017e011429f8075103605fc38582230176383a111c5b100420a2c2d1822316a608e46e0826f13e90a2e0a386010bfa0a2c038426f8042051c2d1822316a6399c5d08dc11d0a0b1c4ed425584aa2124478823b11dd05fe02280010b0201a40a080eb18f614fc076881b095a03a406880dd004202fc0a386ab0c461bdc31b81bf18220ff42ab81f908a20da424a81230c9207840bf81930b1207120bfc369037e00842d4817f020a06dc3998a4483f300840a385a308c2064c124823908310506034876b01d904164728141130903b603480dd008a14fc2c28581098e028c0768641020a062e13786d6820b0bdc0c540ed808a14fc03a84ad0296131c2c2858101da1b5436e8305031503b625681f880d30374022853f00ea16142c080ed013a2ca40829091095a052c03486dd03f32f6c592847c80d3011429f807501da02740829091095a052c06e8021056207e405f81b905aa48842d482430b620c7c099806904462d4c11c8119035a39c2034c00108a21f540344105813a0414022853f03f2069418080ed013a2ca406e8021056202fc2c280010b021b5c36e83050566333431f8c5917b60c26228845707910ace2d381f10cc23672145c193051509b60a380bb09622b7435441f9856609b407680dd004202fc022853f00ea26444ca88b70f5a099c254844906120274158895f03f2424462084ad0932052c22b81f10b4e2c3a184c0210612257c158809c861316c445b8995089212a413387ad008a01d40fc90911882030425684990ef6052c8ed845717f226a2180c04500ea160437b80031c2a175425690bc856703b4159809c84db03b406e80210d2602fc0a386ab11e223dc45688dd04da239c0df85b1056623bc13182bf060206ec43d83270dfe23cc0c7890705be2394398883903f24902180c1e9040e07fc10588e50dea413448142b3837e011429f807500020b4491d81bb064246640ff820b0266000c638878500d211cc19c426d91ee22b422488dd00421a4c018809d056223945a9826504d90ac603a814704fe111c0c791990c764242076c0ed02720272136cd0d056503b606880dd004202fc35580ed04da0ac42ce8446858f092c1dc42c3849617c2158c0210d2626144b3896b11ca22d4486873304ea002c22482b312be0ac40df42b3828e0b0c0fa803100fe38f41ef8e3e856316c414a85cf130e25bc28082c7107200cc5ca426d81da037401085850b0205a45a985a9023209b41588591123a230c01980310fd62b244ca42b191aa24c4019803114ae2b244d5426d81ba00840b485a916a6046407685ed017e39c40d6826d117e24644c8803315922802136c0dd004205a42d48b53028e3a1405f804508fe161470b81570cda0c1433881231d4a210472c40ed81ba008405f81470b4603b40f885b104462d4c11c8e6702323a14738816d035a0acc1588bf904da219448288f12302092c36c42b1828e3a1405f89fd132a055c28882b113710ace0a38e85017e28344d481570a22273c158c3051db909b62548bd317f1088e0a380210b46064c4b3896b11ca22d428989811a2e21ac3f3902883e3051c01085a3032606fc0f8896b11ca257c45a8513121a002c0188e4883e306fc2d18021028e2d4c733811904723a1475b81b3132239c40d9821921c904660a3846c81db051c01085a3032616142c08d6106a603b40df8223093204645a985b30cbe38ec0d78994823325ac7df841281db16042e987850bae1bfc0dd91990139037606e804501da02a404e40dd83e203b402280a900ea16142c080a301ba045492f91c881bb011405480ed03e214fc03a84af0296116c06e833308aa02fc35580d1024a048c37880e90d361a4c2c080010792051c39581e109260f9c44f85c5023213c427b9173095623c4477854b11e507c60768045015216040008075066614fc257814b08aa0f2404e80eb17b6498208cc1f103fa22e206ec0bb01da01140548581000201d4199853f095e052c22a845b0232174c3c285d718ee1bfc70781bb00d20c8406e8132823303b402280a900ea0ccc136832905620464385877901390ac61368321008a09f629f8ccc84db011429f826d04df0c14666426d808a14fc03a84af0296116c19980e7123d03b602280ed015209b409cc1b90176011435981391c1d03b6076826d808a02a42c0800100ea0ccc29f84af029611541e4858504da01a409780e7233242440c58bdb247109b602280a900ea0ccc29f813317160c7418f811904860454082c63d013d03b602280a90b0201d4199853f095e052c22a845b028e049409180ed000e2f5c1cc839f195205a413f82b10322175c8cc82010c463eb42a7864901d204141f3886911ce23e401a88ac820b03dc3ff81c510d217bc54940f7828e3b347738ef31e5e3c3478a84170f9625fa076c0450a7e01d4257814b08aa116c2c080ed233203dc2e985d705aa06ea07bc0450a7e01d4257814b08b60ccc2c08123024a051c076919903ba034434d80a9000211541e486ab19aa488426386b30932027c395849308fa0c243ed839701ee) (ReplayFast.packedGroup 6 0x6fc2e880dd021600dc02280750b0a00042c0823f089a04cc1db86d50dba0be43958edd00ca08ea06bc1bf006617442c2858117ce45ac06b86dc847f051c000803700ce078401981bf0ba203742e780450b0a16042d3820b017612c435486a70006198431d80d70da9037602284af01b908ee22684330447121c0a5420b80461694000806502720504104c961038b26042f0897282671f941fd40d7808a06fc01985d10216035c0998abf06421cac3348ccd006e0b5c3e4800103fe01943ee80d1040e07a42e786ab049e138c373917100461694000806506d213dc2e283130bc225840a0c23900d104ce0df80330ba216142c086d5049e1b5a085c0450b0a16042998fda81af035c01981bf0ba204642e7803700ea051c000814b0e9e0fb403381e1021621ec1908e2901fa1b4448f410b806e01142c280010b021b7407d810a823306fc01985d100ea16142c0820908b221ec26d814a81bb011403a85850b0211543738fdb0295035e02284ad014900ce0df8037008a01d42c2858100660a54105908310f62afc18e82d109b61b7436b8edd01ae117c0a584b30dd602ba06bc5810b0a1b5c36e84db006e011403a800100ca035c1e4874f029610cc243872a81af00dc00080fb02160112019c1bf008a160463b80330a7614f448f4033837e16042e982d903760cbc3c2804500ea00cc02bc14b103601062598cd0806706fc3c285810ba60b640dd9199040e0cbc0f48321006e31dc000811900ca011403a80571c52045406b8133006603740a0804103aa22e2020c037062616c40228075027a07141718041122626cc4e789bf057e09ac1998ac70b1e26e20e2c037008a1aac4ab89410e6a027423480ab128505060e2814103aa24fa0e2c8b301aa22c20a0c0d510a503764a288c1008226da019c1bf0b02174c16c8075022a0c84714811918ee050406e8ec11e9e0a6448d88c10066287206ed199040e0cbc03a81c50e961ba42d38e0f01b907167298e5d053238720a0c1471e7e39340b78f3c826724ec45a896112de26044b28969121a010415a80d50a0600cc35640d78ade00dc0008065008a01d42c08023071e0ccc1cf83c90d52035c49d88b512e625a4486804301aa320a06bc58100020f2401b8065008a04cc365872b0cd20ae42e2889f01ae04e618981d5137d035e2c080010792035c3a487571d95035e2f08c8301ae244a099c581008a161436f810b97b6029202bc56f037e1e142c085d305b206ec8cc8207065e00dc63b8119008a01d402b80bf01bb0ccc48f40bf8002019401185a70d522e2411c806903aa26cc4dc88b9001a3702034c74b1cb1015e01b80010d9a1b2c0814037808a01d42c0853f00d2015c8a3810508b200dc0df81190ba500de099806900ea011429f8057020a116422e8369228e0374355813901a203ac054812504fa02fc0858141006d02fe0348057008a0374099813900ea14fc082856f08ba0da424a80a901d602fc2c286b30eda19b209cc581000201d429f810508b20f245ed80a9212104ce0348d3300ea011429f806900ae114c0a580dd09c604ca06ec075008a14fc034805701ba114c082413389122042082c14b09660a0a06ec13301a2015c03480450a7e01d42c086ab01ba131c3598305015209f4082814b08ba116422f83690ba633340df80378b46193401b8bd70b3a129a082c13301ba0114263813881bb160400083cd00d2011429f807501ba11640a5881b156e12bc8c940dd80ae01a48a381330446042c1fc805700d20c1413e804501521b342c08001079a14fc03a8df1199a192424584930296117408c85d70e16188c06e820d020a08e40e240dd8c46015c02280a90266034403480bf0d560374044823f000e171411d886904aa162c47b423b942228b411d89f484471604022853f00ea161436f8223029601a402b82f704fa117c48f4283811a022c1068bd684fb051c38d422382661bc40228139815212b404f413380ae011429f85850b0204cc5c582f70dbd046616c87c880af011402b8075096612b40919090819f12cc25680a2810b09fc067405780d2015c02c80450a7e01d40a5845f123e1604000806900b2011429f8075029611641e4845d00ae020c042845f0b0a051c1828ccd0b46064c054812309ce046404e8b290dba0b5403887c905420c5c350870d0ffd046603480450a7e01d40a5845d08b20d4c2c2811505a6028c16d864108f900de22f84590b02175c0a3845d0b46064c1a981190272062c486896f006e257a0c5c5a304720a5c2bb4139828e117422f85a30326116414185b91e8a156c2f08a548233051c2d1819301da0a0c403800f023103b60a385a3032616cc2898f2e81bb0004038833b07f20402034c0450152011429f85850b0201a4076809b01ba04e40dc8b2903150376076806905a6037418f83050ef2090a06ec0ed00d20b4c03a80dd0de2045206ec0dd2326051c01080ed0562064c0b980450a7e01d400085810446052c13e82c7062e115c22882b3079217ec51b431784723ab2163c53f092637c2159c0450a7e01d40a580dd028e00840c98173017e00042c0845708a20f241b4801b1d0a17ec3ea87ec84fb464c022853f00ea052c1598147032602fc000858112d625dc2e1827d08ae11441e4896f06d225cc1a28e9b081a3a62159c1470326399c74a896b0a26))) (q (ReplayFast.packedGroup 6 0xccc0a584ad096600841068b4523ea02142224041808a005c29d8075066601040118bd708a61eea020c045002e14ec03a833301c6010425886a9029611442d3404180ea011400b80e30082011c1998033006e00042c085a90282055c032807b05a60b6c46c85d923b208e40ea80d680f7011c02280170a7601d41998033006e04546b0807a82af011c00b803300ea16140a385810bea077c2eb831d0e160a920a0c075008a005c19985a901c6010402383530a7600cc01b81470b020c8419481151ac201ec0f085f50bae08e438580dd166205040398419012e055c2518551036e28cc01a899482af25ac4af8977116a25bc4c380350bb5050629d814b090e10aa020c53b08a6052c256804081c7011c02280170a7601d41998033006e051c18f832f064e02ec0ef81151ac22d4403dc5a900ea00042c08065086211440fc85d70472050438580d703aa2362023c037008a005c29d8075089a0bda00bc033006e011403a8585028e00042c0801703c216f4033831d05ea0a94191870b05ee00c622f8cda802f00cc01b800100d6005c068804701c6055c4c6893f137e26d445c813705d214bc21f81f5023e1e4c3c6876f00f600c448980af028226cc15e826319e635a46ad82331aad055e0718047002e0344000803700d600cc0fb825502ae0a8c0578e3113ce25044c788bd0a5e07ac21f91ab0f261dbc0d6807a82af000403581f704aa03ec0ab8141015d055e4ee819b131d05061698e3081c7011c00b8d23000200dc0358033008a01d4071810301f60c8c261837906d20ae40a0815703ed050603a8379136a26dc10a89b323320b4c121827f219a025405d8bd712c245640a0415780ea0de41b4814703e6095430a818d02ae22bc8858f6282af055c43c418d9322066c4fd40e3806e005c02380d1054607a413080bb01c60e3412740e3851a000401b806b008e06347ad8f4f03ee038a0c6c1e90176011c00b8001006e01ac0198255131a24fc4df89b5031a274c7dd82bd0a5e1ccc1428b5511d50956172823303e5093e01b80331366279c4a089db131e27d409b82e90a5e07ac39991ab0f1a33cc16289f70d9a178c4fc41e9808e005c0688001006e01ac0198cbd0676083410880d503d207cc0fb823313e617844f341f7828e09520f9c147049d07a64c6893f137e26d44d98961139e04dc174852f04c60af4781878d023d03567a782e51f7626ca023c0171a46000401b806b008a01d409c804705ca0ae44df836906f214f419180d5067608441df40d5800200dc0358139065e2c22023c037058e04e400b800100d60354146821501f6011c8cc82d31c62090c13f8d350111035600b81d501a90636019898d03d207cc0fb833b12c2273c1d3818d22b1035601b89bf136e04e4691804500ea105c20a80d502160de41b4909d01c7185487940d5806e04e4000806b0d9a451c48f4017800200dc035804500ea0c4c191801701aa04e422f83a704220de40a5860b095a12c425991f50b510356000803700d600cc06a8f4f05ca26340d68ec481ab0c4c000803700d600cc06a80e3131a24fc4df89b50a5e0ba409b82b7028e0a6479f8f3d1aa6047c12381a72335038e0a38299039e3cfa06ac9b7039e051c5b040178626005c48f80d5000200dc03580330b023d3c1728f41062e263449f80e3035e272c7bd86cb0ba903561898017060e00dc019831701aa26740cd89be81ab1a6c06a8957152626a450689cf026e14bc1748269056e07ac65340d58bc2263449f89d3136a0adc0fb81370a5e0ba4134821506362d544d9879511d6047c04a80d512250c5e51489b70bc2287a183c0450176383c48f401786260c8c01b804500ea04e41bc8385002e02ec2588e0f0d520c1c2d3820d00e1005e01b804500660c4c03a832302720de41c283170b46051c00b8192862f168c1638239062e011c1c6ce31015d0e1603a804506260c8c01b813906f20da40198581070a0b542ea81d5131a26fc20b8db2870b0c9c1948075008a0c4c191803702720de41638033008e0e14258826d0d52169c00bc017015d0e1619383290b46111411c831686f312bc22e814a864701142c285810a66435218bc1d5136e3eec10a8fee8627000401b806b006601142c08313062e0c8c48f85d705f21b3466682a706520c9c16482cd06f22c242d184450472035c02381d51e8a3eec80c40d781ae04cc4d94379800201ac1bc4323800201ac191914706f304e424c8ec501263afa191c07524b90c5e1898037006601142af853d02160b3c153831f062e12443524317923e0e0403a85850cda0454000806b228e04e424c826e8627011403a83130a7a042c48f82cf0b961c2a189c037008a01d417b845908aa115c48f82f9199a0a9c39f820b06520c9c22242f782960b4625980ae808f26cc4f3804712810b1e4a18a03008e26d215ccb4f05ca26fa15ac4ad20ed0a861b48147052e0a841598377039e3d7a159c147039e3d82150ca410bc228da14bc147039e3942141c1cd1cb108e611c851284fb26e44e9859112c109560e78f4c849f073c7b5423f8b1e194c525423b95c608948724133828e10ba08cc1470002019c0f081390e9601a472781711ca103762c285810daa151c36b40d79ef23d5c1198fa0819f033c0224033806606fc2e880dd008a035c0998475185a0462099c0d70066) (q (ReplayFast.packedGroup 6 0x18dc2d4407381da01a401f804500ea051c039814b0a7a1a72039c0ed0ac201ca076c069007e045406b80170066011403a8147066614ec0a5830108a61144226802303c225844c689bd139e22e42db80350b6501a608a80d7002e00cc022807501da0ccc29d814b060211442d384530046051c08981e112c2273c4dc858f00d1044e226835308a2169c229802300ea107c5ec811312be26540db88b68227169c0118db3022606344c0896b116a25bc209837b006a1a020c6c3530b663ffc0c6411386a6169c01181c1031a044c2db88d0831b0d4c2c285810fd606dc46240ed806e0114000818d00e614f419186c300d6020e17a85bc80e7045406b8017006600dc0228075028e00040a5830100e6115422c80230b4e019c08c81e112c101ce00080ed00d6019c6f080730b7a020c181856306a6160400083c9038a25cc5328a4d0b6e3ffc2d941c586a6071452a85dd14b507166d985a7038a15c42db8d1114820f8c2bb41c59ffe1d4a076c58100020f2403a814703c226344df89bd139e16dc07691ad06d20e3c1bc8132831b045406b8017006600dc03a8147000216040c6814b0602117c118845b08ae019c1a983c903c204ca0c6c115002e00cc01b804500021584299853d1c4e496c4c6806b0281055e17a8b56828327840d681af1d9904ee0a3895f132a01a43a5801a826725844c689bd022622e208ac001006e071c08a806b03aa011403a85810266052c299810b0b2604ec022853d002e14cc713803323ce038a09dc6f9002d04ce0008037038e045403581d501ae005c0198561060204cc22b845508b2169c0118119038904ce0008581079207dc0a380e306a60e641cb8297039e0dbc09988df1ed104560ea81c701ae005c0198037008a01d4199853b02960c0403b8451089a169c1a9813301c608e406e841d092a198411f8b8881af005c02280d7038e045406b81c7006e01d40a3814b00ee03de0ea81cf1ec9038e0fb80e3035a266421e83dd07c63df206ec1c700ee00042c083c908a611444d488d114aa00d407140d7802e00cc01b804500ea00042c080d701ba164c26e814b060203dc18489ce81ef01d40a58077000216042c9898d02d217b409d89bf06660ce4229841d06a626f445c84950b6e00d456780f6827717b403a814b127e051c0008581080a0f2422a845906d222e409c8495159e064c00380211bee02ac3b489b50f1a40ba06ec0d7002e011406e81158ac214ec299853d1c4e381448f40dd8066035c4c68017006e01d40a5830100ee037422e845908be114c4de89cf137e0da42db80ed81da105c20a909a81db03b47ac40dd80ee263406e840108aa26fc09c836901da3d4c2068f5081db03b40d78f8a81db06bc63f40dd917226340b48147137a03741a98399072e064a06ec035028e34447668ee71e02369c77940d7806e01d40a3800103c2080406b81df05ea0c8c0a58de10106475206ac0c52061033e09b813b11c100c601887430c4e27d2043c09f014a0a0465e407b818a129a02bc6cd12d100c63168742802f011400b807b176e015c18f827b01ba00c402b832f063e005c13d8279010e051c0ef8037008a0004067806b0119033e03a8333004a0242043c057064e01d43858031065e051c18f81df002e01145db807b010e172c48f853b019e052a043c03700ae0cbc0a3831f03be0004032801704f209ec00f8031064e01145db807b0afa00cc03a85810d56175c30585a9066612bc09c814b01aa14cc19182a701a2021c076869903ee07cc12a8615189a038a076c1471c9e38e47288e5d035a1854872403180ae0cbc0a3831f03be005c13d8279064e01ec022857d006600dc03a85810a921ba403b80ed0e1600c408a85d708b611440b981390232393c4b2825512c104562e58455089a082a076c057063e011400b827b176e03b202bc045002e2edc03d857d006600dc03a814700ae0c84194825f092202ac245814b022a1c2c06e41158642051c2c086010062175c22a873f004211340c985bd0415015e00b8033008a01d42c28581022a01c417983230dae1b7c38580570282055c1b4844d08a2175a0abc6e708b6175a0a0c56f04b61252090c5310241045600b807b008a02ac7e28017063a011405580ed80f6037606e809c80f701142c281470b02466413b87f71832090c33482d50dad011e0078eac8083051c02d81e0802f01d402280170666051c03d80412332055c0ef90cd0f4501060228017008e010403a833306a6027405284b308f901ee0208075008a005c023853b006600dc03d800705ee10dc22980770932038c4c68913117226f4281868a81c7051c0ea81cf1d8501ee0208047008a005c29d8075006600dc03d80e305a2052c22984510425038e29d80750666038c2288c4b029612c42d440e380ea0ccc29d81470b02175c2d3826d01c608e422984991dca3bfc7988ef101da18548d440e380ea052c04884b303e101ee020814700f640c42ce818e80f7005c023804100ea01141998353065e466422384b10fa101060238075008a005c1998033006e051c0008581008201ec2a6819301ae019407184472322383c1608321065203742eb870a81c7011429d807506660c9c05d81150b463584228843081af051c100873b031d01ee0208075008a005c199807b08a64752042c98d117200d44de407b8a76) (ReplayFast.packedGroup 6 0x353c17f8305097e02ba18ac427000216046398419001e00bc03a8147062a416c57b822308890c562c080750002109c2c984b309620f34199853b18e61f9420c800f005e3ee422180010992133c828829f143228b40778371062911166fc82e503c227644e586bd136d10fe00780750a6a13aa213c419001e00bc27684270aaa3ee2213c00f09da109a21bc1ad161510d603a9193242212bc76f442f801e135a215c4d11f71109e20c800f005e3edc14f824f144910660079072882702dc204c2fb0b7901ce713854100e507fe3358d410ce506f60ff81df063a06f2200cd8b224643ba1fec5ad0bb10fe67418ead02e239ba1fac493016d0fce17c872885b3116c19541958b5a2b9c0ca82d90bad0fbe2d691368517107c14542d985b217221f6c1d5039e3d8a1f3c32b0c0d05d62f7817487bf3e5c2f78f94878f0f1c14c829f20c50f1e7da829b1f910ee689690ea876f051c0c94197835e25fa0bac197109e05d2111c48d044503b61c480ec873f0fbc78443998b5a00b460983c8872316b41f983ed13d6164a1b2c5ad15ea0fc459f8c59078e0d94195438f885a2b44057438d87ea0e641a94387a04a49221c2c1a519320dee2f6916c85c7073488d833115421ea41719105076a0ec427a879686f30e2c6084269835a09a20bac1750b2d0ce672981cd1cf50cd60a38d288647211c18dc1ad0f4235ba18bcb591a2a380a189c7b70f621d743e3911500760d24006814c861309d406043078d4a3a2419a43018c3e1bec320420382e207343d24051818a4754012820d00a2064418f827f15860272029c025003e014c1018b0885ef43dc1eb8d7085db105c6738c8c85ab073c5c242d3839e0572163cd4d0fad0b161ec8d6b193d0aee4b189610009047e297811e857300a403542b78c2e211a152c1b31b250a8e56880fb02061434810428b884e052a140d1c3009909a6134828117d618b45fb42818c5618a45f6426997a22f3c3138bcc84c30e1c6a34255850a2f72127d07309a24192124c1af0efd090e8788c8c847f16a470485a2846308cc0f940db89262ffc6ed80c50a86036a0fccec9035a3d520fac45b0b3602820f9c179029d07c61908d2a83db469c00141eb84ce16ea0f4c2bb0ee5071612a81f6836f079c15c41b188a209220d4c4a50ced067620a8cc2831b158457640738b5601ca018c4630061062e1c5819c82430bc4090415788ae3f02067c5cd019d04ee30e8da482170b3c5bf40cf8a120ce2039c61f1b3d01a630b84ee808b1a3c30e863f05aa2d62021cba502c50106936917a806f06bc3cf87b7029a05440d0819f04d607b4119823705c21f62019c4b10295005e22e808a801f003c03980170b0a011402184b1095a18fc37086430066157c18084af0ade1f94259869f0082216c2238173006d01060208020806f08ac158844700d1003e00b8045008600cc2af8301095e15bc3f28075006e003c20189bc801f011402184ad006e270c27d84af13720d1425988eb0962274c13a80170c461a7c2b58007001e111c4b0403780e6005c2c28045008612c425684b30c8600cc2af8301095e00dc13f84470042129c10691e280af033c47088f711fa461c484871f11f1011e1338275142100de02280430912011402184b1095e16a401b84b3019e005c2c284ad0c7e00cc2af8301092e15bc31186050d3608e4023893b12be261447282ed03d609d4346888519d62e2415b8056808f010c2b7855f008a12c425785a9002e00cc1808605047212cc03a8bd70216265402388e6821707b40228043096212bc11c84b30abe01d45eb85a9002e00cc180856f0fca051c085818b035e20aa085c045008612c434d80370966033c00b8585095a18fc25784970c4625245208a4511ee0bb42ef82750d1a292c44286cd19d60adc50c40d7828e15dc341882a80e7005c0228043096200cc2af8301095e15bc3f284b300ea0da406b810b00e62f5c0ea85a9131a274c47589b908122582039c045006e00cc02180170abe0c042588585095a190c31f86e100e612bc2b7814704fe08340c88e050b45042e0228043006e00cc00b855f060212c42c284ad0c8618fc37086fb00e6035c01f90d715720b4206bc045006e00cc02180170abe0c042588585095a190c31f86e100e612bc2b784b301ae03b670385a281af08ac3f2847f00ea035c5eb827f094d035e1b481470002064c06b806b038e2c3434d823901da3adc8249141203103b60a3819306d203b44af8995133e15dc41583450b8103b61b48147035e40147388fe71ffa06c40d48377129228dc47b86350a5e2d5206bc14703260e9c09d82391f3e06bc7ab4073895e0da42af856f0fca12cc25881470002019c01082b1032605cc03981390276396c0d78e4e80e7051c25784b10562064c115855f0ade1f94034cb0d04720a2a021c017006600dc000858101ae01a4076807302160f2470a815708be08c422d836906a606dc6d9818d00863ffc77085b3081e25ca021ca4d1296010c462418d836606320dbc93d133a010c45b418d8b0200041e48db31a223b842078a4c82af005c019810b1c2a01cc0768069007e00dc03a814b0646045426c8138822b051c0ab410b80e603b4034803f01ae005c01b804500ea051c000858108ae27ac0a585930a7a042c1918e27132e181408983a702ae04e2089d229073a))))) (q (q (q (ReplayFast.packedGroup 6 0x4c40a58001001203ec22885a300f608e40818d05001e161404a80970c861c1c3a79083024243447978269203101ee08d807b088d06f608d800f00ea051c0de853b0296114422684530b4607ac05781c10322098e1908329055107062d18009001e161411c802303820b3404a80f1012e0aa46ef864305f202fa0e0c00f03820b2c0fdc87b06420aa20e0c1470b0212642eb8e491de23b94797816f038107ae2d1800f01560bcc01082a9076e0b34165823902e6126472441bd801e161405b8d4f0185046e00480750b0a0ccc22781bd170e052c3358127023604c20dec00900ea0ccc25e80b1024a0f040078585028e06f413b8d4f04bd07a600782c9055106f625e85b482ff00c43a1862914f105664f689dd13d226cc36789f913ee00c417084fd03d1055e05d845108a605fa098c009000214d42a18102825f28044f18c3314aa231413182bd158d04862c085d70b724492086c41d09c9002e4dc88eb001622e207ac00f1c1903be245866a817306b41694035816a0e4c3014009862a0d3c01a8009017204dc05b40b98172003c0778723001200bc50f834f025e28c40de847881df0d3c0988035001203bc05b40b9801200d41a78585000202e407786730a8a1c842de806a81df0d3c09881368173003c0178009143e00d41a78585017228c4339813705fa06f4007802f069e00241c180b9801e00043948c390a2d018e2a087228013003c0178009017223cc01a834f00ea02dc03189b702ae032414540b9806a02e405a4009801e00bc01a8a23069e05640a3800101ea018c02c82fd136e230439e80a703de28c4077872f05de048412f8df3017609dc4b4801f145a04344ee8009020e08bc73b4121801e00bc01a8a23000203d405380ef093e0d3c03189b705fa1cf4518852900b223040f78543007e01d42c286491a9e05dc50c8449001601f43b4881f090503d61228405001e00bc01a8a23069e00fc03a85850002251c29581eb0e7a28c409087911046091c3248d4f016212fc1458bd9087e07ec51280f5039e328424d8482848f051c8b441eb801e00bc01a82fb136e02c4064834f00ea0a2c0abc1cf03f504de000840900d500d601a85330abe160403a80010b2607ec007802f006a14f4518834f007e000429f894702421e544548793102a1e448c0878f101a14ec13389b70b7a0c842b08a1f0bba28a430485b10c16162417d89fb0e5e0c7417881370a66289428e815900ea092c12387190d5e28bc38381570c4628743438439075e13d4516841b07ca3c7c2cd8373143100d6007802f04ce26dc03a8c39146207ac0a58035143e09d422f83be84eb003c0178035143e099c4db8c3914620d3c0008067025e06f63ea83be806b01d40f5814b001e00bc13389b7187228c41a7803f0002114c228844d0cce23045148947006a17dc3b4878d024100d650e81470b0200d463b81bd132507ae007802f04ce26dc61c8a31000212cc077827513f60bac0f54275801e00bc13389b705f60b9a133c34f007e003c0178001038e099c21680ad1462251c1618497096612c40778a2d04ea04845ef879085cf12b4259814709161e0412f4267838e0d3c007802f04ce23cc25980a9058701d4000806b00ee14ec0a54267801e00bc4fd82e7069e01d405c80af1e1e04bc6dd8a3103d6104c0a541eb82b2003c0178147092e122424584ad096212bc21a8a2d143219440f590a72116099c1bb8375058507ae0f5903306ee40e2209c00f005e28c40e384790bbe287c2288a2887db122c12f434f9b9e0d3c20983ed001e00bc0ea89b688270d3c0ac800f005e051c7a58f3f053647ba07bc14701ed0fb60078d1e878f0f1c2f183ca879b051c1f643a1816210b4057438388f2287a1a7c09302b10c560ac800f0532347a0fdc00f09da056401781472346289414c8da082b30564172831500ea003c0ac81c709d2000473c415f8b46051c0108193047205cc74a4159801e0c54221800f062a01d4225800f005e07ec21b8a31062a05640af8427000216041e48a1f069e11541c183a10b360efe2ee8a2887070fc40df899306b647cc7f8435b835e06b4780434f83f6003c0178a1f14460c540ac815f14320d6c82d4159801e00bc0fd89b7062a056429b8c3882b3003c01781fb14460c54213841900ea1614335810d1f7a0e0c3d987b721be1f1c2258147204e3fcc51180010b020f241b68a1f079e41841ad815901f228641a4816f20ea415c74b834f245107ee2228461077e07ea1e3ca8706b6292a1dfc315079a14e420941fb801e1114230836d078e10dc20c89bf13b20f2c0fd86b113aa07d41df4461862a003c03a844b8a6a13a20fdc445138e10dc20c85850cd607ec14f8fbc888b0c54007844380ea14cc274423f8b46172c11f4437862a003c03a853709d110be4de89c3068a26e21e6c00f062a01d427443cb937e271c1ad89b8878b05245d34315801e00bc2218a25085e109c2c0800107960f3420c8075086e26941e28a8f0d620c545484443801e00bc20c84270b0200041e583cd088611140e3825114621ae43578a2f078a264c5be8fa5035a3b4a222c443001e00bc0a389b7039e407a221c4270b0200041e583cd083201d421786bd0d6e10dc221831598d6150418a4443801e2a8c1e289b0886f003c21b4315862a109c2c08001079a003c2c287230e7a) (ReplayFast.packedGroup 6 0x416d82cf01f6040429c831880b306e4004800f00ea000438382db059e03ec08085391552052a005c07b00ee002c02c876d0016045c03d807700b201d403f81bf0e9e021a03fc0c70e9e01fa063c00b022e01ec03b805900ea021e371814a80ff002c03d807700b202ec2028009001e051c228844d08a6008424c81210946373477981b1020a464405880af064219946f9400b80f601dc02c80bb001e01d40a3858100fe14ec6d484b10296114422684530042021c067841d17b22fa42bc806303c2169c8c885070642175c154895502422c5406a800b039e031a06ace4b1d420f64755408780f601dc03a807f0a760164258814b08a6008422684510176051c2c0832905ae0b6c0c785d70242169c04340cf80ea01fc29d80590962052c226845100f636a400780cf013603bc4aa81bf0242021c23e8c050929033e03d807700ea01fc29d80590962052c22684510176334405181b921061d3c0908087159e1252043c07b00ee114c0108147076e05cc0d88e871ce605c475b407f80f601dc02c80bb001201d40008581016202d409380eb0c0601fc63984d5029501fe03d8077001237bc1b581e680f7016403a833301ee05da03bc059097e002400780750002160403d853b0152052c228844d00ee03ec03f874f0bae0b3c0fd407f800201ec054800900ee03f407d807500b212fc29d814b089a114c22880ab0176003c0df810b0932048425180c500fe0434083407f8012034400080a5010e07a4311832103e22c6c64b40778012043c007807712aa016405d8095001201ec054800101aa040c03a84bf0a76052c22684510b0a06fc09080c5012e19141de826d1c1e169c100807f09ca03742ef857480ef016403a84bf00f614ec0a5844d08a202a42c085d701de31dc0dd80c500ee0c8410385a705122fa406b81cf019d035603a8059097e01ec29d814b08a202a405d8009001e051c0008581059a03c415485931bbe0c8403b81e717d215e406a85a681ef04c407b82cd022d01ee062836b00b212fc03a810700f606e404a81170296114422684530e9e06fc24c81211e4d045e0048001022d041e02c84bf001201d40008097020e052c08bc1270a6a03f2083c46300b2101400780750ac211442268453085203bc0df8499020e048431b8704820f392c7868ce51e29041608b81231a123b32077c44d08a2016400785810e9e18dc89b407b80b212fc004800f00ea16140008581014a043c03d86450e1203dc0a58451089a114c0778c77226503de004800f024e04c405b82f3055103be03a805900120294087800f0b0a01ec322870901761604228844d0bae31dc28381bb06420dac22684510b4e035c0e7836b089a11442d380cf01af464c00089b9057610bc2bb40cf8b4e003c39e8147171207543ad8e5080f7016400480a5021e12fc007807500023a24383807b016e096c15481310206052c06784e508a21d3c841841f07d2048407b807e80f701641de858900ea0024052810f001e1c1c7448585232612fc00085810246049c05380e901d6052c3398c6b08a21134229874f04a206fc090807f00f6031e0a3904080ff464c00789b7085e425203dc1cb039a10f40974059818e01fc03d855f0ade046c004807501ae009402c8279015e02d4091810480b3035c08d802500fe002402c81231a6d00c6018817f13d102f62c280ad0cd609ca02cc14700b201fc108811b01ae00940c8858900f6001c24b8009001e000405880af095a122c2168df301860b7408180cf0146002406881470fee188c02b80bd10921dd454f89590f1a14c408e40d780fe0f0c02c407f80f6046c0a380d7096612b4010807f0326111c86680a280ff01ec06b848b001e01642af8723023612cc0108489095a36a424b81470b5205cc2fa80a3199e0fe40b985a9004225ac4c288e5116a25844c591831a020c2422481ef05de1dec083876f00fe06d48da895e81af01ec2af856f023600241b580c71bde10ca00dc5a91d5a051c13e83390036393c0e68e64803716a41b5800f028e035c00d81711d1a286206bc97b130a23944b2898b0466193c09f40c7819201ea02cc07b0192031c02c811b080a00246f780b1022e055a063c11b018e016401182390b4601ec25981ea80b301ec007805901ae12cc245838e81af016403d855f001e035c5958ad1016d035e00785851a9d016603d858501de046c06382390b4601ec004800f037a016402d88a1019200946f780af08fe36a41228b890d12035c75e80691d7506f603d855f0ade046c0de84b306d610ca0dec11b00f6031c066855f0ade051c644832104be10cc24480b4819b15bc19780cd1911031e08d85a300f6157c2b78009028e064c0658d59094e09e424280ae80f7046c2028009001e01d42c280c7022e0494091812702961144226845306a6055c05480a706d61ca4337832502be0a1408d80750012031c093814b08a2168c20281170246114c0ab844d06a602a41b58585014e19bc092800f0e520c9403d815f8b46051c11c80232036412c84790af1d7605bc35141578b46003c0a3802102be0edc11c81731d0a3af472c82830536179a063c11b00ea06f407a8131029611442298157018e099a0dec11b001201d400081bd026203ec0a5845108a6168c03d8267021e0702133c0230472168c0f5c1731d59070608d8075037a)) (q (ReplayFast.packedGroup 6 0x63c04680208067003c1314025806a006c03a8025029612c425b80b1001203a404f4025806a006c05d8091006a006c0058009001e01d40508025057200cc6ef4025803602840438025006a011c005808b022a0e9c0b981391cba1a3c03c408b8142021c01a800f0b4e022c15481e9059a0272045c087004a00d4005832105e6023c08c830a810f00d400d800b001e01d40a384bb0296021c045859b0106026c34781e101460b3415482f9123d028e00d80bb006a32f404e40838016002409580830571026e03a801b0976052c01a80bb0123030c787408b80ea12ec0a580bb00161a9c12683a8810f01d400d84bb029600d400f800b0012051c043812b0572020417a81de810f006c03a84bb029600d4007808701220aa2043c329161100d60048001010e040c03a860d010e006c25884b70012000408180bb0069021e00d800900ea022c0758539010d022e03a801b006702c4299803280f7002c0fb8f531b963d42023c01b017601d402384b70296188c35280a10012026c04e810f0016093406a800f0002022c03d81031bbe0aa40358321014501ee03a801b008e12dc0a580a100f5028e0db808d046604e47aa40a1824e002204dc09b197a015a045c0750036011c25b814b00120274087808b024e0024000807b0205022e0058009001e03a407882a91bbe0be461e40478c46006c05d8cd0803700640048585008e006c075808b0c7e028c8ca8cd081170024023801b01d601ee62c80b080f3003c0a38e391ca6393c72f8e511cb206b40b8829b0ef901de00580090116493415c401b801e006c00480790002040c2a28ad88037002403c8001020601dc03a8127181e052c6e7849700f603bc05e80ad065e1f1413b8d35011a11c425a801a80f7002c6e78075029600642c280b5078212b431f80a319a243348cc860b123d01e60048047021e003c07482a905e602ba023c009001e01d404e80470296015c0f4851b025a01ea02bc00900023f82023c09f013a051c15a8473008e1fdc31840478abe003c2c2866b15de0bfc3944019808e006402b800f0e5101664bb896b068a25ba02bc5450a6e016200cc04700f200640058009001e01d42c280a1018219b406680f708fe14fc21a814b095e0da40918dcf00ae033c82b8f8320fa425c14d82ec819f161400c80c10cda03dc23f80a10a7e03340058075029612bc1b48009008e048c6e7800f10b201e402b80cf123e03ec0e7842e81f703dc03a80a10a7e052c00c84af0b9608fc30240cf828e40e45df8f6c80af003c0a3805705ca0214067824b053607547b740f7818202840048075024e18c40a540cd81820284004807501ee049c69780b481830284023807900320024007807501de0c9c13c827b04ee030438380f7024e048c6e7814b08de125c25a8025019a006e0b9801a81ef14fc40d40ef8b0a051c12f80ad0cd5030600780750b0a0c9c13b86430e0d028602380790032002400780750b0a051c00080fb05b61c1c060814b0142206c32180ef04ee0fb2077c2d10141033e5168651146102862c280a08183011c02c80190b0a14cc050c66b048e02da03cc00f00f10166004800f000203f408182db0551011e00480750002016403b8047029602c4299810301230bcc787408580160e0202bc9d913a619444da404780ee016402384ad0161011e24b807700b201d4007831d0e0e0c8400c85850c860214023808d00420ac40a3831f064200840c7800b015e0bec305820a808f0164004831d063e006403a800f0e0e01dc311832105ba002c0688001007e019c15c809105f60c0c00384a70b1208fc02b804701821dd43f3878d11061a34534811f12b1021625780b080ef049400440598012049403a800f063a1c1c00c8075178e0c8400485850002008c321809701f603f429982f3016d008e0048001012a03ec07e8c1913e10066005800900ea051c05d8077004612ec0fa814b01aa006402c818d00fe03dc34e407f8012049c0078147000201fa02cc0230176006468c81b900b218dc03b8075001e1c2404281f5022601d425d814b01aa002c00780750b020fec0778c7706421c9448f407f8552097c4f88102803306e402c863700ee01d400787090046021425d814b03ea02ec0058147049a1a3c1d488e90ba2028c00c807f03c2084c0388721123d021637784e0804701d400780770e12016431b80bb028e16048c980cf097e052c06a80850d1e02840118191040e1b12011c075097e052c00580d523260da42c083fb01de31dc2eb83a50f92008c06b81d50541021606780c5010903de004800f00020be415140ef80ea16040dd86c481ab002c00480010b0238ba042c0590c6e01d406784bf0296003c42c8289232601dc38481b90176002c004814700021604093818d0116021481882c10a0e0c842eb82a907f6137c0814085801600240c6812706d201d40078709028e00042c085a70bfe0a542e581e100e20f2409c80d50a7a14cc0558103051a021472a8f611ea205bc3a04085801600240c68001001616041e4814703c20e041378085028e47ec1e680dd881a214206ac14703c2002c1b480b705fe030c06a905d1fea0f2c0fb83cd029210344ce40d5828e07840078f8d1f1e1c3c2ba40cf80b218dc0dc80a2818f04dc057407f80160024000812b00cd01ee29980b080ef01640048075028e) (q (ReplayFast.packedGroup 6 0x1d61298071195e059a035c16302ca071c122872d1c5601a2033c0c508f648443fd913a80bf0e245f4405980020cf4608847b15ae0e6c1cb92111c06011428a85c702961b1c248813a80a30e2c02840238002008c8c54051a3aa45bc028820d04f20642028c001231647fc3b1848f00a1015e0008b9a808f00042c34035a23a48f2019c16918dd00c63f990df06c230540ad4025992a211a011c49317fe036c02f8dda804300048c5401ba34210346294019800236ac31086f70d1e2b3c0f68c050b5217fc60c82c904fe19b438e8070801f17943258594801700041554009800a0006000800b0b02006401184570792002422f8b790036116c010835306d2051c0f0800f02e600944df89610bf617f40df8132804b075414b400f8016002400c802308be2de4000858108ae0f2422d8369028e07840db800f00360084107919104f209fc07a8381187a08544718a1e8047002c007891f0046006c005814703c20cdc0634023801e002c004814716f21a72007c0190ac2003c39483050036003c1d0401b818a006c00c8561001600240078075028e00042c0802308b6117c22b835300ce0f2401284e5020600cc08a9031027221ec01885fd006900c6005800100ce0d4c1b481470232035c02c91fa804b00642b0800f00ea13940414023803600640048001008e1154011919307d600c411e4023828e00940f0801b001600640238459027215bc22a80230012000402b810300620e440df81410542263202bc14703c200642b0800b001e0fcc48f4047828e00940f0801b001600240008581079200c408180fd006640c404b8089157e484409c85d7006b038c099403180321584007807509c9009600d80190ac2002c004800f00ea00042c08c9d16f2011c22c810307921392011c01b016e008c00c845b08ba00046f0827b0ac2003c2c28147004a40c427083212382097a012c00b028e078400c8561001e009408c85a50d92247a012c00b0411008e00d80b70046002c1b68019028e00042c084ff08be115c818806707920d4c6aa8139004a258445c83cb1372003472a402580160db40a391fb079a0acc14b840d06ee28da011c01b016e00640058561001e051c09b81e10046096c394891e8047051c005813703c200642b0800f1656247a00dc0190016002400781470246029c09280a9003613fc0118ad10d39008e00c8561001e1614440401b8152002409280a7003215840078585110200240928123028e077400580a906da029c00c800f15a2006c0118f6d1ede3d84387891f14de116c1e340238012048c05380a9028e04940ee800f15a2008a00dc01b0047002c1b680190002160448f838103aa116c22b89d9137e271c1e583c9082a196484f401b80160db400c80010b02247c1c0845b08ae0f240db824b1f1a073c1e5401980360314018800b006a009400d8019001201d42c2800100d6008c03c814b01aa028402b8103012a043c03b85370c8a19ac6e781ff027201ec8c9859b123d01ee012801900ea16041fd90830bb20504071898c80f3032400d4023803601d45e3803300d600d401884250036028405b8023055e0292035c0350062002c1b6802500360064004800f00ea16140a380010b0212e404c814b012e0354050805701fa02dc019853705e63554818808f0cd60aa409c82cb00f601ac1d183a91a1e166c23d88d90bb20714059406b828e006c8188031001600940358fbb038a1a3c608860b054101ae005803506da009482e8f86806300d400d800900ea00c425c814b024e02dc13d80c3012e015a018c0350b0a009400d8019001600240078075028e000403c84bd02960354093882d016e09ec061824700ae0a8c18e832100ee06ec0358095206204e431f803102b23d6c0e28fba80f3006c03a807906420ca4197807f178d01e68c980250036006400480750b0a051c818808f00f212fc744814b0c8a049c01140798b52002c01a836d004a006c007814703c2182c105815f15a2029c192406b803600642c28e89012a191201ac01b0032002400780750b0a051c00084b3029614fc299853d020603f407a80331bbe0abc04a803500d602143228079206202fc24883070b52182a042c075003612cc0a585330a7e020e0048001047901e603a801b0966052c299853f00120004081803301ea03f4157876280d701d400d84b302960094299853f001200040818033011900d603a801b0966052c299853f001e002400081031bbe00cc012800b006a21fc09c403580ea006c259814b01aa0094299853f001e002400081031bbe14f424781b7006a03d407e809500660abc00c8585028e025c04286451d1200c47b5824b1f4500d603a801b09663722012c01b00160024007807500020094259814b0a7e14cc15c8ddf0205009600d800b001201d40008035004a12fc0a5812b02060ae429b882d0016161409b8672804b00d400d800b001201d42c280250cd6303c0918b790a6e052c0658076804b002c004800100f20094094806a804b01e417d802480f3006c012827b0c06091a023c03300160bd407385bc806b00d4005801b0012003c03a8585024632744168ddf0cd614dc5e34035803601d425f8083029500965c680088037002403a801b006a0094041814b096237ba012c0250036051c05d8035006606442d080350066051c00d80bb004a) (ReplayFast.packedGroup 6 0x2d200dd07103ae103c35582e30036035a09bc1d703c22702099c5ab20b6015c30780f2826317b464c412f882a0b8a096c0b920c903e68958cfc81df064469a40e5865246648d240e1a1e2324a06fd22b017203bc094840f039a03943b0804f01be038489c40e58f66201407291428137105c0eb809a81df48ac05c80ef01f2024c836810120d503e60758129039a024c8368103035e1ec488a814d186e05a474981c31af61014036804d0ec21ecc40281a301cb03941da40ef817203bc09481cd012641ac07c87a90f4e1d9488290f1134e450a077c5ab01d6015c30781cd01261e948aa816901de3a4a095c15502de0fe2094c09320c9049e3108096821b187c0f640b98172043405d8fa6824b00b40104121835e08ea08fc2270ef902e605d80b881eb06b411d40b981ea3ee42d783411daa02d47ea824b017104760b892430237089c3a04119868202b2015c02b001100061ce80c519f20fac0004117805a02f208ac1ad02de25fa086c0930219044e20b82ed0f6a3422086c0f51fd9042e30a8f98820f06bc8ab410581263a4a081c1cd1b1504060b8819681ff41ac07dcefd01d23dda07bc7511df903d61a085af008e183c04980f380fe3bf2078d06d1d2605bc0cb40ef872a45ba075c09320b503a60d68ac081cf11ec00140e387ba0eca06dc1791099035e0e7840d19a615ec18687f90cb2468200dc6570caa006a06ac61904961892044c2e90f2d01fe0d690e480bb103c012403784aa0662012c47b182248441b785228033009401b801918de1c540b481c700fe3e9c7dc8fd706221ec488a805d1f9e01145b88fd280ff097431080971f4e2e0c7e840259faa006403f80891b323e9c7dc8fd31a3e08cc01290f28193304423d8067242211541d48567019249845564089806e02247e58c1123ce0dbc1e78bb51f8d01fe01b833d1f963e9c7ea8fb90c3205f47e880791fa608cc7ee911500fd022601b8fb900ba25b47e7406983b24742020c61f03da0a34020403780d200dc7e14005867e0974002403780323e9c0448037017e035406d8fc681ab02fc7dc8fd701aa08ac1198fd30c3a1a3c5fa90530446352a01bcfcb1f72188435580d71f8e00dc7e880e301b618547e940e38c421a3c0f686f70c82328c6bf40379afa35e404f80371fa5036e41e857b222a31bc0b48189029e398c11583770695035e19f8d8d01623f42034c069011101ee4238747107e215c0ea8c8d1ace105440e406980323f2c7d3807b01ae3f540348fd6818f103467e4069856e01a43d087471abd01a630b85890e1e0adc41f88430f4221cc44680c7038e059c0b1824502d201a432d814f029a12740cd888b0d8213143a640c7856e1d1c18880c70e59035e03d8fa700323f2c7e184ed1faa366c7eb8fb91a3e035c12280d5045a08bc0178d7d1af2095c265870f16b601a4445883f21e62b2c26288730392074c1e8865b093a1f8a06bcbef02cd035614d80d5048a08a43df87c1222a43c40a78d4d062103560b2816702d2071c0a79123062103360c48e2280f73e9c7e586ab019a01ec7ea8fc31af235f47e980d5006e3f4206acfd31f8e3f2c00c86110d6a20fc423910510ae1e847dc823302a2053c0d2816902c6071c20692490bd20f3c1bd407b819a3f2c7ea8fc31f8e01ec7e8840d1f7218648c2407b8c3e07b4146807b0081033e8828d06819b3e9c00c8fcb019a3f547e18fd30c22033c6da8fd0819f3f4c7ea8fb9046616ac30888470af61e845658151029e0f3c0d2816922da17640b2816323d61bfc65640cd80323e9c7e58e2d1f8636347e840cb90120ed200cc0191f6103062498c48813b483c118401980320222022c33d014e479c23d80450b8e380a041c0a3107d006600c80831f96027402f80c0813b3f2c31080971f4e032c7e8809d1f8d032e2878e631fa205bc04c40c7881a3ed2061c1af0f421d1c0a8821d0341021602e8fce8033006404240c19fae023c7e34085810a02fe7eb861b1f71021668f90e88083000c23180848003000402040bd800234a205dc00101e502de000926c816b00048b340b3800236aa058c00122bd02b600091b68153000431940a780022b5a04fc1af013d028e0e7840d0135006600c8088814310340e787cb187d00660418fcb00323f0c7e980a11f8e073c206809b156a3ee2050c0010c423f2c19f915f1fa23ee430a8db4806f0f5c01b87c7220a43dc1a4858307661194233843b0a42453200cc0831f963f0c00c8fa6813f0f5c18b846305ee318c370822b1809006604f8fc7003215647e8401980060064231836f1901027e0008621067e457c7e88db7039e398c0d78d8b224630da04ec1cf081a362c3d9809b90ae37a204ac57b220a02541d94099839e2c048708d8a812f000419e915e812b06bc6288712812305bc921408f839e103404780910d761afc2f5885d0769024620681cf112e068c35c8bd4811f073c879910b0d7a0c32046c1a90029022e1e2822881133f3c02e8fb8810f05346c1879e81073f540418fb0810b319c8e583cf15c9020e3938fb880ff386c0a8407b8c323ee201ac16f006901de0578aa501690016000816717fe124c1fa800500c2150c38840758d1e18748c7807720a60eec246818300ea11bc02240798002379a03bc6db231e14ec1c48163183616a4102918d08a203fc23783f706a1)))) (q (q (ReplayFast.packedGroup 6 0x5b40cac3231e1500765f48c6f04ba00743a240619ff640547718619210101561c5833f06d60da4004806100aa059c055840a804704a40c5802282eb3d940ba8193882a4442058c0b10016403a02dc5ef0549008e0498fed0046064c0e1840500b6407c00581cf160a41ca0c9c0931fda492c8358d85203e05c406f4191907a445487690f1029a301c0cf81691a5a407a0c7c33f1e5a3ca42d58e3680b72eec1ca81c300b638620c1ce2d211105de30a8d272086002c809412d825a21620b9c8a31df9008e0b98093049e05dc7f6901f1eee060c0688022830721648858405038605fe101906a82ef05cc04980d1000a3ddc12788591acd05ce0b98edb02e603440bb900f016200147f2417782e6002c0bb8093203d05de068800482e705cc0b6812d825a405430c8fec825b002c09681759b8e407a096c0871c5a3634077d06d0c32431a072c0e501de04b469a4173a496024c8408efc82db422c30c905082bf002c7fd405b83121cdc055805a80c737e4031836c80b7016c0134147828e0db20aec36b06da108c33f415b8c3601fa0a3cc79028d056614d90e882af075420041498536471a0a3cb930abe10c20a0c2910f2e013a09fc1fd10d904ee1f883ee82670fc40ca412f84b24582096c2851ac9049e43b83e682430fc41fe411b8b56217a076c28701da476419786a482270a6c86c4103853606b414e40f7858a439c16340f5867e02b2058c00b1fda02c480a824b0d56024c07a812f1ea903d60058fed0c3202e404980190052048c77180bd1ff60f648748e3321b902c607a862100160cfc0e7849317fe2fa4202836f01ee3fec6c083d70162404207bc00b024e312480881751cdd03d60058fed200603d47fd8375081a310c5668afd0c2a0f5c23190130006404207ac00b20063fb419e840d001602e43558093003202b47aa82e3048a08840894057884246b2005c10300ae02e485880b901ee024c00c800b0052040c02b80bd210a03d4792411581260062040c2990031019604080648207047407b40858126021207bc0f7020504160d68efc8207015c83540d5805202f204cc171173d01b6206802480af002c02b8029017a015c05c806d0132035407fc16f01f3358c58040d59d3a034475380f51c8d026603680991d1e05bc06a409980da02e407c8e930132419207cce9302de419482d80df858a3bf206bc3cf112101b6036800b00ae035c06f40f5827203c206fc00b00ae00a40108f130016015c0d681230ec6091416940d78246376c3b1847f048a10340e78cd880db02e483f80d70016015c05c8f191bfa380406881ad024603146ed876308fe09145d8816902da05ac8b7801f06de01b41b086350fe2072c8899115007600e40a883e1057e0d1a06bc00b00ae00a401080b92131015e02b80b90032035c0498efd035a037c3768e9281bf419467c83cf1561035e02b80b90032024c4b6905a81ab1b4c77b40a3a4922ed41c3880506de11fc86f80fe813305bc20680f91601015e05c8019249602e400c8057025202e400c809300b3103402c40878c5e365a02bc08700ae02e400c833f020a05bc04c80b10c1e490a04cc093013241b2043c0b901d6006202bc0b90032492c05c80190126015c82d80838386101402ccefd039e0f640d68c2a80af02e400c80930259006e30f80568017006c0418133010e020c005801b01723e4406a8f9b00b23e640518ab481ab020c00d80870c3202e406b8f90810f020c00d80870265028666f8b9f1c71021e041800b12da3e1a041c00b003602e406f86ab0106040c04380a12161021e09090b3010e3a9c08a8f18810f0e74062838d22f5020e005801b0106021c06a80f5024e062c095811b07722b0208dc6d31e4903d686180e91e5503560e686191bae1e9c87887d704063c92050c0e91e31021e85081710236080a041c96d067a0354853862101620484851400b810e3dfc07a80b90036021c7c88083001602847ca400b8c2a18641ac81551f363e6404f8f97001607840f381cf081a2702041c21701063e5209cc1ad026f089c10f829281eb021c07a8f7e826704cc1128227043e313c2b28eca8267085c7ca40f58172006c0438f911f0e0cfc07a860f0162050476483d9043e35d207acec9035a0f646ba821b239503c6423857b0ebe1e843e3910501e1021e00d80b901be021c07a8137039a04cc7924137839a03a43eb87b70f621d743e39105222a03c484240f5839a03d478d813382e217e207ac0e92161021e00d80b901be1aac07a8f19010e040e20782e3039a089411090f2810f02e407a8f191e160734789833f0206391c0b781330772021c79341338162183c8aa40f581ea006a081c1c3072a475469b916e81ff45bc6e891fe81e306b41ec910d02a200f41a6834909e608cc117810909421e2c23540898b56385470883cf0bda2e6200dc0ff003604b405c80df01e20d645a780891ef6073c0d78ed718120f3c1eb8e5319f23dc2044c6ab03ae41b408181af1dae1ecc0ae841107b61d84044804e81e3006c09680f11ee63dec0e781af1b161edc3d89115186e394c2878d831ee103c6096801b017204cc09b850f01e104de8368103035e1ec488a8c371d26040c3db81c3080a360c5218ef68267417c5a78a431df102d688286e4803704b405c80df1eee16ac0aa813306b2103c0f3801b026e) (q (ReplayFast.packedGroup 6 0x6c419482a682cb1bdc30f85ab00d206cc0b3816503b6061c19d8cb318e106ce37b861f21b60cec47a41b1821a1bdc15381b10b56043471485f283631bfc08682c9180903ae09180eb181d063e091818e830706b4797412986463ca2090c121105e2b9a075c7390675032e05390c880c7211c3a38d5080c3018407580b7003213b40028063023204a400880cb20e1046685c801120e503ae0c180611bea006408c80eb245a0a7c03d87b7220a024c5749064830701846fa921d003104660499072817b42a485c8eb506ee0eaa030c029017a018408c814702ba41946c2905082bb004485c8f190c360c8a0a3c15d1fd904760c190c480c3047403040fda0a23bf40c087ef1605018607e8119028e063403041a990b205ec053906c834300dc801411d832a04720ccc1ad1a790656091825d0ec5047601480090682048c08e406189ca15a4030414799da051a0c6c5350319047607e811d1bb5063e38a8c6f0e7207640cc40cb89a20a7c38780cb0f7210142f081c706d233bc2cf816281fb048c0148c0f01fa0b3465182a880cb076403240a78682029a0c2c179173d060e75a88df2191060618d8efc82f7349c839861320dd03360668bbb1c3e15f470c40438086083c5d741439a463584211814282bb004480541478a6a13920a1c15d09120e7a076c6db167e463c811805f17c60d94076406180c23272058c0b1201504ce1e98b3d02660b64219411d8a6613942b3849481971c3c30b84d1019503de1bb8142814700b47a140379fda485407b8ffb023a02ec80580371fca051c05140378176402c7f6811d02b60474062840d1b4605ec09180291bde11fc0c288ed173a01c401b910282f703dc7fd801f182e403a00fc0c51c32062439b825723be007a0adc0c504ba1c546378181173a1d8c09181e2814f16b40534137a2420d2208ec11d026e39bc1bb8bb5028f0f64771413781ee3fea08ec11d023f48747d3411da01603dc7fd81191cde3b8c7aa837700de105c0ea8b9681ef03dc7f640cb853e032a06ac09301aa006207bc0f7023a402c809840d0c2a19f208ec0f700da402a087c25d171903de07b8fec819302b406440f78126045c7d340f58c36405a03cd01702263d5203ac417193101ae8a190e1181901869268b7880372fa4249825d2405005630d8eb480230054771801112da3fec1ec801b237e405200dc0150036004600880151dc6403c05881a8806f130c08780fc802300547f2801104b2405400dc6191dc625b48408ffa802300547f283ad003601840089015002709746378aa7006e1d12008c3ad003600547378ee3036202f40148f5500de0d541b7900f1b1e364406886190af6211c3ac87650e8e0044009827102d205ec0b181c703460134024828f05222fc2030c015075a006c0d8806101ea124c0a34015875a006c00a806b00ea047407f896d1d5901d67418eef035a25b481f81790efa089c5cf406b802a06c403580ff20563bbc1ec81ad0626068410d8d7480d703441d6801b036a3a7430d80f11c8d00560ad80150c1e186c30a806b013a16c403c80971a4e01d4685817901ee06b408f409d877204da035c6150c3601ac03c818f1a62060c0af406b877236bc0358d3104ba05b2035cf0b1b1a3c9a00ac15b00d625b41918f2502f20d5441e809d06de1d5488a8f29002a07cc23d8e20811b0354764406b832a34c40d8808d036e096479583ad003620f42bd911515960f3c0dc8ec90052048c0d98f2d170a01ac0e391f683672f8c8f582591c5a16ac79486a50466414c0a88eed034a06ca0dcc57b15960f3c41e91151a6200fc0dc81131e5906e671685ab1e5208cc0a8814f034a05a42eb816302ca17fc91341b7836e36340ca408d82b602348428d311e4902360bc883d173e02743aa911521fa3c2c0f98783111e0df427d808c836f421c6988f2682b70eb400d81b70c36185430c815b1d66332c75741b7875a006c1918e46836b3a0c0058eb483671bf42ec41b1875a045203cc33f0c5e01e442c415b867e3ac403c8eb48107008c832805182b60144011815b20a23fb477e8751010641aa0adc18b02b505d61ec8a2682b7008c80f9051004636147f640238316006c011900b001642e40ad8f18825b211c67a874702d234b45884023803641fc81d801b00463f2c805812d1f2200a455d412d9e3206b40ea8c930f6244540a8822b046642d438183e321662e1471690b880a3143c0aa80508037062c00d401d844e0894198401b803a006c011812d02ea0f640d481b1202e403c14d81c3080a073c15641b181e221646858d27072a2f840b482c483531d4416a901682eb0b5479641358c36085a096c00b01623b8c0e183d9080a0ec44058747039e447c5cc81a5077217b42d5813522d9007600d801d025a42340aa833f015a47ec5c2415f8c364232096c15f003500760118fc28037007409681a9003605d4823861b21023bba0bac33f1dde0f6431080470b5641040d98a2701ea3d9200dcdc7208a3bbc00d904707b2371c5c29111038e101464e817480370f640be90410b56006c7f290430466467a0d4c01d00463ec20cdc1ad06fd04b600e902a80f706b40d0401d803a01ea07bc18f1e4d01ee0cd812d00f64204771407b8336008c00c80f701ea36347958ec91e4e41e458f83cf18fa01ec20a837f070a3cb20cdcffb003a) (ReplayFast.packedGroup 6 0x397472d8db91cbd018e0bc90ef080241543cd405f835e324c0f280330f6200343cc4017802e3ddc00b800f1d263bf402ac06f035a00ce20b81d50502324a017c7e90fe6012200bc01701263d1a00bc115001e005c0498033005d012620b8cfc805f3b540d681e4802f01240498055182211ec908801707e220640df8ed51c3e01bc0178d1f158901567e982331daa06b40a880e10f3901260498e628067398c1bb8fc280473ac41bb9088801f008c7f68023001e03d403c4023804600cc82d40438e2a097403b40399112491438040338046003c013d0a91e26186c0a4402380c63ddc013806300463614832402380c6009c00780231dfa00cc02f88590645009e0118063001e009c74981d520e63bf407681ad00de067c82881810f661edc18982b70ec21d741e783e320e2012401c906d1a92034c1cc8fb880470194031800f00460d0c021808320d6419407e837d1d25010e007806300ca008c8358efd035a064402a81a88047008c041906b20ca3bf47498179035a327c3be81850f3e1afc05a4023808641ac77e9051004607540cd906d10b210040608e9280d30d6c1bf406580c6003c839406380c6019430d88470e8e474c764406580c6003c7ce406380c6003c0ae4063801e018c32e825910b20dfc0d68f2c80c7197403190c51e5a066c02a88590196349a031c65d00c6062c846406380860754862908d1d6a008c20090c8804f2eec0c48e19072a02ac01391470b4d008e19f85ad07e22bd457380a907dd003e011800f1fd9008e007905b001e3ddc0118e2d001e018c70f906d20a23634832405587c60152031c96d0046062c716800f1d2641b40ab906a8047003c0118f77010e016e4238747020a324a011c621025d00862d5841503aa02240d28c93144e1ecc1e78857026237ea007c00f2006003c7c3800f1e26003c0108023213206b40ba907a80ab075402d4021801e3c4c011800f0042426403180e7035a0152031c8711d46428c8bc88028043008c0078063213204e40104063835a003c02ac055221e331202ac6152149008e00783410126028c7e3401b87e23582007c00f003600447c8401b801e387c7cc86151eaa0c8c764400f80aa003c01180110066051c75380631c5a42cc683875d00363c62031c011028e42d4030c2330c2a03ba00dc3e321e9003e030801b03aa39bc0498fa71a461014771806f009a003c3b38da3108d018605d8e1f00c2185404983231da90186059862f025101560c5801100aa051c75380111e3206b464987b112da445487190b080ab03b40a180848043064c1e783dd0236428a00dc0cd004200b4042400f84b2006a004c36f16e50016004800500c2002451a8147001e38b4043805500220c8c77e4055810e05f48324033a0fe0044828400f8012003c002c0050926043a007c061001228d40078013a1660044836400f8066003c0048061146a004c0088d8d20a1004e85b90650c3204b478c400f801225b40078011006641b4004801100aa3a4c77e80db20d5003e0198061001228d4007808300260184004803304b2003e51a90b300aa42dc753896d216217bc46f817921de0dbc67a879b06d220ec42b8405001d00ce0308009146a051a004c0b700c2068400486210066416c83280cf081a025c82880711df901060018e1508c6035a019c009034202dc0199099008241ec0328615214a018c30a90a5035e0f5c04f80c3214221541ab4065834200cc1918f1280c70194851404180c2188404b8db31a7900ce00481a1016e010401980690c2a018c844840d1e5201c618d83d915c1018e05b81a10012010403140698e2a01840e381d921e603ac040406380ca018a019c061016e0684004804100c641fc0198615216a0196705810d00c100ce42387a100ca42d41198033029d0196001806908c619ec858406380c606642068f0b02ce3c9a031cccb216501060d0800900c2188404b83b91a7900260d080b700c2018c020905b20ca103400480870006118c032817320a10196004860f028a0182004d0650012414406e8efc8013419420690711b8636fc030833d1dfa06b406a906f0d6a43b465c9111189a00243fc90f109ea0f3c1ea8237046a00a41a9819f00320dbc0e981c9099a0d7424087e28083018c0d080610082429c30c8f1301aa443c626404180c6068405b8061008201c40b08087108e1e840b281150af61fe4032416d9a3a34843f040eb9972130c075406580523c2c2068cb919fa130c723812300ca03aa0b2c1ad02a208cc06e908882c301c405b81a100c60104030800308c6058430c816d081a228c795416180c20454001846302ca0354785867b1e49035687690f10dee187c03d8b9f0fae0a340b481c711ea0582038c0b700e20452020c061216e186406a907f008205f685a823301df313478c40418006118c33d90b102ca0102031c1a1016e018c067d05b20ca41b42068efd019e2222031c1a1016e01840319099214e428c30c817c80c7018c0c3818f01de05b406183d71a7d063e030818f218e3214845418f82fa421c06e8f26830f42dc30c884706363c62031c3b900c601c400c8d030f6e43c488290ed0c3203bc795840d1111018e19e90b72166186403180ad00310436086819500d2063a0a2c5ab0289059e067858280e300a419a40699c1601a41dd868f00e20904180410d821a))) (q (ReplayFast.packedGroup 6 0x3c0488eae802f004c0078001002e007e0bd804510b1005e0d7833d020e211c3d08c37002e0114015801e802f0cf401580651ca5004e0078013002e008419e81af004a11ec60891e706de0f3c0118d0b02e2065c017861b20ca3ddc05680bf085636f2017c01b1f39008e0d7883d108e15cc88a88350e8e1b8401190c5012a42c2012c1af02f620f488a802501321dc40a98717042a3bf2012d0c520d636e4860402382e2054c2cc822b0cea191a010d0bf20da04d48644017802e0e7467c922908ee00841ff4017801e005c02291e7079e216401190c720da00d4757402390b2211c3a3883d222a06bc61b8eb5012a3a9a00fc859107a44540d78107186e395a00bc00f02f6005c41e9115186e007c757402188b2475200fce471d623ad45f98ea68027004c05b896d001e0084608837906de005c095811d003e25fc30d8f76804305ec007896d00262cfc05b801f071646bc1b384708027020c4b6800f0232005c0958013029a1df43cf879d05364414878884520ca3bf456a80e2803f007c0108cdf173e3b32010d1570406060a00fc83d222a06bc0838c370141006e19e80c8800b0eb40284003800a000a007c11f001e402c01b81252005003e01b9003075a051a006c3f708ee4842004caf506ca04ec8c7812700120ca4898400995ce0b640904003801e000c01b40078c363cb2001c009000e000c007801b1f2210340388ec88013000c7bb80230229001e001800d1efd000e00f80090b62003c0068003000e055482880391df9007e007802501260064004800d0006007c207802f0c36089c01080330e6e071c0d19139055a179c3d984f50a4a1e5c3f987610096134c187836306be209c2854033844e186c01980431792090c3fa403382b6021a010c15f00420102017c00f0006003400480250126007c089802e803f16c4003815520fe105c00f81d5006642c460b8b85034a2b3430a90b9079e385485a404380424312020c615211100e60d68033992600cc0f287b30f620dd442b911500ea05440a6826b027d0026006800f001200e4020905120da4194207816680830d6c69e80871c3e216201cc06900130274007800d0006009401c8041081e305c41f91850fe642fc004886e8083346c8434039a1661c5c66581af216e3f7488a8cc0804b006c011c003068202147a181890e6e0314029401b8682028a006c01b1eee006c0078023008200e40069065067a010c1ac8b4f0049010e0bd8aeb010d010600780030072008c00d83590082183c19e85ad008d01065a79065018a009402180868073003c0018871003641ac8368017082e1dfa011c05b0037000c007801b004600e4020860f012e33c2020d0ed21e23b240fc8c4d23a634f41198f9d01aa3e6201cc40d075a0d640f388711f2e350c1ef81af037e2f92011c00f00360cf4011921b0c32186c10f82270aca01347964023813a486a00dc023003602ec7c8402d8c3642e2011c01b0046003419e8f190cba066c85c86190c2a039c57590ca8047003c0018871004642c485984170491008e05d801b800621c40424017835e43aa006c02d0659000e0068f77001e003400d80031d26103c828837707563bf2001c0230036003400b800f1d2641441bb80390006015442c80f6807301040bd80f680070d6400180390f5501061bb8359007233f43f890fd026e419200dc00f0082017400d4055814e4192020c00d003601048f383f120c901060068017001e3a4c05d805f20cd00e62028d23171d006e007801b007205ec90d4039801e006c19e803915d6021c90d4039801e006c207800d1d2641b401c8efc8037003400b800f06b2008c00d804120c901260d68efa808300b4099401b80364192011c00d001e3a4c02f906c801b0124011800d002e003c02a804119e203447bf80f11d91010672b80611efe0ddc2068bb500820f5c7cb40618af61fe40638f7e80ab0124006806d001d0126011800d1f22387c7648cf102923e72011c00f0046103c1d6835900aa0184024908d017a3cb2030c00f001a01740114055801e005c0068023081e0344355805d00aa0184020c21f044e159414981a500823c2a02ac6ab00a901862079111108e15ec8f6910b0ece1fe428f84f510de134c025849b0882209409e816d0fc233f46ee405581a20274017c1d5081e44444238cb921b21d9c27a81408047003400b800f0046015401790b90093186c024402f868200bc2d68e3710b201262bd81130ff242340248eb4805f07540178b851d69015602a80612172186c0a48f1880c300b44d04055822e42cc75390b916da018c608847b242208ac8588397238a0292017c1d500be2e148644023801e003400b806f00c2008c02a907f005e3a9a030c35900c200b42718d231ac216bc63984330aba100a037c0e7022e0186859805f1d4d01560018463004641fc6058ea680470d042718d2315d601ca006c00f002e01bc0068f910216395c7cc8233081a15ec62687f9011a33f47bf400d801e015403080230c2a003406e857b0ff20124723400d8c2a08cc2078e9d107a211c2bd91150ece1fe40a7886f02d2003471a81628047003c030840f00aa008c84483ab1e51018602a806f001e41fc85a8ea70c2a03da02ac00f00de01540308615243501365758f2a8097013402581d10f2d015675880551e5101be05d801680cb) (q (ReplayFast.packedGroup 5 0x1e000801110b100060078003000a03fc0088005001e000400a8eb5108e1d1c8e98e468003003c00180050022002c3f788470032186c00381ad043203e400e80011c4a05a46788d0b17c202dc1b78b030011002e0028011001e000c01080f901263cb400381711daa004c062801f107e3c94005800d1d9100460088002800b0014001c0030046003a006c00d1bde0914332801a8047407c01181391ddd008e80f80231ddd002e00190352006001400580268047211c010c7a10e8e37ac10d807a802f185c00b4007800e3bf200fcb430009005600a8e92803b00740024019800605da000c0012119005e002884704960a6c3a387c301162da2002c00f01e6003c00f800b002e05ec42c80191eee001483280a720da065c080816f1a1636dc7494005802e003c00f80191eee0734005907306b200140b7806b0d761afc0ce4019801621646e2835920ca00140b780de802f416c00f80370052005c87690f11dfa3ddc0d69150802f02dc00b801922ae008c02440199eea00847624017807e005c082802b0031005e00580250016005c8e54025835a0092015d0ed21e2002c8e58895161600848344029806e002c00f8efd035a00a467b80e922a21ecc04d8d0a805302dc00580590011009677d808f1e0d008e41f90df21da43c42bd91050eca1fe40e69157081e44bc43792012286446c60687d70356069c02784f50a4a0dcc1b882df04ca34ec69c87e2804320f488a90ed21e215ec882875d035a2e7c42883d9007600f4886807b186e05440b5840700fa036427c82bf0d0a042200fc00120a1006e23f8030800b416c0028e92802f0a34607802902463eac08884e50a66376c0c64013824a020a006c123015d0006000800b001a02e4801896d01610046005800e801b00040058036801300b483240018002055400683f113760cac90891e707de002416c801100260ea2008c00d00020fc48f3817b001e33e40108159004500360078001001a007c01280350022216400b801a802300bc0198039002204d403690a0804b00d460891e706de0f3c01580251a16186c07d402582b2009201cd0b101323c6201ac17b005e00cc09a90c102063c92019cefd013241aa017d0c501323cb2015c119217242a42bf8f9c804b05fc7bb401f801e007c4b6802502b20082012d06520e6023c82d402381223a4a010c07f1e59005e6bb826100ae052a009c0130176019a009c0b7017603140724001801e000401080010026003c0d7802302f6342c608801723cd008e0838023016e3e52011c8470f42041c0d7877102a61c5c10a80b71eed005e1b783cf02e216fa000c0170002004a00bc017003e) (ReplayFast.packedGroup 0 0xe001400780030002211c0108009002e3caa004c0111e59)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40002 : (runProg 6 (evenMask 217) (s40002,get4 s40002 0) p40002).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [63] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h9 h21 h41 h50 h51 h55 h66 h67 h70 h74 h75 h82 h85 h89 h105 h114 h115 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have good : Claims4 f s40002 := ⟨⟨⟨⟨⟨⟨(R u65 Z29 65),Z3660,(R Z7529 u82 82),(R u65 Z29 65)⟩,⟨(R u96 Z1232 96),Z4478,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z1975 u70 70),Z5529,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2882,(R (R Z6603 u41 41) u105 105),Z2882,Z2882⟩⟩,⟨⟨Z385,Z3862,Z7745,Z385⟩,⟨(R u96 Z1451 96),Z4680,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2197,Z5743,Z2197,Z2197⟩,⟨Z3066,Z6810,Z3066,Z3066⟩⟩,⟨⟨(R Z669 u73 73),Z4102,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1606 96),Z5035,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2362 48),Z5914,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3201,(R (R Z6987 u70 70) u89 89),Z3201,Z3201⟩⟩,⟨⟨Z1021,Z4298,Z1021,Z1021⟩,⟨Z1843,Z5333,Z1843,Z1843⟩,⟨(R u113 Z2517 113),Z6328,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3451,Z7132,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3718,(R Z7582 u89 89),(R (R Z189 u66 66) u67 67)⟩,⟨(R u9 Z1266 9),Z4526,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨Z2010,Z5570,Z2010,Z2010⟩,⟨(R u113 Z2930 113),(R (R Z6652 u41 41) u105 105),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3880,(R (R Z7776 u41 41) u105 105),(R u74 (R Z508 u73 73) 74)⟩,⟨Z1489,Z4728,Z1489,Z1489⟩,⟨(R u48 Z2253 48),Z5775,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3099,Z6843,Z3099,Z3099⟩⟩,⟨⟨(R Z749 u11 11),Z4154,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1645 96),Z5108,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2403 48),(R (R Z6003 u41 41) u105 105),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3256,(R Z7014 u70 70),Z3256,Z3256⟩⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4344,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1865,Z5381,Z1865,Z1865⟩,⟨Z2674,(R Z6400 u82 82),Z2674,Z2674⟩,⟨Z3496,Z7160,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z308,Z3769,(R (R Z7613 u41 41) u105 105),Z308⟩,⟨(R u74 Z1352 74),Z4574,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u48 Z2041 48),Z5631,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2994 u114 114),(R Z6721 u70 70),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z590 u11 11),Z4006,(R (R Z7820 u41 41) u105 105),(R Z590 u11 11)⟩,⟨(R u32 Z1532 32),Z4779,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2292,Z5816,Z2292,Z2292⟩,⟨(R Z3127 u53 53),(R (R Z6887 u70 70) u82 82),(R Z3127 u53 53),(R Z3127 u53 53)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4202,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5186,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2435 112),(R Z6068 u70 70),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3320,(R Z7071 u89 89),Z3320,Z3320⟩⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z4392,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨Z1907,Z5417,Z1907,Z1907⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R (R Z6506 u41 41) u89 89) u105 105),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3557,Z7445,Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z342,Z3826,(R Z7703 u89 89),Z342⟩,⟨Z1413,Z4626,Z1413,Z1413⟩,⟨Z2079,Z5692,Z2079,Z2079⟩,⟨Z3031,Z6784,Z3031,Z3031⟩⟩,⟨⟨(R u9 Z631 9),Z4054,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u32 Z1574 32),Z4907,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2337,Z5852,Z2337,Z2337⟩,⟨Z3158,(R (R Z6951 u70 70) u82 82),Z3158,Z3158⟩⟩,⟨⟨(R Z983 u67 67),Z4258,(R Z983 u67 67),(R Z983 u67 67)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5287,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2474 112),(R (R Z6144 u41 41) u105 105),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3384,Z7098,Z3384,Z3384⟩⟩,⟨⟨(R (R Z1197 u85 85) u119 119),Z4432,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z1942,Z5476,Z1942,Z1942⟩,⟨(R u55 Z2797 55),Z6548,(R u55 Z2797 55),(R u55 Z2797 55)⟩,⟨Z3618,(R (R Z7490 u82 82) u89 89),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3668,(R Z7537 u82 82),Z158⟩,⟨(R u96 Z1241 96),Z4490,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1984,Z5541,Z1984,Z1984⟩,⟨(R Z2890 u119 119),Z6620,(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨(R Z400 u70 70),Z3868,(R (R Z7751 u41 41) u105 105),(R Z400 u70 70)⟩,⟨(R u96 Z1458 96),Z4694,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u75 Z2224 75),Z5747,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3075,Z6815,Z3075,Z3075⟩⟩,⟨⟨(R Z694 u10 10),Z4118,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1627 32),Z5055,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2376 112),Z5942,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3208,(R Z6993 u70 70),Z3208,Z3208⟩⟩,⟨⟨Z1025,Z4308,Z1025,Z1025⟩,⟨Z1847,Z5339,Z1847,Z1847⟩,⟨Z2628,(R Z6365 u82 82),Z2628,Z2628⟩,⟨Z3456,Z7139,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3737,Z7589,(R u65 Z231 65)⟩,⟨(R Z1276 u17 17),Z4538,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨Z2021,Z5576,Z2021,Z2021⟩,⟨Z2959,Z6672,Z2959,Z2959⟩⟩,⟨⟨(R u75 Z545 75),Z3885,(R (R Z7781 u41 41) u105 105),(R u75 Z545 75)⟩,⟨(R (R Z1514 u85 85) u89 89),Z4734,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2260 48),Z5782,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3104,Z6857,Z3104,Z3104⟩⟩,⟨⟨Z764,Z4164,Z764,Z764⟩,⟨(R u96 Z1649 96),Z5143,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2407 48),Z6020,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R Z3261 u119 119),(R (R (R Z7019 u41 41) u70 70) u105 105),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R u21 Z1099 21),Z4354,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1869,Z5395,Z1869,Z1869⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R Z6422 u41 41) u105 105),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3505,(R Z7406 u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3793,Z7618,(R (R Z321 u3 3) u5 5)⟩,⟨Z1371,Z4584,Z1371,Z1371⟩,⟨(R u48 Z2048 48),Z5649,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2999,(R Z6725 u70 70),Z2999,Z2999⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z4020,(R (R Z7826 u41 41) u105 105),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u96 Z1546 96),Z4818,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2305,Z5827,Z2305,Z2305⟩,⟨Z3133,(R (R (R Z6894 u41 41) u70 70) u105 105),Z3133,Z3133⟩⟩,⟨⟨Z894,Z4214,Z894,Z894⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5192,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2457 48),(R Z6080 u70 70),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3331,Z7076,Z3331,Z3331⟩⟩,⟨⟨(R u55 (R u21 Z1152 21) 55),Z4400,(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨Z1920,Z5430,Z1920,Z1920⟩,⟨Z2770,(R Z6516 u89 89),Z2770,Z2770⟩,⟨Z3566,Z7460,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z349 u67 67),Z3830,(R Z7711 u89 89),(R Z349 u67 67)⟩,⟨(R u32 Z1420 32),Z4638,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R (R Z2158 u10 10) u41 41),Z5704,(R (R Z2158 u10 10) u41 41),(R (R Z2158 u10 10) u41 41)⟩,⟨Z3044,(R Z6796 u82 82),Z3044,Z3044⟩⟩,⟨⟨Z647,Z4064,Z647,Z647⟩,⟨(R u32 Z1578 32),Z4913,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2344 u105 105),Z5862,(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨Z3166,(R (R Z6957 u70 70) u82 82),Z3166,Z3166⟩⟩,⟨⟨Z989,Z4270,Z989,Z989⟩,⟨(R (R Z1814 u67 67) u115 115),Z5298,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2478 112),Z6159,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3392,Z7102,Z3392,Z3392⟩⟩,⟨⟨Z1201,Z4442,Z1201,Z1201⟩,⟨Z1950,Z5487,Z1950,Z1950⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),Z6568,(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩,⟨Z3633,(R Z7496 u82 82),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3677,(R (R (R Z7547 u41 41) u82 82) u105 105),(R (R Z163 u2 2) u3 3)⟩,⟨(R u96 Z1247 96),Z4502,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u55 Z1991 55),Z5550,(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨(R u49 Z2895 49),(R (R Z6632 u41 41) u105 105),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z405 u70 70),Z3872,Z7760,(R Z405 u70 70)⟩,⟨(R u21 Z1477 21),Z4706,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u75 Z2234 75),Z5751,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3081,(R Z6830 u89 89),Z3081,Z3081⟩⟩,⟨⟨(R u74 Z704 74),Z4132,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u32 Z1632 32),Z5068,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2386 112),Z5972,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3223,(R Z6999 u70 70),Z3223,Z3223⟩⟩,⟨⟨(R Z1037 u82 82),Z4322,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1852,Z5361,Z1852,Z1852⟩,⟨Z2648,(R (R (R Z6375 u41 41) u82 82) u105 105),Z2648,Z2648⟩,⟨Z3463,(R (R Z7145 u41 41) u105 105),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z261,Z3759,Z7594,Z261⟩,⟨Z1314,Z4550,Z1314,Z1314⟩,⟨(R Z2027 u119 119),Z5583,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2973,Z6704,Z2973,Z2973⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z3978,(R (R Z7797 u41 41) u105 105),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R (R Z1518 u85 85) u89 89),Z4740,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2274 112),Z5792,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3109,(R (R Z6866 u41 41) u105 105),Z3109,Z3109⟩⟩,⟨⟨(R u75 Z768 75),Z4178,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u96 Z1653 96),Z5160,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2411 48),(R Z6032 u70 70),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7024 u70 70),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u21 Z1104 21),Z4366,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5405,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2734,Z6429,Z2734,Z2734⟩,⟨Z3517,(R (R Z7416 u41 41) u105 105),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z328,Z3810,(R (R (R Z7690 u41 41) u89 89) u105 105),Z328⟩,⟨(R u75 Z1394 75),Z4598,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u112 Z2064 112),Z5668,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3006,Z6735,Z3006,Z3006⟩⟩,⟨⟨Z618,Z4034,Z7834,Z618⟩,⟨(R u96 Z1556 96),Z4863,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2315,Z5833,Z2315,Z2315⟩,⟨Z3147,(R (R Z6932 u70 70) u82 82),Z3147,Z3147⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4230,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R Z1759 u114 114),Z5217,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2461 48),(R Z6100 u70 70),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3339,(R Z7086 u82 82),Z3339,Z3339⟩⟩,⟨⟨(R u21 Z1162 21),Z4408,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1925,Z5441,Z1925,Z1925⟩,⟨Z2780,(R Z6532 u89 89),Z2780,Z2780⟩,⟨Z3579,(R (R Z7469 u41 41) u105 105),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z356,Z3849,(R (R (R Z7716 u41 41) u89 89) u105 105),Z356⟩,⟨(R u32 Z1430 32),Z4650,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u74 Z2177 74),Z5715,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R Z3050 u115 115),(R Z6800 u82 82),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z654,Z4074,Z654,Z654⟩,⟨(R u32 Z1582 32),Z4923,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2348,Z5866,Z2348,Z2348⟩,⟨Z3181,(R Z6965 u70 70),Z3181,Z3181⟩⟩,⟨⟨Z993,Z4280,Z993,Z993⟩,⟨Z1819,Z5305,Z1819,Z1819⟩,⟨(R u112 Z2482 112),Z6312,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3397,(R Z7118 u89 89),Z3397,Z3397⟩⟩,⟨⟨(R u32 Z1210 32),Z4452,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1956,Z5501,Z1956,Z1956⟩,⟨(R u55 Z2843 55),(R (R Z6576 u41 41) u105 105),(R u55 Z2843 55),(R u55 Z2843 55)⟩,⟨Z3642,(R (R Z7517 u82 82) u89 89),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨Z185,Z3710,(R Z7552 u82 82),Z185⟩,⟨Z1258,Z4514,Z1258,Z1258⟩,⟨(R u55 Z1997 55),Z5562,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R u49 Z2908 49),(R (R Z6644 u41 41) u105 105),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u74 Z501 74),Z3876,(R (R Z7769 u41 41) u105 105),(R u74 Z501 74)⟩,⟨(R u21 Z1483 21),Z4718,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2243 48),Z5764,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3088,Z6839,Z3088,Z3088⟩⟩,⟨⟨Z740,Z4142,Z740,Z740⟩,⟨(R u32 Z1639 32),Z5091,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2390 112),Z5996,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3234,(R (R (R Z7009 u41 41) u70 70) u105 105),Z3234,Z3234⟩⟩,⟨⟨(R Z1041 u82 82),Z4334,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1857,Z5372,Z1857,Z1857⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6384 u82 82),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3488,(R (R Z7155 u41 41) u105 105),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3763,Z7603,(R (R Z268 u2 2) u5 5)⟩,⟨(R Z1328 u10 10),Z4560,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u48 Z2032 48),Z5603,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2985,(R Z6713 u70 70),Z2985,Z2985⟩⟩,⟨⟨Z565,Z3994,(R (R Z7802 u41 41) u105 105),Z565⟩,⟨(R u32 Z1522 32),Z4771,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2281 112),Z5809,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3117,Z6871,Z3117,Z3117⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4188,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1657 96),Z5177,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2431 112),(R (R Z6057 u70 70) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7030 u70 70),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1121,Z4382,Z1121,Z1121⟩,⟨Z1900,Z5410,Z1900,Z1900⟩,⟨Z2754,(R Z6496 u89 89),Z2754,Z2754⟩,⟨Z3525,(R (R (R Z7437 u41 41) u89 89) u105 105),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z335,Z3821,(R Z7697 u89 89),Z335⟩,⟨Z1404,Z4614,Z1404,Z1404⟩,⟨(R u112 Z2071 112),Z5681,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3018,Z6742,Z3018,Z3018⟩⟩,⟨⟨(R u9 Z624 9),Z4044,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1560 96),Z4902,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2330,Z5842,Z2330,Z2330⟩,⟨Z3154,(R Z6945 u70 70),Z3154,Z3154⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4242,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1765,Z5266,Z1765,Z1765⟩,⟨(R u48 Z2467 48),Z6120,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3357,(R Z7090 u82 82),Z3357,Z3357⟩⟩,⟨⟨Z1180,Z4418,Z1180,Z1180⟩,⟨Z1931,Z5464,Z1931,Z1931⟩,⟨(R Z2785 u114 114),Z6540,(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3614,Z7480,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z374,Z3858,(R Z7731 u89 89),Z374⟩,⟨(R u96 Z1444 96),Z4662,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2181 74),Z5728,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3055,(R Z6805 u82 82),Z3055,Z3055⟩⟩,⟨⟨Z664,Z4086,Z664,Z664⟩,⟨(R u96 Z1602 96),Z4945,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2352 48),Z5870,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3190,(R (R Z6983 u70 70) u89 89),Z3190,Z3190⟩⟩,⟨⟨Z1005,Z4288,Z1005,Z1005⟩,⟨Z1824,Z5311,Z1824,Z1824⟩,⟨(R u112 Z2487 112),(R (R Z6321 u41 41) u105 105),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3434,(R Z7122 u89 89),Z3434,Z3434⟩⟩,⟨⟨(R u32 Z1218 32),Z4466,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1971,Z5508,Z1971,Z1971⟩,⟨Z2853,Z6596,Z2853,Z2853⟩,⟨Z3649,(R Z7523 u82 82),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3661,(R (R (R Z7532 u41 41) u82 82) u105 105),(R u65 Z30 65)⟩,⟨(R u96 Z1235 96),Z4482,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z1976 u70 70),Z5534,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨Z2885,(R (R Z6604 u41 41) u105 105),Z2885,Z2885⟩⟩,⟨⟨Z386,Z3863,Z7747,Z386⟩,⟨(R u96 Z1452 96),Z4682,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R Z2212 u11 11) u41 41),Z5744,(R (R Z2212 u11 11) u41 41),(R (R Z2212 u11 11) u41 41)⟩,⟨Z3067,(R (R Z6811 u41 41) u105 105),Z3067,Z3067⟩⟩,⟨⟨(R Z670 u73 73),Z4106,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1607 96),Z5041,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2363 48),Z5922,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3202,(R (R Z6989 u70 70) u89 89),Z3202,Z3202⟩⟩,⟨⟨Z1022,Z4300,Z1022,Z1022⟩,⟨Z1844,Z5336,Z1844,Z1844⟩,⟨(R u113 Z2518 113),Z6332,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3452,Z7135,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3719,(R Z7583 u89 89),(R (R Z190 u66 66) u67 67)⟩,⟨Z1267,Z4530,Z1267,Z1267⟩,⟨Z2014,Z5571,Z2014,Z2014⟩,⟨Z2946,Z6656,Z2946,Z2946⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3881,(R (R Z7777 u41 41) u105 105),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1502,Z4730,Z1502,Z1502⟩,⟨(R u48 Z2254 48),Z5776,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3100,(R (R Z6849 u41 41) u105 105),Z3100,Z3100⟩⟩,⟨⟨(R u75 Z761 75),Z4158,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1646 96),Z5113,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2404 48),Z6005,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R Z3258 u119 119),(R Z7015 u70 70),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4346,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1866,Z5390,Z1866,Z1866⟩,⟨(R (R Z2675 u114 114) u115 115),Z6412,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3498,Z7170,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z309,Z3771,(R (R Z7615 u41 41) u105 105),Z309⟩,⟨(R (R Z1355 u82 82) u89 89),Z4576,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u48 Z2044 48),Z5637,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2996 u114 114),(R Z6722 u70 70),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R Z591 u10 10),Z4010,(R (R Z7821 u41 41) u105 105),(R Z591 u10 10)⟩,⟨(R u32 Z1533 32),Z4782,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2295,Z5824,Z2295,Z2295⟩,⟨(R Z3130 u53 53),(R Z6888 u70 70),(R Z3130 u53 53),(R Z3130 u53 53)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4206,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1712,Z5188,Z1712,Z1712⟩,⟨(R u112 Z2436 112),(R Z6072 u70 70),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3322,Z7073,Z3322,Z3322⟩⟩,⟨⟨(R (R (R Z1146 u70 70) u82 82) u85 85),Z4394,(R (R (R Z1146 u70 70) u82 82) u85 85),(R (R (R Z1146 u70 70) u82 82) u85 85)⟩,⟨Z1911,Z5423,Z1911,Z1911⟩,⟨Z2762,(R (R (R Z6507 u41 41) u89 89) u105 105),Z2762,Z2762⟩,⟨Z3561,(R (R Z7446 u41 41) u105 105),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z346,Z3827,(R Z7704 u89 89),Z346⟩,⟨(R u32 Z1414 32),Z4630,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2136,Z5697,Z2136,Z2136⟩,⟨Z3032,(R (R Z6786 u41 41) u105 105),Z3032,Z3032⟩⟩,⟨⟨Z634,Z4056,Z634,Z634⟩,⟨(R u32 Z1575 32),Z4910,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2341,Z5857,Z2341,Z2341⟩,⟨Z3163,(R (R (R (R Z6952 u41 41) u70 70) u82 82) u105 105),Z3163,Z3163⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4260,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5291,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2475 112),Z6148,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3385,Z7099,Z3385,Z3385⟩⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z4434,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1943,Z5480,Z1943,Z1943⟩,⟨(R u55 Z2807 55),Z6552,(R u55 Z2807 55),(R u55 Z2807 55)⟩,⟨Z3619,(R Z7491 u82 82),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3670,(R (R (R Z7539 u41 41) u82 82) u105 105),Z159⟩,⟨(R u96 Z1242 96),Z4494,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1988,Z5543,Z1988,Z1988⟩,⟨(R Z2891 u119 119),Z6624,(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨(R Z401 u70 70),Z3869,(R (R Z7752 u41 41) u105 105),(R Z401 u70 70)⟩,⟨Z1463,Z4696,Z1463,Z1463⟩,⟨(R u75 Z2225 75),Z5748,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3077,Z6816,Z3077,Z3077⟩⟩,⟨⟨Z695,Z4122,Z695,Z695⟩,⟨(R u32 Z1628 32),Z5056,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2377 112),Z5946,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3210,(R (R (R Z6994 u41 41) u70 70) u105 105),Z3210,Z3210⟩⟩,⟨⟨Z1034,Z4310,Z1034,Z1034⟩,⟨Z1848,Z5353,Z1848,Z1848⟩,⟨Z2645,(R Z6368 u82 82),Z2645,Z2645⟩,⟨Z3458,Z7140,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3741,(R (R Z7590 u41 41) u105 105),(R u65 Z233 65)⟩,⟨Z1307,Z4540,Z1307,Z1307⟩,⟨(R Z2024 u119 119),Z5579,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2962,Z6680,Z2962,Z2962⟩⟩,⟨⟨(R u75 Z548 75),Z3886,Z7782,(R u75 Z548 75)⟩,⟨(R Z1515 u89 89),Z4736,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2261 48),Z5785,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3105,Z6858,Z3105,Z3105⟩⟩,⟨⟨Z765,Z4166,Z765,Z765⟩,⟨(R u96 Z1650 96),Z5146,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2408 48),Z6022,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R Z3262 u119 119),(R (R (R Z7020 u41 41) u70 70) u105 105),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R u21 Z1100 21),Z4358,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1870,Z5396,Z1870,Z1870⟩,⟨(R u113 Z2712 113),(R (R Z6424 u41 41) u105 105),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3506,(R Z7408 u82 82),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3794,Z7621,(R (R Z322 u3 3) u5 5)⟩,⟨Z1375,Z4586,Z1375,Z1375⟩,⟨(R u48 Z2050 48),Z5652,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3000,(R Z6726 u70 70),Z3000,Z3000⟩⟩,⟨⟨(R u75 Z600 75),Z4022,(R (R Z7830 u41 41) u105 105),(R u75 Z600 75)⟩,⟨(R u96 Z1547 96),Z4825,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2309,Z5830,Z2309,Z2309⟩,⟨Z3134,(R Z6895 u70 70),Z3134,Z3134⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4218,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5203,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2458 48),(R Z6084 u70 70),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3333,Z7081,Z3333,Z3333⟩⟩,⟨⟨(R u21 Z1159 21),Z4402,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1922,Z5432,Z1922,Z1922⟩,⟨Z2774,(R Z6524 u89 89),Z2774,Z2774⟩,⟨Z3569,(R (R Z7461 u41 41) u105 105),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R Z352 u67 67),Z3831,(R (R (R Z7712 u41 41) u89 89) u105 105),(R Z352 u67 67)⟩,⟨(R u32 Z1424 32),Z4642,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R (R Z2159 u10 10) u41 41),Z5706,(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,⟨(R Z3046 u115 115),(R Z6797 u82 82),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z648,Z4066,Z648,Z648⟩,⟨(R u32 Z1579 32),Z4915,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2345,Z5863,Z2345,Z2345⟩,⟨Z3167,(R (R Z6958 u70 70) u82 82),Z3167,Z3167⟩⟩,⟨⟨Z990,Z4274,Z990,Z990⟩,⟨(R (R Z1815 u67 67) u115 115),Z5302,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2479 112),Z6160,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3393,Z7104,Z3393,Z3393⟩⟩,⟨⟨(R u32 Z1203 32),Z4444,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1951,Z5491,Z1951,Z1951⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),Z6569,(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩,⟨Z3635,(R (R Z7513 u82 82) u89 89),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3680,(R (R (R Z7549 u41 41) u82 82) u105 105),(R (R Z164 u2 2) u3 3)⟩,⟨Z1250,Z4506,Z1250,Z1250⟩,⟨Z1992,Z5555,Z1992,Z1992⟩,⟨(R u49 Z2898 49),(R (R Z6634 u41 41) u105 105),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z3873,Z7761,(R u9 (R u1 Z423 1) 9)⟩,⟨Z1479,Z4710,Z1479,Z1479⟩,⟨(R u75 Z2235 75),Z5752,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3082,(R (R (R Z6832 u41 41) u89 89) u105 105),Z3082,Z3082⟩⟩,⟨⟨(R u74 Z716 74),Z4134,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u32 Z1634 32),Z5072,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2387 112),(R Z5973 u82 82),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3224,(R (R (R Z7002 u41 41) u70 70) u105 105),Z3224,Z3224⟩⟩,⟨⟨(R Z1038 u82 82),Z4326,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1853,Z5362,Z1853,Z1853⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R (R Z6376 u41 41) u82 82) u105 105),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3464,Z7147,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z262,Z3760,Z7595,Z262⟩,⟨Z1316,Z4554,Z1316,Z1316⟩,⟨(R Z2028 u119 119),Z5585,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2978,Z6708,Z2978,Z2978⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z3982,(R (R Z7798 u41 41) u105 105),(R u75 (R Z561 u73 73) 75)⟩,⟨Z1519,Z4741,Z1519,Z1519⟩,⟨(R u112 Z2275 112),Z5794,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3111,(R (R Z6867 u41 41) u105 105),Z3111,Z3111⟩⟩,⟨⟨Z774,Z4182,Z774,Z774⟩,⟨(R u96 Z1654 96),Z5163,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2428 112),(R Z6041 u70 70),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7025 u70 70),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u21 Z1105 21),Z4370,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5407,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2748,Z6432,Z2748,Z2748⟩,⟨Z3519,Z7422,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z329,Z3813,(R Z7691 u89 89),Z329⟩,⟨Z1395,Z4602,Z1395,Z1395⟩,⟨(R u112 Z2065 112),Z5669,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3009,(R Z6737 u89 89),Z3009,Z3009⟩⟩,⟨⟨(R u9 Z619 9),Z4036,Z7847,(R u9 Z619 9)⟩,⟨(R u96 Z1557 96),Z4882,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2318 u41 41),Z5834,(R Z2318 u41 41),(R Z2318 u41 41)⟩,⟨Z3151,(R (R Z6935 u70 70) u89 89),Z3151,Z3151⟩⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z4234,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨(R (R Z1761 u66 66) u114 114),Z5242,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u48 Z2464 48),Z6111,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3341,(R Z7087 u82 82),Z3341,Z3341⟩⟩,⟨⟨(R u55 (R u21 Z1163 21) 55),Z4410,(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨Z1927,Z5453,Z1927,Z1927⟩,⟨(R Z2781 u114 114),Z6533,(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3589,(R (R Z7471 u41 41) u105 105),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z357,Z3852,(R (R (R Z7717 u41 41) u89 89) u105 105),Z357⟩,⟨(R u32 Z1431 32),Z4654,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2178 74),Z5716,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R Z3051 u115 115),(R Z6801 u82 82),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z658,Z4078,Z658,Z658⟩,⟨(R u96 Z1599 96),Z4926,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2349 48),Z5867,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3182,(R Z6966 u70 70),Z3182,Z3182⟩⟩,⟨⟨Z996,Z4282,Z996,Z996⟩,⟨Z1820,Z5306,Z1820,Z1820⟩,⟨(R u112 Z2483 112),Z6315,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3399,(R Z7119 u89 89),Z3399,Z3399⟩⟩,⟨⟨(R u32 Z1212 32),Z4454,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1958,Z5502,Z1958,Z1958⟩,⟨(R u55 Z2846 55),Z6580,(R u55 Z2846 55),(R u55 Z2846 55)⟩,⟨Z3644,(R (R Z7520 u82 82) u89 89),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨Z186,Z3713,(R Z7555 u82 82),Z186⟩,⟨(R u9 Z1260 9),Z4516,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨Z1999,Z5563,Z1999,Z1999⟩,⟨(R u49 Z2911 49),(R (R Z6645 u41 41) u105 105),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u74 Z504 74),Z3877,Z7771,(R u74 Z504 74)⟩,⟨(R u21 Z1484 21),Z4720,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2247 48),Z5765,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3092,Z6840,Z3092,Z3092⟩⟩,⟨⟨(R Z746 u11 11),Z4146,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u32 Z1642 32),Z5100,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2399,Z6000,Z2399,Z2399⟩,⟨Z3249,(R Z7010 u70 70),Z3249,Z3249⟩⟩,⟨⟨(R u21 Z1044 21),Z4336,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1858,Z5374,Z1858,Z1858⟩,⟨Z2671,(R Z6392 u82 82),Z2671,Z2671⟩,⟨Z3489,(R (R Z7156 u41 41) u105 105),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3764,(R (R Z7605 u41 41) u105 105),(R (R Z270 u2 2) u5 5)⟩,⟨(R Z1330 u10 10),Z4562,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2035 48),Z5609,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2988,(R (R Z6717 u70 70) u82 82),Z2988,Z2988⟩⟩,⟨⟨(R (R Z586 u10 10) u11 11),Z3996,Z7809,(R (R Z586 u10 10) u11 11)⟩,⟨(R u32 Z1523 32),Z4773,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2285 112),Z5811,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3118,Z6872,Z3118,Z3118⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4190,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1658 96),Z5183,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2432 112),(R (R Z6059 u70 70) u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7034 u70 70),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R (R Z1142 u70 70) u82 82) u85 85),Z4384,(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,⟨Z1901,Z5411,Z1901,Z1901⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6500 u89 89),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3528,(R Z7439 u89 89),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z336,Z3823,(R (R (R Z7698 u41 41) u89 89) u105 105),Z336⟩,⟨(R u75 Z1405 75),Z4618,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u112 Z2073 112),Z5684,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3021 u51 51),Z6743,(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨(R u9 Z625 9),Z4046,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1561 96),Z4903,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2331,Z5846,Z2331,Z2331⟩,⟨Z3155,(R (R (R Z6948 u70 70) u82 82) u89 89),Z3155,Z3155⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4246,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1770,Z5267,Z1770,Z1770⟩,⟨(R u48 Z2471 48),(R Z6127 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3372,(R Z7092 u82 82),Z3372,Z3372⟩⟩,⟨⟨Z1191,Z4422,Z1191,Z1191⟩,⟨Z1932,Z5469,Z1932,Z1932⟩,⟨(R Z2786 u114 114),(R (R Z6542 u41 41) u105 105),(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3615,Z7482,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z377,Z3859,(R (R Z7734 u41 41) u105 105),Z377⟩,⟨(R u96 Z1445 96),Z4666,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u74 Z2182 74),Z5730,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3056,(R Z6807 u89 89),Z3056,Z3056⟩⟩,⟨⟨(R Z665 u73 73),Z4090,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1603 96),Z4971,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2359 48),Z5871,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3191,(R (R Z6984 u70 70) u89 89),Z3191,Z3191⟩⟩,⟨⟨Z1008,Z4290,Z1008,Z1008⟩,⟨Z1828,Z5312,Z1828,Z1828⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R Z6322 u41 41) u105 105),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩,⟨Z3436,(R Z7123 u89 89),Z3436,Z3436⟩⟩,⟨⟨(R u32 Z1219 32),Z4470,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z1972 u70 70),Z5511,(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨Z2866,Z6600,Z2866,Z2866⟩,⟨Z3651,(R (R (R Z7524 u41 41) u82 82) u105 105),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z3663,(R Z7533 u82 82),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨(R u96 Z1236 96),Z4484,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1977,Z5537,Z1977,Z1977⟩,⟨(R Z2887 u119 119),Z6608,(R Z2887 u119 119),(R Z2887 u119 119)⟩⟩,⟨⟨Z389,Z3864,(R (R Z7748 u41 41) u105 105),Z389⟩,⟨(R u96 Z1456 96),Z4686,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2214 u11 11),Z5745,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3068,Z6812,Z3068,Z3068⟩⟩,⟨⟨Z671,Z4110,Z671,Z671⟩,⟨(R u96 Z1608 96),Z5047,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2364 48),(R (R Z5926 u41 41) u105 105),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3205,(R (R Z6990 u70 70) u89 89),Z3205,Z3205⟩⟩,⟨⟨Z1023,Z4302,Z1023,Z1023⟩,⟨Z1845,Z5337,Z1845,Z1845⟩,⟨(R u113 Z2519 113),Z6348,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3454,Z7137,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3733,(R Z7585 u89 89),(R (R Z191 u66 66) u67 67)⟩,⟨(R u9 Z1270 9),Z4534,(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨Z2016,Z5574,Z2016,Z2016⟩,⟨Z2947,Z6664,Z2947,Z2947⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3882,(R (R Z7779 u41 41) u105 105),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1508,Z4732,Z1508,Z1508⟩,⟨(R u48 Z2255 48),Z5779,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3101,Z6850,Z3101,Z3101⟩⟩,⟨⟨(R u75 Z762 75),Z4160,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u96 Z1647 96),Z5114,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2405 48),Z6007,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R Z3259 u119 119),(R (R (R Z7016 u41 41) u70 70) u105 105),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z1095,Z4350,Z1095,Z1095⟩,⟨Z1867,Z5393,Z1867,Z1867⟩,⟨(R (R Z2676 u114 114) u115 115),Z6416,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3500,(R (R Z7400 u82 82) u89 89),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z310,Z3773,(R (R Z7616 u41 41) u105 105),Z310⟩,⟨Z1360,Z4578,Z1360,Z1360⟩,⟨(R u48 Z2045 48),Z5643,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2997 u114 114),(R Z6723 u70 70),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z4014,(R (R Z7822 u41 41) u105 105),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u32 Z1534 32),Z4802,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2303,Z5825,Z2303,Z2303⟩,⟨(R Z3131 u53 53),(R (R Z6890 u70 70) u89 89),(R Z3131 u53 53),(R Z3131 u53 53)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4210,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1723,Z5189,Z1723,Z1723⟩,⟨(R u112 Z2437 112),(R (R (R Z6074 u41 41) u70 70) u105 105),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3326,Z7074,Z3326,Z3326⟩⟩,⟨⟨(R (R Z1147 u70 70) u82 82),Z4396,(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨Z1913,Z5427,Z1913,Z1913⟩,⟨Z2764,(R (R (R Z6508 u41 41) u89 89) u105 105),Z2764,Z2764⟩,⟨Z3563,Z7448,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z347 u67 67),Z3828,(R (R (R Z7705 u41 41) u89 89) u105 105),(R Z347 u67 67)⟩,⟨(R u32 Z1418 32),Z4634,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2150,Z5701,Z2150,Z2150⟩,⟨Z3035,(R Z6793 u82 82),Z3035,Z3035⟩⟩,⟨⟨(R u9 Z637 9),Z4058,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u32 Z1576 32),Z4911,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2342 u105 105),Z5859,(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3164,(R (R Z6953 u70 70) u82 82),Z3164,Z3164⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4262,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1796,Z5293,Z1796,Z1796⟩,⟨(R u112 Z2476 112),Z6149,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3388,(R (R Z7100 u41 41) u105 105),Z3388,Z3388⟩⟩,⟨⟨(R Z1199 u119 119),Z4436,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1945,Z5484,Z1945,Z1945⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),Z6560,(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩,⟨Z3620,(R (R (R Z7494 u41 41) u82 82) u105 105),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3672,(R Z7541 u82 82),Z160⟩,⟨(R u96 Z1244 96),Z4498,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u55 Z1989 55),Z5547,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨Z2892,Z6628,Z2892,Z2892⟩⟩,⟨⟨(R Z403 u70 70),Z3870,(R (R Z7753 u41 41) u105 105),(R Z403 u70 70)⟩,⟨Z1466,Z4698,Z1466,Z1466⟩,⟨Z2232,Z5749,Z2232,Z2232⟩,⟨Z3078,Z6817,Z3078,Z3078⟩⟩,⟨⟨(R Z697 u10 10),Z4126,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1629 32),Z5058,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2378 112),(R Z5955 u70 70),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3211,(R Z6996 u70 70),Z3211,Z3211⟩⟩,⟨⟨Z1035,Z4314,Z1035,Z1035⟩,⟨Z1850,Z5359,Z1850,Z1850⟩,⟨Z2646,(R Z6372 u82 82),Z2646,Z2646⟩,⟨Z3460,Z7143,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3756,Z7591,(R u65 Z238 65)⟩,⟨Z1309,Z4542,Z1309,Z1309⟩,⟨Z2025,Z5581,Z2025,Z2025⟩,⟨Z2965,Z6684,Z2965,Z2965⟩⟩,⟨⟨(R u75 Z557 75),Z3974,Z7784,(R u75 Z557 75)⟩,⟨(R Z1516 u85 85),Z4737,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2269 112),Z5787,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3106,(R (R Z6863 u41 41) u105 105),Z3106,Z3106⟩⟩,⟨⟨Z766,Z4170,Z766,Z766⟩,⟨(R u96 Z1651 96),Z5147,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2409 48),Z6024,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3264,(R (R (R Z7021 u41 41) u70 70) u105 105),Z3264,Z3264⟩⟩,⟨⟨(R u21 Z1101 21),Z4362,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1871,Z5402,Z1871,Z1871⟩,⟨(R u113 Z2713 113),Z6425,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3510,(R Z7410 u82 82),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3795,(R Z7688 u89 89),(R (R Z323 u3 3) u5 5)⟩,⟨(R Z1383 u11 11),Z4590,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u112 Z2058 112),Z5658,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3002,Z6733,Z3002,Z3002⟩⟩,⟨⟨(R u75 Z601 75),Z4026,(R (R Z7831 u41 41) u105 105),(R u75 Z601 75)⟩,⟨(R u96 Z1548 96),Z4848,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2310,Z5831,Z2310,Z2310⟩,⟨Z3135,(R Z6896 u70 70),Z3135,Z3135⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4222,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5206,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2459 48),(R Z6092 u70 70),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3335,(R Z7082 u82 82),Z3335,Z3335⟩⟩,⟨⟨(R u21 Z1160 21),Z4404,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1923,Z5436,Z1923,Z1923⟩,⟨Z2775,(R Z6528 u89 89),Z2775,Z2775⟩,⟨Z3572,Z7463,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z353,Z3832,(R (R (R Z7713 u41 41) u89 89) u105 105),Z353⟩,⟨(R u32 Z1425 32),Z4644,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2162 u10 10),Z5707,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z3047 u115 115),(R Z6798 u82 82),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z652,Z4068,Z652,Z652⟩,⟨(R u32 Z1580 32),Z4916,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2346 u105 105),Z5864,(R Z2346 u105 105),(R Z2346 u105 105)⟩,⟨Z3179,(R Z6963 u70 70),Z3179,Z3179⟩⟩,⟨⟨Z991,Z4276,Z991,Z991⟩,⟨(R (R Z1817 u67 67) u115 115),Z5303,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2480 112),(R Z6307 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3394,Z7105,Z3394,Z3394⟩⟩,⟨⟨(R u32 Z1206 32),Z4446,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1953,Z5492,Z1953,Z1953⟩,⟨Z2840,Z6572,Z2840,Z2840⟩,⟨Z3639,(R (R (R (R Z7515 u41 41) u82 82) u89 89) u105 105),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3684,(R (R (R Z7550 u41 41) u82 82) u105 105),(R (R Z165 u2 2) u3 3)⟩,⟨Z1255,Z4510,Z1255,Z1255⟩,⟨(R u55 Z1993 55),Z5557,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u49 Z2902 49),(R (R Z6636 u41 41) u105 105),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u74 Z497 74),Z3874,Z7762,(R u74 Z497 74)⟩,⟨(R u21 Z1480 21),Z4714,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R Z2236 u105 105),Z5757,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3086,(R Z6833 u89 89),Z3086,Z3086⟩⟩,⟨⟨(R Z721 u70 70),Z4136,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u32 Z1636 32),Z5083,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2388 112),Z5977,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u55 Z3228 55),(R Z7004 u70 70),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨(R Z1039 u82 82),Z4330,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1854,Z5368,Z1854,Z1854⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6377 u82 82),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3465,(R (R Z7152 u41 41) u105 105),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z263,Z3761,(R (R Z7598 u41 41) u105 105),Z263⟩,⟨Z1322,Z4556,Z1322,Z1322⟩,⟨(R Z2029 u119 119),Z5586,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2982,Z6710,Z2982,Z2982⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z3986,(R (R Z7800 u41 41) u105 105),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u32 Z1520 32),Z4767,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2279 112),Z5800,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3112,(R (R Z6868 u41 41) u105 105),Z3112,Z3112⟩⟩,⟨⟨Z777,Z4184,Z777,Z777⟩,⟨(R u96 Z1655 96),Z5170,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2429 112),(R (R Z6048 u70 70) u82 82),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7028 u70 70),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1112,Z4374,Z1112,Z1112⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5408,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2749,Z6440,Z2749,Z2749⟩,⟨Z3521,(R Z7435 u89 89),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z330,Z3817,(R Z7692 u89 89),Z330⟩,⟨(R u75 Z1396 75),Z4606,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u112 Z2067 112),Z5671,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3012,Z6739,Z3012,Z3012⟩⟩,⟨⟨Z621,Z4038,Z621,Z621⟩,⟨(R u96 Z1558 96),Z4888,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2319,Z5836,Z2319,Z2319⟩,⟨Z3152,(R (R (R Z6939 u41 41) u70 70) u105 105),Z3152,Z3152⟩⟩,⟨⟨Z936,Z4236,Z936,Z936⟩,⟨(R (R Z1762 u66 66) u114 114),Z5253,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u48 Z2465 48),Z6112,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3351,(R (R (R Z7088 u41 41) u82 82) u105 105),Z3351,Z3351⟩⟩,⟨⟨(R u55 (R u21 Z1164 21) 55),Z4414,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨Z1928,Z5459,Z1928,Z1928⟩,⟨(R Z2782 u114 114),Z6535,(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3591,(R (R Z7472 u41 41) u105 105),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z359,Z3854,(R Z7721 u89 89),Z359⟩,⟨(R u32 Z1432 32),Z4658,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2179,Z5720,Z2179,Z2179⟩,⟨Z3052,(R Z6803 u82 82),Z3052,Z3052⟩⟩,⟨⟨Z659,Z4080,Z659,Z659⟩,⟨(R u96 Z1600 96),Z4927,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2350 48),Z5868,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3184,(R Z6969 u70 70),Z3184,Z3184⟩⟩,⟨⟨Z999,Z4284,Z999,Z999⟩,⟨Z1821,Z5308,Z1821,Z1821⟩,⟨(R u112 Z2484 112),Z6316,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3432,(R Z7120 u89 89),Z3432,Z3432⟩⟩,⟨⟨(R u32 Z1215 32),Z4458,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1962,Z5505,Z1962,Z1962⟩,⟨(R u55 Z2847 55),Z6584,(R u55 Z2847 55),(R u55 Z2847 55)⟩,⟨Z3645,(R (R Z7521 u82 82) u89 89),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨Z187,Z3715,(R Z7560 u82 82),Z187⟩,⟨Z1261,Z4518,Z1261,Z1261⟩,⟨Z2004,Z5564,Z2004,Z2004⟩,⟨(R u113 Z2921 113),(R (R Z6646 u41 41) u105 105),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3878,Z7773,(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1485,Z4722,Z1485,Z1485⟩,⟨(R u48 Z2248 48),Z5767,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3093,(R (R Z6841 u41 41) u105 105),Z3093,Z3093⟩⟩,⟨⟨(R Z747 u11 11),Z4150,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1643 96),Z5101,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2401,(R (R Z6001 u41 41) u105 105),Z2401,Z2401⟩,⟨Z3250,(R Z7011 u70 70),Z3250,Z3250⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4338,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1860,Z5376,Z1860,Z1860⟩,⟨Z2672,(R Z6396 u82 82),Z2672,Z2672⟩,⟨Z3491,(R (R Z7157 u41 41) u105 105),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3765,Z7607,(R (R Z272 u2 2) u5 5)⟩,⟨(R Z1333 u10 10),Z4566,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2038 48),Z5611,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2991,(R Z6718 u70 70),Z2991,Z2991⟩⟩,⟨⟨(R (R Z587 u10 10) u11 11),Z3998,Z7811,(R (R Z587 u10 10) u11 11)⟩,⟨(R u32 Z1530 32),Z4775,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2286 112),Z5812,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3121,Z6873,Z3121,Z3121⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4194,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5184,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2433 112),(R Z6062 u70 70),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7068 u82 82),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z4386,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1905,Z5414,Z1905,Z1905⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6504 u89 89),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3533,(R Z7442 u89 89),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z340,Z3824,(R Z7699 u89 89),Z340⟩,⟨(R u75 Z1406 75),Z4622,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u112 Z2074 112),Z5685,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3023 u51 51),Z6745,(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨Z628,Z4050,Z628,Z628⟩,⟨Z1572,Z4904,Z1572,Z1572⟩,⟨Z2335,Z5849,Z2335,Z2335⟩,⟨Z3156,(R (R Z6949 u70 70) u82 82),Z3156,Z3156⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4250,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5272,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2472 112),Z6136,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3378,(R Z7096 u89 89),Z3378,Z3378⟩⟩,⟨⟨(R Z1195 u85 85),Z4426,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1934,Z5471,Z1934,Z1934⟩,⟨(R u55 Z2795 55),(R (R Z6543 u41 41) u105 105),(R u55 Z2795 55),(R u55 Z2795 55)⟩,⟨Z3616,Z7486,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z378,Z3860,Z7739,Z378⟩,⟨(R u96 Z1446 96),Z4670,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2183 u105 105),Z5731,(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨Z3060,Z6808,Z3060,Z3060⟩⟩,⟨⟨(R Z666 u73 73),Z4094,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1604 96),Z5001,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2360 48),Z5872,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3192,(R (R (R (R Z6985 u41 41) u70 70) u89 89) u105 105),Z3192,Z3192⟩⟩,⟨⟨Z1009,Z4294,Z1009,Z1009⟩,⟨Z1834,Z5330,Z1834,Z1834⟩,⟨(R u113 Z2515 113),(R (R Z6323 u41 41) u105 105),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3437,Z7129,Z3437,Z3437⟩⟩,⟨⟨(R u32 Z1221 32),Z4474,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z1973 u70 70),Z5525,(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨Z2878,(R (R Z6601 u41 41) u105 105),Z2878,Z2878⟩,⟨Z3656,(R Z7525 u82 82),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3665,(R Z7534 u82 82),Z141⟩,⟨(R u96 Z1238 96),Z4486,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1978,Z5540,Z1978,Z1978⟩,⟨(R Z2888 u119 119),Z6612,(R Z2888 u119 119),(R Z2888 u119 119)⟩⟩,⟨⟨Z398,Z3866,(R (R Z7749 u41 41) u105 105),Z398⟩,⟨(R u96 Z1457 96),Z4690,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2223,Z5746,Z2223,Z2223⟩,⟨Z3074,Z6813,Z3074,Z3074⟩⟩,⟨⟨Z680,Z4114,Z680,Z680⟩,⟨Z1624,Z5053,Z1624,Z1624⟩,⟨(R u112 Z2375 112),Z5930,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3207,(R (R Z6991 u70 70) u89 89),Z3207,Z3207⟩⟩,⟨⟨Z1024,Z4306,Z1024,Z1024⟩,⟨Z1846,Z5338,Z1846,Z1846⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R Z6349 u82 82),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,⟨Z3455,(R (R Z7138 u41 41) u105 105),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3735,(R Z7586 u89 89),(R Z192 u67 67)⟩,⟨(R u9 Z1273 9),Z4536,(R u9 Z1273 9),(R u9 Z1273 9)⟩,⟨Z2018,Z5575,Z2018,Z2018⟩,⟨Z2958,Z6668,Z2958,Z2958⟩⟩,⟨⟨(R u75 Z544 75),Z3883,(R (R Z7780 u41 41) u105 105),(R u75 Z544 75)⟩,⟨(R (R Z1513 u85 85) u89 89),Z4733,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2259 48),Z5781,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3103,(R (R Z6856 u41 41) u105 105),Z3103,Z3103⟩⟩,⟨⟨(R u75 Z763 75),Z4162,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u96 Z1648 96),Z5137,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2406 48),Z6008,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3260,(R (R (R Z7017 u41 41) u70 70) u105 105),Z3260,Z3260⟩⟩,⟨⟨(R u21 Z1096 21),Z4352,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1868,Z5394,Z1868,Z1868⟩,⟨(R (R Z2677 u114 114) u115 115),Z6420,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3501,(R (R (R Z7404 u41 41) u82 82) u105 105),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z320,Z3774,(R (R Z7617 u41 41) u105 105),Z320⟩,⟨Z1362,Z4582,Z1362,Z1362⟩,⟨(R u48 Z2047 48),Z5646,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2998 u114 114),(R (R (R Z6724 u41 41) u70 70) u105 105),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z4018,(R (R Z7825 u41 41) u105 105),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u32 Z1535 32),Z4812,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2304,Z5826,Z2304,Z2304⟩,⟨Z3132,(R Z6892 u70 70),Z3132,Z3132⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4212,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5191,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2456 48),(R (R (R Z6076 u41 41) u70 70) u105 105),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3328,(R (R Z7075 u41 41) u105 105),Z3328,Z3328⟩⟩,⟨⟨Z1148,Z4398,Z1148,Z1148⟩,⟨Z1918,Z5429,Z1918,Z1918⟩,⟨Z2768,(R Z6512 u89 89),Z2768,Z2768⟩,⟨Z3564,(R (R Z7454 u41 41) u105 105),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z348 u67 67),Z3829,(R Z7707 u89 89),(R Z348 u67 67)⟩,⟨(R u32 Z1419 32),Z4636,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2153,Z5702,Z2153,Z2153⟩,⟨Z3041,(R (R Z6795 u82 82) u89 89),Z3041,Z3041⟩⟩,⟨⟨Z646,Z4062,Z646,Z646⟩,⟨(R u32 Z1577 32),Z4912,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2343 u105 105),Z5861,(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨Z3165,(R (R Z6954 u70 70) u82 82),Z3165,Z3165⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4266,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R Z1813 u67 67),Z5297,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u112 Z2477 112),Z6152,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3390,Z7101,Z3390,Z3390⟩⟩,⟨⟨(R (R Z1200 u85 85) u119 119),Z4438,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z1948,Z5486,Z1948,Z1948⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),Z6564,(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩,⟨Z3632,(R Z7495 u82 82),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3675,(R (R (R Z7546 u41 41) u82 82) u105 105),Z161⟩,⟨(R u96 Z1245 96),Z4500,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1990,Z5548,Z1990,Z1990⟩,⟨Z2893,(R (R Z6630 u41 41) u105 105),Z2893,Z2893⟩⟩,⟨⟨Z404,Z3871,Z7757,Z404⟩,⟨(R u21 Z1471 21),Z4702,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u75 Z2233 75),Z5750,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3080,(R Z6829 u89 89),Z3080,Z3080⟩⟩,⟨⟨(R u74 Z703 74),Z4130,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1631 32),Z5062,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2385 112),(R Z5956 u70 70),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u55 Z3222 55),(R Z6998 u70 70),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨(R Z1036 u82 82),Z4318,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1851,Z5360,Z1851,Z1851⟩,⟨Z2647,(R (R (R Z6373 u41 41) u82 82) u105 105),Z2647,Z2647⟩,⟨Z3462,Z7144,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z3758,Z7592,(R (R Z244 u70 70) u85 85)⟩,⟨Z1312,Z4546,Z1312,Z1312⟩,⟨(R Z2026 u119 119),Z5582,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R Z2970 u50 50),Z6688,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z3976,Z7785,(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R (R Z1517 u85 85) u89 89),Z4738,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2273 112),Z5788,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3108,(R (R Z6864 u41 41) u105 105),Z3108,Z3108⟩⟩,⟨⟨(R u75 Z767 75),Z4174,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1652 96),Z5158,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2410 48),Z6026,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7022 u70 70),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u21 Z1102 21),Z4364,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1873,Z5404,Z1873,Z1873⟩,⟨(R u113 Z2724 113),Z6428,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3515,(R Z7412 u89 89),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3800,(R Z7689 u89 89),(R (R Z326 u3 3) u5 5)⟩,⟨(R Z1385 u11 11),Z4594,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u112 Z2061 112),Z5662,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3005,(R Z6734 u82 82),Z3005,Z3005⟩⟩,⟨⟨(R u74 Z605 74),Z4030,(R (R Z7832 u41 41) u105 105),(R u74 Z605 74)⟩,⟨(R u96 Z1549 96),Z4854,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2311,Z5832,Z2311,Z2311⟩,⟨Z3141,(R Z6899 u70 70),Z3141,Z3141⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4226,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1749,Z5211,Z1749,Z1749⟩,⟨(R u48 Z2460 48),(R Z6096 u70 70),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3337,(R (R Z7084 u82 82) u89 89),Z3337,Z3337⟩⟩,⟨⟨(R u55 (R u21 Z1161 21) 55),Z4406,(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨Z1924,Z5440,Z1924,Z1924⟩,⟨Z2776,(R Z6529 u89 89),Z2776,Z2776⟩,⟨Z3575,(R (R Z7468 u41 41) u105 105),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z354,Z3843,(R (R (R Z7715 u41 41) u89 89) u105 105),Z354⟩,⟨(R u32 Z1426 32),Z4646,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2176,Z5712,Z2176,Z2176⟩,⟨(R Z3049 u115 115),(R (R (R Z6799 u41 41) u82 82) u105 105),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z653,Z4070,Z653,Z653⟩,⟨(R u32 Z1581 32),Z4922,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2347 u105 105),Z5865,(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨Z3180,(R (R (R Z6964 u41 41) u70 70) u105 105),Z3180,Z3180⟩⟩,⟨⟨Z992,Z4278,Z992,Z992⟩,⟨Z1818,Z5304,Z1818,Z1818⟩,⟨(R u112 Z2481 112),(R Z6308 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3395,Z7106,Z3395,Z3395⟩⟩,⟨⟨(R u32 Z1209 32),Z4450,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1955,Z5499,Z1955,Z1955⟩,⟨(R u55 Z2841 55),(R (R Z6574 u41 41) u105 105),(R u55 Z2841 55),(R u55 Z2841 55)⟩,⟨Z3641,(R (R Z7516 u82 82) u89 89),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z3708,(R (R (R Z7551 u41 41) u82 82) u105 105),Z184⟩,⟨(R u9 Z1257 9),Z4512,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R u55 Z1996 55),Z5561,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u49 Z2904 49),(R (R Z6642 u41 41) u105 105),(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨(R u74 Z498 74),Z3875,Z7768,(R u74 Z498 74)⟩,⟨(R u21 Z1481 21),Z4716,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2242,Z5759,Z2242,Z2242⟩,⟨Z3087,(R Z6837 u89 89),Z3087,Z3087⟩⟩,⟨⟨Z724,Z4138,Z724,Z724⟩,⟨(R u32 Z1637 32),Z5087,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2389 112),Z5992,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u55 Z3229 55),(R Z7007 u70 70),(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨Z1040,Z4332,Z1040,Z1040⟩,⟨Z1856,Z5371,Z1856,Z1856⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6380 u82 82),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3467,(R (R Z7153 u41 41) u105 105),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z267,Z3762,Z7599,Z267⟩,⟨Z1325,Z4558,Z1325,Z1325⟩,⟨Z2030,Z5597,Z2030,Z2030⟩,⟨Z2984,Z6712,Z2984,Z2984⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z3990,(R (R Z7801 u41 41) u105 105),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u32 Z1521 32),Z4769,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2280 112),Z5807,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3115,Z6869,Z3115,Z3115⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4186,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1656 96),Z5176,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2430 112),(R Z6052 u70 70),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7029 u70 70),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1114,Z4378,Z1114,Z1114⟩,⟨Z1899,Z5409,Z1899,Z1899⟩,⟨Z2750,Z6448,Z2750,Z2750⟩,⟨Z3524,(R Z7436 u89 89),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z334,Z3820,(R Z7695 u89 89),Z334⟩,⟨(R u75 Z1403 75),Z4610,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u112 Z2070 112),Z5680,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3015,(R (R Z6741 u41 41) u105 105),Z3015,Z3015⟩⟩,⟨⟨Z622,Z4042,Z622,Z622⟩,⟨(R u96 Z1559 96),Z4900,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2329,Z5837,Z2329,Z2329⟩,⟨Z3153,(R Z6941 u70 70),Z3153,Z3153⟩⟩,⟨⟨Z941,Z4238,Z941,Z941⟩,⟨(R (R Z1763 u66 66) u114 114),Z5263,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u48 Z2466 48),(R Z6115 u82 82),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3352,(R Z7089 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u55 Z1167 55),Z4416,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z1930,Z5463,Z1930,Z1930⟩,⟨(R Z2783 u114 114),Z6536,(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3613,(R (R Z7473 u41 41) u105 105),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z360,Z3855,(R Z7726 u89 89),Z360⟩,⟨(R u96 Z1440 96),Z4660,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u74 Z2180 74),Z5727,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3054,(R Z6804 u82 82),Z3054,Z3054⟩⟩,⟨⟨Z660,Z4082,Z660,Z660⟩,⟨(R u96 Z1601 96),Z4932,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2351 48),Z5869,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3189,(R (R Z6982 u70 70) u89 89),Z3189,Z3189⟩⟩,⟨⟨Z1001,Z4286,Z1001,Z1001⟩,⟨Z1822,Z5309,Z1822,Z1822⟩,⟨(R u112 Z2485 112),Z6320,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3433,(R (R (R Z7121 u41 41) u89 89) u105 105),Z3433,Z3433⟩⟩,⟨⟨(R u32 Z1216 32),Z4462,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1967,Z5506,Z1967,Z1967⟩,⟨Z2852,Z6592,Z2852,Z2852⟩,⟨Z3647,(R Z7522 u82 82),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3716,(R (R (R Z7581 u41 41) u89 89) u105 105),(R (R Z188 u66 66) u67 67)⟩,⟨(R u9 Z1264 9),Z4522,(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨Z2007,Z5565,Z2007,Z2007⟩,⟨(R u113 Z2924 113),(R (R Z6648 u41 41) u105 105),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3879,Z7774,(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u21 Z1486 21),Z4726,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2249 48),Z5773,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3094,Z6842,Z3094,Z3094⟩⟩,⟨⟨Z748,Z4152,Z748,Z748⟩,⟨(R u96 Z1644 96),Z5107,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2402 48),(R (R Z6002 u41 41) u105 105),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3253,(R Z7013 u70 70),Z3253,Z3253⟩⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4342,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1863,Z5377,Z1863,Z1863⟩,⟨Z2673,(R Z6398 u82 82),Z2673,Z2673⟩,⟨Z3495,Z7158,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z300,Z3767,(R (R Z7612 u41 41) u105 105),Z300⟩,⟨(R u74 Z1349 74),Z4570,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u48 Z2039 48),Z5628,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2993 u114 114),(R (R Z6720 u70 70) u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4002,(R (R Z7818 u41 41) u105 105),(R (R Z588 u10 10) u11 11)⟩,⟨(R u32 Z1531 32),Z4777,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2287 112),Z5813,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3124,(R Z6886 u70 70),Z3124,Z3124⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4198,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5185,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2434 112),(R Z6064 u70 70),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3318,Z7069,Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z1144 u70 70) u82 82) u85 85),Z4390,(R (R (R Z1144 u70 70) u82 82) u85 85),(R (R (R Z1144 u70 70) u82 82) u85 85)⟩,⟨Z1906,Z5416,Z1906,Z1906⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R (R Z6505 u41 41) u89 89) u105 105),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3553,(R Z7443 u89 89),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z341,Z3825,(R Z7700 u89 89),Z341⟩,⟨(R Z1408 u89 89),Z4624,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2076 112),Z5686,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3025 u51 51),Z6747,(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨(R u9 Z630 9),Z4052,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u32 Z1573 32),Z4906,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2336,Z5851,Z2336,Z2336⟩,⟨Z3157,(R (R Z6950 u70 70) u82 82),Z3157,Z3157⟩⟩,⟨⟨Z967,Z4254,Z967,Z967⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5280,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2473 112),Z6140,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3380,Z7097,Z3380,Z3380⟩⟩,⟨⟨(R (R Z1196 u85 85) u119 119),Z4430,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z1937,Z5473,Z1937,Z1937⟩,⟨(R u55 Z2796 55),(R (R Z6544 u41 41) u105 105),(R u55 Z2796 55),(R u55 Z2796 55)⟩,⟨Z3617,Z7487,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z379,Z3861,(R (R Z7741 u41 41) u105 105),Z379⟩,⟨(R u96 Z1450 96),Z4678,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2189,Z5733,Z2189,Z2189⟩,⟨Z3061,Z6809,Z3061,Z3061⟩⟩,⟨⟨(R Z667 u73 73),Z4098,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1605 96),Z5007,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2361 48),(R Z5879 u70 70),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3193,(R (R Z6986 u70 70) u89 89),Z3193,Z3193⟩⟩,⟨⟨Z1014,Z4296,Z1014,Z1014⟩,⟨Z1840,Z5332,Z1840,Z1840⟩,⟨(R u113 Z2516 113),(R (R Z6324 u41 41) u105 105),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3439,(R (R Z7130 u41 41) u105 105),Z3439,Z3439⟩⟩,⟨⟨(R u96 Z1229 96),Z4476,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z1974 u70 70),Z5526,(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨Z2879,(R (R Z6602 u41 41) u105 105),Z2879,Z2879⟩,⟨Z3658,(R Z7526 u82 82),Z3658,Z3658⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40002 ok40002)
