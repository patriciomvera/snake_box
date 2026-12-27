import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s21263 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 1044913185855160334) (lf 1204363) (lf 1204363)) (node (lf 94905178124558541550665754) (lf 1099005860212703268) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1117024664621449416) (lf 927836092177694764)) (node (node (lf 46731190542357) (lf 945837291111497748) (lf 46731190542357) (lf 46731190542357)) (node (lf 1026932878649893058) (lf 1098989367538040882) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 9298276040562678857908) (lf 6641539521041959993372)) (node (node (lf 29140078370853) (lf 135247849373718) (lf 29140078370853) (lf 29140078370853)) (lf 130855776895118) (lf 140204511707326) (lf 107760797122598)) (node (node (lf 16174686381) (lf 1044919782925025306) (lf 16174686381) (lf 16174686381)) (lf 8120901719) (lf 3424633) (lf 1098955282677383180))) (node (node (node (lf 11275534480) (lf 8781532962685419290638) (lf 11275534480) (lf 11275534480)) (node (lf 12685107381) (lf 891820483057057830) (lf 12685107381) (lf 12685107381)) (lf 1957999) (lf 1135002774548742190)) (node (node (lf 47832447000599) (lf 9002893894868871446548) (lf 47832447000599) (lf 47832447000599)) (node (lf 12101532535098593321028) (lf 8781695121958818873412) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 66528440393833) (lf 8043735266125826129950)) (node (node (lf 10920940896786848227364) (lf 1098986069003108374) (lf 10920940896786848227364) (lf 10920940896786848227364)) (lf 133605092909203) (lf 3375389) (lf 666609713080860684)) (node (node (lf 64324987297813) (lf 7748542322750639390746) (lf 64324987297813) (lf 64324987297813)) (lf 16846119115) (lf 927848735286345744) (lf 666610812726706190))) (node (node (node (lf 41784394874893) (lf 81366276554772) (lf 41784394874893) (lf 41784394874893)) (node (lf 12819325087) (lf 1044946171204288550) (lf 12819325087) (lf 12819325087)) (lf 1144045712696787118) (lf 918836589504331834)) (node (node (lf 120407060603027) (lf 9224470996535902896148) (lf 120407060603027) (lf 120407060603027)) (lf 8043708269824413548682) (lf 69827243499579) (lf 9371783759039157452854)) (node (node (lf 12617883788) (lf 1126015363751493654) (lf 12617883788) (lf 12617883788)) (lf 14295916741) (lf 3408193) (lf 1125976880844029964)) (node (node (lf 65424633258007) (lf 135247849373732) (lf 65424633258007) (lf 65424633258007)) (lf 1679517) (lf 783715955829489692) (lf 909805195020648462))) (node (node (node (lf 927828394321764490) (lf 7453178241490100633620) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1614019) (lf 1126034055449444390) (lf 1614019) (lf 1614019)) (lf 68727597867061) (lf 963886881576763476)) (node (node (lf 10537361549) (lf 108856349065238) (lf 10537361549) (lf 10537361549)) (lf 1695823) (lf 8389615677) (lf 107760797122582)) (node (node (lf 130853696299150) (lf 1107970178647621658) (lf 130853696299150) (lf 130853696299150)) (lf 52232641470487) (lf 3391835) (lf 1098955282677268492)) (node (node (lf 12416639129) (lf 945864778902454308) (lf 12416639129) (lf 12416639129)) (lf 1990819) (lf 837759151492251678) (lf 9076491716680959082510)))) (node (node (node (node (lf 1597587) (lf 1125977980355788814) (lf 1597587) (lf 1597587)) (node (lf 137451571470490) (lf 1126030756914511908) (lf 137451571470490) (lf 137451571470490)) (lf 16846282987) (lf 1080958479508570156)) (node (node (lf 46182978256917) (lf 1107966880112754708) (lf 46182978256917) (lf 46182978256917)) (node (lf 5302198343) (lf 1098993765584617522) (lf 5302198343) (lf 5302198343)) (lf 69277286588502) (lf 9297996768450533867548)) (node (node (lf 3490021413) (lf 111055640870934) (lf 3490021413) (lf 3490021413)) (lf 5436448841) (lf 1056889) (lf 134148203528225)) (node (node (lf 32439284441139) (lf 7453367395972985421850) (lf 32439284441139) (lf 32439284441139)) (lf 5973385241) (lf 3391869) (lf 8560172032700990390284))) (node (node (node (lf 9597722763) (lf 7748524301755060109326) (lf 9597722763) (lf 9597722763)) (node (lf 16980091061) (lf 1071964470836232230) (lf 16980091061) (lf 16980091061)) (lf 69826438094895) (lf 900818892459933748)) (node (node (lf 10330573028833030774806) (lf 8560181044298291658772) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 15638012101) (lf 9224281872839343685702) (lf 15638012101) (lf 15638012101)) (lf 113643749955258445950812216) (lf 7822230229749414133804)) (node (node (lf 475180) (lf 945864778902454294) (lf 475180) (lf 475180)) (lf 8929206034056095482002) (lf 3490077) (lf 7453151215494289850380)) (node (node (lf 103366442524820) (lf 9224281848650087874586) (lf 103366442524820) (lf 103366442524820)) (lf 120410684874907) (lf 1134996725959720976) (lf 7748299121773691174926))) (node (node (node (lf 774704907479523466) (lf 891794094777614356) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 17114325175) (lf 1126010965704917030) (lf 17114325175) (lf 17114325175)) (lf 111225898279995991730552880) (lf 1080966176089964602)) (node (node (lf 8043618172539944263818) (lf 882790193923571734) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 1679437) (lf 140204713140459) (lf 666610812391161870)) (node (node (lf 7449485359) (lf 1108019656671526934) (lf 7449485359) (lf 7449485359)) (lf 117112149942421) (lf 3522881) (lf 7231817308207136849932)) (node (node (lf 135252682408119) (lf 111055640870948) (lf 135252682408119) (lf 135252682408119)) (lf 6376087583) (lf 837759151358033948) (lf 1098956382188781582))) (node (node (node (lf 10035244966473436872716) (lf 882786895388770324) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 1613893) (lf 1071964470836232242) (lf 1613893) (lf 1613893)) (lf 68177774944308) (lf 1135023665269669972)) (node (node (lf 17044242358287) (lf 130849265975318) (lf 17044242358287) (lf 17044242358287)) (lf 61028197556295) (lf 2089087) (lf 84664945745946)) (node (node (lf 3288719377) (lf 891797393312628762) (lf 3288719377) (lf 3288719377)) (lf 65427317907527) (lf 3408225) (lf 891789696731234316)) (node (node (lf 16711622837) (lf 1126008766681628708) (lf 16711622837) (lf 16711622837)) (lf 16443547845) (lf 981874339568369694) (lf 882783596853886990)))) (node (node (node (node (lf 581647) (lf 945833992576712718) (lf 581647) (lf 581647)) (node (lf 4094124077) (lf 108856349179942) (lf 4094124077) (lf 4094124077)) (lf 8389533773) (lf 810743601377476654)) (node (node (lf 99516339658901) (lf 909808493555761172) (lf 99516339658901) (lf 99516339658901)) (node (lf 118211393167559) (lf 1126034055449444402) (lf 118211393167559) (lf 118211393167559)) (lf 140204444672215) (lf 8043591150937750011934)) (node (node (lf 3691372583) (lf 134148203626518) (lf 3691372583) (lf 3691372583)) (lf 50033618231379) (lf 3514795) (lf 639588115450806284)) (node (node (lf 1482805) (lf 9224254827052323602458) (lf 1482805) (lf 1482805)) (lf 67626072694859) (lf 3383707) (lf 7748542315054057996300))) (node (node (node (lf 13624270987) (lf 9224263827654508593166) (lf 13624270987) (lf 13624270987)) (node (lf 4228341815) (lf 909835981346619430) (lf 4228341815) (lf 4228341815)) (lf 140203907735759) (lf 1080962877555081268)) (node (node (lf 1269787) (lf 7748542319452104507412) (lf 1269787) (lf 1269787)) (node (lf 49483258363979) (lf 9076897073632771997770) (lf 49483258363979) (lf 49483258363979)) (lf 136905708437736) (lf 9150539918246993887276)) (node (node (lf 3020201997) (lf 1126008766681628694) (lf 3020201997) (lf 3020201997)) (lf 48933972369429) (lf 3359023) (lf 76968230043660)) (node (node (lf 1499191) (lf 3355754532) (lf 1499191) (lf 1499191)) (lf 1794261) (lf 837759151089598488) (lf 9076464695083194810382))) (node (node (node (lf 1171471) (lf 1071938082556788756) (lf 1171471) (lf 1171471)) (node (lf 96718788214909369626001440) (lf 1108000964973576230) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 16577896691) (lf 981894680869027912)) (node (node (lf 15944730714125) (lf 1044919782924828694) (lf 15944730714125) (lf 15944730714125)) (lf 5167996941) (lf 9372081034555501134042) (lf 78073983025166)) (node (node (lf 7449600047) (lf 84665751076890) (lf 7449600047) (lf 7449600047)) (lf 16443416725) (lf 3457353) (lf 9224065668171392303116)) (node (node (lf 3825655861) (lf 134148203626532) (lf 3825655861) (lf 3825655861)) (lf 1925349) (lf 954852741669879836) (lf 693632410490978318))) (node (node (node (lf 97316511015053) (lf 1044916484390027284) (lf 97316511015053) (lf 97316511015053)) (node (lf 5637734469) (lf 909835981346619442) (lf 5637734469) (lf 5637734469)) (lf 139104933028021) (lf 1117012565295038554)) (node (node (lf 10671571086) (lf 3355754518) (lf 10671571086) (lf 10671571086)) (lf 61028197523471) (lf 115457138711704186097745982) (lf 8657354788)) (node (node (lf 7583703081) (lf 1071941381091803162) (lf 7583703081) (lf 7583703081)) (lf 135804116164807) (lf 3514795) (lf 1071933684510408716)) (node (node (lf 1531963) (lf 1098989367538040868) (lf 1531963) (lf 1531963)) (lf 62129453998121) (lf 954855490918711336) (lf 1044913185855143950)))) (node (node (node (node (lf 1179981587828359182) (lf 1125977980355887118) (lf 1179981587828359182) (lf 1179981587828359182)) (node (lf 8389107765) (lf 130849266090022) (lf 8389107765) (lf 8389107765)) (lf 8322416716) (lf 963877534318641198)) (node (node (lf 954862087250813074) (lf 1098959680723894292) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 117661570228418) (lf 9002920942854914785348) (lf 117661570228418) (lf 117661570228418)) (lf 1144050661371822294) (lf 9150404802561591132190)) (node (node (lf 57727112241189) (lf 909834881834975254) (lf 57727112241189) (lf 57727112241189)) (lf 6040502355) (lf 3440913) (lf 8559928838321111941132)) (node (node (lf 64324987412517) (lf 8781541976481743814682) (lf 64324987412517) (lf 64324987412517)) (lf 12765696389844703002650) (lf 878297594512916496) (lf 9224470992137856385036))) (node (node (node (lf 24740957921293) (lf 8781596013080202592270) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228309039) (lf 1098987168514752550) (lf 4228309039) (lf 4228309039)) (lf 1144046262788374734) (lf 927848737836482614)) (node (node (lf 50031738740763) (lf 9224281845351552991252) (lf 50031738740763) (lf 50031738740763)) (lf 120410416455883) (lf 2056315) (lf 9372026949020989390894)) (node (node (lf 3020201997) (lf 1107996566926999574) (lf 3020201997) (lf 3020201997)) (lf 64327135043605) (lf 3359035) (lf 909804095509020684)) (node (node (lf 65424767508503) (lf 115454224154660) (lf 65424767508503) (lf 65424767508503)) (lf 1745101) (lf 1134996726496591896) (lf 78067875889166))) (node (node (node (lf 113809185431691) (lf 693635708891643924) (lf 113809185431691) (lf 113809185431691)) (node (lf 1548473) (lf 1099009158747635750) (lf 1548473) (lf 1548473)) (lf 16577880275) (lf 1117004868713644108)) (node (node (lf 10478020867438799912972) (lf 1125984577425457174) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 112713566560397) (lf 9298289549712696230074) (lf 909808497246945300)) (node (node (lf 131403519221903) (lf 945840589646364698) (lf 131403519221903) (lf 131403519221903)) (lf 48934106587207) (lf 3391829) (lf 891789696731217932)) (node (node (lf 8120639529) (lf 945863679390810148) (lf 8120639529) (lf 8120639529)) (lf 1990891) (lf 1116982328255512604) (lf 7748326143371455447054))) (node (node (node (lf 14161191059) (lf 81367216209940) (lf 14161191059) (lf 14161191059)) (node (lf 125908377215173) (lf 1126008766681628722) (lf 125908377215173) (lf 125908377215173)) (lf 9298276040563618513076) (lf 1135043456478969976)) (node (node (lf 270367) (lf 115454224154646) (lf 270367) (lf 270367)) (lf 131405532717199) (lf 140204578824383) (lf 107760797122596)) (node (node (lf 11879702673) (lf 882790193923768346) (lf 11879702673) (lf 11879702673)) (lf 135254360342726) (lf 3457393) (lf 882782497342373900)) (node (node (lf 3959840795) (lf 1071972167417741348) (lf 3959840795) (lf 3959840795)) (lf 132506789388489) (lf 819749701120606252) (lf 882783596853903374))))) (node (node (node (node (node (lf 1335435) (lf 1071934784022036494) (lf 1335435) (lf 1335435)) (node (lf 138001394393243) (lf 1126027458379579428) (lf 138001394393243) (lf 138001394393243)) (lf 1117024664621449384) (lf 954857689941966892)) (node (node (lf 46732801187861) (lf 1044916484390043668) (lf 46732801187861) (lf 46732801187861)) (node (lf 1026937276696404162) (lf 1126010965704917042) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 2023543) (lf 8855211860285916020764)) (node (node (lf 28590255439909) (lf 137447141064726) (lf 28590255439909) (lf 28590255439909)) (lf 1071970524325265550) (lf 140204243271870) (lf 108856349081633)) (node (node (lf 11879653521) (lf 1071941381091901466) (lf 11879653521) (lf 11879653521)) (lf 5973401625) (lf 3449251) (lf 1125976880844259340))) (node (node (node (lf 13423018128) (lf 9002893891570336563214) (lf 13423018128) (lf 13423018128)) (node (lf 12685107373) (lf 909834881834975270) (lf 12685107373) (lf 12685107373)) (lf 69826572574799) (lf 1135014320159031342)) (node (node (lf 5838725143) (lf 9224254823753788719124) (lf 5838725143) (lf 5838725143)) (node (lf 128106595147973) (lf 9224471022924181962820) (lf 128106595147973) (lf 128106595147973)) (lf 66528440295513) (lf 8855419026968287068190)) (node (node (lf 15637881001) (lf 1107993268392067094) (lf 15637881001) (lf 15637881001)) (lf 8929206034056162730178) (lf 3391773) (lf 666609713215078412)) (node (node (lf 93091568025198314593222676) (lf 8560199061995336056858) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 14698504347) (lf 954852740864573456) (lf 666610813532012558))) (node (node (node (lf 95118293082253) (lf 81366410772500) (lf 95118293082253) (lf 95118293082253)) (node (lf 17114325179) (lf 1071967769371164710) (lf 17114325179) (lf 17114325179)) (lf 1974385) (lf 954865386523361338)) (node (node (lf 120409073901723) (lf 84664811470870) (lf 120409073901723) (lf 120409073901723)) (lf 8634004080183119200394) (lf 69277555056730) (lf 9298140900131284402234)) (node (node (lf 1433647) (lf 1099005860212703254) (lf 1433647) (lf 1433647)) (lf 16443416787) (lf 3440961) (lf 693631310845132812)) (node (node (lf 65425170161703) (lf 137447141064740) (lf 65425170161703) (lf 65425170161703)) (lf 2072733) (lf 878297595318222876) (lf 945833992576483342))) (node (node (node (lf 927837190414786698) (lf 9002704743684521541652) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1630403) (lf 1126035154961088550) (lf 1630403) (lf 1630403)) (lf 66528305913909) (lf 981901277938794580)) (node (node (lf 10537312397) (lf 111055640756246) (lf 10537312397) (lf 10537312397)) (lf 44535523139655) (lf 14020102025499227619388) (lf 134148203487254)) (node (node (lf 130854635823246) (lf 1125984577425539098) (lf 130854635823246) (lf 130854635823246)) (lf 65426781003847) (lf 3440987) (lf 1125976880844144652)) (node (node (lf 16711622839) (lf 1044943972181000228) (lf 16711622839) (lf 16711622839)) (lf 1089999767986520226) (lf 878304192522305566) (lf 9224065669270903930894)))) (node (node (node (node (lf 106663500726410) (lf 882783596854001678) (lf 106663500726410) (lf 106663500726410)) (node (lf 137451705688218) (lf 1126034055449444388) (lf 137451705688218) (lf 137451705688218)) (lf 16040943819) (lf 1116987276527599660)) (node (node (lf 86321931657363) (lf 1125981278890672148) (lf 86321931657363) (lf 86321931657363)) (node (lf 5839069255) (lf 1126015363751493682) (lf 5839069255) (lf 5839069255)) (lf 69277286588470) (lf 8043537107742221467678)) (node (node (lf 30239724216359) (lf 115454224252950) (lf 30239724216359) (lf 30239724216359)) (lf 7583965257) (lf 1056881) (lf 1071972167417741345)) (node (node (lf 3624304691) (lf 7748515301152875118618) (lf 3624304691) (lf 3624304691)) (lf 8120901657) (lf 3416479) (lf 8781532961585907662860))) (node (node (node (lf 10403029131) (lf 8560181040999756775438) (lf 10403029131) (lf 10403029131)) (node (lf 12684992669) (lf 1098986069003108390) (lf 12684992669) (lf 12684992669)) (lf 69276749652046) (lf 918833290969448500)) (node (node (lf 10330573028833030774804) (lf 9002902902068126203924) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 127556839325892) (lf 8560235114981610897478) (lf 127556839325892) (lf 127556839325892)) (lf 113643749955258445145505848) (lf 9150395803058917769260)) (node (node (lf 475182) (lf 1044943972181000214) (lf 475182) (lf 475182)) (lf 1744981) (lf 3359007) (lf 9002677717688710758412)) (node (node (lf 134153036562613) (lf 9002956948562189631514) (lf 134153036562613) (lf 134153036562613)) (lf 138003407855771) (lf 734172511369134104) (lf 8559955861018387841038))) (node (node (node (lf 918820095555379338) (lf 909808493555531796) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12819226783) (lf 1044950569250865190) (lf 12819226783) (lf 12819226783)) (lf 16175186152) (lf 1116994973108994106)) (node (node (lf 8043618171440365453450) (lf 891797393312530454) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 5436448843) (lf 140204713140411) (lf 666610818833612814)) (node (node (lf 4228243495) (lf 1126034055449444374) (lf 4228243495) (lf 4228243495)) (lf 134704470319253) (lf 3547567) (lf 7305604284502109274124)) (node (node (lf 16510288055) (lf 115454224252964) (lf 16510288055) (lf 16510288055)) (lf 6376054815) (lf 900809546141335580) (lf 1107963581577740302))) (node (node (node (lf 82209907429036952849072140) (lf 891794094777729044) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 46734412161093) (lf 1098986069003108402) (lf 46734412161093) (lf 46734412161093)) (lf 65978550091828) (lf 981902377450422358)) (node (node (lf 86441664369572614550798358) (lf 134148203511830) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 43435743043599) (lf 69827243729007) (lf 891797393312587802)) (node (node (lf 7583703087) (lf 909811792090546202) (lf 7583703087) (lf 7583703087)) (lf 65426780905495) (lf 3440993) (lf 909804095509151756)) (node (node (lf 12416524441) (lf 945866977925742628) (lf 12416524441) (lf 12416524441)) (lf 134155989721284) (lf 1134996726899245086) (lf 891790796242845710)))) (node (node (node (node (lf 319511) (lf 1044913185855258638) (lf 319511) (lf 319511)) (node (lf 4094124061) (lf 111055640870950) (lf 4094124061) (lf 4094124061)) (lf 8389533741) (lf 918829992434565166)) (node (node (lf 117110136316053) (lf 945837291111596052) (lf 117110136316053) (lf 117110136316053)) (node (lf 963883583378350274) (lf 7748524331441874059332) (lf 963883583378350274) (lf 963883583378350274)) (lf 140204444672183) (lf 7896026205547059920926)) (node (node (lf 29689901285415) (lf 135247849472022) (lf 29689901285415) (lf 29689901285415)) (lf 49483795300435) (lf 3547567) (lf 639588116256112652)) (node (node (lf 31339638579237) (lf 7453376403172240179226) (lf 31339638579237) (lf 31339638579237)) (lf 50033349713947) (lf 3408255) (lf 9002920912068589207564))) (node (node (node (lf 13624369291) (lf 7748542316153569624078) (lf 13624369291) (lf 13624369291)) (node (lf 4228341807) (lf 945864778902454310) (lf 4228341807) (lf 4228341807)) (lf 140203907735727) (lf 1116991674574110772)) (node (node (lf 32437673631771) (lf 8560199058696801173524) (lf 32437673631771) (lf 32437673631771)) (node (lf 5235114059) (lf 9224471026222716846154) (lf 5235114059) (lf 5235114059)) (lf 136905708437688) (lf 9298113870836938735660)) (node (node (lf 368677) (lf 945866977925742614) (lf 368677) (lf 368677)) (lf 64327135158341) (lf 3522863) (lf 76968364261388)) (node (node (lf 31339772796951) (lf 107756703236132) (lf 31339772796951) (lf 31339772796951)) (lf 1794253) (lf 878304192119652376) (lf 9224038647673139658766))) (node (node (node (lf 25840603766799) (lf 1098959680723664916) (lf 25840603766799) (lf 25840603766799)) (node (lf 1564861) (lf 1126015363751493670) (lf 1564861) (lf 1564861)) (lf 16846332147) (lf 954875282128011340)) (node (node (lf 33537051025421) (lf 1071941381091704854) (lf 33537051025421) (lf 33537051025421)) (lf 5436448837) (lf 9372081034555501134010) (lf 81366276644884)) (node (node (lf 7449468943) (lf 882790193923653658) (lf 7449468943) (lf 7449468943)) (lf 134704470204565) (lf 3359055) (lf 76968364376076)) (node (node (lf 3825655849) (lf 137447141163044) (lf 3825655849) (lf 3825655849)) (lf 1990885) (lf 963859940924637212) (lf 693632411296284686))) (node (node (node (lf 11879456909) (lf 1071938082556903444) (lf 11879456909) (lf 11879456909)) (node (lf 5637767237) (lf 945864778902454322) (lf 5637767237) (lf 5637767237)) (lf 136905641074869) (lf 1135026963804553306)) (node (node (lf 12751986842) (lf 107756703236118) (lf 12751986842) (lf 12751986842)) (lf 100949364644900102929432590) (lf 115457138711701987074490430) (lf 3355738145)) (node (node (lf 7583703057) (lf 1098962979258679322) (lf 7583703057) (lf 7583703057)) (lf 135254360342726) (lf 3539297) (lf 1098955282677284876)) (node (node (lf 4094124083) (lf 1107996566926999588) (lf 4094124083) (lf 4094124083)) (lf 65978214719560) (lf 981877088682983464) (lf 1071934784022020110)))) (node (node (node (node (lf 11342651537) (lf 7305793436785970806798) (lf 11342651537) (lf 11342651537)) (node (lf 4094009373) (lf 134148203626534) (lf 4094009373) (lf 4094009373)) (lf 8322416684) (lf 981880387217866798)) (node (node (lf 954862087519248530) (lf 1125981278890770452) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1646665) (lf 9224281871739832057924) (lf 1646665) (lf 1646665)) (lf 1117028513516011702) (lf 9371765731446508404766)) (node (node (lf 57727649128485) (lf 945863679390810134) (lf 57727649128485) (lf 57727649128485)) (lf 120410953392339) (lf 3457297) (lf 9002650696090946486284)) (node (node (lf 64324987412501) (lf 9002902905366661087258) (lf 64324987412501) (lf 64324987412501)) (lf 14698569931) (lf 810737552788455440) (lf 666610811652964366))) (node (node (node (lf 42333143965709) (lf 9002956941965119864846) (lf 42333143965709) (lf 42333143965709)) (node (lf 8523341855) (lf 1107994367903711270) (lf 8523341855) (lf 8523341855)) (lf 1144046262788374702) (lf 963877534855512118)) (node (node (lf 49481915809819) (lf 9002956945263654748180) (lf 49481915809819) (lf 49481915809819)) (lf 113813212455051) (lf 69827377979483) (lf 9150404814656219037748)) (node (node (lf 103365905588364) (lf 1126010965704917014) (lf 103365905588364) (lf 103365905588364)) (lf 12544182333624451366932) (lf 3391803) (lf 945832893064855564)) (node (node (lf 34638307680279) (lf 127550328455204) (lf 34638307680279) (lf 34638307680279)) (lf 2072789) (lf 734173611149213724) (lf 78068681195534))) (node (node (node (lf 113810124972175) (lf 693635709025861652) (lf 113810124972175) (lf 113810124972175)) (node (lf 1548465) (lf 1108016358136594470) (lf 1548465) (lf 1548465)) (lf 16846315731) (lf 1135019267223158860)) (node (node (lf 86322065875085) (lf 2550431766) (lf 86322065875085) (lf 86322065875085)) (lf 13758980237) (lf 9372076526007534436538) (lf 2550407190)) (node (node (lf 131404458745999) (lf 1044919782924910618) (lf 131404458745999) (lf 131404458745999)) (lf 65426915254355) (lf 3424597) (lf 909804095509135372)) (node (node (lf 8120639513) (lf 1044942872669356068) (lf 8120639513) (lf 8120639513)) (lf 1925315) (lf 1134996726765027356) (lf 8559982882616152113166))) (node (node (node (lf 14161240211) (lf 882786895388786708) (lf 14161240211) (lf 14161240211)) (node (lf 125908377247941) (lf 945866977925742642) (lf 125908377247941) (lf 125908377247941)) (lf 9298276040563618382004) (lf 1144052854756982908)) (node (node (lf 270365) (lf 127550328455190) (lf 270365) (lf 270365)) (lf 131405532684431) (lf 140204310388927) (lf 127550328438817)) (node (node (lf 16174686383) (lf 891797393312727066) (lf 16174686383) (lf 16174686383)) (lf 16510542022) (lf 3482023) (lf 891789696731332620)) (node (node (lf 8254873651) (lf 1098993765584617508) (lf 8254873651) (lf 8254873651)) (lf 136905372803273) (lf 837764099630121004) (lf 891790796242862094))))) (node (node (node (node (node (lf 1597579) (lf 1098956382188912654) (lf 1597579) (lf 1597579)) (node (lf 104466222637210) (lf 1099009158747635748) (lf 104466222637210) (lf 104466222637210)) (lf 1080992018976014504) (lf 963864889196724268)) (node (node (lf 28589181566997) (lf 1071938082556919828) (lf 28589181566997) (lf 28589181566997)) (node (lf 1026937276964839618) (lf 1044950569250865202) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 69827109511255) (lf 6862999529118679597084)) (node (node (lf 2953117733) (lf 107756703334422) (lf 2953117733) (lf 2953117733)) (lf 5436465229) (lf 1056895) (lf 115454224154657)) (node (node (lf 16174686377) (lf 1098962979258777626) (lf 16174686377) (lf 16174686377)) (lf 5973385289) (lf 3506553) (lf 7453367388276404027404))) (node (node (node (lf 13423149200) (lf 9224254820455253835790) (lf 13423149200) (lf 13423149200)) (node (lf 12685058221) (lf 945863679390810150) (lf 12685058221) (lf 12685058221)) (lf 69826572574767) (lf 819754099167117364)) (node (node (lf 47832447049751) (lf 7453376399873705295892) (lf 47832447049751) (lf 47832447049751)) (node (lf 13490512069) (lf 7748542346939895201862) (lf 13490512069) (lf 13490512069)) (lf 66528440295481) (lf 9150566932148176764958)) (node (node (lf 3959808045) (lf 1126007667169984534) (lf 3959808045) (lf 3959808045)) (lf 8929188018558074372242) (lf 3440925) (lf 666609714020384780)) (node (node (lf 134702591025301) (lf 9002920919765170602010) (lf 134702591025301) (lf 134702591025301)) (lf 16846119067) (lf 963877532305375248) (lf 7231790287708884205582))) (node (node (node (lf 112710479126669) (lf 81367216078868) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819292335) (lf 1098989367538040870) (lf 12819292335) (lf 12819292335)) (lf 7584211049) (lf 963872585778118714)) (node (node (lf 8043492070650799079562) (lf 84664945688598) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 8634058123378647646346) (lf 68177976049722) (lf 9150666042126304673878)) (node (node (lf 3288719399) (lf 1099009158747635734) (lf 3288719399) (lf 3288719399)) (lf 14295916693) (lf 3473729) (lf 693631310979350540)) (node (node (lf 65424633159703) (lf 107756703334436) (lf 65424633159703) (lf 65424633159703)) (lf 1135026967093543068) (lf 810737553593761820) (lf 1044913185855029262))) (node (node (node (lf 927837191354310794) (lf 81366410887188) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1663171) (lf 909834881834975282) (lf 1663171) (lf 1663171)) (lf 68727329169461) (lf 1080980469741125716)) (node (node (lf 12684861589) (lf 115454224138262) (lf 12684861589) (lf 12684861589)) (lf 61028331806795) (lf 16980599029) (lf 134149076582422)) (node (node (lf 1450033) (lf 84665751093274) (lf 1450033) (lf 1450033)) (lf 47834326425623) (lf 3539291) (lf 76969169698828)) (node (node (lf 12416622761) (lf 1071965570347876388) (lf 12416622761) (lf 12416622761)) (lf 16443580645) (lf 918823944785068062) (lf 78067876003854)))) (node (node (node (node (lf 188431) (lf 891790796242960398) (lf 188431) (lf 188431)) (node (lf 1548349) (lf 1126035154961088548) (lf 1548349) (lf 1548349)) (lf 16846250187) (lf 1135001675037114412)) (node (node (lf 99516071190675) (lf 882786895388885012) (lf 99516071190675) (lf 99516071190675)) (node (lf 5839118407) (lf 1099005860212703282) (lf 5839118407) (lf 5839118407)) (lf 65978684325942) (lf 6862972508620426952734)) (node (node (lf 3154452519) (lf 127550328553494) (lf 3154452519) (lf 3154452519)) (lf 7583965201) (lf 3449251) (lf 5460875833932270125068)) (node (node (lf 3892740147) (lf 8781532969282489057306) (lf 3892740147) (lf 3892740147)) (lf 1794139) (lf 3506557) (lf 9002893890470824935436))) (node (node (node (lf 13624254603) (lf 9002902898769591320590) (lf 13624254603) (lf 13624254603)) (node (lf 16980091053) (lf 1107993268392067110) (lf 16980091053) (lf 16980091053)) (lf 69276749652014) (lf 954862087988478004)) (node (node (lf 12416393365) (lf 9076689878363098628116) (lf 12416393365) (lf 12416393365)) (node (lf 1663051) (lf 9224317901636362715206) (lf 1663051) (lf 1663051)) (lf 113643749955257345633878072) (lf 9297969755648862617644)) (node (node (lf 1417261) (lf 1071965570347876374) (lf 1417261) (lf 1417261)) (lf 48933972369477) (lf 3424553) (lf 9224038646573628030988)) (node (node (lf 134152768102548) (lf 9224317877447106904090) (lf 134152768102548) (lf 134152768102548)) (lf 138003407790235) (lf 774708756306296856) (lf 8781316789903305113614))) (node (node (node (lf 918828891648401546) (lf 945837291111366676) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 17114325167) (lf 1071972167417741350) (lf 17114325167) (lf 17114325167)) (lf 16175186096) (lf 1135009371618508858)) (node (node (lf 8043618172539877081226) (lf 909811792090447894) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 5167996997) (lf 140204578791611) (lf 78067741761550)) (node (node (lf 3154436111) (lf 1126035154961088534) (lf 3154436111) (lf 3154436111)) (lf 16443416773) (lf 3375433) (lf 7453178237092054122508)) (node (node (lf 16510337207) (lf 127550328553508) (lf 16510337207) (lf 16510337207)) (lf 8523603999) (lf 918823944650850332) (lf 1125977980355657742))) (node (node (node (lf 10035389090458612408332) (lf 909808493555646484) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 46184589230149) (lf 1107993268392067122) (lf 46184589230149) (lf 46184589230149)) (lf 68177573347380) (lf 1135024764781297750)) (node (node (lf 86441664369572614550798350) (lf 135247849357334) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 61029271330891) (lf 69827243663455) (lf 891797397272313882)) (node (node (lf 3288703017) (lf 945840589646381082) (lf 3288703017) (lf 3288703017)) (lf 103367511432038939215151126) (lf 3473761) (lf 945832893064986636)) (node (node (lf 16711622825) (lf 1044946171204288548) (lf 16711622825) (lf 16711622825)) (lf 1908841) (lf 774711505823563816) (lf 909805195020763150)))) (node (node (node (node (lf 581655) (lf 1071934784022134798) (lf 581655) (lf 581655)) (node (lf 8389107771) (lf 115454224252966) (lf 8389107771) (lf 8389107771)) (lf 7583932461) (lf 927848737299611694)) (node (node (lf 810733705035423890) (lf 1044916484390141972) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 113263121064130) (lf 8781541999571487998020) (lf 113263121064130) (lf 113263121064130)) (lf 136905775308983) (lf 8043600158137004769310)) (node (node (lf 1384489) (lf 137447141163030) (lf 1384489) (lf 1384489)) (lf 5772050515) (lf 3358983) (lf 7231763265011608305676)) (node (node (lf 33538661834789) (lf 7748524308352129875994) (lf 33538661834789) (lf 33538661834789)) (lf 67626072694811) (lf 734172510832263184) (lf 9224281840953506480140))) (node (node (node (lf 909811796654784651) (lf 9002920913168100835342) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 4228341791) (lf 1044943972181000230) (lf 4228341791) (lf 4228341791)) (lf 140203773485263) (lf 1135006073083625524)) (node (node (lf 50029859676187) (lf 9002920916466635718676) (lf 50029859676187) (lf 50029859676187)) (node (lf 6040420427) (lf 8781695129655400267858) (lf 6040420427) (lf 6040420427)) (lf 136905708339384) (lf 8855419034664868462636)) (node (node (lf 499757) (lf 1071967769371164694) (lf 499757) (lf 499757)) (lf 46734814781461) (lf 3391797) (lf 76969169567756)) (node (node (lf 65424767508531) (lf 108856349081636) (lf 65424767508531) (lf 65424767508531)) (lf 2072795) (lf 918823944382414872) (lf 693632409685639182))) (node (node (node (lf 43433863553039) (lf 1107966880112623636) (lf 43433863553039) (lf 43433863553039)) (node (lf 1564857) (lf 1071984262045827110) (lf 1564857) (lf 1564857)) (lf 16443662547) (lf 981896879892283468)) (node (node (lf 10478020867438799962132) (lf 1098962979258581014) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 5167947789) (lf 9372081034555501002938) (lf 81366410862612)) (node (node (lf 61026049777679) (lf 891797393312612378) (lf 61026049777679) (lf 61026049777679)) (lf 1098995421161226388) (lf 3457359) (lf 76969169682444)) (node (node (lf 8120639543) (lf 891820483057057828) (lf 8120639543) (lf 8120639543)) (lf 1876163) (lf 981874339434151964) (lf 7231817309306648477710))) (node (node (node (lf 96766755192972) (lf 1098959680723779604) (lf 96766755192972) (lf 96766755192972)) (node (lf 117111747322053) (lf 1044943972181000242) (lf 117111747322053) (lf 117111747322053)) (lf 139104664461525) (lf 1144034163059310682)) (node (node (lf 104464276209806) (lf 108856349081622) (lf 104464276209806) (lf 104464276209806)) (lf 131405532717255) (lf 140204578889967) (lf 8657453092)) (node (node (lf 11879702701) (lf 1107970178647638042) (lf 11879702701) (lf 11879702701)) (lf 14430126278) (lf 3375473) (lf 1107962482066243596)) (node (node (lf 4228341811) (lf 1126010965704917028) (lf 4228341811) (lf 4228341811)) (lf 65978214719528) (lf 783720904101576748) (lf 1098956382188896270)))) (node (node (node (node (lf 13490135185) (lf 7748515294555805351950) (lf 13490135185) (lf 13490135185)) (node (lf 8389107757) (lf 135247849472038) (lf 8389107757) (lf 8389107757)) (lf 7516815404) (lf 1080959579020197934)) (node (node (lf 954862087519273109) (lf 7453367392674450538516) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 57729259987013) (lf 8560235113882099269700) (lf 57729259987013) (lf 57729259987013)) (lf 1144050111280234678) (lf 8043618172535514284062)) (node (node (lf 57728185999397) (lf 1044942872669356054) (lf 57728185999397) (lf 57728185999397)) (lf 118211795902611) (lf 3408153) (lf 666609712141336588)) (node (node (lf 31339638464533) (lf 9076689881661633511450) (lf 31339638464533) (lf 31339638464533)) (lf 16846119123) (lf 837759150552727568) (lf 5682263785514463297550))) (node (node (node (lf 42334217805837) (lf 9224480000436622770190) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819325111) (lf 1126008766681628710) (lf 12819325111) (lf 12819325111)) (lf 1080995317913600174) (lf 981884785264377910)) (node (node (lf 87421711769747) (lf 8781695095570539806740) (lf 87421711769747) (lf 87421711769747)) (lf 129207314800843) (lf 69827377979451) (lf 8043618184630142189620)) (node (node (lf 12617908397) (lf 1044950569250865174) (lf 12617908397) (lf 12617908397)) (lf 12544308436063486623764) (lf 3522875) (lf 1071933684510277644)) (node (node (lf 30239992635415) (lf 130849265991716) (lf 30239992635415) (lf 30239992635415)) (lf 1745053) (lf 756694358065217564) (lf 882783596853772302))) (node (node (node (lf 113811198828687) (lf 693635709831168020) (lf 113811198828687) (lf 113811198828687)) (node (lf 1515697) (lf 1126030756914511910) (lf 1515697) (lf 1515697)) (lf 2007157) (lf 1144026466477916236)) (node (node (lf 10537361557) (lf 3355738134) (lf 10537361557) (lf 10537361557)) (lf 13758931085) (lf 2072701) (lf 8657354774)) (node (node (lf 104465417232526) (lf 1071941381091786778) (lf 104465417232526) (lf 104465417232526)) (lf 65426915254343) (lf 3359063) (lf 945832893064970252)) (node (node (lf 12416639157) (lf 1098986069003108388) (lf 12416639157) (lf 12416639157)) (lf 1925283) (lf 774708756708950046) (lf 8781343811501069385742))) (node (node (node (lf 115459056894099) (lf 891794094777745428) (lf 115459056894099) (lf 115459056894099)) (node (lf 8412670172896167502018) (lf 1044946171204288562) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 9150688575524852891828) (lf 9371729694952907980816)) (node (node (lf 270361) (lf 130849265991702) (lf 270361) (lf 270361)) (lf 130855776895174) (lf 140204511772910) (lf 3355754529)) (node (node (lf 11879686313) (lf 909811792090644506) (lf 11879686313) (lf 11879686313)) (lf 135254360342726) (lf 3539313) (lf 909804095509250060)) (node (node (lf 67623924949019) (lf 1108000964973576228) (lf 67623924949019) (lf 67623924949019)) (lf 136905372803241) (lf 900814494413422636) (lf 909805195020779534))))) (node (node (node (node (node (lf 1335443) (lf 1107963581577871374) (lf 1335443) (lf 1335443)) (node (lf 137451705696443) (lf 1108016358136594468) (lf 137451705696443) (lf 137451705696443)) (lf 1117020815994978472) (lf 981879287706239020)) (node (node (lf 46182978224149) (lf 1098959680723795988) (lf 46182978224149) (lf 46182978224149)) (node (lf 1630279) (lf 1071972167417741362) (lf 1630279) (lf 1630279)) (lf 69826975031351) (lf 8043591149838238384156)) (node (node (lf 3489988645) (lf 108856349179926) (lf 3489988645) (lf 3489988645)) (lf 5436465169) (lf 1056893) (lf 130849265991713)) (node (node (lf 16174686353) (lf 1125984577425653786) (lf 16174686353) (lf 16174686353)) (lf 8120901717) (lf 3375485) (lf 7748515293456293724172))) (node (node (node (lf 13423149208) (lf 7453376396575170412558) (lf 13423149208) (lf 13423149208)) (node (lf 12685058205) (lf 1044942872669356070) (lf 12685058205) (lf 12685058205)) (lf 62129856700463) (lf 837768497676632116)) (node (node (lf 5838921751) (lf 7748524305053594992660) (lf 5838921751) (lf 5838921751)) (node (lf 15638012103) (lf 9076707920249398837318) (lf 15638012103) (lf 15638012103)) (lf 66528306077785) (lf 8855220876281263800364)) (node (node (lf 376876) (lf 909835981346619414) (lf 376876) (lf 376876)) (lf 8929206032956583854226) (lf 3473693) (lf 7231790286609372577804)) (node (node (lf 134702859460757) (lf 9076707896060143026202) (lf 134702859460757) (lf 134702859460757)) (lf 138003407855819) (lf 981874338628845584) (lf 7305577264003856629774))) (node (node (node (lf 112711552868493) (lf 882786895388655636) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819292319) (lf 1107996566926999590) (lf 12819292319) (lf 12819292319)) (lf 7584211025) (lf 981886984287633466)) (node (node (lf 8043618172539944263826) (lf 84665750994966) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 8634058124478159274122) (lf 69277487677498) (lf 76968230133772)) (node (node (lf 3288719375) (lf 1108016358136594454) (lf 3288719375) (lf 3288719375)) (lf 134704470319301) (lf 3506497) (lf 693631311784656908)) (node (node (lf 12752191671) (lf 108856349179940) (lf 12752191671) (lf 12752191671)) (lf 6376087639) (lf 819744752848519196) (lf 1071934784021905422))) (node (node (node (lf 1187857) (lf 81367216193556) (lf 1187857) (lf 1187857)) (node (lf 1728707) (lf 945863679390810162) (lf 1728707) (lf 1728707)) (lf 68177774944340) (lf 1117009266760155220)) (node (node (lf 1302559) (lf 127550328438806) (lf 1302559) (lf 1302559)) (lf 52232104534087) (lf 16980549821) (lf 84664811528218)) (node (node (lf 3288719401) (lf 882790193923670042) (lf 3288719401) (lf 3288719401)) (lf 65426781003799) (lf 3375457) (lf 882782497342275596)) (node (node (lf 12416622745) (lf 1107994367903711268) (lf 12416622745) (lf 12416622745)) (lf 15638241477) (lf 963877533244899358) (lf 78068681310222)))) (node (node (node (node (lf 319503) (lf 909805195020877838) (lf 319503) (lf 319503)) (node (lf 4094124085) (lf 107756703334438) (lf 4094124085) (lf 4094124085)) (lf 137454927306954) (lf 1144008874291871788)) (node (node (lf 117108257235091) (lf 891794094777843732) (lf 117108257235091) (lf 117108257235091)) (node (lf 47284235075655) (lf 1099009158747635762) (lf 47284235075655) (lf 47284235075655)) (lf 69277219209270) (lf 6862999530218191224862)) (node (node (lf 3691323431) (lf 130849266090006) (lf 3691323431) (lf 3691323431)) (lf 1728595) (lf 3482023) (lf 639588114377064460)) (node (node (lf 3892756531) (lf 9002893898167406329882) (lf 3892756531) (lf 3892756531)) (lf 52232909905995) (lf 3359103) (lf 9224254819355742208012))) (node (node (node (lf 10403045515) (lf 9076689875064563744782) (lf 10403045515) (lf 10403045515)) (node (lf 1564735) (lf 1126007667169984550) (lf 1564735) (lf 1564735)) (lf 61580100878382) (lf 981883685752750132)) (node (node (lf 12349284500) (lf 9224263830953043476500) (lf 12349284500) (lf 12349284500)) (node (lf 50033081294923) (lf 8560235117180634153034) (lf 50033081294923) (lf 50033081294923)) (lf 136905775554793) (lf 7527109346167288709164)) (node (node (lf 401453) (lf 1098987168514752534) (lf 401453) (lf 401453)) (lf 64327403610195) (lf 3522857) (lf 693631310174011404)) (node (node (lf 134153036538004) (lf 9224470999834437779482) (lf 134153036538004) (lf 134153036538004)) (lf 1126020317460381850) (lf 810737553325326360) (lf 9002677718788222386190))) (node (node (node (lf 918828892453707914) (lf 1044916484389912596) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 17114325151) (lf 1098993765584617510) (lf 17114325151) (lf 17114325151)) (lf 16175136944) (lf 1144016570873266234)) (node (node (lf 1286173) (lf 945840589646282774) (lf 1286173) (lf 1286173)) (lf 42336231399437) (lf 140204578660539) (lf 78068681285646)) (node (node (lf 7449468967) (lf 84664945770522) (lf 7449468967) (lf 7449468967)) (lf 14295802005) (lf 3424585) (lf 7748326142271943819276)) (node (node (lf 1515577) (lf 130849266090020) (lf 1515577) (lf 1515577)) (lf 12987084340326780502048) (lf 927831143905607708) (lf 693632410356760590))) (node (node (node (lf 9731956877) (lf 945837291111481364) (lf 9731956877) (lf 9731956877)) (node (lf 5100863557) (lf 1126007667169984562) (lf 5100863557) (lf 5100863557)) (lf 139104664576213) (lf 1080983768276009050)) (node (node (lf 105014032031887) (lf 137447141048342) (lf 105014032031887) (lf 105014032031887)) (lf 61028197556239) (lf 69826975227967) (lf 2550431777)) (node (node (lf 7583703085) (lf 1044919782924927002) (lf 7583703085) (lf 7583703085)) (lf 103367511432038939215052822) (lf 3490145) (lf 1044912086343532556)) (node (node (lf 16711622809) (lf 1071967769371164708) (lf 16711622809) (lf 16711622809)) (lf 66528037642281) (lf 927848736896958504) (lf 945833992576598030)))) (node (node (node (node (lf 581671) (lf 1098956382189010958) (lf 581671) (lf 581671)) (node (lf 4094074925) (lf 127550328553510) (lf 4094074925) (lf 4094074925)) (lf 8389238829) (lf 954858789453594670)) (node (node (lf 954848893111279762) (lf 1071938082557018132) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 117661167575234) (lf 7748542345840383574084) (lf 117661167575234) (lf 117661167575234)) (lf 140204310192311) (lf 8855256897381701435422)) (node (node (lf 31338833174565) (lf 891820483057057814) (lf 31338833174565) (lf 31338833174565)) (lf 6040485971) (lf 3375377) (lf 7748272099076415275020)) (node (node (lf 29140480991253) (lf 8560181047596826542106) (lf 29140480991253) (lf 29140480991253)) (lf 67626072629275) (lf 774708755769425936) (lf 8781596011980690964492))) (node (node (node (lf 1155085) (lf 8560235084195285319694) (lf 1155085) (lf 1155085)) (node (lf 8523341883) (lf 1071965570347876390) (lf 8523341883) (lf 8523341883)) (lf 140203773255855) (lf 837769597188259894)) (node (node (lf 50031738724379) (lf 9076707892761608142868) (lf 50031738724379) (lf 50031738724379)) (lf 6040436811) (lf 136905574121656) (lf 9298276000423524368428)) (node (node (lf 368653) (lf 1098989367538040854) (lf 368653) (lf 368653)) (lf 64327135158293) (lf 3506485) (lf 891789696731103244)) (node (node (lf 65424767508519) (lf 111055640772644) (lf 65424767508519) (lf 65424767508519)) (lf 1794205) (lf 981874339165716504) (lf 78067741671438))) (node (node (node (lf 5301985295) (lf 1125981278890541076) (lf 5301985295) (lf 5301985295)) (node (lf 1564849) (lf 1099005860212703270) (lf 1564849) (lf 1564849)) (lf 16846348531) (lf 1080976071694614604)) (node (node (lf 10478020867438799962124) (lf 1107970178647539734) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 13758980293) (lf 9372081034554964132026) (lf 909808493555621908)) (node (node (lf 91277957943850287122137102) (lf 909811792090529818) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1761367) (lf 3375445) (lf 882782497342259212)) (node (node (lf 3825639465) (lf 909834881834975268) (lf 3825639465) (lf 3825639465)) (lf 1876131) (lf 1080953531236483100) (lf 7305604285601620901902))) (node (node (node (lf 10403094675) (lf 1125981278890655764) (lf 10403094675) (lf 10403094675)) (node (lf 125907840344261) (lf 1098987168514752562) (lf 125907840344261) (lf 125907840344261)) (lf 9298276040563618513108) (lf 1135039058432458864)) (node (node (lf 12751986830) (lf 111055640772630) (lf 12751986830) (lf 12751986830)) (lf 113813078204559) (lf 140204578889919) (lf 107756703219745)) (node (node (lf 11879702697) (lf 1125984577425555482) (lf 11879702697) (lf 11879702697)) (lf 16510542034) (lf 3408241) (lf 1125976880844161036)) (node (node (lf 4228341787) (lf 1044950569250865188) (lf 4228341787) (lf 4228341787)) (lf 61579698176040) (lf 810742501865848876) (lf 78068681326606)))) (node (node (node (node (lf 13490266265) (lf 8560172033800502018062) (lf 13490266265) (lf 13490266265)) (node (lf 8389107741) (lf 137447141163046) (lf 8389107741) (lf 8389107741)) (lf 8322121772) (lf 1080971124630487086)) (node (node (lf 3691192343) (lf 8560172037099036901396) (lf 3691192343) (lf 3691192343)) (node (lf 12101460473106039095364) (lf 9224317900536851087428) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 2039929) (lf 9297996769550045495326)) (node (node (lf 10920940896786848227366) (lf 1071964470836232214) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 120410953375891) (lf 3424537) (lf 5682263784414951669772)) (node (node (lf 64325524299813) (lf 9224263834251578359834) (lf 64325524299813) (lf 64325524299813)) (lf 14698569883) (lf 918823943845543952) (lf 666610812592488462))) (node (node (node (lf 41784394776589) (lf 693635708220522516) (lf 41784394776589) (lf 41784394776589)) (node (lf 12819325103) (lf 945866977925742630) (lf 12819325103) (lf 12819325103)) (lf 1144046262788145326) (lf 1135007172595253302)) (node (node (lf 102815008792731) (lf 9003056024455457079316) (lf 102815008792731) (lf 102815008792731)) (lf 8634058124478226456770) (lf 68727731871803) (lf 8855392017465150701620)) (node (node (lf 11812577420) (lf 1098993765584617494) (lf 11812577420) (lf 11812577420)) (lf 12544308436063486509076) (lf 3375425) (lf 1107962482066112524)) (node (node (lf 65424633258023) (lf 134148203528228) (lf 65424633258023) (lf 65424633258023)) (lf 2072781) (lf 774708756574732316) (lf 891790796242731022))) (node (node (node (lf 783713206245908618) (lf 7231817312605183361044) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 104466222612656) (lf 1108019656671526950) (lf 104466222612656) (lf 104466222612656)) (lf 68727597867093) (lf 1135020366734786638)) (node (node (lf 103914386186381) (lf 107756703219734) (lf 103914386186381) (lf 103914386186381)) (lf 112713499443340) (lf 8389615733) (lf 107756703195158)) (node (node (lf 130854635831471) (lf 1098962979258662938) (lf 130854635831471) (lf 130854635831471)) (lf 65427317907539) (lf 3490135) (lf 1044912086343516172)) (node (node (lf 12416639145) (lf 909835981346619428) (lf 12416639145) (lf 12416639145)) (lf 1990851) (lf 783715955963707422) (lf 9002704740385986658318))) (node (node (node (lf 1220629) (lf 909808493555662868) (lf 1220629) (lf 1220629)) (node (lf 954875284611965122) (lf 1071967769371164722) (lf 954875284611965122) (lf 954875284611965122)) (lf 9298262528114529304756) (lf 9372026932528314974224)) (node (node (lf 270353) (lf 134148203528214) (lf 270353) (lf 270353)) (lf 113813011087502) (lf 140204511772862) (lf 107756703236129)) (node (node (lf 11879686289) (lf 945840589646479386) (lf 11879686289) (lf 11879686289)) (lf 5973401685) (lf 3408249) (lf 945832893065084940)) (node (node (lf 8254873627) (lf 1126015363751493668) (lf 8254873627) (lf 8254873627)) (lf 136904835670185) (lf 918828892922937388) (lf 945833992576614414))))))
set_option maxRecDepth 524288 in
private def p21263 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc9a194c26706510afe13282be858f099416342c184ca0b02162c2650589148e13085228703047c12885430327160c296414789ba136202bc18f03e607d40c581930332065c02b818b0322063c0f88a5908a6051c18a848f091a0c6419584e9093e0e3423e83d109b5051e1b388fc80af07c40a181330812154c1ab835f06c60d6c1b3858f00ae0e345c084e90916142433f81470702098c2c0841d05661b3622182e10879160616482cb059a1b342a4c251079e16042a446cd8dfe1c2436a83e906a60a121c0c509071a28e4381845304a213642a484dd0a96107c2b982cb070119fe20488050aaf114c27284d880af0adc02b85568b1f0a6447a454d937626e44d889bd0812153409581f10a7e0c641c6858f091e123427484a109b6114c4df454d937a15342c7c1c111b515360a1818f03e204942a9853f86ce236a179c2f30a7e29f45ba89c88a7f06fc2c7867f037e27bc4f589ed15a607c400b800f002615343f6853f0631163e366814d028606fc4f789eb0fda2b4c0f881250a7e154e247831909d20e345c0453f86ae0d8c14c89de85e7154c1798a8516ea272a179c58f05e614e6099812685e727344e786f30dea049c095812f026a0bcc0e181b704a214fc2a485910a9614e42b9820107260c6415a835f06b60b2c1e742f3825607c40938017001e004c2a682f28b1f1b342c74aed82160412366c13315d9163e0a6814b028a27344e787e70d9a0c642c781c511b9163e4e784090dea1bcc247848d094a12842c7845313a1163e274838d071e136c27881f10b1e04a42c8813516f714fc12846cd86ae0d8c14c89c68cff044c0938101031515ee08c8ad3024a04122a9cb7916f6154c2aac01311c9154e0df8b7915a607c45be8017001e004c17988e90a9b0e342048b7f091e123427484a109b6114c47542f3826e04b418c8317056a0adc1af835b05920b2c166841505e615542a9857b0b2215b42a6829f07e619fc36386cd170b00a4037804c96fb2b4c0f881bf16f22df45c1c01311d12df6093814d028610245be838d170213a4247836306ce2dfa5c0c40909ae137420d844308752dfe1ab831116fe1fac131829705360a9413887e896ff238414cc26305312df60a68319056a0adc1af836306b60c1416682e105e6154c2c8854d0286043414f83f713c7110c21e47f1802e044c00789e3022a1fc40378b3685330bec14c4b7b96f2004c4734b7982662dde0938aed821a04122abc2b506320adc5bb830506be0d8c1798aed0aad2dde15a8319062e0b341ad833e96eb04640998104890f063c243831896e70e4415b4b71829e20020b1c445146905860b0825702c515d62ba85318b2214c25b7c1fd031d2db61c682b696d706640814b69894212325b3c4df08cd2d961d482c696c704cc0944b61832e04225afc38d06312d7626f84c496b713ac2634b59872e0ada5abc39506312d56098812896a70e541b2831896a306f40c74487890e131a5a7c04b017a017a5a6c1ff02551ae614e826e88eb0e5c15a446f88de11d41f144498a161122291c3e70a4519fe2848387079d19f607d8213016e03520b9c1730cfa05ac33f417382e605a435c4b4b81f6086c01c80d8969306640d0888e968f1154133807906960c9a5a2c2d9005a012a035c173061a01aa5a1c3e507c52d0613182a505012cfe2c685298ae214a259ec2a5004d2cee1f483e29673098c1f14b37854a0092592c1ff025102ae1c380fb03b6020405580d48a3f087c2718b25095102a612880a90a86160c28f4b3580ee002a599c3e708012c1607d80b507922c1406b4b318062002a58ec07716392cbe10f80d8965b01e4192451b80de0bfa287c50f0a3514ae2c8852a8aa30d5c18a452f87220c62291c2a9050114760f88128815702ac291858b0a3912062bd855088f712041e9847a8a27144c2974b2b87d20a12594c02d00152c9e019800a80db03fc186806c964b15fc2c4c58b0b1115e62bc857e819b00bc0664b23859e0ad2590c0e90d392c7e03d8b1d805e002a58dc1a102110ff61fe84b6962b0f1c58a43818a120e041e383ce96330944255850d0a852c5e1318298962b2c1406c4b13829a1d9a2b3c3e7050913ce1e784f31606159a588c245038d2c3e22983e2819300ac00540c7819200040634b0d87620ecc14242b985720bfa2a0c54104a12c2e222842e850709841414b0984c6002a583c02b0091160628985728a1b14342c04b05879e148c2c585688adf0f1c1bf8311079e0cec2b485598b161562288c5110ade0f3a581c5910b1d2c064ff839313e914d60d182510a6a162c2a04aff87ce0a0a57ec45707c52bee11281aa95f308940be825e95ef07e45074af589ea1272579c5910a712bc620483e28527098c14944f38a0a13ca2bcc58b0a451516285844904a215e42bd854495df141c285841a8abb16442ae4aed8b22154a575c2e1056d2ba617582b695cf06640844ae584ca0b641424ae386660c5a570c35706310fd608a83f495bf0a8c2004add83f22b4a56dc14f024d2b66199827295af0b4415a408981a2022256ac07900152b4e0df818e95a306640c64acf83360632566c02900c52b2e16482b495930b3415a4ac783f2063a562c02900de018a561c2e9085d2b060688040957f0f741ed8abd8052002a55dc14f02552ae6185817107e2112255bc2910555) (ReplayFast.packedGroup 6 0x111421682b502561064274838d03e2137426a46c5854a0a0a149c293029e04ac0f8844705660ad4170838d0a761114211848f038a239c2b4c2a3052914ee20c842d09ba135e27484d589ae0f6426a4447829e049c20a8be7085d0a4e1ab814f024e04bc09b81350a760d7c1ad82930a161114223875f0df62fbc3f8429386ae10bc17082a5052515062778541002e27922a0c30f094b14fc25244ef861e150427782a9176a150a2a0c1330a82049c0a78bc08a830c3c277853f87ce0a8c14a82e106f20aca277c133024e053c252c2ad17a90a7e0a9812682c709f40b18be504fa058c29f828704d20a7c2a089ba853f09f44de85750de21bbc22284ef0ad21294240812f026a0acc172829e8aeb0e3c17682b68ad3128c1f983850629120622284a509de04bc09a848089df0544277842c894b11140948127083610741198149042a1206165829f8a9215a42528481053e0fca224c7fb12d21da4017806f169e03e21bcc2c91681058e5eb813317da04a4093823302c60fb41f3837917e60b2437e831486f328dc18c83790566107400882e302d611242ba815686f32be4157829b051d058e099812700ae2fcc02b830f09060b2418a832b050a09fc1f4829b17ea112c1bc84b1146a058c51c84a10d892fd6174828e97db2f5c5f6854187ce0a8c14a82e10a812fb6099812700ae2fb45f9c2b3084e10725f6c2c9062a0cac5ce4bc382662f0a5ebc36706c62f4c47a427d97ae09f45fa801317da003c5f98bf717f70a9c14a4bf98df21bdc5bd4bf785c20bec5c587e897eb2f5c13e801317c62fb45f9c01711c12fc60df88dc97c70a8c5f14bef838606dc2a44bed826604a409381f117da050c4f784e915db2bb42474bed86ae0d8c1b38b2b17d2245c5f5c2a7052d2fa620481330d9a159e16485228a770a8c14b427d97ae159c29d827d17cb26d44f1c01511b509f6204813304fa2fa4189cb8b16f909f65f2813308120f9c2a082e113c60b24157831304f92f96099840905360aa45f28be985c2278c5f3c2af06312f961478b8b14411bf619582848a77159c5eb853b0dfa0a541708b8b13661bf414a82e107ce150237ec29b054614f44d9453b82661bcc094812715de07c40a189ef09d2123c24481d5046612e40848105041e06240b382010dfa14ea5f1c3e70a862f861dc82808b231014200858983da12ca2a0c2b305922ed413e453b8a7615022bbc52d09c616242bb456797ae0d8c1ad835f17c226d40998b2b1442159c2298a1115ce28e22b3c133025228442c8856697c30d5c14b8b1705462f761708bdd02660acc5958129024e2bbc084810505961bfc107823302ce075c2a44567972a21f41f3818b0322066451c83530ace2f7e1df847e97bb2e2c4d94bdb91e207e44624bd989b20f0c0654bd78842015c21082ad061e2f5625c82f297a70d5c5e8c2a5052d2f3e00b8996979b04dc1688bc397862f2e1c682b4979306445e3c13302112f16037802486270cac1894bc38252107c0f8814697830d8c1b3892c977f0b345dec2b305c22eee14a829b0a792ee61528294976f12842354ad9859a2b625dac32b06292ece1668bb187260ad25d7c19b031515fe2bf858909c52eb616e82849757064423e4ba9871a2b225d3c36306ce23825d2caff05292e8e00687f497430b345cfc33504e52cae1668b2b04e52cb637982b706ae2cb2575c39315d60a525cec2a504fd2e6e14a8b99853609ba5cbc2fb05291b3609382b3083a050c3664b95832e062a5c9c3370629278e093841d0286278a5c8c2c9065609fa5c7c33506292e360cc818a97170b341594b8984c2002a59dc26108a62cea5c3c33306292dfe508801511e11b560f886d496fb288400a88f296cb13742218418966b07045b44b2f89120fcc274844308712cb61708b1696570c4415a4b15859a09ca588c13705a2107a2a6c4a108ce10441f9405780ae0c3c2a64b0d962e2bfe17082b295f30b241404ab9805601dc06d80ca8e130b441594553801a200229ec2cd04dd015e02b84b90266154c093812915de08e429e86f3142e1bf4084823903a2083c1008af316f6046c082453d86c60d6c1b3835f11ea0d5c29e45538266015c0938129028607c43848553143127be2048b8108820e34575470986c60d9c47a835f06b60d5c0998127025208cc577853d821212e4107853c8e070e4c15b453d8dfa2c5c17082b705660e4c16582010a7a0f3a37ac19102111bce1c983188dab123c18c84e9071a136a02bc057026604a42c8c1890211015e0998057024d162e1a9867e8b0703ec58a451f8a0e147a2b9c1df162115c60198b648adb03ec597456b80562cd22a5c1e515f112b628484ac8957142425540d781f6035a06ac0fb01a9036607d80d889e31414278406981fe01a2254c5090951138e28384e28a7b152c29e45338a9614ca2afc5710abd156e2c1855a8a9f160c2a745618b16158229dc58b0a7500662c88018879f15cc1e745698ada0f3a2a3c56b079d14562b483ce84a3151c12840198a2a006207cc261157903ae07c80ea81db03e4076406b81fe01aa33fc2611655159e13085668b1f099c596458184c22c322a1c26115fd0a06130828085870994161427f84c209fa142c26105090c9613383248647099c191452d8a162ae213ec26104f90a5e1318296852b098c14a432784ce)) (q (ReplayFast.packedGroup 6 0x289400b8a92838704cc09481270466050c5f48a4d029a051441c81170f2e159c57f8ac4819b031c06681c306020cec1ce8446822f04cc1688041007e2c4408282b3083a03ec10f83070232045c2a244478906116c1a0835d86f60c8a180c133024e05340a1812903e2116c2048bcd06020d741c682b705c22dd440f8ac50f110fe61e78ac50e9207e43bc43cf8faa07e44054173881205cc2694369864a0d5c24781bf06d10d760998127028604a40f88b8109d20d721b4c779158a202a1aec45b06be102426c826706ba043400383e308de0faa1afc32306ae123c0e281bf12090c061ce8143170213a4180835d86ae044424741c3819a116c06381330252049c0a181c3146e0cec149835b064e0e3415a82b715d20b441708803158a1dc21adc349068e111a149c07b12e207e450c41c3818e03345be840908b62f0c16483f70812116c0998129024e050c0f88293087a110c0e142938812120c17082b7071a0dec13cc45b04ce0434191800704f20f8a066c0c700ae033454e8b751449033602b8293019a2dd45558015127903360668a3282e7137421f8443083503360998129024e08cc57784090d9a0b2416882cb0eda0334140827f07d2293c58d834f110103363828143053605cc147836906ba033429983ce82e70b84175843d0ffe113c0388acc819b0044082816702ad031e0b980cd00ae0d7c063853f16f228a2063c0c706b50e6622d839909b22c6c1dd887b00f20c9a063c45b081204cc094812703e2050c0638bc313de0b24274848f038a06fc2918904818f07c422d840907f20a5417d8549073a136c26c84f9078603dc063854d95ee259a2a4c3410a850fe622d840904c60a4421e83f907c60e7400384d907760c9a1adc1330252049c0f8814313de13a4244849f054e0a5417d843116660d6a2a0ca2509df0f9c151828086bf0d7c149833b08330a9414a82e10831111e52c8b1b11090d7e0b980cd06be10240998129024e07c40a1843d0886111c22d81c3873a070c26c444789060dda1afc2fb05220b8420481330252049c0f8814306be10644f784e9091e1224223814d038a1ef2223ca2709420e6220cc2b305920fde1a0827e86bf04cc0938143025207c402b835b056627bc16484e909120d7c185ca4b0942293c1f4828082e70a5c1538297162e0334099812706160b8415b838d0266049c0a1812903e210245c084e9091205cc22d832305e70eec26c417385f6102417082b7071a07c402b82ad05e605cc2508837029a292a179c1f10972000c00383e105e628545ec81f912d903361ab8beb01990e66515839d0aad0d6e512814d103903361ab80cd16190cee5148b7515410c4e1a38284819b0ab402b8357162e0b8415b838d052e04cc09484b9019a0c4c003810d05e625b40fc8a1486270b8415b838d05360b2c0998aef06ae015c1898b1b06b60cec22d8323065201e4195854d11790cee55a870b06750d6e22e838d05360d5c131840905f60d6c22d832307c609e41f5435b82662c6c165812700ae0d6c1afc14d16ea20da1adca4b0e0a0cee2b7854c862704cc09481f1024e015c0b9830b854a29a4514857b15410a4e02b8a4d16ea2ad20b9c2e1056e0e34131840905f60a4c0a68173054a208a0b9c453167613640b9881c85270a4c5278a2b0603116c1a083228527114c59d84d9144a05ce2378322821b116c19440cd86ae2c5c17082b7071a04cc09481f1019a0f74001800707c22f62066c4b900ae0d5c58b82e1056e0f1c0998129024e08cc05883990ac2164c27885630ab61594299838d052e0a6c168814303e203344f782fb052613e458d810d02e615341bf833a82e71c640a6876e821b03dc18540cd828604cc02b82ad0906112c189830100a20334077805b0a0605cc082810d02ad0c4e25c807b05e62932149c357162e0b8415b838d0266049c0a1812903e210244f782fb09f203dc185829316762c4c38a430b81c2031a149c773029a1c6a13ec0710091083e0e0818e833b10240ce420185d20aca0e1c4dd083506e622283f6836f0384062419d88a62d0a0b1c393062d015e0dc816300ae067425c827d1706053c10786f3056a0acc093812b071a04bc09b813503e214ec2858423091e06fc0e181b704022bcc5fc8b7b171e1b9c3638ab90da5083e1ab8b0d13c906e602b827d02c606745c18447059a1bdc37c835706c60d6c1af89d509022fac4ed419d80ae04cc093812903e2067415a841f071a137426a84e915da015c0ce82b302660b84093814f02c609f41ab836316562c5c54a419d8266015c09481f1024e053c0a6814302c609f416482d1059a1e2c410802900de018c026804b05c208ac15b813d071a0e4c12e817d131a008455c80ae80af058c13e84b900ae26f437786f113660b345c582ed05ca236c1b38315065a0ccc2a385110a1a16340ce84450846123c24481b90959067620e8419026a138a02bc16304fa04cc02b812717e60b340ce8a2105d20c4a0cec133024e0b3437f82d10ece0b2c09481f102920544577857505261bcc4b3819d10f62d7c55c419d862a0424198819d041e1522149c57506ae0d6c5ee8b1680af04cc02b870714520fb41668b63024e08cc084810504de107410781d702ce0c2c2a2416384fa058c277854105261bec22389e585660ba437ec01311c11bee1498ba6885b) (ReplayFast.packedGroup 6 0x99421882fc93df098c13282fe93cb0e5418b49e180620bdc16149db88160be416149d586ca0c524c6c24f01e91106220817b82f6113a45ec4df08d920e61c88316906f106c3be410d874e043240fc2ef056d03de12080f68fe313d424c4797874e0b1224bc249092e13fa105c3b307720c9a104c1fb03fe21720d7c20904a6082a0d6c1af04b206b23c4c13316d51de6164841e8edf07ec0c6475f871a2b823a9c337062d1c6e11d84f08e3301bc011470b82720422383c06f00951bee06b806b0a1e149a158c6fb05611c1615b86fb85c22b8458b46f9837a062a37bc1d909591b9e01580db009d1b4e1f881048d9b036c03b809a8d8f0bdc01880648cff0d9c18c459382a604aa2bdc363062915de0e0848c891313ac244457583f604aa2b7c131163515a6164826e8acf0cac138448b8942122a2b2c1310209158e0fd818e8ac3111420e454d85360a5a2a4c36706290c1e1778153060e049a2a2c13702511506009890e8a7f243c29dc01314310eae1d5807b021914ce00688f289f3088410244d784ce2c7a251c2eb171512062268402889306fc0c5444386661542216c1bf0225108e09b812688370b44166877887ef0ccc44343f585a20b343b343cf8026245a19dc39316590c2e1ab8b1685db25a403b887c85970e3418b4279910e01dc4b9417386722c52063c31505360d5c14b405784f2015c0b980c705960c2c093833b05660ad4174838d13aa0bb422d844286770b3420a8ac313a90c2e16580c704f2015c22d817306160acc15a82e9071a275458a832b05da0c9a185c0c7029e0b2c0b982cd13650c1e1598415085d0bb603d83f68597031c13c805702e60c1c093813705960acc15a82e9071a26d420d807b079e0cea165c12d0592105421782e905de1fac5c2875884f3015c22d8173018e0b2c17682b3056a0b841c68279025607c429d8423061611240868357091e07145f8430b977626ca13cc2b5071a053c13c844313650bb616580c702e60b344d9814f024e105421782e105da0c2c5fd89da86170b3437b86f9050e0c2a165c0c702e60c1c093813705960acc21682e10ad226ec3af87f1038a239a165c05702e60b2c1fa844980f6004c19d43f580ae0e661a083688597031c1838127082a10bc177805702e61f9413c82ca860f031c02b845b02e6053c0a987e504f20b2c15a838d08310b2e168875301f20f5c1a082ca80af05cc02b830713c20d7600a88e486170a54240829b09460fca183c17300ae26e40b98057060e2efc4ec430782e6015c063814f024e04dc3ae800f0fde00a409682a500de0d740264173818e0c2c0b98133024e2fcc166814f02520c1c099812717e60b341688153029e04a40f881330ff21d9c55f839d073105ce18580c70266049c5f982d10592054c0a7814302520fd40b9800700f62f6c00a844903f2284220dc45b08330d0419341738266049c09481f102662fcc164852308b604cc5f982d10592054c0a7814302e6111420d84dd08320ba415b842b071a135a20cc7fb0ed22b1455f82e116da13620b9ca350ede2dc417480f9157e0f5c0b9828087eb1064185435b854a0d6c18e82968617031c099812717e60b3402b814f144a031c0998127029e015c25280c70266049c5f982cd05a20b240a9814f00ae1ffc2a0876d14961114152806f06160fd401244a5946611be00a88f8888f0b341474443864e0fe61958b1487ef23841e7c9550466271a1b4c45b073a0c9a066c0cd00950d7e14e853c86bb0b245d2435b854a0a5417082b3059209fa165c45b000e073614283b3064d072e0e682550395031e1658017018d0cee4618add11b90c4e1c68aca819b08ac09e40c78596033406386fc85e707e456742cb819a031c5f2428f856a0e34193832b04e509e603d894f11b626c4119c1c1158d05ce14d828f056e0d5c11940cd977e0334063817283870d1c141417382e62e0c0e182778026237a0e1c45b08122f34131853f04f20acc15a82e1071a0a5458b829b06ae070c59784a1059609dc13a83e3000e0c9a165c341050a0fa4149c01311d5070e3af82dd038509e616481c284670e3413c41c3854a0fda0b9c057094a2762066c0c7137a03345df89b2828b01e41a28326819b015c4dc845b081203344dd8bcd0ea605140b982b305c20a5458b829b06ae2cbc250834105ba19fc4df4173859210541fb829b07e612844df816b87d20c4a0a2c0571372102406689bb02521b340f882c907ee0a6c1ce855704f226fc1ab8291022f128459740cd87ce0a8c1a08282818f12e409980c7059a107c20e826f04e60424082821908ca15da063c057018e03340e1848302d60a4c08b80171529045e0998129024e08cc0a28117029a050c0f8817305960e341d582b705c20fe2165c40908b60bca0b9c133024e05340a1812903e2116c165838d07560adc170817309d213e41b4800101e601941e742cb88b62e04274835e852704cc22d83e70a460b2415a841d071a110c1ae8275068e16420b5c057018e03340e1845b07da04cc1498a290dfe10240948127178607c40a1823305960c1c19d810d170213641ab84e909ba1224247841b03aa05ac2a281f3141d0cee099812907561532183c07b0a990a4e22d813307ce0c1c1ad812905260c9c1c682b505920a12183c3e708b610245e182c906030d0414241c38386))) (q (q (ReplayFast.packedGroup 6 0x1bc02447cb802e23fa3cbc28700221e5a3e2c1f902511e5e16d87968f4f0ccc56a42cb86660b2a3cbc08f07a230ba2a8c33311d5023e16d8551101a1fac047882900f21e9c0cb807b0fae00043cb8b711061023e2a887eb011e1f1409983e510560b241f4881b0da71b4c13747c580020f44577880d07d2206c60a87a707aa0f5c2b583a1071a1f5c18783d3106207f41ba8487031e2e044174551811e0fa4606808f0aa20b2435c83e50f891f0e0cb8b708aa3154403c87c307a22bbc1c6855116760f541eb856b00f20dd41d083d3002a1ed43e681fd090e063c5c087ca8aa315445978133167620b45b08bd8905b2cec5b087a88f4b1e94411c13316c1154618783d115de0e8c03e408f80020f44047806f05b6308a047c3d507ae03042b583d1011e1fac41687d7101a154440d82d915de0e845be8830811f023c16c8c30811f030461888230116023c5a2801d04fd208e060800107a22bbc61883b7069e2d14027809d00e6209a060c3d1174a208c03782db01811be60cd86f88183000457780c10095208e5d2807b07a2208c41687a71052305c2a882d91035208e5d2807b07a2208c16c83a315dd208e61985511046304c3d24ba587a230dc61a882d0f4e154440d82d9174a305c4144c3787a20b6c6174c3587a230c403e8ba585b22e92619c48f103930c62a88c0c985f01bc0008c2398462bba616c33504e11c6603787189857094c12b8c29827a302a38cc71915f32be40124c2783420ce40434c25815e00825e3c1a1178d308e1db804a9837000460d46d38da61072610c143158911061e884f50873110421c4c1f8d72213a60ec3351801306e0378c19958a018412580f2859700041e882ca982f2bbc1c68752982b0cd45994c0180022cca5c1cb831801304e3de83651725303e0bf813c981b00543de4c0b80920f040264bc986e22faa247c48f17922fc25fcc2e117f5209e112813c8f6706ac11380968d1f07a425b4551891e1a3c5eb87b3065615445c18bf9104d301e0f380969807038c04b4bf987a62ea4193455197ae00b42a84bd780f206b2347c7b30d1e1f0c1998bd68f67300c24787b3005a06441e8810904e604b41648aef076e013a5fac0e3009d2f9e0fc80a7031d2f6600a8bf88d7b0a9c575468f905a0ccc414468790220ccc40b468583f22d8a340c6850d0e1a0405b86908d0f02e434346858d0a1af405a868e97ab07e456847c5802a1f12100c2cd04012e9e1668474814302840434b6b89ea134259dc0150f7520ee41d87af032e205a56ac19917b120ee0cc81a10f4520d618a835717d51f0e00a87c2906707e40c647b3965e1faa247cbe71066123c5f68c0d06720cac603448f891e0cac3d98805107620d459686cd0fbe0e4c37982b7002e0d5c1708b1710591ece1998b6b0ffd123e5fa8ba71816303c56a848f18261eba247c32b07a60ce43d68bd506ae0dc43d8879b038a123c59d87b295ab00b41eb83d515a9303e6078ba69827205c3e481970df12f562c7832517f22f543d14c0b98162e9e01683d707aa20141998339174e1ffa5fac02d07ae0f543fa833306721fbc56a879e906720cc5f88c1317e91f1e3e388029807303c6014c13962a2f640cc880e981307fc55d483390660f4413982c9174b0e6c577483398122e94419854d181d1f1e00987c6981f005c6004ba5981e2e943e14c1183422f62607c0131813300c5d287fe97d30ec41dc82c497cf2f9c6048be917ce30246058c0d86560ce40098bf917fa1e6a605cbe916d70ccc5b54c098656201419983390ffe301e3d0807917fb038c04d4be797fa2f9a602c0ad004d300e58a87fc90672c544194c0196da1fea5fecb8307a200b45fe8b5f005a0f5c1ea882d06660ce44148ad50f4d2ff65c18bfc97ff0bd458b4bfd97fa0f44016827305920b0c17a8b6c97fb0f440168b5f0ff52fe603c879a8aa30f5c1ea800a8a9b15442a64bf780261eea5facb1510692fc63f28bef80261eda5f6c80517d3004c3e44be7962a2f6a2a6c54d04e12f7600988d897b71ff400987c097b309cc236841702112f5e00b880495930e445644bd5837a2e325e6c1fb16c52f0e0fd8ad0978311ac1ab81b11777127c24d4ba795aa1e825d2c02d16652e3e0cc8bc69707005c5ba4b81898e06c4274849c96fb06645b84b75802a1ee25b8c1fd03192db600987be96d7004c3e14b5f85ea2d3e1618b4387660b1a59dc02d05b61e5a599c3d101f92cbe00a87b685970b2c1634b2d86660cd43d740fd862e09cc1c682c9058902a607e80a8957f03f455f41b7805606da595c40915f92c7e1f48353050510e62048438963307840574797881a1e5a57ac45715e91fc622b87f08ae3099c2b843fd83da0ff2589c24f09fd2c460f784b695ff07bc0574af983d602ba57bc17502b9076e12e825b035102a61c581db01512bce22d83e28d0f02cc3434aef805a0b12576c45906e20ca2247c4eb091d2b860fd812895970f94257840088070f94257840295870e4415a4abf83b60e2c58c471b879a1c6a2bfc57f09592ad61d985569557154458b4aa1954221d419a89dc95430ccc19b8868885f054c2174a9d827e17fa54ac47703d211fa549c335062d101615183e7080910e627a8438949b065c0c6423b81aa03ac295852081db0f3411d80ec8283087c271413f827e096c0a04a3584c6) (ReplayFast.packedGroup 6 0x2012047c27b011e307437680c713bd1bb6411808e818f0cd40638c2c8dd7004c4a7413580262192047c08f026a161634281f916a226da29ac013136d06ee00687fc826b023c1e886850b0a047437581f90f8a063c0c68abb025e04d40dd81b30dde1bc429a46eb937a07e45a8458584f607e45a889b48aa3004c4da44e985921582217c2d5027215820dcc013137d023e2a8808f03710d864ab807710d906e60dc8077002625aa0dcc01310fd023e13d83d30002023c1b0895503722574222842f071a0c641ab8367052e2c5c4b083f385360b841f9842b093e13a424c442f888a0f4416382e105ee10bc3e7436184f60f44000807710d62d7c43983a3088a0f4416382e105ee10bc3cf408f87a62a140478361088a004c3ed838d06320d5c1b38297162e0a6c17083f30856127c274849912e90d860dc83d10da60b244f0800d0fb906e61e8811d80022d7a047c27b00021bac37687db071a023c4cc844516660cb418c836706c21b4c169826b0a2206e41f985850239023e13d83d100021b4c16482d505861d2c17c800d011d2a161d187da8493126c12485008fb70f4400082c505921b4e09986d28aa309ec1e880010aa21f6c1f28a851336003439887de950b0f9413d83d1000201dc4558b33001a1cc459647db84f60f440008a85132e003439887da950b09ec1e8800100ee22a400687310f5521161e8800117d11cc64f082f716851ae644c807915110b8e53d8079112109ee13d82e30e6109ee35c801504f60fa4171884d178e244213dc6b907d2005413d82e3108a0a34484484585c624445428bc710892a1603b88c693ef078c25b4829930201ec54246b985c6005448286b9105227dc60a82e302e621324fbc2e315b22176485807b118d1ae641482cd05c624441f286b9121921364858079108920a6171827b12111e5e03d807910b91d4e44a83e511311bce4c283e513011b864be807711210b8e37082e3109a005460f807f15ce02c43cb46e585e62cea371c2c917091b86171827b002a1b8414688e28dc30054171827b11c60b8c4268b3b118601dc42087530dbe0e4447746df83360cdc1e983d10ea620a4567455980f6246a28ac91b00f2211a171cb8f05c50d66421807711890b8e4118015109a09ec5d286df07d224dc5578393056e0c5c17182e70de60d6419f85590dc61b9428a46df909a00545d289f704f624644648393056e0c5c17182e70de60d6419f85590dc21b7c28a4ba5982201e45d24aaf981a27de03b8c108fbb1eb403b87dc916720141f487f890e321c403c807712d921c6440807b10b521364388015109a09ec1af88e290e321c40fc88b3159e005442688e707ca23aa459c84d002a21c4459827b11c6305460f48b390e2213413d88b3176627da438c015109a09ec4388aaf06722c544714aaf90e200544268aaf053a30b4573c8c300f62392557c871002a213413d88b315ce01ec5d088e490e30054426827b107e212c1af887093472abc03d89a295cf30bc4ad453193d601ec4ab41578a62055a4fbc9f700f22b9c43a487195b22f6403b8871185f0f944af4bd990e20f9443a45518aa201dc1ae484d9046213249ec93d00f62342426cbd9002a1a1441fc83f00f22132611c28904dd2686611807900ee2682611c8b100f62182427c84f00ee23425ecc823002a2f62146c393056e0a343794bd984f6308c3d38bd898470d7c342884b909601dc4664bd9984601dc3428bd89847213c1f28852983f210403c88e4982f01ec03b886e90e321c403b895a907f20fc058807b10990cf62ad833c982b0ccc0b149ed802a23da08ec11d095122fe436807913d522ce4f883e513d915464d283e513450d7645a83e5116509ee2a8873106ba09ec03c807b0aa200543cbcb3b10820bcc461435d86ba1544398c01511b90d7613d807900f615443cb80150e62210446181f906ba22fc473435d87ca2b3c475427b8aa209ec1ae4b8193f60fa44ec49f793f60f944fb4551802a2d145c780150f2e154439a891107ca0fa448688bf1209154600a8551170201ec03c8c0d1822304e0fc8a4c9703154400a827b1749154600a827b182604c45c080790212065c42983e50aa12e0645f8b80982700543cb8c1300f61a143974c138f2e09ec00a873a9823211c1f48852981b23541f488c897b323541f288d0974b24fc1f4891a909b213403b88ce970324fc1f2893c96fb224c03b897e84f7005413d8b45802e23c259dc8df165f0fa4475489f89ea136a2bec335051709c414583148aa30b5460f427b8aa2227c2be801504f601dc46183eb83f2151213dc015165e21040d688df07ce00543cb8001027e0fac1e888eb03360cdc09b827b0ea52cbe1f488de8aa3227c2be8015117e239c1f2855105aa09ca573c3e510e1227e2be8797002a1cc238ec39503fa2d722bec0150afa01dc38e83e507ce1a1444f471d802a1c74099868515ce235238ec79707d21a1439788d1117e23222bec0150afa005c0988109032e210a2bec0150f2e208c38e452d82722b9a289c52d023e144c2be48bf85aa1ae244fc8c90f4e235213dc6a9071a09ec1624779858a13743bc4831802a23fa417c339182120b61d682c69057065c083482983e2051e1c6814708d9206e4c881f914dd1fae3f588a107ce22fa3f5c3e507d2227a3ebc06f004103f600080fc8f9b)) (q (ReplayFast.packedGroup 6 0x1c3d581c1175e257c0ce856312c5256e03d895c86bb0d74215807b12b525861ae837117d615344d1432186420f8a3d7c2fb17f514c60fd8976888314c41ae8441139a1ebc3ecc2f717f51ebe36488dc8883001c00480890a62205c2b384408a6310ac03d8951085614c4166807b01122b9c3d787ab03822ebc0c5895f03222c54137845506560a6c3ec847d052e258c24f835709111ebe1b887ae92ab06f45b7442b977e10ac37189b690a71bcc426435d90a60d744528c1e8a07090c281485380f20d7409a8c1e86bb214c1ae88a515cd24a6009885c9153003c40848a788fe11dc0f484b4914b004c4dc488f802624ca429c35d0f7702c403f807c886b004c52d43f388162d7a1aec43507e61eec1ae840b139d0d760448009000e0f8c1908b1705ea0bdc1ae890e8f7710ac21ac4350ace001c00480890f75159e0038009011211641b883e3052e2c5c14d82bd0ace0c8a21ac435177e14c23d7cb99052d14d61b8854c886b10d429a8bbf11c514d611986ca886b0fcc0448009000e11641b883e3162e1ebc29a8935081210d449d849d03622dba29ac5350f5f0b343d7480d8026287226ec4dd10191b2e00989c087e70fcc36588dc88572efc4e443f3888a0fcc0448009000e10ac3ddc81708831eec4298ae7088221ae0e0856290a707e41078ad311b5205e2068af28f771eac37189c0885711141f980070112002421583e308421eec3ec840e901b064423f47d980ae14c411988e28f772efc4f9442b88b60c8422a8297162e0a6c170826f04e210ac1668339156213ac55943f388b20dc41f947af80fe02c4586837100f91eae4fe807b12c111064b1807b13fd022613d844101121eac424890700ee1e6c46547ad925201e442447ab8f5609ec04484411046241a3d5c27b0112110447047a9919601ec494479b8d0a2382220c44101122efc48486cf0f761dee00788f08ea7003c47b44418f5202243a9877b0882213c1f28b8f0da7235403b885288831ea404487530ef60f4400086d305920b3442586cf023a0b0c17087ab00ee1e6c22088508f571ed422088d28f5302243a9877b0f3b210403b88c28ef7208c063875301122b9a3a9c6e30d0a022446d46e383f2063c088812a8db31a1447146d7801e1eda0aac1551615022600980888a9b1d4c58b4089811209ec4da8bbf001a022413d87e5136a1b3c4db444182a62c2a0fbc44106ed023e0f88ace8113004c0fb808902e6023a060c12d0dc5023e04780790dae21e2044c00d01121b5c2a68a12811307dc36b827b011e01e4447833916921b64058845d001a2034044877b0182306c538875385c22e2a047c013011e1b5c50a46d98026023c36b8a1500f6259236bc01303ee1b5c03d8bd5001a1b643a98bbf12d51d4e36787d08daf07dc5ea81f70db21b5c5df808f1046268236bc1f7001a1b6404782ad0d9e1f645c686d7013e309a36cc01317aa09ec4b4808f04f601ec03b8823114d15961678bbc83ef004c0fb8bbf0aca1b64509456583ee003436c856483ef1b640fb470d873a0d0c191468381a20f0434146f38026285236cc68500261b64379897307ca1eac4b746f3811e01ec52783e50f56292a36cc27b0db201ec4b4896b0dbf1b3c00687d08db3023c13d8a3f14661b3c00687fe8daf01dc03d88b10d9e1ea2368c94f00ee2192165c3ad0589021e043809f0315023e0478ba105950fce14b83f3162d1b3e1e8826d80021cc2069c315062e0d5c1c68297058a0a6c164826c811f023c06982cb059a219c03b8bb112a1034e06987ab05951af635e897a8d97004c4d846c9801a1f9a165c2cb011e1f7c047800d0acb004c2a6c3d100021cc43fb448f802625921c0c00d0fed0d7600688148597023c0fbc27b033f004c508416787422662069c08f01a60b340b3807717622b64379416781a6023c56c875281a7023c36f816700ee023c0cf87df011e0f4408e81f706ba0b2c17b800d0d9e1b4424787e701a620521aec3d100020034398881683ef261416582f7001a1f4a0cfc3d100020f9453e800d0e62204a0b3c08f0dbe21ac3d7854d15561594370835d10da1b5c36c8133020a042409481270026059c0eb819f03ee0e022b2c3d1023a0bdc3ce800d0e1a1eb43cf86c90d96034e09982d5084601042b280d30212004c0a8814903ae0e023cec00d0f39153604786df10d60f4400083330a9a22d23d7c0b10dc21d4c3d782ca90d70f44000845d06ba153600687310a991b7e13d83d10dbe29dc19980fd14e11f7e0098a12891f123c389470d891e1c323d7c2f7001a1e8a36fc27b07ca29d235ec077111d023e0478ba1011e0b3436f87af0d7a1bac03b81348d7b023c35e87ab859a1b4a36fc6bd011e0b345d9827b0da609ca35ec08f15b2004c04786df0fbe1af416687aa8fbf023c56c8013011e1b7c03b88830d7b0f9435e46df811e0b345d886df011e09ec4cb83e50fb72b644cd46df811e09ec03b8ad90dbd1ebe1c982b08d7b1af413c47ab976225ba36fc8ab07ca22a22a6c7af07ca1eaa139c86b00ee2552047c3d10002023c199854d04e60b24549838d058a09ec06386df159e07ec554454d8fb6023c199854d04f6229403b87df132506ee00981ba93330b6c16247df97ce0c523eec4a106ce15da3edc08f066630023a5c01312d11bc600687e48ddf01dc3ef46ed801a) (q (ReplayFast.packedGroup 6 0xc439840a184920284069827301460cd45d0857b1271028e0448009000e028c59580a1041e034c139857d109608041b74273818e083c05087a301a62e8449340d381a6092610780a106b2028410780c7002e1e8a107c249018e028410789068493083c0508b44841f028410780a30492103414686d88493083c13986850142028c0448009000e092458788ea84e71a1405080a3011200240038afd11d909261b18b86841f031c3cd80a1802a02820cfc40d059503f6206882c8143031c12480fd014229c45d086bc8143067c07e80a1018e2e844ef40a18142067e063824900260bb207ec0fd0492031c35e80d38146103406940fd8146103406980a3081a0924063808901fa0ccc3798453033e1de41b381c10daa083a124c0150146092420680c700262ecc5184249802a092405180c701120024003827306662c3c53b4273800e002404480a315fa1524063816301fa2a9a124c685018e092411989e68493028c044819f8012001c57e40a38146067c1248997018e15f44984249833e0924063801514f1092600a819f018e27a4063819f0146267c03b88af01430cd40cb83150142062a0cfc0c7033e1e9c4838273066a02245d0890901a60f64205831506ae0d8c138891305360a7448682490da2127c5b389108f4f1e9c2be82728f4f067c0638bcd11c1067e3d38273066a2754063819e8f4f09cc19a87a7062909ce13980a30f62005c1ac47bb8e8a01dc39147b1802a09ce06380a304e6028c0638bcd0d791e9e05385628f47232c03b88488ef3267403b88ac8de7266c03b88aa81471bcc06380a31262005405180c7002628f2379c01501461bca243c0131261028e051848716a62d12243c0a30ef200543d381fd072a022424387a312011de61ca8ae30ef11e9e00b80a28ef3028c00a87ca8147031c3bc80a3120d1e8e22884c5062d1de606386e306ba23d238ec451095e11da26ec013120d1316195818d09ba1312379c01712051bbe17487028d0f0e54554453f912a01dc4c0453797d211fa247c009000e22da23dc4d109b2090c102438183f60e44243411f8326047a1aecbe716ad0c860fd8a4c83470e4c524411d82fe209a069c33501f9031e0d180c701a60224004800706ba047440b83210a7e0e040998129002607fc50f43818d0e23c21aec1a3177e0b8e3ef8908823b031c3dd811c818f031c03d81a3061e123c42e40c7818e068c379885c84db0eec23c41a381a6208c08e40c7818e04760d1811d00f20004136830f109a00343d182f7052a2c5c14d831f0a6d09b60d1811d061e0b8a08ec1a310a61bbc38e826d000e022400483e303460d7408e838101fa003c23d438184da0e0238ec11d06ba2ecc0d187de8ddf04741ae8bb30346034c00087df07e61bba185c2f706151bbe29d800d081a04cc56d8a1f0fee0bdc1858b56823b0d745d981a311e2242406981a30e3a0474377471d88161bbe487868782662b6a171cbbf05c511ee051868708a62062215c1ff16b5028e1ca81ff16ae028c05d435d834625ec4aa43198f4601dc3e941a39332068c069868510e10ac617b8b168347225c0d1801301a6068c5df884b02662b6c38e41a38fc2034c00081a3177e1ec43d386ef01f9068e0698133000e022400487e107c6068c000845306b207041b3818b03222efc43585490aee0ac4195849f063211ec1c687788347225c0d141d1801a201a0d1c96103a22efc0d1842b00021cc4006835c9347202400689029343003447f41d181a61a140698007011200241f1845108ae2efc0e880fd000e022400483e308a2000419986ef8e621bbc00686d283a30ac45e181d092c325844ccc0d30d0a25ea4cbc8d900ee215a4bdcbbf12f6034c0998adb00261c724bdc013109525863f088978d0a034a124c24909311f860698bbf0f6210345e6897700ee222a3d8c87f00ee25aa377c3330dde2cb2368c4af1596157e2038185089910ae46b807710a90d8644b807713050d763d880770fc10af624f8baa81a7034c4d888db0da207e415e820f13810af606989b10da207e446d808906ba0d840588009000e120c27689c3035e0e542af842b07c62d5c1ab8b1705ee0af40788b210fc91b46069835d018e1b424adc00d11f9255643c807712c922de2048b0e8857270422889be86c322dc2158bbf06c1138622884e0916f0d745d980d3136d1c7600083f306dd157e19989e48a6f15a416044ed881a2bf2270c4af08f90dbe428807711a50cb600787c0856326a403b88b883a3269403b88b48347269c03b88b681a710ac15880130346034c3ce41a380020fcc47440d38856004c46e835d05620a1c06988ef072a1c740fe89e516e22dbc5ab8487098e131419681d109da13840d1836f0abe14da069c0890012001c000840d07c6114c475833301a50ac6215835d00260ac4471487390e601dc4ae48bf895e1262158c2cd05620e4c3ce456792a201dc433442b818e0d76215835d11c9110616d83a3058110ae452835d86ba307c1ae807b00f22164215835d000e0024044881700f2219c43b895510c910ae5df88bf06bb01ec044844106ba0c844ae808906ba10ac190c009000e0bd42058321162d10ae1ae8441139e159c00380090112205c5038a0903fa2b4c4de435d80f610ac4a8842b06ba2b9a3d5c56311b10d76220842b06ba256c4b0807b0012) (ReplayFast.packedGroup 6 0x34609986030c1617ec1c3867d0a4a143408381d9023212b2055c6070ce2198c32a85d504360e1c01e80fb01b21494294850d0ab60cfc135865101a2081c055864681a31424117801f0be605b40ec82508157097c0b280ab03b217cc0c284150cdd02ae2848251095208c424181c90c7901b6001804f07ba0b141eb828507c2001c193825503ca079c0ee81a5040e032c03686070b6e198c32a85d5010200f439480a9859a1c9a036c003009e1c740d1806d0b7e17642de85ab0b8e1724284816d023208c41088abf038a02a2036c3d7050a1cc403680d105aa19642da82130c8202dc05540d18c0600f4329406d80da034432180b70e9a1d3c564875081a3001c0018081066a16c405b874e819f00e401d85fe80db1ca439683970e3d01ae036806b077e0f0c1c1406d844a024c00381ad15f609740f38c03027501ae112809307c20f5c23b81e9035201ac1c6806d0c3a04fa036c82701a2024c11283e107ae11dc0f481a900d601fc22e83c704ae05fc0be80cf00da0092067c5a90ada14a42c68141097212fc103859c80db024c1e3822507c20f5c23b81e9035201fc03580cf01a205fc0ba817d027e059412b80fb08ba04b407f856d0a4e14a4287858d028212e425f820700da192207fc3d701262eb41f08007071a0c9c22e81910cd219dc285830d067a19b407f8ab70522100c1b940ff8c4219dc1ee843d0cbe2b3402a842702121fca068c3c1019e175c2ed85070126174411283e107ae11dc0f481a9000e01ac1c6832700fe117409f8827175a011c12b817502fa165408e85bd01fe0c3419e85d301a2172c085840306ed042e2e0859507c20f7425a8ab7092a12442e78acd0b8e134402a810b1011034614d8024819f0604413406b80d6033c1e083b30ba9033e11283e101260f5c23b81e9035204fc07180d080d708941f0809307ae11dc0f481a900fe1174067806b0ce60ecc1c1406b819e0f1c1128007000615b42938529027e209c287858d01a2095c0bf8175030205041d985a70c3619bc25c806b040e014402980cb01ea17a21e3c037027d0cf61e3831106fe0cf42a3438b81e6178a049c3bd0772024c1c1c0d1027d047625c84bf040e1722068c003009604740274093877a0e2c2df83bb0c1a0ee42ff83dd0006013c1d88be9000e10443048093035a076c239889f068611341c182d505a222744eb80d116c626240f880ca87070e0c169875a8707183420886090c0e0f841ee82cd055e1e1c3008391086213443c742d387c20f743be8bcd16c61e540f884d881270ef41c585bf0776183410f85070762181c1dc85ff0006013c1ee8be900fe0d441a78345012616b42bc82d30c1a1044304860707c20f741fa82cd055e1e3430084df15b61e3c3c5843109a10b4e3c987850f222e1c16983830b0515e61f083dd05aa0b444eb8a9916c6137c0f884d915350e2e00183bd0772013c1d883dd17d206441c581ad069e0d1409b8007000604cc3ae87570ec21d6c3aa8c150e86032c2abc1f103190e2e1a881db08e6227c22e83bb0772000c1de804f1156086c456865b0cf200f420a8677089e0fb42ab8221035209540e781e7040a16e4058838b01ae15e4256455787620eec33983b90cb60d0c1de83dd00062fa400385570196193439880b7059a1d32456c3b907760ef4455821b06a2076c1a1847308ba0f74001804f07622fa400384170826195432c8657089e0fb445682210aae032c320871d097e02dc09c8750915b06a412a81cf03ce16d41c5857f097212fc10386409157176c20b85cc913f0f841eb834d050a0efc23b44f98cfa03542fd80b1048213e20e6c0790692073244bc4570812227a44ac455068e0732429c1e50ef1212e4d681fb12fd212620680a2864b0ec4192482d88b60c8a40cc37117a1205e01889da8fe30e3459147e182621f123efc131024d107e099841e8f9704c459245438546150a368c4570da11a36074868c8f6307fc0fd89508d5f102422642138436084c35746878f62264c3438aa48f631ec4556839713291ec61c98391133d1e9e1328b268b6705e421f45b18b6216cc00545e38bc2178c00547a386861b623cdc02d05b62fd23bcc095077a0262398c7310ef20e4c1ca8a9a8ef32a7c1cb8a968e6326444c5839113111c7638e896312b20e444ab471d96020e5c1ca89ea8347068c529896d072e28fa0d1c1a3072a0e444b541a3834625da386c4df12bd0fde1fb8a2514560cdc43d43f78e1a0fdc440470d86720cd452746f381e6017a36cc455064d1b563f88b2b15ea078c1f384b68da310245b546bd866a180a30ec0e30789130e1c884c288f307740f184788bbf06bc10382410189161624883768afb2f84141457b8c3a17d4209862081fb0bdc07e4441805611022acc45b0e1909261f2824889db099440b44c584ca13b21b7c55911910d761f2871c83870fa40e1419f8066067a07ec03301f9080600a82008597098c55e427380de00a417d8c1884030804139429d876a134a139cbb30b09080610080130d0a08cc4e042018d0a09cc009820107a2028c3784201802609cc3428265040213b414e800d06ba202214ec2b106ae2d5c4e142738d0a1542107c39503fa13144f2420181620f74001820101e2004c3f283f301d2058410789bc84930a9c368420f82a6177a100c0030e61034e1328b308147))))) (q (q (q (ReplayFast.packedGroup 6 0x1e0c0fc875081ff07fc0fd874680a700e41eb806b00da000c00f804f01260f1414280530bb6196c326803d01da0e8c1d0809103fe0712076c13301571d5c166875a812304cc3a1405380a600e420b801f000601ac027813703921902029c039082e190400f85cd00da006c22e800300d6013c029821d097205042c685290826195c09b80d900fe076c2268433024a184a029c3e107ba134c20b86410cba12f409b81c4807301b400f8091115602441108039040e08fc121825700da024c00f83c5035e030c05883e107ae006c23b81e9035201fc001806b009e086c06a85210a5602ac20b867b0bd61884076805100a601d42d440ab8cba179430980ed00a2014c03a859e8123088401c8207047a090c12b822f00da024c00f83c5035e030c1cf80b107c20f5c00d847703d206a403f806b0bfe18342df85f90c1e177410f83cd082208ec30480a5089e1814257837680730884035806d0126007c1e2801b08ba12e426783a5040a095c120823f007218342df860f0bba17d40a0858716061c6c2108425089a182201cc137044201b4049801f078a0e94102824104ae08bc26784b907c20f5c00d847703d206a403f845d1156086c06c85210a522c0c2c680390282196a01cc415082e19dc33d85eb089a0f3421084f0803f0f84036809307ae006c23b81e900d606441ee822707820edc0d480dd01c6007c10281af0486134200fc3dd07c2136400f81d50bf5007e1f08007064e0f5c142801f0c1a02ac01c401f87ae0f840038327050a024400f803881230f7400182c507c2001c193860702121c7200dc06d00d6024c1f0800700060f740d6801b044e0f041db80dd01c602440d58327058a09540e781e903ca081426c80ff0c1a181c2d686030bf6182c2f681a30e3a12fc1c4821508be04642bf40ff87ba0f8426c8007064e0f5c14281d50072007c055c3dd00060b1433981390e3900e61ee8003058a071401c865b0ce61c7439882cd05a500e620b84bf0ca9007e1ee8003058a04e420b871d0ca9006e0d6806d00d6024c1f0800707ba025c0f381ab04b6088400d84d909a60ecc00f860d0cb6193420a8677089a10cc0928620803f01ac1ee8093035a001c04b81e7035608841f0806d003613641d983a501fe0834129807f003e1634294856d01aa00e401e810b0c8100e62fd80b301e6177200fc3dd00d601b404981ad000e025c0f381ab04420f8400d84d90766134c25c80ff04b6050401c85ff0c06104422f86090c16007c2264039882e104c329865708be113432c801f89ea12ca00dc0ff0156024c0d68007012e079c0d58221041a094c03f806d00d60f5c001801f0b022eb433980cb0c0e191c283801b0b4e00e45a58529038a16340d2401f81fe02ac04981ad000e025c0f381ab0442094c036806b0006007c1d986730196181c32380f30bd202cc09d401b81f601fc00d81c701e617cc31e85e902da08c40e980b304a214a406a401f812606b4003809703ce06ac110806d00d6000c027801f03aa04dc0e4c1c90389075632684170c81072609981fb0ea9069626f81a4838b04cc3b141a589c607ec3c0401f80d601b4001804f01fe024c0d68007012e079c0d5820d04b601fc2ff860d0c061044304844f089a0fb40b780d90a4a14340d2826b0bfa007c1fd85ed0c160e1c22f86f6834b1e3426f878e82df17fc01d82d505a2165c03a8817153629945e689d6821702cc07985e481ff02ac036806b0b7e17541d988aa817302dc0858333109502ae0018007012606b404b81e7035608841c680cb07ba0f8403684d9078a094c03580ab017203fc30186690c8602dc25f811c81ff079c25983dd035608841f0806d071a13640498007064e01ac07f860d0c9a02dc425811d0622130433684910cf503fe0f3868f07ba06ac11083e100da0e3426c8093000e094c035800301fe17ec09d80b5071504ee08e81330e1903fe1f08007071a0c9c05b810b097e212c4bb83331322150c16b80d1802e1a1a05cc003000e0e3406583dd07c213642df85db0b9212fc05c811c8157000c0038093035a025c0f381ab04420e34065807f00da02ac06885d90bb6117c2e840d1812601b411080d107ba0f841c684d9000e0c9c106825b04a601ac07d80b70cfa1494294850d01fe183433c86690a120e1c08e84c10cf613fc241884b062219b424b863f03aa08c412884ab02de0fb42278676823b04cc4b140ff897e258c099860308be182a068c64d0c96117c32140ab8006001c04981ad012e079c0d58221071a032c1ee83e100da13641e2820d04b6094c03580ab05b603fc08585fb0c9a192c3218507070e047432784bb01a1047600183dd071a0b1c28082f9086201d407a86490b3a178418680391609042e05b89af03f6261207fc3dd07c20e3426c85bf0bb6172425f80d1941604e43cc40ab8006001c1c680cb07ba0f8426c83270e3a02ac07f8007000602d405b838a815726944d58391135d01b6049800704520f0c03681ad180e06aa036c3b507ba000c1df82c507c2024c0038327078608a4035819108ba11c4272806d035201fc04b80ab021603440628241019503460d7871d01a2068a085c3e10126001c1da8327077e1394035822907861174238806d035201fc04b80ab07ba000c16282070196068c38e819101a3034407fc1330b7d02e605c80f30b75) (ReplayFast.packedGroup 6 0x88c2e2804b01660ec42c0847f0c5a026c00e8891111a226405c839b09be0ccc545401d803617dc09f80810b5e01bc00e862904d6283c085c00f101501b6036801b026617dc08583b3077e0f0428e80b2821704fc00d83e1000e0f5c31580ff059a18d42088631030204f4115822301660ec42c0847f0c5a026c4468a6b066e137c533839d14dd02ce31385c50c6a0f84003800307ba18bc06584d9016e12fc4c3406d87ae02cc03680f502662a7420d8285069a0d3c3c081a10e4903d609c82d1153901b605983e1000e000c1ee80ff00da03d403f81a106560ec41de804f009605fc09e822301961364085834d06860f841ee84d9023a2c544bc411d81d6058c545410b814a2a44075c39701d503fe00183c3009e012c1168c0e81eb02cc1eb828500360f84003806d08fe068453582cd0ca60cd40418a890b9a0edc19340b380360f8400383d70592082c1df83c1077201b423f81a1151204cc048813f05ba2e7c53540918c06020c2df405380da068400d83e1000e0f5c02983b9041611fc5448a8102660b5c16d8a6b027e1af2029c06d0342006c1f0800707ae000c1ee80910166012c027817f027a088c029847f068614dc1d88a7b09b2032c541897d072a03ae0ff864680a7068403f83d700060f745408be915ca02e41628a6b15220e6c1d18a89014a0cd402940b380360f841eb83dd077a0edc23f8aef1501024603681a100360f841eb800307ba024423f834d0a6e29943be813305aa2a72048c3d700060f74540878102662fa454e828505aa29aa036c01b000e0f5c00183dd012201b404d80e307820edc09f8285058a02cc20d8a6505aa1df2059c1330bfd01b600d83e107ae024423f8899026602cc26f846500da180c09f8bad111a02e444880f5059a0ecc32940b980060f740b340b380360f841eb847f1132001c334860d027e2eb444683331126082c193865b07360b34448409180060f741958be9076202cc0488891162a22341a080eb1126137c1c88672812312e41d883bd07720f740018be9000e0d441a783450172137c32d867301fe29ec09983950c1a25f404880ca81ff0b341c88a66817329ac5408a89059a0e4432a40b381660ec41f083dd01ea0d4405c8a9081eb0f841ee889b017304cc05c40eb869a0d3c44c40b387620f741f0845d026602cc05c806c81670ec41ee800317d20cac1a7813307c20f740598a830173147426c40b382662c545078a6f15b6015c53486d114d9029643181971309024e31783e1000e000c1ee862709b2032c05c87308123088c01c4071830204f2036c89b03322302035c2090c8e0e5c1ca88b080a707fc321403b8006088c09f8c0f009500e600380030bbd007e11180ca8037006c099803a803702cc052809100720f7400d8053156a08841f0806d01260f5c23b81e907661344121825f003e01ac0018755009201c40c381790fce05342bd40b3832200e41ee801b00a6155c55a40a580720f7400d8053156a07c40c8818d1361024609b803a80a700ec09b8003000e007c01c83b300a6032c1f0820b00da024c1eb801b08ee02442ed86690c9a19cc05b884b014a0c44260866d0b0a19ea048c01f00720ecc0298093016602443218663016e12fc05240b38006001c00f80390766014c065803b07c2082c2e485d501fe0b6c0b740a58006001c00f80390766014c065811d0075024601d821d00720ecc1f0806d01260f5c00d847703d203d408580910352094c09d84bf097a17a433a8235016613fc06b849109261484335863d0a560f2c05280ea82770f84036809307ae006c23b81e901ea042c04881a904a600ec10e801f00720ecc02986470bc212ec1e480b50c9e035c27f852109061244249855d0c8a18dc18880a506fe0db2048c003000e007c01c83b300a6032c01d83e1041601b404983d7003611dc0f4806b034e104c09d86470bc202d4048879b02df04cc38e413b800612fc25e866f0bd219d405980910092061c12f824d024a186a085c0f50006001c00f80390766014c065803b07c201b404983d7003611dc0f4810b034e104c0b784bf097a19bc09d867482df000c003801f00720ecc02980cb07c201b404983d7003611dc0f486470c9212ec327813b931a2c4c127835d04be14040bd81870862018a085c003000e007c01c83b300a6032c1f0806d01260f5c00d847703d206a412980f281eb00ec10e8003000e007c01c83b300a6032c1f0806d01260f5c00d847703d2117403581410b1a14a406b80d900fe02040d482530216191c05985e901ea03fc00187cc8217001c00180b715fe16c201dc0390766007c036806b0c1a042c01d4053800e000c029410b80d601b4306801f0b7e087c01c83b30c0e0f8404983d7003611dc0f4845d000e000c1ee84b9156a13440a08221048616340d482050a5201fc27c80c48077001c001803b0bf6014e11085de8077181c2df8007000607c405b84bf01962f744bb4039803e01b4035809307ae000c14283c5009e00e402985ff0c1a16fc2fd810b0076165c09d84110c12061c0b7844c82770e841d282d505a229940fc8988821701ac03680530c1a007c2df821f007217ec04986030bfe0f5c001804f078a0a141f0801b08ee117408584b90282163429480d900fe020457f85ac8217087c07f80b10746035c294858d09c607ec41b40ff81fe)) (q (ReplayFast.packedGroup 6 0x34405880d70a4a064c1fe85f103ae05b4090404781020074052801b000e01b404d83e107ae11fc0418bad016619a410c85d1006e034405880d70a5202e404883c505b6014c05b84610cce03ec283800307ba134410180470cca0ff42f881d700e201243018187025e113412884330296185a023c0370826180c023813d0b4605d437d814d0c2d034600e80a500da020405c809101060f1416d80530036001c04d83e107ae11fc5d680b30cd2118433383dd0e3a1344121820504b6096411184b30c061b4422680cf8826199205cc01b000e01b404d801d014a0f841eb847f01062eb40598081071a02e432180cf01a2272c57189c481a3066c0fc8858819f0074052801b000e01b404d83e107ae11fc0418bad016602e432183b30ca602041d283a3019e066c0fd8876819f272416689c48173000c041806d076600ec02740b7810200744d8819b10c90296040801d07c2001c193839f073a06bc054864d08ca190a041c01b000e01b404d80830036001c036809b014a04fc09b86028107020400e84650bb6020c09f80b90c19024633984650cc501b61f0801b07ae11fc040801d000e000c1ee83c1076e0a141628327012227644e289dd13ae066c434806d01ba1d5c4a9839315ad02ae3b080a581020074390819b0ea902461f08007076e0c9c1ee800307820b141eb8285003611fc040801d012227244f889eb03360ccc436865300da0b54055409187c2001c1db832707ae0f04142801b08fe020400e82cd0cb619543298465016627ec06e839312bd0206040801d00360f8400383d700060f741df83b507760f0c14282c50c5e0c9c316809b01661394273871d0072032a040c01d00360f8400383d700060f74048847f0c5a02041e083b7050a0b14317832701660374072847b0e39020600d80910c5a0f841eb847f003a001c04d80a5016e02042c0839d0165020604880a5016e12e400d80070136171431683e107ae11fc31a801d064e0f1405982dd027e17dc05c80810b5e007400d8b19015e18940e781ef0c66117c1c3851f137e06fc4e840b9826e1c8205bc01b000e026c31683e107ae11fc31a801d035e02dc193803904b202e443b8a0b066e27fa05cc01b000e026c2e2862d003a02bc2d7808109be21d205bc01d07ae16041cf80b2814b006c0038091013618b41f083d708fe007431380a50b0202cc1ce839f01531ec405440b3954227644fd833910dd02a64e981f912c5029600d86270b8a18d400e83e1000e000c1ee862f0196136405b84bf12c5024600e801b07c2001c00183dd07620ef404886270166032c26c809383f207ec4b14091803618d400d83bd077218ac01d84170bed014e1f0800700060f7406584d90e39007600d83e1000e0f5c00183dd003a014c0488635026617dc09f809307620ee41de8be90c5e18ac025841102fe18c409e844f0446189c06584d903f207ec4d48977059a2644140834105460342049c0530036024409985f7027e00dc31a83e1000e0f5c23f862d00da2eb4052862b0766082c1e0804705b60fdc2e2859b043e024c111813d04ae05d40c082050c2218c4058814d0df50296029801b012204cc2fb813f0c5a00dc31a801d082218c40c0844f027a0fb4106822b0446171431381f903f6035c29285290a9e16340a0845f0c660fec314826b070a0c24150409180a6006c1eb800307ba0efc1da83bb01fe18ac1628285027e17dc09c80ec80d72cfc06a4053803a0f840038053077e006c1eb83b908fe0f0404d83b30266066400380030d0a029428e80ca80a700740cb819900360f841eb805301fe0244035828508fe01b445082cd179600740cc83e101fe006c1eb847f050a065c03688a1059a001c1e283270caa038445d8393014901ae048805301fe0f8400183dd06560ec41de804f009605fc09e822309b22c540018007077a0ec406582ad003a065c054834d06a20d0c451806b10bd02a60018007077a0ec406582ad003a065c0cc80a9069e0d04460806b014902a655180eb131d024602980ff003a065c0cc83e1000e000c1ee809107620ef45f4804f009605fc09e8223019613640548003000e0ef41d880cb07ba2fa41a8834310c201ac45c40a98d0a2692048c05301fe00740cb819900360f841eb83dd08fe01b445a8aef07461a14052406d8036001c5fe4053826600740cb819900360f8400383d700060f7409f8a9d00da183420886090122014c142847f01720b5454c80a9114102e600d800700060f743c9872b01530b141db809a80a72a7400183dd17d202a413482d500a60d443c940a9827e0ef42df83dd00062fa454e80a9019e165c0c3844f0a46014c1a88a9881531e4c3c283530e51024609f8133153a00740cb806d0c1a104430481950332006c07a82cd01220ec41de86070b7e0abc06c86010a5216340a084b903f612ec2fd860f048610c4280409187c20f5c142847f0f1901b600d800707ae000c1ee83b507760f0c16282850136014c07a80a880a71ca416a889c803b006c003800307ba01b400e8053077e0ed41dd83c301fe0b1404d813f112204cc048401d80da006c1f0800707ae00741df83c1077211fc316809b026617dc09f82db05ba299444883391501007600d801d01fe04fc09985f6803b006c315806d07c2001c1eb80030c6a104420b86310bee060409f813d0456) (q (ReplayFast.packedGroup 6 0x46406a882b008e0fa400986d281ab011c06a8013023a0a9408d411d808e0fa413d892e8237011c1f4829702362b744a4411b86e224fa06ac013008e0fa413d8001125e0cec49b83f30d9e08444a287c905c20552060c3d307a2051c18b409f97a62e4a043c823010e011c13d887d00020fcc43f82a517a20a541ab82e105660b2413f832b063a0c544404087808e0fa4411888703320f9c441827b10fa2214152829505c22c2c0a98bd50e161e243d087bb022a2f12042caf506ae2e4a023c047047e003c023823f011214ca023c04701aa02244d940478476084c06a811d011209ec38086ff144204ec4b3807711e6089410e8197031a062c0f881f303ea07ec0d981db145e086c514870b049a1c143b3811b010e027c1c780c104a20cc404282e5008d086e1d28896842703540448a2500f208940cb807b01aa0224419896681ab0224117821301aa0224411822c8427035404482310426004c59d42138112084c0de8baf031e08940fc824284270dbc0fc821281ab0354044827b079d035608e833b01aa086c08c824d0112093e00988c8849b01dc112882b0475086e10d824f04b209341358224849b022403b824d119109ae19b883484b3086c1f28089049a2482127c33b0239093610e823a82771a1411d40d5849a004c04483d3120a232459d8077044a04ec5d7819b01aa0c540d8846b12460d5c5dd424d823a022413d80130676245a08ec089049a1b3c08e8918849b022413d891700262882121c07700f2262a11fc23b01121fa4044868510461f5403b8224847b04cc14f423b811208d61178a0e8183042406082b284630224117c013120908661e983d1043108b60098514844b0224112887a845704643c442258026211a0edc1bd03b50876044821d037a26cc10e81bd044a086a113c00d0ff108961f28089171e28aa10ec21d0112089403b8b95171a1faa112c089158e004c4b3421d8112004c4d9421b811224740098a26843313d414e8896842b003440e4213920a2b3c28a421187a200045a741cf8abe10020a6c14d039e1fe20a6c14d02a628a20cac2cd162a09bc195829b032905e60ba817918150836152857c8413098436a406b843e01aa07fc07701fd080e22888be8107116c041417d87ca1382054c07b0151033609f817d0199076e0e08a2c83b30dd424e41d5801a23c20e7c14f104107260df81c111f907164c18a7f0e062a1a0d3c49106f5050609b8ada80d701ac0a0401b8036069c51d836514a1069e1b3836b1465069656888fe834725d400988d681a308fc068820483431f443fb87b904021fe20cac35d16ca2b2a0c9c03107e5061e0a9857482ff099c47c826111e6098c47a828b04ce23e413088f304ca23dc0bf8bb3118905fe13088f304c623d413288f702fe06163998181859e308c159417f84ce23e413088f3066a210c195826511ee1b340c888f111b6063408481f1025a2ae418986e682f70fc4289416f805201bc379416d81b62c1a0b3c3e91129058e1df827e829723ac46e819b108104ee19b8333108d016e131826500b60bfa097c50509e5048600a8a20823b004c51140ff81b6025207dc25d09660f4401c8185080d03b626f80ec81ef00041e9839b064d03d61bb829681db03a434f40eb805209f2072c45b04ce2bc206cc27f05760a5206bc371012103560cd844881a3094c12d815c819f0efc36840b989ea102421c40b78556009a04cc7b3013102ce06280f7019502ae49c8371124d02a61e983d1075200cc5f48326814b0f4c048c3250651020e1d383268103093c079407189ea102421d406d86820a141a0806d04fe0a441e983e9064e09ec03d8071010226d45088bd51471020626e8013125e2f5447040718e96232a036c32307a60a12029c3e715be1624202404f88aa0d2c2c7404781f6144201ec1870b6500ee09981370eb100e61e88590803b29640cc8a18803723d4480836311f1000e027803d007200ec1ee800300362fa41dc8081003a04dc02385ff069e0b44029404f803600f41a68047807200ec1ee800300362fa41dc801d026e17fc16a82d113ad00f61ee801b077200e401d8003077a013c5f4832b003a1d6c01e8b150ead00f6001801b07720ef401c803b009e00741a6834f015500e600d83b1007200f402380eb000e006c1d887a3068a0f740018be901020074029c9c910da066c4f84047800e006c1d880390f460d141f083dd07761364040801d13a621dc0cd8a0a807b001c00d83b100721e8c1a28003077a032c040801d12a2257c0cd88588077006c1de83b9007500e61ee800300362fa41de83bb076200741f080070196136402980a90c8d006e00e801b07c2001c1eb8047077e0ed41e18285064e026c01c80b3007a180c07f813e807b011c1df801d07ae0a1400d80070786026c1f083b5064e00e405986530ba2000c096803d009e02aa01cc3e1000e011c1da832707ba000c1df82c507ae0a141e1801d09ca139c07f8039027e032c38e85d50caa181c01e80ec808f006c1f083d708fe00740238293137d011e00d800700da026c1f083d708fe020400e80a501062eb4059866901720f1404882db00a6011c01c82230c06033c1f0801b07ae11fc00e80a5000e01b404d8083175a02cc040866908c2199c05c8091078a0b6c02980470072096425b83ed0446180c10c85d1006e) (ReplayFast.packedGroup 6 0xa5414d826f01da0b543bf82d502661f143a740ed85aa1d7206ac2c91735034617a840b052a0a6c1cd8569057d02d606a811d01da03dc1cd82f5081615c446480b9124a03440c982bf0db203c40d780f51242137c1e083bf0d3e1a2405a86c2823b0bd406a8bb9123503b617a840b17fe0c6c1dc82be81ab035407680f786820fcc07b82d7050903b617a840b01da040e1cd82be81db0b6c0c9840b05ea15c407880b901a20ecc1dc86d9077e03b407ac81b03fe07ec4bc40ed81da15143c740ed81da151438a40ed835e15143a480ed0f1903560c980d505ae085206ac0b905ea102c0c982c3057e00cc1c680d51316207454f80e903fe02ea06ac2f5177102e605c80d180020fca05cc2f50172102c1d082be81730bd45fd8bff0772020c05c8376819f0a8c5cb40c18dea05f2052ca2f0722289204ec39716b9024e00383d701a5021e0038086811b000c595408987ae0f5458e408786e20292032c02f00c9021612b809c80ff09945944047800e0b645a04007808e0f9c043800711ce001c04388dd00fe021c0038ae70112023203fc08d00fe001c043804707d2052c0468087010a001c0438b2f008d02160c681f1066e2edc042846d0182137c506408981121b92046c007010e09ec0008c1f0f3a238404688e907e60cec471408d800e011c0438c1f04f623843ce83e711ce0cec46d88e30d9e084417081550f6d001e0438007011a024c4e486cf0d91024e00380870126159c046886700f20cec4e54093808e021c1f4800713a2024c4a8807b13960cdc0f9808c812701fc0468007010e011c058807d054a2f4414a831d05c209fc16482d705662722047c2e10e110236003808704f6271a003c27b010e001c2a8408587a6066c19b8baf17822e4a003c047011a001c038c2a5172d001e043804707d22e8c003807900f6021c04980710df2253a038c00700f2024c0cd807b01e2011c1f48bd7010e0f9c1e983d102760d5c18f837116e201c4047868107861362038ca03166a2832003c087011a001c0388077008e0fa404980850371024e0438134810b066c19b88bd0df20cdc2a489c113862ebc0d8808480e3021c04489b917021be460b4007810e001c000808d07e601c407487ef06761fb2038c0870dd5001e0788001011a0fcc023808707ce0f4c1e88007089e095c12d820500e207dc218829d09b501c61d7871d035e024c34e400781a201f40788001011a0fcc023808707d20f9c1e8800708760d3c067807101ea0a9402340cf875e1c7437880cf0d4206f427d8695038e078c0ee81df0d4a1a4434583ef08c62802003c0f1000202341f98047010e001c1d7871d0de206f434a8573048a071c0f08b3c819f072c08e8694800f01f4078808d008e021c1f483e707a60f440fb8437069e001c08181cb09a20efc13f84b105221b2c0e086930d36121434c4007808e0fa40038209052209fc1d980ce81a303c4000808d07e6021c06a819100e2034410c419183961a5c08ec1bd03822702081c3b3173903561d7871d0d45023602383e70896021c1f4808d01aa21cc502895d00f6027c4fc40d5823a03543678103108a003c043804707d20f9c4df894f137601dc03d8445035a21944dc819b066e1afa08ec087008e0fa400989bf129e01dc03d88651372066c5678337107207c406089c28207021c02383e90fea1f3c3f28077037a2ebc3cf40d5810e011c1f489b713e2255c0de8077175e21b2046c04707ce021c1f4800d002626fc4dd87e50d9e2f444db8357011a2cd41b889c0811b021c19d88a4810f0234043827b14220234043827b09b902360468087008e0fa41f380d50a7e2a3404f882881ab04cc046808701aa011c00082a517a20d5c08183f30d9e0d8414f831882070a54170879716fa06cc37040d582662f1c0828047010e0fa408c8a1a813b060c379408d81aa021c02383e700020a9408e807902660234409881115d6203c1f98845102a13a413f408d810e011c152811d00fe04cc03c829505c202c41f483e70d9e2e5c0e2844b069e09fc1d983c1077e0b7409f809d162202340818a8d15021ae422283930d69040e08181910d62119435b419188c6118435941038d5a1aac22f86a8813b04cc013809d022a0644081411d808e0fa406a8133023a20ec084411d8266011c1f480870d9e04744488b1b1501047602383e7054a2e5c225813317a2021c1f4811d151a2264547844515d62a2418e81db04fe04fc3418780823b021c5e3833b0449035606a81331636021c02383e9001a244206ac087023a0352112c04706b6224a08ec225023a011a112c08702660a7c0068001121e0fcc484421d801a1dea10dc213142507560ea87f683ef0f9c0fb8b168427004c19641f5934220120f9cbd30629076e02382a50e31046e5fb87f681ab00344264087810e0354115811a810f07d40f9808700ee01fc1ac86df03b507d65ea80d483e7021c03b80d504f62f544b441db808e021c03b807f10e20a9414a82e112d62f441ab81b3808e051e18a8b910565046e02383e702360354043807717aa25ba08dc0d517aa046a09dcbd1008d046e06a804707ce09ec009892b109e027c49e40d5808e0fa41f380d514ae004c4a140d5808e0fa413d80d5010e28e403f807904f2293c08d8a45023b0a94575411b808e0fa406a88ff04f628e436786ec81ab)))) (q (q (ReplayFast.packedGroup 6 0x74600688e316f223da0cec19b137d06664328199110d04560fd8aba803b00745bc811517dd05ee207826a822b003c00e41078852131a07ac5650e7902ce17281f6809f03940038398803b013c00e80b300da035c06387f8816700741b8854d01e900765df80b30ff203dc0278bbf01661fe400e8801100e201425087f70fca20140cc880703961ee412d81c1035a041c35d811515fe2cf2059c04f00ae0034480404f809e0dc4059817b17a21fe20bdc0b3009e0dc407ac00d17a223ca059c22b009f02cc02788db11e2240c4808bbf11e603dc10488fe809f06740e880f502f6117422a804f06960d5c0ea81c10aee00340c5849f11662eaa0cec1d101ea05ec5d48b4682f707540e0800d03161f940cb87a081eb07540e0800d05be1f9200ec1d507da02cc5f1801d11e60b3406380f500ae240200ec6f107da02cc0bd801d040607ca00ecbe3003a2f240e8417b87da02cc0ce837102f507ce02b81d0803b07040c58199003a28ac0f98804833b07441f680b304c606740e0800d05bf2e34402417b81ca001c22d8090810b05dc042417182e205ea0f5c1eb10a508fe11f8ae684b701e412d40b5861e02d206ec07b01b909d60e0818b032e222c03c8274826b0e5c5fc82b680a7014c09a844d04ba12ca161c3970855089e11388f2856b0fd415a40dd873e1062059c2ad0166030406e8bfb05c20b0c5ac8902858700345ac8808816702cc3f28291801a236a114c1fb16a9069603d82f48167075405980dd8aa623ea059cbeb17f601ec1cf87a301660ab41488be3034a03741a282c3013606ac11482df078906964d181fb05f200340d242f98f4220142b7871085eb0e7c3d140b3805601ec070839f01650ba6017827485cf004c471412596f2155208cc11915a62ddc092842c85cb001c24742d9800e0832169c16d18490b2e1c980c0858f0cec06042c5818e2992161c12318090a9e00b829280731ebc1538038857f00bc14e40db805e036c38342bb94e60a143bf40fb8026246a01cc45b06e20da41ce87a307760abc07d8038855f134428184d881570a640558932840b114c10242a3802e1372150c0131211043e0c5810f020d0a4e009892684b70d241b4414588b6051212cc0130e1d09465bc824f802e1bf205ac45b081a0a4c00380b48487001c141423f8142237a11dc031001508de03b827484632b74476422d802e068c5bc840d01461bf210cc4450d4d068e5bc80130dad04360078712816b020c086845b074e10341dd84d9016a13420bec00f16d903de07b813a82ab235c4688b6911a903ee07d86ae828b0e740a2412f818e115422340c1837a068c0aa80c112ee0864116823b046225cc4b7897707221ba424184df047e25a40be8b5d15862dcc18282e7098608dc09784a7065e119a11fc25112ed08c64a7825912d22b0c5b982e105d61f44168853918421d12116c155118a064c0aa81a3043220644b64219837a05541168215977e259a060c155129e030410a8973171e259210ac259045903060aa80c112ce06f41218195842a259a060c15512de068c4a781bd0182259c13083e7011a25c4099823e818306f40608219032a06f2060c45712da0304118423f8a722fcc16484ef045908ee5f1822c832700544b44155847e05540c981bd028f2f441528357052a0b840a34193832608fa0e1c22109a9064e0e181551032068a036c371162e0e740c9806c8423004c00782108457031c06b4155849e06f40aa8215179e0d7c11d41558346096c0de8215032a08aa001c00302a90a760018b888527000c59c428f80062c72064c00301910a2e00187a6850b000c16540d38006034a141c00309d90a0600184c484fb000c55e419d8006067213dc00309ad09e6001856a84eb000c58440f9800603e2005c003001509ae00183e2818304cc060425b838608fc0de81a30a6a093a060c3f90181080e00183e504ce2bf4257845706e2080c24d84f7099211e40e34251854a094212cc3e9041904761a4811c82fb0ba45b9413b827605f2128c29706ae14ba112c0030449084600187b5157a1cba0d1c1a30422253c4bb8bcd12c908465bc8210849b0b3c147424386be25a211fc0170477004c465423192e620bc4388446845b25a400a88c48457005c3ed42258fa62af43a34113824a044a10ccad912e5068e0d18057037908565df81bc8423004c461420b818e111a102c003040905f60be83b302d504ee1b88347027506f60de896a8413128426f819908d1035e22c80d6840b0f9459c41f7873a1e8a0f9c2ef171501fe001807e81b3000c36282a5000e036458441e395f2008a0eec1fb1435076e50e80131225073e479800f0f79071600789768387004c46741bd802623320dcc1f90a6106ce24c89f7093906c60a9814f0ff9039600180e4820706c4081839b00d906c61e88300832711645768323000e09d42be4191873a20b20bec34708aa0c8a0aac04700fd04ee1f48455114e0efc0b5411d854a1b1408e827f07a6082a09ac2a307ce073a08ec007050503de15181c2816b02d41b8850281eb2f2c57640d5854a2c7a05cc0d5016a02e417a819301ea2ffc1ab8bb901ee232400687d481ef2d5c412800d124903d601983f281ab02d417a80d517fe102c3af82be81ab0bd406a40ed801a1cea068c811001a242a05ac0b501a20fcc01682f50066) (ReplayFast.packedGroup 6 0x1f843ca400180320dc400e855901ae0ac4000806d058a07cc0098191136e288c522832b15a900e6131808702f5000600c837117d6006422c8263003a021c135837105620a642078019003a1164131808704d609ec1b8855903661334040801d003209ec06b837103220ef42ac839d00f20ac406081ad0d0200045bc80130295000600e8371056209ec060855901ae000401c807900e2283c43c81071361019612e815e80a72de413b404f840626da01ec1c103160af42bb4039853a001c1a086c4803300f40ed803d0032074400e80391212013c5cb80cf053614f4482404f807a00e400c88f1121e00741318be3120a031c13e81410e6900e60098019003a1ebc01e8a190032074401e8039143e284c00e82c304f6259201cc01317c6116c00e8039141d00f600c801d0f5e006401e8053009e251c00e826317c6248c063827d02821cfa029c03d003207440df804f00ca02440d28053013a24d408a893a813b098c04e814f123e25145d7885104f203d204ec563038a09e41044091803200f4027806509fa072c0d78119037e2b7446c81fb09d61b02032c01d04f6074402b8add0379013e009803d8032007401e827b12ea0744523804f026a298a027c01d08b62f8c5168039818e00e4048403d803200f447e804f120601940fd81a5023a23fa032c1d111ee013c48182c31189013e0e888f708b62f8c10588f2807b006401e8065009d01c60cc81970339019600e802f0455013e00c8195007b007401e807b00720eaa01ec03d03ee0514053403d816a2f8c06380571445006600e8019017200f402789091226015c13d8915017224244638071174e2412027c03d0032013c009801d05320d5c5cb829b01720bec50e8a171426027450d811707b20374032409d8172284c09d8065977e283a027c019017200f402780710026283c4b28a13174e287a027c80d0026102400e829906ae2e5c14d82fb142e02cc08b8a1a807b006400e82fb009e03dc08d8149013a00bc055894d03f604ac0a1806500c62c4c01e844f087d02ae0df801d05320d5c5cb848d054a0a6c2b1818b124a252c2318270813b007414c835701720c3c143812f0156253446b894903fa02720a4c013023501c6038801c8237007413d804f01ee006405c81b90236231447b88ff013a240a08dc01d032a05444e040f7834a006402780b9023603dc00e830f050e004c0a480ab124625345d388d6829306fc56e87aa823703dc00e81a50172046c4798bbf11ed046e05c819512ea28b45318a47072e2c8c0a4404f803a006408d827b009e007414c8357002604bc46b894905e6051442a412f837e2b4c0fc8154809f0074204829906ae2e5c14d82fb025e09ec027412f920223ec08b88fe809f0074027812f12ea086c516415192ea1f840a4c2730ee904be05c829906ae04bc02b8a40825f07040c78b6903f225ca08dc0b30033007413d811b0032040c09781490a82004c4638c091229052650c8a1d12ca284c1618a1e825f046c00c812f16f2237400c811b002604be0818a1d00ae284a08dc01d04f6006408d810316f2030400982308237007413d801902362314097813b11fd04be0fc811d95a2236a08dc01901ee046c4ba8a5f17aa270208dc0f7023a029e0e08233031625cc0cd885a8033007400c80a711e2241413d890f118e2aec0ff891508b602d41058908814f006429d80130236006450e8a0f142e069450d84a1025e287c2758489014e122a08dc013003200744b28a1d141e285c08d8a1b094204bc50f82c309120c2c509412f816a284c097817310f104be05a8a1308b6007403c8285049a1d9208dc019141e084c0978a12820f007413182cd018e04cc13e8ac10ec9006600e8107003223f44a3827b02332b744694019803a09ec083801911ae1b8c480401980322b7446881191185006600e8051050e231436d86dd03f204ac0c787c502a205240da818d042e00645bd4107820e06ec08d84350392004c52c8a550942158c52e83ab06ae15da0ddc1a5023710d40e48013158e25c2083c1bb0236090c009821d003a297c4ba810705e6222403c80d28487004c1218a5f12ea0bcc0a288888487004c0e080b508b6007418782430466062c4b981bd12de066c59a887106ae0a1419487f10e89090e11989668237069408d422b8382158c13a89c28237046c10e82130026041e5318975148e07f42ba8397020e0ada10ec013032b0704119856312ed046e0ca8013023628b210dc01d04c6031c13e83eb0ee90656009821304660652109c455003a00c417b80a307a20e6c1a182c1077e229a104c8ef0fbe1d020e8c7d9003907164a58baf10ad06ee13d801c8237031c0fb401d803a0744081c2d70205020e00688f6803b007404180b902361ff400e80b90425046e041800d003a02e43a940838106046c10e80838106061e5f8800f0521020e04187c7001e256a041c18700f2020c06387a48107061c04181bb001e01ec03c800d10861f0c46241bb801e268a0c3c1bb0106061c0e2828b00fe04543e887cb0e210716404828b01ae1f8c56e883c830f061c0dd8083051607140fc85928407065c43f41bb803a086c041801d03761f0400e8203003a003c52181b10ae9080e0078a48837700740dd408383a2090c0e8845b074e10340418aed07760aba0e8c01d03a22f6a0f9c0c71231)) (q (ReplayFast.packedGroup 6 0x98c1ea809905560ffc23b83bf000a0132013c06501d602dc01340eb84aa0014037813900be03fc07940b7801207a43bc4027830e04f4133826104c6099405b802703ca03fc075810c816f098413180b702460aaa05bc25d04c2098c1ea8481016d0466133826104c6046a039c26704c20f7c13183d508fa0462032c25500c90096130826300e60aac01240df84ce0f7c131808d02760dd424d408d83da07bc3eb401f80de0024002808d003e01bc0468009000a081c065c0e10195023600280e10119034613383df04c60014037816f00be04d404081d8810b098c042816101a2057457b807302ee0b4a068c26707be098c12284fb03b102160428009000a05640ad801d04be007e06f801f01a104f65bc804f04c61bf209dc1e103be1f5a09cc1e703ca1f5a09ac005048a091c02f412f805a0496131809e81b30acc1378a22819b12440d3800106ed00ce0068013005b00cc3fc802d0ffa0b34159826f05c20a6c14482950ff500ce0168b75019a1fea016c0d900661f440168711026e1f143fb40d9824a1fe45ba87fb01b2000c3d08711025e01645f6412f8ade061a06cc0cd069e0362066c7fd019a051c3ff412584ca03343ff80a10015033600080cc814f0004053411d802a284207dc01501f5041e00c810682370d5408cc37d07ee006c330411781ea28f208ac01d036d042e0178062806b00d4059cb790df901e647a80b311b6042c47b80b911fa000c399822900f2240c42487b882170ab408a40b391ea236c00c8bcd120602e447e800111f223cc05080b5021602cc5f5844311fd045600c88f481ef0bdc22040eb81d6200c3fd87fd0dde1f42075c0f7059603aa086ca3f1466289425187fe81ef03ac574881f146d03ae52181b10a71038e04f80cd96ea1fea05ec4a50342027e00880f6809b03340264085810a027c045c0d70112022a04fc0d7011605d407180ea811701bc014815f04960bf40304085810a034c086806f005201f4045805f017a0b6c04f408b810a02240af8253027a0b6c5c2408984ba05dc044408584ca09e4042816f04a6095c045408581a6099413c808502be094c045c13d0f3502160148175010a03ac04587d6821b01bc014827b021a30ac0b7410d82f2057c1298c2882171ccc21788fa820f27b451840fb8ff603de00688f481eb005448140ed96f2094400089cb030e098c05289c5014208ec00c825081bb05bc06d83b90d990166043805881af0bf456240d180521f32067c0a10f51032600082a28127024c00c40b580fe0062059c40d040902be05080d28157005c0be40a596f20292053c017090d02961278187010e006204fc0290e0d014e1568052813b239400088e0813704e416a803e812700cc11b409181720062047c3ad033e00cc1e080ca807700ec094408d8766012a044c06f1849021e049820c810704dc14f4075826e2b82038c3e908aa0732035c3e7055215f2027c01713c500d615680348033013c00c82a1009e284c00cc01905b201aa00cc001009e014c03580190182098c005802f028e22a2035c053009e0064035822f014224a2035c053009e0064131800b00d601c4064802f0aca0432038c26300a6013c00c800f0aca0892035c263001625e4017810a80a7014c16c80190182013c131800b005e0752029c053009e01ac036c0a1141d01ae1318019018203240278a0f0aca1d92029c04f000201b4533404f806a00e41738b790073013c01a8053007208341f4887f013e291201cc035003200e40de404f806a01ac173804e80d72de4027c019006a06f41318a23136e031c064876b026200e402781088073098c1478038808301ac0204057806a014e0008a3e806b00d402b8053006b051c01a4059854a03540f1807504ba060c0578b3c80a7014c01a82a5011e0a52029c03505b20064060800104c603243b6403580a615940298035001e016413180c7001600bc064825880b3098c02980c70032084401a405780020492029c053006b0164038808300ae159413180c7019200d4043877707220ad2043c263011a098c58a83350aca1dc43918307051e1c4202bc03500ae098c06380c90aca1dd41c0877680af098c06380c90aca015c3ba40358002098c06380c90069020e00c821480e3016400c896700e2020c43d88231365020e131828f0ff2020c13182790ece00040528ad6810702341838a2880f304c414f4071945a00045128057014a19fc479406d803203042b2800104c6031c064806d0e2e0004076406d818e0ba202cc019000e01641428bbf12ce1d9c4d9808902722d8443d4059977e089a01ac5650ed9006600c8035139200d400c8b79142500e604187fc806b01c4152803500720064131820d17a20a541e883d3000e0fa41ab800b01f2016459b81e303d60d3c0b1827f07660f0404d81ab044213645ab806c806b01c401c82a50162098c1068297000e0d5c0058035176a0a9416e827e80e301c400c82e280e31b8c03880390402006447b40718032288a01cc019000228fc000888e80330cec0008019054a01c401c8b9701a101c600c800100722a1c00089cb041a00041528287000e0a54170823d10221c2415d40398032000409289b9000207e45ea8a4f01aa2934440401d80520ecc1db870680330cec5df800101f62892000c01d00320dc422c829900020ac401c406d93ea) (q (ReplayFast.packedGroup 6 0x260198008807f001c14e403d820e006c19d8976806f001c03f4033800e02d2014c0ab01f5003e007809e804f1b8c0764021800e03e200dc00705d1002651e8011001200a401640098012001e01b8019003600f40288027014200cc03b896703f200dc0108a2d009a001c05c8281009606bc016814d02c203c43464033806e009c050802100a200f4516801b061e0134003807d007e041c1408a2f03f600cc07b85450ecd00fe0228036807b0b6401b402180a2008400d8027009a1f7400181c1014200fc2b1803d08a628ba01fc0510042006c013804d0fba000c01b8019008e0162010c051004e0084003803701420834513403d809a009c1b3801b000e0c54195803c806f014402d801b136a1a1441182ec804301ac026801500a2009c0508021144200dc00d803f145a010c4d9403f80a2009c0508021145e006c435804c8043014401380a1144201340108051004e028400c8a20806f009c02880a1009a0244090401b81da00dc00d8a16806f013401b8be3002a008a01bc027061e03b401b401b804e006c01f80a11389006e02d805100a62844083804701721d9450c8137010e006a029c051142201160288052807f014402d8a11004e0c3c0288037000e00fc08380b9026628641bc8560807f009c1878147006d009e0268013008a01340138015007d009e0228055004e013202ac04500f60004026868503250116026805500a201140638057144a021c019404580a20114026405b802a013202aca1500a3004c026404b9092012c517404d80a20154026805d00be014402d80a1018e027460987ac80bf014402f80c7019d017e02a8051009a017600c891680ab029402a4051809e005c028405b81da23c202ac05111b5013602688db009a0146478868510460d62026c0a500a201344648077108e241447988df032e08b43b7892480a30134003805100aa01ec14188d880ab02844a0822d00a901460268051047d0156462807b11f10146050883f06422172026c04d00aa02840288079018e08b43d6809d0f8624c202ac04d000e24144798917045a000446f8925123607f45688921039e028c1ec820e80a3242c0008906809b005c478868511b5012e5078053020e0e540fe80bb01ce02e45a681430d8e0532024c685141d010e5178bc30492000a01fc001136900de0368a14806b0b8401f812700ce01540a1810b0059009e000811c803f00040648b7e801705ac1648103003e059c03d80c108ea002c00082a6804b009c084401f804a007c015c001022d007e1a381910002007c1bd402790fa065c5084025814e005c0008b79045a277c01a89c6803f0fa40b5807108b206441ce83bf003e2a5423b80cd038606a2011c0ed1421007e1dc8bde803b01dc01580088007000c52c8831147202e4083801d177e28aa00ec8311472000c52c82a5172e07d2001c83114720074527802500060cec0834003906228e40118a2b17c6295c2108087000600b40b0801f027e112c0a982188047007452789bf0142009c083807f0ee604c400d8027020e00740114027803a293c0508831147200941c9881f005a2c8c1428772804b009447f8015006628e40008005149e028400c80871455009647f8973004a00340168015147203f400c40258ee629844df813103ba04a2011c0af149d00864248032803f04dc3b9401d800220c451c401b853e00b2005c3e913da08345184005800a09f2004c00b000b001409e8124800b04f4016802100122b140ad800500de018400d826707be098c06f81c703b20214040401b827a099c131817f06fa072c00d863b002a28440e08a3a80130024011801d01a227ba00ec265001203040118021084204f41338263006e0df40e5801b0c320074028806f004d0076131826700360df40bf802d01d203c42f3400984c6099428d800900460084210813d04ce0f7c1318005006e27bc028805f01de007401281c7004e076427a801e804f099c131837d0036169431d816900d208e40ab8516804b0f7c1ea8139011a037c013826d023100764f780db059205b4011800500be03bc170813d04c2099406e854b178a0a6c06c400980120094002801d0195009e09c808d01be01ca00ec01d13dd009613182650a36008c010802701c2002400280250189009e0588263000a0f6c132803700b6090406180bf0b32012402585c30446081c17f8051004e10ec30f84cb0df6087c311402787be0f6c51a83bf09a1009613180050096017c15c402385c200240118025022a04f4133826104ca0304013804304ce099451f8a13040205fa021c26504c2099c5c58027944a1c0c5114025827a04ba011c26304ca017417f402184c6099401183030042022a011c13d0042098c1328025004600b2012c00500de2b14030824b0112057a010c13d000a009c037804300420b84030824b02be05d40b680f28043013409e8021004e010c0378051015a001401b80610b42092c0af81c702ca05dc012863900d217bc1f681d3023e1462026c26304ca0bf2022c0151465010e131826501ad009e1318265005a0c0c011c161004618540088153146d008e0118a3105de28da011c2f105d6290a010c02100de061c0048027004601141dc8096804f04b402186f50129008e010806f027a1b9c133826304c202f2010c021000a013401383b90042008c004826107be) (ReplayFast.packedGroup 5 0x200140018007021e00240808113031d00260008003000a043c08881890255001e0018b77000100160768003800600060008251030e00ac000801b000900060008013020e26e40c38be500360b1a002c0270181000e0018011001e001411a8823008a2d5403a81f10012001c01c4003802a002c00c8015001602e4099801710460074016829f001a221406a8002803b0054043800a802f005400580b90266286414f802b0059005614380048023004400280151046005c0198722802f005c0498004802f005434280110e8a00dc0604015800a00440198764802304dc00882d5021209bc20e810503ae05c2008c2d5026e0014008810717e614e2008c133053e00b401882f70846050c03180670135003e0248966800b001400f8106800b002c002800108dd0016005800f0022005401680050e65003e005800f02620ab41688685056600d4060400f8302283c01f828d12ca00bc007400b8016008405989b50262005c5108023003a0b3c50881f9056600d44b44023801600ea00bc0b3136a005c004800b004208a401140178166005c00180b3136a002c010852d0045005e25c80b3136a002c010813108ba005c43e858b059228443428041083d005e01180b3104626d2005c04b000200741568a33001628845d0801710f900863b48b790eb1007e01580e2803b00740838023136a00dc3b4803d008500760be801d0056041a00ec02b0525005e0008a33020e00745d98968802700ac0c340018002007a007c011005900360998b1b0d0a14b402389708017008400740018002005c00989b50026005c0058029001a00b40008769004a010e3f08968804b04c40008267051e0092014c00b0002001401440138026002a00bc015001700040058017124e0c3c0268455008602a404e86851195010e02180010016005c49689270816099c135404d8016005c000892f124e0c3c02680a9013a2f54465404d8086000400b892d061e03944988bc30139010e0058001002e249c01580370f7e020c39b4017809a0014005802b04f61ce40de81f9025204c4027400b801609a402880528017005c00088db11e6002c0018bd5001e010c4624017802e014e187807916f20272028c001002a005c0078005030a23ca026c001001f003c5c1404b800a068a023c771003a2212022c87b003a1d9a003c007011d010e00382be807b001c145402b800e034a002c0070009002601580070012294c0218107007a28f4008802d057e0a344bb403d9346010c01e8a52801328bc00480450086060408340458086006451e400980121dda021c0f5147a001c05c8a5d00121ddc06980830059))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21263 : (runProg 6 (evenMask 217) (s21263,get4 s21263 0) p21263).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [15] 0 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [63] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6281 := (m.poolC false [10, 57] [15] 0 0 (by decide))
  have Z6283 := (m.poolC false [10, 57] [63] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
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
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h66 h68 h75 h82 h83 h85 h89 h110 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u32 := Z1625
  have u96 := Z1626
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u110 Z2472 110) 112)
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s21263 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),(R Z7101 u83 83),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1489,(R Z7554 u82 82),Z1489,Z1489⟩,(R Z2675 u115 115),Z4338⟩,⟨⟨Z472,(R Z7220 u83 83),Z472,Z472⟩,⟨(R Z1761 u66 66),(R Z7709 u89 89),(R Z1761 u66 66),(R Z1761 u66 66)⟩,Z2998,Z5060⟩,⟨⟨Z894,(R (R Z7330 u75 75) u83 83),Z894,Z894⟩,(R (R Z2027 u104 104) u111 111),(R (R Z3261 u111 111) u128 128),(R Z6411 u83 83)⟩,⟨⟨(R u96 Z1242 96),(R Z7438 u89 89),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2248 48),Z3860,(R Z6989 u89 89)⟩⟩,⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z7133,(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨(R u96 Z1546 96),(R Z7588 u83 83),(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2787,Z4414⟩,⟨⟨Z522,Z7254,Z522,Z522⟩,⟨(R Z1844 u4 4),Z7755,(R Z1844 u4 4),(R Z1844 u4 4)⟩,Z3054,Z5293⟩,⟨⟨(R Z1015 u4 4),(R Z7359 u75 75),(R Z1015 u4 4),(R Z1015 u4 4)⟩,Z2125,Z3451,(R Z6903 u82 82)⟩,⟨⟨Z1327,Z7461,Z1327,Z1327⟩,(R u110 Z2329 110),Z4020,(R Z7040 u83 83)⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),(R (R Z7174 u75 75) u82 82),(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1601 96),(R Z7606 u83 83),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R Z2839 u115 115),Z4518⟩,⟨⟨Z651,Z7291,Z651,Z651⟩,Z1919,Z3121,Z5662⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),(R Z7382 u75 75),(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,(R u110 Z2167 110),Z3615,(R Z6931 u75 75)⟩,⟨⟨Z1376,(R (R Z7499 u82 82) u83 83),Z1376,Z1376⟩,(R u112 (R u110 Z2389 110) 112),Z4134,(R Z7060 u75 75)⟩⟩,⟨⟨⟨(R Z348 u67 67),Z7194,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7631 u83 83),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2959,Z4652⟩,⟨⟨(R u110 Z706 110),(R (R Z7311 u75 75) u82 82),(R u110 Z706 110),(R u110 Z706 110)⟩,Z1977,(R u54 Z3167 54),(R Z6255 u75 75)⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R Z7409 u82 82),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,Z2202,Z3735,(R Z6956 u82 82)⟩,⟨⟨(R u96 Z1445 96),(R Z7532 u82 82),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u113 Z2519 113),Z4210,Z7080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7106 u83 83),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z7563 u82 82),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,(R u113 Z2718 113),Z4354⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),(R Z7225 u83 83),(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u3 Z1772 3),(R Z7715 u89 89),(R u3 Z1772 3),(R u3 Z1772 3)⟩,(R (R (R Z3020 u51 51) u57 57) u187 187),Z5146⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R Z7345 u75 75) u89 89),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,(R u48 Z2041 48),(R u48 (R u32 Z3283 32) 48),(R Z6437 u83 83)⟩,⟨⟨Z1255,Z7445,Z1255,Z1255⟩,(R u48 Z2255 48),Z3874,Z6995⟩⟩,⟨⟨⟨(R u65 Z221 65),Z7138,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1558 96),(R Z7593 u83 83),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2807,Z4430⟩,⟨⟨(R Z590 u4 4),Z7259,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u68 Z1860 68),Z7775,(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z3075,Z5436⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R Z7363 u75 75),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,Z2135,Z3456,Z6909⟩,⟨⟨(R (R Z1354 u82 82) u89 89),Z7467,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,Z2339,Z4042,Z7046⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z7179 u75 75),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 Z1605 96),(R Z7611 u83 83),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2865,Z4538⟩,⟨⟨Z668,(R Z7297 u75 75),Z668,Z668⟩,Z1924,Z3133,Z6101⟩,⟨⟨(R u21 Z1152 21),(R Z7395 u75 75),(R u21 Z1152 21),(R u21 Z1152 21)⟩,Z2171,Z3619,Z6936⟩,⟨⟨(R (R Z1408 u83 83) u89 89),(R (R Z7514 u82 82) u89 89),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,(R u48 Z2405 48),Z4146,(R Z7065 u75 75)⟩⟩,⟨⟨⟨(R Z374 u4 4),(R Z7205 u82 82),(R Z374 u4 4),(R Z374 u4 4)⟩,⟨Z1712,(R Z7693 u89 89),Z1712,Z1712⟩,(R (R (R Z2968 u50 50) u57 57) u186 186),Z4666⟩,⟨⟨Z735,(R (R Z7316 u75 75) u82 82),Z735,Z735⟩,Z1989,Z3211,(R Z6297 u83 83)⟩,⟨⟨(R u32 Z1209 32),(R Z7414 u83 83),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2206,Z3759,(R Z6962 u83 83)⟩,⟨⟨(R u96 Z1452 96),(R Z7538 u82 82),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u113 Z2556 113),Z4234,(R Z7085 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),(R Z7121 u89 89),(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u32 Z1521 32),(R (R Z7579 u83 83) u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u54 Z2748 54),Z4370⟩,⟨⟨Z497,(R Z7240 u89 89),Z497,Z497⟩,⟨Z1796,(R Z7731 u89 89),Z1796,Z1796⟩,Z3031,Z5242⟩,⟨⟨(R u3 Z953 3),(R (R Z7350 u75 75) u89 89),(R u3 Z953 3),(R u3 Z953 3)⟩,Z2084,Z3337,(R Z6888 u83 83)⟩,⟨⟨Z1307,Z7452,Z1307,Z1307⟩,Z2312,Z3881,Z7009⟩⟩,⟨⟨⟨(R u65 Z233 65),Z7144,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1573 32),(R Z7597 u83 83),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2821,Z4454⟩,⟨⟨Z618,Z7265,Z618,Z618⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z7815,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,(R (R Z3099 u108 108) u128 128),Z5491⟩,⟨⟨(R u21 Z1101 21),(R Z7369 u75 75),(R u21 Z1101 21),(R u21 Z1101 21)⟩,Z2140,Z3536,(R (R Z6918 u75 75) u82 82)⟩,⟨⟨Z1360,(R (R (R Z7490 u82 82) u83 83) u89 89),Z1360,Z1360⟩,(R u112 (R u110 Z2375 110) 112),Z4078,Z7051⟩⟩,⟨⟨⟨Z300,(R Z7184 u75 75),Z300,Z300⟩,⟨(R u32 Z1642 32),(R Z7616 u83 83),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u113 Z2921 113),Z4570⟩,⟨⟨Z676,(R Z7301 u75 75),Z676,Z676⟩,(R u54 Z1934 54),Z3152,(R Z6127 u89 89)⟩,⟨⟨(R u21 Z1163 21),(R (R Z7400 u82 82) u89 89),(R u21 Z1163 21),(R u21 Z1163 21)⟩,(R u110 Z2181 110),Z3656,Z6945⟩,⟨⟨(R u32 Z1414 32),(R (R Z7519 u82 82) u89 89),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u113 Z2507 113),Z4162,(R Z7069 u83 83)⟩⟩,⟨⟨⟨Z382,(R Z7209 u82 82),Z382,Z382⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R Z7697 u89 89),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,Z2985,Z4698⟩,⟨⟨(R (R (R Z772 u75 75) u80 80) u111 111),(R (R (R Z7321 u75 75) u83 83) u89 89),(R (R (R Z772 u75 75) u80 80) u111 111),(R (R (R Z772 u75 75) u80 80) u111 111)⟩,Z1996,Z3235,(R (R Z6351 u82 82) u83 83)⟩,⟨⟨(R u32 Z1219 32),(R Z7419 u83 83),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2229,Z3763,(R Z6967 u83 83)⟩,⟨⟨Z1466,(R Z7543 u82 82),Z1466,Z1466⟩,Z2647,Z4286,(R Z7089 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R (R u3 Z113 3) u4 4),(R Z7127 u89 89),(R (R u3 Z113 3) u4 4),(R (R u3 Z113 3) u4 4)⟩,⟨(R u32 Z1532 32),(R (R Z7584 u83 83) u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),Z4400⟩,⟨⟨(R Z509 u66 66),(R Z7245 u89 89),(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R (R Z1817 u67 67) u115 115),Z7745,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,(R Z3046 u115 115),Z5255⟩,⟨⟨Z993,(R Z7354 u75 75),Z993,Z993⟩,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z3394,Z6895⟩,⟨⟨Z1316,Z7457,Z1316,Z1316⟩,(R Z2318 u46 46),Z3996,Z7035⟩⟩,⟨⟨⟨Z261,Z7154,Z261,Z261⟩,⟨(R u32 Z1577 32),(R Z7602 u83 83),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R Z2834 u115 115),Z4484⟩,⟨⟨Z634,Z7271,Z634,Z634⟩,Z1899,Z3105,Z5583⟩,⟨⟨(R u54 Z1114 54),(R Z7375 u75 75),(R u54 Z1114 54),(R u54 Z1114 54)⟩,Z2156,Z3589,(R Z6924 u75 75)⟩,⟨⟨Z1370,(R (R Z7494 u82 82) u83 83),Z1370,Z1370⟩,(R u112 (R u110 Z2385 110) 112),Z4114,(R (R Z7055 u75 75) u83 83)⟩⟩,⟨⟨⟨Z330,(R Z7188 u82 82),Z330,Z330⟩,⟨(R u96 Z1648 96),(R Z7627 u83 83),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u113 Z2933 113),Z4610⟩,⟨⟨(R Z697 u46 46),(R Z7306 u75 75),(R Z697 u46 46),(R Z697 u46 46)⟩,Z1957,Z3156,Z6203⟩,⟨⟨Z1184,(R Z7404 u82 82),Z1184,Z1184⟩,Z2191,Z3708,(R Z6950 u82 82)⟩,⟨⟨(R u32 Z1431 32),(R Z7524 u82 82),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u113 Z2515 113),Z4178,Z7075⟩⟩,⟨⟨⟨(R u65 Z441 65),(R (R Z7216 u83 83) u89 89),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1752,(R Z7704 u89 89),Z1752,Z1752⟩,Z2994,Z4722⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z7325 u75 75) u83 83),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2019,Z3252,(R Z6363 u82 82)⟩,⟨⟨(R u96 Z1235 96),(R Z7434 u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R (R Z2239 u75 75) u108 108),Z3829,(R Z6982 u89 89)⟩,⟨⟨(R u21 Z1483 21),(R Z7548 u82 82),(R u21 Z1483 21),(R u21 Z1483 21)⟩,Z2666,Z4322,(R Z7097 u83 83)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),(R Z7103 u83 83),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1502,(R Z7556 u82 82),Z1502,Z1502⟩,(R Z2676 u115 115),Z4342⟩,⟨⟨Z478,(R Z7221 u83 83),Z478,Z478⟩,⟨(R Z1762 u66 66),(R Z7711 u89 89),(R Z1762 u66 66),(R Z1762 u66 66)⟩,Z2999,Z5098⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),(R (R Z7331 u75 75) u83 83),(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,(R Z2029 u111 111),(R (R Z3262 u111 111) u128 128),(R Z6413 u83 83)⟩,⟨⟨(R u96 Z1244 96),(R Z7440 u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2249 48),Z3861,(R Z6991 u89 89)⟩⟩,⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z7134,(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨(R u96 Z1547 96),(R Z7589 u83 83),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2795,Z4416⟩,⟨⟨(R u3 Z530 3),Z7256,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨Z1847,Z7767,Z1847,Z1847⟩,Z3060,Z5303⟩,⟨⟨(R u68 Z1035 68),(R Z7360 u75 75),(R u68 Z1035 68),(R u68 Z1035 68)⟩,Z2130,Z3452,(R Z6904 u83 83)⟩,⟨⟨Z1333,Z7462,Z1333,Z1333⟩,(R u110 Z2330 110),Z4022,(R Z7042 u89 89)⟩⟩,⟨⟨⟨Z287,(R (R Z7175 u75 75) u83 83),Z287,Z287⟩,⟨(R u96 Z1602 96),(R Z7608 u83 83),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2840,Z4526⟩,⟨⟨Z660,(R (R Z7293 u75 75) u82 82),Z660,Z660⟩,Z1920,(R (R (R Z3126 u53 53) u57 57) u189 189),Z5745⟩,⟨⟨Z1148,(R Z7385 u75 75),Z1148,Z1148⟩,(R u110 Z2168 110),Z3616,(R Z6932 u82 82)⟩,⟨⟨Z1378,(R (R Z7500 u82 82) u83 83),Z1378,Z1378⟩,(R u112 (R u110 Z2390 110) 112),Z4136,(R Z7061 u75 75)⟩⟩,⟨⟨⟨(R Z349 u67 67),Z7199,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7632 u83 83),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2962,Z4654⟩,⟨⟨(R u110 Z715 110),(R (R Z7312 u75 75) u82 82),(R u110 Z715 110),(R u110 Z715 110)⟩,Z1978,(R Z3181 u46 46),(R Z6281 u75 75)⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R Z7410 u82 82),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,Z2203,Z3737,(R Z6958 u82 82)⟩,⟨⟨(R u96 Z1446 96),(R Z7533 u82 82),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R (R u113 Z2521 113) u115 115),Z4212,Z7081⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R Z7118 u89 89),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z7565 u82 82),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R u113 Z2719 113),Z4358⟩,⟨⟨Z486,(R Z7226 u83 83),Z486,Z486⟩,⟨(R u3 Z1774 3),(R Z7717 u89 89),(R u3 Z1774 3),(R u3 Z1774 3)⟩,(R (R (R Z3021 u51 51) u57 57) u187 187),Z5203⟩,⟨⟨Z941,(R (R Z7346 u75 75) u89 89),Z941,Z941⟩,(R u48 Z2047 48),(R u48 (R u32 Z3284 32) 48),Z6637⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z7446,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,(R u48 Z2261 48),Z3875,Z6997⟩⟩,⟨⟨⟨(R u65 Z225 65),Z7139,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1559 96),(R Z7594 u83 83),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R (R (R Z2808 u51 51) u53 53) u183 183),Z4434⟩,⟨⟨(R Z591 u4 4),Z7262,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R (R Z1865 u104 104) u108 108),Z7776,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,Z3077,Z5440⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R Z7364 u75 75),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,Z2136,Z3460,Z6914⟩,⟨⟨(R (R Z1355 u82 82) u89 89),Z7471,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,Z2340,Z4050,Z7047⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z7180 u75 75),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1606 96),(R Z7612 u83 83),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R (R (R Z2887 u104 104) u118 118) u128 128),Z4542⟩,⟨⟨Z669,(R Z7298 u75 75),Z669,Z669⟩,(R u54 Z1927 54),Z3135,Z6103⟩,⟨⟨(R u21 Z1159 21),(R Z7396 u75 75),(R u21 Z1159 21),(R u21 Z1159 21)⟩,Z2172,Z3620,Z6937⟩,⟨⟨(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R Z7515 u82 82) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,(R u48 Z2408 48),Z4150,(R Z7066 u75 75)⟩⟩,⟨⟨⟨Z377,(R Z7206 u82 82),Z377,Z377⟩,⟨Z1723,(R Z7694 u89 89),Z1723,Z1723⟩,(R (R (R Z2970 u50 50) u57 57) u186 186),Z4674⟩,⟨⟨Z747,(R (R Z7317 u75 75) u82 82),Z747,Z747⟩,Z1990,Z3222,Z6313⟩,⟨⟨(R u32 Z1210 32),(R Z7415 u83 83),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2209,Z3760,(R Z6963 u83 83)⟩,⟨⟨(R u96 Z1456 96),(R Z7539 u82 82),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R (R Z2574 u82 82) u118 118),Z4246,(R Z7086 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),(R Z7122 u89 89),(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R u32 Z1522 32),(R (R Z7580 u83 83) u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u54 Z2749 54),Z4386⟩,⟨⟨Z501,(R Z7241 u89 89),Z501,Z501⟩,⟨(R Z1812 u115 115),Z7734,(R Z1812 u115 115),(R Z1812 u115 115)⟩,Z3032,Z5252⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),(R (R Z7351 u75 75) u89 89),(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,(R (R (R Z2105 u9 9) u33 33) u169 169),Z3339,(R Z6890 u89 89)⟩,⟨⟨Z1309,Z7453,Z1309,Z1309⟩,Z2313,Z3882,Z7013⟩⟩,⟨⟨⟨(R u65 Z238 65),Z7145,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1574 32),(R Z7598 u83 83),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2822,Z4458⟩,⟨⟨Z621,Z7266,Z621,Z621⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z7816,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,(R (R Z3101 u108 108) u128 128),Z5492⟩,⟨⟨(R u54 (R u21 Z1102 21) 54),(R Z7370 u75 75),(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,Z2144,Z3543,(R (R Z6919 u75 75) u83 83)⟩,⟨⟨Z1363,(R (R Z7491 u82 82) u83 83),Z1363,Z1363⟩,(R u112 (R u110 Z2376 110) 112),Z4080,Z7052⟩⟩,⟨⟨⟨Z308,(R Z7185 u75 75),Z308,Z308⟩,⟨(R u96 Z1643 96),(R Z7617 u83 83),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u113 Z2924 113),Z4594⟩,⟨⟨Z679,(R Z7303 u75 75),Z679,Z679⟩,(R u54 Z1936 54),Z3153,(R Z6177 u82 82)⟩,⟨⟨(R u21 Z1164 21),(R Z7401 u82 82),(R u21 Z1164 21),(R u21 Z1164 21)⟩,Z2182,Z3680,(R (R Z6946 u82 82) u83 83)⟩,⟨⟨(R u32 Z1418 32),(R (R Z7521 u82 82) u89 89),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u113 Z2508 113),Z4166,(R Z7071 u89 89)⟩⟩,⟨⟨⟨(R u68 Z391 68),(R Z7211 u82 82),(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R Z7698 u89 89),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,Z2988,Z4702⟩,⟨⟨(R (R (R Z773 u75 75) u80 80) u111 111),(R (R Z7322 u75 75) u83 83),(R (R (R Z773 u75 75) u80 80) u111 111),(R (R (R Z773 u75 75) u80 80) u111 111)⟩,Z2002,Z3236,(R (R Z6357 u82 82) u89 89)⟩,⟨⟨(R u32 Z1221 32),(R Z7420 u83 83),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R (R Z2236 u108 108) u111 111),Z3764,(R Z6968 u83 83)⟩,⟨⟨(R u21 Z1471 21),(R Z7544 u82 82),(R u21 Z1471 21),(R u21 Z1471 21)⟩,(R (R (R Z2649 u50 50) u51 51) u180 180),Z4294,(R Z7091 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z7128,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u32 Z1533 32),(R (R Z7585 u83 83) u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),Z4402⟩,⟨⟨(R Z510 u66 66),(R Z7247 u89 89),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1818,Z7747,Z1818,Z1818⟩,(R Z3049 u115 115),Z5257⟩,⟨⟨Z1002,(R Z7355 u75 75),Z1002,Z1002⟩,Z2110,Z3395,Z6898⟩,⟨⟨Z1317,Z7458,Z1317,Z1317⟩,(R u110 Z2326 110),Z3998,(R Z7037 u75 75)⟩⟩,⟨⟨⟨Z262,Z7155,Z262,Z262⟩,⟨(R u32 Z1582 32),(R Z7603 u83 83),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R Z2835 u115 115),Z4492⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z7275,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,Z1901,Z3108,Z5595⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z7376 u75 75),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,(R Z2158 u46 46),Z3591,(R Z6925 u75 75)⟩,⟨⟨Z1372,(R (R Z7495 u82 82) u83 83),Z1372,Z1372⟩,(R u112 (R u110 Z2386 110) 112),Z4122,(R (R Z7057 u75 75) u89 89)⟩⟩,⟨⟨⟨Z335,(R Z7189 u83 83),Z335,Z335⟩,⟨(R u96 Z1649 96),(R Z7628 u83 83),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u113 Z2936 113),Z4614⟩,⟨⟨Z702,(R (R (R Z7307 u75 75) u82 82) u83 83),Z702,Z702⟩,(R u110 Z1959 110),Z3157,(R (R Z6241 u75 75) u83 83)⟩,⟨⟨Z1194,(R Z7405 u82 82),Z1194,Z1194⟩,Z2192,Z3710,(R Z6951 u82 82)⟩,⟨⟨(R u32 Z1432 32),(R Z7525 u82 82),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u113 Z2516 113),Z4182,Z7076⟩⟩,⟨⟨⟨(R u65 Z450 65),(R Z7217 u83 83),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1755,(R Z7705 u89 89),Z1755,Z1755⟩,Z2995,Z4730⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z7326 u75 75) u83 83),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2022,Z3255,(R Z6377 u82 82)⟩,⟨⟨(R u96 Z1236 96),(R Z7435 u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R (R (R Z2240 u75 75) u108 108) u111 111),Z3830,(R Z6983 u89 89)⟩,⟨⟨(R u21 Z1484 21),(R Z7549 u82 82),(R u21 Z1484 21),(R u21 Z1484 21)⟩,Z2671,Z4326,(R Z7098 u83 83)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),(R Z7104 u83 83),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z7561 u82 82),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R Z2677 u115 115),Z4346⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),(R Z7223 u83 83),(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R Z1763 u66 66),(R Z7712 u89 89),(R Z1763 u66 66),(R Z1763 u66 66)⟩,Z3005,Z5116⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R Z7343 u75 75) u89 89),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,(R u48 Z2032 48),(R u48 (R u32 Z3274 32) 48),(R Z6421 u83 83)⟩,⟨⟨(R u96 Z1245 96),(R Z7441 u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2253 48),Z3863,Z6993⟩⟩,⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z7136,(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨(R u96 Z1556 96),(R Z7590 u83 83),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2796,Z4422⟩,⟨⟨Z531,Z7257,Z531,Z531⟩,⟨(R u68 Z1848 68),Z7769,(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z3061,Z5304⟩,⟨⟨(R u21 Z1044 21),(R Z7361 u75 75),(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z2133,Z3454,(R Z6906 u89 89)⟩,⟨⟨Z1349,Z7465,Z1349,Z1349⟩,(R u110 Z2331 110),Z4028,Z7043⟩⟩,⟨⟨⟨Z288,(R (R Z7177 u75 75) u89 89),Z288,Z288⟩,⟨(R u96 Z1603 96),(R Z7609 u83 83),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u54 Z2841 54),Z4530⟩,⟨⟨Z666,(R (R Z7294 u75 75) u83 83),Z666,Z666⟩,Z1922,(R (R (R Z3130 u53 53) u57 57) u189 189),Z5857⟩,⟨⟨(R u21 Z1149 21),(R Z7392 u75 75),(R u21 Z1149 21),(R u21 Z1149 21)⟩,(R u110 Z2169 110),Z3617,(R Z6933 u83 83)⟩,⟨⟨Z1380,(R (R Z7512 u82 82) u89 89),Z1380,Z1380⟩,(R u110 Z2399 110),Z4138,(R Z7062 u75 75)⟩⟩,⟨⟨⟨(R Z352 u67 67),(R (R Z7202 u82 82) u83 83),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7689 u89 89),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2965,Z4658⟩,⟨⟨(R u110 Z716 110),(R (R Z7313 u75 75) u82 82),(R u110 Z716 110),(R u110 Z716 110)⟩,Z1980,(R u110 Z3190 110),(R Z6283 u75 75)⟩,⟨⟨Z1201,(R (R Z7412 u83 83) u89 89),Z1201,Z1201⟩,Z2204,Z3741,(R (R Z6960 u83 83) u89 89)⟩,⟨⟨(R u96 Z1450 96),(R Z7535 u82 82),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u113 Z2550 113),Z4218,(R (R Z7082 u82 82) u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),(R Z7119 u89 89),(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1519,(R Z7566 u82 82),Z1519,Z1519⟩,(R u113 Z2724 113),Z4362⟩,⟨⟨Z488,(R Z7238 u89 89),Z488,Z488⟩,⟨(R u3 Z1783 3),(R Z7720 u89 89),(R u3 Z1783 3),(R u3 Z1783 3)⟩,(R (R (R Z3023 u51 51) u57 57) u187 187),Z5224⟩,⟨⟨(R u3 Z942 3),(R (R Z7347 u75 75) u89 89),(R u3 Z942 3),(R u3 Z942 3)⟩,(R u48 Z2050 48),Z3333,Z6884⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z7449,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,Z2295,Z3878,Z6998⟩⟩,⟨⟨⟨(R u65 Z227 65),Z7142,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1560 96),(R Z7595 u83 83),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R (R (R Z2809 u51 51) u53 53) u183 183),Z4442⟩,⟨⟨(R u68 Z605 68),Z7263,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1871,Z7781,Z1871,Z1871⟩,Z3078,Z5441⟩,⟨⟨Z1095,(R Z7366 u75 75),Z1095,Z1095⟩,Z2138,Z3510,Z6916⟩,⟨⟨(R (R Z1357 u82 82) u89 89),Z7473,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,Z2341,Z4062,Z7049⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z7181 u75 75),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1607 96),(R Z7614 u83 83),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R (R (R Z2890 u104 104) u118 118) u128 128),Z4546⟩,⟨⟨Z670,(R Z7299 u75 75),Z670,Z670⟩,(R u54 Z1930 54),Z3146,(R Z6113 u82 82)⟩,⟨⟨(R u21 Z1160 21),(R Z7397 u75 75),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u110 Z2179 110),Z3652,Z6938⟩,⟨⟨(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R Z7516 u82 82) u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,(R u48 Z2411 48),Z4154,(R Z7067 u75 75)⟩⟩,⟨⟨⟨(R Z379 u4 4),(R Z7207 u82 82),(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),(R Z7695 u89 89),(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,(R (R (R Z2971 u50 50) u57 57) u186 186),Z4686⟩,⟨⟨Z748,(R (R Z7318 u75 75) u82 82),Z748,Z748⟩,Z1991,Z3225,Z6315⟩,⟨⟨(R u32 Z1212 32),(R Z7416 u83 83),(R u32 Z1212 32),(R u32 Z1212 32)⟩,Z2212,Z3761,(R Z6964 u83 83)⟩,⟨⟨(R u96 Z1457 96),(R Z7540 u82 82),(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2628,Z4254,(R Z7087 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z103 1) 3),(R Z7124 u89 89),(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨(R u32 Z1523 32),(R (R Z7581 u83 83) u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u54 Z2750 54),Z4392⟩,⟨⟨(R Z506 u66 66),(R Z7242 u89 89),(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R (R Z1814 u67 67) u115 115),Z7737,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,Z3035,Z5253⟩,⟨⟨Z989,(R (R Z7352 u75 75) u89 89),Z989,Z989⟩,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z3340,Z6891⟩,⟨⟨Z1312,Z7454,Z1312,Z1312⟩,Z2314,Z3978,Z7015⟩⟩,⟨⟨⟨(R Z244 u85 85),Z7149,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u32 Z1575 32),(R Z7599 u83 83),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2827,Z4462⟩,⟨⟨Z622,Z7269,Z622,Z622⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z7819,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,(R (R Z3103 u108 108) u128 128),Z5499⟩,⟨⟨(R u54 (R u21 Z1104 21) 54),(R Z7373 u75 75),(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,Z2145,Z3564,(R (R Z6921 u75 75) u89 89)⟩,⟨⟨Z1364,(R (R Z7492 u82 82) u83 83),Z1364,Z1364⟩,(R u112 (R u110 Z2377 110) 112),Z4086,(R Z7053 u75 75)⟩⟩,⟨⟨⟨Z310,(R Z7186 u75 75),Z310,Z310⟩,⟨(R u96 Z1644 96),(R Z7619 u83 83),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u113 Z2927 113),Z4602⟩,⟨⟨(R Z694 u46 46),(R Z7304 u75 75),(R Z694 u46 46),(R Z694 u46 46)⟩,(R u54 Z1943 54),Z3154,(R Z6181 u83 83)⟩,⟨⟨Z1167,(R Z7402 u82 82),Z1167,Z1167⟩,(R Z2186 u108 108),Z3684,(R (R Z6948 u82 82) u89 89)⟩,⟨⟨(R u32 Z1420 32),(R Z7522 u82 82),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u113 Z2509 113),Z4170,Z7072⟩⟩,⟨⟨⟨(R (R Z403 u80 80) u104 104),(R Z7212 u82 82),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1749,(R Z7699 u89 89),Z1749,Z1749⟩,Z2989,Z4706⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R Z7323 u75 75) u83 83),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,Z2015,Z3248,(R (R Z6359 u82 82) u89 89)⟩,⟨⟨(R u96 Z1229 96),(R Z7421 u83 83),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R (R (R Z2237 u75 75) u108 108) u111 111),Z3826,(R Z6969 u83 83)⟩,⟨⟨(R u21 Z1477 21),(R Z7545 u82 82),(R u21 Z1477 21),(R u21 Z1477 21)⟩,(R (R (R Z2650 u50 50) u51 51) u180 180),Z4314,(R Z7092 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z7130,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u32 Z1534 32),(R (R Z7586 u83 83) u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),Z4406⟩,⟨⟨(R Z511 u66 66),Z7249,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1821,Z7748,Z1821,Z1821⟩,(R Z3051 u115 115),Z5263⟩,⟨⟨Z1004,(R Z7356 u75 75),Z1004,Z1004⟩,Z2113,Z3433,(R Z6901 u75 75)⟩,⟨⟨Z1321,Z7459,Z1321,Z1321⟩,(R u110 Z2327 110),Z4006,Z7038⟩⟩,⟨⟨⟨Z267,Z7172,Z267,Z267⟩,⟨(R u96 Z1599 96),(R Z7604 u83 83),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R Z2836 u115 115),Z4494⟩,⟨⟨Z645,Z7279,Z645,Z645⟩,Z1911,Z3109,Z5603⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R Z7377 u75 75),(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,(R Z2159 u46 46),Z3596,(R Z6928 u75 75)⟩,⟨⟨Z1374,(R (R Z7497 u82 82) u83 83),Z1374,Z1374⟩,(R u112 (R u110 Z2387 110) 112),Z4126,(R Z7058 u75 75)⟩⟩,⟨⟨⟨Z346,(R Z7191 u89 89),Z346,Z346⟩,⟨(R u96 Z1652 96),(R Z7629 u83 83),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2946,Z4618⟩,⟨⟨(R u110 Z704 110),(R (R (R Z7309 u75 75) u82 82) u89 89),(R u110 Z704 110),(R u110 Z704 110)⟩,(R u110 Z1968 110),Z3158,(R (R Z6243 u75 75) u83 83)⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z7407 u82 82),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,Z2197,Z3716,(R Z6952 u82 82)⟩,⟨⟨(R u96 Z1440 96),(R Z7528 u82 82),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u113 Z2517 113),Z4194,Z7078⟩⟩,⟨⟨⟨(R (R Z455 u75 75) u89 89),(R Z7218 u83 83),(R (R Z455 u75 75) u89 89),(R (R Z455 u75 75) u89 89)⟩,⟨Z1759,(R Z7706 u89 89),Z1759,Z1759⟩,Z2996,Z4825⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z7328 u75 75) u83 83),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R (R Z2024 u104 104) u111 111),(R (R Z3258 u111 111) u128 128),(R (R Z6405 u83 83) u89 89)⟩,⟨⟨(R u96 Z1238 96),(R Z7436 u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R (R Z2241 u75 75) u111 111),Z3832,(R Z6984 u89 89)⟩,⟨⟨Z1485,(R Z7550 u82 82),Z1485,Z1485⟩,Z2672,Z4330,(R Z7099 u83 83)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R Z7105 u83 83),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z7562 u82 82),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R Z2678 u115 115),Z4350⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),(R Z7224 u83 83),(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨Z1765,(R Z7714 u89 89),Z1765,Z1765⟩,Z3018,Z5122⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R Z7344 u75 75) u89 89),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,(R u48 Z2039 48),(R u48 (R u32 Z3280 32) 48),(R Z6433 u83 83)⟩,⟨⟨(R u96 Z1247 96),(R Z7443 u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u48 Z2254 48),Z3873,Z6994⟩⟩,⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z7137,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R u96 Z1557 96),(R Z7591 u83 83),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2797,Z4426⟩,⟨⟨(R u3 Z532 3),Z7258,(R u3 Z532 3),(R u3 Z532 3)⟩,⟨(R u68 Z1854 68),Z7774,(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z3066,Z5427⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R Z7362 u75 75),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,Z2134,Z3455,Z6907⟩,⟨⟨Z1352,Z7466,Z1352,Z1352⟩,Z2338,Z4030,Z7044⟩⟩,⟨⟨⟨Z289,(R Z7178 u75 75),Z289,Z289⟩,⟨(R u96 Z1604 96),(R Z7610 u83 83),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u54 Z2843 54),Z4534⟩,⟨⟨Z667,(R (R Z7296 u75 75) u89 89),Z667,Z667⟩,Z1923,(R (R (R Z3131 u53 53) u57 57) u189 189),(R Z6045 u82 82)⟩,⟨⟨(R u21 Z1151 21),(R Z7393 u75 75),(R u21 Z1151 21),(R u21 Z1151 21)⟩,Z2170,Z3618,(R Z6935 u89 89)⟩,⟨⟨(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R Z7513 u82 82) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,(R u48 Z2402 48),Z4142,(R Z7064 u75 75)⟩⟩,⟨⟨⟨Z353,(R (R Z7204 u82 82) u89 89),Z353,Z353⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7690 u89 89),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R (R Z2967 u50 50) u57 57) u186 186),Z4662⟩,⟨⟨Z724,(R (R Z7314 u75 75) u82 82),Z724,Z724⟩,Z1988,(R u110 Z3203 110),(R Z6293 u82 82)⟩,⟨⟨(R u32 Z1206 32),(R Z7413 u83 83),(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2205,Z3758,(R Z6961 u83 83)⟩,⟨⟨(R u96 Z1451 96),(R Z7537 u82 82),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u113 Z2551 113),Z4232,(R (R Z7084 u82 82) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R Z7120 u89 89),(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u32 Z1520 32),(R (R Z7578 u83 83) u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R (R Z2731 u85 85) u118 118),Z4366⟩,⟨⟨Z489,(R Z7239 u89 89),Z489,Z489⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),(R Z7727 u89 89),(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,(R (R (R Z3025 u51 51) u57 57) u187 187),Z5236⟩,⟨⟨(R u3 Z944 3),(R (R Z7349 u75 75) u89 89),(R u3 Z944 3),(R u3 Z944 3)⟩,Z2083,Z3335,(R Z6885 u75 75)⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z7450,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,Z2306,Z3880,Z7000⟩⟩,⟨⟨⟨(R u65 Z231 65),Z7143,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1572,(R Z7596 u83 83),Z1572,Z1572⟩,(R (R (R Z2810 u51 51) u53 53) u183 183),Z4450⟩,⟨⟨(R (R (R Z614 u75 75) u80 80) u108 108),Z7264,(R (R (R Z614 u75 75) u80 80) u108 108),(R (R (R Z614 u75 75) u80 80) u108 108)⟩,⟨Z1873,Z7797,Z1873,Z1873⟩,Z3080,Z5455⟩,⟨⟨(R u54 (R u21 Z1099 21) 54),(R Z7367 u75 75),(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,Z2139,Z3515,(R Z6917 u75 75)⟩,⟨⟨(R (R Z1358 u82 82) u89 89),Z7487,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,(R Z2347 u111 111),Z4070,Z7050⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z7182 u75 75),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1608 96),(R Z7615 u83 83),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R (R (R Z2892 u104 104) u118 118) u128 128),Z4550⟩,⟨⟨Z671,(R Z7300 u75 75),Z671,Z671⟩,Z1931,Z3147,(R Z6125 u89 89)⟩,⟨⟨(R u21 Z1161 21),(R (R Z7398 u82 82) u83 83),(R u21 Z1161 21),(R u21 Z1161 21)⟩,(R u110 Z2180 110),Z3654,Z6939⟩,⟨⟨Z1413,(R (R Z7518 u82 82) u89 89),Z1413,Z1413⟩,(R u48 (R Z2471 u46 46) 48),Z4158,(R Z7068 u82 82)⟩⟩,⟨⟨⟨(R u68 Z380 68),(R Z7208 u82 82),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R Z7696 u89 89),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,Z2978,Z4694⟩,⟨⟨Z764,(R (R Z7319 u75 75) u82 82),Z764,Z764⟩,Z1993,Z3229,(R (R Z6349 u82 82) u83 83)⟩,⟨⟨(R u32 Z1216 32),(R Z7417 u83 83),(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2214,Z3762,(R Z6965 u83 83)⟩,⟨⟨(R u96 Z1458 96),(R Z7542 u82 82),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2646,Z4284,(R Z7088 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),(R Z7125 u89 89),(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u32 Z1530 32),(R (R Z7582 u83 83) u89 89),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u54 Z2754 54),Z4394⟩,⟨⟨(R Z507 u66 66),(R Z7244 u89 89),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R (R Z1815 u67 67) u115 115),Z7741,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,Z3044,Z5254⟩,⟨⟨Z991,(R Z7353 u75 75),Z991,Z991⟩,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z3392,Z6894⟩,⟨⟨Z1315,Z7455,Z1315,Z1315⟩,Z2315,Z3990,Z7018⟩⟩,⟨⟨⟨Z247,Z7152,Z247,Z247⟩,⟨(R u32 Z1576 32),(R Z7601 u83 83),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2833,Z4470⟩,⟨⟨Z628,Z7270,Z628,Z628⟩,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R Z3104 u108 108) u128 128),Z5506⟩,⟨⟨(R u54 (R u21 Z1105 21) 54),(R Z7374 u75 75),(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,Z2146,Z3569,(R Z6923 u75 75)⟩,⟨⟨Z1369,(R (R Z7493 u82 82) u83 83),Z1369,Z1369⟩,(R u112 (R u110 Z2378 110) 112),Z4102,(R (R Z7054 u75 75) u82 82)⟩⟩,⟨⟨⟨(R u3 Z319 3),(R Z7187 u75 75),(R u3 Z319 3),(R u3 Z319 3)⟩,⟨(R u96 Z1645 96),(R Z7620 u83 83),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u113 Z2930 113),Z4606⟩,⟨⟨(R Z695 u46 46),(R Z7305 u75 75),(R Z695 u46 46),(R Z695 u46 46)⟩,(R u110 Z1955 110),Z3155,Z6201⟩,⟨⟨Z1173,(R Z7403 u82 82),Z1173,Z1173⟩,Z2189,Z3707,(R Z6949 u82 82)⟩,⟨⟨(R u32 Z1424 32),(R Z7523 u82 82),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u113 Z2510 113),Z4174,Z7073⟩⟩,⟨⟨⟨(R u65 Z437 65),(R Z7214 u82 82),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1750,(R Z7702 u89 89),Z1750,Z1750⟩,Z2993,Z4714⟩,⟨⟨(R (R (R Z775 u75 75) u80 80) u111 111),(R (R Z7324 u75 75) u83 83),(R (R (R Z775 u75 75) u80 80) u111 111),(R (R (R Z775 u75 75) u80 80) u111 111)⟩,Z2016,Z3250,(R Z6361 u82 82)⟩,⟨⟨(R u96 Z1232 96),(R Z7422 u83 83),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R (R (R Z2238 u75 75) u108 108) u111 111),Z3827,(R Z6970 u83 83)⟩,⟨⟨(R u21 Z1480 21),(R Z7546 u82 82),(R u21 Z1480 21),(R u21 Z1480 21)⟩,(R (R (R Z2651 u50 50) u51 51) u180 180),Z4318,(R (R Z7096 u83 83) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z7131,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u32 Z1535 32),(R (R Z7587 u83 83) u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),Z4408⟩,⟨⟨(R u3 Z520 3),Z7251,(R u3 Z520 3),(R u3 Z520 3)⟩,⟨(R Z1840 u4 4),Z7753,(R Z1840 u4 4),(R Z1840 u4 4)⟩,Z3052,Z5266⟩,⟨⟨(R Z1014 u4 4),(R Z7358 u75 75),(R Z1014 u4 4),(R Z1014 u4 4)⟩,Z2122,Z3434,Z6902⟩,⟨⟨Z1325,Z7460,Z1325,Z1325⟩,(R u110 Z2328 110),Z4014,(R Z7039 u82 82)⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),(R Z7173 u75 75),(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1600 96),(R Z7605 u83 83),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R Z2838 u115 115),Z4506⟩,⟨⟨Z647,Z7280,Z647,Z647⟩,Z1918,Z3115,Z5634⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),(R Z7380 u75 75),(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,(R Z2162 u46 46),Z3614,(R Z6930 u75 75)⟩,⟨⟨Z1375,(R (R Z7498 u82 82) u83 83),Z1375,Z1375⟩,(R u112 (R u110 Z2388 110) 112),Z4130,(R Z7059 u75 75)⟩⟩,⟨⟨⟨(R Z347 u67 67),Z7192,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z7630 u83 83),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,Z2958,Z4642⟩,⟨⟨Z705,(R (R Z7310 u75 75) u82 82),Z705,Z705⟩,(R (R Z1973 u104 104) u118 118),(R u54 Z3163 54),(R Z6253 u75 75)⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R Z7408 u82 82),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,Z2201,Z3722,(R Z6953 u82 82)⟩,⟨⟨(R u96 Z1444 96),(R Z7531 u82 82),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u113 Z2518 113),Z4198,Z7079⟩⟩,⟨⟨⟨Z459,(R Z7219 u83 83),Z459,Z459⟩,⟨(R Z1760 u66 66),(R Z7708 u89 89),(R Z1760 u66 66),(R Z1760 u66 66)⟩,Z2997,Z4900⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7329 u75 75) u83 83),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R (R Z2025 u104 104) u111 111),(R (R Z3260 u111 111) u128 128),(R Z6409 u83 83)⟩,⟨⟨(R u96 Z1241 96),(R Z7437 u89 89),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2243 48),Z3859,(R Z6985 u89 89)⟩,⟨⟨(R u21 Z1486 21),(R Z7551 u82 82),(R u21 Z1486 21),(R u21 Z1486 21)⟩,Z2674,Z4334,(R Z7100 u83 83)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21263 ok21263)
