import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s42669 : Store4 := (node (node (node (node (node (node (lf 1335435) (lf 3539273) (lf 134151559610406) (lf 1335435)) (node (lf 131403519221927) (lf 900827140340645946) (lf 131403519221927) (lf 131403519221927)) (node (lf 13960323212) (lf 8855355985369596788782) (lf 13960323212) (lf 13960323212)) (node (lf 132507191861423) (lf 6124958620587021942796) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 927837190414786698) (lf 3408249) (lf 16778215498) (lf 927837190414786698)) (node (lf 34638307680295) (lf 1144034163059310682) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311307530437) (lf 9298122895628379537484) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204444672215) (lf 91268994875406) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 32437673631771) (lf 954852741401444376) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685058205) (lf 9150296715071022415900) (lf 12685058205) (lf 12685058205)) (node (lf 52232909905947) (lf 1157532865903755278) (lf 52232909905947) (lf 52232909905947)) (node (lf 139105067245757) (lf 7748380189865518874644) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1351717) (lf 1134999476013858856) (lf 1351717) (lf 1351717)) (node (lf 125908377215173) (lf 9150422816960100646942) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241445) (lf 606241) (lf 15638241445) (lf 15638241445)) (node (lf 3522841) (lf 9002893898167406329882) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10403029131) (lf 3391829) (lf 9076680881059448520742) (lf 10403029131)) (node (lf 7583703087) (lf 963880282359513160) (lf 7583703087) (lf 7583703087)) (node (lf 114363102445710) (lf 9372062981116543303732) (lf 114363102445710) (lf 114363102445710)) (node (lf 132506789224625) (lf 738667308058443788) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 114910844559501) (lf 3506557) (lf 107757106135090) (lf 114910844559501)) (node (lf 3825639465) (lf 5829873768000938803216) (lf 3825639465) (lf 3825639465)) (node (lf 48934106587207) (lf 9372081009808703979598) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445950943288) (lf 134149948997646) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 120409073901723) (lf 878304192388087836) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341855) (lf 8043591149838238384156) (lf 8523341855) (lf 8523341855)) (node (lf 6241869901) (lf 882794047583322132) (lf 6241869901) (lf 6241869901)) (node (lf 140204578889967) (lf 1044916484390141972) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 100617059377319) (lf 1116987276527599660) (lf 100617059377319) (lf 100617059377319)) (node (lf 117661167575234) (lf 9372080983420424912926) (lf 117661167575234) (lf 117661167575234)) (node (lf 128108474212521) (lf 16778215457) (lf 128108474212521) (lf 128108474212521)) (node (lf 3522847) (lf 9224443978236673507354) (lf 3522847) (lf 3522847)))) (node (node (node (lf 112710479093899) (lf 3539297) (lf 9076870032243798425638) (lf 112710479093899)) (node (lf 16174686353) (lf 1144026466477916236) (lf 16174686353) (lf 16174686353)) (node (lf 16174948559) (lf 8043735281518988918842) (lf 16174948559) (lf 16174948559)) (node (lf 68727329169461) (lf 1098955282677383180) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117110136316053) (lf 810737552788455440) (lf 1107993268392116292) (lf 117110136316053)) (node (lf 9150418326558640242840) (lf 8043483061248158040088) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 16577650899) (lf 9298276037806919712880) (lf 16577650899) (lf 16577650899)) (node (lf 2056315) (lf 891790796511559694) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663781805736230924) (lf 810737553727979550) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 499761) (lf 9298077833243826683932) (lf 499761) (lf 499761)) (node (lf 8523604047) (lf 1157532866709061658) (lf 8523604047) (lf 8523604047)) (node (lf 2105585) (lf 90170288537626) (lf 2105585) (lf 2105585))) (node (node (lf 101716168335525) (lf 1135002774548742190) (lf 101716168335525) (lf 101716168335525)) (node (lf 15638012103) (lf 9372026945722454507560) (lf 15638012103) (lf 15638012103)) (node (lf 8255266891) (lf 1157559257941311558) (lf 8255266891) (lf 8255266891)) (node (lf 3227955) (lf 134151425392676) (lf 3227955) (lf 3227955)))) (node (node (node (lf 3154370575) (lf 3408241) (lf 130855037943876) (lf 3154370575)) (node (lf 93091568025198314593222676) (lf 1080980469741125716) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 133605361361107) (lf 9298077857433082495048) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104664330421) (lf 6051225688587089690638) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1253401) (lf 1144003925214478352) (lf 9224480031222948347974) (lf 1253401)) (node (lf 1548349) (lf 9372026936926361485336) (lf 1548349) (lf 1548349)) (node (lf 16711885015) (lf 882794047046451212) (lf 16711885015) (lf 16711885015)) (node (lf 140204578660539) (lf 84672327663636) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 10551960982613844549646) (lf 1144003926154002462) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 2105529) (lf 6862963501421172195358) (lf 2105529) (lf 2105529)) (node (lf 1712289) (lf 11141128230) (lf 1712289) (lf 1712289)) (node (lf 3375377) (lf 10335371290) (lf 3375377) (lf 3375377))) (node (node (lf 11068316686594672459788) (lf 837769597188259894) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1679437) (lf 9298086849239174463532) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 1157562557281550418) (lf 1957999) (lf 1957999)) (node (lf 3473729) (lf 1107975676206071844) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 581647) (lf 3293515) (lf 91264431570982) (lf 581647)) (node (lf 131403384938639) (lf 954870335869190202) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028331806795) (lf 9372062977818008420398) (lf 61028331806795) (lf 61028331806795)) (node (lf 1144046262788374734) (lf 8781289767206029213708) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 10035389081661512728588) (lf 3506553) (lf 135254024044626) (lf 10035389081661512728588)) (node (lf 11437512784544570728486) (lf 1144046257687216240) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 117112149942421) (lf 9298239989218691383372) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204310192311) (lf 7748380186566983991310) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1270046982769180699) (lf 1080953530968047640) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 16980091037) (lf 8043537106642709839900) (lf 16980091037) (lf 16980091037)) (node (lf 50033349713947) (lf 1157555955648282638) (lf 50033349713947) (lf 50033349713947)) (node (lf 140754468946108) (lf 107762072190996) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 160532187676709) (lf 819749701120606252) (lf 160532187676709) (lf 160532187676709)) (node (lf 1026932878649893058) (lf 8043699237328807100446) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1099005867796758692) (lf 14094180434) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3326235) (lf 7748524308352129875994) (lf 3326235) (lf 3326235)))) (node (node (node (lf 24740957921293) (lf 3424599) (lf 8781541983078813581350) (lf 24740957921293)) (node (lf 3288670225) (lf 1117002669690388552) (lf 3288670225) (lf 3288670225)) (node (lf 1712209) (lf 9298239977124063477814) (lf 1712209) (lf 1712209)) (node (lf 9445818464106941382832) (lf 7305658327697637818380) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 29139004497941) (lf 3408255) (lf 130849266286642) (lf 29139004497941)) (node (lf 8120639529) (lf 7895918111459421437968) (lf 8120639529) (lf 8120639529)) (node (lf 65427317907527) (lf 8855419057754612645974) (lf 65427317907527) (lf 65427317907527)) (node (lf 136905775554793) (lf 891790796242960398) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 981886983952629915) (lf 954852741669879836) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17114325179) (lf 7600896313666168111132) (lf 17114325179) (lf 17114325179)) (node (lf 8389369941) (lf 88520618754068) (lf 8389369941) (lf 8389369941)) (node (lf 9445881521099734106302) (lf 7748524305053594992660) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 100067236438178) (lf 819750800632234030) (lf 100067236438178) (lf 100067236438178)) (node (lf 57729796874311) (lf 8043681228427855724584) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835670185) (lf 141303619682354) (lf 136904835670185) (lf 136904835670185)) (node (lf 3309861) (lf 91270471270436) (lf 3309861) (lf 3309861)))) (node (node (node (lf 112711552868493) (lf 3260771) (lf 13288128562) (lf 112711552868493)) (node (lf 168228903354419) (lf 963883580894396494) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027432081) (lf 9298122885732774887482) (lf 14027432081) (lf 14027432081)) (node (lf 1675407238955171892) (lf 8781695091172493295628) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 954862087519273109) (lf 900827137522073616) (lf 9224480030123436720196) (lf 954862087519273109)) (node (lf 67624193450011) (lf 6420178589958019465240) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973401685) (lf 88520216551438) (lf 5973401685) (lf 5973401685)) (node (lf 69827243499579) (lf 9002902898769591320590) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 103914386137229) (lf 900809546275553310) (lf 103914386137229) (lf 103914386137229)) (node (lf 96718788214909369626001440) (lf 9298113862040845713436) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778329) (lf 1157555956453589018) (lf 778329) (lf 778329)) (node (lf 3318163) (lf 7748371185964799000602) (lf 3318163) (lf 3318163))) (node (node (lf 128104984289447) (lf 900818892459933748) (lf 128104984289447) (lf 128104984289447)) (node (lf 14564270277) (lf 9371729710346070769708) (lf 14564270277) (lf 14564270277)) (node (lf 7584178221) (lf 115459526115402) (lf 7584178221) (lf 7584178221)) (node (lf 3375413) (lf 945846087204618276) (lf 3375413) (lf 3375413)))) (node (node (node (lf 87420906365067) (lf 3506545) (lf 13288161350) (lf 87420906365067)) (node (lf 103915996881045) (lf 1135023665269669972) (lf 103915996881045) (lf 103915996881045)) (node (lf 1089990970819895490) (lf 8855419050058031251528) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 9298276040563618382004) (lf 7305604285601620901902) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1261056277933719577) (lf 878288798956634136) (lf 1108013059601662026) (lf 1261056277933719577)) (node (lf 8389107771) (lf 6346391615862070296604) (lf 8389107771) (lf 8389107771)) (node (lf 14564368537) (lf 141296640016396) (lf 14564368537) (lf 14564368537)) (node (lf 9372081034555501002938) (lf 9224065672569438814228) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 855771900802187406) (lf 819747502097350696) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 9445588753034933305504) (lf 8043564129339985739806) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1990885) (lf 1125991177113255974) (lf 1990885) (lf 1990885)) (node (lf 3490065) (lf 134150754304026) (lf 3490065) (lf 3490065))) (node (node (lf 103365905588388) (lf 927848737836482614) (lf 103365905588388) (lf 103365905588388)) (node (lf 5167996997) (lf 9298140892434703007788) (lf 5167996997) (lf 5167996997)) (node (lf 69826572574767) (lf 1157560359734657128) (lf 69826572574767) (lf 69826572574767)) (node (lf 3178821) (lf 9076743930354720194596) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 13490266257) (lf 3457359) (lf 1098969576328544294) (lf 13490266257)) (node (lf 1071953480082833550) (lf 1080966176089964602) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 61028197523471) (lf 8855337974269622157364) (lf 61028197523471) (lf 61028197523471)) (node (lf 1144045712696787118) (lf 7231790286609372577804) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 9731956877) (lf 3244411) (lf 135255500439656) (lf 9731956877)) (node (lf 16577454263) (lf 1144052854756982908) (lf 16577454263) (lf 16577454263)) (node (lf 134704738771093) (lf 9372081008709192351820) (lf 134704738771093) (lf 134704738771093)) (node (lf 1144050111280234678) (lf 9076545759876487626766) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 87421711769739) (lf 734173611149213724) (lf 87421711769739) (lf 87421711769739)) (node (lf 4228341807) (lf 8043555121041219354652) (lf 4228341807) (lf 4228341807)) (node (lf 104576584825608357357895706) (lf 1125988427059118094) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 69827243728991) (lf 127553281785876) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 125906229502117) (lf 918841537910636588) (lf 125906229502117) (lf 125906229502117)) (node (lf 47834058006599) (lf 8043735266125826129950) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129453998121) (lf 17248878696) (lf 62129453998121) (lf 62129453998121)) (node (lf 3473693) (lf 9224263834251578359834) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1206988891270283277) (lf 3440987) (lf 1098969576328740902) (lf 1206988891270283277)) (node (lf 11879702697) (lf 927853684363739212) (lf 11879702697) (lf 11879702697)) (node (lf 5436465169) (lf 8043681238323460374586) (lf 5436465169) (lf 5436465169)) (node (lf 16443662547) (lf 108861046964236) (lf 16443662547) (lf 16443662547))) (node (node (lf 1243022086335823893) (lf 3539327) (lf 1108013059601662002) (lf 1243022086335823893)) (node (lf 12416639129) (lf 9371864802941729341456) (lf 12416639129) (lf 12416639129)) (node (lf 119311441748167) (lf 9372026971011221946454) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775325369) (lf 1098956382189010958) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 15944730714125) (lf 981891931620196380) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819226783) (lf 8855274910680699322396) (lf 12819226783) (lf 12819226783)) (node (lf 8389369885) (lf 1071945231933227028) (lf 8389369885) (lf 8389369885)) (node (lf 2105473) (lf 1071938082557214740) (lf 2105473) (lf 2105473))) (node (node (lf 57727112241189) (lf 927837191689322542) (lf 57727112241189) (lf 57727112241189)) (node (lf 12101532535098593321028) (lf 9298077839840896450600) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1117020815994978472) (lf 1157555959272161348) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3506473) (lf 9002758795676143108132) (lf 3506473) (lf 3506473)))) (node (node (node (lf 918828891648401546) (lf 3211625) (lf 15972810802) (lf 918828891648401546)) (node (lf 31339638579237) (lf 1117005968225271886) (lf 31339638579237) (lf 31339638579237)) (node (lf 8855378520966094717072) (lf 9298140900131284402234) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 134706483601589) (lf 81373390077966) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14429708441) (lf 954852740864573456) (lf 1098987168514785350) (lf 14429708441)) (node (lf 11585104751533025091610) (lf 9150296712871999160344) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 5973385289) (lf 17247584289) (lf 5973385289) (lf 5973385289)) (node (lf 13946306040904549089338) (lf 1071934784022331406) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 846764701413228684) (lf 927848736225869854) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1564833) (lf 9150566931048665137180) (lf 1564833) (lf 1564833)) (node (lf 729169) (lf 17248321572) (lf 729169) (lf 729169)) (node (lf 3482023) (lf 91269800181786) (lf 3482023) (lf 3482023))) (node (node (lf 12416524453) (lf 954870335466537012) (lf 12416524453) (lf 12416524453)) (node (lf 8560262142083443769540) (lf 7527172396562072010796) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8389533773) (lf 130849266286625) (lf 8389533773) (lf 8389533773)) (node (lf 3359035) (lf 7748515306650433257508) (lf 3359035) (lf 3359035)))) (node (node (node (lf 113810124972175) (lf 3309941) (lf 134153707094086) (lf 113810124972175)) (node (lf 846777897163456660) (lf 1080981569252753494) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 64327672045651) (lf 9298276015816687157320) (lf 64327672045651) (lf 64327672045651)) (node (lf 2023543) (lf 8781343811501069385742) (lf 2023543) (lf 2023543))) (node (node (lf 14563877013) (lf 810737553325326360) (lf 9076870068527682142312) (lf 14563877013)) (node (lf 4094009373) (lf 6862900449926877265948) (lf 4094009373) (lf 4094009373)) (node (lf 9150562459341049888920) (lf 1157560353560641548) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 2072701) (lf 7305649324896429572116) (lf 2072701) (lf 2072701))) (node (node (lf 270361) (lf 927833893154439208) (lf 270361) (lf 270361)) (node (lf 1613893) (lf 8043600158137004769310) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 13153894433) (lf 1925315) (lf 1925315)) (node (lf 3277077) (lf 891797393312727066) (lf 3277077) (lf 3277077))) (node (node (lf 846773498580074636) (lf 981884785264377910) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436448837) (lf 9298276000423524368428) (lf 5436448837) (lf 5436448837)) (node (lf 13503584177088541573198) (lf 1157560360137310318) (lf 13503584177088541573198) (lf 13503584177088541573198)) (node (lf 3342661) (lf 9003083054849314373668) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 13423149200) (lf 3227987) (lf 882796791396335654) (lf 13423149200)) (node (lf 1450033) (lf 918844286085726280) (lf 1450033) (lf 1450033)) (node (lf 114912858267791) (lf 9150548929844295155764) (lf 114912858267791) (lf 114912858267791)) (node (lf 111225898279995991730552880) (lf 6051225687487578062860) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14026940559) (lf 3391869) (lf 137454926381166) (lf 14026940559)) (node (lf 3825655861) (lf 6641512492847125954576) (lf 3825655861) (lf 3825655861)) (node (lf 1098997070630109332) (lf 9150666037728258162766) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 66528440393785) (lf 9530064910) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 120407060603019) (lf 783715955829489692) (lf 120407060603019) (lf 120407060603019)) (node (lf 4228309023) (lf 6715398554930970476572) (lf 4228309023) (lf 4228309023)) (node (lf 137453652033690) (lf 9932382228) (lf 137453652033690) (lf 137453652033690)) (node (lf 115457138711704186634747966) (lf 137448886583316) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1026919682631049378) (lf 963864889196724268) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1468220762757857351) (lf 9298140884738121613342) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1621357445551554600) (lf 16375513121) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3408159) (lf 8781695098869074690074) (lf 3408159) (lf 3408159)))) (node (node (node (lf 86321394720907) (lf 3440993) (lf 8781695105466144456742) (lf 86321394720907)) (node (lf 11879686289) (lf 981896879892283468) (lf 11879686289) (lf 11879686289)) (node (lf 5436416017) (lf 9298077849736501100602) (lf 5436416017) (lf 5436416017)) (node (lf 2007157) (lf 130851279847436) (lf 2007157) (lf 2007157))) (node (node (lf 1243039680132513813) (lf 734173610343907344) (lf 8560181070686570725444) (lf 1243039680132513813)) (node (lf 16711622837) (lf 5829873772398985314328) (lf 16711622837) (lf 16711622837)) (node (lf 14564384967) (lf 9372026973210245202010) (lf 14564384967) (lf 14564384967)) (node (lf 9445854497302812360888) (lf 882783597256802318) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85835946946058649289785356) (lf 1144003926019784732) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516157) (lf 8043681221830785957916) (lf 516157) (lf 516157)) (node (lf 6376087583) (lf 1157560354097512468) (lf 6376087583) (lf 6376087583)) (node (lf 1056881) (lf 9076743921558627172372) (lf 1056881) (lf 1056881))) (node (node (lf 10920724719606218145828) (lf 963865988708352046) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 13490512069) (lf 9298086847040151207976) (lf 13490512069) (lf 13490512069)) (node (lf 1007723) (lf 1157562556342026308) (lf 1007723) (lf 1007723)) (node (lf 3457327) (lf 11006459940) (lf 3457327) (lf 3457327)))) (node (node (node (lf 5301739535) (lf 3244399) (lf 108864805060676) (lf 5301739535)) (node (lf 64324987412517) (lf 1144027568137027662) (lf 64324987412517) (lf 64324987412517)) (node (lf 185823237144659) (lf 9372026955618059157562) (lf 185823237144659) (lf 185823237144659)) (node (lf 136905641205973) (lf 666610815142625294) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14362591384) (lf 981891930814890000) (lf 9224317901636362715206) (lf 14362591384)) (node (lf 137451705696443) (lf 9371864807339775852568) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973286937) (lf 141303753916449) (lf 5973286937) (lf 5973286937)) (node (lf 139105067163867) (lf 8781596013080202592270) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 52231030431771) (lf 981891931754414110) (lf 52231030431771) (lf 52231030431771)) (node (lf 1548449) (lf 9372026939125384740892) (lf 1548449) (lf 1548449)) (node (lf 1777873) (lf 1098968479837356068) (lf 1777873) (lf 1777873)) (node (lf 3178765) (lf 9224119719063502241818) (lf 3178765) (lf 3178765))) (node (node (lf 8560118009301034123428) (lf 1080962877555081268) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12175328519692063703115) (lf 9150503889449974857772) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1639378441600843852) (lf 141304022384714) (lf 1639378441600843852) (lf 1639378441600843852)) (node (lf 3350935) (lf 8781541981979301953572) (lf 3350935) (lf 3350935)))) (node (node (node (lf 113811198697611) (lf 3252619) (lf 15570108490) (lf 113811198697611)) (node (lf 1098981675319459988) (lf 1080983768276009050) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 64327135043605) (lf 8043735291414593568844) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826975031351) (lf 738668407570071566) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12416393365) (lf 900809545872900120) (lf 12416393365) (lf 12416393365)) (node (lf 12685107373) (lf 7822131141761518780444) (lf 12685107373) (lf 12685107373)) (node (lf 51133398278171) (lf 10805690382) (lf 51133398278171) (lf 51133398278171)) (node (lf 8389615677) (lf 91269397528596) (lf 8389615677) (lf 8389615677))) (node (node (lf 1319065) (lf 981877088682983464) (lf 1319065) (lf 1319065)) (node (lf 178126521434181) (lf 7822257243650597011486) (lf 178126521434181) (lf 178126521434181)) (node (lf 1597603) (lf 13288128545) (lf 1597603) (lf 1597603)) (node (lf 3408153) (lf 7305793443383040573466) (lf 3408153) (lf 3408153))) (node (node (lf 11142328850567662002190) (lf 1135007172595253302) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 100344237589254090412032012) (lf 8043618181331607306286) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140203907735787) (lf 1157562559563251828) (lf 140203907735787) (lf 140203907735787)) (node (lf 3375433) (lf 11140677670) (lf 3375433) (lf 3375433)))))) (node (node (node (node (node (lf 1597579) (lf 3162443) (lf 135251071254566) (lf 1597579)) (node (lf 131403519221903) (lf 918836589504331834) (lf 131403519221903) (lf 131403519221903)) (node (lf 13758922892) (lf 9150512897748741242926) (lf 13758922892) (lf 13758922892)) (node (lf 140203773485263) (lf 78074720927756) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 927837191354318991) (lf 3424633) (lf 127557442535506) (lf 927837191354318991)) (node (lf 65424633258023) (lf 1117024659922944112) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704738771155) (lf 8855419052257054507084) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204444672183) (lf 7231871352502177021966) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 50029859676187) (lf 954870333587488792) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091061) (lf 9297870667660967264284) (lf 16980091061) (lf 16980091061)) (node (lf 52232909840411) (lf 945833995731091470) (lf 52232909840411) (lf 52232909840411)) (node (lf 140754468946164) (lf 8781397857995132813332) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 29140078370853) (lf 1144006675268616232) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377247941) (lf 9297996769550045495326) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547845) (lf 1056842) (lf 16443547845) (lf 16443547845)) (node (lf 3244315) (lf 9076680874462378754074) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10403045515) (lf 3424597) (lf 9224254833649393369126) (lf 10403045515)) (node (lf 3288703017) (lf 981894680869027912) (lf 3288703017) (lf 3288703017)) (node (lf 130855844044942) (lf 9372080995515052818484) (lf 130855844044942) (lf 130855844044942)) (node (lf 1153054011731804368) (lf 9002749775282748817420) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14027202705) (lf 3539325) (lf 108856617779250) (lf 14027202705)) (node (lf 3825639449) (lf 6862891436130552741904) (lf 3825639449) (lf 3825639449)) (node (lf 52232641470535) (lf 9298239993616737894484) (lf 52232641470535) (lf 52232641470535)) (node (lf 113643749955258445950812216) (lf 135249460641806) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 120409073868939) (lf 900809546141335580) (lf 120409073868939) (lf 120409073868939)) (node (lf 12819325111) (lf 6863008536317934354460) (lf 12819325111) (lf 12819325111)) (node (lf 8389369947) (lf 1157532866306408468) (lf 8389369947) (lf 8389369947)) (node (lf 140204578824383) (lf 1071938082557018132) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 819750800968704162) (lf 1135001675037114412) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 117661570228418) (lf 8043618178033072422952) (lf 117661570228418) (lf 117661570228418)) (node (lf 136905372803273) (lf 16778535034) (lf 136905372803273) (lf 136905372803273)) (node (lf 3178789) (lf 9076897047244492931098) (lf 3178789) (lf 3178789)))) (node (node (node (lf 112711552835723) (lf 3162467) (lf 9224443984833743274022) (lf 112711552835723)) (node (lf 8855234388183685070992) (lf 1144026468625399884) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027448465) (lf 8855392020763685584954) (lf 14027448465) (lf 14027448465)) (node (lf 1675407239156768852) (lf 1107962482066341900) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 117110136348821) (lf 819744752043212816) (lf 1126007667170033732) (lf 117110136348821)) (node (lf 1531963) (lf 8855139800492854706200) (lf 1531963) (lf 1531963)) (node (lf 16577650887) (lf 9372063014101892137072) (lf 16577650887) (lf 16577650887)) (node (lf 69827377979483) (lf 7748524301755060109326) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 86322065875085) (lf 819744752982736926) (lf 86322065875085) (lf 86322065875085)) (node (lf 499745) (lf 9371864809538799108124) (lf 499745) (lf 499745)) (node (lf 6375989279) (lf 891797397272313882) (lf 6375989279) (lf 6375989279)) (node (lf 3187075) (lf 7231862351899992031258) (lf 3187075) (lf 3187075))) (node (node (lf 11342766245) (lf 1144009973803499566) (lf 11342766245) (lf 11342766245)) (node (lf 128107132035269) (lf 9372080988917983051816) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846282987) (lf 1157560357452955718) (lf 16846282987) (lf 16846282987)) (node (lf 3277107) (lf 135250937036836) (lf 3277107) (lf 3277107)))) (node (node (node (lf 5301854223) (lf 3441009) (lf 134153572876356) (lf 5301854223)) (node (lf 101716973625493) (lf 1080980471888609364) (lf 101716973625493) (lf 101716973625493)) (node (lf 133605361377491) (lf 9371864833728054919240) (lf 133605361377491) (lf 133605361377491)) (node (lf 134705544077493) (lf 6125012664882062114830) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1261038684137005076) (lf 734172511369134104) (lf 1108000964973576266) (lf 1261038684137005076)) (node (lf 4094124085) (lf 9372062965723380514840) (lf 4094124085) (lf 4094124085)) (node (lf 14564384921) (lf 1157532865769537548) (lf 14564384921) (lf 14564384921)) (node (lf 138004481663163) (lf 7231817312605183361044) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 10671579279) (lf 774711505823563816) (lf 10671579279) (lf 10671579279)) (node (lf 1450145) (lf 7527046288075924013086) (lf 1450145) (lf 1450145)) (node (lf 140751985574048) (lf 17248337958) (lf 140751985574048) (lf 140751985574048)) (node (lf 3408145) (lf 115459056353306) (lf 3408145) (lf 3408145))) (node (node (lf 97318390243469) (lf 900819991971561526) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388921925) (lf 9371873825534146887724) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826572574827) (lf 1157555961688080488) (lf 69826572574827) (lf 69826572574827)) (node (lf 3506497) (lf 1125990074983989284) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 581671) (lf 3342667) (lf 945847186716246054) (lf 581671)) (node (lf 131404458745999) (lf 963872585778118714) (lf 131404458745999) (lf 131404458745999)) (node (lf 61028197556295) (lf 9372080992216517935150) (lf 61028197556295) (lf 61028197556295)) (node (lf 1144046262788374702) (lf 9076437672385918910476) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 82209907429036952849072140) (lf 3539321) (lf 137453047332946) (lf 82209907429036952849072140)) (node (lf 12416639143) (lf 1144046259834699888) (lf 12416639143) (lf 12416639143)) (node (lf 134704470319253) (lf 9372026965513663807564) (lf 134704470319253) (lf 134704470319253)) (node (lf 1144050661371822294) (lf 8560036925811680657422) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 1270064574955225115) (lf 1116982327987077144) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 9298010295745849426076) (lf 9297915703657241051164) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 67626072694811) (lf 1098966829294845966) (lf 67626072694811) (lf 67626072694811)) (node (lf 140754468896956) (lf 108861583835156) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 99517413531813) (lf 837764099630121004) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026937276696404162) (lf 8855355976573503766558) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1908841) (lf 17248698450) (lf 1908841) (lf 1908841)) (node (lf 3375389) (lf 8560181047596826542106) (lf 3375389) (lf 3375389)))) (node (node (node (lf 42333143965709) (lf 3473751) (lf 9076689888258703278118) (lf 42333143965709)) (node (lf 7583703081) (lf 1135017068199903304) (lf 7583703081) (lf 7583703081)) (node (lf 5436465229) (lf 9372026953419035902006) (lf 5436465229) (lf 5436465229)) (node (lf 1153054011328954544) (lf 9076545758776975998988) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 46731190542357) (lf 3441023) (lf 134148203823154) (lf 46731190542357)) (node (lf 8120639513) (lf 8043492064049366286352) (lf 8120639513) (lf 8120639513)) (node (lf 12618104422856315822162) (lf 9298140915524447191126) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 136905775554777) (lf 78070292037646) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 981886983818403978) (lf 954870333855924252) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12819292335) (lf 7822257242551085383708) (lf 12819292335) (lf 12819292335)) (node (lf 6241820701) (lf 1157540562887917588) (lf 6241820701) (lf 6241820701)) (node (lf 1153061709118619838) (lf 8781541973183208931348) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1384489) (lf 837765199141748782) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485877828) (lf 8855337967672552390696) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1117024664621449416) (lf 1157533969039278148) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3326245) (lf 7231871364596804927524) (lf 3326245) (lf 3326245)))) (node (node (node (lf 112711552966797) (lf 3309923) (lf 606258) (lf 112711552966797)) (node (lf 168229171789875) (lf 981897979403911246) (lf 168229171789875) (lf 168229171789875)) (node (lf 16174948553) (lf 9371909862027747311674) (lf 16174948553) (lf 16174948553)) (node (lf 139104933028083) (lf 9076842996352382992396) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 116560313385109) (lf 918823943845543952) (lf 945864778902487110) (lf 116560313385109)) (node (lf 67623924949019) (lf 6641539518842936737816) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973401673) (lf 88520619204628) (lf 5973401673) (lf 5973401673)) (node (lf 13946306041455445885018) (lf 9076689875064563744782) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 6936696433977169445004) (lf 900827138461597726) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564861) (lf 8043744272225569259548) (lf 1564861) (lf 1564861)) (node (lf 778321) (lf 1157559254988521498) (lf 778321) (lf 778321)) (node (lf 3350935) (lf 8560027925209495666714) (lf 3350935) (lf 3350935))) (node (node (lf 12416524455) (lf 918833290969448500) (lf 12416524455) (lf 12416524455)) (node (lf 15638012101) (lf 9371765739143089799212) (lf 15638012101) (lf 15638012101)) (node (lf 8389484621) (lf 141301337702474) (lf 8389484621) (lf 8389484621)) (node (lf 3391797) (lf 1044925280483164196) (lf 3391797) (lf 3391797)))) (node (node (node (lf 96216999387275) (lf 3539313) (lf 115462009143366) (lf 96216999387275)) (node (lf 134702859460773) (lf 1144030864524427348) (lf 134702859460773) (lf 134702859460773)) (node (lf 1089990970954113218) (lf 9298140907827865796680) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9150688575524852891828) (lf 693632412906897422) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10330573028833030774804) (lf 756694357796782104) (lf 1126035154961088586) (lf 10330573028833030774804)) (node (lf 4094074925) (lf 6420178592157042720796) (lf 4094074925) (lf 4094074925)) (node (lf 16711885001) (lf 1157552656979132428) (lf 16711885001) (lf 16711885001)) (node (lf 9372081034554964132026) (lf 6125057704176870785044) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1318945) (lf 837761900606865448) (lf 1318945) (lf 1318945)) (node (lf 1614019) (lf 6862999530218191224862) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 409633) (lf 1876163) (lf 1876163)) (node (lf 3522833) (lf 135250265948186) (lf 3522833) (lf 3522833))) (node (node (lf 96768634421388) (lf 954863187500105782) (lf 96768634421388) (lf 96768634421388)) (node (lf 42336231399437) (lf 9150666019036560490540) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856700463) (lf 1126027460996972648) (lf 62129856700463) (lf 62129856700463)) (node (lf 3227973) (lf 9224317882944665042980) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 13490266265) (lf 3539279) (lf 1107976775717503014) (lf 13490266265)) (node (lf 1071961176731410574) (lf 1116994973108994106) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 100949364644900102929465358) (lf 8855355988668131672116) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974385) (lf 7305577262904345001996) (lf 1974385) (lf 1974385))) (node (node (lf 97316511015053) (lf 3277179) (lf 137454523727976) (lf 97316511015053)) (node (lf 16577388711) (lf 1144052856904466556) (lf 16577388711) (lf 16577388711)) (node (lf 134704470204565) (lf 8855392031758801862734) (lf 134704470204565) (lf 134704470204565)) (node (lf 2039929) (lf 9529868302) (lf 2039929) (lf 2039929))) (node (node (lf 102815008792731) (lf 878288799225069596) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341791) (lf 8855211860285916020764) (lf 4228341791) (lf 4228341791)) (node (lf 138003407855771) (lf 1157562552718147598) (lf 138003407855771) (lf 138003407855771)) (node (lf 69827243728959) (lf 130851816718356) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 810742502202319010) (lf 927836092177694764) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 5302198343) (lf 8043744273325080887326) (lf 5302198343) (lf 5302198343)) (node (lf 66527500509225) (lf 15972810785) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490077) (lf 1071941381092098074) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1207006483456327693) (lf 3318163) (lf 1125991174495617062) (lf 1207006483456327693)) (node (lf 11879702673) (lf 954875282128011340) (lf 11879702673) (lf 11879702673)) (node (lf 5436448841) (lf 8043699252721969889338) (lf 5436448841) (lf 5436448841)) (node (lf 16846348531) (lf 9395847180) (lf 16846348531) (lf 16846348531))) (node (node (lf 1243039678521868309) (lf 734170311808974864) (lf 1099009158747635762) (lf 1243039678521868309)) (node (lf 16711622839) (lf 9298239956233342550032) (lf 16711622839) (lf 16711622839)) (node (lf 135804250415315) (lf 9372081014206750490710) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905641238745) (lf 1107963581577969678) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 33537051025429) (lf 1080953531236483100) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325167) (lf 9150422815860589019164) (lf 17114325167) (lf 17114325167)) (node (lf 6376087639) (lf 1098966829697499156) (lf 6376087639) (lf 6376087639)) (node (lf 1056895) (lf 1098959680724090900) (lf 1056895) (lf 1056895))) (node (node (lf 57727649128487) (lf 927848737299611694) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912455614661) (lf 9371864816135868874792) (lf 114912455614661) (lf 114912455614661)) (node (lf 1117024664621220008) (lf 1098986072023400516) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3522857) (lf 11006263332) (lf 3522857) (lf 3522857)))) (node (node (node (lf 918828892453707914) (lf 3178861) (lf 16375513138) (lf 918828892453707914)) (node (lf 33538661834789) (lf 1117005970372755534) (lf 33538661834789) (lf 33538661834789)) (node (lf 1728595) (lf 9371927876426256826426) (lf 1728595) (lf 1728595)) (node (lf 139104933028069) (lf 666610813532012558) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14429905049) (lf 954870333050617872) (lf 1107994367903744070) (lf 14429905049)) (node (lf 138001394393243) (lf 9297870665461944008728) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901717) (lf 141301337702433) (lf 8120901717) (lf 8120901717)) (node (lf 140204713140459) (lf 1098956382189207566) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 846764701413179532) (lf 954852741804097566) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 2105535) (lf 9298140883638609985564) (lf 2105535) (lf 2105535)) (node (lf 1056857) (lf 141298250629156) (lf 1056857) (lf 1056857)) (node (lf 3514795) (lf 747682205505208346) (lf 3514795) (lf 3514795))) (node (node (lf 15637749925) (lf 963869287243235380) (lf 15637749925) (lf 15637749925)) (node (lf 50033081294923) (lf 7600977387255553949740) (lf 50033081294923) (lf 50033081294923)) (node (lf 8389533741) (lf 141303216980042) (lf 8389533741) (lf 8389533741)) (node (lf 3391803) (lf 9002893903664964468772) (lf 3391803) (lf 3391803)))) (node (node (node (lf 113811198713999) (lf 3342709) (lf 135253218738246) (lf 113811198713999)) (node (lf 1098981675520925860) (lf 1117010366271782998) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 64327135158341) (lf 9372081006510169096264) (lf 64327135158341) (lf 64327135158341)) (node (lf 69827109511255) (lf 9076491716680959082510) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1515673) (lf 819744752580083736) (lf 1515673) (lf 1515673)) (node (lf 8389107757) (lf 7379409283991684235292) (lf 8389107757) (lf 8389107757)) (node (lf 1794139) (lf 738668412871671822) (lf 1794139) (lf 1794139)) (node (lf 8389615733) (lf 7748371182666264117268) (lf 8389615733) (lf 8389615733))) (node (node (lf 270353) (lf 954855490918711336) (lf 270353) (lf 270353)) (node (lf 46734412161093) (lf 7379535385880762466334) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 13154656324) (lf 1925283) (lf 1925283)) (node (lf 3293461) (lf 945840589646479386) (lf 3293461) (lf 3293461))) (node (node (lf 1433647) (lf 981891933365026870) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 9372062976718496792620) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503584177088541573166) (lf 1126030759531855982) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 3162439) (lf 11140481062) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 13423149208) (lf 3277139) (lf 7748515307749944885286) (lf 13423149208)) (node (lf 3288719405) (lf 918844288233209928) (lf 3288719405) (lf 3288719405)) (node (lf 131405666967695) (lf 8855419039062914973748) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192074449) (lf 84671790792716) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 114910844559503) (lf 3416479) (lf 135256305746036) (lf 114910844559503)) (node (lf 3825655849) (lf 7822104113566684741648) (lf 3825655849) (lf 3825655849)) (node (lf 1098995421161226388) (lf 9298239990318203011150) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 66528306077785) (lf 115458251046926) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 120409073885339) (lf 810737553593761820) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341879) (lf 6862972507520915324956) (lf 8523341879) (lf 8523341879)) (node (lf 16779010202) (lf 10805739540) (lf 16779010202) (lf 16779010202)) (node (lf 115457138711704186634616894) (lf 882786895388885012) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1368103) (lf 981879287706239020) (lf 1368103) (lf 1368103)) (node (lf 118211393167559) (lf 9371927861033094037534) (lf 118211393167559) (lf 118211393167559)) (node (lf 1621361843598065704) (lf 17248977012) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3440927) (lf 9076843004048964386842) (lf 3440927) (lf 3440927)))) (node (node (node (lf 95117487743115) (lf 3473761) (lf 9076843010646034153510) (lf 95117487743115)) (node (lf 16174686381) (lf 1080976071694614604) (lf 16174686381) (lf 16174686381)) (node (lf 7583965201) (lf 8043708259921224646714) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867093) (lf 134149814779916) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10182981059645553180693) (lf 756694357259911184) (lf 945863679390859332) (lf 10182981059645553180693)) (node (lf 12416524441) (lf 6862891440528599253016) (lf 12416524441) (lf 12416524441)) (node (lf 16577667287) (lf 9298276025712291807322) (lf 16577667287) (lf 16577667287)) (node (lf 9445854497302812229816) (lf 8560172033800502018062) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 85837127537679366701088780) (lf 756694358199435294) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516153) (lf 7822338307344378200092) (lf 516153) (lf 516153)) (node (lf 6376054863) (lf 10335035418) (lf 6376054863) (lf 6376054863)) (node (lf 2105599) (lf 9003056024455457079316) (lf 2105599) (lf 2105599))) (node (node (lf 10920940896786848227366) (lf 981880387217866798) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 128107132035271) (lf 8855419032465845207080) (lf 128107132035271) (lf 128107132035271)) (node (lf 876619) (lf 141300532330566) (lf 876619) (lf 876619)) (node (lf 3506479) (lf 115459727441956) (lf 3506479) (lf 3506479)))) (node (node (node (lf 25840603766799) (lf 3285391) (lf 13153943620) (lf 25840603766799)) (node (lf 64324987412501) (lf 963886879429279828) (lf 64324987412501) (lf 64324987412501)) (node (lf 185823505580115) (lf 9372062984415078187066) (lf 185823505580115) (lf 185823505580115)) (node (lf 136905641074869) (lf 8559955861018387841038) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14362787992) (lf 1080953530431176720) (lf 8781695123058330501190) (lf 14362787992)) (node (lf 1126004373065261210) (lf 9150548914451132366872) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8120901657) (lf 137449759055994) (lf 8120901657) (lf 8120901657)) (node (lf 139105067032763) (lf 8781695092272004923406) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 10551816850933027127310) (lf 1080953531370700830) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 2105533) (lf 9372080982320913285148) (lf 2105533) (lf 2105533)) (node (lf 2105561) (lf 1157559255659610148) (lf 2105561) (lf 2105561)) (node (lf 3244301) (lf 10335174682) (lf 3244301) (lf 3244301))) (node (node (lf 1417261) (lf 1116991674574110772) (lf 1417261) (lf 1417261)) (node (lf 1486246156383649867) (lf 9298077842039919706156) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1639378441600843820) (lf 1157552661676752978) (lf 1639378441600843820) (lf 1639378441600843820)) (node (lf 3375425) (lf 9002902910864219226148) (lf 3375425) (lf 3375425)))) (node (node (node (lf 113811198828687) (lf 3277175) (lf 15972810826) (lf 113811198828687)) (node (lf 9002857885867424645268) (lf 1080983770423492698) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762089264516544363790356) (lf 8855392030659290234956) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1684415537923154006) (lf 738668409180684302) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 14563877013) (lf 918823944382414872) (lf 14563877013) (lf 14563877013)) (node (lf 12685107357) (lf 7895918118056491204636) (lf 12685107357) (lf 12685107357)) (node (lf 51133398212635) (lf 17248141326) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389566557) (lf 747678905359712276) (lf 8389566557) (lf 8389566557))) (node (node (lf 1319057) (lf 981891932425502760) (lf 1319057) (lf 1319057)) (node (lf 178126521466949) (lf 7896044219945569435678) (lf 178126521466949) (lf 178126521466949)) (node (lf 1089999767986520226) (lf 13288874054) (lf 1089999767986520226) (lf 1089999767986520226)) (node (lf 3424537) (lf 882790194326568986) (lf 3424537) (lf 3424537))) (node (node (lf 91277957943850287122137102) (lf 1144014371850010678) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912724033677) (lf 8855274920576303972398) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192090799) (lf 1126035157578367094) (lf 132507192090799) (lf 132507192090799)) (node (lf 3424585) (lf 115459861659686) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 13020446858) (lf 3244363) (lf 137450094542886) (lf 13020446858)) (node (lf 105015105872015) (lf 927843788759089210) (lf 105015105872015) (lf 105015105872015)) (node (lf 114362968211596) (lf 9150666020136072118318) (lf 114362968211596) (lf 114362968211596)) (node (lf 140203773485231) (lf 639588116256112652) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 927837191354310794) (lf 3449251) (lf 130855977467986) (lf 927837191354310794)) (node (lf 65425170161703) (lf 1135039058432458864) (lf 65425170161703) (lf 65425170161703)) (node (lf 119311307530389) (lf 9298140910026889052236) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905775308983) (lf 7305658328797149446158) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 50031738724379) (lf 963859940656201752) (lf 50031738724379) (lf 50031738724379)) (node (lf 12684992669) (lf 9371657643955939688476) (lf 12684992669) (lf 12684992669)) (node (lf 67626341195803) (lf 1157552657113350158) (lf 67626341195803) (lf 67626341195803)) (node (lf 1153060609606975676) (lf 9002758786880050085908) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 160531650773029) (lf 783720904101576748) (lf 160531650773029) (lf 160531650773029)) (node (lf 8412670172896167502018) (lf 9371783745845017919518) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547813) (lf 2105418) (lf 16443547813) (lf 16443547813)) (node (lf 3277083) (lf 9224254827052323602458) (lf 3277083) (lf 3277083)))) (node (node (node (lf 84671925944459) (lf 3359063) (lf 891803990651093030) (lf 84671925944459)) (node (lf 3288702993) (lf 1080973872671359048) (lf 3288702993) (lf 3288702993)) (node (lf 1071971074416623758) (lf 8043618185729653817398) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1153054011731804336) (lf 9076536751577721241612) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 7674638256168252850316) (lf 3359103) (lf 1071965570347876402) (lf 7674638256168252850316)) (node (lf 8120639541) (lf 8043483056850111528976) (lf 8120639541) (lf 8120639541)) (node (lf 65427317907539) (lf 9372026969911710318676) (lf 65427317907539) (lf 65427317907539)) (node (lf 113643749955258445145505848) (lf 137448483930126) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 837756402579759242) (lf 918823944650850332) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12819325103) (lf 8043600157037493141532) (lf 12819325103) (lf 12819325103)) (node (lf 6241869853) (lf 891801246838079508) (lf 6241869853) (lf 6241869853)) (node (lf 140204310388927) (lf 882786895791685652) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 95668787273890) (lf 1144008874291871788) (lf 95668787273890) (lf 95668787273890)) (node (lf 1646665) (lf 7527172394363048755240) (lf 1646665) (lf 1646665)) (node (lf 136905372803241) (lf 17249026170) (lf 136905372803241) (lf 136905372803241)) (node (lf 3227941) (lf 9224470999834437779482) (lf 3227941) (lf 3227941)))) (node (node (node (lf 95118293082253) (lf 3195235) (lf 9224480013630762303526) (lf 95118293082253)) (node (lf 32439284441139) (lf 954876381639639118) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027432137) (lf 8043744288718243676218) (lf 14027432137) (lf 14027432137)) (node (lf 1675407239156768820) (lf 9002893890470824935436) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 98966516727957) (lf 837759150552727568) (lf 9076743947946906239044) (lf 98966516727957)) (node (lf 67624059232307) (lf 9297861658262689251352) (lf 67624059232307) (lf 67624059232307)) (node (lf 1108004270019068102) (lf 9372081028500401651824) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 69827377979451) (lf 8560181040999756775438) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 103914386186389) (lf 837759151492251678) (lf 103914386186389) (lf 103914386186389)) (node (lf 466993) (lf 8043708243428550230044) (lf 466993) (lf 466993)) (node (lf 8523603999) (lf 141297579540506) (lf 8523603999) (lf 8523603999)) (node (lf 3252619) (lf 7305649328194964455450) (lf 3252619) (lf 3252619))) (node (node (lf 128104447402149) (lf 819754099167117364) (lf 128104447402149) (lf 128104447402149)) (node (lf 14027399365) (lf 7600842279266732589100) (lf 14027399365) (lf 14027399365)) (node (lf 16779165931) (lf 1126008769299300422) (lf 16779165931) (lf 16779165931)) (node (lf 3309875) (lf 137449960325156) (lf 3309875) (lf 3309875)))) (node (node (node (lf 5301985295) (lf 3457393) (lf 135253084520516) (lf 5301985295)) (node (lf 134702591025317) (lf 1117009266760155220) (lf 134702591025317) (lf 134702591025317)) (node (lf 981902380739748034) (lf 8855365006862502707272) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 9298276040563618513108) (lf 84671925010446) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1261056276323049492) (lf 878287699444989976) (lf 1126015363751493706) (lf 1261056276323049492)) (node (lf 4094124077) (lf 9372080980121890029592) (lf 4094124077) (lf 4094124077)) (node (lf 14564368585) (lf 1157533965281181708) (lf 14564368585) (lf 14564368585)) (node (lf 9372081034555501134042) (lf 7305604288900155785236) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 12819095707) (lf 783718705078321192) (lf 12819095707) (lf 12819095707)) (node (lf 2105521) (lf 8043555122140730982430) (lf 2105521) (lf 2105521)) (node (lf 2900074) (lf 1157552658723962918) (lf 2900074) (lf 2900074)) (node (lf 3440913) (lf 127553684439066) (lf 3440913) (lf 3440913))) (node (node (lf 103915460010125) (lf 918834390481076278) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436448843) (lf 9371900847131911159852) (lf 5436448843) (lf 5436448843)) (node (lf 62129856929839) (lf 1157559260223012968) (lf 62129856929839) (lf 62129856929839)) (node (lf 3522881) (lf 8560235096289913225252) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 11342651537) (lf 3375437) (lf 1044926379994791974) (lf 11342651537)) (node (lf 855780697969049742) (lf 981886984287633466) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 43435743043599) (lf 8043618184630142189620) (lf 43435743043599) (lf 43435743043599)) (node (lf 1080995317913600174) (lf 6051198665889813790732) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 10035389090458612408334) (lf 3187075) (lf 130857453863016) (lf 10035389090458612408334)) (node (lf 16577405111) (lf 1135043456478969976) (lf 16577405111) (lf 16577405111)) (node (lf 134704738771141) (lf 9298276018015710412876) (lf 134704738771141) (lf 134704738771141)) (node (lf 1144050661371822262) (lf 8781397854696597929998) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 1270064576834273307) (lf 1134996726496591896) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1564735) (lf 6862963500321660567580) (lf 1564735) (lf 1564735)) (node (lf 67626072629275) (lf 1098956383061966862) (lf 67626072629275) (lf 67626072629275)) (node (lf 2089087) (lf 9932718100) (lf 2089087) (lf 2089087))) (node (node (lf 125905692598437) (lf 900814494413422636) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026937276964839618) (lf 9298077834343338311710) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 66528037642313) (lf 15570108449) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391773) (lf 9002902905366661087258) (lf 3391773) (lf 3391773)))) (node (node (node (lf 42334217707533) (lf 3359067) (lf 945847186716442662) (lf 42334217707533)) (node (lf 7583703057) (lf 1144024267454660680) (lf 7583703057) (lf 7583703057)) (node (lf 5436465225) (lf 9298276005921082507318) (lf 5436465225) (lf 5436465225)) (node (lf 16577896691) (lf 9395650572) (lf 16577896691) (lf 16577896691))) (node (node (lf 46732801155093) (lf 3473791) (lf 1071984262045827122) (lf 46732801155093)) (node (lf 12416639157) (lf 8855211853688846254096) (lf 12416639157) (lf 12416639157)) (node (lf 12618104419557713788998) (lf 9371927891819419615318) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 136905775456473) (lf 1044913185855258638) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 981886983952621706) (lf 963859940924637212) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12819292319) (lf 7896044218846057807900) (lf 12819292319) (lf 12819292319)) (node (lf 8389369933) (lf 1044923634168954900) (lf 8389369933) (lf 8389369933)) (node (lf 1153061709118554302) (lf 9002902902068126203924) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 26940786663461) (lf 900815593925050414) (lf 26940786663461) (lf 26940786663461)) (node (lf 12101460473106039095364) (lf 9298059825442386935848) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1117024664621449384) (lf 141300398112836) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3424553) (lf 747687703063347236) (lf 3424553) (lf 3424553)))) (node (node (node (lf 774704907479523466) (lf 3342691) (lf 14093533234) (lf 774704907479523466)) (node (lf 168229171806259) (lf 981897981551394894) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027399313) (lf 8855419042361449857082) (lf 14027399313) (lf 14027399313)) (node (lf 139104664576213) (lf 9076870017950147264524) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 116560313417877) (lf 927831143100301328) (lf 1044943972181033030) (lf 116560313417877)) (node (lf 11585104751533025091634) (lf 6862900447727854010392) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8120901719) (lf 2105377) (lf 8120901719) (lf 8120901719)) (node (lf 13946306041455445884986) (lf 945833992576909326) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 720662262378037388) (lf 918823944785068062) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1564857) (lf 8855401011470265925660) (lf 1564857) (lf 1564857)) (node (lf 761945) (lf 11006148641) (lf 761945) (lf 761945)) (node (lf 3416479) (lf 9002749782979330211866) (lf 3416479) (lf 3416479))) (node (node (lf 15637749927) (lf 927840490224205876) (lf 15637749927) (lf 15637749927)) (node (lf 15638077641) (lf 7527109346167288709164) (lf 15638077641) (lf 15638077641)) (node (lf 8389484589) (lf 127554154201162) (lf 8389484589) (lf 8389484589)) (node (lf 3359031) (lf 1107975676205875236) (lf 3359031) (lf 3359031)))) (node (node (node (lf 113809185431691) (lf 3178869) (lf 127556637229126) (lf 113809185431691)) (node (lf 134702859460757) (lf 981902377450422358) (lf 134702859460757) (lf 134702859460757)) (node (lf 1744981) (lf 9298239987019668127816) (lf 1744981) (lf 1744981)) (node (lf 9298262528114529304756) (lf 7748326143371455447054) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1253525) (lf 774708756306296856) (lf 9224444009022999085138) (lf 1253525)) (node (lf 4094074909) (lf 6641539521041959993372) (lf 4094074909) (lf 4094074909)) (node (lf 14564270233) (lf 1157555955514064908) (lf 14564270233) (lf 14564270233)) (node (lf 9298289549712696230074) (lf 90169885884436) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 270367) (lf 900812295390167080) (lf 270367) (lf 270367)) (node (lf 1630403) (lf 8043591150937750011934) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 1318962) (lf 1876131) (lf 1876131)) (node (lf 3178773) (lf 137449289236506) (lf 3178773) (lf 3178773))) (node (node (lf 103365905588364) (lf 963870386754863158) (lf 103365905588364) (lf 103365905588364)) (node (lf 6241755211) (lf 9298239971626505338924) (lf 6241755211) (lf 6241755211)) (node (lf 61030076637231) (lf 1157562558757945448) (lf 61030076637231) (lf 61030076637231)) (node (lf 3260741) (lf 8781695104366632828964) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 11275534480) (lf 3162451) (lf 1125991174495420454) (lf 11275534480)) (node (lf 8781505959783715618958) (lf 1135009371618508858) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100949364644900102929432590) (lf 9371864822732938641460) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211049) (lf 8781316788803793485836) (lf 7584211049) (lf 7584211049))) (node (node (lf 114908697059469) (lf 3309947) (lf 134156391448686) (lf 114908697059469)) (node (lf 1107989974287311014) (lf 5756068777307456864272) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1098997070630109380) (lf 8855401038958056620110) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 66528440393833) (lf 107761669537806) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 120407194837147) (lf 756694358065217564) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341883) (lf 9297933718055750565916) (lf 8523341883) (lf 8523341883)) (node (lf 16779010258) (lf 738678859507204116) (lf 16779010258) (lf 16779010258)) (node (lf 69826975227999) (lf 134150351650836) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1026915284316102818) (lf 954857689941966892) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 5839069255) (lf 8855419026968287068190) (lf 5839069255) (lf 5839069255)) (node (lf 1621361844068098120) (lf 15973228654) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3522845) (lf 8560235090792355086362) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1207006484530069517) (lf 3375457) (lf 9002956955159259398182) (lf 1207006484530069517)) (node (lf 16174686383) (lf 954875284275494988) (lf 16174686383) (lf 16174686383)) (node (lf 7583965261) (lf 8855355991966666555450) (lf 7583965261) (lf 7583965261)) (node (lf 16577880275) (lf 115458116829196) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182981059645553180693) (lf 878285499884830736) (lf 891820483325509700) (lf 10182981059645553180693)) (node (lf 12416622761) (lf 9372026932528314974224) (lf 12416622761) (lf 12416622761)) (node (lf 14564384979) (lf 9150666044325327929434) (lf 14564384979) (lf 14564384979)) (node (lf 136905641238713) (lf 1125977980355887118) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 51129237069845) (lf 1116982328255512604) (lf 51129237069845) (lf 51129237069845)) (node (lf 17114325151) (lf 9297996768450533867548) (lf 17114325151) (lf 17114325151)) (node (lf 6376087631) (lf 1157559254585868308) (lf 6376087631) (lf 6376087631)) (node (lf 1056893) (lf 1107966880113049620) (lf 1056893) (lf 1056893))) (node (node (lf 57727649128485) (lf 954858789453594670) (lf 57727649128485) (lf 57727649128485)) (node (lf 119310502125765) (lf 8855364989270316662824) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925227) (lf 1157559257807093828) (lf 1925227) (lf 1925227)) (node (lf 3506477) (lf 107763145932836) (lf 3506477) (lf 3506477)))) (node (node (node (lf 918828892453732493) (lf 3244397) (lf 16509747250) (lf 918828892453732493)) (node (lf 64325524299827) (lf 1135020366734786638) (lf 64325524299827) (lf 64325524299827)) (node (lf 50033618231379) (lf 9150666026733141884986) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028053) (lf 7231790287708884205582) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14429905055) (lf 963859940119330832) (lf 1126008766681661510) (lf 14429905055)) (node (lf 138001528610971) (lf 7895981166252251250712) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973385241) (lf 141302814277665) (lf 5973385241) (lf 5973385241)) (node (lf 140204713140443) (lf 1107963581578166286) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 34636696870927) (lf 963859941058854942) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548473) (lf 9371927859933582409756) (lf 1548473) (lf 1548473)) (node (lf 729121) (lf 1157552658589745188) (lf 729121) (lf 729121)) (node (lf 3547567) (lf 7748380193164053757978) (lf 3547567) (lf 3547567))) (node (node (lf 15637815465) (lf 981883685752750132) (lf 15637815465) (lf 15637815465)) (node (lf 58829174317131) (lf 8043699245025388494892) (lf 58829174317131) (lf 58829174317131)) (node (lf 7583932461) (lf 141303619682378) (lf 7583932461) (lf 7583932461)) (node (lf 3506491) (lf 891802891139465252) (lf 3506491) (lf 3506491)))) (node (node (node (lf 96217938911371) (lf 3162487) (lf 137452242026566) (lf 96217938911371)) (node (lf 1098981675520925844) (lf 1135024764781297750) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 46734814781461) (lf 8855365009061525962828) (lf 46734814781461) (lf 46734814781461)) (node (lf 69827109511223) (lf 9224065669270903930894) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1777817) (lf 837759151089598488) (lf 1777817) (lf 1777817)) (node (lf 8389107741) (lf 7526983236581629083676) (lf 8389107741) (lf 8389107741)) (node (lf 51133398278219) (lf 1157516373229092878) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732084797) (lf 8781388850795878055956) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1319071) (lf 954870334661230632) (lf 1319071) (lf 1319071)) (node (lf 1459212463857270853) (lf 7527109338470707314718) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1990851) (lf 13154394180) (lf 1990851) (lf 1990851)) (node (lf 3326229) (lf 1098962979258777626) (lf 3326229) (lf 3326229))) (node (node (lf 26941189316623) (lf 1080963977066709046) (lf 26941189316623) (lf 26941189316623)) (node (lf 6241755205) (lf 9372080991117006307372) (lf 6241755205) (lf 6241755205)) (node (lf 13503521126143666798638) (lf 1157562559160598638) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3211591) (lf 107763280150566) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 109962438312080) (lf 3293523) (lf 8560172046994641551398) (lf 109962438312080)) (node (lf 3288719401) (lf 927851485340483656) (lf 3288719401) (lf 3288719401)) (node (lf 131405532684431) (lf 9298239976024551850036) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192074417) (lf 7748326142271943819276) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 11879456909) (lf 3441021) (lf 137455329034356) (lf 11879456909)) (node (lf 3825655833) (lf 7895891089861657165840) (lf 3825655833) (lf 3825655833)) (node (lf 1098997070629994644) (lf 9298276019115222040654) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 66528306077753) (lf 127552879132686) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 102815008776331) (lf 819744752848519196) (lf 102815008776331) (lf 102815008776331)) (node (lf 4228243487) (lf 8043564128240474112028) (lf 4228243487) (lf 4228243487)) (node (lf 137453652033690) (lf 17248190484) (lf 137453652033690) (lf 137453652033690)) (node (lf 115457138711704186097745982) (lf 891794094777843732) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 30239724216359) (lf 981891932693938220) (lf 30239724216359) (lf 30239724216359)) (node (lf 963883583378350274) (lf 9298239963929923944478) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 136905372803301) (lf 16509747233) (lf 136905372803301) (lf 136905372803301)) (node (lf 3473695) (lf 9224416956638909235226) (lf 3473695) (lf 3473695)))) (node (node (node (lf 112709673787531) (lf 3490145) (lf 9224416963235979001894) (lf 112709673787531)) (node (lf 11879653521) (lf 1117004868713644108) (lf 11879653521) (lf 11879653521)) (node (lf 14027448525) (lf 8855364999165921312826) (lf 14027448525) (lf 14027448525)) (node (lf 68727597867061) (lf 135249326424076) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 99516339658901) (lf 774708755769425936) (lf 1044942872669405252) (lf 99516339658901)) (node (lf 16711622825) (lf 7526974227183351070744) (lf 16711622825) (lf 16711622825)) (node (lf 135804116164807) (lf 9372063002007264231514) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854497302006923448) (lf 8781532962685419290638) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 85837127663781805736280084) (lf 774708756708950046) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516145) (lf 8043699236229295472668) (lf 516145) (lf 516145)) (node (lf 8523604055) (lf 10805788698) (lf 8523604055) (lf 8523604055)) (node (lf 2105597) (lf 9003083046053221351444) (lf 2105597) (lf 2105597))) (node (node (lf 10920940896786848227364) (lf 1080959579020197934) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 14027399367) (lf 9150566937645734903848) (lf 14027399367) (lf 14027399367)) (node (lf 8255299691) (lf 1157552660871446598) (lf 8255299691) (lf 8255299691)) (node (lf 3162419) (lf 127554355527716) (lf 3162419) (lf 3162419)))) (node (node (node (lf 43432789811215) (lf 3309935) (lf 115461874925636) (lf 43432789811215)) (node (lf 64324987297813) (lf 981901277938794580) (lf 64324987297813) (lf 64324987297813)) (node (lf 185823505596499) (lf 8855355999663247949896) (lf 185823505596499) (lf 185823505596499)) (node (lf 139104664461525) (lf 8781316789903305113614) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117659959279768) (lf 1116982327450206224) (lf 9076843028238220197958) (lf 117659959279768)) (node (lf 137451571470490) (lf 8855419023669752184856) (lf 137451571470490) (lf 137451571470490)) (node (lf 14564384981) (lf 9395511308) (lf 14564384981) (lf 14564384981)) (node (lf 140204578857179) (lf 9003056021156922195982) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 10551960982613844549658) (lf 1116982328389730334) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1515697) (lf 6862945487022662680606) (lf 1515697) (lf 1515697)) (node (lf 1777825) (lf 11140382753) (lf 1777825) (lf 1777825)) (node (lf 3293453) (lf 107762474844186) (lf 3293453) (lf 3293453))) (node (node (lf 4094009381) (lf 1135006073083625524) (lf 4094009381) (lf 4094009381)) (node (lf 1486246157188956235) (lf 9371864818334892130348) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1639371844128178220) (lf 1157559258746617938) (lf 1639371844128178220) (lf 1639371844128178220)) (node (lf 3408193) (lf 9076689887159191650340) (lf 3408193) (lf 3408193)))) (node (node (node (lf 783713206245908618) (lf 3309943) (lf 16375513162) (lf 783713206245908618)) (node (lf 1499191) (lf 1117012565295038554) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 9298113888429124780108) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1684412239320891446) (lf 8560027918612425900046) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 14564139161) (lf 927831143637172248) (lf 14564139161) (lf 14564139161)) (node (lf 16980091067) (lf 8043492070646436053020) (lf 16980091067) (lf 16980091067)) (node (lf 67626206978075) (lf 78073983025166) (lf 67626206978075) (lf 67626206978075)) (node (lf 8389566525) (lf 7231871355800711905300) (lf 8389566525) (lf 8389566525))) (node (node (lf 1351843) (lf 1080956280485314600) (lf 1351843) (lf 1351843)) (node (lf 117111747322053) (lf 8043618172535514284062) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443580645) (lf 13288611910) (lf 16443580645) (lf 16443580645)) (node (lf 3473689) (lf 7748515301152875118618) (lf 3473689) (lf 3473689))) (node (node (lf 11142328850567594819598) (lf 1144021519950659638) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13960323268) (lf 9297996778346138517550) (lf 13960323268) (lf 13960323268)) (node (lf 140203907735759) (lf 1157562559697469558) (lf 140203907735759) (lf 140203907735759)) (node (lf 3457353) (lf 127554489745446) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 319503) (lf 3260747) (lf 882796790993535014) (lf 319503)) (node (lf 131404458746023) (lf 954865386523361338) (lf 131404458746023) (lf 131404458746023)) (node (lf 1695823) (lf 9372026949020989390894) (lf 1695823) (lf 1695823)) (node (lf 140203773255855) (lf 7305550241306580729868) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1187857) (lf 3473785) (lf 134154512400466) (lf 1187857)) (node (lf 11437512784544570728498) (lf 1135039060579942512) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 134704470319301) (lf 9150666036628746534988) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204310421719) (lf 747675608435441678) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 50031738740763) (lf 981874339165716504) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091053) (lf 6862945485923151052828) (lf 16980091053) (lf 16980091053)) (node (lf 67626072694859) (lf 1071934785297694734) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153060609606975676) (lf 9932521492) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 160532187643941) (lf 810742501865848876) (lf 160532187643941) (lf 160532187643941)) (node (lf 954875284611965122) (lf 8043681222930297585694) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 15369543845) (lf 14093533217) (lf 15369543845) (lf 15369543845)) (node (lf 3293467) (lf 891797393581326362) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1155085) (lf 3408215) (lf 7748524314949199642662) (lf 1155085)) (node (lf 7583703085) (lf 1080973874818842696) (lf 7583703085) (lf 7583703085)) (node (lf 130855776862350) (lf 9371864823832450269238) (lf 130855776862350) (lf 130855776862350)) (node (lf 1153054011731607728) (lf 91268860657676) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1220629) (lf 3383707) (lf 1098987168514752562) (lf 1220629)) (node (lf 3825541145) (lf 6862900443329807499280) (lf 3825541145) (lf 3825541145)) (node (lf 65426781003847) (lf 9372081013107238862932) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955257345633878072) (lf 882783596854001678) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 981871590655615114) (lf 927831143905607708) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12819325087) (lf 7527109337371195686940) (lf 12819325087) (lf 12819325087)) (node (lf 6241820749) (lf 1157533965818052628) (lf 6241820749) (lf 6241820749)) (node (lf 1153061709118619886) (lf 9002893894868871446548) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 100066833784994) (lf 810743601377476654) (lf 100066833784994) (lf 100066833784994)) (node (lf 57729259987013) (lf 7600959370658021179432) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789159081) (lf 17247584306) (lf 132506789159081) (lf 132506789159081)) (node (lf 3260709) (lf 9224480007033692536858) (lf 3260709) (lf 3260709)))) (node (node (node (lf 112710479126669) (lf 3228003) (lf 13153894450) (lf 112710479126669)) (node (lf 1378133375436881971) (lf 954876383787122766) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 16174948557) (lf 8855401027962940342330) (lf 16174948557) (lf 16174948557)) (node (lf 1675405039931916340) (lf 9076680866765797359628) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 116558702772373) (lf 900809545336029200) (lf 9224317900536851087428) (lf 116558702772373)) (node (lf 67624059232283) (lf 6346391613663047041048) (lf 67624059232283) (lf 67624059232283)) (node (lf 1777753) (lf 9372081032898448162936) (lf 1777753) (lf 1777753)) (node (lf 68727731871803) (lf 8781541969884674048014) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 103914386186381) (lf 878304192522305566) (lf 103914386186381) (lf 103914386186381)) (node (lf 1056825) (lf 8043735265026314502172) (lf 1056825) (lf 1056825)) (node (lf 778333) (lf 1157540563290570778) (lf 778333) (lf 778333)) (node (lf 3285391) (lf 738675006250450970) (lf 3285391) (lf 3285391))) (node (node (lf 11879653543) (lf 837768497676632116) (lf 11879653543) (lf 11879653543)) (node (lf 128107668906181) (lf 8855220876281263800364) (lf 128107668906181) (lf 128107668906181)) (node (lf 8389533803) (lf 1157562556476244038) (lf 8389533803) (lf 8389533803)) (node (lf 3326259) (lf 891802890870865956) (lf 3326259) (lf 3326259)))) (node (node (node (lf 43433863667727) (lf 3482023) (lf 137452107808836) (lf 43433863667727)) (node (lf 134702591025301) (lf 1117009268907638868) (lf 134702591025301) (lf 134702591025301)) (node (lf 1089988771796639938) (lf 9150512912042392404040) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 9298276040563618513076) (lf 7231817309306648477710) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10330573028833030774804) (lf 734173610880778264) (lf 1071984262045827146) (lf 10330573028833030774804)) (node (lf 4094124061) (lf 6198817663272125448220) (lf 4094124061) (lf 4094124061)) (node (lf 16711885013) (lf 88520081883148) (lf 16711885013) (lf 16711885013)) (node (lf 9372081034555501134010) (lf 9076491719979493965844) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 12819095695) (lf 810740302842593320) (lf 12819095695) (lf 12819095695)) (node (lf 2105505) (lf 6862972508620426952734) (lf 2105505) (lf 2105505)) (node (lf 1925349) (lf 1157555957258895398) (lf 1925349) (lf 1925349)) (node (lf 3457297) (lf 130852219371546) (lf 3457297) (lf 3457297))) (node (node (lf 846773498580074636) (lf 927841589735833654) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 51132458688581) (lf 8855419034664868462636) (lf 51132458688581) (lf 51132458688581)) (node (lf 69826572574799) (lf 1108013059601661985) (lf 69826572574799) (lf 69826572574799)) (node (lf 3547567) (lf 9002956954059747770404) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 13490135185) (lf 3359055) (lf 1071947978161668134) (lf 13490135185)) (node (lf 1071961176731410598) (lf 981891933633462330) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 61028197556239) (lf 7527172400960118521908) (lf 61028197556239) (lf 61028197556239)) (node (lf 1144046262788145326) (lf 81373255860236) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 10035389090458612408332) (lf 3219847) (lf 134155988795496) (lf 10035389090458612408332)) (node (lf 12819292327) (lf 1144050655733727352) (lf 12819292327) (lf 12819292327)) (node (lf 119311307415701) (lf 9372062994310682837068) (lf 119311307415701) (lf 119311307415701)) (node (lf 1117028513516011702) (lf 9002758783581515202574) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1270064576834289691) (lf 1144003925751349272) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4228341815) (lf 7527046286976412385308) (lf 4228341815) (lf 4228341815)) (node (lf 104576584825608357357961242) (lf 1107974028549603342) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 69827243729007) (lf 115458653700116) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 125906229469349) (lf 918828892922937388) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 8043708244528061857822) (lf 1630279) (lf 1630279)) (node (lf 66528037642281) (lf 15570575464) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440925) (lf 9076689881661633511450) (lf 3440925) (lf 3440925)))) (node (node (node (lf 42334217805837) (lf 3391835) (lf 1071947978161864742) (lf 42334217805837)) (node (lf 11879702701) (lf 1144024269602144328) (lf 11879702701) (lf 11879702701)) (node (lf 7583965263) (lf 9372080996614564446262) (lf 7583965263) (lf 7583965263)) (node (lf 16846332147) (lf 107761535320076) (lf 16846332147) (lf 16846332147))) (node (node (lf 46732801187861) (lf 3506559) (lf 1099005860212703282) (lf 46732801187861)) (node (lf 12416639145) (lf 8043618164838932889616) (lf 12416639145) (lf 12416639145)) (node (lf 12618104422856315822150) (lf 9298239994716249522262) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 136905775456441) (lf 1071934784022134798) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1286173) (lf 981874339434151964) (lf 1286173) (lf 1286173)) (node (lf 17114325175) (lf 8043618171436002656284) (lf 17114325175) (lf 17114325175)) (node (lf 6241755165) (lf 1157552657516003348) (lf 6241755165) (lf 6241755165)) (node (lf 1153061708850118846) (lf 9076689878363098628116) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 31338833174565) (lf 918829992434565166) (lf 31338833174565) (lf 31338833174565)) (node (lf 12101532535098593321030) (lf 8855355982071061905448) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1080992018976014504) (lf 1157552660737228868) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3457321) (lf 8781397866791225835556) (lf 3457321) (lf 3457321)))) (node (node (node (lf 918820095555379338) (lf 3178857) (lf 15570108466) (lf 918820095555379338)) (node (lf 1482805) (lf 1080977171206242382) (lf 1482805) (lf 1482805)) (node (lf 16174948497) (lf 9150566947541339553850) (lf 16174948497) (lf 16174948497)) (node (lf 139104664576181) (lf 9076897039547911536652) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12282224793) (lf 927848735286345744) (lf 1071965570347909190) (lf 12282224793)) (node (lf 94905178124558541550665754) (lf 8043492068447412797464) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973401625) (lf 141300398063649) (lf 5973401625) (lf 5973401625)) (node (lf 13946297033705294348346) (lf 1044913185855455246) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 846764701413228692) (lf 927831144039825438) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1564849) (lf 8855419025868775440412) (lf 1564849) (lf 1564849)) (node (lf 761937) (lf 11007172644) (lf 761937) (lf 761937)) (node (lf 3449251) (lf 9224110711864247484442) (lf 3449251) (lf 3449251))) (node (node (lf 11879653541) (lf 954862087988478004) (lf 11879653541) (lf 11879653541)) (node (lf 15638143177) (lf 8043618180232095678508) (lf 15638143177) (lf 15638143177)) (node (lf 7181279277) (lf 141302814277706) (lf 7181279277) (lf 7181279277)) (node (lf 3424567) (lf 882795691884707876) (lf 3424567) (lf 3424567)))) (node (node (node (lf 96217938927759) (lf 3277173) (lf 130855172161606) (lf 96217938927759)) (node (lf 134702322458773) (lf 981902379597906006) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327403610195) (lf 9372026963314640552008) (lf 64327403610195) (lf 64327403610195)) (node (lf 9298276040562678857908) (lf 8559982882616152113166) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12416393365) (lf 783715955561054232) (lf 9003083092232709718120) (lf 12416393365)) (node (lf 8389107765) (lf 6715326497336932417564) (lf 8389107765) (lf 8389107765)) (node (lf 16711884953) (lf 1157559254048997388) (lf 16711884953) (lf 16711884953)) (node (lf 9372076526007534436538) (lf 7231862348601457147924) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 270365) (lf 918826693899681832) (lf 270365) (lf 270365)) (node (lf 1728707) (lf 6863008537417445982238) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 2105394) (lf 1990891) (lf 1990891)) (node (lf 3227925) (lf 882790193923768346) (lf 3227925) (lf 3227925))) (node (node (lf 103365704188044) (lf 963877534855512118) (lf 103365704188044) (lf 103365704188044)) (node (lf 5167996941) (lf 9372026947921477763116) (lf 5167996941) (lf 5167996941)) (node (lf 69826438094895) (lf 1157559260625666158) (lf 69826438094895) (lf 69826438094895)) (node (lf 3293509) (lf 9076843009546522525732) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 13423018128) (lf 3195219) (lf 7305793449980110340134) (lf 13423018128)) (node (lf 1071961176664227982) (lf 1144016570873266234) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131405666967751) (lf 8855364995867386429492) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584161873) (lf 9002677717688710758412) (lf 7584161873) (lf 7584161873))) (node (node (lf 11879456911) (lf 3375485) (lf 135255903092846) (lf 11879456911)) (node (lf 1515577) (lf 5829855753602429288464) (lf 1515577) (lf 1515577)) (node (lf 972894631594852500) (lf 8855419053356566134862) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 66528440393817) (lf 108861181181966) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 102814874558603) (lf 774708756574732316) (lf 102814874558603) (lf 102814874558603)) (node (lf 4228309039) (lf 9371720694350722990108) (lf 4228309039) (lf 4228309039)) (node (lf 14698561690) (lf 1157515274120101908) (lf 14698561690) (lf 14698561690)) (node (lf 69826975227967) (lf 135249863294996) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1026919682362613922) (lf 954870334929666092) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 5839118407) (lf 9150566932148176764958) (lf 5839118407) (lf 5839118407)) (node (lf 1621361844068098088) (lf 17248927854) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3359007) (lf 8781596019677272358938) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1207006484530167821) (lf 3408225) (lf 9224317884044176670758) (lf 1207006484530167821)) (node (lf 11879686313) (lf 963882481382768716) (lf 11879686313) (lf 11879686313)) (node (lf 7583965257) (lf 9150503897146556252218) (lf 7583965257) (lf 7583965257)) (node (lf 16846315731) (lf 127552744914956) (lf 16846315731) (lf 16846315731))) (node (node (lf 1243039680132481045) (lf 734172510832263184) (lf 7748524331441874059332) (lf 1243039680132481045)) (node (lf 12416622745) (lf 9372080975723843518480) (lf 12416622745) (lf 12416622745)) (node (lf 135804250415303) (lf 9298239996915272777818) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641107641) (lf 7305793436785970806798) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 33537051025421) (lf 1134996726765027356) (lf 33537051025421) (lf 33537051025421)) (node (lf 9371806279240076607646) (lf 9371783744745506291740) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8523604059) (lf 1107974028952256532) (lf 8523604059) (lf 8523604059)) (node (lf 1056889) (lf 9002956945263654748180) (lf 1056889) (lf 1056889))) (node (node (lf 57728185999397) (lf 954870335063883822) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595147973) (lf 9150512894450206359592) (lf 128106595147973) (lf 128106595147973)) (node (lf 909419) (lf 1157560357318737988) (lf 909419) (lf 909419)) (node (lf 3359023) (lf 108862657576996) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1171471) (lf 3211631) (lf 16778215474) (lf 1171471)) (node (lf 29140480991253) (lf 1144027565989544014) (lf 29140480991253) (lf 29140480991253)) (node (lf 1522266157846528083) (lf 9298239979323086733370) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139104933028021) (lf 7305577264003856629774) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12215107736) (lf 981874338628845584) (lf 9076743949046417866822) (lf 12215107736)) (node (lf 104466222637210) (lf 8043618169236979400728) (lf 104466222637210) (lf 104466222637210)) (node (lf 8120901705) (lf 141303619682337) (lf 8120901705) (lf 8120901705)) (node (lf 140204713140411) (lf 1125977980356083726) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 52228882915343) (lf 981874339568369694) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548465) (lf 9298239962830412316700) (lf 1548465) (lf 1548465)) (node (lf 106390194915959185433296928) (lf 1157555957124677668) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3383707) (lf 8781397861293667696666) (lf 3383707) (lf 3383707))) (node (node (lf 15637881001) (lf 981891933230809140) (lf 15637881001) (lf 15637881001)) (node (lf 58829979623499) (lf 8855355984270085161004) (lf 58829979623499) (lf 58829979623499)) (node (lf 8389238829) (lf 141303753916490) (lf 8389238829) (lf 8389238829)) (node (lf 3522875) (lf 8560181053094384680996) (lf 3522875) (lf 3522875)))) (node (node (node (lf 113810124955787) (lf 3211639) (lf 14093533258) (lf 113810124955787)) (node (lf 1098979476296204436) (lf 1144031964036055126) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 64327135158293) (lf 9298086866831360507980) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528440148023) (lf 90169483231246) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14564139161) (lf 878304192119652376) (lf 14564139161) (lf 14564139161)) (node (lf 12685107381) (lf 7600770212876601507868) (lf 12685107381) (lf 12685107381)) (node (lf 67626206978131) (lf 9529729038) (lf 67626206978131) (lf 67626206978131)) (node (lf 8389615709) (lf 9002749779680795328532) (lf 8389615709) (lf 8389615709))) (node (node (lf 1319069) (lf 963862690173468712) (lf 1319069) (lf 1319069)) (node (lf 178125984563269) (lf 7600896314765679738910) (lf 178125984563269) (lf 178125984563269)) (node (lf 1990819) (lf 17248583748) (lf 1990819) (lf 1990819)) (node (lf 3375385) (lf 1125984577425653786) (lf 3375385) (lf 3375385))) (node (node (lf 61026049777679) (lf 1116992774085738550) (lf 61026049777679) (lf 61026049777679)) (node (lf 5167947789) (lf 7600896323561772761134) (lf 5167947789) (lf 5167947789)) (node (lf 13503584176538449985582) (lf 1157560360539963508) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3293511) (lf 108862791794726) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 9597722763) (lf 3342675) (lf 9002893904764476096550) (lf 9597722763)) (node (lf 3288719377) (lf 954873083104755784) (lf 3288719377) (lf 3288719377)) (node (lf 130855844044998) (lf 9372026952319524274228) (lf 130855844044998) (lf 130855844044998)) (node (lf 132507191877809) (lf 90169349013516) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14026940557) (lf 3473789) (lf 137455463252086) (lf 14026940557)) (node (lf 8120639543) (lf 9150269686876188377104) (lf 8120639543) (lf 8120639543)) (node (lf 1761367) (lf 9372062995410194464846) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950943320) (lf 130851414065166) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 120407194820747) (lf 837759151358033948) (lf 120407194820747) (lf 120407194820747)) (node (lf 8523341871) (lf 6862999529118679597084) (lf 8523341871) (lf 8523341871)) (node (lf 6241869909) (lf 141297176690708) (lf 6241869909) (lf 6241869909)) (node (lf 115457138711701987074490430) (lf 945837291111596052) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 3691323431) (lf 1080958479508570156) (lf 3691323431) (lf 3691323431)) (node (lf 113263121064130) (lf 9372026940224896368670) (lf 113263121064130) (lf 113263121064130)) (node (lf 136904835899561) (lf 17248993398) (lf 136904835899561) (lf 136904835899561)) (node (lf 3490079) (lf 9076870025646728658970) (lf 3490079) (lf 3490079)))) (node (node (node (lf 95118293049483) (lf 3514795) (lf 9003083055948826001446) (lf 95118293049483)) (node (lf 16174686377) (lf 1135019267223158860) (lf 16174686377) (lf 16174686377)) (node (lf 14027448521) (lf 9371873833230728282170) (lf 14027448521) (lf 14027448521)) (node (lf 66528305913909) (lf 137448349712396) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 117108525703317) (lf 783715955024183312) (lf 1071964470836281412) (lf 117108525703317)) (node (lf 16711622809) (lf 7895909108658213191704) (lf 16711622809) (lf 16711622809)) (node (lf 14430134471) (lf 9372081016405773746266) (lf 14430134471) (lf 14430134471)) (node (lf 9445854496202495295672) (lf 9076680867865308987406) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 85837127663781805736280076) (lf 783715955963707422) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1056831) (lf 8855355975473992138780) (lf 1056831) (lf 1056831)) (node (lf 6376054815) (lf 17248239642) (lf 6376054815) (lf 6376054815)) (node (lf 2105593) (lf 9076870022348193775636) (lf 2105593) (lf 2105593))) (node (node (lf 97318121824421) (lf 1116988376039227438) (lf 97318121824421) (lf 97318121824421)) (node (lf 14564270279) (lf 9298239969427482083368) (lf 14564270279) (lf 14564270279)) (node (lf 7449960523) (lf 1098987171535028294) (lf 7449960523) (lf 7449960523)) (node (lf 3195187) (lf 130852890460196) (lf 3195187) (lf 3195187)))) (node (node (node (lf 43433863553039) (lf 3375473) (lf 127556503011396) (lf 43433863553039)) (node (lf 93091568025198314593337364) (lf 981901280086278228) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 120410953392339) (lf 9150503904843137646664) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664461493) (lf 9002677718788222386190) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14362787998) (lf 1134996725959720976) (lf 9076870049835984470086) (lf 14362787998)) (node (lf 137451705688218) (lf 9150566928849641881624) (lf 137451705688218) (lf 137451705688218)) (node (lf 14564384969) (lf 17248124940) (lf 14564384969) (lf 14564384969)) (node (lf 140204578791643) (lf 9076870019049658892302) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 86441664369572614550798350) (lf 1134996726899245086) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1515681) (lf 8043537107742221467678) (lf 1515681) (lf 1515681)) (node (lf 2105553) (lf 11141390374) (lf 2105553) (lf 2105553)) (node (lf 3326221) (lf 108861986488346) (lf 3326221) (lf 3326221))) (node (node (lf 3020201997) (lf 1144013272338382900) (lf 3020201997) (lf 3020201997)) (node (lf 1486246157188972619) (lf 8855364991469339918380) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1639378441197944876) (lf 1157560358258262098) (lf 1639378441197944876) (lf 1639378441197944876)) (node (lf 3440961) (lf 945846087204814884) (lf 3440961) (lf 3440961)))) (node (node (node (lf 927828394321764490) (lf 3375481) (lf 16509747274) (lf 927828394321764490)) (node (lf 31339772796967) (lf 1135026963804553306) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400518164) (lf 8855401037858544992332) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1684415537855774774) (lf 8781388847497343172622) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1269787) (lf 927848735823216664) (lf 1269787) (lf 1269787)) (node (lf 12685058221) (lf 8855148809891132719132) (lf 12685058221) (lf 12685058221)) (node (lf 52232909905995) (lf 882794047180668942) (lf 52232909905995) (lf 52232909905995)) (node (lf 114852675792889672658288700) (lf 747678906970325012) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1368227) (lf 1116985077504344104) (lf 1368227) (lf 1368227)) (node (lf 125907840344261) (lf 8855274911780210950174) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241477) (lf 17248600134) (lf 15638241477) (lf 15638241477)) (node (lf 3490073) (lf 8560172040397571784730) (lf 3490073) (lf 3490073))) (node (node (lf 97318524477583) (lf 900822190994817082) (lf 97318524477583) (lf 97318524477583)) (node (lf 114362968211596) (lf 9371783754641110941742) (lf 114362968211596) (lf 114362968211596)) (node (lf 140203907735727) (lf 6051171644292049518604) (lf 140203907735727) (lf 140203907735727)) (node (lf 3490121) (lf 130853024677926) (lf 3490121) (lf 3490121)))))))
set_option maxRecDepth 524288 in
private def p42669 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x290439e8c91182a065c31e85850b023792130c1810e76290c39f8c8f0e7a32443a08c8b0e622ac463184d70b1a174c5ee818b031a30541c4863d05de0a9435388810e9a1f2c13080a724121cfc39e855b0cce19a4318849695631cec39e8c910e82322c91f873b00262b640088ab10e7e323c39e8c910c7a1cec91b8a4314820d9c1ad91bd014e02a45a1814f248b008400251bd8e7e1cec64784db054a1cf464882ef02e606040758261237a1de2921c4db01d5490639d874119161cf491e8c90a47f30540c5923d8ba62f7291dc8870d4d48e61409194a46f0d6c1b2873b0e82322c39e8c910ba607b45ee52358fd20dea919c8430ac948c626686a6a27f159489f83daa45f0ddc9068184a45b1e3444d8778a4571d44432522980760012913c36506b60014912818b003200ec0f6522586ca0d6c0f452238e821cfc2d680130b55356e3a0873f1bca356c910c1d30b6547f635383b11857221c337c8670ff919a633785690cd1309e053849c97971d543d949fd8e761d04615873d185e174461385d3179627ec4fe921b23f9487e2c1838ca43b023c3b2874f0ef603a290dc04300094866116843b011d485e2868dcaa42b05c407552139102226644d8898a42315943a18842a41f1d2c0c4520d8f52482e41987eea41316ac6f247818eaa1e0269ccd390d2a34ba903c13d240b1e343a6877901d5480e1bb87e98aca1fa4900c88d108547fe07680d6a3fb1cec3a08c2b0e7a30bc1b2835b0ba607b45e551fb804604b28fcc4bf23d947de0118004a3eb09740c451f38e76158a8f8c11902a12c3658682e905ca2c52586cb0d05e62cd28f7d1c90fbd47b61b683a2a3d7471c0a051e986a605a208bc1170009479e0108050a387155c8e1847ea3c7155c8f1871aa3cb155c8cd91e39fd620d2452c8a5114e225a8f0c17705f60c8c1b451d9a3b2145a87cc35d069a43e28efc581032d338e27284988c571d04225862a99c333846718368a3bb1d0431547dd8fba0d228edc6150be9475621f91d50ac5476623284670c6e146a8ebc36b071546fe8df8348a3ab0ed421051d386da00128e8c5c50af5473e010804ca39b18cc3454ae38e661cdc57151cb8eaa21028e4c74f1105471e2ab878d113620da23dc51f0a6611ea8e2c1770096054223dc4c908aa155c23d91c3906e208644d8820907b1d4c41e8556a3830d248cd91bf8fb63fae45388a49fc73fac2848fe2a37b226c3e551bb85962b323c1c8790f0546e61659046a36f15fc1c551b589a611fa8d9c5a90d7d46c6569863d15a146be319857aa35b062c8d5c2ff04e546a617f823706d1469e2c383fc9ac7357c6b18368a34b0c8c16b519186d6464268ecd1b1a3a0da28d1c74710311c7e399853d0e3d468639086908fa3229c3e8519f8b8615ea1fcc3d307f10e761b6839ca33b1ccc2a0871ea3371ccc38f51998e6a14c41a481410fba465e44d878ca32b1ce430c91938692219443387e0a3231224234518f9032463643c8890a31716142bd4825914e209240ec85f101f229c4074749903a19243a4887090a72234429518984de06628c3c8450ac91fde41987f68e8b002c3a285c30e76066c3a0836506a61824305820d083a35fa8c2c4bf01bd20162068804a30716ec89b5181874a0e9c1c48db6a2ff18bc332517d8b8645ee3a0873b0c1120162dd91308e8f21e440247458e7a1cec1ad83530e8a1d1c16b86eaa2f31fa444687bc8f5711cc616474b8e961eaa3a3c7471add44b62b4912c8e871d0c3d18188a2ef11cc8bac45b22e70dec8b8d11f10291db6446876ca2df04c4086516d893e11728b5c24b22ca116a8afc833103921264248564985b159422d88499092206e42d881a8e8f457c8b5862f0c661d1c6c547c3876e16aa3a3cd9b22da066c1a98361052a365c27987470e7e1cf43e1881b049230b422d516d8506367a8b5c7450e7a1cec89647478e8e45a64249126a2cf11741269165903a20cc3e2516384b245860d88186a2bf1d1439e873b0c6e44b689686e6a2bb37c42058dc2a2b70a0c89bc565226e09328acc3ef2225455e205861518e930b631f8641185945561f79140a2a704c405c5151850609328a7c8490ac945360c4914b8f7a452644687a2a28b45148a3d1370ac944f639f873d06c20d6c333913d04e1451612c824a8eb322343ac5143891203328a0c5bb222544fe87e8804a27b1cfc39e848b0cc944ee12d91398aca092c89bc849226b216c3e1513387c2444a898c84707bd44be2b2840b109620241ef512d86b60d4c16b512b87ba44a68908376901320cc40451278b6e159288acd7707d2444e1ee8847a20a20123a2c73d0e7615bc88986e91b0a145c2da85710ace44544238745100a13cc6cb83dd07be0f841f48407081635dc6bf838d08be0e8a892c3e922470f741bd91219006447e44687e8a23b1cfc39d84bd0d15446e00f8091010144661be83fca22f130434551138dc636148898d3ea22b16d42b251138b6a365c2b288470e8a20148898cdf07de0f741ed9107081644046bf5113800e443467d511183be0fbc887c131006d44362b985712217007c0025109911e1fd2883c5091b1544163a29103908e1592880c5710ade12fc23550ff8baa175c65b50fd90f2211a87dc40b07bd43e60bf820ca1ef10dc11585910c3143d60d081d8a1e7157c2ad839b07a1) (ReplayFast.packedGroup 6 0x1cfc39e836506b619a413781e68f2718b43c6c57d0af5010e3288043162d1d8e3a6843b045a05cc39e873b0e62157c2928103027635143c9878d107e226c43487630c32022c2f0840f00ae108c6504b178e7a1cec5488a9300091d3e3288a8b004e48f4020874f17ca2c5c6c84bf38b0a46225f2c6510e821cfc2af857d0b560edc1fe4b178e7a1cec39f8cc70ca21d342af858d18e60ee41fe474f8e9a1cec58b8651014e18e43a6873f0e76157c0b7853105ea05043c785d30e9e0ff45f9882306e2124c8da8be4a47b474c3a6873d0e7648f2925c74d0e7a1cec0108005247b2a442e989a4a46f12fc06c521386c20d6c0be8271247933161b68cc4a40f160c939520582fa00128f7c1710556136c07392670d4d34e64508b9b907e1e4a5c2c62d0af52d561dc801a966f160c2bd4b05970a2d5459b810716092e165cd8b850206314a662c3b90711330e1b6857a997307b467a4c5986fa10123d0cd3f1b4a0b2c6b747558eaa1e8258bc5d3162d2e6e08281011735307e1dc80168e9b1d345454c1582de481a5f7c2f50a621bfc90986a297830fa46704ae18b0e0e2a545c55f06ca0d6c0f68c63080248da3a9c4db055603a23a6c73d0e761d04662873f1986009c3a98ae102e2136c155874d183e481439d874115122a2c60a8004973f05c429880a924b92ad669c8d348f5f1df43bdc8670f5d1d363a6873b0e822f043a98a8915160d841ad8015156a1dec1388585245206525acc17124952ad639d87410e9a2f041b0835b04ea1dee053873b0e8247bc5cf873f19861d4c57082ab09b605c4544873d198a2a2c398835b06a6039c002877b00421d3c16b87df18b20ba418983490452088c55a803b17dd1d3639d874123de2e7c65c873f19861d4c57082ab09b605c439e8cc50e620d8493a80a70e9a46b45f782f301ce035c3bd81a10e9e301c3ef831d04360d223a6d2750ca2029c39d873f0e82330c3a98ae10556136c0b88a890e7a331454580e7000a1de4020874d16b2031c298849324d549d665c836106b6070c13852738e7e1cf424392718c621992937c34901d21f7c923c8850ef548165ac85310152481492e51ef8e761d046a58a8b151200128f4c7df0691352e1b3801f248d32e63a0873b15122a2c00287410e760d9c1b28353003e008465c820d23d2301c5cf805b156a00f401d8cf598c6098265cc73d0e761d04662835b06a6007c0108cf50e8a0b6c28d8d1318b21b1c65c4cb1a3de0d22652c7410e76157c210860e93fb05c4075808f0eaf1dec44287648ea7009c3a0873b15121cf46628a8b0e7e330c2af8367000a1d4c00f8021182a029c8f48b59173e05bc298925d0f1e1d3c411875724e6352c4fe865101a60ff465883710926133423f8ca48eaf1cf439d8741198a1cfc661863b0c7a32940608c1e8ea7009c3a0873b15122a2c1b3835b06a6001400f8021182a47a45ac8b9f24de49cc4fe80d3196214fc938873d0e761d0466282f50a6205bc398835b06a604fc3c587930eae1d4c3cb88a102ba1bfc18986c105b63162939c73d0e761d0466282f50a6205bc398831924e604fc3c587930eae1d4c3cb88a102ba1bfc29c86c10a3632e2939c73b0e820d6c1a992708f9b229c3e64d4b8e761d041b391e9173e0d6c1a98d4b24e3040416b8c58a4df1cec3a0873d198a1cfc661836106b618e431e8275183d305639e873b0e823314020803f182a09828e3d1c7027d49b62af83fea4d7157c3c6925d004e1012934c2ab0d4603ac933c88924cb20fc3bf52639aee35fc1d38d90a4c31d0439d82090c15497e6de8dcf0816378a92ec2f50281496e15286a6a4b3494c41a52578ef6221441c47518ea21d9a92ac85f24a7229c3cb524181da2b92328c6510e7a1cfc334826f2481492e075922d02812f763df8877911e21da328c2610e821cf439d865115161744549465184c2318c328924b244919461308bdd18c6194491292518386487a927c73f0e7a1cec316868b0d1a199c24f827d049e493622c9165049148fe2af836706ca0e7c00b803900da0292637c73f0e7631ba5eecbdd04c20d9c1ad923f249a15dc3288c6301da035c0628005007e04440a8524da482492e39f873d04de49262c28666a48f00848f4523f8e7e1cec1b08353052a18b4637c4c30d152f765ee82610e7e1cf42af855b18de0f442be92470c5a199c137923ea48f15f4521848b0ab60d841a99209898a0a54645c0ed01b531be24582610e7e1cf42ad836106a6322c9208585243e199c0e981c30c5a0a542628c6f13fa48246f491811b8548263a0873f0e764822920c261247f4894631523d8e7e1cf42b685770ccd322e3a0873f06ca0d8413786630182006c645817f244f16ac0ec4c8ba44e318a1cac39506f12f761b58bdc98df1d0439e873b18e617446374c638e821cf439d8c631916331290fc17d0b0a065a906cdb707d2375a904d2090ba2330c33b8cb0a4131cfc39e873b198e19dc65951bd8e7e1cf43338c8f81861992645c5d517e9318e3a0873b0ba230562eb8bee97bb124c90f4bb395620dda5a1c3cb07112b661bd8ab1a41a061a521c7410e7e07342d647cb8eaa1daa130c261244a4902130c73b0e7a32443a08c8b247a1cfc39d8c8f0e82322c1308bb30b1e364439f87cb03221d0413085ac8f971cfc39d8c8f0e82322c1308bb30b1e)) (q (ReplayFast.packedGroup 6 0xee41e0801117ca2f0c2c78de48ed72a2c3a6843b045a05cc10a838f0e7a1cec39f8cc7004e023c3b587e710021fe4639858d09ae0eba3fcc21500861cf439d873f198e1d342ad83b9078212746538ab517ca37942c78bc300261fe25f2c73d0e761cfc66380430ab61274653836106b618fc13a8c22956b34d46918ab508e634ac441c63522391da63b587e71001085639e873b0e7e331c3a682150b1a163c6398bc3185e004c0088ae5156e05c415584db087648743a9c02715151946021873d0e760d841ad8d3504f6345c61182591a3d11ee021873d0e760d9c1b0835b014e054c13d8b5b0152308a10ac73d0e761cfc663888317ca220c6178753079610d439d873d0ca22adc0b98215107e1da4046808f08f621ac3f387b310ca219c443877f0e7e331c3988bf51786004c0e98ae509b603ac35380a718c511ee013874d0e7a1cec398855f0c3232fc23d8daa97eb009c39e873b0abe0d941ad81bd030210140f88c91005a2fd210ac73b0e7a194455b88830ea60f2c21a8c2f0e7e331c3a687310f6221a430c85e1042a066c0e68bc3055206ea328c73d0e762a4454983670abe0d940528c0b0ca248a45fa4c0b8e7a1cec5488a930aa300f4002454f815614ac5ac443580861cf439d873f198e1d341b3855f0ab60d942a8854f087610d455b8c91014a00440078049008e009c5e18ae517ea2d6c15482f116b202ac6054753910630bc3a6873d0e761cc42af8d051b7a32fc3a98619085e108465047539106010c6f28c2f0e7a1cec39f8cc706c20d6c432886b10ce1f9c3d9875315ca004c5e182a9037a06040768cb39a5e09ec12e8c228ea71df466a873d0e761cfc3a98cc6985f1d3439e873b045608b45e18011156d220e021873d0e761cfc663874d0e6231cc21b84d7185e2b940768cb31bca34146de8d2f11060ec43ff883f10d232fc30c90f7045a2f0c0068ab6997f1cf439d855f0bc210442128ca09107010c39e873b0ab60dc423c888299671cec39e8c2f15ca03b439f8cc718e6135c3a6843700861d04398836106b616cc0e681d3001a09ec55b8c23045a0a9410a85e10c3216ac432857f10ce318c91d42158abe0d941a98214985f1cf439d8a911526038400b8c2f0009318e021873d0e761cfc663855b06c20d6c13d849d184618fc6534c2f8abe0d941b380a50e7a1cec01e803b18c63242605c0a7110712746534215884a08544414ba1842a302a441c73d0e7632843a68c0b0bd61cf439d8ca10e82302c307805f1a111d8e434874f907e1da21c5c22d0876022a021c38b0b161d3c02186390e7a1cec39f8cc70e821cc41b3835b0ec632cc0a98b5b197e2b9415584db0d4e220c4428765185e05bc3a6873d0e760d941ad8ab7002a08b421d81d3174132fe1c5874f244532ce1c5874f0e7a1cec659922315c932ce013838b0b1618e439e873b0e7e331c3a6873102e20aac26d86a7110622143b28cb324322ada659c73f07161d8c3a78741185f00442d644a58e7e12925d0c08f005207c45fa47f98e761cf45728a9115260d9c2ad835b248a053c5ad80ab194e125c25f80051a9603623cbc62d0d151d8e39f838b0e9e12963a085aa87f314841fc438b86b6010c1b3838b02a6053c0108b1687171cec39e8b5b02de1cfc663874d07160aac26d84a50b1a163c6398bc300222a2c55b8027045a10ec90e46a1831609c2252c73d0e761cfc663838b09b60aac65f8b5a88f70fdc2028c908717129439e873b16b605bc02186390e7e331c3a687310abe156c572847b07a2003c0098a8b156e2f0c013822d0876163c154808f07161da425f883f19662224918447b8e761cf439f8cc708f61d321c5c73d0e76156c24b838b194d129639d873d16b605bc02186390e7e331c3a6873106e2481c3508c73086e163426b8d2f1bb61d8c1d8833b068a0a7c15482ab0ff21ffc3fd8c2f17862b94453883f110a00343cb88890eca2adc06980cf0d3e023c6598ba1026212940ae46a18e761cf45ad873d0e761cfc66386a117cb0aa41558bc300262b92350c3b9240e010c31c873d0e761cfc663874d0e621a8457284db19a6163c5e18011156e08b421d913d0d464624648837d194e02ac6958be51a4d46260b7802b243944f63a6843b045a1cf439d873f198e136c0b788831112221441f87650efe023c075802b015632441be8ca699a71cf439d873f198e1a8457284db197f05bc31c87310d4e222441f877f01d11a861dc920702de1d3c31c873d0e761cfc663874d0e62003c0098ab7178608b421d858f1bb636f45f28de90d4218b44418665110a0df43b28c910056023a5f2c73d0e76156c33884a7098a32ca3b1c4370b1a135c8fe474f8e7a1cec2c2874f244a2fd23a7c5830abe0ff4328c73d0e761d342ea8c90871734bc6d784751bb5010e2af86510086160c1fe404380861cf439d8a9117e60e2c318913c87172f9452180430e9e156c1b08353071618b4904438b97ca162c39e873b1526010c328838b24da492c01380a7152200148de8d4b007a2d6c28b8ba1156e1d8c65f4be58e7a1cec021838b0e9e1cfc663874d0abe156c1e8847b98e616346c8438b80861d3c053873d0e762a4c3a6873f0e62156c1b892070926329c332838b0c5e18b41e58515098a32fc659845519a6376c30b847a8087010c328855f17ca124c2024be58086) (q (ReplayFast.packedGroup 6 0x542314c7410c51189e3a086268c4b1d0431246238e82188a1c3c36b070d0e361b5838c88cf0dbc233446586de119268fc73921ed0e161b5838487430db41d0439f86da0e7a234c36f08d111ae1b7846a834b05fc0d2470b8e7a1c2a35fc73f0d7d069e0bf81a6835305fc0d441a382fe068a397c73b0e5d1af639f86bc8d771cfc35d46b98e7e1ae20cac17d0329065e0be8196832705f40c9419982fa06620b4c17502d11cb639d872c8e571cec39547298e761ca2393c73b0e4d1c2639e87088e0b1cf438247038e7a1c0a3b5c36b0ed5345e18291c48fbf06ec1a487df0f5b22143d647e58692155c8e587e48fb71f6c1a44cf586921f9c3f24ced82c601fa66ac01f01220142669c4f319550e8e1b6841d0745331e1ef8cbfa346117242cc56521fa216210bc1f71fed0846108834f042d21161f491408bef16f42fb47b7914e1eda3fac7f5111e21148934cb9893e2eda659c7a30309215e2b28845111e215c8ed4cad8b7e44c2655c16323f5329e2af855b07020f425d6c58f1759319e34a867c90572044433882a974f1d045d38c670b26163c6324c678e821cfc64c859118cd21ee42d887a9127216c4494ba78e821cfc5d34bbd994e367a5d4c73f17762ef42c68ba8994f362c2538d7e99431bcc0214c9f8b7e44ba648d14b04951e8e2b292010f45321664292171a8d321628585071a89312e3a0873d0e9a32dc3628c4c989313cc22e4bd38e7a1cec5e98bc518961b0c6244c7390f22162631c5bd0e1e318a572c5d104c12a4e28d87410e7a374c5498ae50ffd31a62e0850d07bd2f4e39e873b17a63112631c6d1112344144484c3f8a162eda5ddc7410e7e31a465a85931775300e64f8c030bd232625e3c7410e7e1cf45e34c3d86ca0d841ad83531873002c6b14c358da2463c22e4c2f82c6037a611cab50e821cec61e85e9187d302e2538bb7909211725d3cbb5176e16345d345f78e1e17da5fac88f10ad2f966fb8ddf240e36da5e9ccab0d8a32b2426c84d0ac92f1e6608bbf0b2631b25e2c6c90d8e010a5e1c3e91a812e865e385e717892d6e61a85d318712d0e1f0913e962f0e9c1bb4ae587de33b255bcbcf0d8a2fa255ac5ef0bd61d32549cd490a1a37d2432c1c31acd217602e805f16d1048e39e873b0dce048c37248438a1a20062e091128fff321464185d317a9197613087410e7a31d42f38bd30ba631da075c16f01560a9c075464d8c9a19742bd47fd847202922fac5bf0bea0f6c404885c81f303e406547f986121c223f7c4450ac5186639c86188f67113405247078cc21c1a3d7c73d0572195c35d415382ee054a3bfc23903d91dae2bf8b428ecf137c21f85628ea7168c2d280188ca305b421580670aa3155c92c8160875b13441b983ac81cf133c07344a582e600ac297814088f705bc1788029028110d612c825d1e390d9e318836f091611a210ac55724ae039a021c2150086007c58b42158abe08541ff836506b632e210ac215079608542bf84a4842b2c5c02180570e7a1cec39f8cc70e9a0d9c1ad801f004605445ad816f1b2216342c78c73178600446178013156e2b9421d82ab09b602343b388670efa03ac05580a908f6329c611837d031633d2021c2150ed60f043b58551042a010c39e873b0e7e331c3a6855b06c20d6c21a827b0f5e308c2c78bc30772004c328849d15ca02b465344358ed61cf439d873f198e1d343bf858f178608541dc873b0e7a004455b80a7185e10d439f8753198d1dfe053876b0e7a1cec920873d0e761cfc66384db042a0ee421a873d0e761cfc66382ab0aa2355466a83a5042a1d3439880eb185e0ee43bf8daf107e1ec443486190bc21fe4893819b1096210c0dd8833111a1fbc3d183770baa06123b5c551042a0e3c39e873b0e7e331c3a68c73086e163426b83af0ffa219c3be876b19aa1ebc05387b315ca0aac07547b38e761cf42a8874d0e7e331c639858d0ed603b43d7c0431bca355439e873b06c20d6c659476b8e9a1cf439d8c73086e1cfc66384d7042a0e3c2c683af0ffe20fc444855100861d04398836106b616ac2bf876b04f6318c92d8c228ed71cfc3a082150b5615fc39e873b15260e840218a910ab612fc24a80ed018e48fc00245518ed6029c0c0873d0e761cfc663874d0aa230bc3d98011001e2f0c572858f05522a2c0b884db0f5e03aa3d9c551042a0ee421a8c2f0ed6029c39e873b0e7e331c3a68ab70f66163c5e1875380262b9415584db0ea627f23d9c73b0e7a2adc0b98551042a0ee421a8c2f0ed6029c0c0873f198e1d3439888010bc21864432886b10ce1f9c3be87b315162f0c0098ae50556490a545c2a90379200610a855107821dac3fc81c301da00523fccde31a0a1cf439d836506a620046b24551842a0e3c39e873b0e7e331c3a6873106ca0d4c63984370b1a135c1d787ff107e21a43fc8d050aa22adc00c822d038618646b285e1100307dc5d045518ff21cf439d8c7315222a4c1b3855f06ca029454588010aa12a2e10a873d0e762a4c54583a08aa31d3439e873b0e7e331c2c680430ab636bc24a8551194d2a2e25f82148aa31cf439d8a9115260dcc2a88c908ff31d0439f92208ed7060410a80430e7a1cec39f8cc715222a4c3a683670abe0d943b58ab7014a1fe4639858d1ab62f94400c5870aa20e223fcc0430e7a1cec39f8cc70e9a) (ReplayFast.packedGroup 6 0x4d7e1b2836106b60d4c61c8d7e97431d0439d8ba09b771b0c8984c098d2a370a602cab50e821cfc39d8c050bce30225f1cdcf1b760e9c6d64bc99b8e36e41d38dec97432f8c5d08bc8a6bb0d941b0835b06a633ac67283a719c12f8e55a87410e762f7c2f48be2a6b720444564865801621929acc3a724054d5e0488018a6ab181c397535385661af29a8c233248a02921a2c173107220dc3a89247011a0d1490a534f829a054418080caa69b0bec0a8534b860a07b25c6cb8d02022d029a4c33102d1340630a92cb0bb933fe67f8d010ac54d1e31b851308d14d1634a8596a6870cac9a0c2b105294cfe20583daa67b0e941d0533b8ebe202a99cc6ff11321f7295cc27d25714cde30a85950ce617c296dc3e925b54cd623684f308d14cce13e81a6a6630c9c16b532f893e11b4233532d8a264b12978c51325e1405e0049016a6570bdc16b52d3a5a64a12994d1dd06ae1c2a993c36f24894c961b791f6a64705a406b532185fe08bc1b4531fa5d21b9a40ec415103a186298ec62f26371984376531983a616040ca531788e6192298ac2830491191634a8644a627111c8ee5311898a0362987c4731e094c3611d8626a61703b40655309881a0f6a983c441073d4c160e281a4a60746fc38e51c58a12440c2b2874722be4712980cddf10dd4bfe131819684cb099490f52fd9006447c6de52fb88da13cc22d52f988921ff297bc58103a60f042d752f588b20e9424f83a0a5e71a4c33252f1897e4b128bcd17904954bbe31b84670962158a976c41725354bae373832f0e5d4ba6181870aa5cf0acc35d52e3a5c6013a8f7ccc507720f848f752e587720e7c20383db07c20e1a971c30503d14b86161915aa5bf0fa496ed1030aca1d1c90592db87ba13cc234846d06f54b6624391d6a5af0ee496ac4bf07414b4e20391f8a5a30fa496152cf81524852966c5af0b560af435d52cb90a648ca964c58307114b1e2438466a58b18dc23552c38aca482c8d9d285080e46ca960c09300994afe133866aa57b170c3c652bb828e049295cc24f04914ade205913ea56b111c31352b38882189a958c23700a14abe1ef91a3a346116a956c209255707340d252a98b862cda953c6150b31072610081c903494a9618486eca54711dc22c478d8c5e1e328dbc509236d4a861e58d26a53f1d7c3f8529d8466083a94dc3b3073d1bae1db839e8dd31bac2b786e89fb3002c7ec529987c21daa94bc40b07314a561e0839ea5271e7c1a452918f3e1f52947c3c107414a364088838a5170edc1d0528988da49a2943c3e108da0e32942c3e9227d4a0e27086baa5030dac2bf857aa24344841ed527f84b2092293ec2950562036293dc3b9074149e60058f8aa4ef03b400d527587720e7a939c27d0356069a936c6950c8d49ae9119240a4d3356c2b2525d8386069a92dc16300f949662368458a4af070c0ca524ba4561862921c3e90a12444a911c2d32445490631785c30dde1bb4391870106d148fe13281c1243d48f6203913ea477096c124523187de44fa911c2d506d1488627780caa43b0c240a952199102226437f5217840206fc0d252098c8e21043de52018386064a8fec1c3034947c622091eaa3df35941cf51eb847e47728efc3e908ea0dea8e5c1ab0309471643783df1bbf127c6ef51bd8a120e7c1d08407093e46de1ef91a310dd46d610481a4a3670e7c1d28376a35b10741cf51a9860e1c2a8ccc47704b649328c7c407073d462e23a8beea31309648a6d14d049144a689483daa2e700848a5c36b00092cde1b5862f166d44f62e1912f86da229a893c47308b1194618e8650a23b03b40635105907a22ba87ec3a5073d43de37886130bb13c762c3838c9bbf101c8f64dbd87d20dea6b3c17d2489359620383da9ab7457c22c4d4b909221ba6a4c39907b60e941f083889a8f468c1ee4befa2e61162453c17d0c5e462a44dc021028604aa447c36d248922361f783da910b1f1c40548798a120f7a437c50908b921b60b791ea90cf1cd45f7485b8e6e49a242ac16f2331153e26a854e81d71354075483f8e6e47ba1d6c4330759039e0b880e6906705bc92e47e7856a46a23ecc73f23651a9e39b86a68d4b1cdc352469f8e6e1a7a09fc16f027d04f60b7813c827305bc09c413b82de04ea0a0c16f02811c6e399871a8e3b1ccc38e47198e661c62044c17301111a8e39b86a2811f05cc047408b82e6022a072c17101c9038e0b880e281d305c407446ff8e6a1bfa3ebc7e70fad1e563f387948f3f20fc3cf47c78fb21f1a3c4c7d90f111dd63ec87748ebf1f643af478790661e1a3b9c8330ee51d76419875c9023219c40847b990ce1ee2414c8851051208e44288228ff722143fd47cf910a1f3a417c89b105d1f4e44d87d2905b229c416485190b621ba3c2c85b0f091dc642d8770909f21e442a475b90f21d6a425c88f10a12106446886c907722344274565909615922abc8410aad20e641d8556906f20e42ab4835906e155a3f1c8350aad0d263f183488fc31f841a44d4186d6442a0aec16d02b9057e0b6815e82b705b40ad408d82e602320b0c16d02c11c1e39e87068ff31cf43fc47fd82f61ff23d9c17b0f6534d60be91de871705cc1c54d2b82ee47c2693c36b236d348e15a91ac829f05dc0a7438986d60e22052c17b014905360bb814c829705dc0a5415182ee)))) (q (q (ReplayFast.packedGroup 6 0x15bc3199116969b3504684456f8752162c2c685930f2e11841d2855f1bb22f246e386a106d6475c236838907c210042b786350af600248868d128adf371c6f0914f227e206c1c88458875316343a68461074a162c1d48bc91bfa1a848eb86950ce611b48a78df91036481c22c8de08753115c279858d0e9a1d0439e873b0dd20b0c5a6856f0aea18bc3508b57173a375c1d491810c120f8491e4b9d8d2a19d489b8da896af30246e04b4d8e7a115c279873b0dca35fc2c6874d0ae2170c1d486730d2a157c20f858b0e82156c9318d851b2e366c2059207098a325256ec3a507122f8a1d4c55f083e16343a684570a6e135c23087410e7a1cc466c8dd71b8637c48ae83a92302326c1f085230bea20f418f88af0e352a1e0e1801a8e231cf439d835b0e211e5e3a0836506c205f40bf81d912f91c4628b91a50dd1115e2c683a50d42115c91988530e22176222bc6a1074a115c388c3e107121c42389cdd907d236e2388cd850df30fa46bb46a18b76361222bd11308c237642c683a50abe1a841fe91d708da115c6ea9207229e4e646e5445788da1cfc39d86390d2a18f46eb86330d16127c37c8dcb1092115a37cc74106c20d6c22f848904ea306a350c4611bb216341d2858b0e821cfc39e8c83229e0e2440d8be31b5a0e8424f86a11b9618dc441845f0cca4e546eb46a18e7e1cf422b938708da45fc6ea4461874a1d0439f873d0abe1b0461b874d0b722a1c36186f30d421be438883fd19061454230911324e23752230c7410abe0ff4919911f190614543a6873f0e7611b4230924f0d1631fc339837b1b6d1c468eb87130e22453c40d846d06e2481c3cb849f08ae444c6e547978e9a1d0439f873b195219cc3cb845b17c91c4e3608515240e1c468898dd48df31d0439f855f196a2a0c643851b080245cc1fe46a1950e30dc3a686c50d821d0439f86a119763152350ca87186e1d3436186c106b60d4c35080ff0a360b6c62546a1874a30dc1f08a8707121bcc2dc874d0e7e1cf435085410e22483438983e90df2316c6ea47138e9a36ec6d646f98b160e941f08a870bae0e2438985b907d20fdc5f18ce924220db401092051aa51a861d283e1150e0e243898add09ae10cc37b8731106a1a848cb86f895bb333c1f48cd08e272f0c6a246f98d820e9461b874d150e1b0c37b86f90e261454379858b0e7e1cf456e83e917c637543188665249e0e8256ec5150e9a1d0439f873d0e7636b46da83ef0c62199409f924f0d162d34339920c8e270f843a08b4f071204fc1fb83ef1b591a8654386f709ae1cc421987e324a620f42c985d707c21bcc61b874d0d861b1436083a50e821a8456e851518960e24089920d172a1c4c0ae4add950e30dc3a686c30e822b74089811b172a0c840ae4add87c22a1c3798c370e9a1b0c36286c1074a1d0439f873d18960e249068673188e118c927866518860dcc6da46a1911222bc3a686c10e8219c4351833b05560a948cd85e10d42145408d836f0c6a28448e846a18e820d841ad8ba917ce2b7460d80bd0d412a1e2dc8c370e9a1b043a0873f0e7a1cc466084d7150e145465b8bc50a6e32149198c5701fe214c2ec85db086614846528b57022630a45ce4ca582de0bc401791c6985305b41908ab382ba1d542ab4a878e7a1cfc3a08c3719822a1c1d28a850b72162c65e8ab30af618c491988530bb20f841c4920d0d2a37541f48db4956715bc39e8741186e2a1c542857b0b160e945e38cbd0d82157c1b2835b06a617146148c5705b64e8499381ed08022fb45598c8898531cf43a08c37150e2a142bd86c10b8a162c1d28cbd0b722f149198cb710a6146c2ec85db25aa0e945e38ab38e821cf45429327264a1cf439f874119821d342af836506a63294052820d156606840168c290cea33c265ec73d0e822a1c54285b90d820e9439f873b0abe156c44186350d1615ec65d8c57178a48cc65b8853249e17648eb8ca306e62f8c6d583ef100a4d748868cfe99770d6c1a982d898b7093c3168666986f32ec2c686f30ba2316c36286c31b361b041ad835305b21b0439f855f186e32f41fe92070a29316e360855f06b60d4c13083fd1b36481c16c851518b54e9e91e839e997736142c686c1074a1cfc39e855f274e175464683fd23ae4ea428a8cbb0a0e362a9d4c46d0abe1cf439f8c8d07fa170490392331082190c6cd53a78b824e9c965d2cb0bbd4e9e1f083e9071235da9d2c84124654e8e0c581e8a7430e9496a539f8ea21e729cec1d900314e6e12e8186a733206c22d524f88be14526b7c73f0e7a18b4332846d1b16493c6b753978fd20dd29cac6951ba932f639f873d19761b14627485990b217da62dc73f0e7632f45e28c5aa727170489f5391801635fa9b6d36d1b2d4e3e25f846aa71b06ac0ed81849ab7356c2f1538b88e649a29c4c55b08be12529c3c47308ad4e162df938387d644fa9c0c97d130617a44b2537f9386179c4de537da4a605829bdc89910694de63f48378980b20248f74c03980a1d0439f873b18054dde283845ca6eb141c5db5147a28e09225fdcddb08e637925fbcbfb17ed4dce26191ec97f71d0439d8bfb17fd4dc626183a0a6df00441cf536d9b4a1c3c6cf4bfb8bce2fea9b5c5bf227d4da66f6870f1bd1178e2f18564a6cf096456c5365a4ca03a29b1d1871096166a9b0c0d50105) (q (ReplayFast.packedGroup 6 0x1cfc39e92332422447c127866908da43f41bc4ba79b2e2e9c556caad1b092e9e204835b06ca07a42af841f1b2e1d0439e8ba717c2326c30a85d5182231da5d3c40906b60d940f4855f083e365c5ef85d70cba0ff41bf857f174e36425efc40906b60d940f4855f083e365c3a08bdf0c2a174432e8c1187fa15fc6c84c09a26a0922204cd850abe469c2c085850b0e365c2b485670e821cfc39e873b081237946d783e904c2178c5fd8de90e1e37b43728c0f1912321c6048673271231fa607c73b0e7a15a42b386e509e616dc2f38847908e0f622f1c55f234e09842c085b70e82107c92f83db18ea20242f14bfb8ad21cec39f868b093e157c8d382610b0e16046d785850e82156c44184951bb62fec6ad8c7a881310245d8c3e90b0e35da204c6150e9a157c8d385810b0a161c2db85690e821cfc39d87310ab62ec46438baf0552164c62e83d1181e335c6088c7b09a614a460b8df70d461a2c44490f318ea1504204883c982f0aa438787171a020bcc1119338982336d42369396981f1d0439f8c870ab61a54604863b092a48cc441911f06ea36da604c7410e7e321c31d8c7a97631d0439f873d19122ec42c78c8c980b00840a1805297a32b745e84c038b7615925fbc59103092f962b48c6e97c7093c5edc14301992f4e2b4873b0e7e32e43454bc98e9a17440214bc38e1e30d25dccd9726da2ee43a68bbd8afa18546c84bb99b4a4db46508d9a8d37308c5fb4383955a178434d855f083e18542c585b70c721d0439f873d06ca0d6c64d8c990c7618f46499103182e329c6398ba723b6063c0f981e90b122e841c185d718e92ed61f08bab8b7644fa5cec55f06ca0d6c0f6840119be0fbc32e8d969687103c6cb48658dfa1f92230c69b1afe1184432800919f5219639d87410c1e082461e446190ca11846c285bb0abe101c2108b43003e0dac1b2835b0122014490281e890cb1a6c5ce8d850abe100443284070b762ea65a6913e90cb1d0439d86090b8621945a6c3ef19bd21966bf88650de63692432c36506b607b439e836106a62f6c5e2925718711a6e5ce8d850752157c20f869b08021a766bf836506b607b46cb840b07da197234dc55f083e2e742308d8507522ea46bf836506a60fb434d840d1a12446c107817f16991a6e39f873d06ca0d6c34d85d50ba22f8464e81e90b1e21945dc469b8b761d0439f873d0e76326464d86950de637c46fa9103230e18cc3a391090d16127c6a443ed87da0f942dd87410e7e1cf4398836506b61854205874d1932326c34e869b0bae18f437e8bdf182e440c8c381e9031631cc8848bb523b64a5c10e831f0a7a33343f24ba98e822ea46bf91571b2d2ea66bf87410e7e1cf46cb86150816326464d8c650c760df46494ba58b764ada5cecb9d1b3511861d4855f07fa156c2c583d1173a36146cd86f90e821cfc39e836506b631746308c5f15ba18f42c78bd108c2303a5cecd850752162c3a0873f0e7a157c2ad836506b616ec5ce8bab07fa35dc1e883e918ba317c5e8858f03d22e940c586670c622ea25d5c73f0e7a481c6c58ba91ade19945de9288973b162c39f873d0abe156c5ce83d1240e2ea4332837d1ade13145de8bab0ba617546404bab8e821cfc39e873b0d162ef465785d718fd2ea62ad835b06a618b431784c5177a369428a82d917a52e766c285bb0752157c5ce91d7240e124c909838908022ea40d58bab0b322eb6425918697572e741b585d3248a362c39e85171a7e14246354ba983b61cfc39e81951752174c5d68c70975335443a0836106b62eac0c1827118212e762af83fd1aee0fa456ec7410e7a31742e98c608f2f129c9344461a7462e921d4c7410e76157c3cb84610752170c304842124c24d7a1d4c79706ca0d4c1d4855f083e365c601820f042605fc2c58b9d17c62b746a08400973b2ab43a0873f0c2a3262556c40b1afd11862308da48f2f0e942308797155a37642dd93a6955b0f841c487128f2f1e5c2e1917b080e36142dd9103250a1d1c8f78d768f2f2ab46c28797074a0e7c2038565250a30146d84aad87520e943cb86a11752367a3cbc5bb0b6e374a350c36506c20d6c1a98615231e440c8c38c73109621dc1d091db0b2e127c0f981ab0cfa06940ce8d6288af0db42e184570adf05fc2bd44578e821cec2e18aad0c110ea62b783a90b1a115c2c98461074a1a845ce84f30e7a1cec3cb86e8975318cc63747978b160d6c1a982d70f2e0db42af839f155a47dc2114b9d9bb20e7c203913f07c233143894aad8e821cec1b28353083a170c106860a8adf15bc1d2858b0b1a164c3cb83a906da0e7c23087410e76157c5568017173a0244211860b0b8636925cec3650abe02940368004955b15bc1d2858b0b1a164c3cb83a906da0e7c22b84f308c2157c00b807326a22f0a2b7c3a507520e842b78b9d034e00341ad836503d20ea41b6845709e6162c2c685930f2e135c230855f178603fc5d48117239e10045568bc59aa2077c66f4aad8e9a14dc3a0873d0e622fb45568b1317ae148c0b9843905ea00ac8e34ba98e7a1cec5d44bc386b61cf439d835305ae2ea63748da4973b0e941d480d307412d5e12c91468e230d6c00f802302a115be54381c301a6069a1d4c56f0e760ea4319873f0d1a162c2c685930f2e0e942af8b570e22498c8b9840107112d5e39f873b0752) (ReplayFast.packedGroup 6 0xfa45e48d770b0e160c0f48d9b07da369437980430a360b6c69f850d196e175455b404386b60d942c381e90b06159c3a0873b0086182c304856d0abe156c8f3802100e6014c210814307724c9c24c838687db15a42b3873d0e761b9437383830042046c029412399be0fbc2b3873b0e82010c30484070ad2048c39e86e50b762b921c1c73b0e7a159c89642618e821cf43ff4123969a048c6d241dd90a6200a091c73b0ace1d040218609080e4e4a02ac36506c20d6c1a983ef1781010e1c180430abe070c1b2836106b60d4c02a84230b42048c3a28d62824715b42b591f680ab01541c1804304c2070c1b28353041e00440c681dd0ad2159c39e873b06b6048c040802305ae1b9c54987a10d35048e2b6856b07da00142d085690ace048a2d0cbb90ab6157c13080430b420e0c2c38be507a10fb602a856d0ad6009400240558706010c2ad82610b42157c2c3801300220f440c7818d0b0a07741ad8cd500aa479c211814f019647e424a438384c2010c2d081dd0abe156c1b2836106b6004400981e90cde0f44653858307062f1402a91e7029e09cc065438384c20d6c1b281e903ba0fb466a83831b2d0fb62ad855f04c2010c2d0866f07a2160c20f835b06ca07a41b081d903ba0e942b4873f0e761a745d081a10d1a1a742af841f06b60d940f487410e7e19741f68dcf1baa375c30a869517d50fb61f78ceb19de0fb4672469d8abe107c6e98de30d3a37ba337cd8504c21cec39e85690ace19bc37284f30772365c2db91148cdf15a46378bb88cc7077c659426184c236121c1c55f06ca0d4c2118213174109866cb83830b020d6c1b281e90abe15fc1fe866307d219741cf83e90b020d6c1b281e90abe15fc1fe85bb04c2157c2118581178a007c204465d8abe107c556865c8cc70e0c2bf8d768bc71da41d744098ada15ac00243aba292061a130c2610e822f5c2f3913e87070e0c2c285830812355c1d58db08813178c30a84088bc70e0c2c285831aaa0eac6d74409870616142af858307fa489437c840887570e0c39f873d075619a412785bb008606ac3d181868757365c1c185830b0a489423683e90abe0ff41d5840986ca1d042af835317ae2f1466a84230426197455a8c008757157c1c1858307fa0fa413085bb0bce44846de43838086157c1c18587234e063c1d58de31bca36bc1f485e304c210245fd8bae8757010c1c1818f0abe469c0c685870756198c6d883e9081219bc2c68bd08cdf1cfc39e8c8d0ba62f62331c3ab00860e0c0c7855f234e18545d884098e821cfc39e8c89190e18f460943ab8abe0e0c8d385870b761d0439e8def1b6a18541f4874d1a02322456e9263073e2f4c2038c16870735446cb8043035616ec91991490756366c9cd8bc50b12102433183831a5d198e2b6855f073e350421144098b76159440485890ada15ac9228d9b1b2234fc1c192e5237a12246c543ab8b7648cc8a491cb00850dfe284845a80871d0439f8d97008618541bf85b31b210dfe0218d970c2a2e9c1e08d9083bb157c1bf83fc8087198c0ee8ba7071e15a43a0873f0e7a1cec2af8cc119362efc21182a900ae010c338868b073616cc6368bc709ae373c35288870cde0eac3508c88875710cc1f483aa8087157c39e87410cc6077464d84230e7e33040218ba708121c4c2c1857d07fa32249068673195e361487983e9178e36ba389c0570e821cf41b2835b0d42322438b8713004e0fbc0f88d5303be2fb238bc73d0e7e1d0466080430b1248342d98673073632ba389c3b90afe15b45e387168d4315b42af840107fa0dfc013857f178e1cc2331cba708121d0439f86a10e26198c2c44baf981e4da2389cd97177a1c4c6c281dd17c2365a389c74d0afa36142af86a107fa07745d38d970b6e1d0439f8baf26d21c4c2db870f0d8648344234baf8e9a15f42af83fd0e82220c28a8baf1b5e37b41f486c319052ebe44185150ad21cec39f868b0e9a157c1fe85b70e822eec36187139b721c4c5d74bbb8e82325c1cd8bba8d432e9c6cb85b70afe160c5ef8dcf1baa1bcc6ec8c111bae1a541dc86a098231cec39e85670ad21b9c16186e509e61cfc345868d1106127c13e8dcb22ce369a5efcbdf0e9a160c0ee8ba71b2e30445e98c1797c237e25e9c5b70e1e1b0c6fb888317a63772608cd9703ba1bcc6d28be18e761cf42b485670dca13cc6564bdf8b0615fc0ee8d970b6e15a42b3873d0e7618542e88dcf1bca1bcc6f686e515cb13cc42341dd83ba101c93a8ba68e63341438bcd4119d5077638b855f1b2e0774207856d0ad6156c1b2836106b60d4c1f483ef19fe442c67047179b2e101c5d385b7073e0e943f483771aed198e1e085b287e3472441b41dd9b2e101c5d384090e821cf46688d5315ca010c2f38541177e0e7c1d283b91b5a07741e08dce83bb1d0439e855f07fa32241f883f50e7e330415485b70b1606d42c481dd08da198c1bc8c1d0fd6060c42785da83bb18e439e873f0e8233040218731194619a4269824f107a155c44486a30e2e48440ee8cf495cb101c5d392751b2e157c1fe8bdf0bce2b925efc4091aa636b46cb85b70e821cfc5ef8dd50b1216cc1d292030bae2134919874b223e0624320837897bf365c6d6855f07fa101c2db87410e7e15f46e78bdf0bae2ebe5d78c870b26480a5efcdad0812354c5d38d970b6e))) (q (ReplayFast.packedGroup 6 0x3c5794ce98f06042a672c11502a1338639592bd0e5d337e025815299b30ae432d86be99af123416f4cd185262efa667c3a1087e47b2666d1f504ba15942e6c5cd0c91331617f82708c1f1ff4221844f0c1d3306183822f03cd32f622086289977161c244838c997302e4082824a996f11b40664cb583d6263a659c47324d932be2408d26995b11d422d4ca98b6e48ca570c36b15c1329e3b887a699470c4c168929102bd32861db857f0b5d32760ef818485b70d7c0ba835102f2035c16d80d899371c843044c998b6e340264bc49f01b12f0e2de8bc2992b06ac2d84c9384ae44e2646c257049532260ba8179246d321e3548666990b1bcc9654c83827a0574929878a9903485492391e898ff0bd437f4bfb88862fea63dc2b5055a069a63bc50b08b907be011816302a604920f5c1eb06ae07ba63ac35d06aa0ab40f6819298e3006c00a84df18df113416f4c6d8b7e4cfa635c003047a08c40404c65845a10ec30c4c6186da17f4220841e98bf15d42b586650cd60c0c15a82dc98bb0cc42ff872e8eaf0aac26d80e90eae023262dc36f06da10842ac84c498af0dbc1b68c5589be1312625c05b063a05821f3c36d087e10821f1c3e307ce20da623c36b07f9310e15586a2987b142c22d4c3989ca13741d04c3783c6079416e4c3588e630ce22c917106f130a619786890e5d1c1e181870697c30db45f04c23978a18a460ec44f0031306e14781a8981f070c92b91fd242e065c1038c0f0085305e22086229827070c2c09305032e495c0d3832b055a010a608c587032d303e5ff8a87802a1ecc5434bfd97fa303c20784112145303e854840d2149300619a816897ff0ac40d34bfd9d5e3aa42058eaa97f708cc03980a497e30e4422e4bed86664d525f5c6e90dde18bc3854be9865e1caa5f3c61117cb08d48ee4be18abe2d8c5704bdf8c2a17725ecc3eb06ed2f5e379864897ab141c9574bd3a6f61bfa5e8c50708b52f360e881949793116c130926c978f07440cb47898f12202a5e2c44b0c512f060e18bbc977f08240d44bbd832a0bfc0cb4bbb85ee06625dcc43d08452ed6180805297630aec06b4baf874e0de25d4c44f0482189a5d3c4df0ac50f7e20783de974308dc17c82dc973b11e41bc4b8d8eea207a5c5c39b08412e260bd8179038600525b2c44b0c452d8e26e82de96c31c843454b5b8c1618448f881a4969b0fa41ed4b43803e024466a804f167f0c140a74b138d0a4b9a587c4e10d792ac62a685530aaa1b1418a93389527130431a84668fb30af43ec47ef861e0a643ee47e7854a18f435147a1865e1a24395478d860e1c223b3c4df09da036a2fdc5fb0c4d1d368ee86270e8b1c242e187418f1a1c2a39fc14901891cf63b5849c8e7713bc35f464f8c9e0c0c2bd87178b861c22389c56d0b59010e02193208e23010c93546e38086490234dc04325dd19f602192228ac7010c3f7455f80861d9a22bc04323a90ea602187e686d3010c8f042df8086158a16ec04306d109e616e834b05bd09de13c835504ed0d96253839886c3048c5cc435b82062cd21a9cbfd17fe1b0c5fc4261a2be21c202acab106f1010e02183a91b49010e6c2836506b6115c021817d00021c5c0f4871300a62f145a6898e8087115c1b0836d1b0a010c002855f003e0154021836106da00142af802306a615ec1b2835b003e07b4388845704c247e488080770dc61d0469f426186c20db4002855f00460d941ad801f03da115c6c2851704c10d4e39e873b06b60d4c3a2455f86c236142dd855f22fa1d34203888f1751157e2af8361111e1e822afc3610abe108c8fc83530e7a1cec1ad873e84c309848838d3e88af157c200845715261a6c33e801f0e2e1c4c574c09100992ab64c0897d0ba6258a549caad19f5115e2af83fd08020d84021917d08ae15dc5494aad9b0a2ab46cb4ae588ee30b256ec5450642478a55ac3210e392ab62078bb495270d841b6855f1a8249143a684229487096c8a3488384fa127c8cc47ff967a2e240808c328f47144c09347a18abe108c67d8d8516862e723a0c7410e7a1e845ad87410e7a2e342e98b8b02022cfa3d0cbcd161e04045b1476995d22d940828b608e9b0d84021873d0e760d6c1a984570e8b18dc39fc2d70a2e1ba2398c45f0a2d1c5e39e873b0ae615dc37247138e7a1cec1ad83530ae615dc373811b05ad1be62b985770dca048437346a18122005a34ec5d116251a6e2af84011a820ff233ec55f07fa35040be92248cdf212c43b859b24e619f2130c7410e7a09845ea8be90ba22f9a130c1db0e821cf487f826087531cfc3a08043075216ac1e083608cbb0aac26d86a50b431864230d22b110d01566628054875316842308d9100860ea46c285c10e7e1cf46cd92070c6219946bb846d0c8b0fa49cb45a186c211844418d9100860ea46c285c10de6367c34a9187229e212c428859b0c8a06ac12781970e7e1cf41b2835b03d235440c18bf088c336142e08d8b0a0e0d846c28043185a11b423083e107d20e346bb4461a2061d1c8a7881b08c20f622adc12f0eda02e2230c40722da47b21f6c3e922550d869c8804308c236441f6835306c20d6c1b28d6287db010c5214383804633b216dc4c30529048e628810116a5010e6c2812300860084204404380860e0c69f88431b49010e09187410e7a0d941ad835307c2) (q (ReplayFast.packedGroup 6 0x229c409805b00ba2c749aa8b44902717840ba817715fa24c40b58d0903f22c944098b1c914f05dc0bd8aa502ea2bf40ab808c90270d7c1b181a1114e07623ffc17706c615841a28b5307e22d4415584db0dea47745a783590e121c2c31786ef0b861bee6ca86151b1d1bd60bb8b510e6e0d64384870b0c7205d457e831302f62a94498892f02d615841b1858b257a15f4353862711162d3c1168cf505ca0b8c5888b21274616b22e3c3510da61e4c670434582ea05dc57e831302f62a941f885610de20ba41a28b510556136c37a86e90b8e162c37d8225043e08b45888b1d169e17fc98646fb8de21ba426d82ab0e6a05dc0bd8aa502ea2bf40b5835119ea1f6c445881310d61edc35286710e5e17846229195169e17f42ff8b45163a150c02e8415001607ea2e3c6f10556136c37a86e90e6a05dc0bd8aa502d615841b1835123ba2d3c116843b19ea0d24445874f24ca171c35291950ce2178439745c782ee0d8c2b091dd169e163459c88a302f62a9421d84db05561cd40ba8afd050e05ac2e885c70ffe1bec37f85570c7618f40ab884d071648543ba91528df705dc2b0852922322d1a37ac73502ee05ec552817515fa0a1c0b5856106c60d4437a872b160a151437d858b23ba2d3c116861526051bee0ba817715fa151439a817b154a05ac5998b4f045a10ec67a87e511161bec3534b3382ea05dc57e85450e6a05ec552816b0ac20d8c31385e10e3a22ac45788b1239233d4353821f0df62c7441e860108622d1237ac73502ee05ec552828702ea05ac2b086710dea162c352887f11163fac67a8225043e08b45888b1d169e4c342ff85e10e322c1237ac671050e1cd40bb817b154a05ac2b0836323ba37ac5a7822d0b1e174c67a8b091622222c35187e70c72348c590434585d21cd4378817502ee2bf4189817b154a0fc4143855d06be05ac2b08363068a1ba4582850523ba1af435f8deb169e19c431c8615045a1c6445488b1113233d437f82a30a522c8432d8b468a0b05ec0bc85050b520052282c17b02f2005a27ecd450b4600721a2c6f10aba0d7c1a883450e5e1cac35d85c30c5e1bb21a2c17502f213f2143c17506a205e436083450e560a1c27ec6830d0203721a9c837058f20a42554287868a0d64360870902ea05dc14382c7020e04143638b02858f1b041a8872b0ce21cb40bd817716320b1c27e835302062a8c21d8431166217f459444fd867e136c15583590d821c241ad87350a0a13f40bd816b02ee15841b18361107a162c44491dd0d461bd43f286f702062a8c1168b308def05ec0ba8aa7045a2dfa163c3590d821c241ad833f06a21cb439586710dee0b1a58cc17502ee2e040818b3286b705d40bb835a8def05ec0bb835302060c745518b1b087617fc598435382f605d4553843b08622dfc2fe8b76867f05d40bb81791576040c56642c786760cfc28284fd02d6136c41e888906a50a1e3608351068a1cac33883590e1205ec0ba816b0ac20d8c0bc828723ba2d2c1638b7d155e314456b8c4f189a1cd417a82ab09b608b437b87cb0f0233d40aa82c9871604c490a42c782f605d40b582c705920fc40808b9717322aac58c8b94969705ec0b5817702f22cbc5a98b51154a2b045a782c705922c6639a82ab09b608b467a86f791160d4e37986a2850f1b041a883450e5619c439683590e1205d40bb858b06a60b2c16382c90dee0a1c5a88101172d0a1e1f8867102f605ac0bb87370556136c352887f110e222c3e6922b19ea33ec1b08d3f0202150c29f8aa5168a2d2c143821f0c0e1a2458c4d3f8bc205ec0ba8aab18ca087c5ca85ff16d133ee2f0817b02ea31140808aab18ca10c45ca85fd171d31162f0817b02ee2a946328431169e17f45a246f786b21b04384817502ee2adc37b8b52956f04042988b9887e305d40bb8179159e040456043618e6e0aac26d83f10d490d4e2f0817b02ea05ac0bb817916fa2abc6288b2f15ae313c39a85310556136c3528887111248ac6328c4d0bfa30ec2a1843110790d161ac86c10e1205ec0ba816b02ee15841b18179160a1ccc1b08cfb16fa2abc6288b2f15ae15142988d3f188a08941168229043e2adc6268ba306a64c348ee85a50b4e18046278c311876136c21c805d10720d143a88131011131160bb8b2f06b21b043848c510a620bd40ba8b7d0a8a0c840bc8ad702f62abc399816b0ac20d8c6228cf51162222c8cd86711a9231348ee858b1aa2313c2d18c31087213643f24d5186b21b043848c5102f22b5c26d86f30d4d35260b58cf510d605e456b817b155e15741af843b18ca1f942c584db0d7a313a622c17516fa1514190817915ae05ec55787330aba0d7c0b582a7053a0aac1518ba3184a313c6068d45189a10ec6a486bd19b219c43428c412336311426491049a93162c2d48619186221a426c883c9a8b15841b185a523b934fe1ac86c10e1205d40bb8b0506c233ec5978c5105ea2df42a2832102f62abc399856106c617843138c4d0bd208b421d835302f22b5c0bd8aaf02ea2df40b5836306a2083c10980571a1230940d08ba3054e34be0468d138ea21f82684c29d1a0b4a4c0b04cff89860a4c06e436182ea05dc36486c506c133ee0ba81770d860d6e1ad8b8299e30d641b181e899df30e416f4ced99da3bdc23a8fd299db11cc23b8eee99d705bc0b9816d1542) (ReplayFast.packedGroup 6 0x5dc07581031242247c0ba817902660cec1648b18867705ec0bb810315462c6c21d87390a720cfc0b584db06761f8c9298c4a867705dc1ac8523166a0fc43844133824603ac081817706a204cc397872d0ce20cec58c83450a462cd41f8c6d302b10d16075833f09b60aac0bd817702062a8c21d822d0e72048c29c816b06b20d8c1b087e5107a163c4448b070d4618e4385835b161a0bbc9d18b1e867705dc0818921123e05d40bc82c996121bd406e413382f605dc0818aa308761ce4490891f0a720cfc0b586050c0e2ca402e815902662c6437a8b2d099e1542099c4db026505660bb8921123e0d64291851f166a2cac0aac64d0e1504ce0bd8177154610ec116873902d6155c3e5808c824705ec0bb80eb02062a8c490891f067e05d419e832102aa0c7418c8b0516362c8c5528b0916622c6421d875681d705d40bb833b16fa04cc62680eb06420c745828aa517f103ae0bb833b165e05d45be8a0f141a15841b18133189a189c8ee813502460bd429885e102f22b5c0758c4f09b60aac1a2817b155e0a1c0b58159160a151438e88af116220f467a8431043e30ec3008bf882b315841b1862702f62abc0ba8b7d02d62a942fe8bf91876087c2a184310fc9055e2a28ab4826f4864353413586b21d12099c17906762b5c0758c4f09b60aac1a28177165e05ec557817516fa05ac116843b02ae04d4099813713f9055e0bc8ad702f62abc0ba8b7d02aa1d5a09ac157087608b43f28349026a499490a4157845a05640ab83490e9e499416440eb868a0cec5068a0f02f22b5c0bb8b2f02f62abc0ba8b7d050e15741af816b06b21c5407582a7053a0a8c5d18c25181a35145848c4d160a10ec2a283f10e161aec3ec81230ce230c429884d915b90fc60bc8ad702ee2cbc0ba8b7d02d618e432d86571882048c29584d517a50d1619d8a0d141e05d45be828702ee0d642b083630e721ccc39a8cdb189a2c1409186d30e824772075c33b0ef61c541a2817915ae05dc597817b155e05d45be82870aba0d7c0b5835906c60d243ee91e90e9e49942a488990f5a30c42fd8ba301d631041f8870b0d7e048c2c585a3037a31340c0843b0ba6023c5e7802703e117ee19d877b0e2a0d1414385fa8ef72834507817516fa05dc1908319160a2c24612471582ee0cec597817516fa0d6417682f5181a1ebc09145fb82f22b5c0bb8b2f02f62abc0ba8b7d0aba05ac1a487dd24ca22642a48c310fb20fc462084d515f91526932874f09b2229a1f8c6390caa048c29886fe868b05ec5578229045a2e8c6a28c4c86770a1c0bd817502d605dc1f8834502020b9c4ac8aab12ae0cec2a485530a9a135426784d909b62e445c98b87172e17ec37a8b050e2a1dec67a8229045a2d7c4988b948ef715740ba82a705462d7c5b6865b0fb11c562ae835f02ea22c4451871b0ce21aec31c865516211bd62ae835f06a21a0435e8ce10d7517ee0ba895712b205dc187831516e22c24582433b82ea0d14080895702f62aac4ac82e707e20a1c1af816b02ee0d6419d8b5f04520a9c2fd8b050dea2e5439c843b0e2a0c3c5b88b09172e163c3bd89fd011e029c054876516da47243d686a7151618e40c0827a8ef70a9c114817502ee0d641b18027005204c43b4921503e21df40c0877b15151c56153822906921edc3a787fe8deb05ec0ba8aab02d615841b186270bfa2a945c7808316d210c442e8311199234ba2fdc3f1054e05ec0ba8101155608a4173816b0ac20d8c39983150f6e33d41a4813111621d3c047854b08761c745ca85e10c4d0cee0ba83450202255c0bd8aab12b20fc4143816b02ee0d6437a85fb06760a7415582a316e22e5c5b68d45172a10ec5848b050e2a19c43428b930a7a1c6c457883d156e1ebe32b870a8e2b05d40bb810112b2255c5848b0502f62aac21d82e70aba0d7c0b587af0d7a4b9c55b8b990dd2162c31c8dfb0dfe227c450922b107a1c546324b098aba0d7c1a886830d7a338497345fb868a04040ba828702ee17ec188830f062a2da45b88b0503422c2458e835f06a20a5258ec7211b452c261b18351041d2a962b083630bfe189a2fdc34502021bd40bd817515560a1c0b5817706b215841b18aa5043e08b45b48b950bf6189c49885e10c0217fc5c38b8f160a2fac21c85410e121c7455b9104954b0d1408086f502f605d455582e707e20a1c2ae816b19ea47a41a488a3248e1d3c4538b8716122db45528b970fb218e432b8ab716231bfc5cc4aa5868a04040ba8b0916da0fc40bd8aab02d61bd417391e9248e0d243a788a7170e24c45ca8cf511460d64552870b0cc22bf45c84b0982d60d1408086f505ce47a492392cf07e12bf60559214954b0d141738101050e05d40bb835906c62adc5cc86ff0c7a174c5b693a30ed124c62b083630b4e4772453c439102748543ffc131011d1bd60ba87390e6e2e546a28b96868b0fc40bd817502d605dc1ac817915fa2a94189834516a61c2c37a86570caa2c840648b4705c60a8c05684d519961edc5848d45169e08b464047b78452320237ac35902ee0d145a987090e1618bc0ba8afd062624c449783f10ac20d8c5a882ab09b61bd48ee8b4f0ffe1b4c3db82e31642197c2bd47b782ee05ec552843b045a136c15587370c7205d457e816b06a233d43ed834911161edc3a786a71886163c3388b090e5e))))) (q (q (q (ReplayFast.packedGroup 6 0x2bac18886030bc205e455c8913122214cc57d86f516020aac0bd8aa1003a2bfc21d822d050e05ac8ca858d15e60e6c0aa87a11b8a06a40058d68803b03ac0418105020e05d40bb856106c6189c00e85370a6a2c142fe8af6803b03ac0418107020a0564091817502ee244c488856106c6189c8ee813516060ba429187350b1605ec0bc828702d620f42ab883711421ec43c087fb0dfe04cc57983b106e206345808d450039063631c817502f205dc55c855d055618ec90a8c2715f104ce31c815902ea05dc48989110ac20d8c31391dd026a2c0c2c5817b154205e455c835f06b204cc4988b0115ce0aac31e822915162bb490a8181014e09ea0acc17502f205dc55c84d909b62bcc0998b008247020c0ba80eb020e04140bb8913122215841b1862723ba04d458182e90e6a17840bd8aa102f22ae4143816b0a9610c421c8af715e606f43008133160a2bac5808315043e0aac981408381d60a1c0bd817502d605dc1ac856106c60cfc041894715e22a9c4a2833b02462c6415581590a9610ec2188b7f16ee189c0de86010e9a17845828b6706b60c7c10f82f526050566075833f02462c6426d82ab067605d40bb808315e214940bd8aa7050e05ac2b0836302b22c1429b883d0aae22bc0f886270bc21c7419e818c83e303ac19f81231632136c0b5817502ee020c578852506760564582853707e10566075833f02462c6426d82ab067605d40bb808315e214940bd8aa702d615841b181590aae07c4313834483e30cec075833f02462c6426d817502ee020c578852502d605642ab87810f9620f444482ab128a05ec55389470ac20d8c1be8b7709fa4774552858b026a2d9c353835b043e017c31d88a701162de40f88b7289fb05d4041833b01d60cfc0918b1909b605dc578852502d605641f8c557055605ec1a28aa686fb0cec075833f02462c6426d817502ee020c578852502d605642ab82ab02f62a9c0de83458dee06363c087cb102505660758123163205d40bb8083128a251c143835906c60d4429985030a0214d45bd8b77037a2dfc0ac83450c060df40aa87090e5637ac1ad85d30d0e163c3b4857b16ba06340f441558e4205521bec17507362dcc2c68dcc82ab15741ac84c50c6e1bb40aa8468868b0d44153c72f0ac2107c25e8dc882b3020c0ba80eb0a6a2ddc0de86f70a662dec19f81231632136c155817b154e05dc578856106a2162c0ac872f0ce21a94444854916e60e6c20f41598b16020c37b817516fe03ac19f81231632136c155817715e214944a2817b154e251c14385e1026a31941ad886905ea1d3c09b863b0c7a17442e98b7916d62dd40ac8768837b15841b185fd0c4d048e19d8175010625144a380eb02ee06f415381230a6614dc5bd86f516090cee0ba8083128a251c143817706b215841b187390e661cd466d8b7f160a2e0c8ee85c70e150a9e0ba8083128a05dc578894701d60cfc2ae835f09aa133c26c8b7916f62dcc37a8b0502661bdc0f882a70d7a1afc66c86850caa2dac5b7835b05de02a4151831b10a90a9e09986f702ea2dfc0de817b154e0d8c1a8858b0b522d74153808f0eca1d3c3d68869037618640cd85e10bd2083c5b341f182ea05ec553817715e21584013802b18b22dd2099c56106c604ca0dec17502f62a9c2b08363087610e45bf8b730267168c8ee412381d605d40bb808315e214940bd8aa7067e05ac2b08363107a20d42ab88a10f62465c3e5878102462dfc8ee8d450b462d745b98229054e229a091c0eb02ea05dc0418af10a4a05ec553833f050e15741af83590ac2184c11681230c721c2c35f835b0b1617442e98b750ed204cc5bc815916d60a8c5cf88a7004e31645b9415982ea05ec55381590317009c047415986b215841b181f1080a16040c5837d0b5d04ce0ba817715e20d641b180ab0c8220cc5b5802703e206040c58b5d054e06f2091c17502ee2bc41ac8c7f17061c2c32a865716f22dac1518afc810703ac19f817b02ea05ac0bb835902f2040c29c8aa301062c143998133166210ec091870b0c72056458c86550cae2cac58f80c90a3e135405688351a522084284847c82b305dc075810302662cc429c817501062c14399835902461c2c31c870917d60cfc15584db0ace0cec0ac86fa86771a4c0bd817715462cc421d816b0ac2162c2d586a7111220f4290851f164e4464595412382b205ec0bb80eb02062a8c0998b31087608b40ba8083160a1ccc0918539067e0a1c0b5835b0dd2148c6f986151bd6141458c82ab09b61f9441e86fd11121a9a0acc17b02ee03ac0818aa302662cc421d822d02ea020c5828733024614e419f82870aba0d7c0b583590bc21c7445688af245618642c582c90e120d6c291883d09b62c640ac86be85930d642e18bea82b318e44548899115e05ac0bb85230dfe20f417784d5163e196c595413382ea05dc0418b050e66048c0bd80eb0206248448f8539067e0a1c2b0836302f2189c8ee85e10b1604d438e835b115622bc4588523239204cc27e8b18826705ec0bb8aa302d60aac26d86a7107a1bf42188cf51652087c3008b1a8107048c0bd817701d6040c5518921123e14e4143855d06be05d40b5856106c604cc598862723ba2a942fe85f9026a2c6c594808302b20d6c10f805b0862344439a8721257a343c35d8d0b16321a5c34c88648267) (q (ReplayFast.packedGroup 6 0x1e9642787a490af15a457a45cd90ba215c2e64b51813e01425a7cbdd18cd2d361e680189697046c5964b4586661a3259cc3fd00a52cd619182dc96670ef400b4b2386462c8a598c56916552cbe1df83a0965b0bec0a74b2b896230e42334b298b6e0fa495b4b27a48a05a2592c28b1762069a591c32503512c862ac849c963f072c0d34b1d9cd639c42058e689637013c1828050963312742334b13839a069a582c5b70ac916ce0bc817701890e6e1cd8b050b652bf657e8e5f04ae3ac22d9c39b0b6611043008626962310f41cf4b0d830e2c2660487a6960f0ccc3964b05846a16ca57fc7f115d71d2c3e38aea95fb096412e8e5295f709645754af9902a2bde8a4911f1082061c1bc85930c8d2bd6390868c95e714241ee4aef8f521f14575caeb030d1d0e2eb8742850f096422c8287102a452488f81890bae0dea575c1ab266609223efc30f0fbd1fa62dd87e923bd2b9e2b482930e42197c0d3868d0976167c15e86be95bb0ef41cf4ab7956e3a3256bc5b71d3d2ade0058ec6956b1ea40c34ab1892a13a40624aa78d26191a552c25926292a8e27180ca951712d42334a878fe2229a498c3a526f124862dd92429227101c9b948a7a67a0de2451c3c126e121968d183dc90ab16ec1f492348b9721742e585cd86f61fc43f6874b10a217340c445cb8b9e172c0c488550c9121768a7884d246a21443a586490bae062242dc46d1525216627991409067141c1f4883290af173c2e58189262e215642887a690671594404920b229e206c1ec8bf106ed204e1d393788fff16e42dd8ed68fdf141c2e091248fbb141c2e08c2c8fb3002c74047d7849a1b4413e870d0d211f2e165850b22cd098613086468f6f0b2c285916a8f5f138c1ce47ad846a08323c0c1711a111dee0e18a868ed316dc42b42c982e20b2239ec4e90e791d360b68adc8e9314bc65247458b764a1219fc173067d1d065c48c0e8e770b8c3f746e3803a1b8a38ac17110b5152621e85488dfb18c496343f184420fc237dc2af18e91bde0be8cb48deb170c8d746e98b762d321fcc42b07f10d1626d83448da714c463f46998b06124c8eb46978b86326a343c3c7195d19be26d8c428cbf18cc8d0464f8c662d82326c30519bd181619a872a8c072e2460945fb89d61f622fcc2bf0e7517ce2708b128b8f161c1c445a982fa2fca2b7c4430149153e1b6856e8a93156421f8389070e160c24c4505852606a2281c4d70b1a1a92280c3030e0913f6117820c87e317ac30c43b19d8a3b6c2058ece86fb08c419581a104190d861ae835704e10d6e07482890f9a1dda1a2c2ab0d490cfe172822519e90cee90a847f10421de2164c4db055649ba153c79f02c10a1e12c874908b109ee91988410c9107c634a866e837b1f5c451418d8b7a21620c5c635098211aa0acc635097a11aa094c70f0cfd00760ba81770252007469e41558afa1aa42d541358afa1aa42d6413397ea17ca091ccbf07b903ae283911281930a8c2a740838b72321200ec55d06be05ec0ba816b02ee0d640bc828701d6020c083810515722a8400e8aff0e7208b421d8123019217840998b0505920c54384871d160622a44568feb0a460ba444c922b0fc61bfc30c84db0c72162c35f8b00826703242f0812302ee03ac041810702f605d40828aa1003a2bfc21d8739122624440b58359026604d46328869107a148c28f8b0315f21c2438586d30c9904d60758083020e041409980c9024605dc0bd81751542007457f843b0e720a1c2ae835f02d60d642c581350ce21c843848b030a460ba42e98835106e1da444c91c90dfe18e435f8b010b1e1f9c5738d2315d904d62c5813302ee05ec0ba8aa1087608b439c8179157215741af86bd16020aac2c68af302ee05ec0ba8aa102f22ae40b5856101d21df49238751106e023c290851f004e2bd462c8af88193048c0bb80eb0106041c0bd8175020a2a8400e8aff087608b439c817915720a1c1ac856101921c2c581852305d204d458283150ba22bd40aa84d509b22be488c8af282ab05d40bc8177157215740b587e30fca3fac14e82ab0e362bbc580867125cd04d60bb80eb0106041c0ba810506b21c2c5818523024605ec550801d15fe10ec116873902d6158409988390ea2174457a818b080104ce0bb8175122605e455c8911099e136c57d86f516010326091817701d6020c083817b02ea0414550801d15fe10ec1168739122605e455c8911050e05ac31c80c91606148c17486ff114220f426a84cf09b62be457d8b010cb61bd45768b0505462ac2064c639024605dc0758083020e05ec0ba81051542007457f843b0e7205e455c816b0192195c3308b0115f20aac26d851f106e4724353858b0df503261ac812302ee03ac041810702f605d40828aa1003a2bfc116873902f22ae4143816b0ac20d8c1a88aed05c60a8c0648b05062a0d2467a874f11621c742f48aeb0426015c1c58027080207b457a802d0ed103260bb817515da0d64384862f02f62a8421d891302f22ae4488816b06a21cbc36986710af619343298af901922c0428f80ad06c21854698412381d6020c083817702ea04141a885330a6e140c280853515f62c1457b82a702ee03ac0418105020e05d4489891106b2048c17482e316062bb4385865f0c9d048e04180eb020e04140ba81770a6e2c1429a8af70c0e) (ReplayFast.packedGroup 6 0x5fc0024dc588e63712939c1df031149c60fb9050a4df09bc90f478186321e02328c5430ca11d36399874c990f15f464351c78afa471a935c17f264d0fc621783f0999b16ec96d487190e233323d7c4ed0f5d498e0a18124a4c30adc139525f8286031292ed38d19a9493e1b6910aa48708dc18381eca4830be416b403b8076006291ecfb904de3c32643c62d190d48de25392258b7e102c2b292690fee4a5c1b9913ea447002c7f952138b7e34c2160c1d70581483607d82dea40f1f4416851ef82de47ba8f8c475072947be0b880b28fdf11d43f751e389ba1a3a8f0c1970332070461b51db81c2006a57dcafb103d475611f8626a3a31a4c34651cb894e2f0a8e3c62d0d521992367c5b90d9d46f61f59112a35f001c7fb51a78a1242021cad23324d2447c1ca51a3a0ea170483450d58a1643528d0c4a718ee170442451998b82453a8c7c70f0d9546060038e92a2ff2124656517d8b7e41428bdc0071d3545c62369152a2db378491d515d8b7e42128abc0071ced44e61578294a25b0cd4397512b8036005c11e81d8a24b12e459741298b7a04a2143c473050d448e0038e64a20f1f1c8834c3d859630f48b29150a243145c00e4dfd8c5a37f25c6cb8d08b1446624b866c99b33364124511799b202da88ad0770b82422a888d0810b7a41ea886c4db0e29441e2398d96a203093c622866a96ef11cc5bb410d8f06043287fc2591ded43f641284ae9b9f095c6e7874b0f8e3144879c19f049142a612b84750f6d429628387aaa06714248194fdb84b61eda7e9c23916d91e963d28184996332c43514be797ce061a6fac27d1be937f624b8dfc96132c246284ef795d621326f5c5b91bd53b6e840862f20f92a1e07a801a850f09641438aeb093e2a1a76bcd770d153ac635481550b6208fc9594129a29e21ec0944b6997122da2735c62d1bf9397e165824c9cbb466c0b08e538eaa22c270bc0071cb937f6354866a9bf71aa4345478d8f1a199a6fcc4970cd52da65e091fd0386495c0d38197045e0cac5b44df7883a4a526fac49f0251010e63d80429be70ca43974df184d606626edc66d0cca0ae458740dd81ba14146ed93489bdf076c92b4ded8b8641ea6f5c2cb22b537a61658fc49bcb001c7544de384b63f6a6f0c7bd108249b26eec4750a12448a6edd37301ba01ec2824dd989860e8a164c7370591375e19986070e59375625e83a09ba706c46284b1f85162c7a5fbc3f703be2fda06ec29309864dc40d3801301b9373e23a8d968ed307dc3b44dcd813a0b72615c6a518560eba6e5cdb121091ba697e86e89b93052416e4afb8e961f1c57d4dc78b7e21326e2c4791e1d35462dd8d509b87106416f4dc18b764b426ddcee51a17095c6854d5384ae354a6cac5091b2936d61f5837a9b2b16fc6da410f821e0932620cd95188136e61a781e89b6f16fc20791309b6b36c48af9301226136c62df856499bf0fdc0988cdf06f536be76386151d8936b618386e69b5716ec78645f5881e17d26d4c091009d0e6e1cd928e9b4f0e8c20e8209177e46d49b793609b4b0f048de487da2be21f26d1c4b7165d078e0f182752401367e195820c9b37093c8a34d97903e1fc45bb4d9588ea2de26c8c3e11931363e16590749b17011400a4d8587ee3262680c5b707ee077c6804d7fa0e215f48364d778d1e0cbc3964d118b7634426b7c5170ddd35a6120823f003134461f48d109ab70fbc8888d57a6760f725c8c2b30d7d2ce62ac8b388c571a5c5c8861f0c5535562dd8d309aa716ec685c84d228e1d2c6854c5998b2213269fc2ab1a7d091e93982469aa316dc83d4d498b0641f26a3c16f02e202c26a2c3451a7f499c0744d3d87260dda698c5090aca44c48af8d2f872e21ba694d15f15dd208e411847c9a2314246a3837f88e60dfa687c58520f9342e9398c509a1303843504cfb88e62152670c5bb07d24d6266fd29f006d2e4e0ef8b9299b7077c8fa4cd98eda1ef2665c3f7246933261fb9358997f08f42b74cb58a160b2c448c5b911221b3a657c0150f66006a63fc47518fd329612d91529797095c70b41bb9a3e06ec5e5886a99370fdc58b4c8584b2095c78a4baf88e62eba640c1df1c4d31fe2398f14821f043c3c387c498eb09f45df4c598e9631422e5c47904ba172a628c257030d313e1568270988b1a4c2cd4c438b721592620c25715dd30ee0d482af034930c60e191b4984f0a4c92e426383a2098c0c94c258976193a607c0e1016d173623982590b99303615a81d8850f11cc1434c09802a0e940d5922e97ef159488192332416213c8a48b9306ed1e963d285dc97e70a4c0d34bf1887e005a5f5c47504ae2b625d1c25d08ee2e8a5f3cca7016d2f4e12d80b6979f0b2c2dc9144974702dc653939a973f16ec4264b9988ea0de25cbc1e917012e5611982dc97272fdc2ee4b918ace1c845f38696971f14245724b8788ee49a22ccc3a72292447c41d8185162e17542cc4b8389ba125a5c0c14f00992dfe0768b7da692035a5bdc3e124690e6e94a81cd034a069c2f9839a96f3482c8af8b77a5ea0de25bac143018d2dce25f928e96e310f41fe4b6f847609040284b6d85fe07a25b5c2730602031a5b4cc7b05b92d9e097810c84f71bcc2dc827a96c30bdc1394b5f8a1221925aec1ab030d2d4e2dd8e988d9f1bcc3674af589e6211242ec1890bbe))) (q (ReplayFast.packedGroup 6 0x4bf416f86ab0922199c3478c4f85ee313a97eca7502fe111421e8ccf14564bf452a4b7b95ee29fc0bf85770d0e11ac7fd857305861bb45bd4af78d0e0bfc0bf8d5f1fe615dc2b680010ae605f43788af70586173c3768a6d200a4b9c16586c51ea22a04096860519261aac16f8445087a333c5118a4b25fb0e447fb4c938cce19943478301055a030c1384af78de205fc2bb868708d63fec2b98af70dda28345bdd0050a0e3fe257bc6f102fe2dec8028c930aee15cc37283290d0e11ac7fd82ff0ada4bf457b8295055a0acc3334af786520bfc2bb856d02fa036c57b86670cca0bdc15b80c104e12bde0bf90031abe15b400084ef057e0b7c35e8445088e112466785af1fee2e84253804d15ed4bf6378817f16f640142bb85730dca1a1c1f082ff1abe1c847ff92fd0d1e1aac16f8ccf1ff22e947fb52fd85fe05fc7f9817d0aee15b413e828d0d06093433386650f8a0bdc138846d2416124c97ac37b1fe9324e2bb85730dca0ca434382ff0ada05fc0be82fb05ae044c06c80df05620da414a86830cce1994060836096f71a1c00086c104f22dec09382fb05b20c8c06f4b7b8d8215dc17f856d064e0b6417b866d08da05fc7f982ff02fa3ea42dc8b7b1fea124c6498ef896f716e45bd52ef85b20c9c09352e782fe3fcc00082c30596476e0958f50962316ec8a74687893e0f8417f817f1abe3fcc0be8fa90aee15b43438ad91ff6476c12782571df21a647fa8bef08da19ac5888ff907fa05fc2b98447087a18241cf8fff244a3fda588c4e10d020b7c58884c4a3b705fc7f983e10d0e2b647fd849f05fe15b4000857323b63fd434c91d71df211b422c8815103e1db43e380b9049604bc161812b1ea20b2c0829005263a27528edc17f23b62134906c5bb1ff1476e343817f07c22b647fd849f02fa3ea48c58ef90e96061c0d5927695b30bfc0bf8ff302fa3ea42bb846906ce11b42438ef91fea095c1bd8ad90fe206ac3ba91db016d1a1e0bf8d5f174d173e161857702fe15cc37886c70dda40121ddcba707190bfe1dd82ff09be173a17fc17f1fe605f47d4900104b215dc34384671ff60bfc13b8ef908ee273a17fc68726161a1c0be920d07760bfc0bf8d5f0602031c27682dea58f0b2c802520d84e6348e15682b701b52bde0bf8e2702fa3ea40f581df13311a1e1dd84e50b9f0bfc0bf8d5f05bd0eee0bf82ff1abe15b41dd8ff5172615b40bf83bb1fea475c2368af70b9e3ff417f817d1f5240047f982591abe15dc1d089d31fee1a1c7fd84a720064b1c13e82490f7a452442086470d2616c434581ab23e631442478ef88d0f1a1c16f43bb95ee0bfc0bf817d1f5240047f982591abe348c4e783bb05be13a400d81ab25ce2c321ddc17f1fe605f47d4900104b22bdc691920d003606ac1dd8ad8a41b05fc7f9817d1f52400412c89cf09ba0dc4076849c9a4705fc8008af705fe357c23684791df248340654af98ada0ad415c85b095ef05f413b817f20022bdc7fa80ed02fa09dc0bf85cf1ffa3fcc7d4900104b2000400d81ab1a46075c1398301018e11b456c83e100a60fdc7134af782fe05f47d48ff304b215b48eb846d0182122400d8ffb0356061c3d487a722be44d422c849f15ed173e17f817f2002357c2bb856d0b9e0e7c7fb8af923ae3fd41d38a1f08e63fec23384b505bd2be60bf85cf073e3fdc2c582ff1fe605f47d4900104b2357c2b68af913921fcc1d38b931fe91fce4e489cd0722274a2e7c2ff02fe05f47d490011fe609646af85770ada173c3f98ff523ae11b497791491082191c936869320061a2c8f9848f04ee3be44e4859327354bbe2b6817f0fe63fd48eb85cf05fe3fcc8008d5f0f7a2bdc77c923b25cf09f4963c0db09d20b7a57bc17f1fe605f47d4825915ed2be60bf817d04ee030400b801b047a30323f9c5cf02fe2be47fb8ff302fa3ea48008259074e272413b87f30f7a2bde124827d19151fce0bf817d1f523fcc12c8577223e2bdc5d7846d08ce3fea2e7c17f15f23fdc20382ff02fa3ea48008ff304b2357c2b6849f17263fd41d383990fe644248a4911f230e06242e78b1699df0c0c1394b9396c6475a57cc2ff02fe40046af8ff302fa3ea42b683a1093e12fc7fd8af91fea33bc8eb4af984b211cc57c845885ff4b1c0bf82ff1ffa2e4c80052e59fee4b6e0048e80972705fc7fc817f02fa3ea47f982590ada16ec426856522061d2c905884f172610f422083891fea0fa41bb81870b2228ea5c9c17f02fa3ea42b6839f25a23fdc58b8ff507120fec71381eb1726077c4c652c782fe3fcc0be8fa9200209640008445089a3fe42dd921103b6077c0288e2685ff0f3417f855902fe4b34220839f1fee4b4496352cd8ada4b3217fc2ff02fe4b6c1e18bb2a5b70bfc968c3e10ada05fc1c48bb39fea0eee1f48ff885ff05fc8008bb30d5e4b447fb83bb073e10f422082fea5a305fc8008bb30d5e3fcc0be8fa904b215cc96382ff088a112421e92d1139227644e6839113a61a044ef86090bce3ffa968c17d04ee4b3e076801685ff05fc7f9817d1f52400412c89cb147609cc17f8303131e4ade2e98a3e976705fc0be8fa91fe609642b692b71fee4b1c2d585ad074a0f0c0d58bb31fe94b1e0bf861b0882111c7ff8a3108163fe295bc56d07764c1c2d552afa0c207dc7fa529f937a26142e989c0a527) (q (ReplayFast.packedGroup 6 0x6dc2ad856d23ae0f567fa8cad01da3be20dbc17f23da3fdc7f9857708ce3fec1eb82ff0ada205c40a881f109621dc88f87c70496092413e830f01be2bdc338868f0d261aa47fe83d50942128c0db83e3a3ae1a1c7fa83a7143d06de0bf817d1f5203c46ae8d611abe15b41d285630b360e340db8ff51ff20a2458b87cf07c50f560bf881b229e03c46af8a5b14921a1c2b18a3707aa3fe257bc17f0aee119c7fd80e705fe15b480184a715ee1c34302867b0daa4bca57bc3d713a60b0c17f857702fe15cc53b867514e6195c53a86e70d8a4012343c55b02fe15dc2338ffb0ada475c7fa80ed08ea3be22adc55b018e15dc233868695eb10fc56cc443002d1a1e0738ad90a2d173e51f86f70ba628ea2adc17f0aee119c7fd85cf0d0e03c46af817d0ada000477c8271198a0c042ad856305be475c536c449009a100a2adc56d02fe0e342ad8ff508ea26522e7c0f107ae05fc6af856d0196273c77c84750b9d1a1e2bb82ff0ada1a1c335885d8566036a343c2ad01b503c617f85770ada05f442e866501e219ac1818271055a0adc06d817f0aee15b417f885d0cd603c40be8665060609c415a82b71abe31c2078c57715160f5c07384f302fe357c0be8fa91ff603c424f84e308ba20548a48187035631c2078c2ff0ada15dc343826710ba19940738a6d0d161b5428c80f1018e2b6608a80d894db05fc0788af690bb0bfc0bf874389c21aac8c14687a44219aa1eec3eb07b91236127930a87af05fc0be8fa91fe6095c77c824f05fe357c2bb856d07ae19ac06584ef091a173e7fa91d70ac60e32246c17f1ff20f6657a80e687af039c27982ff02fe11b4249848b1fea3fec22d9175102a447c1bc83a525a1039e17f817f1ff2039c23683d71df2124c42a8ff487af0f5c3b887a702fe1234802817d1f523fcc12b80e70ae60f647fc82ff1abe15b42e782c3263a272c1f481891fea17541c48cd7089627622e7c3d70ee61f140bf817d1f5232347f943d782fe05f47d48ff304ae039c23680b907ae32440bf817d1f523fcc12b812f07b206242adc17f02fa3ea400081db00a632021ebc12f07ae05fc00082c3020a476a246c17f02fa3ea47f9825701ce11b42468771226a02e42e7824a891b05fc8cc8ff887af039c23682ff02fe3fcc0be8fa907ae3be412b848d200a1a1c7fa84871ff6116c8b588150ab64b9a343c17f07b21a1a2e7c12f25cd123617f80e702fe05f47d48ff307ae3be412b89d50ae6357c98e82f704e20adc69182b518e10f5e1ec8a3901ce05fc7fc874305fd039e0bf83d91ff215b41c68ff507d205fc0be8fa907b215b41c68ff50aee039c17f866b049e199437884691ff63fe45198a3908ea142477c8f510b7621740ed81df180a389a073c3d905fe05fc7f9856d07ae0e94073838d1fea1234127865714da28e451f83770b9e45e2536c17f07b215b4073838d176512360bf857701ce0f642b6838d1fea3fe417f866d07d205fc2bb80e708d23fec1ec856d071a3fd47fc8a33147211d42848ef926023d42073c17f07b23fe417f86391fe605f47d4846d0caa196c2468a39147e272c291825704a2094c77c849309163fd47fd8bef0a0e142437f889d1142491c5cd813d124a02fc07388fa891b0bfc32d865502fe3fe42468ef90e87124c1f48ff4891b05fc7f9817d1f52095c4ea89dd0b9e092c3a187bc87af05fc1ec8ff90ada0e247fa83d71ff60fa456c43d787ae127c0bf83d90ada0e247fa86930ae63fe417f8ff30aee12348018a6d0a0e14248028f5125fa116423684751df22f741f4930097bb19b437286ed049e1c34161867b17ba092a980c2ff02fe05f47d4865717b6389c0ef86f6a5fb05fc7fc881b162129b60bf83d90ada0e247fa86879ff20fa451c448d82fe0f642b683891fea0bfc3548ffd091a288c1d393711fed12360bf82ff0d523ff41eb868102fa3ea41ec856d07123fd42b98ff90aee141c28490051ea21b9432a86570b761fa45fb8ef917b6389a1ebc17f07b215b41c48ff51ff20bfc2bb846b07423fec7fb848d20061aa47fe83a71446288450c845507ae0e52246c4a714da288451b837307ae49a21ecc17f1abe15dc1f0868708d63fec1ec9003091a0b7c222843d199e3fdc2538a4907262882246c2ff02fe460c24692f581ea036a246d30105fe05fc7f985770ada05f413e82490f8a482c24686650cd60ab41818271052a03c419680d8891b0bfc0bf846d091a4bd28c1c6b709de2bde06d80d9112b0cb414a43d982fe0f647fc46cd80123fda1ecc17f0aee1a1c1ec869104fa3fcc2b986cd0dde0b0c8c146cd85fe15dc34383d90d162bdc0bf846b1ff63fcc0be8fa9200a141c53f86550cae275412b930b1df10f6657b817f0aee1a1c2358ffb07c2357c38686cd1ff24bf48028b7b0a0e170444a8a6d10120f6420391ed1fee0e442b18a22a5fb0bfc0bf8d5f0e423ffc16f8445088e10f466781551fee3ff42058615149d2dee28385c10d951b36343857705fe1aac347817f1fe62dec13e9301049244d497e90050d9a1fe4973530185fe05fc7f9817d1f5215dc2b6824f04ae19ac2488ef88d9b1a1c2bb82ff0d561a3c13e870d15ee05fc7f9824d0f8244d48c692fd200a16e436652fd82fe1c848b48ffe96f72bdc0bf85770d0e11ac7fd82ff1abe15b40be8a7514fe11545348b7b142a) (ReplayFast.packedGroup 6 0x35340be800b1af2493c08f4abb822e357445a8091023d2a6e0b8816f02da239c4748b01157122d60b8817302da2a5c00a8783865a44e208bc10b04fa0a4c14682911ad6357408b8d190f0622d408f48e5813a239413682dc916b03b40b881730122007c45988b500091e0e0b58d5d022e3464076817102de05cc3c1826d05ba001c67b80971536030c54a478382d603b43c18d5d019603142488a9f05ba0c2464381d9003631bc00a4a9f81da03140b8817302da0d5c3ef8a9f047a22cc54b88b50222001254fc015012e047a08ec30505ba08dc08e47838b0a09bc2d48197018a30dc131c2372695045e0c98d4d0b0a47bc0b8816f02d605cc3b987c50492093c0058197033235e40e78c3726e24d2c00881168327095c66c91ee8217366401f8d8702d6042c236847708e634646b880ed0196031c1b582ad06024a846c681931b3a0a4413982dd0b0e073c00a82390329064e076817102e605b433886b90d2a2b4454f890b01aa001456d80391a56115456f414b99d22062085cd9904fa35ac0a58d1901da1e0c12780cb018a042c06c85f315322bb2085c27d1b3235ac01f814b1a3203b43c1824f018a09646a682630196042c6ae816b065a064c00b801509ca073c24a82dd07020c140cc4193818a05ac0c982dd060a06642b58abb2409064e11c823d0325239639f8dcc84c70abc37d8d8b04c51e0e13e8d991ad600fc6c3814b1a3203b40858d5d04921f148af845908b6127c06c817102de05cc3c188e5152a238c0028abb80d2047a3c1c4f30f062aec655811e957734ec2848d8095330c24385478382260bec8d2414b82e205bc0a5410b9b3200fc6c3817102de09f41458293051e35ac0858d1908ee052e91d825b016b1f143b980b4821736746b58d9902d603b40a5810b093e129c6bc83a1199e0efc16f410b821611620a5cd9902d611b423980cb018e35c4180827305ba161c0e19257023b08e400a410b82d6205c40f88770f8e319c1248d8d04b2304c6a64109a67600ca01fc10b021235ac08e8d1904b6095c6cc8d4d02fa49446ae803f264a047e0038cf6807f042c6b5811d1a32095c6a6836f02fa0014084825b1b3216145e38199243e05c40b7817302da34ec08f803f1542003455c403f860a00fc0a5411f83b618c40b5832d01aa30dc23386fd19ba11b466f8d70823b042c0848d6b06de03b406580c50912122c6b88d9904b235340be9205023a047c19680d50f06054488581688f070c140cc856908d613cc4228d80823f0314065817102e605b454b80d9007217cc3ef830915d90476992811119ee036425f80091af1042e13e8d6b02163464084836f02e205cc0b680ed11e203145658a99000a01a401c8111004904266b5827d049e04240858d18822f004c54a410b99b2351a084c36f02e205bc0b6810901da042c06188e31572001406a811d023e4cb455d8ac11b421c1c3638ac48217042407682ad268e031c6d08301018e4d1c0b8816d1526042c0bf889511cd042e0a1836f02e205b40028117022234ac5668acf06ce1b1c3828ad28213093c6b5816f02da09f469d8109018202f457884f302161e0c3e0824895e334ec6b5816f02da11a4232863701aa09e46d082cb15e104266b58d3b049e05c40b7816d04fa2c0c55c80d504921f143c3810902160b2c27992c51b412c0e6b5836f01860c048d28c8d02a22c0c06a91d8960705c40b9816d11ce2c0a646cd3b02e205b423484650c6e03548dd8da096072a5c580c03900092bb60b7816d191a02fc5768b030c7a2c02646c17102da46c45654c058602054a5f7c31d02bd2f7601180c5060a1f7a59ac2ad16692ece23b825b222e48ea5cdc4771fb52bde1038c1a8fbf054406247cf8f9e1f7c284850b21851f7e863850d21751f3e7c28f7d0a0e3dea3e6c7cd1e9e3d242838f468f9b3f8c286850b1fbd1a1e8218f570a1a40ba2cdc59b206e3d54286902c8b37166c28585071ea5166e8198f588ab7156c80d901f08ee3bf22adc55b261e3c022adc47908ea40d2250c2e30941128e227862889430a843ed43d9817a053a1ebc24101490bfe318846885130cac11a82dc836b17444ee40f183560062073c17f01e2039c7fa846d10aa3fe2073c3d90ab203c417f8493090e1524250929b098a03c417f848707b2124c236817f1fe60f5c07384f31ff645ac77c845b103e1f1c124830f02fa3ea440a876d01720b9c05b829d229235746b0856d0ce20a243e687db036a3ff41e18389088e05520dac1b5030d12861eb817f1fe603c417f84871ff6124c77c80e709e611b422d881f0f8e092413e88150eda02dc07080da87b3039c078846d07ae13cc17f817f1aba35846af8ff302fa3ea466b82df1fea12442418c391df23fec7fb845b22d6205440f876d2292447c3e380b7017206240c3837904920a741738223074e1f7a078c17f1ff205fc2b68d5f01e206dc1ec8ff487c7110c1cf43bb8cca0c0c13841b78776475a078c0f102fe357c0db8ff707ab333c16f41b782fe3fcc2bb84671ff60f5c07384f305fe06dc1ea9003094e117440b881f10ee1f1c125824904fa2bdc06f43d58d52471c34586d50a2906de1c781b701e205fc6af856d1ffa0f8c2b1843f071a0f420dbc17f0ab615dc2338ffb01e2039c2798d5f0ada06dc2508563071a0f52250c17f0aee119c7fd80e709e6)))) (q (q (ReplayFast.packedGroup 6 0xac4c74c8d82fa07aa411c53308aa132441188369913015c0464c718a6a10ac3ef4c6f800205f40278fd300a50d860be836098bf24dc2eb8924986f0aa42c786a498270aac0744be1845a023213ac35706ba09d25eec48915992e9e0b180d89743333c16f41338c2a04cc8c34b9581da03625c9c1c703960b725c4c309029d0e061c08ac907412d8e21e83c387860e2259ac389087a2b2a598c51b08d52c26318848715992c0e1b6817d2632074c9148b0187820062578c4dd09892bb6283913095bf16e42dd908095b741dc42a905c95ab002c569c0071d2d2b464f389e900092b3e07684b905be0f8e1de83e316650dd61d38374959b00742334a1b887e112c34b459f9432286c2bd41b7897e167a00ec01d036d010e00e804287af00741eb4acb803a2e4a560c01d15810a2600e8288959300745b14ac7803a2cd2555c01d1555047600e811c958b00748f0488d803a370a441c01d19ad21e600e8c3690cb007462f4817803a31c23dfc01d174d1c4600e8be08db300745d0469b803a1c4233ec01d0d35196600e867c8ac700742b1455f803a157a22bc01d08ad17ce00e91f2875300741d442df803a0b7a16ec01d05b916ce23988648b3f00746678b3105bd158614981a70d1e167c15e865909ce1afa091c5c10a0e048a1eac01d092e12f41ea455d872644fa1b1c58703290d7e2058c6886b316ec1ed43518c661a3a16dc259161907b62dd888c82f745249cd417988ea30ca0bbc63108cd05d62df8878803b35b40bc8175003a03641a8817b191205dc1af80d709820a5400b855d02f615840bc8ac682ef00740bb817902ea035c13e817b002a06ac06c835f06a2130414a8b8906b20d8c6a78d1d038b095c584417782ee05e424480c6803b00741c781ed038907be2c7883e83db05d40bc80d7052600740058d5e838b15740ba8179262100766bd81c505b607b40f78d7305b636242d9817502f2035c06c849f04fa05fc1b68d1b08ea116440a881f223e1f1c12682c3003a145c92284751b7a462c1fb8ce683df05fc56291730b061584200838c83db05e40ba80d9093e035c13e82db159605fc2d981c51b1215741af83590ac211b424b81ed08b2160c127881f0f8e0934161801d158a45cc0f78ac90c5e2cdc36c85c30cce108c37586bc8b6705dc0bc80c70b6636220e2cd8902ee05e40e280c70b6716cc236824f03db05d40bc80d701b209f424f924c838b36244418d251a660d641af827502ea05e416d80d701b22b2c13e849f0be634dc0e28d1504b20a1c1248d210f7e21dc6338d2d161a0edc2bf8c94838b34dc0e2845908e634842c381ed0331071640b887718ce34b40e28d349107220c12b825b1ab236fc5c482da910736240bd817502f2220c6df80d701b209f424f82490f8a457c22c8475183e36ca441c17502f2035c44180d88d3b1a7458a4acb82ea05e467f41ed99e22e240f6835f06b20d8c1a88d63001635ea0f6c35906c62b2c0f68cf102fa493c67c4acb800e357a564c35906a20b6428a801c958b0d641a88ac4958f00540e683d0958b0b5c8904ac1891e0b7a55dc0d3003507c60f8906495572a7c0d4833105b92aa635e8b0f09ce119a54fc1a7046206a254dc1c703fe069254bc4e309d2119a4a3ce871d1a102c74248f7869a0d2c13848e9865a036a472c5410e6608b42f391c0916b1a3c39548a58dae181212fc299048a097a362c53d0d8a1c6c45286fe905f125c96484988bc7135c2c985e301191ff63fe8f8721aa432a3fec7fd21b214347c447fd8a12141c7c847df87a614843aec835105e14421d7c391075d10561c884148df704440b4460f846200521ffc8f511ee00121ebc32b1729064e22483fe82d708e40f341198232001208fc945128e001208bc305008a0542085c0450ff902d622783d6807f05cc0b6803f1b0e042c05a846d022e03b406980cf1a3211d46b8836b0b06475c1c683a5001e33ac45c8aa9000a11540208aab0232053208bc10b016a11b40b8816f02e605b413e811f0196093c1378d4d1ad609243e2875d022e2a5c54d8cdd03be00c208bc27d0216047c05a846d019635ac12782490f8a482c1378d4d055a05ac19681171ae22c340d5801b002a0e94472837707ee337208bc699078a0f2408b411f807e361c08580b508da05ac68c84751ae2160c8eb838d0792158a08bc16b05bd02d60b5811f051609f46b5803f1b0e045c6ce80b51a9a064c68c80ed0c1e0314147811d0216032c2488abb19ba1bec06a87df094e0f546bc47df82e2077c56a46fb82e205b40ef8ac6823f09f401f8d87022e35ac05a8d4d0326346408580ed0c1e032c2498d711576357445a8a9f023e0a541aa82af0fbe006c1d287b31866058c64b411f82e205b41a5832d0fbe239c47491f7023d183e13e8d6b007e361c08b8d9d049e09243e2920b22be116424f84a71af20e8493d83a506f235c205ac10b02e205bc13e8d6b0c1e093c1378249016a3462307c10b15761bec2c2817d19ba045c0b7817324a206646ae829503b6002c195832d065e35e41b680050c1e34648f780310eb61dba307cd5d1576045c0b8816d01da2f7445a8ac919ee183c0fb8d92957735ac085817102de05ac0b9827d15760a2c1478ac11a9a064c68c80ed11ca005454a81c71b912b060e18585186e065255dc27d1aba2aec0768d190326) (q (ReplayFast.packedGroup 6 0x229c6bc8379074a0e9c00d8d8d039a2b3a3f6cd19114e35e423a93c50ee21fb401f8379074e36345898acf80163572453c03f159e322c68c8475278a1dc43f688a6959f127c5678d1908ea2e349e253c9877a0b7a9e3c1ab0362069c6ae53c588ea47ba9e1c5c30d2e184411a8d9ea15b15a40d38197034a42b40ca4c1b840a306a103c20716b60cbc0d4535f87d24d7a960c01f2581467e31b836f233d4f06285850d20ed3446834906b1ebe41c46889058a77f1564210528b839a4a2a1efc5bf07bd4ef611781e8a5770b7432c92baa77712f49dcc467199e30e416f53b785c6091439d87d3059d4ed611182eb06914e7e045939f18f104f6081813c958f0bdc56353b38daa47329d8c43d05bd4ebe2bf928f25424a5426e8b6305bd37561db8dd4a75b161c5b451e389ce478a9d5c5492535378612d8de1262902de12e8459102a1db48a480b7273603840d58b54a51706941b583cb0ed60064224929300d600f494553a983fe068a9d3c34b06ae0832438c81522be452443852bf8c5e1adc24892be9517121454553638d2a4d8a1edc40f0b7e0fac1ed53a5855a0a541a58272a7474664146868ea2530fac89453a18712475c21e8ac0a7330e7c1d0843d0e214e5e60d828f0662035a9cac07526914e4e0769390a70f03b406580c718f64e1a9c8c01b002a11341e8538d81da119c06580c7060209cc9c4c2b5102d2dae5b580caa70f0c04139536f80462d4a9b6c35706ba09ca9b4c0ed018e032c0a2811104e64d8615680d6a3670fac8d945618ad213042b08a92a6bf10345d54647a74a191a869c4c1097e434a9a3c48b268d4d7688f880919994d569a780c6a6a3138c063534b813201fa9a1c3ef010517262e49268968f14f45a352d98a7a4b6299fc23f055e0b72280c7050a020c24066533d8e42170c305467b8cf621ec8b44415885a105210ac1710a5602ac10a530d8c7e4c3299dc54500ce17bc72e51db87e2019c18e91da903b10bc40e413f8a620bd409f53398042007c0b453338632150c0b0532186960d5c109528b84660292650c3330e551f0e2bf87c319420af4941928aa62f0ee4565927aa623137c16f4ab186461b623b2c36f06d62ac4066476398ca1d8c5f043478eca1d449238839068e03a2987c6310916119a5e2c23f0b4e2f128e1c4d106e6470a693c3c71a4d4c3615286a6a60f195435f53058daa1cac0aa8702a6030d5c313459d8b3a477263cc31302bd2d1e339871a967b195435d45258a4a2d1c59d851f16792d1e2908527168d1496295852f0a4a31e27f1c4d31fc53b0e0b6843100ba3b0a97ec4550a660d4a761c5430aa102be127869308da18fc3348373015e3c9a0bbce571d6e11d423c8ec302ee3b22979c01f19aa0c1402752e789de0afc35d52d98cf21c6a20ac53b08294b461c884aea5931a049414be188762f8292acfb703be38c2914d06d0c2a41ba910c4e305bd27f621c82a313f9487e0fb8ea4a1df0bdc19282dc8f4b16fc0ef83ef0c2a1e92856c32b00852aae55580d6a07f13ac21f82dea01f403c0d890ef04b242b2807d03f04b2403a902c9b1149e17a452b51f3949645ac5fe51e185c60bbc50a51dba4aa05828e0c015089a006a8ddc56d0c3616ba8d8c5730c3618328d3c5730c3618228ccc2bd05660afc40b80daa317138406d5179943a1134466516b93e227541228a0ca2730bb409c51218ada4b6288bc9650306261286cc9930722266286ac923125a0e4449350c7815a02a449450af85ce040464150ab80e643e27bdc17f055e3dea821c23f02fe05f427182bb05be186c0ec503782fe44e2729c15d1ca61c6a81ac73904561f6a819c53f0a8a29da7f1c63f054a1a8a7aac17d017a09c2780c32326811eb63d68608877f039c7808fe31eaa333c1df4fe39fc63d5426f82df077a31527f1c0e71fc63c027a3c5771e8d3f8e2bb8b2b9fc62cac16f4fe3897e333a7edc577090a119a7aac0e71e023d5407380071d463f4e1d084b9111923de1b0817f02fa23dc1074fd182fe15cc06c8dcd01be18447c3c2b11ef70cbc14a4f5993da0e444f14f5781ce00044d8808503ee3a8a7aac39f1dfa41ca7a9c23104190efe1df82de9e8f139426f84669e770e7c790c41705bd3c0600590729dfb002c0734dcd82fe03649a180de9b9315e4000804f017e050c8ec4dc582fa05fc000800d057603d40ec82df046e370e21e80509b7f02bc05688e29a9f353c4c34db3951a29a431f89dc877715dc2b6817d04ee0adc1dd4d8b80022834081811e9b1315b422284470b5503ee07d80c69af725f44bf858d12d935ce5288391145123a647481689adb0bf416c4d6398be245a6b0ca170bde26aa6afc4c10c0933b66768fd11fce11e47794d598bae261a37bc1df07de1bda6a7c995015e245a69cc25d20a534de6e2905d08ee3c2263fcc7f20c534d67998257215534ce699825704ba42ba699cf3b04b23c82696c307047705f411d81e885f300040be82f9191a013c11c81e89a57013c0f5442b88560f4c2094d2593ba02bc5344d2182fe08bc1074c97992e3d0268ed1a72115346e7b085071ec5345669c86d299ff33ac7174cf982fa325c70c4cf199d2262a675c3e91c6533a650a85d71405339e0b1812499bf002c3fe4cd7942a284c31d8a06995b24a41b98924992f077c70d4c95932a00bc5194c918052) (ReplayFast.packedGroup 6 0x47348cc85730aee1b9c348832301b213bc7e486bf239e47ac30d82dea3d705fc99e8697041a479620d82dea39f15b430e85af04624cf27e4c5730aee1b9c3728691064643dc06c86711f9143de920811b05f13f2631c85730aee1b9437386c121ee40cc8e18fc9099629d42eb8998a387290451f832102ae22a445788990f3e1b4c0ae892501fe460e17d82d69f933f24293852d1e6e29a405f8b4aa1ef24f44af85d712993f9e49e85d712bd3f26219874d1ef326942eb8a909e6f14b429789369e3f2534520896f1396263c0b6903306420a841118aa09b1708c400c44d1946625342688a409683362c082810112ad0fd6219837314b6234453584cb02e60fd45a04f1d8e721cdc54147438e860b7a779c333064a1b9a720c327024205a2603c3170636301a711c19d0bd63a32706c3230529368619a80849b3b0c747614d998a76226441a4d93926643544918919124e17ac2c890da89a313443a64d8d927224645aa89269b03002c7bc4d7180163e226b5c545157120d60b984cb1069357627583d09aaf0d1426d9267242935368e390f702a92f7e2db8bde9a8f205412d82591c1934f61f78c9896ef482c8af8b769a7718d42354d37871a0e2421f8ac08b670fa42d94d1987d634f489f41bb8b2206ea68ac3a7254d0686118832b0342083a65bc143239d2c262c18b0895cf2b9c37a40378eb2447c01b837b025e32da67bcfe704b63f2263ec8ab105212ba613c8250eed1c7e33c871e906b10e441a4c15835207625a4c2ed054630525a0c53d184d2cee5a48b3b0a5214ac5a04b3b96922cec2988c7c9693149c296852f1691337616986e699b30db40388420997301bc9a44ca799be166a63fcb2305b9300e277801a97cb05cc41e485d8caa12522cec85d23d616741b6836b07a2300a42ec85d18fe47ac6538be50349329e270918290bb31fc27784e110ba1ae263fc6ab2651309e39991e48caf0c0c32b4c03a3ba090400c4bcb82da2ae25d1c9df139a25045aa89a6971b445c0c1893d134a264c5aac31d26752bb616f84ef15d92cfe34180da95db13ac00d40ab815202ac4e7459d8b3a13bc16f459d8b3a05f40bf9199159f2afc8ee824100292b0e0378014957f08fc0ec4abd86e6149c19d4ab98866149c8e14aa18e664c0a38bc4ef057e1af2329c2bd03320762325cd3718fe421a2cec59d06ae1c2c38b864b0ca61bd4311459d8e2e192c2ce86f50c512a767798f3704b23c7a38fc31b0e3d20567118bcb1c811c5e8ee83570e11192e40a8a9d0d72192c2bd91dd0c460d5c38b4a9d86ba477254ac7330a7a19e48f248158ca616741ae86b88caf0ae432b82728fdb0c8438d47a79a2a04fa0bcc3a702f11dbe24382fe8d3b16dc99b46178afe2f722ecc04f167e01422e4c25719710cee26a833a89ff10fc226807e891f13fc29e845c87cb16ec30b83e50bb102ee0188d79017600fc9e241098c6e2f7205dc0311af202c425f8d86806300c466e80b11b0e0dbc005800901ce442c67b4031806235c400580091aba33dc01f8bbf1b2636040b7817307d6042463640318062002467b4031891e337405d80b11b0e05bc0b985c90ad2161c2348d4d09e636040ef83ef0b76355c01845c981760e341f080b11b0e2b342bb8637264a368469d88431b01123e005800901ce350467b43e3a3ae052e2b48466817702ec6a6817d07c602c46c38489007e0dbc0b7817302da002c0048d5d19ee070c5e091f70346053c002807500d62a8205dc0b11b0e121c6cc84891a3211b40b8816f04ba02ec3b9814a87c702c46c384871b32122468c846d007e05c40b7857f0b0e36346a6825d01761dc43d393c72735052e6018d8081630f8c6bc80b1159d02ce2e08aec816300fc05987ed1ae202c468c836b02fe00145c680ed018e035c088814a816700fc05980b11a321fb46b8848f06d605fc00283e308a603b406280db01ae044426293950a0902ce0588d190fda35c4249848f08da2e341f1845302e205bc0b9816d0182030c55f8a951572131456085050892113c1988abd1586010c97485c90d3902c65c680b30eda205492c80b30ede1d6c3f68d71016235342c3817f06d605bc0b98f1d07c200cc66e921b24ad02ce0588d4d23de11b43f68d71014e02cc57040b1953a069c0b8816f04fa35ac12b8cd901612a765c68b55279a11b41f187ed1ae2114c0b8817303562e8c6cc858323ae004c00883c9098a2a725aac293034e06ac5aa4b8d87c635e42538d9d171a2fcc0d58ca71a32309c5aa8d4c984f2e341f18d79094e309c6ce4ca787c635e42538d9d171a0a4c608c49f19152e361f18acf1af1193627482de8167161c0b8816f02e6351c059824f08da30440cc838d002600443268a9496ab05c40b78b55030e329c0584b5584ae35aa2b7d3a1073d0f8e5c683e3007e036a1f1cb8d0fda35c424f803f01ae0f8c0a5cd3b029636021f1c3e3183e2d5411e816322e615bc93a43e38ada0f8c98b4b8d81da4f3c3f68d7124ea1fb46b883b9093e3464229817102de152456585831b3211dc5c653cf8fda49ec6b8414b82de05b4284814b10dd4f360b8816f171b2e3405953cb87de2eaa9e2c3a1199e1d9c16f48a78b82103457647ed807e229c6bc87ed278a11b42398d99159e2aae07680cb04da099c55553c5807e1fb4645849f08b2205488f87ed01da))) (q (ReplayFast.packedGroup 6 0x1b6c9d882df0882145c07f8e5323d629dc50b8a890a4e132418987391565128624e91cd07ea0004250834b06ae1c0406c84ef0bf240fc16f83a10886286c03e8426894347341fa849d0942000447284d100fa110c5aa86ab05bd2d5638583f4956313bc06c44a189424cf2472c49d239a40fc1d047ed94d619542a5c0bf09311346213849c8097012c0f544a188821674354870a893b05f48e683f50cae46642bb86910ce200042b986c123da127437782fd06460b5c07f80d909de0b7c2a58611010a13445d1816d2066394c52b89c317fa0c74033815d24a61e7c250898305421fb469689a5171a33cc9da47ed8542295c4e18067063a15cc308817d11c231f41298e7e894315cc308832305ba08640be8ab1267e269447082eb1a0e128473f44d1800202142b9861106460b748f6817d12ae25544b0894f128214cc49f84d117fa0c7c2f7893b15624cfc11e893d12b622e4175817300be23941288e7e8a9705fc00083d7051201fc34b821089a3253c4b08429043224fc18f85ef0e3622b43a8922b09a222e402f808c89a3090460e8d1f12b512762bb8691052212721f8d19902fe05f40ec858b0b4a0fc44ad44a184a21f6a24ec3f50db605f48e68657233215dc348867102fe1b0424e84d102da40cc2a590fd0e660c843f688af1fd61e7c0b08057278608446c68ba306120b7410c91ef16aa28142508970a3df26ac2508964a1fb19c4000817d142e295c4ef893913060c4c1718309054231f46968289138602145c680671ced31f652b816d02fe1a5c544903524a6058402b80670422270a2a5c4d107ea47348cc85770d220004360854b14ae24e418482dd267e08c434b88e113860214548c0671d3d152e81985770d2219c472983210fda03fc457879f02c2015c1be8d8d172a2e22268c17d239a0fd432b91990aee1a4433880010d82047c4aa89611222253c4a083150a7a0c2438d82dd1fd6134449d933f046208f434b808511c224fc45c805f1d3d134610c8733062a00fc250449d8aee1a4406c83f50db619c400086c109a2127463e853d1522152c338817f0d820c843f68101115e28143cf8b5502c226ac02b93c304212a46360867118fa14f426880d90aee1a440008e530a97047c18a871b115a1d444a7817f0002004c007893b117201fc218822927860844046805f127d127633883f50db647348cc86c109a203642778a7712c2285c52b853f06260b9c080854b0a9a13246418a6b014e195498383cb0939152e36d8a1702020c4c53b853f02ba1e6c4148671072e12ba268c4d114ee258450b8a57145a14fc18981010722132c0ae84af10521e6a268c4d118fa152c4ff8a91129131f64aa8a0b15230404729454b8002132c2a5811f129e0c541c88c7d0e35152e2658e530fda04044558a0510524b421fad1cd0aee1a4433885730d821b9c372832301b213bc1fa93b11522046c2b184d121fa152c5158a7512be2954265839118fa1fb287ec911125a134486a89230fda132c63e411b8236460a268c54709a1152e54891cd01b213bc1fa93b10ce21b04298856321fa13462a5853d0a82134451050fda39a15cc2bb86e70d220c8c8cc80d909de0fd49d885630a6205bc54887330ce205fc3608fe71ca60c843f688a9115e22643cf86d302c218e402b86bf278603fc16b924106ae015c2b6817f1b3e4ad494f85af16aa016c00688cc9fcf25544a78f7912912a462b985770dca473434886e70646036427783f5276219c453b89611522295c29f816d0e6a3f9c16b924106ae0bec4d289390a623de451685d31512168c9894f7989960e442168f789fcf1cd49d88a570236158c16f8939145a10a429884cb07223de687e87e287eb15dc34885730dce0c8c37286710d8243dc1fa835705ae03fc8f58fe71ca63de28f5c94d1482394e81983211ca50fd62b991cd233215dc37386e507ea47ba2fdc5d50bae2a121fac5770d2215cc373832307ea17840bf820f239a466406c84ef02fa0b7c2fd81d90c4a238421f8a4988860062470d2050e9b4dfc2f785eb15111346524894f09a2295a2fdca9301b21aa439e44d189961d321fac573239a46642bb86e70dca1a4419190f701b213bc00086c107ea13442fd851315260b5c17d805311c21afc39ecb950e79286e30d91ea91c315cc2bb86e70d220c8c372851305ae0d5c8e6919901b213bc16f8a930ce205fc000817d1bf6121c0ec8a1b041e307400c807d207e486c470893f117e01744d848e191c2016c02f894ea43738241fb8ebc91c322e44708b5522f130760438443089a45e44a48a2d16aa26b250dca1b183a47aa8e7c5d71455470e0be8b608bf717ec2b68389239a03642779119878a0b7a7e4c9a30baa2a122fdd1cd0ae615dc373869101b213bc2b6817d0bf62e5462791188bf747342b985770dce1a4419191990dca036427786bf243617ec78fc2d30a2d17ee27791990d7e15b416e925705be0f342d744d1a33215dc2b6857302fa167c4a6898f147e40cc17991c30c7217ec5b08f1e87eb3f241d2856d0712473406c84ef07ea2e5424e43f5a39a15dc34891990ae61b9c06c84ef0d7e473c2b683a507121b9433886c108ce486c2d781a124ae0da459d800d20c20fd451d843709a10fd61b983f514d60c7c4da525789de46640ea86bea43747bc31082dea3df196428b51cf874a) (q (ReplayFast.packedGroup 6 0x4724450833912ba1f9c4a0433982ba0ce41898cd70dfd1766294852d146515362ac85770ada00040be8517024a02fc649849885cf094437086d501be05fc19780d905620a5434187d507ea06f43608453265a2a4c173854d0bb2244449b816d0a7e24d439b8559085205fc0be84ab104a21fc3f387e3123614b40608361124a158c2248d892739176606c85770ada00040be80bf19260534590809f07f617622a6c001099a132c49a8a29017e113422285d902990b9e214895505ce2d1c29f8101062605743cc879b113220a4255854d099a132c6418a8d1452029c3698639078a2c825a3c16f085225744af8737099a14c41a9853b129e10f4558c441129a17444ad495582de25145098a150a7e1cdc266853106a51f56128817f0ce2037c7c380d88dfb08cc10641378c7604da287c17f0002083c108823300fd12960bf817d225506f60de83f5894a0b7a1f9c56d0b62112c38941bd84a205fc06f832f01b20ac414a8721077626e40de81f505a30fcc07341f580020fd20dec25101be0cbc0bf80d905620a5439083bb13722e543418a7312aa15dc2b6817d0d821bf450581bd01fe04044968b8914ea0c54649850e837b039c18e817d03ea274c138830104ee0b84181892d0c720b4453a81bd0da507d618e873702da0a9417182d10faa1f443cf87db03ea056a37eca730aee15b40be86d7189e29d4333850f93a618f46428fc0877705fc1dd820e87eb026403e43f3a4e23a4a1ddc0a302fe0004108823109fe006218ac5770ada05f41808271191e09ca163c00105ee3d5409382d684a30c541dd8a7706420fcc2879033058e15dc2b9817d01ce0a0c4f680d905620fc437383f50dfa274c128893980163eda37ec17f05620a541a583f1141605f49d28f5504e2198449680a714b614ac857425182fe0b1c1dd850f07e6039c14189ed01b20ac414a834f06960fc46e689b9062a29dc190903302fa1b040f4825087770fcc287831520660b1c2bb817f0ae605f436080df1b9a036415883f1052a1b9c186834b069e0fd437e8ab10cae07a449c8b8d077626ac4d382e3168e03fc0808b95029e24621ddc251138e261c1728b4701fe04045aa891a84a3039c128825313162d1c07f8101172a053c48b425184a21ccc0b682eb04360eec3ed81f726f92e360be8fb7094e3eea49cd033142e26944ef82eb168e03fc0808b5512712ac606c83f520662a745588f5510620b8c5a380ff16ab2e540a74b4782ba4a441684ab1953a000409287ed020224e43398934953b285c3398a128fdb3d7c2538f628dfb05fc16380df01b20ac414a834f06960c342b9857707e21b9c6e683f3062a05b40be86c1265a119c54b8b3d0dfa1cdc3398a1713861fb4330930f106207a40a782e3054a269449c821b02022a0690387da8dfb0b1c2bb846701be05fc06c82b10ae60fc43738a97167a0a541a5831514261fb42bb846708da4cb498786fd029e24d40808f6110aa3d723f6c2c701b2037c0bf87ec91cb239412b82591e5923966f18ef0915305f454e8cf702fa095c54e483193be19cc4ed47ed85620a541a585730aee0fc439ec70b0dcd143e77e850e8db719cc33b89fa8d572a3c33c89f68a1f03641fa904889a303d416f44a581ea0362250c2b523851276227860888ff29dc535845515010fd61d084ed17410fce16383be877709441298aa0862b0c544a9896112aa14f416385770ae61b046e680df01b224fc13e82b109d20c7c1f886e70dde2cf4279895d0ce613345a388ab239220a4255905502fa116c40f87c704920a9435182591f850c5616385770ae60fcc18a83bb0ddd0fce16385770ae60eec37343f182fe38321ddc17f01b23c0406f431592aa13244b087330a7a000436086db023e0c541f8895d0ce62d1c45488ab115e465c41091c91fc6250406c830308da05f41dd82b7014e02f413989110c7205bc173852b107a050423f8429004e0fcc1b8840512990fc62bb846d08ce2554163817d0cae25041f880d90e2e03b41fa904d1f76095c78743f5894e11b494792a101da416423a8f0a87e3037c360896112aa14f400086db023e0c5438d88ad245622bc0be8657128246642648733058e05fc14a8dcd01b20d2c1a7893f09de13440f48fd1129e0fc42f7893b171a3efa163c57700021b043388691239a0fd424e84a112aa258429e8733094a254c26482c70db6047c18a871b115e2ac4268d3b105be253421484430a4e2f9445c42c78992258429e85770ae61b04377895705fa0c8c16b851f08aa03fc28782c710611296250896112aa14f424e83f5239a15dc3488671000215cc32a84e7094a1bbc69d82fd06460b5c24c8127017e0362252c4e70caa1ccc0be8657128215b400086c10db64ec408f903f05be25341c4831505c611042218b210e36256c45c80a7115222c41168173232e33d425282a3122202fc47344a1893a0fd48e686710af21b0406c84ef0d56134425093b10e7a29ac8ec80ff1ca51cf606c84ef2332195439e9306894319c42bb8691239a0fd4250832b01b213bc35584d1000215cc36086ef1a760bf416b80ff024e394c3f646ab88520b7a268c5770d2247348cc84a1065605b41fa86710ae61b0426886ef05fa0b5c14480ff1ca629dc5408a890992147c39c92fc89a315dc2368467239a0364277903302da12741fa86710d82) (ReplayFast.packedGroup 6 0x40ea3eac43d147610fc2b68389150615642bb817f02fa07646e280ed046e0d844178df9133e2764530802d0c7e2052254c7990ab21af40bf82950bc215cc0be84a913ee23743f1860d137e10f421f87d5145221844bf823703b12186116819d053606ea3f1c17f041a13f411887d5088a00623eac9a10baa28f23ccc17f0ae6110c37e860c8953156435e817f0ae605f4254858f0b1a1e646bd81d9046e08c44c6860d087a175450c479982fe15cc21f84450c1a083427e823112c617544b744a98ab21af478e817f052a1784214856d0ae605f43cc88c302e63194431922b23921f54306843d087e0e244f289e309520a9415489c512d2076407683608953133435386a50c7212544f5852706e620e425490b88fab13340bf817d041a4e9c27e8231131225a41548c370d4e18e413989c503063f942538fd68f3319dc84843539e3a036c2f0817f02fa27b45398a71053e0d4c4bb81d9046e03b4009800d043208c44cc8361144223544dc89d30b1a05cc632831705d6464a1a9c29f14e2178421485730b1e08ac30c83530c1a26e421f819d037628821a9c86b027a0cd40bf820d09fa08cc4cc88d506a6282c19fc30f067d0d4e36b85d314e90a162ac86bd02fe04f419a8295225a1784667817d00ae106c04d81d905ba0b843ca8c5d00de1e641428a7312ee29c43ef88d4850b3c743ea835313ee294454188dd0a761f8c3b1817304560a6c52884290b2228a42228a3d106e1f8414280e6906f1d44408808b07de104a3f1c76301ce05cc115829b02fa06c47e68be10502344a1a9c4290fc60d4c3ef8a4e8fc70aa40bf88c311b619dc2c7822b1bce40ec91c90b086a710a41a984450fc61f7c51247e384520e442f1435386a61f7c51d435382e614ec266842908561f8c36a851708a60d4c33b89f50ba227e21a9c4cd06a612ac2968825150a21fc61b47e394f21f7e2c787628fab3c74214896912fe25c44be88bb099a19dc29d81730faa11144b785d1130210ac36a8978885710ac290928c8fab25b46bd839121b91e660b1813c8f2b106c00085730102113c306409b88360004101809b01011d5653888d514ea3194496886111321b4a2ecc61b0ada155e1e685aa8aa305fc0008231269608322a6c231041d152e2a5893f00be22e22a5c06700ba22fa1ddd19902fe05f41dd44f9889e46640bf817d05ce1d4c55f43bb8b4a2afa19cc943127e0c4e0ce80e685cf113c163c44b003109461c88c2a837b15cc39182dd0c3e028c306843f003104f63ea83f5199e156421481bd04a215dc2b6817f0ae61b0406f80d9065e0ac414a87210d060b9c23583130dda0ce416387350cce04f44ab8a7d13aa05b429f84cd0fce0a9431e888910ce20f449785290a96297209ec559085205fc00085330a460eec09e84cd0992176427c84ff089a1e2c10888dd24a6312c4df413d82da148c29987350aae20dc97e8795239213e43f389cf0932029c05f891b05ea04f227cc52314ca276c24c82ef014e02fc09e8934877725744a084cd05de1f9c31e92188627000419786c10dae0c4c2218427077601f2189c551000204b4214850f010a0c4c227844b1a5a014427c89571496288c46b8a3913360e4402e802d1c0d13e600080850eaa13e44ae894d1292253c45c87370a4205cc7bc44f98bb213e439b8a131ae6041c6a143138eaa000409684290a9a113418984cd14fa257450989bf14a228f4541810707a617ac7c943139e3a0004042812d0f32255c5068a4b14f2235c4dd8a39062617ac02e8ec31db22b5c2938c2c8f33000404284f9129a253c4ad88b9127e0f4c328c5eb00be3b422a6cf1d000202143aa812d0bb219442a684f9129a25244a7895b127e14841e985eb1ba23de227cc16d09f2281451881070626148455944f982da13e44d589af020e1f7a328c001010a29f44ae89bf09f229422a8c429087a111422384491b12143c2a885d9899a132c51445519e3a00040428755025a176453e895d0aa229422ecc001010a1d54096854d0bb225244a7895b117224fc2c6839100be3b122ecc551140a23344d88a4f143a041c02d858d1cdd154627c89ab117e041c02e8b1c89f305b418e80670aa22c7427d84f91d9915364ab8a4b144629e42ec89ba8673156421485770ada15cc3768a7f151a0b1c2998737099a199c19c843d088a111c28787e28673257c0b6856d147e148497e8a69092a126469b850f14aa19444e042e784a2037c0bf832f01b20ac414a86830e421f541fa81bd00021b0436a86e105ce15343cc8339025e20a609285168f331e642ac84290ac610f422384490a1e1d5478e87e3156205b44aa882914ca22845284ab192a622e429481731fcd20a60b68955105229844508a4e92ab287c4d68a1d118e14a46ce482982da163441489b5136222862948f78905305b418e91db148a2334294805b0aa11f8e4af8a8d1456295454289c10bb316348ed43398f32037c06c82b108520ce44af8a69126e2a3451f816d0a7e149c18a8737106e27748e48fe286731e6419c853f15621d5219cc0df01b20ac4214833901fe145a1a1c73513b6273c4a089c90c762f2a19cc5770ada1994000817d06720c548d5812500a6325c48b43398bb20ce40b6834312ba254c4a087e70c7648623ccc4cd099229923aac53f0a76253a19cc7350bb2155c41b883d0eaa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x233446384cb075d023e047822d043e26f209cc139027e3492411c8b7124e24cc48c805f0bd61d8a369c0192332333c2ac80010432075411b83610d7e0134411863902e61f543aa873510721e9c29886d3005222644cc898d0a7620d241cc17d122e435492a47c982fe083c1088d2104624b04167475582fa29d44d18285145519de044813d0aee19dc27c868e8cef033c0f345e38aee4e8a2cfc5770ada15cc4c691cf0b3d134e11f82e6859f05f44bb896312e20a144b641e7889e112c00b409b82fe08d41074089827a0cd4896808908c2026c22587d305cd026e044919901360d541ae817d03ce07a44d041e78112466404d8a830cee04f419a912d08c217842ea8a3d0eaa11146328a290fa6347c6bd409b8cee05cc04491991e3a04f419a912d08c20d541ae8429000205f42f1886924561d3c42f83e11116015c20d88970136133499692c50daa07a402881511e6e20e204dc0890cee178c434874f10be222c02b8897027a44b420d83e12456466478e833508c2026c1aa835d0ab210a400084d303ce009c028838b03b61f220f3c3e102e605f40f3870b059e14b441cc8390a76264c527802d0715225e1aa835d02fa29c41c58027005a079c4cc44d382fa133426d84d314e2241452d838b0932009c015802d017e079c48b488b827a0cd4896846101120d740bf8573041a183421f886b8fa60062077c0ef01b60ab4065485f8bc619dc044813d066a44b4230835506ba05f43aa885f03d2263a42fc8690e9e217c40785e1085215cc21e84450c1a43e402b888b0fa621ac4bb488b845202323aac8690e9e19dc09e8335225a118404d808906aa10a42b982250eaa10f43068c8921f121ae4b8841512d9219e08986ec8eab28ec38592b68bc719dc09e8335225a118404d808906aa0d742f0817d0bc629c4632858d144207a43858445133217ec51b45e38cee04f419a912d08c2026c044835506ba17840be87550bc607a44cf898f18ca11142c6898c8bc70d542f082250bc631942e9858d0e1628fc2228a2a8bc710a42b98a3b087a11143068a4f144a43e41c880570bc625f43e9c2bb002d1d56044813d066a44b4230809b06aa1d541aa835d02fa1f242e881e90e16268a3e4c35506ba05f40f4899e8eab1c2c2fd473b933e17444d14677811204f419a912d08c2026c1aa835d02fa19dc0f488bc8cef236c1aa85d30e16237a230c44f0f91026e0448355027a333c2b6800101361104223844b18ba08ec028838901020cfc1a0899910c628da1a0c341131a264c4c290d900be3a5a1a0c56d071215cc2bb817d24aa218c2cf839114610cfe0be88d5117a233446382858722495204dc6390112466414b835506ba04f489685e1085205f40f4809b11aa236c46e88bd099a089c142858f11760b8e1578754850b1684353409b813604f44528639011204f48968d230d8217840be835506ba07a4142817323323c7414b83410e761334230833f13ea28444cf89d90cee0b8c187822519610cfe142829723321cec2668f1d085208b43e986770d46221c445922b0c3216344338987067e271a433c22d02e60b344c582e3061e33d2166c2cd0baa2186501844513fd1f4e4b487558576036a39dcf1d13ee2a0c50989a1059a276a230c17d08c227d4508899f13b2091433b81831f991186266858f0d4e1184632428582e6466478e842914e2282c4cc822d05ca0a144e982cd13da0d0615782b123810b36172822d02e60c3c122873b0fa60b32142d19914e60a5c15682b513da25dc187858f2329026e04491990aee15b46918666811304f489685e1066a05fc3608295050a186c3e485d90c720d0460080db00ae106c04d82dd0e0221842c58429088a03b43aa8d17029a009c4118763011229c45278a250ec2203c20a482391b6237c2e988bc8eab1d5441188db116e237c46688c70e7205bc29886d30a76132c9bd48238ec624cc5428a4f144a14c436987351b310d0609e912d050a0cd430d817f0ada15cc1a0843d088a18342d7823102c608321a0c13d225a0a1419a861b0f9200040be83410fa20b741828d2a8fa308bc11b91b1087e46ea1a0c0ff027a44b414285d9066a186c3e486c123ce0d0408a81130d3615b4896861b0bb218e419a87c902fe0a54214821906ae036c7aa886102a62d8c05380bf104605cc3a487d110c700b467f4861879a1142411c8c31182231412fc2e304bd1f462aa89988e93279451d8a030e92272a2aac99f1336263c4ca87390a42208a1a0c13d225a0a142ec8639066a15541a045d98ab21aec2ec43418c3603fc09e87c90b16178421486c1059e0d046b187a70da6324444f924b11b50d0607f85590d82086419e834105ba19642ec830b19e21aec32d8b3b0dfe481c44b47c98ae6110c3cc806f0c19155600088a50daa04aa167ca85147e17544d1425f861e097c12287c90fa20b3a2a9c5530aaa12a23f1c9dd1ab2272a3eac9e7149e28144e687498e7212a618793b6850b05fc0be828506a7113c2258abf00310a160bf813d066a0a5414280db18024cb407f85590d7a44b466784290d823c741a98799095227d454188db053e19dc26681730faa2fb410684fd149e08c44cf853b12fa1f8c5128445147631c43a48a79022a24ca3f1c4cd0722164c61547d58ab21af4541817f0ae618344de843f144a1f544be819d0b26) (q (ReplayFast.packedGroup 6 0x1f5603d82108f9315b42d583890b2615dc345817f0f9240ec810902b074e28b451285e913591f262c985770d1605f43ea87c91f851f562b685ab0b2615dc34590908f9315b42d5800102fa06c46bd82bb182a08dc02887a7001649523d3c9a5133e17a44c246db999e05fc86f800b20811aae0bf832d2681164e2c986ab14e519ce221867711c20034226856d0b5619cc369c095211919ce2b685ab0aee1a2c4c1897f12ee35ec33990f08cef05fc198929c8ca315dc025868b027a47042a680da8b271b6c53b867513d915361969036823b05fc198854c812b02245418591145102262c785931449012e09e80890e4219dc0258683012a300406785e3023a4702142c2ab1aad04762b6817f02fa068408e844d047a489a08ec00117e2020204ac13d02c60252050c17d120a23e414288ec812b025409e808900960cd406785e3023a025409e813906120cd404485e305ba4cb402586830ab215dc2b6817d0ca202848f3814307f61c2c1388df88ca3025409e81390612022402580cf022a03fc34186770e4219c43608153014e333c2138f1d0e1618e42aa84450d32100a2aac03f0aaa241448588fd120e194447d4555a21a29cc52885551479155e05d8557147a20fc47d45578aae241448588fd120e19462668c708aaf20fc5398a510aab29f42678c7082df284c41f88f4812b022402586830cee15b42ab8094820b00043284095820a0254025813d02de1552328c6d50dae04aa2aac56d09530f141c443af922e261c05488ec820b0254044804b0d0619dc390813d0ab205fc000817d020a10fc222828d019e47040d081d901020d5c11b8c01265a0ebc38583ac875f15dc2b683af018a37e21d7c361018e19841d6402f848600bc48b4105812a012c082813c82df1114082c0cf002d03c606784a4812b19dc2b6808900961a0c22685ab027a033c8e082af0949012e09e8001012a1b5436b804b0256300404c813d066a000404a86d50dae012c0958c010aee11ac0be80890d1e195c8cc86770e421b0407881051a420c1c04082dd087e20d2082c30f02ee10f449388cd149e28144f38a4b139a05bc1128739020a12a2187c99f1312245c4c588bd130e266c39c822d061e05bc08293b682ef0004026812b02fa325c121817685eb28e42ea8a7882ef38cc7168e350a1245aa078c13d066a000404a86d50dae012c0958c010aee05f4044868f0cae466433b8721199e1564214817f080e02041078d2104620d5c96082f500320f3422286bf0c7203c492a81770487090c01483ae848722dc016892482ef38cc2058e3881e3266448b8d4f02de1552025c0950daa15dc0be80890d1e195c36b91990cee1c8409e8335199e05fc360830905ba086407882111802109c07f91f30e761ce40bb823905ea1d545fe804b04861b4c0b9874918e20f4c32889b9099226d2369c8c3048a2312121c9d31182272c4e784c902e631c2025c17d009505de66780890e4219dc04a86d702fa15dc347865701e21cec213813d180203fc19a817f0422466418482dd043215b43608243047a1b4c17a845123ae1d5438584030d5232dc0bb88c10fe6269c02f8dae8eab23340b987d482ef15b48eb817f04222ff43aa824513da230c4f189a902ee27aa3aac56d23ae231450589ab13fe281c0bbc05f072205da39dc427149e27d450889d9048a2ff2121d199066a0c2416e80a3048503c609e809502c603c217ac6550e1503c606d80ed171102562bb80890d1e4664390813d066a15cc07881391802036c17a809523061bb204ac5790eaa025439d47558af200042eb80510e77167c0a645d78af205fc000843d0102083c1ab814f0b3f02fc8ec42f5827a04e419a85770ae60c1416e82392482053c3768d171b92323209cc5770ae6045443340f18aee022434791990cee1c84338813d066a333c2ac856d000205f4360813903561cec0788d2103d6009c027844d088616bc6c986bf02de18e43d38a75150a28fc52a8a2b0e723cdc3c840f182720bd421f844301e10ebe01788ca85eb19dc09c873b05ea11341d6c0011046014c1d7402f992200bc45e42f58d8204f404486770aee1a3c09c873b0002014c0d59199199e15642b684510b5e1d5441c86bf05ea14c431c86ff113a1fec3d3809918024cb493b859f105e32541d68a3b0ba6263a1d6c5d721b20eb23d3c7a701fe0264600473b835604fe2228449003104e600081390aee022434791990cee1c84338813d066a333c39d843d088a11243e48081180203fc32c8219027e013441ac237003104fe667842902fa07ac41c833f02de1d5439a8531027e26644c9898d0f2314ec7bc413f82fa4954014813f1c651d560be81eb0eaa295209fc029027e1e443a8808b081a174c527473b80020be402985cf8b9e17ee2fd873a8da7004c06d41398cee000409c844d088a1b4a411c001009e173a09cc677000204e421e84430da7013c2e78001009e0ebe0be81eb1f9205f40f585fb0ba2267a09cc0890cee19c409c844901b600344be897712de25c44b689150e7214ec79b816f1ef104e6667813d066a022439087c90002020460080ff027a0004667833501121c8433b87c90102300499680db0aee1a3c8cc8559085205fc0be86c1003203b436982dd03b20b842c586a904ee1264185882303d6009c09c878f0f221fec3a8808f11aa) (ReplayFast.packedGroup 6 0x12c39091d500350d0602582df01120d048e684ef0d5a13ac25240ab87e602ac4784341827a012c16f8089067f4bd4176c17f112903de0bf85730c1208444708e171e050226044804b01ee0b7a167c9cf120224a41f982ed192a2d620f7c17d1e7a42cc12b8ff0826f05fc2ad817d19da06c41e78d3282431394077c64b139d038e4fb89f113ca1cdc63889e6811302241aa804b027a0b3c38581210272053c16f80db0bc603bc2728f7b003502261aa9199009604f42bb856d0112036c15682df067e0d0406d82ad01120d74025813d0d820b3c07185fd2565038e16f801b09ca0d5438584c702fa0d740f49199052e038c4c389db1236259c4ee89cf13b20bc42c7813681c746641aa870b02fa0d740f48297155a0fcc00a8071014a300401380ff0af2038c3bc9197227224d449989370c7a07ba2bcc90911da174c48642cf80960b7c06d82ad011246642bb856d059d0d0606d82ad0112466402585770ada0d04335835384860b7a1a0c13d06aa0d0499880db01120d748cc804b0aee15b42b9870b0242300416f85e325d60d4c2bc41378a5604da2bcc573158618321f9cdbf218e24021a0c0db051a012c09e919905be02241ae834d0ada05fc2b98163041a0d04397860d06a747741e785b08683012c09e919901b60b7c156808906aa15dc2b6833f82421c2c167c66b0487139400d4089855e036a025c089089e112c00b808909a6111c2b6844b0712113c220804b199e156409e857702fe000412182cf07e634b4385805106960c2419f802f06a6186c1078081019e05a4348932d0d7612541a08593144228dc52d83731c8d0d4e0bf817d06a50fce16782430112112c22784470882012c667813d0aee00042b9817d0dce1b9405083272386046c87b91a7009e00bc06785f91c621a442c987f31c86389412c8e4e859f090c0448441089e012c09e817f02fa0b3c05091a706a50b3e121808909a6113c223804b027a00046968701059e01443ea42cf888e113c11d802f000201442b984410aee05fc16e832d06621a4430880810c4a0b9c2d285931c56001c70542438112112c22784470882012c667813d0aee05fc000817d06ba0d548cc82b1057607a4345859307e6014416781210e161f540178e251c5606c4725412186aa0d342bb85730dce1b9409082d681e305f493040a18aee15cc37383270f9102260258ccf0ab204f42b6817d01121944121844d0892110c33b838911c215e432b80f10b5e003404c809f11d24cb436d80c510ba490c41c8867014202ac79886f71c29028605088fc90cf05fc0be8fd91f5d03c6025813d0112090c22691990ab215dc35e80f10d2115e6025813d048615dc2b986e70dca02647204243827a012c0448651233215642bb82430b161af4348832d019e15e43e4843f094915e6433813d0096156404491990486162c35f85770d7a1a4419680cf0ca2333c0bf93070e020b742bc81630422109c4454579809604f42bc85770ae64cc48ec86ee91170004470808102d2470436d8237009a00bc71c4867827a012c2ac80892332090c2c585770d7a1a44067844509491f262bb817f000215cc37386e50242390499880810b3f0d5c10742438486111421e813d0096022432891990ada00043e4859f009a207442f8d210b5e2384846485f8aee15cc36c82370dce0c1c16e481d82fa0d2c6dc459f888a10f4025813d0af215dc00085730db62074040816911d20d2c193814f0b3e1bba40ec13d00961b6c0448651233215642bb856d02fe15cc198820f023a0d5c2d7814f26621afc9878d6e8f93090c222813d009619443e4811d00311f2609e8ccf00961944121843d088a1f240be81eb067e0004040881d005220e436d8151069605a240ec8e1134a26644cf8993131a261429e822d21b2017c40e47c98032047432ac8e11c71090e09e804b011219448cc85590aee05f436086550d221af435d87c903d61f540178e3902fa333c0f5802f04864954214882311c210fc41a8a8914e2236c5128a3b13ea301c49987330a7a05cc26592d90a5e441241ac5d5148217a44d748238ce638cc2058a4f0ff7175451842438aee1a444d28999133e262433c8e4d0f4e179c3398992805f090c017898e8fab15dc2b986db02a21c0417d86e68f9315b4000817d00a2013c18286db03d20d3c11b822f02d216bc21f80808cab04f40678bf1027a012c328832d0caa3484000817d010205a469586db8aee15cc08a81130ddd1956044813d065a012c32885790aee05fc00085730db61f240408163041e0d5c8d286e70dde1c2c32a91d88f93000436d845100a204f4025865102fe05f410888e1079a439c7f686f71c911b6e09e80cf17e119ce0bf87d48ca305fc2b986508113012c09e817f0ae60224328c60b0c12106c198843f0886362c1064089809604f42bb868b0ca21aac2c9800102fa19cc36d87c911c20cc4690811d0e2602242228051078a1fec7f78e4b0dee43a23fdc00100a2185446d8a3b10c6267a2ebca510b1e293a044c13d009615dc34586510d56164c33986db0f92238408e8713066205fc10783571a420844667857308a230bc16b86ef0bae1fec4118d7b01122a3c2f38a82904705fc86e800b20751fee000804d124e233450e8a51149e264c014858d1c951f262bb868b0d56164c33986db199e05fc21e843f0f92))) (q (ReplayFast.packedGroup 6 0x157c068844b075a182419a80c304ee1a5c2bb86610daa11a41e3c3bd0989030e00885770ae64d540618731263a4ba437643ad802203442b980010abe15dc0be83ad0102059c0f788f726da4d54061873126350eb600880d10abe05f40b48c0106960d34050827302a209c433080c68683004406880010abe137c16f8445089605fc0be816502c60d040538817079a2ccc15a83a903b201449b682310c724d1c2628671075a0cfc88688ed11f600b4459433f8ae6183419f89be875b38c40048e028683058c0b280110002157c26f82df088a112c0bf817d06c208345b68051180a00bc1d685730c1a041432a433f82fa07ac52889a1150628f446e802d0bd638e2152c14318dd0a160be865b0cae04e406340ab87e602ac48d42518d021cba0f7c17f027b0cc4107413781aa0042044c00114d9012e20c839e802305fc09e804b01120b7c00884ef09d6036c19686ad0529004609e80890022193c176804b01274bd416f401180960b7c2638089027a15dc0be86c1067e19c40088453258a119c54b8f4709063f6c24084e7187209dc34593b3083e1b8402f809314e6276c6b9812191ca0484853409382fa09dc0498a7513a6282c3f382e90c7a220444c86ff0a5a0ff451b4093855605f413b8093026e1fcc0748c27095904de0be863d145629541c888e5024310d47e340938cde21fc4408825113212b425587f30a8e14ec8f086ff14a9017e0be8277120a242c47888f9121a23f431e839111ca429a008c13d0112012c16f833f0ce2017c263857706820cd460088830d1e033c00880a7024204dc272849104a207bc0498a2884a3017c09e8341066a15dc044804b05be0cfc441868f019e004406185730a2e1bb20f7c5790509030e16b82fb05ee0312049c17d012633bc0624093814e0c2406182dd02a2276c10c8093004e27f446e4137814e04f42bb808900960b7c19f88830d1e033c33884c70ada05f45b586390cca1b5438a8a7d14ca147c539853308aa04da090c0a7027a15dc044804b05be0cfc441868f019e19c4263856d02fa241409084e516d6240431c86650daa241c29984550a3e04de255847d1042209a090c335019e15b400d84a503aa16ac98082dc802304f41a0805f0aee022402582df067e220c34780cf180219c426381210022241448582a5026e23e400b84a500e2162c47e842d04a104de485824f00ae15dc2b684e5120219ac7f1863f110e07bc3a8813703422f1447789090bd623f40388be1116504de2728901049e15b42bb866b11d60f2409b4011849e04f402f85770112012c16f833f11061a3c0678c0100ae19c4263856d05460f1c278866b00220f3c1e4801501d2025c9328c230c9622245308a65186e25ca008cbc50546131c0bf817d00220f3c07481d90ef21df49328357046e465c3a88889029e0fcc23d8fe314c22f84468447b94ca24d446e89a10a5611ea1e3c57705be0cfc441868f019e15b4272801b094a075444a4121827a0d042bb808900960b7c19f88830d1e033c33884c70242222c27283c713b623c415580e924ca222435285798b1612921e3c04b05be139409e857701120cfc441868f019e19c4263856d02fa3314138827706c20c0c31c889d0b620f1c2bc889f13422a0c2e98a8c913f34fc337489d8ada05fc0be889783b2225631385aa8d3f34fc34f488b8cee273a090c46d011204f402582df067e0d0444186770aee1a3c06784f10ada19ac1e48120910713bc59f46ad8d5a129202fc13d02c6012c02f8421009620e659782de8cef15dc2b6817d04ee09c438086648c4b05cc0b888b280bf04f40b1805e8c470c2409c4557800208e411780808aab1c0466e405f80960b7c07a813d06820cd4025808902fe036c14a87210c4a15541e3858b00be029c1b08626878f012c311405f809602241a0813d02fe0cd406d82950ce21c8434186250aaa20e410891ed05be19dc4418a7300be13c46b984911e56085c72b405f827a0d0406d817f01120cd414a86830d82012c33887210c4a155441c888314a229cc10886770c724cb407f82df0aee15b4272866514ca2d9431393b3078e090453e83fd11ba11542ab805f1a05220e31c867100960b7c26385770ada1a7c142887f120a23f4412853b095612bc1c888f909ca199448093b308aa241a41cc17d26da189a33bc9bf050a23ba328c1f701cd1556312817f0682022409e833501b60a54341804b05be15b40be855504ee19445b54555827a0d0406d817f01120cd414a86831e3a189433880ff009615dc2b6817d0d8218e433b8665020a4ecc36b830904e2029c44d84010aa919de0bf8335052a1a0c16f856d0ca31394328462582fe0d04044813d066a036c14a868300960b7c2bb856d0002189433588830922199c38084e507fa041490e82dd16de1942312c17f0682022409e833501b60a5439082110d0619c48f6932d00960b7c263817d0c4a13940658677107202b452289b514c22ff42f581ef04b2096c77a40ad9116294447e863f015a3c52445c17d17fa22a4472888b03de11dc12c8ef4911705f4208840b15fa39ea41ccf1d13a6276c47889cf139a276415581710a7610bc10a891b022a27543e4c51f25f919de5e28015079e09042514625827a0d0406d817f01120cd414a86830ada1894328c5ab0949189609e834101b605fc0448335052a) (q (ReplayFast.packedGroup 6 0x4ec07288fb1216238c4788901015e23e209dc77924ca465c444813b123624d49868928864f02840c9834103de05fc2b986f90c2234b447083c6859f004426e856d09be475c16742cd8022137c27184e10ab207bc0c980a10ada15cc65c8169180218441a6834f112a12920f7c0110142064c0f740e3802202840c980e303df110c0b7c2df0972108209cc2df09c60eb2071c1ef0326028400885770ada15cc07181390df21bb419a80d102de0b7c2268449089e11841cf912d04a20be426080ad8b56205c25282b5018a199c3f1882f015a17ec519416f8142064c0f780e30df20cd41a0801101a215dc2b986ed0ab212ec397860d0482205c12f865881c7038c0508335002203440f7816f089e090440b82cd04bf075c8ee416f83de038c08286230326028419a834100221b5c2b9860d225a094433884bb09860b7c226832702a61c2c0518639014e064c00880d103de03fc09b86c1059a099c39d825f221a05bc2c688f884bf27dc509825f13b50c9e00880e3066a02840c983410ae6183489684bb02d7027c16f40e38ae607bc05085770dde038c16f809f0142064c227844d073e004406886db02fa05ac0518659102e0ad406280f7075e3bf492a40e38142064c2b985770dde0c9c1a0801101a2156407183ad814a08f440b434182fe1bf2071c1ef0db600442b985770dde0c9c06884dd018e137c2b68559159612ec27084c7000203fc09b817f0d821844167805301c6205c69683a911c202ac7918f3f05063c0a167c55907f907be0c985770ae605a460083270ddd064e008834109c6137c3508011068213742bb84e10ada064c33284b509be156456584e302fa0eb41aa8b6b04ee07bc16743ad80220d0426e84df0ada156456584b50aee13840c9866509c60eb40638177059f0b3c055817d1dda192c64289ce875b04e40a842cf818e05dc1f9419380220d041d683350142138c26e8193059e0fe404b82dc87f30c2418180c707e702ac783416b82fa0c1c0b542cf832600441a084e309c21374167867702c64d52071c8f302e2038a167c193075a1b5436b8011068212d426f84e309c2137409b80cb03de45ac055810509761294073858b07e60a0c4fb88f3138a27ac31f883e83270284008834109be15b42ac8acb075a1b540c984b509c6138426e84c70aee05f41aa829702d6205c15a80cb0cd607bc292864b059d0fce7738f350a123ce21d6c0a100e200441a084df073e15b427184e109ba01bc0bf85730c22205c04883ad0b5623842528355056a03e40a980ab078f3c0c0058f2a875b028404b834100e215cc03786110ab2189a1a0c0a1067f026416f42cd80020b7432c86230255028600880d101410a960bf8e011c0a0a0c7054285866a138412886811e7613120b7c16f107e23cc12f88f08143028400b41778aee15b40be80c70cca09da061c2831a890286050816302ca030c00880d1067e03141a082a50ae6157c26f82df088a112c2bb856d02fa07ac01781770c1a38e447081050e5e199c3f184c1098602b46a3849917fa29120bbc0110142058c0b280d102fe0834118881681430cfc05083410022137c16f844b054a3c7406180d10ae600042af844508520e9409b85770ada05f4360828526621bb43778c0100ae0204660870b005e0c3c3358e3302ee0bd4260848707e644b42f083f919fe279416689ca850b05fc0be835706aa0a1219fc0a1068215dc2b9833f02a24d34952433f8022034406183410142137c16f844b054a157c22281370d8203fc0b281630c461b6c089813902a61c2c1b3833f0d2e0f1a19fcf1d0c4a05fc397821109860cfc8f9873b075a1d243aa8c7109b623cc478855311e907be9a780cb0c46054a050c341054a030c00880d109be0b7c22285770ada028436a866703de0454398934e83df05f40f5802f018a07bc0558e0e83df117c67140a186820a94061801101a2137c16f844b0abe04dc2bb856d0ae61a3430480a103de0d5c3858ce50cd6031422f8df9076613121fcc62511ba22cc46688cb09b614d421543f3949e0f4c51d43ad844208b445f43418002004426f82df088a01440278305004e0a9406180d10c4a112c2af81370aee15b42b9817d0d8220740f482190aae08bc0b4860d01fe050c36d8115022604e439787490eaa46a426084c31bf247cc1b8853507a614841fc8511105a2032152c573000200442af84df05be1114225817d054a013c0288305103a07a42ab822f02d2183412886da854b00442b9855f09be0b7c222844b0aee05fc0be81eb054a0d5c1a0860901421c2c3ea802f1c722384108816326621bbc28b91f9075a208c92a43ad9326267c2f389a48683466400884df05be1a041e686bc854b05f48cc801101a205fc14241ef82fa07ac00884df05be1114225855f0ae618240f780a111c238e401786db06120542061c01101a205fc0be83412332030c1b0828589be0b7c40b83cd03b1030e000801109be0b7c222855f068246642258573054a01440688285075a030c3918608850b05f432b919900221be414292c8854b05f440e81eb16da33142ab82a502d10d061a0801109be0b7c222855f000205f41f98051103a2db42ab816887e70d0400880d10ae6157c26f82df089615dc2b6817d075a182419a80c304ee0fcc332873126564c721f9c17d0022137c16f83410ae6) (ReplayFast.packedGroup 6 0x39944e6810104e60c0449342859e3a0a144ad8a83133e27d44de816d0a860c6414f82e504363412142c17d0bd6261449f89bf13520b94113816d0a860c6414f824506921e044d3879f11de09dc0af80bd0202246211cca11135617ac50241bd80020284042801123324b244708e9e812b023c05080110ada038c0bb8239012a466427092c90d7e0cdc2d7823d05b9025611c8011011e02840718177008a08ec2b685ab026a02540de80e504a303c406b42398022023c05080e302ee0e7c02285770ada15cc0be834b06ae0d5411c830306021b9c12885ab182a0254142844905be138c00d4285800205f4029908d0ca226144d8841124a908e61aa8011011e02840718177026a01142b680e50472138435f85af0477003406b423986aa0d5c2b6817d0b56305404a81bd837a07be328908c837b05f44d59117048a3f2a047c0010142021402280110ada05f404781bd03de238419486d704a20b5c1ab835505f6014c11c87b30b56305404a8e9d0ca24a7a11cc00100a6021411c41ef800202140f78053016a08e6071802f1c0507be00082fb165a0b5c0a8834d00a2470c22782df09ba2a8a0dec08f014200440b5817d0892111422388e10652094416b8d8900320d5c1aa8c14811f023c00080a1010a004474f80e3089205ae16f80fb89c6035a072c9a7139a019c4a0408f811e0004050808501ca1c2c00080a1010a023c2b980e505ae0d348e18329008a00442bb86e50a2e1cc407d8b2d02a2032c02884e302d503ee2b6800100a638e406b84c1005e003494180b50b5e03ea072c045014215b4000835706aa0bf417d80531c7200bc05280b50ab2035c00685af155a1afc369408f808a02840de835705f6039404741bd8022028402282d7069a0d3c8e181bd03de03940508045011e02fc06b41ef8002011406680cb02a203940078050837b137c0a78563011f000404280530f66038c0178e08808b0044047804502ef137c22682de8283003c06b41359286279c03389a8808b028409a801b008a02bc2524135991a023c04f9221002103ee04a908c808b3234047809f0ada004402285ab0193138416f4045991a023c04f8239008a189a056cbfd05a226c2022cc8d011e0244056856d0022027c69682df09c216c40eb84e3008a13740bb80ab0aee19ac0248b3b01f6131c2c580270142207411d82f910be0b842fe80c9139a25044e589dd0a860d0a064c56d071205f406481351dde3c6c12c8f26819323e449180c9143d04d665681410f161e3c92991c9026a254c4da8a45140e019c2a1810118f104d61b98134815b05fc108860102fe02b4108413b92e2019c49d4135a61a28f208dca250bd62872047c011011e041627184df002d02be15780d6812b02546bd40ad8aee05fc2b984fd1de61c8c6968608811f05f40578d2d060e023c05693bd0ae605f430585f30fa207a2056c011015e34b42b6808f015a157c0be83070b5e08dc0f440ad811e162c05783071a5a02840bf800102fa01fc10880e3015a23847468eaf103a07a48d4835d046e04d414a8edf0506230c3b189f4815b023c0578d2d002215b405685ab103a0942056c2df079a023e050817f02fa023c11b81d9055e2ec2047c81d0276046c08282df0002323469080af1a5a0c1c00c8015015a23841d280a100fa009c008817f0d8210a41de80d3067206f43b0808f117e45e4461819d0a96251a0decfeb24a6055c4fd8a570a964cca056c001015a0b7c222804f036b03b40a74105820a004209dc0af1a5a0284008817f000215cc09d819309fa04143064193a3ca01fa09dc0af1a5a00442b98723020a182209bc1570e32257433a8942823702bc1838d2d191a009c0be88bb277a25f421d822d014224ec360896500b6022c3b08feb24a6046c36b86d512d625e429c810717dd046e9c08157130504162af8018815f3234000817d05be02bc2238b6f25c502be16f80a1002205fc0008573103a02bc072843d00fe13f430681052332094442f8018820b05fc0be8d89003208dc3e981d8815f323440e82df0852009c0508011000205f4027830503d208641ae8237045e041407b8251062a02ba07bc5770ae61b9408d86e6815f03dc000807d0aee15b43898667015e04dc0da8193147a272c2c7813a836b3c744ad8a8311b62764542816d063a0aa404582ef1a25064e2bb856d0cce06d409d858f0ba22a3209dc17d1d5a39f412c8edc815f15dc2b686670a9602bc3288137937a27042e889ae815f1c4c00c855f015d0416000817d191a013c18281e9045e08dc1ae82df0ae606f430540f7930225bc2e8897c81cb1efc00840e38a96253c466805b136102be0bf817d139a175c8078fec815b028400086d70daa04b2050c17d015e07ac0f780a10022064c0578139089211341cf8559016a038c2bb856d01ca144c08a84c501a21a5c07b8105050a02b207bc0a10326004407181ef015e039409c8559089a0e7c2898165068202d4262869701a20454224856d071204dc2bb817d0df223843468e390cae217406280ab10ce1bdc79840e5816a05f40b48c010e6203441a5834d269e4d5413880ab01ed02be050816b004e07bc0718193014200442b680010ae6156426384dd09c2138c26f91d7073e0b3407f8115018e059425d8341059e014c11c8817075202ac19381050e5e2cec30691dd0b16)))) (q (q (ReplayFast.packedGroup 6 0x410c3058305864a3d4a177c08f0052011405080110e461c8417782de85f313749a8416b802205ac12884e30ae615dc37380a1011e0bc406b82f3a06e0d2c38542f1802213846128028827304e400b4251811e00a4050817f02fa0b7c128834b06ae0d541678a1b03b105ae050808f0052011400887230e4240dc0b582ef800215cc167835d0c3e08c411e85d90c1a01342af843d094a00bc0768e0e859f40dc5d882cd82fe05f42ec81d881ef1cd439b8a8c811f004404784df0abe00a402280a102fe00042b982df088a13fc225860d274e1c2c2fd898f256e28ea055c6411b65023e0508011011e05ac055834f050a00a2055c029002202ac27180f706960b7c142c01905ce02643cc40f7802202ac27180f705ba0b7c01487230ae6094419282738c160896220861081ef03cc055c08f0449025618480f6811f2aec0084029802200a404782af0562205a047c011005230a4047827d093e15dc0bf8573012a0d3c1ab829501a612ec260827305861c2c07b86e5018a13cc24c80ab1e1e459c783427380520044614809506ae09462bb85730e79025601485770ae6025416e83230e79089e2a28160812b00a400880a10aee05fc000857306960a54260809505fa0c2441486ee812b05fc014834b052a004426085770ae61b9478f86e6811f00442bb817f0ae605f49b682ad274a2b1c139868906061b9a014c08f002200a40228001012a014422182df09c6089605080d681cb05fc0398210811f05f4112808f26da0392047c011008a00a404a808f044a089c2af856d071202842bb817f000215cc06280cd09c6125422f87a304a21bb4377870b0666167a128c17f064a167c16b423b9282261c48d89d5020633e2113cbfb005e157c2b6838902fa09dc1138239847233fc4e5423982fa351c40a825d1c41089e0178e0e844b023c0088029012a0114050816b088611040fa802f1c7203c40fcc985026b26f42ea89ae81e31944701408f81e215dc0bf857303f20754047801101e200a42af817d0ada04d4221844103f2156496680a1000201f400884c3084d088e49e805b117907e607880110052157c0be856d026a110c00b82bb02fe07641ab81bd81da054a09ac55f05be137427084e3002e08f45fd8895182a0d5415a80f902a503c600880290abe006440b8443244103962bb817f0ae6023e047820e817b0b7c25b841e812b02840088029087a05aa014c0a10aee15cc014850f011f0d2c3858ef280530114050800102fa021404780ff012a02f40788985127e26c44d488bf02da0c642a18431044a057c3ce92530ea2022c014891901ae03944d382eb05321f6c6868cfd04b233ca078c095011e028402286c101e20b0c000808504460502078c001010a05040de80ff024a03c407280d681e3271c4e68941026a261a072c30101e102f604a808f01fe00040508085008a004436080e5025a04942798177073e02b405e81f9028102f60be89a9135609144d38277060209cc15a80bd102d07e60bb839f15ae05fc0de81f9044e251c8988e86844f2b5c11c41f9928626244f389e1026b150c1728ca281cb0284047809501fe0b4c0728297233207e4128813484473a84000808505a22b5c8a241f980020284042809502fa39dc0729199012a023c00080a1010a01140de8985127e26c44d48223137e445c17585430e6e0aec3c088ee837b0b4412c8ea0826b028402289a7139a25044e2898713b605b418c854304361cdc5f7879d24a61ee43ed82f313ba07e436b85ef13bd039604a808f01fe00040508085008a05fc8e18659047a090407281351d42050412c89d9139a27147118966828305f473b4135930a24fc4d889a9134e25944de816d0632150c14c82eb206a494c0af40e582fa39e41689117134d025600080a1010a00440718095015a05dc1cf4095814204d40478001010a05f404a82c3048a0494072827726da0c04078827302860ad46574095814204d4071808f008a025449f89b113560c64169823b044606f40a082970532470c07241bd930a0bac0de84a101c9088e02289850432088c113865912ca26f40eb84a2847702844d880e3002210442078177073e41a20dec985000202140be82f105d62464072827726da03c40a18cae8283028449f854302da00443608aa1138637cc36b86e10d0205dc4e089bb137e26b439a8523085a135c3f24095814204d404780450ca20c5c04a8141127a086c0de8313127506f602280a1127a038c360823d0cb20a5c8cc82bb056a257447380e50e6e05c426d82eb0fb647a47f591c9026e25846f986d70ce21f9c4af41418ca2028409a80e3011e01140338993028206f432c9199047615b40bf89710b5a06742eb9038837b1944071817f02fa08f49b6897101ca06740c18fae828302842b6844f048218a432c919903ae05042d84095837a2512047c0a1012a023c5d480e2837b019c502408f800202840428e93011e000405080851d3e06f4142893f135209144d38e650202246406b82a986020f62142c17d1d4239dc12c85b701ce05f473b9147047348cc0ce83aa837b05f44d58a050bda3a848a28e76812b023c00080a1010a011404a81bd059a0aa474f8239050a26c44f3824501ce27340ce82b512e10b3600080a1010a3a4a154c08f012a06f400080a1010a01140be8e9f04720a144a789e7048a) (q (ReplayFast.packedGroup 6 0x138c40b408f80220284044802909c215b42bb84dd0cd6199438084df0ab2138c2b9808f0b5616c457c823f23aa0b743918611051203ea047c817056a1292044c0450142000409a81010112023c16f844f089601441cf813b127a264c02e88bc811f0554044c2df020204d402b80890052011405080110aee15b40bf80010ae61b0404780950d2e182487c93a70e4608343cc8295027e111402891c1077a0f141e6871718aa02bc076802f0f460d8416b866b08be0c3c0be8c9719fe2d0449240af815e00a209fc101011e15cc304872301120a1209dc17d0012495209ac089002204d42af8a4905bd04d609a813b011f023c044804501420b7c09f8001269605fc10881f88277022409d4135826a05340aac44705bd053609a80890ae6182416f8723088a0a1209ac0a1000204d419f8192826b022416f80450ae6000417386090c1a1c8c1a080510269023e044857303e60404047860d02770b9c16f408f85be000405081f3020202140478089008a04fc0008b510ada12a4045410181120b7c0808010826b05f473b8e990dee380a047c1f301120284008808f05be0254080c55f149102562b9860d089e038a047c08f0ca2022402280a100020b7c04a8443087a014411180bb83be38e204ac0e7011e19440f9856d01c604ec226844f036216bc846408f8ca205f47df4089814202540f982df03ea011404780110ada00040be80890abe110c21e80510712022c11186511c72077c7df408b8282022c07881df131e0fbc1fb8eb881130404050809503e60b7c0fa8045011e00440008089074a05dc22280e300a2050404580f10bd6264c8bc802d1461022e76886f71c71022608080a1012a07cc16f81f5005201140478011093e0e7c09a80890baa05340f980e300ce11244a640898022127c05080450052023c04a82df020204d40f980890116038a044c011093e02840228029011e025416f8101026a0224045c4490ff5022604780a1012a07cc16f81f5129e0c741cf801100520114080849f026a02ec11086130852114446680890806009c04587610e9e494c434815b0472088430981f30ada162c2d581550c321a4c2f4867b1ead08e650e85770fa63a742c68a5109822aa20adc17f02fa13140aa87d302b6005c07681d901fe0d5c0a740bb873e088439c861303e60b7c0fa856d02fe05f41c491d722421a642248af101c6055405d87d3029a005c0ec894f119a2f840698361063a1d444f389cd05320bac3f04135873e35440f981f50ada24f44c6899300ce17ac7688ec7026a112445e816b1d7a475c890846d24d23b620b5c3a70ec504d62b68389131e0fa475e4101814202540f982df03ea011404780110ada00040808135178a11042278389073e038c028814102d6263c90d80f10dee3a620b5c14d1462218c466413583e607d42b6800112b6267c51d81350abe110c1c4805110c6236a09aca4f00ce2b740a6410183e607d45dc8447088a11240b58a4e812b011404a8985011e028416f81010892113c09a410183ea04045dc8445136205ae071839f029b3a5c74f840b1d31040645f89850ada000402889af0952218a04ac08f0052011405085770ada05fc000857302fa0844118820f06960d3477981d905be13fc0258099002e01fc9598eb1276216ac0288b3d0cae03b40a9802f1dfa0402047c0a1002215dc0bf80010ae605f4047809504e60b7c37383130886110421e860b046243e40ec855f008a000402880290e0215b40be8f3b002e16ac0aa8b3d0cae03b40a9802f1c060024080c17d24aa353c7094095811e028416f85730c1218440bf800102fa0c4c8d390f9157d023e05087230e420b7c0478bed0aa1023e16f817f0ae605f4047860d2362112c22787d3157d023e050801105be07d401480450e423dec391800102fa17f4221843d082e014426280d70576023c16e80ed0e02040401787a3029a383c92a80950dc20bdc11d80091bfe095c7024095814200043d18045012905364c4898504460a92080c02905f6053428986e2811f0114000805100520d5c04780af82a64d1c0a8408f86ae02847bd80d7008a000400880290d821e8c16b80ed011d025667c8ce9012a17ec4a640958202317a047c02f06ae0aec00080510aee15b40be827103aa2c3c335845f061e33e45a082f51222041c48f4029808a00442b680010ae605f4014808f012a029c13b80af04a205ac39082cf05be0d7411e823f059a0134306855f087a00bc1c4823884a302bc0478029014208c412882cf815e023c01480a10e461c8416782de82d7023c057802901420942057c08f0052028400884e302d602ba177c16d02e2239a057c01109c6028406b82f1011e15dc2b982af07e20bcc3734095815e0bbc04a808f00520284182825184e6094204ac34b01290c16385801109c6137417780af011e15dc2b986e50dce2d2c25080ca85df023c01480a10e423dec5d8801100521c840478f7b015e011405080fb059902ae0558db30c76276a166c0010ae60b7c2ec82cd0c3e0d5c118823d0c1a157c21e84a500a206f2057c08f0052028417780af02d71c847bd80d6815f028404782ef015e00a400880a1011e05ac177827309c2035c61283f084e700042b982df062609cc0bf83048627106c24e819285df05ac0478029014200440bf80010ae6138c177800d0326) (ReplayFast.packedGroup 6 0x138c16f85730c1a410c17341038002047c502801102fe08442ff8ca1066617845088681068215445098677118902c631d801104f2283450280010cb6047c2a1817f142e17ec190821121f20a242f089e1016222bc3cf81028163004413c8a0d009615dc0bf871d23361b0c33882830cea28542cd8a13016211a2081c17f274e0c840088279026e057402e8103118a247c007800d24ee053a33bc96b00ba1f7a337c01104f215dc330c46b0cbf17b4506465b802209e43008a0d0c7617b4322c57701a211aa31dc01104f215cc32286550c2218ec5028d610c02283484c907b0a1a3d9a32ac17f0ae6084401487ac8c7719142b9863b0c2217d2322c011180218fe06c87a101ad18ee025801101ce18fc16590811d4a487c31d463f9ec23994328863b881e26c2144c17f0ae608449d390f9051218222fdc01104f228142b989ab0c22358454845f5809600447b382cb213117b6008852b1a363db2295d3c10022347220bcf5913cd0dce4d889b9072226b20acc4ef01ad012e2f6801104f215dc2fa8efd0c02012c59890490aee11a426e801102fe05644468f210e4e0b4410889c313761b244d5404b8bea18048258efd0bda004413c817f0c7628342e986450abe0dcc02584170bf50dce2f6904b0c7617d430086450abe288c0088279141a101c31f856d15960b7c29584dd14ba0dcc42346459dfa004413c8601141a174c66788388bf70b4410889ba8beb00442fa851d2096039c00585ed002209e431d8a0d0a4f174c1cf852723d917d62fa85ed0c7e004413c85770c0211a42fd86450caa2814506850d07a63dc45018095073d19562bb846908da00442e98931073d19162bb938f214518fe2e0904a8c53004438145f58bea411a30cc56d003917d62f6801104f217d4300904b0c3218ec3148a0c8c77141c2868f728c5300440bf8ff3001649d42e946238016174a30cc5ed002215dc2b6817d17ba1dbc78382770c32188c4ea86c70e062772311cd391e0d18662f6801104f228344e3850d04ba3dd2300c0110a3517ee0bf92228beb05f47d940ad8ae6184405645ef91d203622f6c01120ad17ae3458b910d21177e117820f069607a2194c3290e591766165824a829712240a5838c83ef3a640fb8ff88baf113c04045d58022467a1f1c48907c5174e8248d8f1ebd16c622283d08767452464e4385876616c41c245bd87660e1c2d8c43d2535168e5b380cc8b3f06c41cd459d83e64aaa2bccb4f247515be0048e0087e7202c1f945578c6a2f722a9c3f706ed152e74d80071ff5151e84586f3210d14d6395820d0c2114b6833852ba3723d72293c4df2791010e02184fc8a4b380c0ef8e768383158c1cf41bf837e070416e426b837e07042c28ac504d60b721dbc3b72359148e04892f28a3f0fa42ef45138d764b9c8c54511846243d226ac5bb222104ce3878132899308f400b44b7a24e21f463344ad81da4b3c00d823d00d207641a682b50df60312251c56b252508ce00d801500d608cc3d944a1894e30fa24ec1c727511266545939288fb2ddc2b2447b80221bd222fc473072910d6236930a880b14248ba43f98b7619121f9c7f119990fb62658a9487b30ad4877404980924be20aec54302b90f1e0118084875f2e4c0d243ad8042498a14cc14d053102de93d849f08ee02da1d5c2bb17fd04ce2db813287370a0c0e24361808a00621adc4e3183d0d265b28c17073d0d1e2dd8ef68687130c93d426188ee197c42b849f0d260984951433f8a1236da19dcd9520c10ce65a991c4864f15f41cd430f8b764712182d2af1d290bde1f48dbd06ee11b41d28d4c85eb1aa46bb80e485e7199c33684e726a50bc62618b9501da23a2177c1f70be90bae0038e9485d318742d642d780ee05a2167c44b0b461672166c22f04662e02152c29301bd0a6693d83b927562b2a133c26701f1085626a821484e705c41a3425189921f2211dc29d06b508e617486c4844f15f46fe40ad884e02b2111c0a9169107e62dd83ec82b711dc6f040eb8b8203aa0abc5c117a902ae23680aa82ab16f48c7414d877215ba09fc0270ded04ee6188740826f0c841134135888e0ff2072c62d1bf502c62738b3c814318d49dd409589ca158a047c0b11b0d00c60188d78811318bc6fc40478d5218b42be8665060639aa022c1eb046e4b8a014c3310656035a008c56d0aee0044014808909ba1384271866b012a0114047802900220224270856d09be138c95f856d002e129407286010b55011600880890ada137c2ac8acb008a011c1fe89ae808f004404484e309ba13842b68577005219ac0238095a71219da023c0110112137402289b50a4e137c4d6837309c623bc27089bf055600a431c80a70675011604780290aee004404484e10ada137433287010142138c177866b008a137c2ac8acb098e18e40be86c1012a0ad413880a705f2005c252823d0b1616ac95982dd0bc217f41868047026e04d4191813b131e253451e8a411406086c0ab8737029904ee09d8a2d151e04fc535413b8e6604ec4a4898d145227fc0ab821b029b0aac17291be827704ec4ae8953027f0aac55e413b8e6615140ab8ab9115629948e482ab0d4d04de17788e711f22404571890f1ad623ea023c047080904d608092150eee49947f58889026e1a9c5474101853a0aac4fb40af855a0a5204ac0890022))) (q (ReplayFast.packedGroup 6 0x1e8450584cd016200b406c819d0f2a13420cec0810ce200b42f080b1002209e400086070bfe281403f8a11001a10bc4b58c370b1e168209bc0810ce200b42f080b100ae004413c857700021c34061868b01aa047c2a281368187020434280c2826f0c8472e40c3802215dc59880c282070b7c2238608818702c401683a3002209e404dc17f0a32329c506408d8e1a0204338802d0bc202c400882790ae607cc18f87950c22182c30082df141a14dc8cd88ab2392023481f83bb180502360088279005a02c43008a0d05be107404086710aee15b40008a130d16157c2718acb096627fc1ff87cf0ffa0e9c1a24081805a02c4025801104f215dc2b9817d0102181450b808d13561e54308831f05be01c42638601118a28340b9821f0136278406a82ed14162cc414b9199055a1f345098a9d0206271a04dc01104f202043028a17005a15cc0468611016218045068537135601c4462821f02e61e5416f84c7063e182c39985e1009605fc0be80e7050609fc0ce919b12d622ac45883bb047e472467a8a130d4a1a8c2c5825503b20ad44e3408d802209e404080b100f6281403788c50862015c000808d0d560bb42a683ff233225ac50982290ead02360088279010202c403d8a050c0a285c01685e100ae278404682df0ece27fc04d8a0b0e3e4d6c20a409b802209e40408605142e0c6c00080d101860ffa046c01104f202043028a17063602c403d8a0500de231421881730a8200b42b986090e66178402b844b088e27fc5018601141a148421583ed09b2282c06888f48103004413c8081142e328400882790102285c000811f005a02c44d5808500fa07d42fe85f30c022fa450884c7141a088429c801104f227844d5831d005a17840588057009600040b0879b0f3a491c3dc81fb04fe06744b5800d01d20ffa040c001002209e408f802d0bc202c402b85730e1a15141908081026e1e743cf87b9115e1c7404689ab010a07d4305860105be28343618a151a5a262c10d81fb0136282c06c84ef1539026e01680b105be004413c8601141a107425a8cde811b00040088279023e02c402b817f010202344f081370f36491c1958dcd052a034c8cc83ff1426136c609408d8002004413c870d005a02c42b986790cea282c50984e106260b7a040c001002209e408f83210a8a00b42f080b100ae3972016c0b1005a0234040824501bd0206008827901021c9c50b802d1416026c54e867923320bb44f0409b81020044393802d011a47b413c8a05141602c40b3809b072e437a04dca171ac2179c04d8a10810319c4046802d016215dc0ac86910d16091406780811972068400a4081802209e4058808d02b2285c0168a0b140a14ec02b8001135602046b0831f233622b4408841513fe113427582de82b30044000872d160e3682046c02d016200442bb808d04a63b5c3488dd70e5a0cd40fa815905bd094e0088279005a282c04689e10e4e285c33c83be82071cdc12c825319610236058810300e20cb4067808d206e0052046c01104f200b450580010206033c1ff84cf016201ec4d5832d0e5a285c18f853d00e2231410f80570aee19c476b903f13fe10e4046876104e63fac412871b0956114c27b85191419040e0088279005a02c42bb810305123b5c06c84ef111a180459880e719be2832144c17f24f9040e0088279005a02c42bb832b03ea03640818660848b0004042832b0a1d04763cf8136805b02c414482df0132004413c802d048a26ac058800100fe04740688816805b0a2416f801104f209144d58b07142e02c402b80010886110421e8673118a284408f802d07161d849298136805b280c0bf817d005a177c4c54289802209e412289ab160e285c00084e307fe0a244f0831b01850a260088279048a26ac1958288848b02c400081f3048a035404281f50abe3f4c20f428989c612ec81b881684e309c4335424583e602c40088279048a23d427180d103ea0b7a122c01104f2278418b80b10096038406b81670e5a285c06182df048a146c1418a0d077e13042f640c38096004413c84c7097212ec25a84dd09c2137c28c8619142627fc506867504760a240618f832192142c86242899f1e438428590d681870a741d380c2848b004413c8a1703e605fc28d8a0d0d0e35842f48a05088228420aec04b00223d8c165908a829f10dc2c6865c817f12ec14a40b1817e02c40a7816f0bdd053e05f8af50161041e0058f5e817f02fc0ae40c19dfa174a05fc04b002209e407380bf0c0214ac50682cb000e3a9205fc0110a3602c42bb8a9705be10f4008827902fa11a43228b41029e02fc083870701820aa415b8cc51ac5041e4e38941020e27520a7c04b002209e40be8de91f8a3ee42868a0c817f15dc234804b002209e412b8259029e0b2c506891f0a1a02fc786414f80223c64245909c816302c431d804b0022053c0ae82cb21023a942068d8f073e1ebc9e4415da246039a0a7c0110a36292c2f680110a36053c52580b1009615dc234846b1eda004400086c90d8e295c52a87a10e0e2b4412289cc829f292c058863b020e17b4322894e820700442bb8519152e0b7a058c0110a36000400882790cb6047c502863b02fa283433784e301621e8416f81031356019c0a787270e5a1a041a6834f02ba0f4c5018d890892111460a801882bb05fc0fb8ed0829f) (q (ReplayFast.packedGroup 6 0x4aa046c08d00221452046c08d023e024c16f80110e561c0c2bb8f4709662a5c24184f0817f001c76f40938aee02340af868d012602fc0b6807105be137c01684e302c619541df80710ae618440ac82d102020a0c073410180e200444f388f313ee27ec4f589e3085a040439b8541042a1fe448e409382be024a0b6c15f1592193406d415f817e047c0468161055e0ac41a9815e82c315dc0bf829501aa1a2a0afc0110aee15b41aa82ad0cd61c1205fc11f02ba023401680110aee15b40bf8001024a0c2438282df02be2b243358161055a02fa0b0c0fb02bf15dc345828901bd05760088d6c82b3270c4df86751351053e0b2802c823f00441a587088187238455b40ab88164e0a046c62902fe1d0a038c0c3011a02ac038919905be138406c80f181b61ab417640c3811a02ac56c40c186c20142055c07109de0b7c0168011000205f4220843d0886006405587f9008a479c2e740ab81da02ac000843d0886013c00c856d088201c4016801102fe15cc0be81eb005e02c4384834b06ae0bf432981250256058c98293a70c1638e407887a7106a26f2058c17d03d6173a055c001087a110c027844100e246640be8657198a173a038c0c10162030c12080710ab2023400d825f00e24494016811f02c64efa04dc0ab0136273a09bc57701aa1a2c2a6411f80e200b4008800101b2035c25d84b507e2145409640c3811a005c060c0f500e102c604680b1150e01c2058c56d011a16ac0388559005a00442b980f5224a005c25290ab055e035c06d816309761094302860a80e3023416f8443002e006415d856d011a00b403882df088216ac2218017087a03442bb80cf0d1e059400888b50b2600646e2817f02fa03040ec8237005e38f2038c08d01620b7c2218071003102c6046802d0ada0004058812505be110422185ab00320306046817f02fa076425283571b8a06f2058c08d002215b40bf817d05be110422185ab003207641a7835705b1023621f82df005a157c2768ba7224a4efa040c081011a026e0558db30c7a2992046c5770ada19ac065808582fa3c5482982571f8102064e989c7139e269c41889df13ba02ac1888529047101c622187d280df12c4446404b80220d341aa82d8805b012c058806f00f6039c016801100e2157c06c84ed001622342e94071805a0044058807100dd01ce95c80ca80df039c01680110016149a025c02d016215cc025806f0c1a17d40ac88e080df0044040806f0a3217b44dd406f805a039c058801100de00b4040815d00e600442bb85f50bd217940428519011a10fc81f82df1dae1394393847e811b0044073802d0742188a042c49f005a05742b2915f0bda1172040c0e7005a0044042407381ce00b400880730102021631180b1002215dc44684b11661020602586010bda29e2039c04b005a02c42b9860d149e17d40ac874c809700b402580810022039c8f68622809701cc01680b101ce0044025806f883a188a025c0b1009601bc04082df01ea00442bb8ed7005a039c06d82ed06ba32f494786228103039c01680b100960b7c00884b90c4501ce058804b000202141fa802d00220b7c26f80719fa60302037c3bb01622bb4025c0010882175a016c0b1002215dc016808100e201cc392804b0f2a0b7c25d88831169012e040802d00e61c94008827900e227842f080b100ae012c2bb85ff0406284439c808d116a466416e82e1013604dc03788c502e6030c08f896b05361f8414080e6823f05fc0be81d90b161d8a061c01104f202c404d806f118a020401680730aee01c4392808d116a220c16f81370c0e2814505853b0bfe284421785e100ae204441b841510c1026e0088279005a01cc3038a05011a282c29d80810aee01c439288b513c2178405880570002047c18c81610f3a204420a89ff09d613fc16f408d802209e401680730c0e28142ff8a11085e1ce4040807113c219c42f080b100ae00043408a13053e023408f807f02da150c18c817713fe140c26b887f1112203c929883d0826057c27d851b141902360088279010201cc01680b11abe376404d4073802209e403889e1010219c401685e1016215dc0008573142e1a443468733011a0c6c8cc89ab0406082c16e82e100e601bc068807b118a0ffc5028609233a0eec4b58625053a22c41148cf480e7004413c8a17011a26ac038857701021a3434884e113c20c6c338802d0bc202c402b8001023e064c2a2807323362814457879f266501c60408671005a17840588057002209e40008071067a030c509814f0f42035450b811f0a8a39720a7c071010200b400882790aee1a4c345814f1bae17f44d582211421053e0088279140a020401685770d261a2c50584cd00e219c42f080b100ae0004146814f13fe05c409b80d909fe13b416f4171843205fc2b9817d1356183410e896b0b4e076209bc02d0162004413c85ff00de284411688c480e30204338802d0bc2004413c800102fa04dc50b87a10d06282c509819d019e0ffc14680710c0e17fc5028a11085e19742c5858f0a2225aa038c4cd010200b433885e10162015c00882790f2a0b7c0388a05029e27fc7a385190cbd053e29d8391082a20ac257407182e21cdc0408671005a1784058801104f217f4038860114222314506843b029e09444ff84e5140d06760088279010204dc50b86831426) (ReplayFast.packedGroup 6 0x6862e081a0834b0e8424f93768343129c9ba419d8b821eaa0c6c3e9261105fe1f5923482fb1704969417387d62c5a0b8c001221639820b6d2330aca18c49ae416180163e420afc5c11ed9057625f809282b30fac96e41539eba3d44094810680df01bc1d04151801633ec7c6414f9eca33847af414d909a1d2c0058f8b1f1a458c7b841379eb63da41418137162105060d880f0827f18dc59541398c6e4b7a09bd13524fd04a66e08f60823f32a49ae8564823711dc12d916c822b4e642e341138b0a2da2080c001000a03b400f9397164e035a07bc84d24664de43a5883b08da44040c340f188e609645bc8ab481df06940d381f304fa06346ef812881d3059c03e401384de1a6400980c8803b00042c1836b01da0014249838d223a032c180801c81cf161c0a640e3877202c2064c493019502d60e9929516064bdc580806d0169030e12b8475249902fe96780bf24ed02c69679277016202fe11e82af03b102c600091d3015b12b48ff408d80020232052c0010c6a0dbc14985611a761a442bd86df0a35028e36f80e480d3012c1f1403980022e54076800519160cb400a93a5052a01a4062835d007232ba04dc4892719024e31893b880df01bc1cf408d8afa330a03bc4c326e60bc403b8b948117322c5ca832d05ae47b2042c00123a502061498b1280e306ac9b1406785be3c8456e405f881e1d12025c3c9223100fe390864f09ce17aa017c0011a8212745c9929305ba068c15b8232805b13a42728016803b01040a84011813a071c00a400f897e1192000c01d001e079c000804b007e01c400e8449089a0e7c0bf817d0132027c10888e11c72004473f813f1da10046003808a8003003c008801700020074222817d008a4702008c071009605fc0168383042200fc470800f003a004400b844523ce38e401787f90b9d00fe008872d066a00fa025c00f003a01c4016817f0ae618243068333007e058c1068231238100fe00780110c7d003e00e80710ae600fc0078445088e112400c804b0c1218341998550809700740078449007e01c4000807f02fe084407185590382111c040400f803a15b4254803f01e6012c000807101da00740bf805f09fe003c1de80670422038c040c0c3007e00b400880010e4e1cb41948291025a037c260851480cf01c4016801102fe00042b986090c1a4e9c19982d909fa04948f3815280bf01c42b9801d08a20264006805f0c121834199828480bf15b42d7807102fe0204182805f149e28744b8859103de3a7202fc0810ada16bc038839f00be02144b6893b074e019c74b408582fe01c41cf80851292046c0338e8d03620502042c3a70b223a5c033895a810305fc108856d0b5e01c41cf89b1137a26b44b2859100bf0ec402f90e7081a436a02fc411081e4332025c00100e20074016856d02fe05f422582e7089e0e2455f807f0c36084402280e323ce012a01fc07101a247b40168165019e058c00e857702fe03cc02f86910102083401f82dd010a164c38b84f9079a238404580071d8e3abc1418416811705fc74680092051021603891ed003a05fc000817d010a238422582e7089e111c55f8b1b0ed6022c328800706e640aa045c17d03d601c48f68ecb01160dca042c17f010902062bb8691003a01c40bf857309a6182410888e101021c5c2c98085817e4102040c01d014607545a6405f80e2007401680110aee05fc2b988b50e5a13e4230860d274e083427e8231050a11148f387090161012e292808b130900fe038802d002205fc2b981650a690076268801d2332032401f82df09d603c201fc01d0192036200ec03f010a012c146802d003a0b7c06a84f10aee0044196868b0e5a058c038817f0ae605f41e7805f159e183202fc34106fa005201fc01d010a0354025828d0ce20b7c26380710126023407b817d09ca017c13b83150c7200fc252858b01361a7c48288fd11f2243404088e2813703dc0388a51126a29cc5148a8d010314ec2988f7880bf0214016801d02c60cb402f8341002d017e0388085003a03542bb8011065a012c345872d0ae6183400d8071010a007406a91ed012602342b685770cce017c025828d0ce200b416f84c702c60cb407f817f02fa4cfc11f8abf002e162c0528027028e020409082a321aa03a4054922d2271020603887f3139a276c4e482ab085a30aa025c02d003a0b7c04280d502c6023403880110c0a1534176865500960ab41218080810b0074049808d00e200b400885770ada05f40b180db05be137425d84b90cca181413b8655013602b4073909a803b024c04685770ada05f406c8ac9003a0b7c3328277013612d40be8277010a03ba073c0e702fa09dc14180851389024e046802d0aee15b40be809302020454089866501964d845b54113805a024c080811515920362080c101005a024c0a2808d002215dc2b6800102fa04b40898605066a0b7c25d8c930bc60b745b584e5099200b40808001025a0044089860505be12ec2bb817d011a024c2b68c930bc6090c5b54113805a0404000812d029e024c0a18cab0226058409b835d195d044e16f802d0126050c06d8767027104060168093028a004408982d90646035a049c2df018e03140bf817d05f212442428093274a4bd2049c17d26da00b400885770002478c563851502550236008811f02ba00b4000808d0ff2))))) (q (q (q (ReplayFast.packedGroup 6 0x3b1412b831e8637001c18d82ec863f45843a583f286372dcc74b4245800e0bb476092d7000e0bb431b83151daa396475c8eab04ae0a0c5869147036216d4767808d0b963b4a0f3c637048a15fc6ea85c303ce121c24087c305be188495986ea844b170c390822526790c6678593af1e110c5696b8314862f127c5ca4315897a368c1ea8466862712fc07688e9097e2e52182c63706de0014545802505be0f3404f92ce85fb110421042f78e4218cc2e1873c85cf142422d916505cd0bd6187905885e341bc9d7906085db002c17640ad815a0012177c5c3048906362dd818c85db45ec0038e9906723a5a173d04920e22a9483942e5892a032a16bc47508e63cca168cf331a6a454a151c46d19490a7e005906a853b11cc9b3429ba0e2173482441c188da11542d141a588221da20b8c24f006d057e07a85ee826f11b409b414d83b63642094c2e5150103be2bc932f1bc103761dc927b073e127c203814c81870dac144829a817f02fc06e80c31ec23d045f981ab05260dac7ad85bb109a342c3a58ee1193a040470d40dd9ed605c47b080dd0252069406e80bf1ec2057c0618f411ec63d6c68580ef1dc1069606e8171017e3d840af80c31e82069400e856522be0a749bb84a71b763dc20d2c0dd0186054c7b14171817e3d8406e815f018605c40e08f41033a069414e41c18186160c0e0429d9dd2342c7bb41c183de030a0b8c0c325ae3d8a094c45302be1fb49ba8f6c81bb030c05f8f61025205c47b58f411eb603746a98ee081bb16ec7a080dd08a60a2434c8f67074a1fb47af87f5252d06761dc839f01da005c9c38443158105c67b08f411eb602fc06181711ed209641a341718b7605c46858ee082e3160c2dd869909260ed41c6910307c21d1c1ac8407038104a606180bf1ec23d8c5848f5b0b7603747a040ef89124e1a06ed0ff1ed1030e7ae812901ba03bc06180bf1ec2057c0b8815f029e33440e38fa082e347c4149850516fa03b477041618b7e053a094cf4101ba030c07780bf1ec204a404081610e42170c2dd8b5b23e23b841498b7e82c316ec0a78160825333447b085bb17e60a4c0d58b13029e48cc2cc8f9881bb030c05f80dd1ebd030e07781291e823d747b080bf02e2030c7d38f610a0e17042b2913122be0e5c9bb40c3894e06847bb922500123e8473a8bbf02be09f43cb8ef7018611b4127930b1dd105c605f8f61033a33847cd8b2902e106762dd84a70aca1fdc8af92370f2e4e2c22e846d09e608547b38f5b1ed206747b24215874e4d641e98364833b18bc2be81c91dee093c335866d0d6a1c0463f86e282e33e7c0e691b50339053e2059225072a115489841299ebe04a47ae41078a0e2112059c40f016503be7b180ef017e029626080a481df3d8408380ef1efa3e546e08ce11f1103be7b58f5d1ec2041c0a78f61017e041c10a80ef0b760dbc7a5856524164b4c7a2935f193605c470c40ef82be21343a5856524162cac25f92d50c620e947b480ef173a3d9c7708da715ee05a45ca42158c6e041c7b08f5d1656053a083cf5d042a041c05f829d1ed5091e3d487c5048e061a14ecf6102be3db47af856507d2461c4048bf526120a7473292ad1ecd0a76205859d0bed08565b98f6281df3db47b48f5b01de09645ae4107820e3d8a0cec0091ce5041e7ae81071ec105860048e70820f16ec09c40bf9ea202fc0834151881602ca0a6d269227e0f84236838681cb09fc89140bf81ca0d0c05f414187f60e22072c0bf1ec2054410a80e502c205047a18f851efe3dbc7c085c10362316412c82d682833d840ce814d05a23ddc7ce81411f4905860a880e5017e3d8431681611e863e147bf8f6f0b8206c49198c5910763b8c6c0829f26e20b9c1d28c4482c302fc10a815101ca3d8414e816105a20a8a0b0cf611b82058214ec4531ec21f34422419d88a63d847a787cd033a3d32072c151042a114c05f8f61053a3d0c3e78f850b823dbc0728f8104b22b9416bc565228e3b8c8af827d18224dda072c0e51f090b4648980b281cb17042b2910322be46343ee937708da127c8e380e50de21c345bd429d842a054405f8f6102be0a7445182d1214a0b5a14ecf6102be0a72173c4c31dad0b5e0e38f8c85a333ec7d24215817e08546c080a11ef90aae12b8248842b3d8c10a80be855318d426082f4842b3d8442d8854829b05842e0814c82a33d7410a8f411ec2054409482a3a4f216ec67088550fd248cc772846d229212348b0429f9bb20bc20a8c0bf042a3d8409481510b760a76919911f10a60bda000c00122950a6e0008ae685130004954428580022c9a08cc001023109fe000924e84e700045c2425f8002442a12ac0012579094e000932684a30004992424580024a02121c00122e5090600091f6847f000459b42398002223a11bc0010f2508a60009244844300046a040058002001210fc0010af5086692e9356842b02fc10a82191efa3d246b88f951ec2087c7cb80071bb239b210fc00107d206c430a87a505de38749278e6c8433041c05f86331655085610a8f7d025235c210acb73020d04de899838c817f04dc7a840ad817e02b20d2c5c1229e206c1dc81a483f711b495041f588da2b320a9c51b0edd04de7b58f4102a63d8409b8583020e07be93d83b9166a0e7a0f3c3850cf9071e2e08832837b03b4065846d0fb9) (q (ReplayFast.packedGroup 6 0x66c84482d1001604dc02a8f0f03ce41aa168c2d105af0db412042d182c6008c7948001172a47fc25d828d272607642888097812e01f209bc1b1047e08e412b8c510b3e1ea43b9813705ae002c869932d05a202fa16bc13700aa41da168c13f06de41cc12f8a9322e238c214dc5b5043d04de11f81b1026d097612f8e2e847f002c11f813f209108fe02a904c835f22341de839c826f16ec62c408d8a1216ec04640f18a12023609b8c2c80ab002c11c80550002008c078825d06d6097c14d806f035e0ee48d682d7047e023471c85bf062508fe11c8055036203c4037819b047e0c620d7c23f1e16007483882590b7606ba14dc0f100aa09740d8806f033641a41dc80e326e23c341cd907e84bb01bc078805520f2066c11f8f1101c641b211fc5bb062503de2df906d0746423202ac055047e38bc094827f0471015600582f500aa08e4042802305a1015612e82f5047e08e4718801f036203c412f840900aa02342ba80ed0d420e942dd80f705350976005823900de08fc12e906c80ab095c23a805485eb08fc11c8e3304fe0c7a11fc00b047e08e4190905906da090417a80be864308fc0f5806f20da370482f423f801608fc0d880f104720c8419dd05b20d246b41d18dd9074a127c83f8c3305060e6c2368b0d067312347864321847e416c680907a847f01bc83c41fb84be38da078c00b03f601bc11c904b2092413c11081b11c5a0c8433185b522fa0e8c11f849f01e2414a190d04b04720884716806f209e06c40cd83198772038c8d687a51e250b5e0cd80e28503142405f425d84fe38da0fdd047209608e449080bf0046021482441eb8b762fda03bc0770501079e03b808481e311dc43892a280df08e4037825101e201bc11c813180460002078c23900de03c401180850253002c82c40f183ce08e4037802302520014042800b01e202440f58131196d03c692a83e901e107ae01181431b5101ce0b180ed00e647fa0f3c00b047201bc011828082630f840ed80ed03d504a60058129047204c405c905d004e41ac6fb9295080e07ea098c129047201bc0f3808d04ba04c482c827f1c5d04c612b802308ea0c4c2df82d704fe0244098906f079e0bc60b1819285af38c46fb8e3884bb0d0482441e783ce411c82c8df7252a0f049479061080e127c2df8cc702c64dc427991fb25c241920f3c3eb03ce11d41bd87eb0fe21d1c3e3825d04ae43cc5f5425da09237dc94a917d1ac9079e7858df7252a3c4c2039384825304a403741318d424d5c07081ab17cd04a636080ff011e416c82590771b0604a478640b99c6a09fc8354055830e01543d483a50ee6303c350408d9e1609fc707406f801601bc04680bf0472079c834836b04be4a842368b090afe175431b8bdd03ce0dc41788e31063241c42df813104ba02e43b8914e811b002c046806f275e41aa037c00b00dd07ae0488c090d4103c620181eb132101be046823901e20b5c1e0806f20b90b9e12c81ae85af4164078c23901e2023416b82e71bee4a5413f8407083207ec33e846d0dd10b9e046823920d60dbc12f86370b1605c42ea8d7f24aa0fcc12c920e85af03c48248b73252a101c11c827f1bee02340fdd15d270638d20b8d06f1c6216fc0ac40f1811a41dc5b99068811b02fc04680f103f6002c2bf836b047205c423d83b7254211b417341fb801602341b58255017e03c40b8c37103f60bc2078c08d00160c82046c00b01e202fc11c808d02e10b4649080be811b02346fb84531a2102362e1862f011a067a0b8c17105a20cec82c42d18a120b442df87ab1b4a41c2168d06f212a09fc8bb83eb1c7105c63178171033f248482c41719b4a16d404640f1801608e40788df720d103c682d823906c238cc19c80bf047205c41aa9295078203c41a3808481e30b5c5bc8d970f8a1dd416880f1033e49fa1aac5cd21a105c60b8835486c309fc83443558c5e37b404690ce82e30d542db81df07ee48cc0b881ae86ab18bc834808d0b6a0d4e1898f0c868f01b49674345894e352a19cc0bf0672412a1a1c3eb22ed0ce64908338868309fc716433d893e0e9461a4339a08e4ebc194c00b20910c8e83282211c7907ee2df81fb25322d7a190d3af20d10c7e0059068862b002c7854281810a41a2122c4f3193d08e60058281000e091405f8e971d3a06c45a9884d0e96327411c8e0285030a0400393af1d2d06be42681af228d0c4e12b8c59033e451a140c00705da0a0474a800b048a02fc1898e9725e23a6a189c245017e0c4c8c0819b1d2e380c74e836d07d606c45f58e51015a0e940ef922e8503001c74a828100163a5c5b98e9a8503460412280bf00160a04189c021010a3a5a140ce971b9e0c4c72841af8e96067c0c341ad81da497a094c25708ea0a043d487c518a206240d781ad02510a06905915f06f60de422c831508b504a6124824b050204a218dcbdb25f6226a18ac5330a42132c219875c86274a541e092cf197e49da182c4751b690bde2e186330e4236b417b42ed800e3a620bac40b02e90916005800705da03fc1228305062603fc7548ec5036203b42f784c11d960a0c586824f04b2032c2458ec8860b0bb407f8304848b0bb4003824525ae3a5a122c00705da18dc1228eb71caa3a9c18a82571d7e0a0c12487bd16e645246e98eba848b0c6c00382ed048a04fc31b8ea91cae) (ReplayFast.packedGroup 6 0x47b42039285080e070c0d3827d227e451c12383ef04b6391201ac03d006a37047da403586da08a46e08e2f03be0fbc74a910317561d6c02c8034807b004458f80bf23fa070c0d3832b04fa128c03c8024802301b400883b901720ec4007803d235a0a646a8858724f6159424f915f18ee3ee401f908080db004401e80b900da3fe201ec01101fe01dc1dc800f06da0a641d0839f000a354401292ed070200f203bc01107620ee407f836d07420e7c24f8005004a4a2401ec3b90b7a0e1c211803d06b63c82008c0110172412a008c01103c6084c05c905b06760ec405c80ff071e02d4139907d023601dc14d8f0d1736420214dc6330535046e1b68005076202e483f839d023509ce1b68fb90b6a0d248408273059641fc8a88283187a1f143e584750f0e3c3491e81c0869316d4897433b83c60d24109c1e3002202e482d821306790b9e904824a842702e41d885b51ff2153c14385b91db5078e00882e7076e078c1d880b9016a3ee419d821282370ec405c80ff20fe022c141811b1e19084e919911f01fe41f410983bf20fe4dc40f383a517323c321dfd13d20f621343e38007262a3a64127827f033238cc0ed8d84876f0b9c00880b9067b3fe45b48fb885cf02e41d883b7007e078c109c0ff21020b2c285915b20fe079c8bf8f0c825f04bc88e40118426004405c83b120b60d2417380071aa22d4c8d6833d07450e76141849f096d0d2601f8ade8427084c05c905b06760b9a05acfb9016a41e219dc47d07610b9e6878fb884270044173801101720ec4109838f20fa15f483c81b1000e0cec74c421381720ec401f80ff04f20b9c01f80ff001e147483d907d210215f4165850b20f20d2430a8c4c802300446a88067a24a019a0f1c0b920b5004605c83b7002240647d683b10172161423e903080230c9c2b380b901fe00446d38fb90946070c0128207034e09f458f807990f2366c900401181723ee40e181a723fa128c07f836d002200941908079073900468fe81c3034e0cac2518585003e00449908213014e2c7c0f14011a3fa070c0d3832b06da001405c801f042600441dec0ed1e190eee9858f0c876f0ec405c8ff920b63bdc2b28d0b049e2de421a8f0c876b456c16590e4876302e41cbc00f20ed02e6187800f209a0e5c1dc80b9073e4bb40f7858307421c4400783b101ee3eec8438bcf21150ec61cb83b901720e7c97683a10e22003c0f785bb0b063eec7fd90ff210d02e61cb809301710ebe207936a81730e5c1da806d001e0ec41d783b9073e101c88180b90e8e07b21d8c00f076101b61dc83a1073e000403c806d0352034c60f43b5801e152c007839707720a641cf8583084606742a443b181ee3fea05cc00f071e02e21cec0d323d902861ce80a0875f17042df90ec873b127c8db4397861e0e5a1cdd39700220b721cbcdc10723003c82e438b96d23fd2007c4bf23da003c892888c870b0d74107437d8b7605621b9c1df1f510c66318848b155219a217ac2f504ae0c620e7c1cf03290d9684e927f1f890d861f5884286ab14346314321a3fa070c119800480733ed47848d0b208d003e01c800f1d310a6e1b6829a827f3c3412d907c8073001c0078ff9007204fa0aecc851ded04fe007904b001e3a6409f800f1f7104fe0078321027e1b040ae800f20fa096456f8ef6827f003c09f9080868f095c2ec434184ae3bfa190c0071ff10c6612d8fb085eb3bac12c8f0485a30b2c286810e859b161c084400f827e003c3ff92d725a63a52131cc4320cd033611f80cc848f48c4708423f832e098c0cc42018b82419a0dbc5bf0b824262007c007001d05f616e8201075d02c61f592c2801f04fc00740a18a1a31a41658807226a224c3eb400f801e01c496992d7208d01c62e09056801f003c038803901424b5c83340a18b82057496b8fb521fe418a038c17d25a616fc84c91f9224a3c8201cc1b716d1003e050813f00722dcc038815d1b8208fc05886950b7647e420392d5074a461c9199131227e212c42084f30b2a003c23685d10c8508fe81080938b0e07ba038d03d0b824b5c969901c807304fc0508039208a05f496b9020807301c401c85c125ae408a01cc093109a1f1c0388b7302ba0b341238039016209dc34a823e859b4b5c7d54247a5ae401a11fc4bf04b249fc13e918501b618142fc8c210cf23062058d2d7203d00e625f803907c6115c8f640398072407a038d2d30b82401201cc36d016200e41d28070816b0db405a800482030a4c080422b86ae0b320ddc22b0375004e009926e847310fc5c541af84620f620b8c44319b100fe0c0803e81274b5c5b984bf23da0e840498407074a3ff4849905f211e17048948e37209e3ef412c926b017e0b2c6348809048d04de1f5935881ef00fc7dd406f90fa21ba02acfb7007f01bc01f9079001600fc02a806f0472420c31b836f20da07ec96b938f097e417c27980f7237900fe00582d10c6e00fc11c813715160b7c0b89068826f00fc09b8f0c82e312fc0d7403f80160b4409f823905a206c411f803f02e20dbc12f907301da09441419355161a122c12c907082e304dc785403f85a20dbc09b806f04723c2c12f863715261304244848b20b200fc0b842d1826e06c411f805500de066c00582d105062c341278f0f20d603b405883b9019611b456d42d1801604dc02a806f0472))) (q (ReplayFast.packedGroup 6 0x14345074075a0d601d471a9085015641da03ad08b20ba41341659145003a421a035cfbb00570044070851d005601ac5df827904fa01d48d187fd0ba6283c12f9069209238c4126888507b901d6070806b017e2efc13e807519a202840d083170f8a397c82a40a1a0960bb483f407581c202fc8408adf1a6101ae070851d005609e403587fd017e174c507907504be41a41b08e3080d700ac0ce84d501c209e428e81ff00d602fc28580750142007c0028a0f0596043482840a18a16043482880a120f504360a883950f5611b483e80e585262aaa03ac4a120fe053c84b406b81c20bec05f402b80220c84070851d00ae066c13c802b0bc208245df80bf04fa01ac824904b00e214141a2905480d7142c16587cb021e2fe429f831d03fa0a9c3dd402b83fe038414382ab04f20c8405f802b20a241240a8904a80570b2c26a851d01ca055c05090591c620004285850500ea01ac1528aaf093e31dc091881900560432050c2cb038238e405091450c5a38ea0e0c2cb062e1ea43e2824d04fa069c0d58c9c82af416c8a2801d20f90396165850b09aa03940ab906f039641ca0abc2cb062e1f14125824f02ae0d1484b41578596142c205835f198e055c403878503810396834907b01ca41fa190c1ff01c2419c83a8f6d2102415c28482fb177e334413e909f094e117440f87c7003a0d92155c2790a3a007c11080050a5a1f3c507428780220a1c668819c850f03847e28fb31f863edc7a084a7016e31d43e541cb8e1e2f0c629849f0c0a1ca414780de80e301c482540f9875631ec0e5801b01f213949c841ff802207fc83581ff20ea41a42838f0b1f6e412412b8287017e174c1a387b70f8a11d43c3905922de0884718428783fe41a478590750fde04c482c41ff81c20a1c05f81ff1f7641dc787908b209a0d1c3e2880906be334484241ff81c20a1c05f82ab19a20bec28581ff0642327c7894321862e1f141a38db120a10c5e404915f1a5e31a217dd08124264262155ccd1016d0a1e15591151f760a1c78742ab81c20bec05f8317177e0c841558f17213e17046859054864341fc8408adf09410c5e18b81b7068a425c0a8909e862f41fc840911109410aae253886f103e1f1c13e91a11e320aac82b42fb81c202dc7a08fc31f8a2efc253827d0f963eca176c4a70f95038628a80e083ff44447868d0b209503860b1802301c232aa04bc1ff012d05e6253817885b3024400a429984be38d2143cd0b209909ce0ef8e0e824f342c78540e181c2049a123c12d06d2049a0f1c5e103c5047e2df811e83cf14340f34213816e003c7db41e787ba1e248b741e3802206720aac6f102a9067605b8fb682df0dbc12f411b87f60f0a08ac4731995028620580a08223141c4009287185903ae07a84bb174d039628582cb239502961b780a4816f3efc05b8fb916523ed2071ceed14863f02052c2410149038617d8b2305b1037623684f305fd03360e69356817316fc3cb40b79f7e3ee42df840b001239dc11092311c3d02d624480ed26a902c62c1863117b902b664282891e31022e2368bc880db1bc428f401180da412c0458093002202fc0458243077201b41cf8407279638b2045c06d1b82411a042d04d00db00d40088f6100da00f400880351ec20604007836d045241dc7fc833d03860c842c281a701c241f413e8bb3077900f601a8fb9010a00f49d783b9006a0db4045803f15be0d4a045c19b0159021601a8fb9007a00d41cb8085001e3c3414c80b71a91021601a803d07721a640ce8ff8807b00d40088f61007a01b61b6824105d9019e0ef914c807b019c042803520b63fe47dc803500223d846208f0d050e41f401e85b50a9e18bc036911080cf022c01a806720f5022e1b68011006a3d84114905b1ff23ee471983271a0241e2042c397006b00d40498085006a16ec06e4085810a066c00880bf001e0db400280230a95021601a8093002202fc042808b006a4ebc0718ef90b763ea412b83732421022e1b68035001e0a64002802307720e841cf8583033a4eac0b74085802202fc042803506da022c1148e268117003c1b682990b0608a470f8e3b016e06747074085802200d41dc8115010a0ee40078ffb1f760a641cf8583080e421c0f6825910122bba042c0b9001e0db41148e3480f309bc0664035816201e405a808b006a0db41148007010a008c75280591c0502c6007807906da02d4114808b1c6a445405840b5811601e401a8011016a3db407280eb07d6386a05ac00f00223d8a045c079006a0db4002808b0452008c05a800726dd02d62b2920b000e46cc701408b8b76004401a8079017203942b2920b0116386c1828ee08117004401a8079016a02e48a7913506da001407681e70116127c9c5926908da032c127826f262a3e8a05cc00f1ec502d601a8011017e00fc1b6824122ad01e603c803506da001401182ea80f300447ae407787de03aa01acdc1006901661f580ea806b3fd46e08034807b3bdc2b2824f086a2de201ac03d006a0162036cb1f01da2bdc0be814504da031202cc01116d202fc7da85bb16d200e477b8085049e03b406580c508da044418b9268807b00d41c88b69002202fc2dd836d0452003c0588e34806b00d401e8dc10022128c0118f5c806b16ec01a803d9b823fd201ac36d007a08a401a858503860c840d380ed01a6) (q (ReplayFast.packedGroup 6 0x7147858b0d049e0964838811d16b501be038802b007218dc033800f06de097c12880bf20de38c42df806f02b24162037c00f1c6218dc92a806f20da2e7c1f786170ebe443c7854071805600e4033836f00e208245df91b504fa06ac12f80e10b7602140e2914704b2093c955884d0e9618dc0c280990142418c0ac8e3a814330ec2e18b5b023a09ca04cc6c1016a02b2042c5bb25563ef470f8085026e3ed2042c289016a038a038c03900ce00ac1b7825f04a201c42dd80b7010a21342b2874b2416423471c817320c22c2405a909519b63c4a042c637251638e40ac906080e300ac12880bf06de02dc31b85bf193e453c2b284f30ee244d43fb92c508d2127c26e846d252e0e9403885c901420b7c04c92ce80e32c248c8815c807300e4015800f209200e4038802b06de02ec08691b50356097c042410d80ce00e403880e1017e1594404905706be414205dc0391f6501d60079048807300e48da81ab177e09f403a802b06de038405f8adf226e0b2c12f86631c7d02ae122836681433c24055825f1c1d00e6033802b001e038405f803920e641d483785d306a900e6015806700ea038405f836f007202ec1b7825f036e1594404815306ce0434279835f014100e603381b7005601d4091884d0e96453c89a80e1017e0dbc01c8c850bb2043c0c4403982a600e2091c0670056038405f85c500ea003c1b78123017641d45e79070817706dc881874704be04941af80ba824b43fc84e412386de18c42be821e821f077c12f8e3e807306dc01c8d0b19c23c4205dd0951c7202ec9a1410d836e426471f80ab20cd01d603385bb0056003c0ce8bbf04fa01d4070c251005501d605f8de9226d019e8258075236a06ac5df827d00ce0b6c7dc40758056019c0078075209603846a8884c81c31d2c015836f04b2097c070406780ce41f203ac0b71fa9019e7dc904b00ea0434015836f021e08245df91b50b86095461d827d03562d6c0e28b0d049e019c6d5811d86ce1b5418c410f9aa201d408680678056003c834802b109a1d2c2b2920b2206213c1b7825f1c660fdc64d8066821b0434144905a821b3544015884d0e96416c086822104ae03869398e3280eb043c03a820900562b7c95580e0821f412c7dc8075236a06ac5df827d00560714086d05b01623c3203ac075021a00ac26a80e1801e0dbc919911f20d241e412f8c9b1c6501d603a84d50056043407090bf2186428486090bd1a1604cc8c38f2503e621dc9878df503510436015863106de15f42e2821e81c32c240154075842600ae008802a80cf077c64e855320f217740d583a50afa184c2d7402b80ce413403a806720d641dc104802b20ba3384955908280573eec8da81ab177e09f4015828905b6421a066cbdf03ba31b203ac06720d6354403a908520ee417491983e90156447c67083771c6a420c1d280cc80eb3544110908520ee38d4039c40b246101b620581ec80cf019c015806d2092412c7d985bb00ea414c0398097a36a06ac11080858cc638b203ad1b50512411c67081cd209d01ce67d904680db019c825806d017e41242848c9f20a101b6033904900ce00ac825905108162c1440481ed012e38b2035d0ff20e1019e033806b005602fc03690691f6e067c5df827d04420a2492a918920e101b605f8d5120d2067c284822122b238c2035c067005601ac8da81ab177e09f41048c3b0b86008c0b1807d047a1964092806d1f6e0714785406da36a0824011816300fa08f461d814505ba0734103406b80ce01ac7db906f20e232a42e68259229241641109255031101ae6a8802300ce00ac31790691f6e41bc035806d20d901be92a8d3d1c6101b65cf8d0b1e16000482c88551a022bac2368be31c6101ae9198853173e15f46858f0b0002416442a8aeb08da093c5ed866d24aa01b2033c075005601ac6688bbf04fa170c1048073017e019c28492ab16b61c3403785bb108a444c1f7832280df129c037867e80cf46d40d58bbf04fa170c10492ab16b61c34033907f20b641e4253859910ea19fa033cbbf04fa0884144907d1c6609640334073a36a2efc1048c3b0046058c03e83c7047a101c12384f300e6003406c85bb093e331a039c1630046082461d91b500fa08f432c8125177e091c0d5827d0b864aac5ad820708121b7436a817d161a0514180825905e634d2035c07500563544039806b017e02142848c9f01432114889906107de088471c40859aa241ec8c3884b010a416c5f980810356345483c4085909a1d2c6858f0d0442028424990ff20f901ae6a8856522be0a4c0b182a5153e127c624806a80e7354403a8073017e021483f8797246611b48a480a10442416c23a83391ded028671981df0312093c12b83ba810b14246058c9f212d01ce6a8802b00e6021404bca9b0046058c58f8c1b257502162b28809241604c40428e3920c207b41c98bd8810b008c87d84f302c6025c0354073a29e44d4098907f20b61e5c23a846d00e63c32035c16300d632aa03ac0b7177e09f401585c304123ee42dd807516b61c34390914f1f8621ec253867e80eb4ab405b406b964a1962015c02b010a01ac070802b017e07fc88a851d04f201d45df827d0412178402b819b2116413483b82cb05a214341268bf90f820c748c681fd0da204743dd407584f2445428e807504be422c82690770596) (ReplayFast.packedGroup 6 0xd0c283850920ea3db400382d70ffe05fa087c00f15a5040600580b08063002c018801300e7003c05880730272416202ad08320ee41ac64d829900a900de01b923280630044018832881df0044009812881cf21e40ca40318022002c058800b006209bc2c280e70202004c835905920e6456c00382c31d2e03bc7af892120d1040693781ab0b52076c13780130c5e41b482c91872206212c42781010c2648a434b8407250a41a2080c5db0b2e1bc434992488063002c058800b01ce00c49198841015a004c836907120d604048398cb3049e03b492f8d10815b004c82c4031801602c400586710026440c3a3803120e241ac6be905920d211cc05683e924d20fe427a879106b1043600581019c6241c4835811520b103e62dd907881ef001c5a940e781ce074c93740e9841603a2077c02302c6339c1d6823e81cf002c8358013001641c482c8cfb20d1024e39086330b864c7c17b819880ab41740c68e9a8027004c01f80550212161c007893880ab004c01f809301160dac02a8241017e00f407391c501ed039e01f8fb880ab024c0058055002503960058de48127024c56a800b0162038e2c380a0816316ec83440a186d641ac83480f100d101ae008906a80d309047af4041802241a2009c013008232ec034858707c2155c00782430142002c03540a19ec2412c8408deb20fd026e65d85870332345c8a1406b9ebe210c83a4069802601042448ae1014232ea020c0130162122402083c523ae15a404d4041802601a4058804100d6118c04d40418026038c244836b000a010488e40e38912038c2009311070d038e200814a810308a47b0401380220a7c009808115be48cc8a4836b0022038c0d88c9d001638c412f8ad281c741b483c90930a0e455440281fb1d3902061e5876b0102112496740e188da4472064c0091d3900ce834906f075e3a5a009c0070066004c1b580e121163a6c120825f0191038656f858706d6038c07282410b0e0382072c1111d31038e07380ba81c304448258f61196a41f2064cf631c6a41dc061c3ef108500ce045836b04821f3411080331f72444c1f78e1e8177002c83a40b5a0f241a40d2907a815b16ec2d940ab8ef60002037c06f000100e601c800081330604000402b80560002017c36b005d022e73b800700023ea2040cac11a4e0b7a038c28301dd00760048e9a8003000400e8e76807b16ec7dc40338b723f12000c01d1d2600740388001007a3a543ff8e99220648cc0568747223e18c46664001803a3a4c00e800100e200cc05a836f16a63a6467080ad04aa3a72019c071003a000456b80ad00663a7c0558e9880e3007474980b5003a00040388e9b0116020474c8ea503423a8a045c7ff1a16022c72880bb1d3a204c23680e481171ffc07140718186032405a801d007a000474d8b5300e202040e48d0b1ca23a8c3cb8c0b21fe11b42798ea104ce1a6a038cb530b860e3c07080f900e2038c39086330dce022c9748a990b121d9423d408b8b86022c04c407185aa01c2071d18722123a6474e8ea3042a302a070cd0b01c1032605a801d0002032474d40e19cb6338472c40c995ae3a7c0a78e98818b170469840c3803a3a6c000801d017e2d4c6988e9881773a74750825915fe2eba05ac01d007a3a52059c40d03d900f600e8e93007a00742dd8d0b21fe3bdc1278ea11ca203b406440ada1fe3a8201ec01d1d3100ce6858e50803b0024000c03d002241240088e97002200cc00091a3015a007487f808586de41c41b3848b0232447200ec00106de00cc00880ad2526468c2e9802501da021404b801c815b468c0934087a0e22c2482c406b891246442b4838c800300448358001015900768a290708003004401991a31a163c2c834800120b201640438e308003004401991a31a163c2c1b58001045200740354001a0d202cc8378d0b1e1603b458f800115ee00940be8145223a0314236824f1a522f42056c011006641d204cc0f9040e05f2045c62f0aa901c6169817c806700cc0089048806700cc01ec0111f6d00ce019803d20d2354c7854033802201c483580991c623a5c019836b251608a483690691ebe0cfc284906f051241c412c8b1f01da04045b5808b20e502660089069006600040138025013241c42c184930d320e34050c44508010266000928b20da096431c80ed26d211b404c874b0f8e061c93f81ab04fa08cc0d1409990e6371c83780c324da41ca019c01100664164718807120d6021e83480ed010e41c4042809784da1cfa043c0ed0c7211cc57d912706fe116c24f8f5f09e6322c92f889b05162d82042c0ed163e0e6a019c01100e241ac82c906907d63a5c01380ed006641bc57b8b1f02fa0d5c65781ab053a41c413680c5019605142368405017d00ce07683eb0b7e103c1ed912910060e943ac911f002e0dec043846d025e00ca038c07100e7003c834407180e601c400790590c6e0df2038c07100e71224058938680e318dc007836f00e241647188af7000a4ce45928af707e62bac12780ed0e7e05f2038c637001e41bc08f905880df00ac052803880cf334401cc02b001e00e482480390056019c1b7825f1f6638b4038820900de4aac82381eb209d01c6033803900560dbc12f8e2d22fa01cc828406f8b76025a01cc071007200ac007806f04122efc8da85c3187609f40d592ab1f6e)))) (q (q (ReplayFast.packedGroup 6 0x3a0201dc12f0c6e04dc743811b1d06028401d411b807a04dc0978e87001e3a1431b858716122b34747848105be0f141c483e1089200640d581d31d16046c748855d26c5046e09b812f0c6e161c566848105be0f141c483e11d0e21640c5403b826e04bc743836f001e001401e8e8526f248d41d283a707d63a2c01d811a826f2da42c38e95007a18dc2b2920b1012333474c40d3952e034c58c412f804200fc04541298386065a093c2cb210104968168021007e3f7a077c0ef1fed048e90b8af705ba0a2c57b81bf034d019e0338000823f0adc15d8196823b161491f826b01cd046e2b78e28821712d40af40e5896a0362058c12105ea0392054c27700560b6400a808b021600fc2ad89d1120624ac17a80a91df500f6058802115be00fc01e410f94c61d8c469410d89462da2058d20d00de354400880b1186200245a9401f8122007c17841018b6e332207cc02b1f5103de00586c1002203ba078c5bb1ab503be0108fb7007e41d2072d00720163bec8098179201901066a88565101201047468e851d0e05d47314041830201041408ff881c740b4813901b26be3a22020cd510aca20247fc804107be40a2022c04500a1038600f809101ca037492d911b083e10f45a140dd8122007c06e80e301c2058c66a935709fe0ff2072c0ed05b21a84070911b087e107a070c23101c1038e11780e18122007c107834b066207a403f8b7119a90376115820f06962e5a053c1df014d02ee2b2920b1a31024e426874b246a4de41f083a5043100c6038858510f237c40394021802200c400580211e1500c6008803080970cac5a24031863e012c0058031012605bc56940b5870601fc115813c8097002c058804b01c62b4a025cb09009502b643c81cf041d024e83587e920b1023e91a80dd222501c60e88264806300c4194406b8c6e2b32024c3cb03a64c643b580490031012e038907d00423c34025905b08f2412c09f808f00d641dc05a8d510126160483c815b20fe098413e8249249a1ef424f8841154e193a049c0712096008409f8f0d00d641dc05a8d510096126c83e905b08f2023c049800b20fe02c48839314812711ec04986330e422744161827505ce2b1c8e84071804201c4008831480e301c407b804b004201ac3259233223e36f402582eb00e302ec038827f020101c6025802100d601c405d9233223e02b483191df210d02b68a791352466447c3b6864b04b6092c16180ad06f22f4c1d28d08815b41745728cd3015901ae077806a819b0c0406640718176002c003904904fe3a4a025c0210b0e012c825813f20fa3c34038907708ee023c05a8101053641fc0ad93af01f102d683e8477011e290c5c3864704fa0a0c24f869306a241fa038c02100963c3483e904b0b0e0dac05a8adf1aa218dc177847b20f201c483f40b58176161c007804b209641f40108f0d027e088474c8a4322760a0c161907f152611b4240808f05be024c08d80b4809700442c3836b0176008407080e500960404005906b01e2041e1148f5e81cb3c2c0048e508097038407280bb0b0e002c058907114860a0c8398a930902012a077c16f0175038611080ba819b007c57440bb8062004419440ada0c63c245c78f5c814f0fbc066408fa0fa09ec84040838b0e020a01dc1d300764c62043c32500e5012e16f804b028101ce16e8879039d00c600880310b0e16142b580870202002c039800701fe01a2039c0210b0e002c09480731e1638c40479068810f0404086403180220404053803100160dc40108f0b1c6241a4056808722aa290c2798283031641ca056cf5f20d203c483540a78202002c018802120b23c2c71890691ebe0fac6ee906b011e18dc0ac40a1a66a2112047cf5f0ba6079c83a403182022b54018825100160282018c03104a22b52018c129006215949058021001641ac785830520d1020e0e9931907962ef43bf801880d301a474b408188f2204a018c00b1c610086018800b0042003c05640318062002c010836f04be043a018c021001e0dbc018800b20ea38c483483eb108601a4569406b801e2b5202ac63509821a42020c40d226100de0048e948043015483b801320ba008401b83e90062422c1378843035a3d8a01bc03100aa445402080210b52076c13780131c6a41741f5803680ab010401080bb04de06f2020c00b00810086047803100422b7c2c0856b00d6004c040905d220615943a3920b00220152040c03115be15ac04080830ad61604040803115be15949058921014e08a47b440a788e61eac283909307d20dd400890748107160401380310302004c053905f20c635d483390470de6440c2838263196a213c8c686cf185a1b2c8af8f5d07ca0b0c162846d08e211bc2478143063620f44368501031e06443da8b15161606cc0f04081806241f4840904b196a0202010c0ef0042421c83b80bb00d600c42a383e920ee00c488a92330106210c42081db1ec606640a1824f01c21922010c0bb01de041c07780bb00d6046483e904b08e600c456f8cb5185a3d842798020817700c400880ba8043050c01092ef1135046613481e5033103be077801320ba00c4833850720c601ac448801320ba00c483385070402004c82e80310a5a30b4088c14301c103be009905a80d703bc005806b002241c2035c06b006211cc02081110fba38fa088c4730062) (q (ReplayFast.packedGroup 6 0xdbc0a7836b06da056406c8c0101fe035401f80db05ba13145788147098e13840cd83fd0ab609dc51a89d1120624ac297822281ab00a43028159021e022c1b7814f052a0acc15680d505c6022206cc02902b2043c045836f029e035c06c829505660ab43d081d70111056619a832f01ad043e0148045005a15c4076819101fa183430e810f066a0cbc8ff410f81da0dbc0a7836d021e006c1e784c501b62e5414a82ad24be3002087c36f029e0db40eb819505ba13140a482f8802f005c2d3801481fb0dbc0a78333041a0274307402986de053c022802d0ae2184430482351b3e0834198836f06da00a406ec0df01ea1312022c0dd008a03f462d804e81fb037402280fd01ea479401640b186de0dac1b681970336156c13b89d1021e162c058404581ba0114016801f06de053c0ac80570122106c0ae815b09760b7a0aec0bf0bc20dbc1b5836d18c21c8428e82790b36283c46c8a7b0a5a4b1c2e9816b03f240220adc003012201f41b5857506da15c430586910d16033c3a98d5d0d41056606e8151009f0db400184210bde110c21e804e82a30db400182390842110c21e8017009f013c58d81b481fb068462d85ee81bb0db406e80450006496c07e412785fa182a07ec36d0842000c21e843f018103ae1b58134808b0dbc0a7804500f70db4001833102e201ec27e8dc3084101161b6804501bb027c0488420808b0db400180dd07ce108400c843d0089037601680030836080c105819302be0b7407e815701ad00b61b680eb084e00b4092836b06de053c06e412586da109c0488003083e10f492d8b4281d7007c1b7814f005a0db405a80eb1d0102d61b7814f0006024405a911a805b03b40164111884e03ae108804113660024070c2172051032e0fb902e80830104812840f20510106208840d205d00b6020809f005a0b7a054c36f01c1010601680a906de053c1b5836d0006005c00a804103b216c49584041802a000c0228017079a311a016c0a906de053c1b68559083e01040168017002a2dd426f83cf03b231ac2f74041803e0dbc0a7836b06da024404580cb09ca2dd402040cb86de053c04e80a9019615642b588970035032e1b7814f09d6139c00d801716d6027435981d8815302a406582b5055a1d9c00d40cb81520dbc0a780eb024a0d3492f80cb02d213745ca40a986de053c075812501520442092d11b02ae1a842af80da81530dbc1b582b901520b92020c04101c504461a68111056a0abc92f932282230d741b5836d0ad600549c8809f0c4e16b2070c51d0b360562062c341201102061b7814f06d60db42ad8277093627440c382f51a660484803901101023bea054c36b06da0af415f86b50151024e1b7836b012502a635b93908127156c24d8a5e8113006c1b7836b0ad6024c24d84e50111024e00a809f003e0dbc0a7836b0aea15ac335855b015227444ba8183132d00fe079835d069a007c1b7814f06d60db406d80d7098a138426e8169102e2dd443281d7056a156c05889d0803f00f400f815106de0dac1b690492096411c8268fb3007e415c3f780c501263c1c08880be803f05441b7814f06d60db400f80e081d70d341c2401f81ee04940a8836f06da145400f80bf04f203ac0ad812702b903ae0a880f7024a007c005836f06d60db486590b70ffa211200fc0eb003d04960a8809106de053c1b6819d034203cc07a819f034a058c26281a9035a00fc0928fd51fc2129c14189ee835b00f41b780bf035a0ed487141ad835a02fc0d98f3521d642a47f041b386de14741b6828313de27cc25387fc835b0dbc1b5836d1f9e42d485d90c1007e129c28e87cf14dd06a60b180f7007a02fc1b7836d0a3a06a43e689f305063f746988fe8835300f41b7851d06da002c3fe89f305060c4c79741a586de0db426280de834302441b7814f05b21a8462b80db05c6067e0aa8294833b0dbc0a7836d01da0b643508c550329066e2ba856b02fe09c20cbc36f06d6125a0c8c36f029e03b40c8819506de053c1b68c5715e2005c065809d18190656645878317290646076836b06da4e4c00d84df09ca2dd42f74187851a03cc0c3418d86de0dac0018c87044e0c2459c418782ea0b020bfc5750ad619ac181866482fb0dac1b68003013a08bc00c85b100a105e61ae836f06d60ad4432925f170505d61b5836d057a0afc35886af272105ce15e82bf05b1057e1b583fd0a45057666f8a0e82b709e41b7851d06da14245078d550ba505664eb897b030626720abc2b1055e0b620aac00306560cb403e415386de3fea0a8c36d15a902e677c8ff91fee3fd47ff80b92005053e2b58b690055052e01e8bad2689047657b811c828b00f49014143807a461a05cc475017105068a4813f807a48ca09ec03d0ac904e601e8848826f3a6474980ff027214341658137025e2244750413980763a9209bc0010fb104be0108e81025e180c01e800f1d520084740811b1d6600ec5848ea71d6a18c42c28ead229e0e9c449937908da2f0417f8467024613cc6ed81551d5d04be01e803b00423a0408d8b090c62003c2c2812f1ce639d47338e69026e39bc8a783a711264de42368bc105fe119c09184f31bb6055473841378042180c740412f80763a9401e80211d021614165914f226a092c1278128823715845b440a1807a4842040c03d010100ee01d8001025e) (ReplayFast.packedGroup 6 0x3fe401a8ff2807b00f40b6405d807a02ea02dc03d011d014e01e811480a300f410a404f807a47c2026c03d1995012e01e8394808f00f45794045807a4d62021c03d2595010601e9146807f00f48a74031807a440a016c03d0bb900a601e85f0804f00f489b401f807a2d5a00dc0030451006601e884c802f00f422f401582724a8a006c25f000715ac1b5836f029e00540c0802100060d3414b81d1023e4bfc5e68071178e0b6424d855b0572010c4db890312ea299c10e84db03724d943d840038ad60054010836f029e0dac0018017003200c4073887900e600a400f81d303320b8413493a706021ae424d855b009a26dc504899714ce0034188821b0592240a00cc0170ae20054010836f029e0dac1b6830d0032006c0b28331065a0cd40138c8b009e184405c8152804f3a041b7836d0ae2316c06884c50c22131c270804114a629644f488ff0cea08ea00dc01706de0db4044802d004e0054010836f029e005c00c836d0036037c07d84c480373a041a5836d0ae20f5c308801a805b009c04f801700320db42104027802a00841b7814f002e0064740836d0ae200b406f832b065e009c0938426804f0db42b88611004d00b600b810506de0db42624027808226cc467805b12a10066048816702aa037c07d81a4802f000c00b8091003203a400fc0150ad621e403980cd0331006600b8091002a15ac001801f004e01f409281670031009e1b68017003e024402b801500420dbc0a7836b004e01ec016815506660c9406f91ff017a157c214843d08824d5c5a181d301fe00fc7fe8ff7074e3fd201fca27119228bc500894b045a15149cf402d8ad600541b7814f0159007e048856b002a000c88d807f016a0cc400cc11900e5005e00a802106de053c1b68e81002e006421382110082054c4d980cb01c2229c8024019802e0dbc00c802d0052145400f402d86da15c439281270c2100a600a856b10f22eec039401f8032005c00a802106de053c2b58003003e00c443c8073033209a418080ae803f15d42b882910e4a1a4419b861102ca054200cc017002a00841b7814f1d0215ac2b8857500064e9c0148073069e0ccc198804b05221a448ff8019025a05442cd8609149a2564049805d0d52236404f91dc80330dbc28a40178aea15c400f8721003200a400b86ee8033006400fc01506de053c00f40298ad600541b7814f274e021a00bc56b002a0dbc0a78017003e00649d3833100e5007e0108e8106da044200bc36f029e00540108e8106da005c00c8427003701044a88061136500661b685710e4208942108610802f13cc1b7814f0ad60054010836b0aea0db410893a70e4201cc1488691093e038c01e8bb6802b0dbc0a7836b0aea000c2b8801f005a0114014803f00ae00543088609046a08346cf833100960c9434880fb002e3bcc09a82cf05be027c060401786de14541b78003025a166c526806312b1005600a8017013e134200bc02900320a34014801902ea005c00d80150aea05dc3474019802e006c00a809d005a00a4392800305ba006404b81490e7e031c8d5809500a50066014802d0e4a005404e82dd002e006c04f836b06da000c00c8277010202540238d5d02fd0066014802d0e4a005404e82dd002e006c04f8571008a01443068721007e015c045801f06de053c1b5836d000600640758053060e47741e78c87032e156c4e88a47024210340624019828e045c0544017802a027404f802d0ae20114028860d00521c84392801f06de053c1b58003002e075c2d282dd0a2a0ff400c80810162051c08b859b031a024a058c36f0aea15ac00180530f1a1b64057c0930256166a040ccc51769006600181490e7e0ea40294017805a15c402280510c1a00a4392803f00ae022c1b7814f003e15d455f82af057a0ad434780d7180205e492f8080802b00b42b8804500a21834014836f029e0dac2ba836d0032112c0578017002a0f446ae8abf09be0abc3474019805a15c402280510c1a00a4392836f029e0dac0018d6910d6006416e81d91636186c1fe40af805a15c402280510c1a13b422582de80a300b40148725007e015c1b7814f00060834118822f01fa027400c805109da158a01fc029008a00b400f836f029e3a040488383007e00b4022911b0406000c048807f06de053c2b88609015e055c06782d9002e0762057c571005a01143048091000601fc014836f029e15d4348868d01a205cc3a98abf05b100fe05f836f06d60db439082790a32166c507852d258e174c804900b038e4052014c02d008a00a488d820b040615c40d080f501e60b742918103005200b4022911b034203cc07a8003012201fc0ce80cf0706015c2f0801f06de053c2ff86050162144c16f820b04060b74380852306de0dac2ba856b088a145c24b93570dc606bc336402986de0db4014803f066a022619780dd02b100fe01f802901aa0364022802d06de053c2b8820d0c1a022404f82c6807f00a406a80d906de053c0ec82af007d0226022802d0052035406c836f029e15c416f853501ea043c045836b06da006c6ae8767015e022206cc045005a0dac001857101b218345b7861f07f9036607e823101ea05f206ac02d0ad6035404e81d505d2006427583cd05bd03560148045005a0dbc0a7857101aa1834199820c81ab00b430d84d1005a186c014810f003e))) (q (ReplayFast.packedGroup 6 0x1dc9e58003075e419c203906123da0e7c24f83a50c5607c200ac00520b6004c74a856b002a000c402850904523d7200ac00520b6001c7da856b061e359c7ae4013800a001c7da80211fea15ac12f8e2f00621d1c82d83ef008e3d74011810c800b000400380050b0e160c07c808b00363f040098fbf1dda005424f83a3003100160f78003004a0084013800525b5009e0028025004204c47fc808d1ea1009600081ef0006001c005c00b01f1007e00f905f000e3ef401080051ff9007e0038097003e3fd40108fb4803f025c00f93af00323a0400c82210002001c04180f8803f001c02b80490129006e0f18007800206040158007002200660058002800f000401a8ffb000e3fd409e88091ff24b9411081311c4e3d441f78046800f00047fc80071c4e3fec490801b1ea1001e0c0837300fa0fdc018801901420514427874b005a061415081ba8007000400f802b1fee007c7db8001003e00ac0018e3120d603bc834805920b2004c785836b0a0e001c07880688007000c000801f00563fda00fd069003e41642c3802500020dac835808d020d00960008e3120d241ac00f90590b0e0dac0108ff7011a3d7c12083ef027600ca00fc00106e2009468880ff06e2007a012c00120d200847fb906b0fd23c2c0e1926e803f007c00d8f5e803f000483590591c62014c838400f8b0a01e2002c001010d000e003800d1d2d0006000800b0006003c74b80070003000c00080608007003c00180211272000c005800d001e000c0109255000a4164584801320e202747854005801e00347188005008641c2002c00f001a38c41fb805b20d1000e0008ff90002000c7d4800d1c4e32040028b092002007c9a19004803f00340008e2707de000c7d48c81000a2c2480086372282027427991911df1001600680048007003400180058002003c0138ff6800700041b782411ea200040018b09200200643e3813d0ee6161c0068e2700c640140848ef9054601aa001cff30003000401c8603000a00e400f80030baa161c31b8029021a47f40e18233034e024c069400580720dbc12f801f000617542c386370052003c0e18253034e042c9c980d32721000e01c801f06de0014001803b006e30c4012403b8006007c01c9217186203b40554003807200a4381825304f200e400f806703ca00ec0019200807707941348149061500de01c836f1ace007c90b8029048204ec9d681c3015615a406981a6800700e45b480030072063c0d34003807200a413a801f001e0a3c01b85690b0e16040c780d3236a32bc9c8800301c900de5b48038805300f400f402780ba3fd200fc027013e007c000801f004e180c01c401f801e03bc7fb86c10052007c03a402980ea003c7fb80211f6e03bc8378a93005245a4236907110a20202014c18b0982009c1b782a9014608da013c00f006e009c5849049245241bc8369071027e452441d80291fee000401c90730d2a052c2ca81ab074a0d8c0a685c68053003c01080131f6e374c7854027801e00dc8248037001e009c0008039027a482c4049059038642b46669068804f00dc0078ff701ee00a401b8027003f00840079073003e3eda013c00f098209442e9802704fa037c0b3872d00a900a601b8029007e00ec007905900be41a201fc037001e41ba014c037001e41bc01b800f006231cc83a922920da3a5c8d7800f1d2e0004839870f0266019401440378012013405b80370042000403d8e80806f04f4404836f001200dc84b8ea304be38f4036907e806f011402680b7006e002401f836f00de3a7c12f82411c723d9c83d80c3213201fc828406f806231cc09f883b027a1fdc584861500de02142ca80710d2a102c83e40858b0e0e942e383e11bde3262038c69d073101be30a813f107604f4404802101121a542ca83a50b8e3fe41f08c6c806f00fc01b906106de097c717813d101201b482d404d808a00fc0c0806f009a002c044404d80e201340544071a0c23ffc0d88013011e3c4a026c36f009a3fd40d8813f2292327412e404d8442013403880a71ff101c60d883b3027d013671381b10026023c7074045807e417c84680c9027a20241108e3700da41e201fc045007e0dbc12f80c8807f00fc71b8045809a00fc6758044809b013405b8009010a003403840858362166409f407181323a02026c36f02de00246b381371ce22ca47b0403f80160fdc0388ff9012e011483c401f807e44d4007828322a2013400f85d3010a3c2a000c0a5000101ee1b7825f001604f44048fff00f6389a04fc00b013e025c039405d9ff2017471340a980164b6a04fc00b012e3fd47ff876b07c22e947fc40978c0601ba01ec113012e00f4584809f0042003c054816f025e047480b40a98b0a0084584813b1fe9027e2c2825302760084128806180c23a02040c25917ad01361418080808704fc8a481df07ee01340c48641008502760a091f481370fac905880917b20e4c1ac400380060a12000c11b0001019e0918066812f00847fc409580ae022a049c00f093102260448ff48123372c83b408f82f604fa044cb092001021e9d6802a8103095c020407f827e210431b82cd0b0e2c2484b908d1e26425412d81f524d901f601a8ff7160a202403dc06d1ff101ce7fc807187d21d141c9814480c703fc2ec8bcf049e096c7d4809b1df1018600786cc806b) (q (ReplayFast.packedGroup 3 0x2422e8e9d00a23a62007c0110006004c00280170012012c027846d0032003c7284019800a004c00880030c06013c00b8c31003238ec8478101212900660e1926f24a200440018013000a001c7898161247900560088003000a180c0e18bf320fe3384848400f801e3a82009c0130022000a009c001003a00040038fbb00423fec0028c31001a41dc04880111c6a026c00140058002001c0028fbb20ba161c0108ffb209a04a412781ef00062f040e18041001209f474d81a3040a00ba002c0050026001c7da80210715004e00280071f6a00847fa801f0b161614831803102861d1c0098e9520b6005471780b307de) (ReplayFast.packedGroup 1 0x40088003000e002c01080090022000c03980048013180c007800d027a005400980110006129c8af87f7000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42669 : (runProg 6 (evenMask 217) (s42669,get4 s42669 0) p42669).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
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
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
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
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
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
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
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
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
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
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h66 h68 h73 h75 h85 h89 h101 h110 h111 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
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
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s42669 := ⟨⟨⟨⟨⟨⟨(R u65 Z29 65),Z3660,(R (R Z7575 u21 21) u85 85),(R u65 Z29 65)⟩,⟨Z1181,Z4516,Z1181,Z1181⟩,⟨(R (R (R Z1974 u101 101) u110 110) u118 118),Z5555,(R (R (R Z1974 u101 101) u110 110) u118 118),(R (R (R Z1974 u101 101) u110 110) u118 118)⟩,⟨Z2823,Z6888,Z2823,Z2823⟩⟩,⟨⟨(R Z349 u67 67),Z3859,(R (R (R Z7666 u21 21) u85 85) u101 101),(R Z349 u67 67)⟩,⟨Z1371,Z4706,Z1371,Z1371⟩,⟨Z2164,Z5805,Z2164,Z2164⟩,⟨Z3031,(R (R Z7095 u21 21) u85 85),Z3031,Z3031⟩⟩,⟨⟨Z621,Z4094,Z621,Z621⟩,⟨(R u96 Z1557 96),Z5070,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2308,Z6132,Z2308,Z2308⟩,⟨Z3191,Z7220,Z3191,Z3191⟩⟩,⟨⟨Z883,Z4306,Z883,Z883⟩,⟨Z1752,Z5265,Z1752,Z1752⟩,⟨(R u113 Z2552 113),(R (R (R Z6461 u21 21) u85 85) u101 101),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3439,Z7450,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3708,Z7595,(R u65 Z225 65)⟩,⟨(R u32 Z1210 32),Z4566,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2025 u101 101) u111 111),Z5651,(R (R Z2025 u101 101) u111 111),(R (R Z2025 u101 101) u111 111)⟩,⟨Z2885,(R Z6948 u89 89),Z2885,Z2885⟩⟩,⟨⟨Z395,Z3878,(R (R Z7689 u89 89) u101 101),Z395⟩,⟨(R u32 Z1424 32),Z4751,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2191,Z5837,Z2191,Z2191⟩,⟨Z3074,(R (R Z7115 u21 21) u85 85),Z3074,Z3074⟩⟩,⟨⟨Z660,Z4148,Z660,Z660⟩,⟨(R u32 Z1582 32),Z5122,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2350 48),Z6194,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3248,(R Z7242 u89 89),Z3248,Z3248⟩⟩,⟨⟨Z967,Z4358,Z967,Z967⟩,⟨(R (R Z1815 u67 67) u115 115),Z5312,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z2670,(R (R Z6489 u21 21) u85 85),Z2670,Z2670⟩,⟨Z3467,Z7485,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z282,Z3764,Z7628,Z282⟩,⟨(R u96 Z1247 96),Z4618,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2064 112),Z5733,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2965,(R Z6989 u89 89),Z2965,Z2965⟩⟩,⟨⟨Z501,Z3998,(R Z7746 u101 101),Z501⟩,⟨Z1463,Z4916,Z1463,Z1463⟩,⟨(R u75 Z2231 75),Z5869,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3105,(R Z7137 u101 101),Z3105,Z3105⟩⟩,⟨⟨Z697,Z4202,Z697,Z697⟩,⟨(R u32 Z1633 32),Z5163,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2409 48),Z6312,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7399 u21 21) u85 85),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1017,Z4414,Z1017,Z1017⟩,⟨(R u68 Z1854 68),Z5414,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u49 Z2698 49),Z6592,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3557,(R (R Z7509 u21 21) u85 85),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u3 Z317 3),Z3827,(R (R Z7648 u21 21) u85 85),(R u3 Z317 3)⟩,⟨Z1333,Z4658,Z1333,Z1333⟩,⟨Z2115,Z5759,Z2115,Z2115⟩,⟨Z2991,Z7068,Z2991,Z2991⟩⟩,⟨⟨Z565,Z4046,Z7796,Z565⟩,⟨Z1519,Z5053,Z1519,Z1519⟩,⟨(R u112 Z2274 112),Z6062,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3147,(R (R Z7190 u21 21) u85 85),Z3147,Z3147⟩⟩,⟨⟨(R Z749 u11 11),Z4250,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1654 96),Z5211,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2485 112),(R (R Z6403 u21 21) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3392,(R (R (R Z7426 u21 21) u85 85) u101 101),Z3392,Z3392⟩⟩,⟨⟨(R Z1116 u21 21),Z4470,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1924,Z5486,Z1924,Z1924⟩,⟨Z2787,Z6652,Z2787,Z2787⟩,⟨Z3617,(R Z7544 u101 101),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3668,(R (R Z7580 u89 89) u101 101),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1193,Z4528,Z1193,Z1193⟩,⟨Z1980,Z5585,Z1980,Z1980⟩,⟨(R Z2834 u115 115),Z6897,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨(R Z375 u4 4),Z3863,(R (R Z7671 u21 21) u85 85),(R Z375 u4 4)⟩,⟨(R Z1385 u11 11),Z4718,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2171,Z5812,Z2171,Z2171⟩,⟨Z3044,Z7100,Z3044,Z3044⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4106,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1561 96),Z5083,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2313,Z6156,Z2313,Z2313⟩,⟨(R (R Z3208 u110 110) u118 118),(R (R Z7228 u21 21) u85 85),(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4322,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R Z1761 u66 66),Z5280,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R Z2574 u118 118),(R (R Z6466 u21 21) u85 85),(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3449,Z7454,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z261,Z3719,Z7601,Z261⟩,⟨(R u32 Z1218 32),Z4578,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2030,Z5703,Z2030,Z2030⟩,⟨Z2891,Z6962,Z2891,Z2891⟩⟩,⟨⟨Z471,Z3882,(R (R Z7708 u89 89) u101 101),Z471⟩,⟨(R u32 Z1431 32),Z4778,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2206,Z5853,Z2206,Z2206⟩,⟨Z3080,(R Z7119 u89 89),Z3080,Z3080⟩⟩,⟨⟨(R Z667 u73 73),Z4162,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1602 96),Z5140,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2360 48),(R Z6202 u101 101),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3259,Z7258,Z3259,Z3259⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4374,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1824,Z5377,Z1824,Z1824⟩,⟨Z2674,(R Z6524 u89 89),Z2674,Z2674⟩,⟨Z3495,(R (R Z7489 u21 21) u85 85),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z289,Z3771,(R (R (R Z7634 u21 21) u85 85) u89 89),Z289⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4626,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2071 112),Z5741,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7023,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z508 u73 73),Z4012,Z7768,(R Z508 u73 73)⟩,⟨Z1482,Z4923,Z1482,Z1482⟩,⟨(R u48 Z2243 48),Z5883,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3121,Z7142,Z3121,Z3121⟩⟩,⟨⟨Z714,Z4214,Z714,Z714⟩,⟨(R u32 Z1642 32),Z5176,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2457 48),Z6336,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3326,Z7404,Z3326,Z3326⟩⟩,⟨⟨Z1022,Z4430,Z1022,Z1022⟩,⟨(R u68 Z1859 68),Z5430,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u54 Z2738 54),(R Z6602 u101 101),(R u54 Z2738 54),(R u54 Z2738 54)⟩,⟨Z3563,(R Z7515 u89 89),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z328,Z3831,(R (R (R Z7652 u21 21) u85 85) u101 101),Z328⟩,⟨Z1350,Z4666,Z1350,Z1350⟩,⟨(R Z2134 u73 73),Z5779,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z2995,Z7073,Z2995,Z2995⟩⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z4056,(R Z7806 u101 101),(R (R Z590 u4 4) u11 11)⟩,⟨(R u32 Z1523 32),Z5058,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2281 112),(R Z6072 u101 101),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3154,Z7201,Z3154,Z3154⟩⟩,⟨⟨(R Z774 u111 111),Z4266,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u96 Z1658 96),Z5230,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2508 113),Z6446,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3397,(R (R Z7431 u21 21) u85 85),Z3397,Z3397⟩⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z4484,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u54 Z1930 54),Z5501,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2796,Z6668,Z2796,Z2796⟩,⟨Z3632,Z7550,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z3684,(R Z7585 u89 89),(R u68 Z186 68)⟩,⟨(R Z1197 u85 85),Z4538,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1996,Z5613,Z1996,Z1996⟩,⟨(R Z2839 u115 115),Z6907,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R u68 Z380 68),Z3869,(R (R Z7676 u21 21) u85 85),(R u68 Z380 68)⟩,⟨(R u75 Z1405 75),Z4730,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2178,Z5816,Z2178,Z2178⟩,⟨(R Z3051 u115 115),Z7105,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z646,Z4122,Z646,Z646⟩,⟨(R u32 Z1574 32),Z5097,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2319,Z6166,Z2319,Z2319⟩,⟨Z3223,(R (R Z7232 u21 21) u85 85),Z3223,Z3223⟩⟩,⟨⟨Z927,Z4336,Z927,Z927⟩,⟨Z1770,Z5293,Z1770,Z1770⟩,⟨Z2647,(R (R Z6472 u21 21) u85 85),Z2647,Z2647⟩,⟨Z3455,Z7460,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3737,(R Z7609 u101 101),(R (R Z268 u2 2) u5 5)⟩,⟨(R u96 Z1232 96),Z4590,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2039 48),Z5712,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2927 113),(R (R Z6973 u21 21) u85 85),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3886,(R Z7721 u89 89),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1445 96),Z4875,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2217,Z5859,Z2217,Z2217⟩,⟨Z3088,(R Z7125 u89 89),Z3088,Z3088⟩⟩,⟨⟨Z676,Z4172,Z676,Z676⟩,⟨(R u96 Z1606 96),Z5144,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2364 48),Z6218,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3264,(R Z7268 u101 101),Z3264,Z3264⟩⟩,⟨⟨Z993,Z4390,Z993,Z993⟩,⟨(R Z1844 u4 4),Z5388,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R Z2678 u115 115),Z6556,(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3514,Z7498,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3794,(R (R (R Z7639 u21 21) u85 85) u89 89),(R Z296 u66 66)⟩,⟨Z1309,Z4638,Z1309,Z1309⟩,⟨Z2079,Z5745,Z2079,Z2079⟩,⟨Z2982,(R (R Z7041 u21 21) u85 85),Z2982,Z2982⟩⟩,⟨⟨(R u75 Z545 75),Z4022,(R Z7773 u101 101),(R u75 Z545 75)⟩,⟨(R Z1490 u21 21),Z4934,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2253 48),(R Z5922 u101 101),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3131 u57 57),(R Z7148 u101 101),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R Z721 u110 110),Z4224,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u96 Z1646 96),Z5184,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2465 48),(R (R Z6356 u21 21) u85 85),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3335,(R (R Z7411 u21 21) u85 85),Z3335,Z3335⟩⟩,⟨⟨(R u68 Z1029 68),Z4444,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1865,Z5464,Z1865,Z1865⟩,⟨(R u54 Z2748 54),(R Z6613 u101 101),(R u54 Z2748 54),(R u54 Z2748 54)⟩,⟨Z3589,Z7524,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z335,Z3848,(R (R Z7657 u21 21) u85 85),Z335⟩,⟨(R Z1354 u89 89),Z4678,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2142,Z5786,Z2142,Z2142⟩,⟨Z2999,Z7078,Z2999,Z2999⟩⟩,⟨⟨(R u75 Z595 75),Z4070,Z7838,(R u75 Z595 75)⟩,⟨(R u32 Z1533 32),Z5062,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2292,Z6096,Z2292,Z2292⟩,⟨Z3158,Z7206,Z3158,Z3158⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4282,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1712,Z5253,Z1712,Z1712⟩,⟨(R u113 Z2516 113),(R (R Z6453 u21 21) u85 85),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3417,(R Z7435 u89 89),Z3417,Z3417⟩⟩,⟨⟨(R Z1147 u118 118),Z4494,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u54 Z1936 54),Z5506,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R Z2808 u51 51),Z6696,(R Z2808 u51 51),(R Z2808 u51 51)⟩,⟨Z3641,Z7561,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z3701,(R Z7589 u101 101),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨Z1201,Z4554,Z1201,Z1201⟩,⟨Z2010,Z5640,Z2010,Z2010⟩,⟨Z2865,Z6932,Z2865,Z2865⟩⟩,⟨⟨(R u68 Z386 68),Z3874,(R (R Z7684 u21 21) u85 85),(R u68 Z386 68)⟩,⟨(R u32 Z1414 32),Z4738,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2185 u110 110),Z5832,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3056,(R (R (R Z7110 u21 21) u85 85) u101 101),Z3056,Z3056⟩⟩,⟨⟨Z653,Z4134,Z653,Z653⟩,⟨(R u32 Z1578 32),Z5103,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R (R Z2344 u110 110) u111 111),(R (R Z6185 u21 21) u85 85),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3233,(R (R Z7237 u21 21) u85 85),Z3233,Z3233⟩⟩,⟨⟨(R Z934 u66 66),Z4346,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5305,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6481 u21 21) u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3462,Z7475,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z275,Z3760,Z7619,Z275⟩,⟨(R u96 Z1241 96),Z4602,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2048 48),Z5723,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2946,(R (R Z6978 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3982,Z7735,(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1452 96),Z4904,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u75 Z2224 75),Z5865,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3100,(R Z7129 u101 101),Z3100,Z3100⟩⟩,⟨⟨Z692,Z4186,Z692,Z692⟩,⟨(R u32 Z1627 32),Z5152,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2405 48),Z6228,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7276,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z1010 u4 4),Z4398,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u68 Z1848 68),Z5395,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u54 (R u49 Z2686 49) 54),Z6568,(R u54 (R u49 Z2686 49) 54),(R u54 (R u49 Z2686 49) 54)⟩,⟨Z3540,(R (R (R Z7504 u21 21) u85 85) u101 101),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u3 Z307 3),Z3821,(R (R Z7643 u21 21) u85 85),(R u3 Z307 3)⟩,⟨Z1316,Z4648,Z1316,Z1316⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5749,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2986,(R Z7045 u101 101),Z2986,Z2986⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4032,Z7781,(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5028,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2260 48),Z5946,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3139,Z7154,Z3139,Z3139⟩⟩,⟨⟨Z740,Z4236,Z740,Z740⟩,⟨(R u96 Z1650 96),Z5189,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2481 112),Z6390,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3372,Z7422,Z3372,Z3372⟩⟩,⟨⟨Z1037,Z4454,Z1037,Z1037⟩,⟨(R Z1892 u33 33),Z5478,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u54 (R Z2755 u50 50) 54),(R Z6628 u101 101),(R u54 (R Z2755 u50 50) 54),(R u54 (R Z2755 u50 50) 54)⟩,⟨Z3613,Z7535,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z342,Z3854,(R (R (R Z7661 u21 21) u85 85) u101 101),Z342⟩,⟨(R Z1358 u89 89),Z4694,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2156,Z5797,Z2156,Z2156⟩,⟨Z3018,(R Z7084 u89 89),Z3018,Z3018⟩⟩,⟨⟨(R u68 Z605 68),Z4082,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u96 Z1547 96),Z5066,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2302,(R (R Z6122 u21 21) u85 85),Z2302,Z2302⟩,⟨(R u54 Z3167 54),(R (R Z7215 u21 21) u85 85),(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4294,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5261,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2520 113),(R (R Z6457 u21 21) u85 85),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3433,Z7444,Z3433,Z3433⟩⟩,⟨⟨(R Z1172 u21 21),Z4506,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1946,Z5537,Z1946,Z1946⟩,⟨Z2815,Z6708,Z2815,Z2815⟩,⟨Z3652,(R (R (R Z7570 u21 21) u85 85) u101 101),Z3652,Z3652⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3661,(R (R Z7576 u21 21) u85 85),(R u65 Z30 65)⟩,⟨Z1184,Z4518,Z1184,Z1184⟩,⟨(R (R (R Z1975 u101 101) u110 110) u118 118),Z5563,(R (R (R Z1975 u101 101) u110 110) u118 118),(R (R (R Z1975 u101 101) u110 110) u118 118)⟩,⟨Z2827,(R (R Z6889 u21 21) u85 85),Z2827,Z2827⟩⟩,⟨⟨(R Z351 u67 67),Z3860,(R (R Z7667 u21 21) u85 85),(R Z351 u67 67)⟩,⟨Z1375,Z4710,Z1375,Z1375⟩,⟨Z2165,Z5807,Z2165,Z2165⟩,⟨Z3032,Z7097,Z3032,Z3032⟩⟩,⟨⟨Z622,Z4096,Z622,Z622⟩,⟨(R u96 Z1558 96),Z5071,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2310,Z6143,Z2310,Z2310⟩,⟨(R (R Z3205 u110 110) u118 118),Z7223,(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨Z894,Z4310,Z894,Z894⟩,⟨Z1755,Z5266,Z1755,Z1755⟩,⟨(R u113 Z2556 113),(R (R (R Z6463 u21 21) u85 85) u101 101),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3445,Z7451,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3710,Z7596,(R u65 Z231 65)⟩,⟨(R u32 Z1212 32),Z4570,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2027 u101 101) u111 111),Z5652,(R (R Z2027 u101 101) u111 111),(R (R Z2027 u101 101) u111 111)⟩,⟨(R Z2887 u118 118),Z6956,(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨(R u68 Z398 68),Z3879,(R (R Z7697 u89 89) u101 101),(R u68 Z398 68)⟩,⟨(R u32 Z1425 32),Z4757,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2200,Z5848,Z2200,Z2200⟩,⟨Z3075,(R (R Z7116 u21 21) u85 85),Z3075,Z3075⟩⟩,⟨⟨Z664,Z4150,Z664,Z664⟩,⟨(R u96 Z1599 96),Z5127,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2351 48),Z6196,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3252,(R Z7244 u89 89),Z3252,Z3252⟩⟩,⟨⟨(R Z984 u115 115),Z4362,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5368,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2671,(R (R Z6490 u21 21) u85 85),Z2671,Z2671⟩,⟨Z3488,Z7486,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z283,Z3765,Z7629,Z283⟩,⟨Z1250,Z4620,Z1250,Z1250⟩,⟨(R u112 Z2065 112),Z5734,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6990 u89 89),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z504,Z4002,(R Z7747 u101 101),Z504⟩,⟨Z1466,Z4917,Z1466,Z1466⟩,⟨(R u75 Z2235 75),Z5870,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3108,Z7138,Z3108,Z3108⟩⟩,⟨⟨Z702,Z4206,Z702,Z702⟩,⟨(R u32 Z1634 32),Z5164,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2410 48),Z6315,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3318,Z7401,Z3318,Z3318⟩⟩,⟨⟨(R u68 Z1018 68),Z4418,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1856,Z5417,Z1856,Z1856⟩,⟨(R u113 Z2718 113),Z6596,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3559,(R (R Z7510 u21 21) u85 85),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u3 Z318 3),Z3828,(R (R Z7649 u21 21) u85 85),(R u3 Z318 3)⟩,⟨Z1347,Z4660,Z1347,Z1347⟩,⟨Z2121,Z5760,Z2121,Z2121⟩,⟨Z2992,Z7069,Z2992,Z2992⟩⟩,⟨⟨(R (R Z586 u4 4) u11 11),Z4050,(R Z7801 u101 101),(R (R Z586 u4 4) u11 11)⟩,⟨(R u32 Z1520 32),Z5055,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2275 112),Z6064,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3151,Z7192,Z3151,Z3151⟩⟩,⟨⟨(R u75 Z761 75),Z4254,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1655 96),Z5213,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 (R (R Z2487 u110 110) u111 111) 112),(R (R Z6404 u21 21) u85 85),(R u112 (R (R Z2487 u110 110) u111 111) 112),(R u112 (R (R Z2487 u110 110) u111 111) 112)⟩,⟨Z3393,(R (R Z7427 u21 21) u85 85),Z3393,Z3393⟩⟩,⟨⟨Z1133,Z4474,Z1133,Z1133⟩,⟨Z1925,Z5487,Z1925,Z1925⟩,⟨Z2789,Z6660,Z2789,Z2789⟩,⟨Z3618,(R Z7545 u101 101),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3670,(R Z7581 u89 89),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1194,Z4530,Z1194,Z1194⟩,⟨Z1989,Z5586,Z1989,Z1989⟩,⟨(R Z2835 u115 115),Z6899,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z377,Z3864,(R (R Z7672 u21 21) u85 85),Z377⟩,⟨(R u75 Z1394 75),Z4720,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2172,Z5813,Z2172,Z2172⟩,⟨(R Z3046 u115 115),Z7101,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4110,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1570,Z5086,Z1570,Z1570⟩,⟨Z2314,Z6158,Z2314,Z2314⟩,⟨(R (R Z3210 u110 110) u118 118),(R (R Z7229 u21 21) u85 85),(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨Z920,Z4326,Z920,Z920⟩,⟨(R Z1762 u66 66),Z5281,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2628,(R (R Z6468 u21 21) u85 85),Z2628,Z2628⟩,⟨Z3451,Z7455,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z262,Z3721,Z7603,Z262⟩,⟨(R u32 Z1219 32),Z4582,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2032 48),Z5704,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2892 u118 118),Z6969,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z472,Z3883,(R (R Z7709 u89 89) u101 101),Z472⟩,⟨(R u32 Z1432 32),Z4779,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2212 u11 11),Z5855,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3081,(R (R Z7120 u89 89) u101 101),Z3081,Z3081⟩⟩,⟨⟨(R Z669 u73 73),Z4164,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1603 96),Z5141,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2361 48),Z6208,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R Z3260 u111 111),Z7261,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z989,Z4378,Z989,Z989⟩,⟨Z1839,Z5378,Z1839,Z1839⟩,⟨(R Z2675 u115 115),Z6536,(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3496,Z7491,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z293,Z3773,(R (R (R (R Z7635 u21 21) u85 85) u89 89) u101 101),Z293⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4630,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2073 112),Z5742,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2973,Z7025,Z2973,Z2973⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4014,(R Z7769 u101 101),(R (R Z509 u66 66) u73 73)⟩,⟨Z1485,Z4924,Z1485,Z1485⟩,⟨(R u48 Z2247 48),Z5887,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3126 u57 57),Z7143,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z718,Z4216,Z718,Z718⟩,⟨(R u96 Z1643 96),Z5178,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2458 48),Z6340,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3328,Z7405,Z3328,Z3328⟩⟩,⟨⟨(R u68 Z1023 68),Z4434,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R u68 Z1860 68),Z5453,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u54 Z2742 54),(R Z6604 u101 101),(R u54 Z2742 54),(R u54 Z2742 54)⟩,⟨Z3564,(R Z7516 u89 89),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z329,Z3832,(R (R Z7653 u21 21) u85 85),Z329⟩,⟨Z1351,Z4670,Z1351,Z1351⟩,⟨(R Z2135 u73 73),Z5781,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z2996,(R Z7074 u101 101),Z2996,Z2996⟩⟩,⟨⟨(R Z591 u4 4),Z4058,(R Z7817 u101 101),(R Z591 u4 4)⟩,⟨(R u32 Z1530 32),Z5059,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2285 112),Z6080,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3155,Z7202,Z3155,Z3155⟩⟩,⟨⟨Z777,Z4270,Z777,Z777⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5236,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2509 113),(R (R (R Z6449 u21 21) u85 85) u89 89),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3399,(R (R Z7432 u21 21) u85 85),Z3399,Z3399⟩⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z4486,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z1931,Z5503,Z1931,Z1931⟩,⟨Z2797,Z6670,Z2797,Z2797⟩,⟨Z3635,Z7551,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z3688,(R Z7586 u89 89),(R u68 Z187 68)⟩,⟨(R Z1198 u85 85),Z4542,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2001,Z5621,Z2001,Z2001⟩,⟨Z2840,Z6908,Z2840,Z2840⟩⟩,⟨⟨Z382,Z3870,(R (R Z7677 u21 21) u85 85),Z382⟩,⟨(R u75 Z1406 75),Z4732,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2182,Z5819,Z2182,Z2182⟩,⟨Z3052,(R (R (R Z7107 u21 21) u85 85) u89 89),Z3052,Z3052⟩⟩,⟨⟨Z647,Z4124,Z647,Z647⟩,⟨(R u32 Z1575 32),Z5098,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2340,Z6168,Z2340,Z2340⟩,⟨Z3224,(R (R Z7234 u21 21) u85 85),Z3224,Z3224⟩⟩,⟨⟨(R Z930 u66 66),Z4338,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u3 Z1772 3),Z5298,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨Z2648,(R (R Z6477 u21 21) u85 85),Z2648,Z2648⟩,⟨Z3456,(R Z7464 u101 101),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3756,(R Z7611 u101 101),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1235 96),Z4594,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2041 48),Z5720,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2930 113),(R (R (R Z6974 u21 21) u85 85) u101 101),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3974,(R Z7727 u89 89),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1446 96),Z4899,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2218,Z5862,Z2218,Z2218⟩,⟨Z3092,(R Z7126 u89 89),Z3092,Z3092⟩⟩,⟨⟨Z677,Z4174,Z677,Z677⟩,⟨(R u96 Z1607 96),Z5145,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2402 48),Z6222,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7269 u101 101),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z996,Z4392,Z996,Z996⟩,⟨Z1845,Z5389,Z1845,Z1845⟩,⟨(R Z2679 u115 115),Z6558,(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3515,(R (R (R Z7501 u21 21) u85 85) u89 89),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3810,(R (R (R Z7640 u21 21) u85 85) u89 89),(R Z298 u66 66)⟩,⟨Z1312,Z4640,Z1312,Z1312⟩,⟨Z2083,Z5746,Z2083,Z2083⟩,⟨Z2983,(R Z7042 u89 89),Z2983,Z2983⟩⟩,⟨⟨(R u75 Z548 75),Z4024,(R Z7774 u101 101),(R u75 Z548 75)⟩,⟨Z1502,Z4935,Z1502,Z1502⟩,⟨(R u48 Z2254 48),Z5926,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3133,(R Z7149 u101 101),Z3133,Z3133⟩⟩,⟨⟨(R Z723 u110 110),Z4226,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u96 Z1647 96),Z5185,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2466 48),(R Z6372 u101 101),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3337,(R Z7415 u101 101),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z1031 68),Z4446,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1873,Z5473,Z1873,Z1873⟩,⟨(R u54 Z2749 54),(R Z6616 u101 101),(R u54 Z2749 54),(R u54 Z2749 54)⟩,⟨Z3591,Z7528,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z336,Z3849,(R (R Z7658 u21 21) u85 85),Z336⟩,⟨(R Z1355 u89 89),Z4682,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2144,Z5788,Z2144,Z2144⟩,⟨Z3005,Z7080,Z3005,Z3005⟩⟩,⟨⟨(R u75 (R u68 Z599 68) 75),Z4074,(R u75 (R u68 Z599 68) 75),(R u75 (R u68 Z599 68) 75)⟩,⟨(R u32 Z1534 32),Z5063,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2295,Z6115,Z2295,Z2295⟩,⟨(R u54 Z3163 54),Z7208,(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4286,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1723,Z5258,Z1723,Z1723⟩,⟨(R u113 Z2517 113),(R (R Z6454 u21 21) u85 85),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3418,(R Z7437 u89 89),Z3418,Z3418⟩⟩,⟨⟨Z1148,Z4496,Z1148,Z1148⟩,⟨Z1937,Z5507,Z1937,Z1937⟩,⟨(R Z2809 u51 51),Z6698,(R Z2809 u51 51),(R Z2809 u51 51)⟩,⟨Z3642,(R (R (R Z7567 u21 21) u85 85) u89 89),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z3703,Z7590,(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R u32 Z1203 32),Z4556,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2013,Z5643,Z2013,Z2013⟩,⟨Z2872,(R (R Z6934 u21 21) u85 85),Z2872,Z2872⟩⟩,⟨⟨Z389,Z3875,(R (R Z7685 u21 21) u85 85),Z389⟩,⟨(R u32 Z1418 32),Z4744,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2187 u110 110),Z5833,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3066,(R (R Z7111 u21 21) u85 85),Z3066,Z3066⟩⟩,⟨⟨Z654,Z4138,Z654,Z654⟩,⟨(R u32 Z1579 32),Z5104,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R (R (R Z2345 u101 101) u110 110) u111 111),(R (R Z6186 u21 21) u85 85),(R (R (R Z2345 u101 101) u110 110) u111 111),(R (R (R Z2345 u101 101) u110 110) u111 111)⟩,⟨Z3234,(R Z7238 u89 89),Z3234,Z3234⟩⟩,⟨⟨Z936,Z4350,Z936,Z936⟩,⟨Z1796,Z5306,Z1796,Z1796⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6484 u21 21) u85 85),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3463,Z7477,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z276,Z3761,Z7621,Z276⟩,⟨(R u96 Z1242 96),Z4606,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2050 48),Z5727,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2958,(R (R Z6979 u21 21) u85 85),Z2958,Z2958⟩⟩,⟨⟨(R Z485 u2 2),Z3986,(R Z7741 u101 101),(R Z485 u2 2)⟩,⟨(R u96 Z1456 96),Z4910,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u75 Z2225 75),Z5866,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3101,Z7131,Z3101,Z3101⟩⟩,⟨⟨Z693,Z4190,Z693,Z693⟩,⟨(R u32 Z1628 32),Z5158,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2406 48),(R (R Z6301 u21 21) u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7280,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z1014 u4 4),Z4402,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1850,Z5408,Z1850,Z1850⟩,⟨(R u54 (R u49 Z2687 49) 54),(R Z6572 u101 101),(R u54 (R u49 Z2687 49) 54),(R u54 (R u49 Z2687 49) 54)⟩,⟨Z3542,(R (R Z7505 u21 21) u85 85),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z308,Z3823,(R (R (R Z7644 u21 21) u85 85) u101 101),Z308⟩,⟨Z1317,Z4650,Z1317,Z1317⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5751,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2988,Z7047,Z2988,Z2988⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4034,Z7783,(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R Z1516 u85 85),Z5044,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2261 48),Z5951,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3141,Z7159,Z3141,Z3141⟩⟩,⟨⟨(R Z745 u11 11),Z4238,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u96 Z1651 96),Z5192,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2482 112),Z6392,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3375,(R (R (R Z7423 u21 21) u85 85) u89 89),Z3375,Z3375⟩⟩,⟨⟨Z1095,Z4458,Z1095,Z1095⟩,⟨(R (R Z1894 u5 5) u33 33),Z5479,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u54 (R Z2756 u50 50) 54),Z6632,(R u54 (R Z2756 u50 50) 54),(R u54 (R Z2756 u50 50) 54)⟩,⟨Z3614,Z7536,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z346,Z3855,(R (R (R Z7663 u21 21) u85 85) u101 101),Z346⟩,⟨Z1359,Z4696,Z1359,Z1359⟩,⟨Z2158,Z5798,Z2158,Z2158⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7087 u101 101),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u68 Z606 68),Z4086,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u96 Z1548 96),Z5067,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2304,(R (R Z6124 u21 21) u85 85),Z2304,Z2304⟩,⟨(R u54 Z3175 54),(R Z7216 u89 89),(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4296,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5262,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R (R u113 Z2521 113) u115 115),(R (R Z6458 u21 21) u85 85),(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,⟨Z3434,(R Z7445 u101 101),Z3434,Z3434⟩⟩,⟨⟨Z1173,Z4510,Z1173,Z1173⟩,⟨Z1963,Z5538,Z1963,Z1963⟩,⟨Z2817,Z6710,Z2817,Z2817⟩,⟨Z3654,(R (R Z7571 u21 21) u85 85),Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z3665,(R (R Z7577 u21 21) u85 85),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨Z1191,Z4522,Z1191,Z1191⟩,⟨(R (R Z1976 u110 110) u118 118),Z5581,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2828,(R Z6890 u89 89),Z2828,Z2828⟩⟩,⟨⟨(R Z352 u67 67),Z3861,(R (R Z7669 u21 21) u85 85),(R Z352 u67 67)⟩,⟨Z1378,Z4714,Z1378,Z1378⟩,⟨Z2166,Z5809,Z2166,Z2166⟩,⟨Z3035,Z7098,Z3035,Z3035⟩⟩,⟨⟨Z628,Z4098,Z628,Z628⟩,⟨(R u96 Z1559 96),Z5072,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2311,Z6148,Z2311,Z2311⟩,⟨(R Z3206 u118 118),Z7224,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4314,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1759,Z5267,Z1759,Z1759⟩,⟨(R u113 Z2557 113),(R (R (R Z6464 u21 21) u85 85) u101 101),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3446,Z7452,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z3716,(R Z7597 u101 101),(R (R Z244 u85 85) u101 101)⟩,⟨(R u32 Z1215 32),Z4574,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2028 u111 111),Z5658,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R Z2888 u118 118),Z6957,(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨Z403,Z3880,(R Z7701 u89 89),Z403⟩,⟨(R u32 Z1426 32),Z4763,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2201,Z5849,Z2201,Z2201⟩,⟨Z3077,(R (R Z7117 u21 21) u85 85),Z3077,Z3077⟩⟩,⟨⟨(R Z665 u73 73),Z4154,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1600 96),Z5133,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2352 48),Z6198,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3255,(R Z7249 u101 101),Z3255,Z3255⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4366,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1818,Z5373,Z1818,Z1818⟩,⟨Z2672,(R (R Z6492 u21 21) u85 85),Z2672,Z2672⟩,⟨Z3491,Z7487,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z287,Z3767,Z7632,Z287⟩,⟨Z1255,Z4622,Z1255,Z1255⟩,⟨(R u112 Z2067 112),Z5738,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2968 u50 50) u57 57),Z6998,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4006,Z7752,(R (R Z506 u66 66) u73 73)⟩,⟨Z1473,Z4919,Z1473,Z1473⟩,⟨(R Z2236 u111 111),Z5871,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3109,Z7139,Z3109,Z3109⟩⟩,⟨⟨Z703,Z4210,Z703,Z703⟩,⟨(R u32 Z1636 32),Z5167,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2411 48),(R Z6320 u101 101),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3322,Z7402,Z3322,Z3322⟩⟩,⟨⟨Z1019,Z4422,Z1019,Z1019⟩,⟨(R u68 Z1857 68),Z5423,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R (R Z2731 u85 85) u101 101) u118 118),Z6598,(R (R (R Z2731 u85 85) u101 101) u118 118),(R (R (R Z2731 u85 85) u101 101) u118 118)⟩,⟨Z3560,(R (R Z7511 u21 21) u85 85),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u3 Z319 3),Z3829,(R (R Z7650 u21 21) u85 85),(R u3 Z319 3)⟩,⟨Z1348,Z4662,Z1348,Z1348⟩,⟨(R Z2131 u73 73),Z5764,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z2993,(R (R Z7070 u21 21) u85 85),Z2993,Z2993⟩⟩,⟨⟨(R (R Z587 u4 4) u11 11),Z4052,(R Z7802 u101 101),(R (R Z587 u4 4) u11 11)⟩,⟨(R u32 Z1521 32),Z5056,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2279 112),Z6068,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3152,Z7193,Z3152,Z3152⟩⟩,⟨⟨(R u75 Z762 75),Z4258,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u96 Z1656 96),Z5217,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z6428,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3394,(R (R Z7428 u21 21) u85 85),Z3394,Z3394⟩⟩,⟨⟨Z1138,Z4478,Z1138,Z1138⟩,⟨(R u54 Z1927 54),Z5493,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2791,Z6664,Z2791,Z2791⟩,⟨Z3619,Z7546,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z3671,(R Z7582 u89 89),(R u68 Z184 68)⟩,⟨(R Z1195 u85 85),Z4534,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1990,Z5603,Z1990,Z1990⟩,⟨(R Z2836 u115 115),Z6903,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨(R Z378 u4 4),Z3866,(R (R Z7674 u21 21) u85 85),(R Z378 u4 4)⟩,⟨(R u75 Z1396 75),Z4722,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2176,Z5814,Z2176,Z2176⟩,⟨(R Z3047 u115 115),Z7103,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4114,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1572,Z5091,Z1572,Z1572⟩,⟨Z2315,Z6159,Z2315,Z2315⟩,⟨Z3211,(R (R (R Z7230 u21 21) u85 85) u101 101),Z3211,Z3211⟩⟩,⟨⟨Z922,Z4330,Z922,Z922⟩,⟨(R Z1763 u66 66),Z5283,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2645,(R (R Z6469 u21 21) u85 85),Z2645,Z2645⟩,⟨Z3452,Z7458,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z263,Z3733,(R Z7605 u101 101),Z263⟩,⟨(R u32 Z1221 32),Z4586,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2035 48),Z5705,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2921 113),(R (R (R Z6971 u21 21) u85 85) u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z475,Z3884,(R Z7719 u89 89),Z475⟩,⟨(R u96 Z1440 96),Z4809,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2213 u11 11),Z5856,(R Z2213 u11 11),(R Z2213 u11 11)⟩,⟨Z3086,(R Z7122 u89 89),Z3086,Z3086⟩⟩,⟨⟨(R Z670 u73 73),Z4166,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1604 96),Z5142,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2362 48),Z6210,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R Z3261 u111 111),Z7262,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z990,Z4382,Z990,Z990⟩,⟨(R Z1840 u4 4),Z5380,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R Z2676 u115 115),(R Z6540 u101 101),(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3510,(R Z7493 u101 101),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3774,(R (R (R Z7636 u21 21) u85 85) u89 89),(R Z294 u66 66)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4632,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2074 112),Z5743,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2978,Z7032,Z2978,Z2978⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4018,(R Z7770 u101 101),(R (R Z510 u66 66) u73 73)⟩,⟨(R Z1488 u21 21),Z4926,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u48 Z2248 48),(R (R Z5906 u21 21) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3127 u57 57),(R Z7145 u101 101),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R Z719 u110 110),Z4218,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u96 Z1644 96),Z5179,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2461 48),(R (R Z6353 u21 21) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3331,Z7408,Z3331,Z3331⟩⟩,⟨⟨(R u68 Z1025 68),Z4438,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u68 Z1863 68),Z5455,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u54 Z2743 54),(R Z6606 u101 101),(R u54 Z2743 54),(R u54 Z2743 54)⟩,⟨Z3572,(R Z7520 u89 89),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z330,Z3842,(R (R Z7654 u21 21) u85 85),Z330⟩,⟨Z1352,Z4674,Z1352,Z1352⟩,⟨Z2136,Z5784,Z2136,Z2136⟩,⟨Z2997,Z7075,Z2997,Z2997⟩⟩,⟨⟨(R u75 (R u68 Z593 68) 75),Z4062,Z7829,(R u75 (R u68 Z593 68) 75)⟩,⟨(R u32 Z1531 32),Z5060,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2286 112),Z6088,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3156,(R (R Z7203 u21 21) u85 85),Z3156,Z3156⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4274,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5242,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2510 113),(R (R (R Z6450 u21 21) u85 85) u89 89),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3412,(R (R Z7433 u21 21) u85 85),Z3412,Z3412⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z4490,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u54 Z1932 54),Z5504,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨Z2803,Z6672,Z2803,Z2803⟩,⟨Z3637,Z7553,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z3697,(R Z7587 u89 89),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨Z1199,Z4546,Z1199,Z1199⟩,⟨Z2002,Z5624,Z2002,Z2002⟩,⟨(R u54 Z2841 54),Z6913,(R u54 Z2841 54),(R u54 Z2841 54)⟩⟩,⟨⟨Z383,Z3871,(R (R Z7682 u21 21) u85 85),Z383⟩,⟨(R Z1408 u89 89),Z4733,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R Z2183 u110 110),Z5824,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3054,(R (R Z7108 u21 21) u85 85),Z3054,Z3054⟩⟩,⟨⟨Z648,Z4126,Z648,Z648⟩,⟨(R u32 Z1576 32),Z5100,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R (R (R Z2342 u101 101) u110 110) u111 111),Z6178,(R (R (R Z2342 u101 101) u110 110) u111 111),(R (R (R Z2342 u101 101) u110 110) u111 111)⟩,⟨Z3228,(R (R Z7235 u21 21) u85 85),Z3228,Z3228⟩⟩,⟨⟨(R Z932 u66 66),Z4342,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u3 Z1774 3),Z5303,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z6478 u21 21) u85 85),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3458,Z7468,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3758,Z7615,(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1236 96),Z4596,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2044 48),Z5721,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2933 113),(R (R Z6975 u21 21) u85 85),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z482 u9 9),Z3976,(R Z7733 u101 101),(R Z482 u9 9)⟩,⟨(R u96 Z1450 96),Z4900,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u75 Z2219 75),Z5863,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3093,(R Z7127 u89 89),Z3093,Z3093⟩⟩,⟨⟨Z678,Z4178,Z678,Z678⟩,⟨(R u96 Z1608 96),Z5146,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2403 48),Z6224,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7270 u101 101),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1002,Z4394,Z1002,Z1002⟩,⟨Z1846,Z5393,Z1846,Z1846⟩,⟨Z2681,Z6560,Z2681,Z2681⟩,⟨Z3533,(R (R Z7502 u21 21) u85 85),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3813,(R (R (R Z7641 u21 21) u85 85) u89 89),(R Z299 u66 66)⟩,⟨Z1314,Z4642,Z1314,Z1314⟩,⟨Z2084,Z5747,Z2084,Z2084⟩,⟨Z2984,Z7043,Z2984,Z2984⟩⟩,⟨⟨(R u75 Z557 75),Z4026,(R Z7775 u101 101),(R u75 Z557 75)⟩,⟨Z1508,Z4960,Z1508,Z1508⟩,⟨(R u48 Z2255 48),Z5930,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3134,(R Z7150 u101 101),Z3134,Z3134⟩⟩,⟨⟨Z738,Z4230,Z738,Z738⟩,⟨(R u96 Z1648 96),Z5186,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2467 48),Z6380,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3339,Z7416,Z3339,Z3339⟩⟩,⟨⟨(R u68 Z1034 68),Z4450,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z1874,Z5476,Z1874,Z1874⟩,⟨(R u54 Z2750 54),(R Z6620 u101 101),(R u54 Z2750 54),(R u54 Z2750 54)⟩,⟨Z3595,(R Z7531 u101 101),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z340,Z3850,(R (R Z7659 u21 21) u85 85),Z340⟩,⟨(R Z1356 u89 89),Z4686,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2145,Z5792,Z2145,Z2145⟩,⟨Z3006,Z7081,Z3006,Z3006⟩⟩,⟨⟨(R u75 (R u68 Z600 68) 75),Z4078,(R u75 (R u68 Z600 68) 75),(R u75 (R u68 Z600 68) 75)⟩,⟨(R u32 Z1535 32),Z5064,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2300,Z6120,Z2300,Z2300⟩,⟨Z3165,Z7211,Z3165,Z3165⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4288,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5259,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u113 Z2518 113),(R (R Z6455 u21 21) u85 85),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3420,(R Z7441 u89 89),Z3420,Z3420⟩⟩,⟨⟨Z1154,Z4498,Z1154,Z1154⟩,⟨(R u54 Z1941 54),Z5508,(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R Z2810 u51 51),Z6700,(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3644,(R (R Z7568 u21 21) u85 85),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z3704,Z7591,(R u68 (R Z192 u67 67) 68)⟩,⟨(R u32 Z1206 32),Z4558,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2022,Z5648,Z2022,Z2022⟩,⟨Z2873,Z6939,Z2873,Z2873⟩⟩,⟨⟨(R u68 Z391 68),Z3876,(R (R Z7686 u21 21) u85 85),(R u68 Z391 68)⟩,⟨(R u32 Z1419 32),Z4745,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2188 u110 110),Z5835,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3067,(R (R Z7112 u21 21) u85 85),Z3067,Z3067⟩⟩,⟨⟨Z658,Z4142,Z658,Z658⟩,⟨(R u32 Z1580 32),Z5110,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R (R Z2346 u101 101) u110 110),(R (R Z6188 u21 21) u85 85),(R (R Z2346 u101 101) u110 110),(R (R Z2346 u101 101) u110 110)⟩,⟨Z3235,(R Z7239 u89 89),Z3235,Z3235⟩⟩,⟨⟨Z941,Z4352,Z941,Z941⟩,⟨(R Z1812 u115 115),Z5308,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨Z2665,(R (R Z6485 u21 21) u85 85),Z2665,Z2665⟩,⟨Z3464,Z7478,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z277,Z3762,Z7622,Z277⟩,⟨(R u96 Z1244 96),Z4610,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2058 112),Z5728,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2959,(R (R Z6980 u21 21) u85 85),Z2959,Z2959⟩⟩,⟨⟨Z497,Z3990,(R Z7742 u101 101),Z497⟩,⟨(R u96 Z1457 96),Z4912,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2229,Z5867,Z2229,Z2229⟩,⟨Z3103,Z7133,Z3103,Z3103⟩⟩,⟨⟨Z694,Z4194,Z694,Z694⟩,⟨(R u32 Z1629 32),Z5160,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2407 48),(R (R Z6302 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7287,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z1015 u4 4),Z4406,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u68 Z1851 68),Z5409,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u49 Z2692 49),Z6580,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3553,(R (R Z7506 u21 21) u85 85),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z309,Z3824,(R (R Z7645 u21 21) u85 85),Z309⟩,⟨Z1327,Z4654,Z1327,Z1327⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5757,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2989,Z7049,Z2989,Z2989⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z4038,Z7785,(R u75 (R Z563 u67 67) 75)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5047,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2269 112),(R (R Z6053 u21 21) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3143,Z7160,Z3143,Z3143⟩⟩,⟨⟨(R Z747 u11 11),Z4242,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1652 96),Z5197,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2483 112),(R (R Z6401 u21 21) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3378,(R (R Z7424 u21 21) u85 85),Z3378,Z3378⟩⟩,⟨⟨(R u54 Z1113 54),Z4462,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R (R Z1896 u5 5) u33 33),Z5480,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u54 (R Z2757 u50 50) 54),Z6644,(R u54 (R Z2757 u50 50) 54),(R u54 (R Z2757 u50 50) 54)⟩,⟨Z3615,Z7537,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z347 u67 67),Z3856,(R (R (R Z7664 u21 21) u85 85) u101 101),(R Z347 u67 67)⟩,⟨Z1360,Z4698,Z1360,Z1360⟩,⟨Z2159,Z5800,Z2159,Z2159⟩,⟨(R (R Z3023 u51 51) u57 57),Z7089,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u68 Z611 68),Z4090,(R u68 Z611 68),(R u68 Z611 68)⟩,⟨(R u96 Z1549 96),Z5068,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2305,(R Z6127 u89 89),Z2305,Z2305⟩,⟨(R u54 Z3176 54),Z7217,(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4298,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1749,Z5263,Z1749,Z1749⟩,⟨(R u113 Z2550 113),(R (R Z6459 u21 21) u85 85),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3436,Z7446,Z3436,Z3436⟩⟩,⟨⟨(R Z1174 u21 21),Z4512,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R (R (R Z1971 u101 101) u110 110) u118 118),Z5540,(R (R (R Z1971 u101 101) u110 110) u118 118),(R (R (R Z1971 u101 101) u110 110) u118 118)⟩,⟨Z2821,Z6712,Z2821,Z2821⟩,⟨Z3656,(R (R Z7572 u21 21) u85 85),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3666,(R Z7578 u89 89),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1192,Z4526,Z1192,Z1192⟩,⟨Z1977,Z5583,Z1977,Z1977⟩,⟨Z2833,Z6892,Z2833,Z2833⟩⟩,⟨⟨Z353,Z3862,(R (R Z7670 u21 21) u85 85),Z353⟩,⟨(R Z1383 u11 11),Z4716,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨Z2170,Z5811,Z2170,Z2170⟩,⟨Z3037,(R Z7099 u101 101),Z3037,Z3037⟩⟩,⟨⟨Z634,Z4102,Z634,Z634⟩,⟨(R u96 Z1560 96),Z5077,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2312,Z6155,Z2312,Z2312⟩,⟨(R Z3207 u110 110),(R (R (R Z7227 u21 21) u85 85) u89 89),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4318,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R Z1760 u66 66),Z5272,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u113 Z2558 113),(R (R Z6465 u21 21) u85 85),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3447,(R Z7453 u101 101),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z247,Z3718,Z7598,Z247⟩,⟨(R u32 Z1216 32),Z4576,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2029 u101 101) u111 111),Z5679,(R (R Z2029 u101 101) u111 111),(R (R Z2029 u101 101) u111 111)⟩,⟨(R Z2890 u118 118),(R (R Z6959 u21 21) u85 85),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z459,Z3881,(R Z7702 u89 89),Z459⟩,⟨(R u32 Z1430 32),Z4773,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2203,Z5852,Z2203,Z2203⟩,⟨Z3078,(R Z7118 u89 89),Z3078,Z3078⟩⟩,⟨⟨(R Z666 u73 73),Z4158,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1601 96),Z5139,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2359 48),Z6200,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R Z3258 u111 111),Z7254,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4370,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1821,Z5374,Z1821,Z1821⟩,⟨Z2673,(R (R Z6504 u89 89) u101 101),Z2673,Z2673⟩,⟨Z3493,Z7488,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z288,Z3769,(R (R (R Z7633 u21 21) u85 85) u89 89),Z288⟩,⟨(R (R Z1275 u9 9) u17 17),Z4624,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2070 112),Z5739,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6999,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4010,Z7753,(R (R Z507 u66 66) u73 73)⟩,⟨Z1476,Z4922,Z1476,Z1476⟩,⟨Z2242,Z5872,Z2242,Z2242⟩,⟨Z3115,Z7141,Z3115,Z3115⟩⟩,⟨⟨Z705,Z4212,Z705,Z705⟩,⟨(R u32 Z1638 32),Z5173,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2456 48),Z6324,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3324,(R Z7403 u101 101),Z3324,Z3324⟩⟩,⟨⟨(R u68 Z1021 68),Z4426,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1858,Z5427,Z1858,Z1858⟩,⟨(R u54 Z2736 54),Z6600,(R u54 Z2736 54),(R u54 Z2736 54)⟩,⟨Z3561,(R Z7513 u89 89),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z320,Z3830,(R (R Z7651 u21 21) u85 85),Z320⟩,⟨Z1349,Z4664,Z1349,Z1349⟩,⟨(R Z2133 u73 73),Z5765,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z2994,Z7072,Z2994,Z2994⟩⟩,⟨⟨(R Z588 u11 11),Z4054,(R Z7804 u101 101),(R Z588 u11 11)⟩,⟨(R u32 Z1522 32),Z5057,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2280 112),(R Z6070 u101 101),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3153,Z7200,Z3153,Z3153⟩⟩,⟨⟨(R u75 Z767 75),Z4262,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1657 96),Z5224,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2507 113),Z6436,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3395,(R (R Z7430 u21 21) u85 85),Z3395,Z3395⟩⟩,⟨⟨(R Z1142 u85 85),Z4482,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1929,Z5499,Z1929,Z1929⟩,⟨Z2795,Z6665,Z2795,Z2795⟩,⟨Z3620,Z7549,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z3680,(R Z7584 u89 89),(R u68 Z185 68)⟩,⟨(R Z1196 u85 85),Z4536,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1993,Z5608,Z1993,Z1993⟩,⟨(R Z2838 u115 115),(R (R Z6905 u21 21) u85 85),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R Z379 u4 4),Z3868,(R (R Z7675 u21 21) u85 85),(R Z379 u4 4)⟩,⟨(R u75 Z1403 75),Z4726,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2177,Z5815,Z2177,Z2177⟩,⟨(R Z3049 u115 115),Z7104,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4118,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1573 32),Z5093,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2318,Z6162,Z2318,Z2318⟩,⟨Z3222,(R (R Z7231 u21 21) u85 85),Z3222,Z3222⟩⟩,⟨⟨Z924,Z4334,Z924,Z924⟩,⟨Z1765,Z5287,Z1765,Z1765⟩,⟨Z2646,(R (R Z6470 u21 21) u85 85),Z2646,Z2646⟩,⟨Z3454,Z7459,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z267,Z3735,(R Z7608 u101 101),Z267⟩,⟨(R u96 Z1229 96),Z4588,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2038 48),Z5707,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2924 113),(R (R Z6972 u21 21) u85 85),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z478,Z3885,(R Z7720 u89 89),Z478⟩,⟨(R u96 Z1444 96),Z4854,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2214 u11 11),Z5858,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3087,(R Z7124 u89 89),Z3087,Z3087⟩⟩,⟨⟨Z671,Z4170,Z671,Z671⟩,⟨(R u96 Z1605 96),Z5143,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2363 48),Z6212,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R Z3262 u111 111),Z7263,(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨Z991,Z4386,Z991,Z991⟩,⟨(R Z1843 u4 4),Z5386,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R Z2677 u115 115),Z6548,(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3512,Z7497,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3793,(R (R (R Z7637 u21 21) u85 85) u89 89),(R Z295 u66 66)⟩,⟨Z1307,Z4634,Z1307,Z1307⟩,⟨(R u112 Z2076 112),Z5744,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2979,Z7034,Z2979,Z2979⟩⟩,⟨⟨(R u75 Z544 75),Z4020,(R Z7772 u101 101),(R u75 Z544 75)⟩,⟨Z1489,Z4932,Z1489,Z1489⟩,⟨(R u48 Z2249 48),Z5914,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3130 u57 57),(R Z7146 u101 101),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R Z720 u110 110),Z4222,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u96 Z1645 96),Z5183,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2462 48),(R (R Z6354 u21 21) u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3333,Z7410,Z3333,Z3333⟩⟩,⟨⟨(R u68 Z1027 68),Z4442,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u68 Z1864 68),Z5459,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u54 Z2744 54),(R Z6608 u101 101),(R u54 Z2744 54),(R u54 Z2744 54)⟩,⟨Z3575,(R Z7523 u101 101),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z334,Z3847,(R (R Z7656 u21 21) u85 85),Z334⟩,⟨Z1353,Z4676,Z1353,Z1353⟩,⟨Z2139,Z5785,Z2139,Z2139⟩,⟨Z2998,Z7076,Z2998,Z2998⟩⟩,⟨⟨(R u75 Z594 75),Z4066,Z7837,(R u75 Z594 75)⟩,⟨(R u32 Z1532 32),Z5061,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2287 112),Z6092,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3157,Z7205,Z3157,Z3157⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4278,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5247,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2515 113),(R (R (R Z6452 u21 21) u85 85) u89 89),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3415,(R Z7434 u89 89),Z3415,Z3415⟩⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z4492,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u54 Z1934 54),Z5505,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2807,Z6692,Z2807,Z2807⟩,⟨Z3639,Z7555,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z3699,Z7588,(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨(R Z1200 u85 85),Z4550,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2009,Z5628,Z2009,Z2009⟩,⟨(R u54 Z2852 54),Z6914,(R u54 Z2852 54),(R u54 Z2852 54)⟩⟩,⟨⟨(R u68 Z385 68),Z3873,(R (R Z7683 u21 21) u85 85),(R u68 Z385 68)⟩,⟨Z1413,Z4734,Z1413,Z1413⟩,⟨(R Z2184 u110 110),Z5828,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z3055,(R (R Z7109 u21 21) u85 85),Z3055,Z3055⟩⟩,⟨⟨Z652,Z4130,Z652,Z652⟩,⟨(R u32 Z1577 32),Z5101,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R (R (R Z2343 u101 101) u110 110) u111 111),Z6180,(R (R (R Z2343 u101 101) u110 110) u111 111),(R (R (R Z2343 u101 101) u110 110) u111 111)⟩,⟨Z3229,(R (R Z7236 u21 21) u85 85),Z3229,Z3229⟩⟩,⟨⟨(R Z933 u66 66),Z4344,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u3 Z1783 3),Z5304,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6480 u21 21) u85 85),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3460,Z7470,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3759,Z7617,(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1238 96),Z4598,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2047 48),Z5722,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2936 113),(R (R Z6976 u21 21) u85 85),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3978,Z7734,(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1451 96),Z4903,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2223,Z5864,Z2223,Z2223⟩,⟨Z3094,Z7128,Z3094,Z3094⟩⟩,⟨⟨Z679,Z4182,Z679,Z679⟩,⟨Z1624,Z5147,Z1624,Z1624⟩,⟨(R u48 Z2404 48),Z6226,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7275,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1004,Z4396,Z1004,Z1004⟩,⟨Z1847,Z5394,Z1847,Z1847⟩,⟨(R u54 (R u49 Z2682 49) 54),Z6564,(R u54 (R u49 Z2682 49) 54),(R u54 (R u49 Z2682 49) 54)⟩,⟨Z3536,(R (R Z7503 u21 21) u85 85),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z300,Z3820,(R (R (R Z7642 u21 21) u85 85) u89 89),Z300⟩,⟨Z1315,Z4646,Z1315,Z1315⟩,⟨(R (R Z2105 u9 9) u33 33),Z5748,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2985,Z7044,Z2985,Z2985⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4030,Z7780,(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5007,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2259 48),Z5942,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3135,(R Z7151 u101 101),Z3135,Z3135⟩⟩,⟨⟨Z739,Z4234,Z739,Z739⟩,⟨(R u96 Z1649 96),Z5188,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2471 48),Z6388,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3341,Z7419,Z3341,Z3341⟩⟩,⟨⟨(R u68 Z1035 68),Z4452,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z1879,Z5477,Z1879,Z1879⟩,⟨(R u54 Z2754 54),(R Z6624 u101 101),(R u54 Z2754 54),(R u54 Z2754 54)⟩,⟨Z3596,Z7533,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z341,Z3852,(R (R (R Z7660 u21 21) u85 85) u101 101),Z341⟩,⟨(R Z1357 u89 89),Z4690,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2146,Z5794,Z2146,Z2146⟩,⟨Z3009,(R (R Z7083 u21 21) u85 85),Z3009,Z3009⟩⟩,⟨⟨(R u75 Z601 75),Z4080,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u96 Z1546 96),Z5065,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2301,(R (R Z6121 u21 21) u85 85),Z2301,Z2301⟩,⟨(R u54 Z3166 54),Z7212,(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4290,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5260,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2519 113),(R (R Z6456 u21 21) u85 85),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3432,(R Z7443 u89 89),Z3432,Z3432⟩⟩,⟨⟨Z1167,Z4502,Z1167,Z1167⟩,⟨(R u54 Z1943 54),Z5534,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R Z2813 u51 51),Z6704,(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3649,(R (R Z7569 u21 21) u85 85),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z221 65),Z3706,Z7594,(R u65 Z221 65)⟩,⟨(R u32 Z1209 32),Z4562,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2024 u101 101) u111 111),Z5649,(R (R Z2024 u101 101) u111 111),(R (R Z2024 u101 101) u111 111)⟩,⟨Z2876,(R (R Z6947 u21 21) u85 85),Z2876,Z2876⟩⟩,⟨⟨(R u68 Z392 68),Z3877,(R (R Z7687 u21 21) u85 85),(R u68 Z392 68)⟩,⟨(R u32 Z1420 32),Z4748,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2189,Z5836,Z2189,Z2189⟩,⟨Z3073,(R (R Z7114 u21 21) u85 85),Z3073,Z3073⟩⟩,⟨⟨Z659,Z4146,Z659,Z659⟩,⟨(R u32 Z1581 32),Z5116,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2349 48),(R Z6192 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3236,(R Z7241 u89 89),Z3236,Z3236⟩⟩,⟨⟨(R u3 Z944 3),Z4354,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5309,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨Z2669,(R (R Z6488 u21 21) u85 85),Z2669,Z2669⟩,⟨Z3465,Z7484,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z281,Z3763,Z7627,Z281⟩,⟨(R u96 Z1245 96),Z4614,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2061 112),Z5731,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2962,(R (R Z6981 u21 21) u85 85),Z2962,Z2962⟩⟩,⟨⟨Z498,Z3994,(R Z7744 u101 101),Z498⟩,⟨(R u96 Z1458 96),Z4915,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u75 Z2230 75),Z5868,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3104,Z7135,Z3104,Z3104⟩⟩,⟨⟨Z695,Z4198,Z695,Z695⟩,⟨(R u32 Z1631 32),Z5161,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2408 48),(R (R Z6304 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7288,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1016,Z4410,Z1016,Z1016⟩,⟨(R u68 Z1853 68),Z5413,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u49 Z2693 49),Z6590,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3555,(R (R Z7508 u21 21) u85 85),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z310,Z3826,(R (R Z7646 u21 21) u85 85),Z310⟩,⟨Z1330,Z4656,Z1330,Z1330⟩,⟨Z2110,Z5758,Z2110,Z2110⟩,⟨Z2990,Z7050,Z2990,Z2990⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4042,Z7792,(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5048,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2273 112),(R (R Z6056 u21 21) u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3145,Z7168,Z3145,Z3145⟩⟩,⟨⟨Z748,Z4246,Z748,Z748⟩,⟨(R u96 Z1653 96),Z5203,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2484 112),(R (R Z6402 u21 21) u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3380,(R (R Z7425 u21 21) u85 85),Z3380,Z3380⟩⟩,⟨⟨(R u54 Z1114 54),Z4466,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R (R Z1897 u5 5) u33 33),Z5484,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u54 (R Z2759 u50 50) 54),Z6648,(R u54 (R Z2759 u50 50) 54),(R u54 (R Z2759 u50 50) 54)⟩,⟨Z3616,(R Z7539 u101 101),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z348 u67 67),Z3858,(R (R (R Z7665 u21 21) u85 85) u101 101),(R Z348 u67 67)⟩,⟨Z1362,Z4702,Z1362,Z1362⟩,⟨Z2162,Z5803,Z2162,Z2162⟩,⟨(R (R Z3025 u51 51) u57 57),Z7091,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z618,Z4092,Z618,Z618⟩,⟨(R u96 Z1556 96),Z5069,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2306,Z6130,Z2306,Z2306⟩,⟨Z3181,(R Z7219 u101 101),Z3181,Z3181⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4302,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1750,Z5264,Z1750,Z1750⟩,⟨(R u113 Z2551 113),(R (R Z6460 u21 21) u85 85),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3437,Z7447,Z3437,Z3437⟩⟩,⟨⟨Z1180,Z4514,Z1180,Z1180⟩,⟨(R (R Z1972 u101 101) u110 110),Z5541,(R (R Z1972 u101 101) u110 110),(R (R Z1972 u101 101) u110 110)⟩,⟨Z2822,Z6887,Z2822,Z2822⟩,⟨Z3658,(R (R Z7574 u21 21) u85 85),Z3658,Z3658⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42669 ok42669)
