import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s34312 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3260709) (lf 548875) (lf 548875)) (node (lf 100617059377319) (lf 9297843639466133225488) (lf 100617059377319) (lf 100617059377319)) (node (lf 118211393151111) (lf 7896044233139708969014) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638257831) (lf 9126969352) (lf 15638257831) (lf 15638257831))) (node (node (lf 95117487743109) (lf 3391835) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879702695) (lf 7600842268271616311320) (lf 11879702695) (lf 11879702695)) (node (lf 130306960629901) (lf 137449759055994) (lf 130306960629901) (lf 130306960629901)) (node (lf 16174932143) (lf 1044946173620453388) (lf 16174932143) (lf 16174932143))) (node (node (lf 1237015) (lf 3473791) (lf 1237015) (lf 1237015)) (node (lf 3825655833) (lf 9297996768450533867548) (lf 3825655833) (lf 3825655833)) (node (lf 12618104422856315822102) (lf 107762944606228) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 1153058410315186392) (lf 11140382740) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 981886983952621714) (lf 819747495654899752) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819226783) (lf 9297942731852075089960) (lf 12819226783) (lf 12819226783)) (node (lf 14832738461) (lf 1125991177113255974) (lf 14832738461) (lf 14832738461)) (node (lf 2105585) (lf 127554355527716) (lf 2105585) (lf 2105585)))) (node (node (node (lf 11208302727) (lf 3522861) (lf 11208302727) (lf 11208302727)) (node (lf 97318121824421) (lf 7379454313390888255504) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135754527527676485877828) (lf 9298122883533751631926) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136905372803301) (lf 1044946173352017928) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 43433863553039) (lf 3309923) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879702701) (lf 7896134288639582126104) (lf 11879702701) (lf 11879702701)) (node (lf 14027448519) (lf 1062938031873163272) (lf 14027448519) (lf 14027448519)) (node (lf 16175177905) (lf 7231799294908138962958) (lf 16175177905) (lf 16175177905))) (node (node (lf 7895918115861830975622) (lf 981863889644314640) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1531963) (lf 7379454321087469649950) (lf 1531963) (lf 1531963)) (node (lf 5973401673) (lf 17248206870) (lf 5973401673) (lf 5973401673)) (node (lf 13946306041455445884986) (lf 15570108436) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 17044242358287) (lf 1080959575597277230) (lf 17044242358287) (lf 17044242358287)) (node (lf 2105535) (lf 7379535391378320605224) (lf 2105535) (lf 2105535)) (node (lf 14967038159) (lf 17248600134) (lf 14967038159) (lf 14967038159)) (node (lf 3547567) (lf 1062960573874798630) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1188989886728962057) (lf 3522881) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 8560081976655523119240) (lf 7896107262643771342864) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560262142083443769540) (lf 9371909862027747311674) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8255283307) (lf 882782497342128140) (lf 8255283307) (lf 8255283307))) (node (node (lf 783713206245908614) (lf 3482023) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 4094074917) (lf 8855148809891132719132) (lf 4094074917) (lf 4094074917)) (node (lf 7583965257) (lf 17248124940) (lf 7583965257) (lf 7583965257)) (node (lf 66528440148023) (lf 107761669537806) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 828750302635278472) (lf 1134990677303123992) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8389107771) (lf 8043591150937750011934) (lf 8389107771) (lf 8389107771)) (node (lf 67626206978075) (lf 17248239642) (lf 67626206978075) (lf 67626206978075)) (node (lf 1144052310303523002) (lf 1126010967584358422) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 8191210140627843104918) (lf 1117002666804314179) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1630403) (lf 7822230229749414133804) (lf 1630403) (lf 1630403)) (node (lf 1827025) (lf 137452510781562) (lf 1827025) (lf 1827025)) (node (lf 3457297) (lf 135253084520516) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1006739467) (lf 3375437) (lf 1006739467) (lf 1006739467)) (node (lf 12684992677) (lf 6420178589958019465240) (lf 12684992677) (lf 12684992677)) (node (lf 100344827939109294114897932) (lf 9371909876321398472788) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057823949) (lf 90169349013516) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 79724190736521) (lf 3473785) (lf 79724190736521) (lf 79724190736521)) (node (lf 7986405415) (lf 6862999529118679597084) (lf 7986405415) (lf 7986405415)) (node (lf 6241820693) (lf 111060204920846) (lf 6241820693) (lf 6241820693)) (node (lf 140204310192311) (lf 135249460641806) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10404224882845128286218) (lf 1080949679992627228) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4228341807) (lf 9297996769550045495326) (lf 4228341807) (lf 4228341807)) (node (lf 8389369947) (lf 1044925284308811812) (lf 8389369947) (lf 8389369947)) (node (lf 115457138711704186634616894) (lf 1126010967852793882) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 160532187643941) (lf 1117012562409111619) (lf 160532187643941) (lf 160532187643941)) (node (lf 7822338331541218279556) (lf 9150485876150976970798) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990885) (lf 1157562559026380908) (lf 1990885) (lf 1990885)) (node (lf 3522841) (lf 129757942218856) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1204359) (lf 3211559) (lf 1204359) (lf 1204359)) (node (lf 1035923583082487942) (lf 7379400270195359711248) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8486430125394151096454) (lf 7896107283534492270646) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781959) (lf 6125012661583527231496) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552966797) (lf 3318163) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226767) (lf 7822230218754297856024) (lf 12819226767) (lf 12819226767)) (node (lf 8707854109071898132620) (lf 725162012505718792) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114456239) (lf 135249326424076) (lf 17114456239) (lf 17114456239))) (node (node (lf 47832447049751) (lf 702640711203520528) (lf 47832447049751) (lf 47832447049751)) (node (lf 8120639529) (lf 8043708243428550230044) (lf 8120639529) (lf 8120639529)) (node (lf 135804250415255) (lf 2105364) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056315) (lf 13153894420) (lf 2056315) (lf 2056315))) (node (node (lf 51129237069845) (lf 963862685005930536) (lf 51129237069845) (lf 51129237069845)) (node (lf 516153) (lf 7527082322370501181480) (lf 516153) (lf 516153)) (node (lf 6376087631) (lf 13154656324) (lf 6376087631) (lf 6376087631)) (node (lf 3219847) (lf 7305793449980110340134) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355835527) (lf 3195187) (lf 13355835527) (lf 13355835527)) (node (lf 97318121824393) (lf 9297915697060171284496) (lf 97318121824393) (lf 97318121824393)) (node (lf 119310502125765) (lf 9372062982216054931510) (lf 119310502125765) (lf 119310502125765)) (node (lf 136904835899561) (lf 137448081276936) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 43433863667727) (lf 3260777) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879686313) (lf 6198817663272125448220) (lf 11879686313) (lf 11879686313)) (node (lf 14966972619) (lf 725157614727577612) (lf 14966972619) (lf 14966972619)) (node (lf 16846348531) (lf 6051225688587089690638) (lf 16846348531) (lf 16846348531))) (node (node (lf 7896026205551422750854) (lf 1143993478645571600) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 67624193450011) (lf 9371702681051725103134) (lf 67624193450011) (lf 67624193450011)) (node (lf 8120901657) (lf 1107974029086474262) (lf 8120901657) (lf 8120901657)) (node (lf 140204713140443) (lf 6125012669280108625942) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 52228882915343) (lf 1116991671687995444) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105533) (lf 9150422822457658785832) (lf 2105533) (lf 2105533)) (node (lf 14966972575) (lf 1157554859894734918) (lf 14966972575) (lf 14966972575)) (node (lf 3293449) (lf 129753513033766) (lf 3293449) (lf 3293449)))) (node (node (node (lf 84122371432581) (lf 3227973) (lf 84122371432581) (lf 84122371432581)) (node (lf 12550791341) (lf 9298113855443775946768) (lf 12550791341) (lf 12550791341)) (node (lf 8560262142083443769480) (lf 9371927876426256826426) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68726792478797) (lf 1062926485121302540) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 927837191354310790) (lf 3228021) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 33538661720085) (lf 6641584557038233780252) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027448525) (lf 1125988426924900364) (lf 14027448525) (lf 14027448525)) (node (lf 1684412239320891446) (lf 9224254820455253835790) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 972878685320454280) (lf 774704902311346204) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8389107741) (lf 8043600158137004769310) (lf 8389107741) (lf 8389107741)) (node (lf 138003542139083) (lf 1107974029354909722) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615677) (lf 137449020801046) (lf 8389615677) (lf 8389615677))) (node (node (lf 270367) (lf 1080976068271767619) (lf 270367) (lf 270367)) (node (lf 1459208065542299714) (lf 7822338316140471222316) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1810641) (lf 17248911468) (lf 1810641) (lf 1810641)) (node (lf 3277077) (lf 1126010970805583942) (lf 3277077) (lf 3277077)))) (node (node (node (lf 15944059559947) (lf 3539277) (lf 15944059559947) (lf 15944059559947)) (node (lf 15906349229) (lf 7379409281792660979736) (lf 15906349229) (lf 15906349229)) (node (lf 121509793849541) (lf 9150666042126304673878) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507057627309) (lf 7305658327697637818380) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7674638256168252850316) (lf 3244411) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101717107859607) (lf 9150395794262824747036) (lf 101717107859607) (lf 101717107859607)) (node (lf 120960776315076) (lf 1062927584633036814) (lf 120960776315076) (lf 120960776315076)) (node (lf 9150697582724241866934) (lf 10066509844) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 102815008792731) (lf 756691603313459230) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228309023) (lf 8043699237328807100446) (lf 4228309023) (lf 4228309023)) (node (lf 6241820701) (lf 891803996489564198) (lf 6241820701) (lf 6241820701)) (node (lf 17114816703) (lf 137449289236506) (lf 17114816703) (lf 17114816703))) (node (node (lf 125905692598437) (lf 1135043453861691459) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 9150666020136072118318) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 909804099669688328) (lf 1990851) (lf 1990851)) (node (lf 3293467) (lf 137454792163436) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 11074084997) (lf 3326247) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663461) (lf 6862900443329807499280) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535120453701) (lf 9150503894947532996662) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528037642313) (lf 7231871349203642138632) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 918828892453732493) (lf 3473761) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11745419407) (lf 7896026202248525037592) (lf 11745419407) (lf 11745419407)) (node (lf 44535523106831) (lf 747686057956655112) (lf 44535523106831) (lf 44535523106831)) (node (lf 139654084542638) (lf 891790796242714638) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 1252047979033116695) (lf 783705504496336912) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416639129) (lf 8855419025868775440412) (lf 12416639129) (lf 12416639129)) (node (lf 1108007568621101254) (lf 738678859641421846) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 68727732002907) (lf 111063962533908) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 85837127663781805736230924) (lf 783720897659125804) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 499761) (lf 8855247895680004816936) (lf 499761) (lf 499761)) (node (lf 8523604055) (lf 1107993271278157892) (lf 8523604055) (lf 8523604055)) (node (lf 3285391) (lf 8707745999584586399782) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122313) (lf 3326259) (lf 1122313) (lf 1122313)) (node (lf 128104447402121) (lf 7822230214356251344912) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906183) (lf 9150485882748046737466) (lf 128107668906183) (lf 128107668906183)) (node (lf 132506789159081) (lf 6124958620587021942796) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9961593105864873598986) (lf 3178861) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16174686377) (lf 6715326497336932417564) (lf 16174686377) (lf 16174686377)) (node (lf 13893165199) (lf 738678858970333196) (lf 13893165199) (lf 13893165199)) (node (lf 8120868917) (lf 909817294212071438) (lf 8120868917) (lf 8120868917))) (node (node (lf 84626873552489231146975240) (lf 783709902542848024) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16845873339) (lf 6862972508620426952734) (lf 16845873339) (lf 16845873339)) (node (lf 14564384921) (lf 738678859909857306) (lf 14564384921) (lf 14564384921)) (node (lf 140204578857179) (lf 90170020102166) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 86441664369572614550798350) (lf 1135007169977540662) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1450145) (lf 9371846801737359360040) (lf 1450145) (lf 1450145)) (node (lf 778321) (lf 1157562556476244038) (lf 778321) (lf 778321)) (node (lf 3244301) (lf 108864805060676) (lf 3244301) (lf 3244301)))) (node (node (node (lf 110512261177481) (lf 3162439) (lf 110512261177481) (lf 110512261177481)) (node (lf 1523886) (lf 6198808653873847435288) (lf 1523886) (lf 1523886)) (node (lf 113263389532354) (lf 9298113886230101524552) (lf 113263389532354) (lf 113263389532354)) (node (lf 68727060930605) (lf 7231799293808627335180) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 26939175837705) (lf 3162487) (lf 26939175837705) (lf 26939175837705)) (node (lf 12617973941) (lf 6641602571436743295004) (lf 12617973941) (lf 12617973941)) (node (lf 14027432137) (lf 738678859104550926) (lf 14027432137) (lf 14027432137)) (node (lf 136905775538359) (lf 9224263827654508593166) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 50029859676187) (lf 837755297094647836) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091067) (lf 7379535385880762466334) (lf 16980091067) (lf 16980091067)) (node (lf 138003407790235) (lf 747687708901818404) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792889672121417788) (lf 91269800181786) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319071) (lf 1117005965339246659) (lf 1319071) (lf 1319071)) (node (lf 125907840344261) (lf 9371756733043346669614) (lf 125907840344261) (lf 125907840344261)) (node (lf 2105561) (lf 16778535034) (lf 2105561) (lf 2105561)) (node (lf 3211543) (lf 137452242026566) (lf 3211543) (lf 3211543)))) (node (node (node (lf 24740957921293) (lf 3391829) (lf 24740957921293) (lf 24740957921293)) (node (lf 1433647) (lf 8043492068447412797464) (lf 1433647) (lf 1433647)) (node (lf 121509793849485) (lf 9372063014101892137072) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104127393965) (lf 9224119711366920847372) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10335994003) (lf 3416479) (lf 10335994003) (lf 10335994003)) (node (lf 135801968320663) (lf 7379535384781250838556) (lf 135801968320663) (lf 135801968320663)) (node (lf 120960776315076) (lf 1157560353694859278) (lf 120960776315076) (lf 120960776315076)) (node (lf 8121147497) (lf 747687700647411732) (lf 8121147497) (lf 8121147497))) (node (node (lf 102815008776339) (lf 878304192522305566) (lf 102815008776339) (lf 102815008776339)) (node (lf 8523341855) (lf 8043744273325080887326) (lf 8523341855) (lf 8523341855)) (node (lf 14832853205) (lf 11141390374) (lf 14832853205) (lf 14832853205)) (node (lf 2105473) (lf 107763145932836) (lf 2105473) (lf 2105473))) (node (node (lf 1026915284316102788) (lf 6198790635077291409424) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1468216364308684866) (lf 7822257255745224917044) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 15638241445) (lf 78074452492296) (lf 15638241445) (lf 15638241445)) (lf 3490077)))) (node (node (node (node (lf 13221798021) (lf 3522857) (lf 13221798021) (lf 13221798021)) (node (lf 57727112241161) (lf 8043492064049366286352) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259986953) (lf 9371900852629469298742) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621361844068098088) (lf 107761266884616) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 25839664226315) (lf 3162467) (lf 25839664226315) (lf 25839664226315)) (node (lf 7583703085) (lf 7822320290746845429784) (lf 7583703085) (lf 7583703085)) (node (lf 12322848423588720590862) (lf 111061480046600) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 13577380161132188794928) (lf 1062927584632930318) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 100615985488019) (lf 900799095143686160) (lf 100615985488019) (lf 100615985488019)) (node (lf 16711622837) (lf 6420223629252828135454) (lf 16711622837) (lf 16711622837)) (node (lf 9076798002144061472918) (lf 891801246972297238) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69827243630651) (lf 127556905664532) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 990895282853224602) (lf 1080958476085649452) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1564861) (lf 7600878305864728363048) (lf 1564861) (lf 1564861)) (node (lf 14967070935) (lf 141300801781830) (lf 14967070935) (lf 14967070935)) (node (lf 3350935) (lf 9076689888258703278118) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40134926082057) (lf 3408193) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447385737) (lf 9150404794865009737744) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668906181) (lf 7896161328929044070458) (lf 128107668906181) (lf 128107668906181)) (node (lf 8855486620552901755048) (lf 78074720927756) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 113811198713999) (lf 3285391) (lf 113811198713999) (lf 113811198713999)) (node (lf 20535754804) (lf 7600770212876601507868) (lf 20535754804) (lf 20535754804)) (node (lf 5436465169) (lf 1157532865769537548) (lf 5436465169) (lf 5436465169)) (node (lf 204517484953652) (lf 909818393723715598) (lf 204517484953652) (lf 204517484953652))) (node (node (lf 101715094462601) (lf 954846689523949592) (lf 101715094462601) (lf 101715094462601)) (node (lf 1126004373065261210) (lf 6862999530218191224862) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711885001) (lf 891801247240732698) (lf 16711885001) (lf 16711885001)) (node (lf 1144052860663513306) (lf 108861718052886) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 105014031999119) (lf 981891933633462330) (lf 105014031999119) (lf 105014031999119)) (node (lf 1597507) (lf 9371927866530652176424) (lf 1597507) (lf 1597507)) (node (lf 1056849) (lf 2105546) (lf 1056849) (lf 1056849)) (node (lf 3211535) (lf 1107996572161851460) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7379454313395251101828) (lf 3342663) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 90673421238059478307602444) (lf 8043483061248158040088) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928551661581) (lf 9372026963314640552008) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429788193594314407980) (lf 6125012663782550487052) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 82209907356971112272592904) (lf 3277175) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1499191) (lf 6862972507520915324956) (lf 1499191) (lf 1499191)) (node (lf 14027399313) (lf 1157532865903755278) (lf 14027399313) (lf 14027399313)) (node (lf 136905775440055) (lf 1107996568537972750) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 32437673615371) (lf 954848888547205148) (lf 32437673615371) (lf 32437673615371)) (node (lf 12684992669) (lf 7896044219945569435678) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029609626) (lf 1157533966891794468) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513899808129212) (lf 108861986488346) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1351717) (lf 1117009263874179139) (lf 1351717) (lf 1351717)) (node (lf 125907571875973) (lf 8043618181331607306286) (lf 125907571875973) (lf 125907571875973)) (node (lf 9445732885817342951584) (lf 1157560359734657128) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3408153) (lf 16778870906) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9887652997286160605194) (lf 3473751) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11142112670088899641358) (lf 7379454317788934766616) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 130306155323533) (lf 88520082333708) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135039063399170220) (lf 909835985775804428) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 46732801187861) (lf 3539325) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107986675685179542) (lf 7896044218846057807900) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 65427317907479) (lf 90170758299668) (lf 65427317907479) (lf 65427317907479)) (node (lf 8121032761) (lf 1044925280483049492) (lf 8121032761) (lf 8121032761))) (node (node (lf 837756402579759250) (lf 1134993975838007326) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 17114325179) (lf 9298140884738121613342) (lf 17114325179) (lf 17114325179)) (node (lf 14832804045) (lf 1062940782329954342) (lf 14832804045) (lf 14832804045)) (node (lf 1056881) (lf 13557334052) (lf 1056881) (lf 1056881))) (node (node (lf 1324087980348211239) (lf 7526956208386795044880) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 113812943986823) (lf 8855392017465150701620) (lf 113812943986823) (lf 113812943986823)) (node (lf 1062977070777794724) (lf 747672307484491784) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3490079))))) (node (node (node (node (node (lf 17314627594) (lf 3309861) (lf 17314627594) (lf 17314627594)) (node (lf 96218610196615) (lf 5829873768000938803216) (lf 96218610196615) (lf 96218610196615)) (node (lf 127007486173319) (lf 8043618185729653817398) (lf 127007486173319) (lf 127007486173319)) (node (lf 2023655) (lf 1044909887320129544) (lf 2023655) (lf 2023655))) (node (node (lf 112710479126669) (lf 3440987) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819226791) (lf 7895990173451506008088) (lf 12819226791) (lf 12819226791)) (node (lf 8707854109071898132676) (lf 725156514947497992) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114652879) (lf 1107996568403755020) (lf 17114652879) (lf 17114652879))) (node (node (lf 30238650343447) (lf 3506559) (lf 30238650343447) (lf 30238650343447)) (node (lf 8120639543) (lf 9371783744745506291740) (lf 8120639543) (lf 8120639543)) (node (lf 12618104419557713690646) (lf 108862456250388) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1153058410315055288) (lf 1044926379994693652) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1286173) (lf 900812289283219496) (lf 1286173) (lf 1286173)) (node (lf 17114325167) (lf 9371729708147047514152) (lf 17114325167) (lf 17114325167)) (node (lf 16980353181) (lf 1157562554328760358) (lf 16980353181) (lf 16980353181)) (node (lf 3162371) (lf 129753378816036) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355786375) (lf 3359023) (lf 13355786375) (lf 13355786375)) (node (lf 101716168335525) (lf 7527028265980833103888) (lf 101716168335525) (lf 101716168335525)) (node (lf 99135754527523827993837576) (lf 9298140897932261146678) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 132506789388489) (lf 127552476479496) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 25840603750411) (lf 3342691) (lf 25840603750411) (lf 25840603750411)) (node (lf 11879702697) (lf 7896161310237346398232) (lf 11879702697) (lf 11879702697)) (node (lf 122609439695047) (lf 1107974028146950152) (lf 122609439695047) (lf 122609439695047)) (node (lf 16175145169) (lf 909809597630562318) (lf 16175145169) (lf 16175145169))) (node (node (lf 7896026205551489900690) (lf 1080943082922860560) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4094124059) (lf 7895963155152276619294) (lf 4094124059) (lf 4094124059)) (node (lf 5973401625) (lf 1044923634303172630) (lf 5973401625) (lf 5973401625)) (node (lf 13946297033705294348346) (lf 15838576660) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 34636696870935) (lf 1116988373153112110) (lf 34636696870935) (lf 34636696870935)) (node (lf 1548473) (lf 7600896320263237877800) (lf 1548473) (lf 1548473)) (node (lf 17114587351) (lf 1044943976006484038) (lf 17114587351) (lf 17114587351)) (node (lf 3178761) (lf 1107996570148585510) (lf 3178761) (lf 3178761)))) (node (node (node (lf 92918464454791) (lf 3547567) (lf 92918464454791) (lf 92918464454791)) (node (lf 8560118005452542083208) (lf 8043681215233716191248) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7969930299079227113608) (lf 8855419042361449857082) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 199019792793707) (lf 891789696731086860) (lf 199019792793707) (lf 199019792793707))) (node (node (lf 927828394321764486) (lf 3506545) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3557072917) (lf 9150296715071022415900) (lf 3557072917) (lf 3557072917)) (node (lf 5436416017) (lf 1044923633632083980) (lf 5436416017) (lf 5436416017)) (node (lf 69826975031351) (lf 8560172033800502018062) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 972865490711134344) (lf 711654507528044572) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4094074909) (lf 6863008537417445982238) (lf 4094074909) (lf 4094074909)) (node (lf 67626341195803) (lf 1044923634571608090) (lf 67626341195803) (lf 67626341195803)) (node (lf 2072701) (lf 127553416003606) (lf 2072701) (lf 2072701))) (node (node (lf 8191210140627843104910) (lf 1135017065582231619) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1663171) (lf 7896026213243641315372) (lf 1663171) (lf 1663171)) (node (lf 2105567) (lf 15570575464) (lf 2105567) (lf 2105567)) (node (lf 3490065) (lf 137452107808836) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1812045835) (lf 3391821) (lf 1812045835) (lf 1812045835)) (node (lf 11611185293) (lf 6641539518842936737816) (lf 11611185293) (lf 11611185293)) (node (lf 114912724082885) (lf 9372081013107238862932) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057823917) (lf 8707601870102859120652) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 97316510998665) (lf 3506553) (lf 97316510998665) (lf 97316510998665)) (node (lf 7986405399) (lf 7379508363183486566428) (lf 7986405399) (lf 7986405399)) (node (lf 5704818709) (lf 10805690382) (lf 5704818709) (lf 5704818709)) (node (lf 9372063017957968363734) (lf 137448483930126) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10404368998033204142090) (lf 1116978477548462108) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4228341791) (lf 9371783745845017919518) (lf 4228341791) (lf 4228341791)) (node (lf 6241869853) (lf 1107975679092113444) (lf 6241869853) (lf 6241869853)) (node (lf 14093889002893577273406) (lf 127553684439066) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 160532187676709) (lf 1135026961187029059) (lf 160532187676709) (lf 160532187676709)) (node (lf 8412634141899923931268) (lf 8855401021365870575662) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876163) (lf 1157562559697469558) (lf 1876163) (lf 1876163)) (node (lf 3195163) (lf 135255500439656) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1597587) (lf 3227943) (lf 1597587) (lf 1597587)) (node (lf 1035927981128999046) (lf 8043483056850111528976) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8486466154191170060422) (lf 8855337975369133785142) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781927) (lf 84671522357256) (lf 16577781927) (lf 16577781927))) (node (node (lf 774704907479523460) (lf 3375457) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1564847) (lf 7896017195049270280216) (lf 1564847) (lf 1564847)) (node (lf 8707854107422429315212) (lf 725164211529007112) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139654084739278) (lf 137448349712396) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 1252030385236410391) (lf 711647910458277904) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8120639513) (lf 7896161312436369653788) (lf 8120639513) (lf 8120639513)) (node (lf 135804653068487) (lf 127554154201108) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827377979499) (lf 1044942872669356052) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 33537051025421) (lf 1080956277062393896) (lf 33537051025421) (lf 33537051025421)) (node (lf 516145) (lf 7600869298665473605672) (lf 516145) (lf 516145)) (node (lf 8523604059) (lf 17248583748) (lf 8523604059) (lf 8523604059)) (node (lf 3227907) (lf 909834888008990758) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208417415) (lf 3227955) (lf 11208417415) (lf 11208417415)) (node (lf 128104984289447) (lf 6715398548333900709904) (lf 128104984289447) (lf 128104984289447)) (node (lf 128106595147973) (lf 9372080996614564446262) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108474212521) (lf 8707908112678497615880) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9961448981879765196810) (lf 3309929) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 11879686289) (lf 6346391615862070296604) (lf 11879686289) (lf 11879686289)) (node (lf 122609439694991) (lf 88520081440780) (lf 122609439694991) (lf 122609439694991)) (node (lf 16779231475) (lf 6125012664882062114830) (lf 16779231475) (lf 16779231475))) (node (node (lf 1253401) (lf 702645109250031640) (lf 1253401) (lf 1253401)) (node (lf 8254873627) (lf 6862963501421172195358) (lf 8254873627) (lf 8254873627)) (node (lf 14564384981) (lf 1157560354231730198) (lf 14564384981) (lf 14564384981)) (node (lf 139105067229403) (lf 84672461881366) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 52231030431771) (lf 1135006070465912884) (lf 52231030431771) (lf 52231030431771)) (node (lf 1515697) (lf 7822320299542938452008) (lf 1515697) (lf 1515697)) (node (lf 17114587295) (lf 1107994370789785670) (lf 17114587295) (lf 17114587295)) (node (lf 3326217) (lf 135251071254566) (lf 3326217) (lf 3326217)))) (node (node (node (lf 110510650499205) (lf 3260741) (lf 110510650499205) (lf 110510650499205)) (node (lf 12483674284) (lf 9298275985030361579536) (lf 12483674284) (lf 12483674284)) (node (lf 8560262142083443753096) (lf 9150666026733141884986) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68726792478765) (lf 1107962482066096140) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1187857) (lf 3277173) (lf 1187857) (lf 1187857)) (node (lf 3557072917) (lf 6862945485923151052828) (lf 3557072917) (lf 3557072917)) (node (lf 14027448521) (lf 88520215658510) (lf 14027448521) (lf 14027448521)) (node (lf 1684415537855774774) (lf 909835985910022158) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1269787) (lf 783712101566103580) (lf 1269787) (lf 1269787)) (node (lf 12685107381) (lf 8855256897381701435422) (lf 12685107381) (lf 12685107381)) (node (lf 121510733373595) (lf 1157560354500165658) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727732019261) (lf 90170288537626) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 270365) (lf 1117004865827602499) (lf 270365) (lf 270365)) (node (lf 1459212463588810818) (lf 7379508373079091216430) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 2105565) (lf 16509747233) (lf 2105565) (lf 2105565)) (node (lf 3293461) (lf 127556637229126) (lf 3293461) (lf 3293461)))) (node (node (node (lf 24740957888523) (lf 3359055) (lf 24740957888523) (lf 24740957888523)) (node (lf 15906218125) (lf 7600770210677578252312) (lf 15906218125) (lf 15906218125)) (node (lf 130305886871749) (lf 9372063002007264231514) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590605) (lf 909818393589497868) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7674638256168252850312) (lf 3277179) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 135802102669479) (lf 6863008536317934354460) (lf 135802102669479) (lf 135802102669479)) (node (lf 14765719765) (lf 1062938032275816462) (lf 14765719765) (lf 14765719765)) (node (lf 9372063017957162926262) (lf 1044917583901540372) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 102814874558611) (lf 783713201077731358) (lf 102814874558611) (lf 102814874558611)) (node (lf 8523341879) (lf 8043708244528061857822) (lf 8523341879) (lf 8523341879)) (node (lf 8389369933) (lf 1157533967026012198) (lf 8389369933) (lf 8389369933)) (node (lf 17114783967) (lf 7231871364596804927524) (lf 17114783967) (lf 17114783967))) (node (node (lf 125906229502117) (lf 1144050653250650179) (lf 125906229502117) (lf 125906229502117)) (node (lf 47834058006599) (lf 9372062977818008420398) (lf 47834058006599) (lf 47834058006599)) (node (lf 133056343867586) (lf 76974940848136) (lf 133056343867586) (lf 133056343867586)) (node (lf 3391773) (lf 137455463252086) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 13221568645) (lf 3424553) (lf 13221568645) (lf 13221568645)) (node (lf 31338833174565) (lf 7379409277394614468624) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933166964805) (lf 7896134305132256542774) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642281) (lf 909818393321062408) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 918828892453707908) (lf 3490145) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3288719377) (lf 8043600154838469885976) (lf 3288719377) (lf 3288719377)) (node (lf 52232104501263) (lf 882794046778015752) (lf 52232104501263) (lf 52232104501263)) (node (lf 139653413453998) (lf 111060204027918) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 87421443301523) (lf 810727102260609040) (lf 87421443301523) (lf 87421443301523)) (node (lf 16711622839) (lf 9150566931048665137180) (lf 16711622839) (lf 16711622839)) (node (lf 999917878962077846) (lf 747686058896179222) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 68727732002875) (lf 13288128532) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 121506572230797) (lf 900814488306475052) (lf 121506572230797) (lf 121506572230797)) (node (lf 466993) (lf 9150395800859894513704) (lf 466993) (lf 466993)) (node (lf 8523604047) (lf 1157560357318737988) (lf 8523604047) (lf 8523604047)) (node (lf 3293443) (lf 9076680881059448520742) (lf 3293443) (lf 3293443)))) (node (node (node (lf 22541666230281) (lf 3440955) (lf 22541666230281) (lf 22541666230281)) (node (lf 97318121808009) (lf 7379517363785671557136) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595147913) (lf 8043699252721969889338) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835670185) (lf 7231763265011608305676) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 96216999387271) (lf 3244397) (lf 96216999387271) (lf 96216999387271)) (node (lf 16174686353) (lf 6862900449926877265948) (lf 16174686353) (lf 16174686353)) (node (lf 8191291231262545068174) (lf 1157515273583230988) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389304373) (lf 90169483231246) (lf 8389304373) (lf 8389304373))) (node (node (lf 84628054252200188107210772) (lf 900803493190197272) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819325083) (lf 7895990176750040891422) (lf 12819325083) (lf 12819325083)) (node (lf 14564368585) (lf 747686059164614682) (lf 14564368585) (lf 14564368585)) (node (lf 140204578857147) (lf 909818394260586518) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 86441664369572614550765582) (lf 918836583665786938) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105521) (lf 9298086847040151207976) (lf 2105521) (lf 2105521)) (node (lf 761945) (lf 1654817) (lf 761945) (lf 761945)) (node (lf 3260685) (lf 13557596228) (lf 3260685) (lf 3260685)))) (node (node (node (lf 110512261243017) (lf 3211591) (lf 110512261243017) (lf 110512261243017)) (node (lf 1417261) (lf 6862891440528599253016) (lf 1417261) (lf 1417261)) (node (lf 119860459299010) (lf 8855401035659521736776) (lf 119860459299010) (lf 119860459299010)) (node (lf 62129722466349) (lf 909809597496344588) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 44531361882121) (lf 3211639) (lf 44531361882121) (lf 44531361882121)) (node (lf 12349513892) (lf 6862963500321660567580) (lf 12349513892) (lf 12349513892)) (node (lf 16174948557) (lf 747686058359308302) (lf 16174948557) (lf 16174948557)) (node (lf 140204444672231) (lf 13557153806) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 32437539397643) (lf 900805692213452828) (lf 32437539397643) (lf 32437539397643)) (node (lf 12685058221) (lf 7527109338470707314718) (lf 12685058221) (lf 12685058221)) (node (lf 1126021967399051466) (lf 882795697723179044) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 1153060609606910172) (lf 8560036932408750424090) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1319069) (lf 1135020364117164099) (lf 1319069) (lf 1319069)) (node (lf 112713432342661) (lf 7600878309163263246382) (lf 112713432342661) (lf 112713432342661)) (node (lf 1777825) (lf 17249026170) (lf 1777825) (lf 1777825)) (node (lf 3277079) (lf 15570911336) (lf 3277079) (lf 3277079)))) (node (node (node (lf 42333143965709) (lf 3359063) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941189316623) (lf 9297870665461944008728) (lf 26941189316623) (lf 26941189316623)) (node (lf 130305886871693) (lf 9372081028500401651824) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135039063399366860) (lf 909834886264160268) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 29139004497941) (lf 3441021) (lf 29139004497941) (lf 29139004497941)) (node (lf 855785096552431766) (lf 7527109337371195686940) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1761367) (lf 1125988427059118094) (lf 1761367) (lf 1761367)) (node (lf 8121147481) (lf 882795691481792532) (lf 8121147481) (lf 8121147481))) (node (node (lf 120407194820755) (lf 954849988058832926) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819325111) (lf 9298122870339612098590) (lf 12819325111) (lf 12819325111)) (node (lf 14832853197) (lf 17248337958) (lf 14832853197) (lf 14832853197)) (node (lf 1056895) (lf 8560172045895129923620) (lf 1056895) (lf 1056895))) (node (node (lf 1026919682362613892) (lf 6420151563962208682000) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1468220762355195970) (lf 8043618184630142189620) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 15906676933) (lf 8707502788712033533960) (lf 15906676933) (lf 15906676933)) (lf 3359007)))) (node (node (node (node (lf 882795696314450053) (lf 3391789) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 26940786647049) (lf 6641584550441164013584) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729796874309) (lf 8043744286519220420662) (lf 57729796874309) (lf 57729796874309)) (node (lf 1621357445551554600) (lf 8560172030501967134728) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 43431850270731) (lf 3195235) (lf 43431850270731) (lf 43431850270731)) (node (lf 3288670225) (lf 7896107267041817853976) (lf 3288670225) (lf 3288670225)) (node (lf 114912858300615) (lf 10805641224) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577380161131920359472) (lf 1107963581577723918) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 118208171532435) (lf 918813493921603600) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416524441) (lf 6641584558137745408030) (lf 12416524441) (lf 12416524441)) (node (lf 1108007568553853078) (lf 1157533965952270358) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 69827243499579) (lf 129755928952852) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 8117414157133615939724) (lf 1116987273641484332) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564857) (lf 7896026211044618059816) (lf 1564857) (lf 1564857)) (node (lf 14967070927) (lf 13288128545) (lf 14967070927) (lf 14967070927)) (node (lf 3449251) (lf 9224263840848648126502) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1188972293469110281) (lf 3440961) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 128105521160329) (lf 8043618164838932889616) (lf 128105521160329) (lf 128105521160329)) (node (lf 119310502109321) (lf 8043735281518988918842) (lf 119310502109321) (lf 119310502109321)) (node (lf 9150634525732254580904) (lf 8559928838321111941132) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 113810124955783) (lf 3375473) (lf 113810124955783) (lf 113810124955783)) (node (lf 20535787572) (lf 7822131141761518780444) (lf 20535787572) (lf 20535787572)) (node (lf 5436448841) (lf 891801246301208588) (lf 5436448841) (lf 5436448841)) (node (lf 2023543) (lf 91268994875406) (lf 2023543) (lf 2023543))) (node (node (lf 119307280507017) (lf 963853888912908312) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094124085) (lf 7379508364282998194206) (lf 4094124085) (lf 4094124085)) (node (lf 14564270233) (lf 1157533966220705818) (lf 14564270233) (lf 14564270233)) (node (lf 1144052860663513274) (lf 13557219350) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 122606218043535) (lf 954873077803057219) (lf 122606218043535) (lf 122606218043535)) (node (lf 565315) (lf 9298239969427482083368) (lf 565315) (lf 565315)) (node (lf 106390194915959185433296928) (lf 127556906131560) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3244303) (lf 1126010970671366212) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7379454317793297612932) (lf 3424585) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879686309) (lf 9297861658262689251352) (lf 11879686309) (lf 11879686309)) (node (lf 12249124504285802504260) (lf 9372062992111659581512) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 13429734148749316948012) (lf 7231817308207136849932) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 82209907429036952849072140) (lf 3342711) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825655847) (lf 7379481341585722294300) (lf 3825655847) (lf 3825655847)) (node (lf 16174948497) (lf 891801246435426318) (lf 16174948497) (lf 16174948497)) (node (lf 136905775308983) (lf 1126010967047487502) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 50029859659787) (lf 963856087936163868) (lf 50029859659787) (lf 50029859659787)) (node (lf 16980091053) (lf 8043618172535514284062) (lf 16980091053) (lf 16980091053)) (node (lf 1810525) (lf 111061681578020) (lf 1810525) (lf 1810525)) (node (lf 1153060608667254972) (lf 13557252122) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 29140078370853) (lf 1135023662652096579) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377247941) (lf 9297996778346138517550) (lf 125908377247941) (lf 125908377247941)) (node (lf 876611) (lf 1157562558757945448) (lf 876611) (lf 876611)) (node (lf 3424537) (lf 1108013065238921320) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9887797112474236461066) (lf 3490135) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 11879702695) (lf 7527028270378879615000) (lf 11879702695) (lf 11879702695)) (node (lf 130306960629957) (lf 88520216551438) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135037413527748780) (lf 108861046964236) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1243022086335823893) (lf 3359103) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 9076653869361651826838) (lf 8043618171436002656284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426780905495) (lf 141298250317844) (lf 65426780905495) (lf 65426780905495)) (node (lf 113643749955258445145505848) (lf 882796790993436692) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 981871590655615122) (lf 774711499381112872) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819292335) (lf 9371927861033094037534) (lf 12819292335) (lf 12819292335)) (node (lf 16980353237) (lf 1157554857747251238) (lf 16980353237) (lf 16980353237)) (node (lf 2105599) (lf 1062960573740580900) (lf 2105599) (lf 2105599))) (node (node (lf 161631296618535) (lf 7600743184681767469072) (lf 161631296618535) (lf 161631296618535)) (node (lf 127008023060679) (lf 9298113875234985246772) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908967) (lf 882780298318872584) (lf 1908967) (lf 1908967)) (lf 3178789))))) (node (node (node (node (node (lf 1106053) (lf 3326245) (lf 1106053) (lf 1106053)) (node (lf 819750800968704134) (lf 6641530507245635469328) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8486466157489772093634) (lf 9150422830154240180278) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1892551) (lf 1107960283042840584) (lf 1892551) (lf 1892551))) (node (node (lf 112711552868493) (lf 3473755) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745419407) (lf 6715425574329711493144) (lf 11745419407) (lf 11745419407)) (node (lf 8117504253868195217548) (lf 725157614459142152) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114652847) (lf 127552744914956) (lf 17114652847) (lf 17114652847))) (node (node (lf 47830836387863) (lf 3539327) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825639449) (lf 8043681221830785957916) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415303) (lf 13557309460) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302006923448) (lf 891820483057057812) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 15944730714125) (lf 918826688061136936) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325151) (lf 6715425583125804515368) (lf 17114325151) (lf 17114325151)) (node (lf 1826911) (lf 891820489163980868) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 135250937036836) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134610055) (lf 3506479) (lf 10134610055) (lf 10134610055)) (node (lf 92919941079177) (lf 7895963147455695224848) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135754527527676485861384) (lf 9150666024534118629430) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789388457) (lf 129751499767816) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 43432789794827) (lf 3178857) (lf 43432789794827) (lf 43432789794827)) (node (lf 11879702673) (lf 8043735262827291246616) (lf 11879702673) (lf 11879702673)) (node (lf 13893198023) (lf 1157560353292206088) (lf 13893198023) (lf 13893198023)) (node (lf 16174948529) (lf 82472901722126) (lf 16174948529) (lf 16174948529))) (node (node (lf 7896026202252887867526) (lf 1116971880478695440) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8254890043) (lf 8043537107742221467678) (lf 8254890043) (lf 8254890043)) (node (lf 5973385241) (lf 1157552657650221078) (lf 5973385241) (lf 5973385241)) (node (lf 13946306040904549089338) (lf 16509747220) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 52228882915351) (lf 1135002771931029550) (lf 52228882915351) (lf 52228882915351)) (node (lf 1548465) (lf 8043618178033072422952) (lf 1548465) (lf 1548465)) (node (lf 14967038111) (lf 1157552660871446598) (lf 14967038111) (lf 14967038111)) (node (lf 3211529) (lf 1126010968658100262) (lf 3211529) (lf 3211529)))) (node (node (node (lf 92919001325703) (lf 3178821) (lf 92919001325703) (lf 92919001325703)) (node (lf 8560118009301034123400) (lf 9298059812248247402512) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560226109437932765320) (lf 9150566947541339553850) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1941613) (lf 111060069810188) (lf 1941613) (lf 1941613))) (node (node (lf 927837190414786694) (lf 3539313) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 434213) (lf 9297870667660967264284) (lf 434213) (lf 434213)) (node (lf 7583965201) (lf 1062938032141598732) (lf 7583965201) (lf 7583965201)) (node (lf 1684415537923154006) (lf 8707745986390446866446) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 972878685320454294) (lf 878288799225069596) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4094009373) (lf 7379517371482252951582) (lf 4094009373) (lf 4094009373)) (node (lf 1558312547588472923) (lf 1157552657918656538) (lf 1558312547588472923) (lf 1558312547588472923)) (node (lf 8389615725) (lf 129752439291926) (lf 8389615725) (lf 8389615725))) (node (node (lf 8191210140627843072142) (lf 1144024264971190339) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1613893) (lf 9150404810258172526636) (lf 1613893) (lf 1613893)) (node (lf 1826977) (lf 17248878696) (lf 1826977) (lf 1826977)) (node (lf 3522833) (lf 13557612614) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1812062219) (lf 3457357) (lf 1812062219) (lf 1812062219)) (node (lf 15906218149) (lf 6715326495137909162008) (lf 15906218149) (lf 15906218149)) (node (lf 130306155323595) (lf 9298140915524447191126) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104396091597) (lf 9224110704167666089996) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 6493974569610265067656) (lf 3187075) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 34638307581975) (lf 7822230220953321111580) (lf 34638307581975) (lf 34638307581975)) (node (lf 12544200349672429617172) (lf 17248141326) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 9372063017957968363702) (lf 9076842997451894620174) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10404369013426366930954) (lf 1134992876326379548) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 8523341883) (lf 7896107270340352737310) (lf 8523341883) (lf 8523341883)) (node (lf 6241820749) (lf 1157560355171254308) (lf 6241820749) (lf 6241820749)) (node (lf 14093889002893308837950) (lf 129752707727386) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 99517413531813) (lf 1117024657037197379) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670170696942895236) (lf 9150548926545760272430) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990887) (lf 7231754255613330292744) (lf 1990887) (lf 1990887)) (node (lf 3244315) (lf 137454523727976) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 106662426886276) (lf 3260711) (lf 106662426886276) (lf 106662426886276)) (node (lf 1035927981531652230) (lf 6198817656675055681552) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8486466157489704943750) (lf 9150485880549023481910) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 7231862342004387381256) (lf 15503777959) (lf 15503777959))) (node (node (lf 918820095555379332) (lf 3408225) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1433743) (lf 9150395792063801491480) (lf 1433743) (lf 1433743)) (node (lf 8707854109071898083468) (lf 738678858701897736) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139654084739246) (lf 747675606019375118) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 1252047977422454807) (lf 756683906732064784) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12416639157) (lf 8043735265026314502172) (lf 12416639157) (lf 12416639157)) (node (lf 122609976533143) (lf 135250735710228) (lf 122609976533143) (lf 122609976533143)) (node (lf 69827377979483) (lf 1107993268392067092) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 33537050976269) (lf 1116985074618228776) (lf 33537050976269) (lf 33537050976269)) (node (lf 1056831) (lf 7822230227550390878248) (lf 1056831) (lf 1056831)) (node (lf 6376087583) (lf 1044942876494856260) (lf 6376087583) (lf 6376087583)) (node (lf 3252619) (lf 107763280150566) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355901063) (lf 3277107) (lf 13355901063) (lf 13355901063)) (node (lf 101716168335497) (lf 7379481334988652527632) (lf 101716168335497) (lf 101716168335497)) (node (lf 110514274869385) (lf 8043681238323460374586) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803273) (lf 639588114242846732) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9961593097067841052682) (lf 3342697) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 16174686381) (lf 6420178592157042720796) (lf 16174686381) (lf 16174686381)) (node (lf 13893197967) (lf 725162012774154252) (lf 13893197967) (lf 13893197967)) (node (lf 8389599317) (lf 7231817309306648477710) (lf 8389599317) (lf 8389599317))) (node (node (lf 13745439023113) (lf 711652308504789016) (lf 13745439023113) (lf 13745439023113)) (node (lf 11585104751533025091610) (lf 8043555122140730982430) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564384969) (lf 1125988427595989014) (lf 14564384969) (lf 14564384969)) (node (lf 139105067229371) (lf 9076491721079005593622) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 34636696838159) (lf 900819985864613942) (lf 34636696838159) (lf 34636696838159)) (node (lf 1515681) (lf 7896107275837910876200) (lf 1515681) (lf 1515681)) (node (lf 778333) (lf 1157560357452955718) (lf 778333) (lf 778333)) (node (lf 3178765) (lf 137450094542886) (lf 3178765) (lf 3178765)))) (node (node (node (lf 92919001325701) (lf 3293509) (lf 92919001325701) (lf 92919001325701)) (node (lf 1425580) (lf 9372080975723843518480) (lf 1425580) (lf 1425580)) (node (lf 120410416455883) (lf 9372080998813587701818) (lf 120410416455883) (lf 120410416455883)) (node (lf 59930564993069) (lf 1125976880844013580) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 9346855575561) (lf 3309941) (lf 9346855575561) (lf 9346855575561)) (node (lf 103366442524836) (lf 7379454319987958022172) (lf 103366442524836) (lf 103366442524836)) (node (lf 16174948559) (lf 725162012908371982) (lf 16174948559) (lf 16174948559)) (node (lf 140204444672243) (lf 108861181181966) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 17044376608779) (lf 810733699330375708) (lf 17044376608779) (lf 17044376608779)) (node (lf 12685107373) (lf 9150404802561591132190) (lf 12685107373) (lf 12685107373)) (node (lf 138003676356811) (lf 1125988427864424474) (lf 138003676356811) (lf 138003676356811)) (node (lf 8389501021) (lf 7305658335394219212826) (lf 8389501021) (lf 8389501021))) (node (node (lf 270361) (lf 1135019264605519939) (lf 270361) (lf 270361)) (node (lf 1459212463857246274) (lf 8043591159733843034158) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 1810593) (lf 16510099574) (lf 1810593) (lf 1810593)) (node (lf 3326229) (lf 129755660517446) (lf 3326229) (lf 3326229)))) (node (node (node (lf 42333143932939) (lf 3457359) (lf 42333143932939) (lf 42333143932939)) (node (lf 130303739076749) (lf 7822131139562495524888) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 9372081016405773746266) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127590573) (lf 91268860657676) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7674638256168252833928) (lf 3375485) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015642742935) (lf 8043600157037493141532) (lf 105015642742935) (lf 105015642742935)) (node (lf 14497259716) (lf 1062927586042937358) (lf 14497259716) (lf 14497259716)) (node (lf 9372058511608756486326) (lf 111061009383444) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 120407060603027) (lf 819741998096760862) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228243487) (lf 7896161313535881281566) (lf 4228243487) (lf 4228243487)) (node (lf 6241755165) (lf 111061815795750) (lf 6241755165) (lf 6241755165)) (node (lf 17114783935) (lf 909818395200110628) (lf 17114783935) (lf 17114783935))) (node (node (lf 810742502202318980) (lf 1144052852273938499) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12027664488512367419458) (lf 7822239241346715402292) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 15906709733) (lf 6124958618387998687240) (lf 15906709733) (lf 15906709733)) (lf 3440925)))) (node (node (node (node (lf 11074117765) (lf 3457321) (lf 11074117765) (lf 11074117765)) (node (lf 22542605918217) (lf 7600770206279531741200) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259987013) (lf 9150512902146787754038) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129453998121) (lf 91268592222216) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1171471) (lf 3514795) (lf 1171471) (lf 1171471)) (node (lf 7583703087) (lf 9150404799263056248856) (lf 7583703087) (lf 7583703087)) (node (lf 1504253957957607494) (lf 891801246032773128) (lf 1504253957957607494) (lf 1504253957957607494)) (node (lf 1974385) (lf 9529622542) (lf 1974385) (lf 1974385))) (node (node (lf 100615582834835) (lf 819734301515366416) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416622761) (lf 9298140883638609985564) (lf 12416622761) (lf 12416622761)) (node (lf 1108007568621101206) (lf 1157516373765963798) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 68727731871803) (lf 1044943972181000212) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 846764701413228684) (lf 918828887084392492) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1056817) (lf 9297969753449839362088) (lf 1056817) (lf 1056817)) (node (lf 6375989279) (lf 1126007669787672644) (lf 6375989279) (lf 6375989279)) (node (lf 3318163) (lf 108862791794726) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40133852274697) (lf 3350935) (lf 40133852274697) (lf 40133852274697)) (node (lf 101716168319113) (lf 7600878292670588829712) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107132035269) (lf 8043708259921224646714) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150666052579048063176) (lf 7305550241306580729868) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 113809185431687) (lf 3260781) (lf 113809185431687) (lf 113809185431687)) (node (lf 3959873589) (lf 7379409283991684235292) (lf 3959873589) (lf 3959873589)) (node (lf 5436465229) (lf 747686058225090572) (lf 5436465229) (lf 5436465229)) (node (lf 204517485248564) (lf 7231871352502177021966) (lf 204517485248564) (lf 204517485248564))) (node (node (lf 84628054252200188107210760) (lf 918817891968114712) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16845889723) (lf 8043564129339985739806) (lf 16845889723) (lf 16845889723)) (node (lf 16711885013) (lf 1157516374034399258) (lf 16711885013) (lf 16711885013)) (node (lf 140204578660539) (lf 91269531746326) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 87421577519247) (lf 927843783054745658) (lf 87421577519247) (lf 87421577519247)) (node (lf 2105505) (lf 8855401018067335692328) (lf 2105505) (lf 2105505)) (node (lf 761937) (lf 1654945) (lf 761937) (lf 761937)) (node (lf 3293453) (lf 1044946177378549828) (lf 3293453) (lf 3293453)))) (node (node (node (lf 6198790635083801870468) (lf 3227975) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59926403915789) (lf 7379400274593406222360) (lf 59926403915789) (lf 59926403915789)) (node (lf 119860593516738) (lf 9150548940839411433544) (lf 119860593516738) (lf 119860593516738)) (node (lf 68726792233005) (lf 82472767504396) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 44533509398537) (lf 3228023) (lf 44533509398537) (lf 44533509398537)) (node (lf 12617949348) (lf 8043555121041219354652) (lf 12617949348) (lf 12617949348)) (node (lf 14027432081) (lf 1157516373229092878) (lf 14027432081) (lf 14027432081)) (node (lf 140204444672215) (lf 1044946173754671118) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 50029725442059) (lf 918820090991370268) (lf 50029725442059) (lf 50029725442059)) (node (lf 12685058205) (lf 7600896314765679738910) (lf 12685058205) (lf 12685058205)) (node (lf 999920078253801626) (lf 1157532867380150308) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 1153060609606910140) (lf 9076545766473557393434) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1319065) (lf 1144027563506122819) (lf 1319065) (lf 1319065)) (node (lf 125908377215173) (lf 7896026214343152943150) (lf 125908377215173) (lf 125908377215173)) (node (lf 2105553) (lf 1062977066213671016) (lf 2105553) (lf 2105553)) (node (lf 3293463) (lf 15839346796) (lf 3293463) (lf 3293463)))) (node (node (node (lf 42334217707533) (lf 3408215) (lf 42334217707533) (lf 42334217707533)) (node (lf 34637770711055) (lf 6641584554839210524696) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306155323589) (lf 9372081032898448162936) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135039063399366828) (lf 107761535320076) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 46731190542357) (lf 3473789) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107989974287311014) (lf 7600896313666168111132) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 65426915254343) (lf 88520752545812) (lf 65426915254343) (lf 65426915254343)) (node (lf 8121147449) (lf 111061680554004) (lf 8121147449) (lf 8121147449))) (node (node (lf 120409073901723) (lf 981871586225709086) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325103) (lf 8855419026968287068190) (lf 12819325103) (lf 12819325103)) (node (lf 16980353243) (lf 1044926383820439590) (lf 16980353243) (lf 16980353243)) (node (lf 1056893) (lf 909835987386417188) (lf 1056893) (lf 1056893))) (node (node (lf 1026919682631049348) (lf 6715299469142098378768) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1468220762757849154) (lf 7822338320538517733428) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 15906676901) (lf 9224011622776840503304) (lf 15906676901) (lf 15906676901)) (lf 3408159)))) (node (node (node (node (lf 9597689991) (lf 3457325) (lf 9597689991) (lf 9597689991)) (node (lf 57727112224777) (lf 6715371526736136437776) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745221) (lf 8855401025763917086774) (lf 57730333745221) (lf 57730333745221)) (node (lf 1621361843598065704) (lf 108860778528776) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 25840603766799) (lf 3228003) (lf 25840603766799) (lf 25840603766799)) (node (lf 7583703081) (lf 8855355973274968883224) (lf 7583703081) (lf 7583703081)) (node (lf 14027448523) (lf 17248092168) (lf 14027448523) (lf 14027448523)) (node (lf 111225898279994892218925104) (lf 1125977980355641358) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 118209782145171) (lf 954842291477438480) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711622825) (lf 6715371534432717832222) (lf 16711622825) (lf 16711622825)) (node (lf 1777753) (lf 111061480161302) (lf 1777753) (lf 1777753)) (node (lf 67627146502203) (lf 135253487173652) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 990895282853224588) (lf 1135001672419401772) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1564849) (lf 8855256902879259574312) (lf 1564849) (lf 1564849)) (node (lf 17114587355) (lf 13288874054) (lf 17114587355) (lf 17114587355)) (node (lf 3482023) (lf 13557350438) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1188989885655154697) (lf 3473729) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 6789194545579406164104) (lf 7527172381168909221904) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128106595131529) (lf 8043744288718243676218) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052579047833768) (lf 675616911396077580) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 113811198697607) (lf 3408241) (lf 113811198697607) (lf 113811198697607)) (node (lf 20535787574) (lf 7895918118056491204636) (lf 20535787574) (lf 20535787574)) (node (lf 7583965261) (lf 111061480079372) (lf 7583965261) (lf 7583965261)) (node (lf 69827109511255) (lf 9224119712466432475150) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 119309428007063) (lf 981868287690825752) (lf 119309428007063) (lf 119309428007063)) (node (lf 4094124077) (lf 7822230222052832739358) (lf 4094124077) (lf 4094124077)) (node (lf 16711884953) (lf 111061480194074) (lf 16711884953) (lf 16711884953)) (node (lf 1144052860663316666) (lf 1044946174291542038) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 7010483411371519295630) (lf 981894675969933379) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 581699) (lf 9372026945722454507560) (lf 581699) (lf 581699)) (node (lf 1827037) (lf 135253487526006) (lf 1827037) (lf 1827037)) (node (lf 3375377) (lf 127556503011396) (lf 3375377) (lf 3375377)))) (node (node (node (lf 7379454317793767399558) (lf 3457353) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11879686285) (lf 9371648634557661675544) (lf 11879686285) (lf 11879686285)) (node (lf 12249052440094493409292) (lf 8043744303011894837332) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 13429788191944845393964) (lf 909811796519632908) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 82209907429036952849072136) (lf 3424633) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4228309031) (lf 8043564128240474112028) (lf 4228309031) (lf 4228309031)) (node (lf 1744981) (lf 1157533965415399438) (lf 1744981) (lf 1744981)) (node (lf 140204310421687) (lf 127552879132686) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 50031738740763) (lf 981870486714081308) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091037) (lf 8855274911780210950174) (lf 16980091037) (lf 16980091037)) (node (lf 6241869909) (lf 11007172644) (lf 6241869909) (lf 6241869909)) (node (lf 2089087) (lf 1044946174559977498) (lf 2089087) (lf 2089087))) (node (node (lf 1315079681447624741) (lf 1135024762163740739) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 117111747289221) (lf 9371783754641110941742) (lf 117111747289221) (lf 117111747289221)) (node (lf 23757406274) (lf 1157560360003092588) (lf 23757406274) (lf 23757406274)) (node (lf 3473689) (lf 1108015264262176876) (lf 3473689) (lf 3473689)))) (node (node (node (lf 9887797121270329483274) (lf 3539287) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 11879702671) (lf 7895963151853741735960) (lf 11879702671) (lf 11879702671)) (node (lf 121509793800333) (lf 10805583892) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114734799) (lf 8560181039900245147660) (lf 17114734799) (lf 17114734799))) (node (node (lf 1243039680132481045) (lf 3383707) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 1107989974220062870) (lf 8855274910680699322396) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12618104422856315822150) (lf 91270269943828) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 136905775456473) (lf 891803990382395412) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 981886983952629915) (lf 783718698635870248) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819292319) (lf 8043564134837543878696) (lf 12819292319) (lf 12819292319)) (node (lf 14832803997) (lf 1107976778603741222) (lf 14832803997) (lf 14832803997)) (node (lf 2105597) (lf 1107996570014367780) (lf 2105597) (lf 2105597))) (node (node (lf 161631833489447) (lf 7822104113566684741648) (lf 161631833489447) (lf 161631833489447)) (node (lf 118210990497927) (lf 9372026952319524274228) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577798375) (lf 891787497707831304) (lf 16577798375) (lf 16577798375)) (lf 3195173))))) (node (node (node (node (node (lf 1204357) (lf 3162407) (lf 1204357) (lf 1204357)) (node (lf 1035927981531660455) (lf 6862891436130552741904) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 7896134315035445444742) (lf 9297996782744185028662) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892519) (lf 82472499068936) (lf 1892519) (lf 1892519))) (node (node (lf 112711552835717) (lf 3539291) (lf 112711552835717) (lf 112711552835717)) (node (lf 1433767) (lf 7379508360984463310872) (lf 1433767) (lf 1433767)) (node (lf 8707800064226900869260) (lf 88519813005320) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15503843503) (lf 129751768203276) (lf 15503843503) (lf 15503843503))) (node (node (lf 47832447000599) (lf 684626312694005776) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825541145) (lf 8043699236229295472668) (lf 3825541145) (lf 3825541145)) (node (lf 119311441649815) (lf 1318932) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153058409375531192) (lf 111063828299796) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 33537051025429) (lf 927833887450095656) (lf 33537051025429) (lf 33537051025429)) (node (lf 516157) (lf 7379508369780556333096) (lf 516157) (lf 516157)) (node (lf 6376087639) (lf 1157533969039278148) (lf 6376087639) (lf 6376087639)) (node (lf 3195139) (lf 137449960325156) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208351879) (lf 3162419) (lf 11208351879) (lf 11208351879)) (node (lf 128104447402149) (lf 8043537100045640073232) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912455614661) (lf 9298276005921082507318) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835899593) (lf 135249057988616) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 43433863536651) (lf 3211625) (lf 43433863536651) (lf 43433863536651)) (node (lf 16174686383) (lf 9298113859841822457880) (lf 16174686383) (lf 16174686383)) (node (lf 113813078204559) (lf 1125988426656464904) (lf 113813078204559) (lf 113813078204559)) (node (lf 9445818463007429755056) (lf 8707538820807587446798) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 7896026205551489900678) (lf 1134986279256612880) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 67624059232283) (lf 9297915704756752678942) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973286937) (lf 1062938032812687382) (lf 5973286937) (lf 5973286937)) (node (lf 140204713140467) (lf 16778215444) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 34636696870927) (lf 900818886352986164) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548449) (lf 8855274917277769089064) (lf 1548449) (lf 1548449)) (node (lf 17114587343) (lf 1062958374515998790) (lf 17114587343) (lf 17114587343)) (node (lf 3227913) (lf 127554489745446) (lf 3227913) (lf 3227913)))) (node (node (node (lf 110512261111943) (lf 3195205) (lf 110512261111943) (lf 110512261111943)) (node (lf 8560118009301034107016) (lf 9371846788543219826704) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560262138234951729288) (lf 9298140900131284402234) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68727060930667) (lf 9395404812) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 927837191354318991) (lf 3178869) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 434197) (lf 9371657643955939688476) (lf 434197) (lf 434197)) (node (lf 101553901283135817486237712) (lf 1107974028415385612) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1684415537923153974) (lf 9076680867865308987406) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 7969822190145161576584) (lf 756690503801831452) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8389107757) (lf 7896026205547059920926) (lf 8389107757) (lf 8389107757)) (node (lf 1558297154291458074) (lf 1062938033081122842) (lf 1558297154291458074) (lf 1558297154291458074)) (node (lf 8389615709) (lf 135249997512726) (lf 8389615709) (lf 8389615709))) (node (node (lf 1318945) (lf 954875284275494988) (lf 1318945) (lf 1318945)) (node (lf 11953868503918762827842) (lf 8043618180232095678508) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 1810649) (lf 15839010924) (lf 1810649) (lf 1810649)) (node (lf 3178773) (lf 1062960576022282310) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1155085) (lf 3490125) (lf 1155085) (lf 1155085)) (node (lf 12684992653) (lf 6862900447727854010392) (lf 12684992653) (lf 12684992653)) (node (lf 114912724082829) (lf 9371927891819419615318) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091565) (lf 7231871351402665394188) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7674566190327676371080) (lf 3219847) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 65424633159703) (lf 8043591149838238384156) (lf 65424633159703) (lf 65424633159703)) (node (lf 120960776315076) (lf 1044923633766301710) (lf 120960776315076) (lf 120960776315076)) (node (lf 9372063017957968232630) (lf 111060740915220) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 10404369013426501148682) (lf 1144000075715338268) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4228309039) (lf 8043681222930297585694) (lf 4228309039) (lf 4228309039)) (node (lf 8389369941) (lf 882796797234806822) (lf 8389369941) (lf 8389369941)) (node (lf 17114816759) (lf 135250265948186) (lf 17114816759) (lf 17114816759))) (node (node (lf 95119098552453) (lf 1135039055815114819) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412670172895966150788) (lf 9371909855430677545006) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892547) (lf 7305541231908302716936) (lf 1892547) (lf 1892547)) (node (lf 3277083) (lf 135255768875116) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 9463472261) (lf 3309863) (lf 9463472261) (lf 9463472261)) (node (lf 1384489) (lf 6715326490739862650896) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 7896125297933001785398) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 90169080578056) (lf 1908841) (lf 1908841))) (node (node (lf 918828891648401540) (lf 3440993) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12819226791) (lf 7379517368183718068248) (lf 12819226791) (lf 12819226791)) (node (lf 1695823) (lf 1157515273314795528) (lf 1695823) (lf 1695823)) (node (lf 131956832059566) (lf 882783596853755918) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 1252047979033067543) (lf 774698305241579536) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12416639145) (lf 8043744272225569259548) (lf 12416639145) (lf 12416639145)) (node (lf 135804116066455) (lf 141303753916436) (lf 135804116066455) (lf 135804116066455)) (node (lf 69827377979451) (lf 1126007667169984532) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 51129237020685) (lf 1134999473396146216) (lf 51129237020685) (lf 51129237020685)) (node (lf 499769) (lf 7896017203845363302440) (lf 499769) (lf 499769)) (node (lf 6376054863) (lf 1157552660737228868) (lf 6376054863) (lf 6376054863)) (node (lf 3260675) (lf 8560172046994641551398) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13356032135) (lf 3309875) (lf 13356032135) (lf 13356032135)) (node (lf 128105521160359) (lf 7379508356586416799760) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107132035271) (lf 8855337977568157040698) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803241) (lf 6051171644292049518604) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9961593105863934074890) (lf 3359083) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 11879653521) (lf 6641539521041959993372) (lf 11879653521) (lf 11879653521)) (node (lf 14966972615) (lf 725164211797442572) (lf 14966972615) (lf 14966972615)) (node (lf 8389599285) (lf 84671925010446) (lf 8389599285) (lf 8389599285))) (node (node (lf 31337759301641) (lf 756688304778575896) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685107355) (lf 6715398556030482104350) (lf 12685107355) (lf 12685107355)) (node (lf 16711885015) (lf 1157562553255018518) (lf 16711885015) (lf 16711885015)) (node (lf 139105067032763) (lf 909817294748942358) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 86441664369572614550798358) (lf 1080963973643788342) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2105529) (lf 9298059825442386935848) (lf 2105529) (lf 2105529)) (node (lf 778329) (lf 1126008769299300422) (lf 778329) (lf 778329)) (node (lf 3195149) (lf 8707908129171172032550) (lf 3195149) (lf 3195149)))) (node (node (node (lf 110511187370117) (lf 3342661) (lf 110511187370117) (lf 110511187370117)) (node (lf 1523884) (lf 5829873772398985314328) (lf 1523884) (lf 1523884)) (node (lf 981897982156300482) (lf 9298086864632337252424) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 68727060930637) (lf 6124994649384040972300) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 26939175854089) (lf 3342709) (lf 26939175854089) (lf 26939175854089)) (node (lf 103366442524836) (lf 8043537106642709839900) (lf 103366442524836) (lf 103366442524836)) (node (lf 14027448465) (lf 725164211931660302) (lf 14027448465) (lf 14027448465)) (node (lf 136905775538391) (lf 8707754993589701623822) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 32437673631771) (lf 819740898585133084) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107357) (lf 9297978755151535980574) (lf 12685107357) (lf 12685107357)) (node (lf 122610245001371) (lf 1157562553523453978) (lf 122610245001371) (lf 122610245001371)) (node (lf 8389500989) (lf 909818394529021978) (lf 8389500989) (lf 8389500989))) (node (node (lf 270353) (lf 1080977167783411779) (lf 270353) (lf 270353)) (node (lf 117111747322053) (lf 9297969756748374245422) (lf 117111747322053) (lf 117111747322053)) (node (lf 1777873) (lf 17248993398) (lf 1777873) (lf 1777873)) (node (lf 3162391) (lf 135253218738246) (lf 3162391) (lf 3162391)))) (node (node (node (lf 42334217674763) (lf 3244369) (lf 42334217674763) (lf 42334217674763)) (node (lf 8707709976289488437388) (lf 7895918115857467949080) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960629963) (lf 9298276037806919712880) (lf 130306960629963) (lf 130306960629963)) (node (lf 130307497500845) (lf 8560036924712169029644) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10403111059) (lf 3391869) (lf 10403111059) (lf 10403111059)) (node (lf 135802505322663) (lf 9150404801462079504412) (lf 135802505322663) (lf 135802505322663)) (node (lf 14765695172) (lf 1107974028549603342) (lf 14765695172) (lf 14765695172)) (node (lf 2039929) (lf 10334978068) (lf 2039929) (lf 2039929))) (node (node (lf 120409073885339) (lf 837756396606275614) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341871) (lf 8043735266125826129950) (lf 8523341871) (lf 8523341871)) (node (lf 8389369885) (lf 141300801519654) (lf 8389369885) (lf 8389369885)) (node (lf 9445881521099733975230) (lf 91270471270436) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1026919682631073957) (lf 5829855753602429288464) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 12027664488512367419458) (lf 7896026217641687826484) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 15638241477) (lf 909805199181332488) (lf 15638241477) (lf 15638241477)) (lf 3473693)))) (node (node (node (node (lf 13221601413) (lf 3506473) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241189) (lf 7895918111459421437968) (lf 57727112241189) (lf 57727112241189)) (node (lf 40136939708425) (lf 7896161326730020814902) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500509225) (lf 909834885995724808) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 17043571204107) (lf 3539297) (lf 17043571204107) (lf 17043571204107)) (node (lf 3288702993) (lf 8043618169236979400728) (lf 3288702993) (lf 3288702993)) (node (lf 12322848423588720590862) (lf 1157533965012746248) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 62129722695761) (lf 1044913185855012878) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118207768879251) (lf 837748700024881168) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416622745) (lf 9371927859933582409756) (lf 12416622745) (lf 12416622745)) (node (lf 1108004270018969750) (lf 882794047717539862) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 69827243630683) (lf 1654804) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 990879889489084556) (lf 927836086473351212) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 96718788214909369626001440) (lf 7379517376979811090472) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523603999) (lf 111063963279430) (lf 8523603999) (lf 8523603999)) (node (lf 3326211) (lf 8560181054193896308774) (lf 3326211) (lf 3326211)))) (node (node (node (lf 40134926016521) (lf 3375425) (lf 40134926016521) (lf 40134926016521)) (node (lf 128105521160357) (lf 7896026197850478526480) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912455598217) (lf 9150512904345811009594) (lf 114912455598217) (lf 114912455598217)) (node (lf 9150666052579048063144) (lf 909805199449767948) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 113810124972175) (lf 3309933) (lf 113810124972175) (lf 113810124972175)) (node (lf 168229171806260) (lf 7526983236581629083676) (lf 168229171806260) (lf 168229171806260)) (node (lf 7583965263) (lf 882794047046451212) (lf 7583965263) (lf 7583965263)) (node (lf 204517216518196) (lf 7305658328797149446158) (lf 204517216518196) (lf 204517216518196))) (node (node (lf 84628054252200188107194376) (lf 927825091357073432) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16845856923) (lf 6715425577628246376478) (lf 16845856923) (lf 16845856923)) (node (lf 14564368537) (lf 882794047985975322) (lf 14564368537) (lf 14564368537)) (node (lf 138005018534075) (lf 107762206408726) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 122606218076311) (lf 981886979388497978) (lf 122606218076311) (lf 122606218076311)) (node (lf 9445588753034933305504) (lf 9150548923247225389096) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1056857) (lf 1654913) (lf 1056857) (lf 1056857)) (node (lf 3162383) (lf 1062960575888064580) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7379382255801213173892) (lf 3293511) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11068532865974057410572) (lf 7895909108658213191704) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1679437) (lf 9298239987019668127816) (lf 1679437) (lf 1679437)) (node (lf 13429788193594314408012) (lf 6051225687487578062860) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 82208726765350394861289480) (lf 3252619) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 103366442524836) (lf 9297933718055750565916) (lf 103366442524836) (lf 103366442524836)) (node (lf 16174948553) (lf 882794047180668942) (lf 16174948553) (lf 16174948553)) (node (lf 140204444672183) (lf 1062960572264185870) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 50031738724379) (lf 927827290380328988) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091061) (lf 7822257243650597011486) (lf 16980091061) (lf 16980091061)) (node (lf 1126021967399051418) (lf 891802896977936420) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 1153060609606779068) (lf 107762474844186) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1319057) (lf 1080980466318344259) (lf 1319057) (lf 1319057)) (node (lf 117111478853765) (lf 9150404811357684154414) (lf 117111478853765) (lf 117111478853765)) (node (lf 1712289) (lf 1157554862176436328) (lf 1712289) (lf 1712289)) (node (lf 3326231) (lf 16510435446) (lf 3326231) (lf 3326231)))) (node (node (node (lf 42334217805837) (lf 3424599) (lf 42334217805837) (lf 42334217805837)) (node (lf 1360121175547961358) (lf 6715371531134182948888) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 114912724033677) (lf 88519813898248) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080994217999302828) (lf 8560172032700990390284) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 46732801155093) (lf 3506557) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107989974287310998) (lf 7822257242551085383708) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 65427317907527) (lf 88521021014036) (lf 65427317907527) (lf 65427317907527)) (node (lf 8121032793) (lf 11006148628) (lf 8121032793) (lf 8121032793))) (node (node (lf 120409073868947) (lf 1116979577060089886) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819325087) (lf 9150566932148176764958) (lf 12819325087) (lf 12819325087)) (node (lf 14832853149) (lf 1157552658723962918) (lf 14832853149) (lf 14832853149)) (node (lf 1056889) (lf 108862657576996) (lf 1056889) (lf 1056889))) (node (node (lf 1368103) (lf 7379382255796850196496) (lf 1368103) (lf 1368103)) (node (lf 118211393167559) (lf 8855355988668131672116) (lf 118211393167559) (lf 118211393167559)) (node (lf 15369543845) (lf 738665108095533064) (lf 15369543845) (lf 15369543845)) (lf 3440927)))) (node (node (node (node (lf 10134560903) (lf 3506477) (lf 10134560903) (lf 10134560903)) (node (lf 89464347826477860678565896) (lf 6862945479326081286160) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 57729259970569) (lf 9150548930943806783542) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108608430249) (lf 13557104648) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 43432789811215) (lf 3260771) (lf 43432789811215) (lf 43432789811215)) (node (lf 7583703057) (lf 7822347312344609701912) (lf 7583703057) (lf 7583703057)) (node (lf 114912858300559) (lf 1044923633363648520) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175177961) (lf 6124994650483552600078) (lf 16175177961) (lf 16175177961))) (node (node (lf 6715326495144419672198) (lf 963849490866397200) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16711622809) (lf 6862945487022662680606) (lf 16711622809) (lf 16711622809)) (node (lf 5973401685) (lf 10805755926) (lf 5973401685) (lf 5973401685)) (node (lf 13946306041455445885018) (lf 137452510461972) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 1302559) (lf 918829986596020270) (lf 1302559) (lf 1302559)) (node (lf 1564833) (lf 9150404808059149271080) (lf 1564833) (lf 1564833)) (node (lf 14967070879) (lf 13288611910) (lf 14967070879) (lf 14967070879)) (node (lf 3514795) (lf 1044946175365283878) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1188989886728896521) (lf 3506497) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 8560118009301034123428) (lf 7822320286348798918672) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107668906121) (lf 9298122885732774887482) (lf 128107668906121) (lf 128107668906121)) (node (lf 9150666052578913616040) (lf 747674506507747340) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 113811198828687) (lf 3457393) (lf 113811198828687) (lf 113811198828687)) (node (lf 1482805) (lf 8043492070646436053020) (lf 1482805) (lf 1482805)) (node (lf 5436448785) (lf 10805673996) (lf 5436448785) (lf 5436448785)) (node (lf 69827109511223) (lf 909834886398377998) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 119309428007049) (lf 1116976278525206552) (lf 119309428007049) (lf 119309428007049)) (node (lf 4094124061) (lf 7896017198347805163550) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 10805788698) (lf 1794139) (lf 1794139)) (node (lf 1135045111048782010) (lf 1062960572801056790) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 8191075032088930599054) (lf 1080973869248479299) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1614019) (lf 9372062974519473537064) (lf 1614019) (lf 1614019)) (node (lf 1827033) (lf 141303754604662) (lf 1827033) (lf 1827033)) (node (lf 3440913) (lf 129755526299716) (lf 3440913) (lf 3440913)))) (node (node (node (lf 7379454317793767399556) (lf 3490121) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 15906250925) (lf 6198817661073102192664) (lf 15906250925) (lf 15906250925)) (node (lf 12249124504285802504204) (lf 9150548947436481200212) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 139104396091621) (lf 84671790792716) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 82209907429036952849055752) (lf 3449251) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3691307031) (lf 6715425576528734748700) (lf 3691307031) (lf 3691307031)) (node (lf 5973385237) (lf 111061480095758) (lf 5973385237) (lf 5973385237)) (node (lf 135805995245751) (lf 129751902421006) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 50031738707979) (lf 981891931620196380) (lf 50031738707979) (lf 50031738707979)) (node (lf 4228341815) (lf 9150422816960100646942) (lf 4228341815) (lf 4228341815)) (node (lf 6241869901) (lf 17248321572) (lf 6241869901) (lf 6241869901)) (node (lf 14093889002893577470046) (lf 1107996569343279130) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 160531650773029) (lf 1144031961552699459) (lf 160531650773029) (lf 160531650773029)) (node (lf 8412670172896167502018) (lf 8855337970971087274030) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892581) (lf 1126029660020228204) (lf 1892581) (lf 1892581)) (node (lf 3490073) (lf 1126035160329830518) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9887797121271134789642) (lf 3359067) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 1450159) (lf 6641602569237720039448) (lf 1450159) (lf 1450159)) (node (lf 130305886822541) (lf 141303753916449) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114734767) (lf 13557137420) (lf 17114734767) (lf 17114734767))) (node (node (lf 1243039680132513813) (lf 3441023) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 1515577) (lf 9150422815860589019164) (lf 1515577) (lf 1515577)) (node (lf 12617996333166656798742) (lf 141298384551956) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 136905775456441) (lf 111061814788116) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 981886983818403986) (lf 810740296400142376) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 17114325175) (lf 8855220874082240544808) (lf 17114325175) (lf 17114325175)) (node (lf 16980353229) (lf 1157560355305472038) (lf 16980353229) (lf 16980353229)) (node (lf 2105593) (lf 1126010968523882532) (lf 2105593) (lf 2105593))) (node (node (lf 161631833538599) (lf 7895891089861657165840) (lf 161631833538599) (lf 161631833538599)) (node (lf 127008023109831) (lf 9372080995515052818484) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257863) (lf 111059801374728) (lf 15638257863) (lf 15638257863)) (lf 3227941))))))
set_option maxRecDepth 524288 in
private def p34312 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e743e047f391fa1fca887c1370fd60642886c6cb1052234e47388d2977b185c5de4bb18c262ec2695cd2b1afd442e21e83e2a0d30f343e2cc2903c11e863d087c487db0fb47f9cff30bb9206e834881aa2131df43bd82e11bc61cec883c3370bd144162fd8636a20721141e6489991321772880cc2903bd1fae3f588f10fb122fe3ce88bea1ff003c137463f8c7e177c31e485d9182217287ec043001943ee1d983af047e091487cc0111ff543d687a8424a1ef076416b50f5878a13c240cc7a11031306660c85d10b9613aa879c23903e143c6077800ca1df0914876c02f0c1a43ae143820ca1d340144284c2b853e131434e48ef91e223ba614c803109b22244264c198efa1dec615877f18521ab460c47e18f421f82873c1e5059943961e488458bba2114871c8e5113143861d483a10bd20ce286fc6030d1543763c0877d0ef61a2c2f2873aa1b7181420650d9836a05ea86bc03f21ab201c3d1c8e50f4540de408903707e5434e16f8cf0a1a300b420650cf8596078a866c7810efa19ca865c77b0b4e1762864c62f0e0d431e15481e504792b5e8638341067a2b5a863cad3068e2c02206c3c1081942ee26890baa18b0e842e181c2a18705ac00650c183a6066285fc5bb0ec24274445435586aa074c0b68198a173074c2bb90b8a17b028404f8a60a1770f3c22150b98b36176285bc53309d542d61df84cb0b3642bc85485d9089a14cc1f346a78f02135c3534cb9996e32e41db50b3879e15e424250b18f021a9a857c5710ae60f9a67dccfb19f20eda540c44d096529ae535809d150120e641c8396a153132c85485d8a15b0efc1f2509fa13e0e5a855c1e5048d42a621484b2a14f0f041fc800c8dcf1b9c2f286eaa14b1aa437150a38f42225a46ec20105e51e6e3cd88dc912723c440d487191e221c23cfc79f112616ea850c5bf0965219e44a8866a13f20dc84ec8fd11f51f4647387d0a137171c22550998bde0f92659c6330e0d32c66598cb1076d425e35485eaa12b07941a982cea12717b42f5509186a60aa41db414183aa05020dec1d1037933fe67e8cff076d423e2bf875aa11b07440ea8a5ea1170f442f550898c0e17aa843c1d50a76051a842c1d5028d420e0e8837703792156058907b10a9420630285eaa0e30d24838507f8c0617aa83ec0b11017202c83dc8d70f7541e61e18454a0ef1d9c30186eca0eb1d9c376440587821012839c7730ec941c63ba856f072e064441c906f91e21faa836c7790d3641ae1cb88bf118220f2834c8f11179419e46b88e8a0cb0efc2158404a0c7098c045487391fa21ca435c8fd10d522c647288b08f0b1e144588656a0c340c40fd505f91361772636c80d0fa722e43e94c4d8baa172c00f800d00262ea6007848c974f0ecc1d48019002e09ba5d0c5d5076a0ecc04280e88e231df43bd87110e261c6438e8c6c8e2f1e043bf8ba9174218445d347118efa1dec38b8c490e22313238bc7170e16311a827d04f07e141764448856a0b700740615059a02a201a3f2c78b0fc931a63c0877f18d11e663cc8810a0a320441fa90378f3221622f4c7810efe1df43bd85cb0b8617a435486030e721cec34586e30dca0c842aa848f09e60b6425282bd105236843c4c789077a40b642983f48bd31e043be877b0bd2177c2f0902d0d191f8e0d0816701621f8c3dcc8e70f7117a63c0877d0ef617a434586910bca40b6138873b064233c41708dce9a13083c10c8217194a359400881f099e3409c0ff45e983ee0e841d782f50f021df43bd848f1a121cf439c83210bca17a43468271051a33c48118dad094a36fa811c2e12046406a678d05719e20b8480d902d20a133c61de85d10b96352c67880651bb241641f8840f082a10646c99037194941661de8ff6a0af0ef43c0877f0c6a18dc207820f07e241560fd904f90ae22244074d09891e07dc1d083af05ea1e043bf904f078612b4252844d1b420ef46848d4b19e201943c3878910a60fc420790531bb217ec31a5053881e105420c8d93194a004c1f14d0985c241443c4882905720b1c6845051877a1e043bf880910a607f41f8820f081e309431f8dc48f2320b43c8878f8f1e000a827c5cb0b861552826c013001930963c0877f0c2a185c6124c698c2a185c634504b80c641261e69047908a1e143c1c7830005411642288e5104d20163cc8804a0871e043be902ea0830f0c00b846d07cd40fe0318ffca0731e043be9038a07b01941298fff80063ffc0f147c791ca1f1a0b2c063030a059281dc01f001940e61328674a06f004c81ac4eb07c940ce2158634a063177440488e7113540be2358672a05b239c414502b85c2402e2ee900b057940a600b800ca04f20243c48829057940960c280fe856f0adc811c1ff20433fbc414501f905240763c4880903f934ae16f8d2aa0370b8415e5019913e177280bc827202b23943fd5013a022402c2ee5011858a0aea3d6c8e50f59403e163900d8bba0aec805c89f201322e4416478b91ae1e2a5f5c6c317d5363e6aa82171b1d401e3c58002a00b2394422500383fe3fd67fa88088f2b177445087938f2a1e4c001500180063ffe3fd88e50f053ff60c2807e9ff700740064ff987ea3fde4298ff58f121e1e3c380029fe7226c7f8c8e710a51e363c6889d913a17727f7c8e710113fb63c0877b050e1a326ccc3bd1b31) (ReplayFast.packedGroup 6 0x35cc88385fb009237145e1810103ce0e841d782f50bbe1e043be877107520ce40a580ef17aa179c5da8b9d0d8616441b58c7f1b5a35fc6f18765077a240c44a87f9035e051c12486751a121e2c6e441478efe2dfc5be8b8102ea2c62024cbc303ce17ec1d083af05ea17442e185110b96051c3438c0f21ba01246bb8d8311d2155c0778bd50bce2e0a024c5d10b8614441d083af05ea079c0a386870bf62f0c60790dd17ca0e841d782f5009202542f283b50b96170c2ab90c511d244245db4c0f98d20ea41d0833917cb03bc5ea8be50bcf179c1d983af047e09145f1c01120752f562f385d50ba211042248bad802640ea0a3c5fb0f021dec0a386911b5a35fc6ec848f17592f0e0f383a1075e0bd42e885c30a22012404a83b51776071414a8bb79832012404a87810efa0ed42ea83b317aa30746108b470d0e304c04f8a3701d22edc12790dd18022e84135870f1bc2303a5dbcbd50efa30843c08c1d0bbe0c841248675178619446788d7a83cf17ec1d083af05ea012404a87810ef617542e183a904e21a44126825109662edc634833918ce03bc5f181e7176a37145ce86c31b9d31a619b90e11ae5319e1d483a1067203bc5f18be503cf179c1d983af047e09140f3903a97cb17442e18511170637125f1c5e70bbe17542e884410892410c5d3903a976f0a5402480950b860ed41d081c5177609c412683af05ea174428887810efe17541d98c67183a307c0748263047e2edc6e24bad877a1e043bf8be317ca0fd4309905497071dfc5c18bac98cf28dc04e8b46976f184c5cd4b838efe2e0c6348bb68093181c0244c65877a0fc262ac08104dd2eb65c18c550c262eb2611c3bd0776361a5fec1e30ff7177487187fa809318140244bb98efe1dec5fe8c6b0c262ee2603cc0722b21df460c8c070e1e308a62dd159180e0b846df40498bca1df43bd80490e760cdc2f48cd50ef617943be873b066e17a43c0877b051a1a442568d6e989f2ecc30a8c4e96fb1dfc5be4c53803207c2625cba707c531065ff85dc987f19042ee4b7d96fa2e045bf4c31877a41440ff4c2f877a413c0ff48e98efa1dec474915918821c3461f48e98efa1dec6328c3c8f1b1e3447440498c0601225bfc7810efe2dfa612c32b1a89306e3098c3097d3378c6bf81b11a952f7e17081b1865633c2024c3a1075e0bd467287810ef617442e183a90bf60a343488251091e12b419083391b32052c02480ef02ee05c428c8bbb183206c414acda117be373a0d8cbd5183a2d1c60d836f052a07242c681b104ee1fe444a882480930e841d782f50bce43ec8ae804917762e746bb8dd91a4a406c41488e71b4a13ec8164be184e233c25efc4fb1a412e0e3c08b829777447c68a82e31a552ed63608c6697631b043c0877f17621c3c38b8c4b0c2e30ba5d8c7810efe1df45dd4b83976a31a462946c18efe1dec5fe8bb10d82185462d4b818c2618545f04b7d8efa1dec5c18b810e1a2df25bfcbe916fe185c5ef4049836a00940249142981b03bc0da818098170ef47fc4bff8e261c645ff4b9d8f021dfc5ce8c251816184c606511f85c234aa5f3cd77223e33c25cec7810efe2e745cf8611172d2efe81881fc8093179c00683b50ba20ebc08f804902911b063bf877b17622efa0a3c77f0ef6051c36086bf0d7a2f52360c77b0efe051c60c86c117cd458601281b50191319e1d783a105ea447c60c4bb78c222eda632cc650e1e319a8afc8a30bb9315e008800c977731bc5dd861718ad45762f385d50ba21104224915b803a41326eecd7b05c23772603c77d1832300c3868c06a2b31c6c38a8bfe8f77179c2ef801707c51e2e32090608163027c0508b3480bf068405880030f161eea02ec05f000a01728abc1cb01ea0c1c09b4beb806a0a5c038911697af0aac074414797ae2fac5f24045808a051a223c4db056603aa222c4450b9e111a540c4c91501455626885730bb11a6e3bc869aa2a7136407451518af61d5a8a7c77d06321c0a0cec1d3033945361a48750a25b1aa4896510b802617bc885514b8be60f8a8a4c5f307cd451e2de85c10911451629685a1099617628a1c0250181444e2dd9113036545060e5834500e206423f2c0030fca05823e0c30b0a5216ec3e08132a27f14c40a2511b804a43c281bd03703f940e6142825098eb10ac88d4c638bea40e2184c309043d2ffe3be877b0efe31d42e885cb075e0ea41688bff0d6213ac631513d88da023289dc0f50ad2443a89cc5fb0d1544de46187c3912a1f0a89ac29f098a036a899c55f08b944c6007800ca25f094c049512d8bfa17aa624c61f0bd52c5e1e08013085a0f8a3f8c8950fe12c0e216805a958f312458b8b0302ba2b1a891c4a520f131268918b6302a231226f0c64f1bc144ae1e084a508a144a61e084a708a9449e1e7848ca0d741ac34e5125885a0162891c157029e2dea890c6050d15447e6bb82e11bb10f962fb83e4a23b07342b780f3177920564608814a21f0734887483b872e04d441d87db91be1f6a638c83b072d2ff61d783a905a21e043bd8bfd0efa1dec3c08c730efe1abc638511b8bde18d288cc2d103e9445e0e6813701be44563ed88df0f7d362e47187df912a1f7a62cc4151b152ef61a4819097631e043bd8bb10c222ef25d8c7810ef62ec462c51138fe6222a888c5bb0f831f6c46f888e8f3b)) (q (ReplayFast.packedGroup 6 0x226c47d85e1028e0e862ee80490ef61e04346828d0d16170c3208711150243346e44147833201247f6804d0ef61e04345848f0d1a09c447d829501de2e0c146819b11ce226c41485e10baa170c25983c30efe1df419082490cea1b0c1d081fb101e222442b83f509e6051a1d0c20f042e0e8400f800d0022357a1d0c2170432323c0f782bf05750a56024877f0ef617442e183af07420bcc28986ea83371dfc3bd885310120fd43c581fe809b01247f68d73033217543bd80490f021a2c2e1868d051a12cc138848f1fda079c14a83b30786012482b85f10bde2e8c1d083af05ea1e043bf85d10b8614440cd80ef003e0034092804d009e18f214ac5d50ef601243c0868b0b861a3414684b30332079c1388295076736b46d882e103fe2044404883511ce228c4148b831882406a14ac0490ef61e04346828d0baa1a2c2e184b30332079c1de83c304e2123c7f6819b052a0ed46e28dd301de2ffc7f983b2876b0ef42ea877b00921e0434585c30d1a0a34259819903ce0f0c138848f1fda066c07782951bb20ecc6f18bc319e10ece1de83f118b210645d68ca4852b0a543bd80490f021a2c3468fed07420ebc17a8271091e0ecc6e282e1185e103c62c8b9d0bee08fa14ac5d50ef601243c0868b0b861a3414684b303320a540f3c77d0ef60cdc0f3873c852b06640248fed0ef61e04345848f0d1a09c40cd80ef0b860ef414685d509660f0c6e982951b8a0ed41708bc307e2106462c9053194a410c62643b580921dec3c0868d04923fb41d083af05ea175434585c3051a12cc1e18271091e301c6178a81081e31648668c4a852b1e043be86750ba2170c28880490ef61a2c34683bd1fda0e841d782f504e2123c6e28dc90c82177444d88e710a620241f881fb081e083c2f38d0883372eec14a8c3083331dec02487810d161a34138848f1fda066c0cc8d730753368402490570bc223ea0ccc0491fda06646b941b19fee0fc20ccc19b00921dec3c0868d04e21a2c24781b120ae17840cc41b18bd221520ccc0491fda1dec3c0868b0d1a0a342f483a1075e0bd41da90c504e2123c2e583a9036230c45f48199177106c60248fed033617543bd87810d16170c346828d09660f0c2f585ef21c20ea461185e907420ebc17a83b5218a17442e585110aae0664884871111d22ee46a58d0f0656403a0cdc0491fda35cc6d085e900921dec3c0868d051a066c2ea868b0b8612cc138848f0efe23ec2f08b1909e61b9c16c81ff185e202447387fd0ee2376c0d88d448ee3103c870824f04a60f0c2e185cb0bd2155c229841517021dc46aa8d8f058a07725c0c3c30b9617448218ba720692c663bd80490f021a2c247868d04e2066c47d85d50b860a3425983c30b9617a42ab845321c2093c5d08b830efe174461883f505b2215c37588890a26203c0fd8dc5041e17841e185c30b9617a42ab845321c2093c10b8219193a2c643b88d5e9633007c1e19043174e313408b805491f701243bf877b0dca1b8c16c84f31861066e0248fed1ae601243bd87810d1a09c42f4819b10ab36b46d88bdf1a75066e0248fed0ef61e04345848f0d1a09c414688550baa170c25990e1049e17a41e183bd11f62ed42f0819b1bc62fa45e183f1081e414c20c841515022e846528d930e22007c0098b1900b1066e0248fed0ef61e0434682710bd223ec2ea868b0b860a3425990e1049e0e841d782f5076a43142e885cb07660ea45c084f31772066c1318bb1047e2eda5dcd0e10bd21dfc3be82e118321af46028b4d184e2bbc387814f1a9d2ec61e185cb0b862ec25dac0491fda1dec3c0868d04e217a447d83bd0d16123c14685d50b8612cc870824f078617ac5dc8de317d22f0c1f884151b2617dc5da4bc380921dec3c0868d04e23fb4429885711ce222444d880f0bba07ec32082171bba318c6b24bb9809217543bd87810d16170c346828d09660f0c2f58fed04e217a447d90e1049e0e841d782f50ba22e042798bb90bee07a45db4bb98baa17441d983af047e2ed45dbc4410bcd23ee47d8dda976b0f0c2e585c307660ea42f9826f176311b42ab8452970301243bd87810d1a09c4345848f05c230c242ad0e10bd22eec42a8bb11b5a36c469d832b17012ec61d083af05ea2eec60c90e10bd21dfc3be8be917021af427d8c270e1e34ba42acbb119aa35ac68a8d35077a0fd403281a110a92ec66188cdd1a76346c03281a1175f41f40ff4ba380921e043bf85d50ba20ecc1d7823d088618f2360c4fb07e9179e2f386c097070ef46d04b8187420ebc17a877f0ba2170c5dd85191832300435e8c0496ff008c62b405f80ca017a5bec021209923ee6128be691d72d3404f8a3891b31bc436445e78bce2e0a3c5c4f305b21b9a3b8c5d50b96318c131848c8ecb22e446c4717917223aa361cc3f1bad179e3618b9c83cf15442f440498c0a181c02441478dce0b6467840498c0617ec1d083af05ea17943be877b0ee2079c5e180491b8a35cc0a382510e761a1c6e9878b01de2f542f38bb5173a2ec4361859106d631fc6d6876505b623ec47e883716fa0fac38b83250e1e0e5c14e8bae8e2f1dfc60d871696fb2ec43bf877d189e1c3c5d18613186d1e2e3bd85e50efa1cec6e98d731b8a0e841d782f50b96170c2ab90791b32301c388878b1633083c830478b98b62ee43618dbe828f) (ReplayFast.packedGroup 6 0xb8c15e4dc58f1e1f9c0b14dbf838203226d8c35305420eda6d6c605081133066608cbf076d35066a08d3f076d36a6378861c9b4b0b840fc4da185c20ae26ccc6f10d69364e00c85f71ad60ac41f18d8f89a642c26c3c5370289360e15f81f298ff07f41078c7e9aff1d944064c7f98fe07ca6bbc6011aed35ee26684089aef089c1044d73a13e1d8a6b7c315048935ae00c85f70d4e0ac415681f09acb0acc0624d5f89aa226a607c2c7181d356620784f30815355627983f49a9f177c2044d4b8bfe10226a2c02f00523aea625c43d18951da6187876905ed34ee42683cc9a6b411415d4d2fa08a0f32695c4a118b134863a0873906a21d5a68dc55d0799345618987029a1f128421784089a13181c10486310d1d0bf688083c885f30bf41cd82f889eb10541e44413882613d41f94ce584e207fa66ec21903f933562f7842b07c532ce00b83e2916322c444c4ca5a02a313264ed0050791325e82383c8991f41741fa4c7f857e0ae2635d0090579064e0bd81d303261762634c2e31841319e0178c2e98c7004c21690ac98b70c2c2f44c59884e1022627c5ff08561022626c21503bd312e009876e985f17fc6174c4185ce07fa61fc7f9072d30de3cd88fe986321b44454c2f8856102a615c5ef002e1dbc1f1852b0af21762613c31d184b14bc3814c23877e17bc2f54c21858a0ae260ecba30e75306e20a83f2983323f43b14c1388320fca607c2e30571301e37886b6980b1bc416386b69803043c3e9878e97ff1e4c41782b897d706d48a14be9858e0ae25f3c5f711e12f9626a80ea97c71c9c2f54bdf8b060d740ce42818c0e0a04110820897af1adc5eac88f104d2f0e23e83e6977b0afc0f64bbb819a01f25dcc40f07e52ede26682b121612ed610e81de9763083c0ef4ba7852208225d1c35b0ead2e861618b02973b09c45c1c6950d1d2e0606690070f6201f258cc2c516070ae4540d01703c529ae45f869891fb1e7c48148fb8bee00641f348f1803207d2474c78711cf3fc41f948e5885a237e011805691bb1a6446bc8bf1115232e2618bea8f8307343e048c78a4a44ea460d0bd14d522e60e59070916714948ab404586360112457c0131605229e0099124914b1dd48a6489583962ef23bfc77f2191222618a909090f70c3c46e48438efe32ca1e6c3bb07991bee3bb86fa8323072c0c847618ee61d823b1c7730ec51d7e3b9875e81af073c06b40d9839e03621e3c3bb078d0f2e1dd83ca87930eec1e443ef877a0fba1f9c3bd07e5037e0e780de81b7073c06d469d8ef21a7209bc1cd026d04ce0e68132826307340984135839a04d23a8c7750ea11a663bc86989043210c410485f912a21ea41ac89510bd1fe644a87f8800720d40014831906a20c23ebc8350fad1f3641a87cc8f5720d43d547e991121fa23eac8890fa91f2e44487ca8f6b22243da47a991121ea2436c8c110d921964608864903b230440e487791be21da42dc8df10b52206478888090c723c4431464391fa190a43fc8fd10fd228645c88ca8fcf22e43f347c991721f22263c8d7098d225e46b88b28f63235c3d8489191ce229a3d2c8e70f49223e47288c6911b23944524643915e190a2eec8a10bb916ee44b85ba911722442dd486f911e16ea41fc88d0b7520f644585ba898f21bc2634397907e0e5a3cbc83d072d000e3cb800291470efc81441af839206ba06ec1cf01b90fd61de83f4836707240d9489f8b362a023bec77d22a1226e0eb8bd690af075c8a94855802e44f2429c1d5227d0f9600c83e490830efc8a54837877e4522416c1cf2269208e3bc8c2a90270efc85748118a6642ea404c315218d1e2e26890b28ee30054831476f877e42623adc77d211d1d6618a909481db075c07640e783ae039a072c1d701c903ae0eb80ea87c70efc1f140e983ae03a20cbc1d3032d06560e9819488a30f0c22841c583a207120e0c1d103810f861df83e087cf0efc1f343df877e0f7a205c3c10815101e1e0840688130f04204414983aa05220a1c1d5028505160ea8144889f0f0c22744538786114a3abc77d0eb51c1e3bf87068e0b1dfc38247038efe1c0a380c77f0e0106fe0e881be838707440e147558ef61dba3a9c77d0eb11c463be87568dd71df43aa46e78efa1d4a223c1d7088d1b0e1df910a86ab15dc1aa463d91be204a2f4c3970b76428c42045e7906e0e5a2eac397108621022e8c605096200a420645cb81c2023a2e1c74509c60b2c5fd4455877a40da1f8c8fd10450ed6236826e87673fc43fe43af85b20af21d4c32104a6093a1d0c285004e032214ac3c308aa05d406441e784d6093a0cdc285004e08320ccc3c30bd5051e19b8250809b01247f68d7300921dec3c0868d0d16013424782710752051c0248fed1ae5051e0cc80491fda013414a80ef170617543bd87810d16170c346828d09660f0c138877f03ce051c6d28db103360ebc0fd8811101220d447388a30742178437285dd05b22ffc67843af842e08646ac8be3192d0e865c1889b0741066e2ea877b00921e0434585c30d1a0a34259819903ce36c402682710efe1df4190824919e20b6437285e10cea36a432085dd1136227c47388b9101220b40fd82bb2022083c15f81ef1ab1051e2ea877b00921e0434585c30d1a0a34259819903ce374c3bd80490f021a2c247868d04e201345c1819b11ce))) (q (q (ReplayFast.packedGroup 6 0xb52933c5f1225948c6918824ca33715fc8cd5265854a02e4074526384c6099424652618b3a1cd43aa525f87060de4128525d8a7214d41f251d586f6475292dc68924b31d5c39e5257803217dc919519ba336483c3a9487f90fe151a92ac3790ea9494e9108450a4a31a2c927c693054f0a9c858524d8b320edc296852b07c9492e85c85a107ca14ac1db5221803217dc910524988a241e4204840d23f316648fc5247861e07ba922c2650bea19ea921c5a5205948c6145824f2447005413190e1244648c40fa52418e8a1ae291fc337247b1a2439e523b8d3e19d291cc0052467093c12681f103ea48b41a59232a4630d2c91852378c0a1a3a91ac33702fd48ce1ba923185460b52917c581033948b60fa831503e148ae008823503e148a63d687b6a44f004411a81f2a44b107c1e4522384c60054870831503e9488681b84ad216a114a8dcc02f2371487e066803ea42f00441129216a43b009c30382910419486e904803ea43315e41db521783e20d4c0f952158a1e0492909c02f08194846130824ea41f0d44127520d850e480a905c34b049d122e2ef820a890f122c2e48486a4131eac42743b588d60ed2903c417079140d63069034a40b04b402050298a7640a28f3c285004e181c8f39038a40709441a6824ca40309ec156824ca3ff0a1c12651fd865e05e48fdc359049d22a630386928ecb1d9445451f98a5a45128fbc287041147d61438146a3e70c4c38351f184d247be198824ea3db09ac0f3809123d70d3c0b790c0a3d311a421483b6a3c7183401791e2a3cf08248f2c24d06e60c3c8ef51e384120c3c128837323c3094412691df85520d3416a51dd850a009c8edc6070411476627183caa3af089c300863aa3ab0dcc12851d384b609328e8c027238d472e0eb81d50042472a8e7cd33030a33f28e5c011239547360c28c86a397089402a51c983ae07448e3c285018146563049194a38b103c02e51c3800e05e28e0c21503f632966528806a37f07440ea8ff11fde0fd40fe81070212297a550c1d703a2075455089ff013e29ba8dec6750cee0d5c8ddc57f0e2146e63068408a36f0a1c12851b5803e43c28d9c5a1076d46c630187670dc52ede3468693176e08228d7c07d007e1e943d751ad86ee167c0ba81c098ab0aac62a51ab85be41c22e5c0e1001e172c04691a986b243028d3c0ed234b0a9412646d98626345438386d10db2424a421c31d1085468e4498256a343168c1bf86e10ea9467e128824d069a0aac137519d88d611428cdc35b0ce21d4a8ccc2b301d9360e10c861d1b0607f28cbc52d0a760492624c53d028918ae3158c48a32b00b4287840c8fd71fac09951938a7a1c1a564ca75171a03d45644127887218ea091c1230012049a8c8c6a920fd463e1439098996711fc659518d849a0dd4127518b8bf61a7c34751898126023415580eaa2ab17b42408db18d3e19da024c0491b6130ae0248c2a832701240c951458092455285cc049228942d602490b4a153012485c4889809222222ecc04921510ede02485d885ab01241db42d385aa0e8c169518784be09328c2c049049a0824106825f061e0eda8c1c1a105c62d1a8c0d009202145fe22b917d891e11428bdc32104a144ee32c865704a644ea8bcd15916f145de0a88b0097bb01843c94bdb97b62f743868bd8a2eb213446647c58f8a0f2a8b9c253049945c64028db8a17f122400b8482965b165c1b890be82171f4c0854a57957a040c52b4b2b960e2da40a78c3295572aac5968157165545be0708056a2db0cdc127516b86420aea8b4c21903f5459e58e8b9b020a29da8b2c2df0571458e8008c4ca2bb143c17a5159988e053c58a51578f7202ba8a9c4eb07c1172e00785ca8ff71abc3fd51518d5e1ab483447fb8ff607823cdc79b10dd4536017820aa29740648a4d009057144fe42683caa27b18540ef513b88ae44d61278453064214fc391512584e2093288fc02b0411442e1de8794991f13cc6475109804200323f1c0650fc5441e5ac8b43020e299a5b1c70d16c544062368450a1f701543158056a1cb1d3c2f443ed8d7a0fb2871c02f08154386131801503e11d7e378875ea1bb0dc43b150cd8d761d82864c6a90a2942f600890bca18f0f042f548b191621972453c023114d431610b81faa17b08940f84db985960782024c0491b7142ee10b81df20c741640fd4d838f3222b25fec33703cd01361078d82809301240264781a0c61a623bdc25317f91b1637886c4809301243c0877b094a1a2a859d05d18c942be22b83c8a14701943c9509f8046102a84cc26b0499425642283ca823304640e050918bea17aa6acc02300192f466ac861c979f21341e44bcd97a22f343868bce977701845dd4b8180c22e02847c1df203b40743fe507d84d61212838cff503f9418e45f8900a0af0894829505588e61142829c0210411414620a8850a09f43a4632485198ca3274428504d882a4392823c3130e0941160e7888b10de1e743ed80dd072604da821c25108a202fc816503780320f8a81ac02f041940b61c081c2a053014c18d81489ff314cc295840499b3335c66c85d88c331bc430c4d25854a03b2691cd251a460eda7f9c53102913fb647788389bc70b641054de185c207f26eec2e703f9376e2f88dd98bf617aa6ebc4cd2161374e2d481c29b9f0e941d582d09b93) (ReplayFast.packedGroup 6 0x26c5144a459b6a075c0e988551b11290e0d68d9d0ba636d40eb81d310aa175c22189a700ce338c6e38c9b00ca105c69f812f0aa202340458dd108ae094c32083c91092225c520c7450cb906b66da828d035928ce6ce8417145b085417e4a13875a0e9c1d8839f1981282669c8417191527de161893395020aea45cc417025d22c614680c08feb0b0c15d47eb9912085468842e585be07fa10dc28d04a106be3a288b0835b075c0e881d30182031c002844d011904be2e981d703a617340ea893305ca28244fb812f01ea2e5a097c1d703a20b9450981d513ee074c5048cbf001e00544998007000a0eb41d383b1073e321c63e8d0119f629040d68cb9025e28fc67a85690a4a047c3f587f5043606bc67b859702f222e4523421b83ae24640e88a1303aa27dc0e98a09038e053452a8acd060e086c1a181330fef1f6c63847f58fea1fdc83787db03220e3c09948b98dc249823f5c38707121fac0c841ad83ae074450981d3141205ec521815119ed04be00283ad197e0e9c1cf83b1002a33ec0078c8705ca24cc6808a2d042a33fc10d81d703a2284c0ea89f7025e31f448c81d31412071c65c8a3f0ad222e4566834303221fc41cb81ad153122e61728933197e00141d683a7073e0ec400a8cfb001e321c6808a2d042a33fc107821d1a16180410488b90522332a45cc00703a6074465f81d705ca284c504814d19ee05e40078c87074e0eb400a83b1073e33ec00289331a0228b410d81d513ee04bc2e681ad1a0a22e419b89a70ea62912516c1d703a2284c0ea89f7020628cc1d383ad07620e7c67d8a2114aa08f410080c1145a028c6654a4183ae074450981d513ee0484520810519e92a668e38cca94ab0eec0eb81d30f06325c80a84571532077a4d3c1d70b9a11cc8f642e59a0e075417281d314aa24cc65f8015134d2b363c1901503ae074c64b81e308ae2a661298090934f0eb41d38cb9153203e41668a8685cb32fc00780151266001c0028acd05ca324c0968d1715b60b0c0ea81d1023e0b641d683a7059a269c5ff4adb800a001c0ea81d105ca24cc65f800f192604b468b811f0066005456685d30b8a0eb40eb83a70bae17345d582cd05862cec5c380970402030466c42e5800a001c65f8015001e2b340e881d515c600cc56d80f501e60f2c4238fef05ca322408f82d917964b0495f81ff19210b9665f8005000e00540078acd15b603cc571803305ca32445e592bf83ae074495f83ad03a20e9c96142e595b600140038cbf002a003c56680f301ea0f2c427880503c60d144238fef15c60a6c0198307075a07441d38bcb25820b94961c097059a2cea172cc77038e035c3e1839705ca07fa960c1d703a209c404c80c119092b6e0028007197e00540078adaa57f471c6424bcb8776075c0e980030f06325c427901508ae0f2c04880f704a6078a571cacd1aa62b6e0e98acd075a0e9c16682c315c52b361d681d703a2074c1d881d5191a04b40198d11023e2f2c55a8acd047a080406092c115b52f2e0ea81d1191a04b4688811f00660eb40eb83b101e64afc5c38b3b047a08040608bcb2583027466852bf875a0e9c16652bda27e20ba6a9c0f501e61f12590c1d103aa2c840818a789973174c2e684e8972f13a451f4a2f83ae07545cb8a8f006628ca499c007000a0eb40eb81d103a60ec40ea80190026005c6558c831266282455a8a55025a00cc6568acd023e08f410091431aa62b6a499c013002e320c499820f197124ce0098017190632ac00c8007000a0eb40eb81d1074e0ec40ea8933025a03cc656811f059a28bc59d8b87047a08048a18bcb1aa7027465449338026005c6418019000a0eb40eb81d10762075449989f714f229a411e80410f4a1e1c04b91c7195132e600b80191972354c655839f07620eb41d38cb103aa0b341618a869aa732ac1d681d7074e03cc01982cd145d32e665583ad074e075465c4bab875a074c1d383b1073e07545d58019002e32c411e8cab190632d410a8acd197329e407982cd170d2eae2e983ad03a60e9c2e683b1073e075465c8d67192600546a9823d1a0208545668a7901ea13a45d552bb883e105464a52b988e619e43978452a4cb133c93252b7862a0c3410552b587761e4a959c01504da07d2958c5710b321552957c1b5181a03bc0bc857703394ab6219802308114aae02a805b09b2226a50bca17020627fa954c5ed1bb1445614f84c50d35146e1858529026a445406e45178a3616fc28b52a78a5a1442952c09d06da06ca951c30f0546080412252a18b5607123ddc46d0f754a7e299852b08154a7637686e50a0a1c1a94dc5770aad0d5e1ab877ca533129c228529787820fdc92590370af20f926bdc6a71af642c294ac60d005e46e4206852d08954a4e3008638a523182c84b528f895a1142946c52f0e014a2e3d1803e85db00ac176820ca5131f34427528789b203aa942c58321814a0e00a8473250309b4047527f84160dec1868048a4fb17dc0f9527b84c6093a93cc3850b56070a93bc5750ea549d626780eca137134484d848ca4e7105c428448b84460c5c18881ed03de00142454bb78c0e2eda937c25b24dd49c6127825104c2096c14182d4a4df098430082270be209246bb8207000a0dcc0f9830d05a948c61319230a4db1334340824d04b60994858526b84ca17d433b52698626)) (q (ReplayFast.packedGroup 6 0x2d043ac8aaa9753175c1d8863121612c5601a84c3162704dc43ec18501bd1fde0e887790eee2dd497d8b7681b3074c1d385cd01b21d5c58a474b80660a6c3fb81368e9300c422440d983a6036458981d3075a0e9c35782d115cd1506354873e81b31d0c3cd85d3075a036439e870701aa377c0e981d71416074455f85411622193c3288b2b15aa1d24653803500662c143198ace8e93075c2eb85cd03aa1d243a58633087a2ea402a474b83ae0e9c1d881d500ba015c11c90fe8e93007400f8cf3034234b22a0c1d303ae282c0ea92fb0c5a2b3c193c05d0066329a06cc5d3075a1c0c3a181d103a62afc3cd80d503aa1b3436b86d515da048c081873f1a5903562e2839f0e1203643aa83270dae1b5406a832b03a2075409185cd074e1c243a98b5b188e30f460181090e8a349a06ac7090b8a0e7c3aa86bb0b9a0e9c3a981d1038e07542a08543071a0fb48bb877501aa0544529910716b2148c385c86f10ee140206ac77503a2075409181d7038e074c5598a0715d62be4081830106d2148c2808d2710fa21cc3a587e10bce20f406a8134871b07440e9870a864f03642e683a70e121d4c0e881d3064e0e34385c15d02ae1c54562438d8e1217141cf87550d76075c0e992ff071a1c2c5298151140e131425c8afd0cfa2bd2385c3ed0a520c2c2e683a70e121d4c8bb87750a8615040eb81c703a6175c1d8870b0c1e42c43a485e917b60544503829f15f92f6e0eb81d114220a7c5ae438d8b9a0e9c384875322ee0fb42e2839f0eaa1aec5ed838ca5ff07440e98b5f02a22bfa8bbc1d103a645da5edc1d703a6294c0a8836d140e2b64262867f15f9294e0eb81d11422131425c8b5d0cfa2d521f6c1d103a60754529815114cd0e361c5838d0a8615040e881c703a6175c1d885290e161e7c30788c321621d1434c8b5d02a22bf2193c7090b9a0e9c3a981d703a2071c2eb83b103aa0fb485892fd064e2d6c51d8c47152e3114621877506920c2c294829f098a2f6c3d087e10baa069c0d19045905a0614099432783ae07440e3832706521e6c0a78b7716f228648228b74a5fb075c0e381d303aa2bec58a8b13141629645888327065241163ba830b053e13142ea8bdb918a1d1434c43ed8e1217141cf80d90eaa1aec2e683a70ea6183c19583ec936f2c4c0a78b7691c3053c2b78b788f3707440e981d514e2053c52c470b8eee0c2c294879b0df50fb60eb81d1038e074c0ea8b5b1476311c57d8a97188a1dd42b7830b0a521bec47088e3117e4454621867d186a165425c879e81b317341d387090ea6075c0e881c703a6175c1d881d5158e1dcc97b92f516b628ec6238afb152e165c2b783ed053e0a6c1498c43174a2f6c858862f0c621a046228c2d186a14a401a84c3013e222c822879d030a03621f6c1d315f617341d387090ea6311c2b7834903a22d6c2cb837103aa2a5c0eb8a3b0ee6071c2eb83b125fa0e5c2ea890520e61aec97f8c4321620fb4622862d185a130c29385e887db074c57d85cd074e1c243a98c470ade1c2c0e88b5b0b2e075454b81d7147626dc3b981c70d7a14a461e879f098612e43a28c2d07da30d41fb8da6a5ff071c2ea88c503aa2a5c0eb8a3b0ba60eb426291150bd2183c294870518894bf60e88b5b0b2e075454b81d714761dcc2e981c7060e0c2c1828ba5188a2fcc97d8c43098a4b8c30786330d3630b446185270f3d4bee2eb83b10c5e42c297cc0dd0f3a1e5a61fc103060230fc0d952f783a2074c38d870f22f14bd60e881d30e1a45de8bb8b60a5e7075c0e983a7076209bc00b808ca5e31a243a052ef81f20f32976c2a104dd4bae2bb91a8a5d3166428952e78b4a0702972c089245d4b8e18c870685570aac07652e180ca000a96fc46b08a54b7686d91f91b594b6e20584cb08194b6686782cb0bba4b5e32586b8a5ab1aa43a052d388a64b462649078a59f004c1f050d991221ff284fc42d213d0a2600390d884fb0a2413e82d49787005c5e152cd800e05ac04952cb85864b260f192c787520aea962c321049d4b0e2fa9238a443113491052c1885242b2914c061019a02bc914807887cb0efc1f252bf8776440a94ad19d0b36114a8e3c5fd1845457601480c2a0b70a340a34d098bfe10ac2f7863899ff001c0464cbd99be018465e4cfb84aa077a568c32113ed29fe0e981d514fe03d45684cd983ae07448e84cb9894a336a63eccab00c2332a5e5c3ad03a20e7c0ea802d023e45740904bb3976601840328cae976732a40318cce97571d9c86f4b9783fe0af45c3c27122f52cee30382870d1d2b8e302840495b719042ee4a15875a0e7c17b40a7875a0e7c17a40a383a2075401580ef05e2047a04cc1d703a2028c053809914292b362eb85cd184617ac2f6848c9533075c0e8905a8137026c540cdb5142601845228ce294ab174c0eb85d703aa015402e8013088129160eb81d1051a12b406349a783ae07440d6c029094e030a04dc1d303ae026c007808b04a6023422b8a45035a1dc40e881d519c635740328d3f134e24cc0f18321100605e442680090792290e2078056934f0b0c683409b948a06b46da89a703ae074c3b888551486338c0328d3f0aa2026a523c74509c60b2c35c409b9ba20e9c2e687530bae129404d8d71005e0a1c94a8d092371026e64d8dc71aba0eb40eb83b103ee085411e87451766) (q (ReplayFast.packedGroup 6 0x74c3798525064e161c2c58b5911fa2b1a13cc1d1014e0e9c2e6877504f114960e880a701b20fb42e983ad0a4a149c5ab8b510dea1c1c3598bdb03a22d7437981d71422183c3198b1f0066037c3e188c30d351bd60e881d71422074c55985d70b9a019c039912716a51ace2eb83b10d651bce0e881d71422175c1d884c509862d745a886b38c5a42c2193c0d903a2074c0538ab30ac6075c50883ed038e175c1d8879f107e16ec47b881720de1e843f0832716ba42c497d862d163e2d4414d830716290c9e06c81d103a6029c559856303ae28441f680d50ba60eb41d385d70b9a1a5414f87570e0e1c0c8bb860f0bfa2294327865116a62aac1938b570c7a2ce4182911d162a019c8938b508c7b07440eb8a11075a0e9c31e806701be00cc16b81e5163d18f61d385d70b9a0ec4137848d0be207941e78638864f07440eb8a1103a62acc1d383b101ea1acc44a8b3900ce09bc0ec81e5163e00cc183821e84f31d5c5b040a783ae074c06c8151140e0c9c57e84c5053e074413c8ac70ee6029c2c683ed01aa174c1d681c7074e17343b18901120622fc34d860f06d21d4c8bb85610f3e14a438392fe86d30e9c2e69258864f07440e98279158e1dcc05381d701b20544503858d07da03542eb83b103aa42c461e876322ee1cf448189050ac2377c1b492ff25f618b41938aca86d3075c0e98a07038e0c2c294879f0e9e12e42ea8af505261a0456c4279814e075c0e980d902a2281c2c680d50ba60eb40e881c704f22bf433f867d187a2b6457a80c70c7a45dc149809d097233ac67987750ece33bc38192ff0de61bd48724279814e074c06c815107da03542e983ad03a207541b4827925fe1b5c47e8aeb0246040c69687670e0509e60eb81d302a2281c56c809d098a0a7c3bc895102b616341f681c70a5218f43cf883d104a230c3f982790d364a94309810320e10da605380d903ae074c0a88a07098a1de42c683ed038e1a2457a809f0c7a0da497f86d711fa2bac57c81030a46444a1b4c52906d118f60e983a70b9a15843ab8b0086d3075c0e98a07098a0a7c3bc85d3038e175c3cf883d0b76230c43587a10d36126406e860f0c220fa4018844915e1029e0eb81d301b20544503895102b60fb406a81d107160dc40d381a306da0da45638ad915d619fc36b8afd25fe131428d80330f262b2c407820103f236043b380a681b307440e980d916b620b4621863d06e20db4563867f17b118f60e980d915f607445ad882d188630f48ac83490ade075454b863d188a14a418587f703ae28ec06a81c7208a2b1c2cb8763120624143cf85d509720a4c61acc350d022f62822c1d7147607445ad81c70cfe19f45ec8c350526165425c85e898e3165c86e482d83aa036454b863d188a1fdc0e98afb03ae28ec0e88b5b038e0e9c2e6930103570a7c294830b069220b40d581a9034a0e5c3e187df208920b61a4856f098a0a7c294830b0bd216ec0d381a30f4220b40c287c08c7b1fdc06c81d5152e074c57d81d7147607445ad80d50ba60eb40e383a70b9a18f41838301174a300c97d86d718862b1c26287570e06210c8ac86bb185a15bc2938b2c8fef03640e88b5b03a60e9c2e68775260118f606c930526061fdc0ea8a9703a62bec0eb8a3b03a22d6c06a85d3075a071c1d385cd07620e5c41c8c710f862ddc477863d185a4be45d280330eae1c1c8ac860f0c5a15bc452821f18860764262865101be2f1c033826ea5f3036498293030fee4be2982c1d116b6074c1b88369158e1b5c601530383a6036457d81d116b60e9c2e6834926031d5c8ac52f983aa2a5c0e98afb03ae28ec2e981c7072e2ddc4218c2c96ef1f7c3e1852716291fde0eb8a3b05360a7c5d292fb1885036606a81d703a2071c0e9879b01b2053c19f8a190fee16bc2db85230a4e14a45b88b6716ee21f447e8ac71a4e43fc2ea829b053e2c945d48b74a1ff174c0e8830710862c92693c5d3075a241463dc7610d761c0a47ec5d3075a1b54381487d83a2074c1af83651692205636b8ac68fef074406c814f03ae286419f879b01aa0eb40e381d3074e1fdc592803305360c1c47e8ac718f62dd43bc84c50e960d7c5a486d716ee184c40a911701be03cc3df8b410c7a43dc1844815860e0a6c01981d103a60e9c1d8806700e20614555813704de1f740ec881506111d2e183829b00660e5c3a587c310f931ee0eb81d11432071c33e867f16d6031c59a84b901620d8463d92f891fb1e6c18381d703a2053c50c829b00660cfc0e3877306ca1d2c2ea8397030a24143e180df0b621d8a3fbc1d101b2053c0eb8a190f3603540e381d3074e17343fb88fd07120c041858b4916ee4bec5ba84c50dae2b1c68a86bb0db62dc42c8876112061e7c3ab88e09a2b174c68a46d78ba61b5c68a48fd81b2053c0e880d503a623f41b0835f06ca2cd45a48ac704021a24053876720f2370261ec3a70b9a1d5a47ec0d9029e1fdc0eb81d1143203540e381d3074e173461e8293053e2cd45ba8ba90d0219fc5b38b6b158e496426185930ea61d8c47088fc987b03640a787f703ae074450c833f0f36174c0e38c71072e1f6c3e18b1516ce30f44218b76987b03640a781d10f36075c50c81c70fee0cfc63887db072e1f0c58a8b6717522dd42ea88f9074e17343ab80d9029e03540e881d311c22de445286af0ca2) (ReplayFast.packedGroup 6 0x22fc3ce81d703a21bcc0a78a19014e19140e980db00e201cc5558b2b0cd21504482418b83ae07443798187029e286419f80a70c8a074c25f84c5165624143348aab00e2468a0c3c1d5152e26e405385d3030e0c0418588250db220b20c3c1d5152e061c07980d917e5061e0eb8a3b03162f1c14b818703aa2a5c37981c7032216dc2d98529228220b43f89305072d06462e681d71476062c5e381d5152e1bcc2e981d103a6232c61681910ada15a45958c3b079e139a0c8c1d71476075454b818b178e232c6168071052e061c0e88b5b0de6174c0e39141221e1fb43f880330fb62e940998843034620b43bb83968317075c51d85d3075a0e9c0c5890103220a6c14f8ba518861dfc41686af21ce2fca0c8c18b1202075c51d81d116b6029c0c88c430cd230cc25f807303561e7406d809d013e30d20d5c1d71476029c0c589010322310c3348c3300e6075454b83ad074e1fbc88e86f517e506462b78775030e075c51d81d5152e07445ad86f3014e19142e983ad038e074c0d584c5105a1c1c982860f1046230c46288bf0f8617544818301174a209442186d7185a2b1c29385971115062e0c381d71476075454b80a70cce19c46218c3300e615b40c587ef03220d0c0798bf28687029c1d683a70de9062e0eb8a3b098a0a7c053864514d5061e37981d71476075454b80a7071e0e441a2818b0686061c1a48bc717e6311c3338c4314e600cc3ac8ba494e7075c51d84c503aa2a5c05386450ba6037c88b87c30a52230c416869d0c1e4b8a504c29f098a41aa4dbc1d303ae282c57d86f3014e0a5c14f8ad50cce241246bc4c511ae208a4b7c83f10c6117a482c1d103a62c440a78b74920700cc18380df03161752382c5d3075a1c1434f80a6905b1bcc4168c4492031bcc0e881d322f123761b28760912b174c1d683a70b9a03d407982d109d62fc2416c1d103a626da412c6f303a2074c6018b4302a22baa40bc88f0d7119ae3358be28fef17b434f92a90d361c9c339475f8ece4b5238ac5fb18451bd613282d68de707440e9817d0d670eb41d383b1073e350234dc69f0bf61a32319c4ad20f1150614f86988a4b0a7c26288dc87df14a462d43af88e6114a1b4cd370ba6175c5048443025d09e61439052814f07440e9817d014e34f42298457049e094c128907903a2074c0be80a71a8e1a2425283691a7209e46a641af8c8206ba13cc641077a06ba0aac1d103aa29cc5a7810716e503661d683a705a1035606a87150e1e2dea06acb6316b5029e2e983ad03ae07440e381d3074e17340ea80d501b2029c0ae8157149e280c0aa8ac10ef20a7c2628279075e2b1c1b483650ea61d8c5628901213a158445f883d0d3614a4307870715850ebe06c80a702ba055c13c81d303a20554560815f01aa0c240e981d703a2280c26287791286071c1d385cd0f261d5c56285610682177441f864711de1d42193c6cf0bd50c260e981d103aa293c2918529157a23f4561427983a60364053815702ba07441d385cd04f20d043ab8ac484f3029c06c815d02ae07440e9858b158e162455c8689155a0d840ea8a4f0b0e2af447e8ac30616075c50181551582131414f894302be03540e3906d0c222ad41fb86331b5e3fdc1f7415581b2029c0ab815d03a2074c0aa858b0b122b1c33e8ab882ab0364053815d02ae09e40aa81d103a6175c1d890b1187a2b142b087750c1e075c50181d5149e03542e983ad038e1e7c437881710b60c2455a8035084a0f141938ac325f61c0c02e8541194d0c9e0e881d30ba6173435684f115750c260e881d30bae0ec48588c3d158a183c0eb8a0303aa293c1d683a70d662ea45618aa90d5e00cc14d830921ee2aba13cc1d103aa074c52785270a522ad43598ac282ab029c0e880d902ba055c0e98c3d158a0d043ba81d71406075452780d5038e16c425c84c315722ad433e86810d662b1c5568ac306ca0a4c1858d72814f036406a81d703a2071c0e983a70b9a0fb40538ab3142209e419392ff061605542d884c509722d745aa867d0d021d5c5638b3122ee0dbc14983491ae5055606c83ed064e4bfc294830b04f207440e980a71566158c0eb8a1101aa071c0aa8ac70b161e7c2dd89030f421f841d7876307162c543f98b5100662ea458f43af81b20fb419392ff0a52071c0e881d3014e2acc2b1827902aa2b1c2c5879f1186240c0eb8a1101aa2d743af911482ab09e406c83ed064e4bfc29481d103a6029c5598563038e1bcc2dd87e10f420c2c0eb8a1102aa2d541d7867f187a2cc48bb829301421ab458a80db16ae1bd45a843af83a2029c0aa8b5504f203641f6832725fe14a40e98ab30ac6071c37985bb0fc21e8441e886b0616075c50885d30bae2f6c2928b150fe62d44018844907d212520aac27901b20fb419392ff0a5207440e980a71566158c0e386f30b761f843d0879f11860c2c0aa81d7142225bc2e983ad0bae0ec433e868916ba2f6c292869b162a184c5a88b1f0fe600c422482450f2640d441783ae8fe71f843d08b128de703640e880a70b122d5434482508c671d9c319463d83a20fdc2528b510c2236ea319c5d30b8a1442292c60f014e2f6c0e88b5d01b20fb419392ff03a62acc2b181d7142203542fd8c3d222a45dc46188bd0f8623bc45286ad0d5e193c3288b5716722d4c31e8aaa864f09e40e880a701b2))))) (q (q (q (ReplayFast.packedGroup 6 0x24040e981d714160a5c56a80a70de62bec14f89050cd22c1c2b584bf07220e540e88abf0c8a071c3ec87db11de21bc3a88595030e2c220acc1a10352444409a40cf83a6075c505829b159e0a4c56e829715aa075452c83ad076200c401a80d1019e2c143188247048a09b41488ca881b7074c0588afb0de60c8c0e881d30de602c40c580db157e075c505809d15ba027c5848689158e1dcc0ac81a903422bec1b181d514b2174c1d681c70312069441681910bce427463d41a58a520c2c41d418982b2074c05881d1157e075c50580db013a2b7437981a903162bec1b181d514b2257c05383ad038e0ec40188033006a2b3c5828189105a1ddc18585e7213a09643b18ac70e4e1a143159091048d05660c583a70b9a056206dc18b074e173406d81598e121c4206dc1d301622bec37981d1157e05640ea8a5903ae282c4ae80db006200cc56787931006069419e833b15aa077c573880903ca40e466841a583aa074c0588a590316075c50580db00662b3c01a8b05031220b4185877715f6074455f803106c6257c05385d3075a071c2eb83b1072e1fe412c81a50e4e18ac2248245048e183484841a583a602c457d81d1157e0d8c0ea8a590de60eb40e3839f158e4b542cb81b3187e04040d24259874e173438841898ba6210a06dc5d3075a036c19f81d303ae02c4505818903a22afc0ea8a59075a0e7c28d81010206069617b8aec81b7074c0eb80b11416062406e87bd213a1f0c57d81d1157e0d8c0ea8a590de61aec06d882d0a36040c08281a515da2c3c3b086e1158d036e0c581d301622bec0e88abf06c6257c05381c703220c141cb833d06762b54573866d01b61b3412c430583a602c457d895f0de6029c0e887790ee632044828ac70e4e197c12cc6d30bd506460ea81d301622964180830515da2b9c36b80da831706240e980b115f61bcc0e88abf02b20d8c0eb8a0b1202062c2d6856b0ace2cac586819104b22b1c39e832906be03743de8343213a43321afc1d503a629640eb8a0b12ba00d45828c97079e36521a1c1d301622bec48083410eea074455f836303aa29642e983ad038e1f0c1cb830b067f1c0c41643298162074c0e88abf03ae282c04f8b09013a2b743798259158e062c0c8818915f6029c322868118e21e04482425983a607440588abf03ae282c12c8b09065202743448adc865302c40e98259161224040c58567161a0744379856b165616b457d83410eea062455f836303aa29640eb8a0b038e30fc57686d7105a0c2c3cb83970f3a1fe406e81b3006200d40828b05161e0fdc408425983a602c4480818b0ace2c340e886f30ad62cac2d68afb06821dd40c48abf06c6075452c81d71416071c04f8c3f15da1b5c416830b0f2e1e7443680dd006200d4582881107d2125a0c8c7471201062e0e980b115f624041a087750312074455f836303aa29640eb8a0b0de6071c0c5870f158e061c584809f0b2a30fc1f78aed0dae20b20c3c7090b8a0e7c0e881d30de624040588afb0e1e2b1c3aa895f014e174c1d6818725fa1c1c36692a88317074c0588afb06821dd40e88abf06c6075452c86f3014e19142e983ad038e1d4447688f9213a1754180830b15da20b436b8ac70b2e31ea0c4c1d301622bec0e88abf06c6075452c81d714161bcc05386450ba6071c2dc85b5097e131425c8b2b120a2c24334866512022b5c0c3875111f21754183830106162b3c576882d0c5e47ca0c3c6f303a2074c38780d78cfa2b1a058c6f3014e19140eb81d1030e1e6c0a78a1912ea06240c580b107120ca41b0887d105a14a40c8890111c2229447988f511f21f6c3ce8259026e1fcc09a81850972017c06b42598de6061c0a781d103ae28643cd8189031602c41c480a70c8a0ca40c888e11202229447b8b7716ce23d445f8361166a0d7c5a4803100662c94951860f0c62208c48241918de6061c3cd814f0312062c05881d103a60d945638361166a0d7c5a481d714320cfc05386450cfe24142628191155619c45b480730ada0964461886708bd09660eb81d1143206ae2628540832313140388257103e224c3e188bd01be1a7401880330c1e4a8c592418b83ae07443798187029e286405381d30ef21dd44828b790cca199c5b4809100e631e20c4c1d703a21bcc0c3814f14320a4c14f8b35120a19fc0eb81d10de6061c0a78a19053e241405381d3052e2aac3348b6900e6199c480873d01aa079c66440b183a21bcc0c3814f067e1e6c0e381d3074e173405885af0a4614a42938b71105a2d9c47e90ff158e175469387090e224bda058c1d10de6061c0a7879b014e19140e980b106020c2c1828b49105a2d0436b8ac701b6240447092f7114a23dc476909d031216445b886db1a2906260eb81d10de6061c0a78a19038e1e7c2628761120a1aec38240db8ba60e9c2e6914f25aa1c42058c1d703a21bcc0c3814f14320cfc3cd80a70c8a174c0e381d30bae1e5c2ea8839072e207443288bf11f241bc3ef8b7716ce062c3a580db016217a4470856d031215a4595813716de199401883cf120a112c3078a0881631bcc0c3814f03a2075c50c833f014e19142d68699120a0644480875101aa19f433f80b116d506460eb81d10de6061c0a78a19067e1e6c053864503a6199c3328aab16d201c412c91411aa6118206dc1c7030e0cfc41c818b0f2e) (ReplayFast.packedGroup 6 0x74c0eb81d1140612fc2628ab70cca2b0206ac671049d00ce0e980b10de603540a8815b07da036c2af855d15ee04dc05386f30162036c06a815103a6157c579855d15ee075c503803315fa131414f80cf07da0c2c29486450262068409a8a6b0fb904de0e98af312a2075c503803515e2325c1e78d888263075c0e98a07098a0a7c2e985cd01ba1f0c46188230c2213c41e78af081b7075c0e980b10de603540a88a0700662bf42c680cf07da14a43bb80db014d037e3c980d7905e0aea019c1d703a602c437980d502a2281c2c680cf07da0c2c2948777014e19140e881c702be00cc56580d70b76222c3cf87a110ca23dc09b8ad3052e037c5798665026245dc56b870d0bd22b1c1b6867f15b104de0e983ad074e199c8bb86af21ce2b8206fc1d703a6281c2e985d7052e01d406f8461006200d41e28af10c62112a098c15f0c8a074c334866515ae1d448bb40d781621bcc06a815103a6075c50380cf07da0c2c3bb80a703a212fc25c8af315ea19a4569867d052e2b1c1b88131026d00ce05386f3016205440af81d703a6281c2c680cf07da0c2c294877703a2071c0ac84bf09722bcc57a866522ee00cc38680d6806705440e981d7140e071c1f6858d02be056425f8af30cca45dc3348ad700660a6c32281370ea2068c47987db0269057e0e985610abe45dc3328af282b300cc14d81590b761e8406e413783ae074c5038645038e16d425f8af30cd2199456b91770baa23e43a840d5819e1bcc05883ed0616029c2e981d703a2074c2e68a111566035458f803302be2b1c09b8131097e13145a98b5d0cd21994555873d068a01c466488c708fe13c45ab415f83a2035458f80cf01621bcc0538a5307da07440eb8a1100660a6c0e98ab30ac60c2c29487770c8a071c3f988c50b7616245aa815f0cfa2d720afc613104503560e881d714221bcc05381d301aa2f6c14b829315562cc43348b53097e19fc09b40d5816207440e98ab30ac6075c50880cf0de60fb41858777014e19140e380d5158e04c409b84bf098a12e45a98b5d16aa19a43328681155645dc59883450ea20dbc7f641378de602c40e881d3158e04c42c58ab30ac6033c1f685290eee029c32285d30b8a0eb40e383a70b9a0e7c0ea879f11ee22948bb871125aa22543e0810105ee14548834131874e1734384871125e9035605881d103a62acc2b181d71422033c37983ed061614a43bb80a70c8a071c06a81310c1e1a7c46b8b5c826307440e98ab303ae28442e981c70bae036c5ae867d14a619fc5aa883d0b762cc443587a10fc21fcc0508499162a00c41f4844916a1036e32281c70a4903560e886f301620fb406780a70c8a16c42c4858716aa2d6406a867d16ba07440e98ab303ae284418585290ba6175c31e8541118623145bb87f30e922d4206ac1d10b62191430780d50d3a1a7c5ae40d583a216245aa854303a62acc2b1897103ae28441f6830b0c8a0e9c2e688c3117a2ddc4778b51114a187c8bb87110cd61a243fb40cf81621bcc05386450ba60eb40eb81d1038e074c0ea80cf02a2158c0ab8a1114ce2d7c06a88430e0e1dfc5a8860f01b62d745ed85270ef2208c4618b770f3e0c042c588151049035605886f3019e05440e88157163e1bcc05880cf02ae07540e8815114ce075c508803305362d7c4b880a70c8a174c1d681d30e061c1c2fe80db0262037c033807100e62aac5a98671159a45dc36686d10d9e1aa406a9107024634b2098c1d103ae28441d685d30e0e036c30781d514ce00cc14d85cd0f7e1f0c3ed885b118622cc34e8b5716ba18b45a8852721e9036e26284c316ba18b45a840cf81621bcc05386450ba60eb40eb81d3030e1c1c06780db07da281c0988137098a130c57e862d15e104de0eb81d3140e2b2c019829b026e0372098c1d703a6281c565803305360c1c0e88ab3075a174c383860f0c8a071c1d381a1034e1a7c57e87791046282446188c50fbe2064098821f03b20b2416b8ae0826f075c0e98a07159600cc14d81d1156616341d685d30e0e183c0e385cd03aa1efc3e187a110b6230c34e8afd0c5a01745788c770a4e10942dd83c50aba13c457b40db875a174c05887070c1e036c35d86f3014e07440e9815d03122aa409b869f158104de0e881d503a61bcc058815d149e075c501803305360c1c4a1815f014e19140e38779098a208c45d88c3118a42743e1881901be087c3c790070f921ec409b8309158e1c6c46e41378fbe0c1c3cf81370abe157481281db00fd033e37980b1030e0eb42e987070c1e029c32280cf1086062c0eb81d1038e074c1f68a0712a22acc57e8af102b616343bc84c51046149c01a88c3106a1e7c212855f0aba41220c5c3ad0ba602c4383860f0de6029c32281d703a2071c0e981d502be05745018943149e2b0455a8779098a208c2938035118622fc41a84250006213c0c4888b0abe346a0c4c0b10de607440e9858b0b0e2b1c47e8abc830f07440e992ff02ba2b0a06dc5d3075a1c0a067c5d3075a074c067877f15fd033e05886f30ba60eb40e881d302ba1dfc56140b18de6174c1d681d703a602c457d8a0b01b60a6c14f8acf120a033c3bf882c819f029c05880db0de6074c57d81d714160a7c48280cf05362b3c1498add0726074455f81d514b20e7c2948187026a0404081887b15d9061e05880db136e)) (q (ReplayFast.packedGroup 6 0x79c1908eb91daa085c16281e10de7405441390108db70e1c133926906dd1b66011843308151b5e16291648da7143c277c02d081513b627785c709d91b4610b818a8d9f41640f0468584223ac432684e31d2519ae16f914a8c9b3b5c16286258a3618841e6884f1096201445092d703c51886326864903c6126435c451b877640648af92bf1142201435c865503c5126645088008423084475982c51d760f1424c876704ce19fc06d85f91d9a152425283290eae11445d58df108ae189431082151726146c5ca44999d660f1404885f901221a7475d82c50c3e19ac25284510652115c1e68499109608544508df3248237d2335ced11d9e1d143424347842e10543e24211878a17842ef825d1d763acc10883470ece099c33f80db0bf2338c2a482c50cd60c8419a82d50dfe1b9449982d904a644946784347868e3aca360d15f05be1abe3cc900b0d332e1c0ff43478122138c1a38e9d0c823a621a3c2c50776457c40281e304a6093c190901284af405480492c8842745ac12742119d660eec10887670cfe036c76f8549058a19ac1909013057620bc42683cd0c9a24ca108ceb3078a02442fc82c50d32114422b83cd257e1264423884f109608441098fef100a22840f186b904a61dd43258347049a33a412b8271112607fc16e88388d330b141dd86990d3b3b8c3208ede8d33123c2f085df2032457c2ee88a1100a417435b81e107ea3194377820f09e6103c371867d0c7d1a1635c88cd1192233c426889720ce20141e6913b0ca6078a048c25d08e6079c82a9099075e09ac048837502ee0ce434083510cf1036e1d780da8cff079c82a909904d61a0495c45e98dfe1b9206dc5e10bd2114a048c47303ce42641d7826b01b602441ba816f067119ae2f0824f03ce307232fc2531741099e13391ee8c7b09c4349463788e20eda316c557006518ae8fc90788c3f138c74a40db874a0d341a780918bc6114c22880db012117a62388d208b7714c420245b9894a41522dbc5bf0aad16d629f85b388ae114a2d8c0ff219e060c89745af88ae16b6207856684bb097413f824c8b2f0f348bf83f48b2b15d45d143ef839a0fba2b3c3bb192d06960e681a48a4b073c29242978c124a720e4c1c91659061e14b81868ac717dc94b4561877e49322a1c375244515061df924a8a4f109c8f4451b8776454224cc3bb20d106462fd8190831313240c44461877a000a212c46b25290fb600791b4872f0aac8d34395a3c640d2093c5ef024d0e4e13d91d2872312d4899438f877a1b02053c529014d090e0138ba68483090c1d58240871b0994961438ba3ce48721c4c5f123ad0e1e354907686df1aa48d84363850e22a21b0c6051a1d01160ea804486bf008c457434386f621ea0acc02b02b104c62fa8130867f0d64972433d8a6a4b8a19dc60d24250ca62ff92ac864717d49594309870a4a82183c60d21c50c1629c884286030c7c8c942c9877e497214dc4db233109662f98cb2843f0c7c62441e586f249820edc5f7206d071e20f83ca8367003402b80ef063605120d3c4cf01d1068e1e0860d0bd5064634f863683170b140f041898b92173c265915282bf13ec1f941598c160bc410641578aea1c4209bc3510e5a1c42098c01504da07c206dc4cf01d603a4007800d0126008c44f40d58bbe118c1f180cf89961142058d0930ead029e18586fa806707440e980a70c8a1bcc058803302ae05740988ac701aa033c2d685b10b122ae406d8ac506821d4447a88bf03a6075c0e88a030cfa150456040db83a2074c3798131158e02c4019815d02ae029c06a80cf0b122ae4341894504b21c9c2f5866d049d03561d385cd0e121c441c640cf83a2074c3798131158e033c058803302ae07540ae8a4f0a52075c5018777014e19140e38137070e0d84556815901aa2b143a888f70f3e131433f8ac081ab029c06787770de602c4019815702ba07440ea81d3149e14a409b838702622b1c1b08aad02b2036c410838b03ae280c32281c701aa2adc0c3815f1555061e03a825682b307440e98945074e17342b0855f158a2adc342866b0e2104de0e881d30de6033c058803302ae07540ae8a4f0a52075c5018777014e191409b88c502b22aac19e829701b616d42b0855f158a2adc33286991581036e47c864503a2071c0e985bb0ea2036c562415983a6075c0e88a03038e05642dd84bf098a2adc3348ac082b307440e98186826f033c37980b10066055c0e881d503a60574527830b03ae280c3bb80a7038e05645558137030f15842af8ac50ce22ada09bc6f303a60744058803302ba071c067877702ae075c50181d5149e0c2c0ac8aab0a52029c3228137158a057e33385251581056619e82970ba904de06786f3016200cc0ab81d103aa074c0ae8a4f061614a40eb8a030eee029c32281c706821d442ea88f7053e0a5c3cf8ac1155612fc3348ab68263033c37980b10066055c0e881d503a60574527830b0a52075c5018777014e19140e3871b0b160d940988ac50ac20d043a888f711f21e7c2ea84bf098a0a5c55b8ac10cd22aaa098c03306ca02c42c5871b019e1bcc0ab81d103aa074c0ae8a4f0616075c5018777014e071c098855f156e19943388ac115560a7c19e8d728263029c37980b10066055c0ae80db06ca162c38d80cf03a207540e98a4f0a521ddc0e38c1881b7) (q (ReplayFast.packedGroup 6 0xb0c3d0884322be0b7c3208f4895e703bc7748af1858a219a2e1cdd11a0e30f42e14aed9e023eb43d088cf148d2bae2a8907891c70b7c66e485f90be238a573cab915a91b3e10b80ef1e123cdc16186cf113d2b8680e81e095bb13ec8c14ad980ca282c2b3885915af115c8be8c6495ab200c41792c895a7105442c884f159f31948bf84f4959b0b7c565c2c310852b1e2a89079158b1784503c551140d2b0e0038188957f001c23884530aee024a55ec1e50ece0ce255dc00903352ade1f480e115662ada55cc3bd21452ade1f4800901c226dc256828d08e241e4064859f0aad2ace2ef8aaf895a086c14690790e6a1a4a556c6410f292aae3c98a72812341542568090952f42c42ef88f70ece123c34682710516431436d8c8f101d2a2e320900e94e7085c401880f14d7077c37a90c494cf07fc138814694c720bc40192ca94a7001c8af9061149f20c41078bbd0575024633f80909477497c19c489f842e227a416c5df001220b41438a19841a0c3c1044a11855e26e2505c3bd25c128263b3868c913f0b7c0fe40db8ece227c06d4a07828e0cdc97842438a120dba0cdd1c90bbe0a140cd824323ca40e2501d1ad019126e6104820d061e091a4dbd28f01c1232e033821085fb015c02a840f041e0bf23ffc7ff0cb51e8640287a081c30384041846d12012326171910c8107001c22984510932133c0759189074a05b40414839865619048064499800e12640c5c08f011a0d644644113912e195a070c1130316038424c86210c651dee16380fc8c430024226817301851266003845302da02320c5c1131d660b144658007120217cc23684530aa205b424c41138226062c7664113822603c20c5c3bd05a6001c75982c5120244042f9846d08a6166c4ba80f10312062c26e92cf08760edc85485490933024c34e877a831717cc76f9101000e06242f78edd08da114c2cd80090c420f543ac84eb0a6a155c09d852b06de016c770820f180e12640c54621800e4b3c5fa843b0c4242a441c4975800e4bcc454490180ce084476045cb8e8a2fea089c00901c2172c477890103aa044c09d80c30956119a480c009000e43ea2e5c0e1000e114c48085ca8eff1e4c3bf4971882e47624b7c41718c9257e16584e301fa251694483cc920b3f0c2f78fe49207085c10e8e14920315dc04648fd8eb61cfa47cd13d0cb523de2ef8767249e2eaa479c21d240923be23684730bf116c600382cb0b6123b622b8d3a91c30a3412648dd878a138c2fc841520aa123c20948d781860e040e048cb877a3b32464d0c101122322041d0c1010623262bb8452918f16f42e38512918b022c04785812181120624083b69187119c1db849b08a122fe8ba86b6917b41e422885990ae6155a45dc4a308cd22ce0458be5012522be00480070866016a454c1d303ae022a452c82f20212256320884491271ea4401422f845e081a43ec35324151c8e3a2872290f7078c32e87ff912e1ffa433c2df1085216e1dd909487670ecc632484385722c0c41482531fde339412647bf8bc2177c3df421185a608421aac3550125084630f82109077105c2b348398ef6024a41ac24f106a208c2418092906b093c411809309aa022a416c0090bbe4834143825d041a094431bc37305a9119e2338636904b46a40474823869e4302388c72f0e2119e633c809306a24a12388c3510e21208683c92d32365207e95e82ba8e731d9c39c481d8042082a40cc84f079520565f78b37020a2a12408c59f037d1fe63fc8b3f02062a2a404c31102891fe6084810714c51fde3ac84f08fe7050c54447f1870207123f7c2a501d51fb610787e185b2081a3efc1e10fb74524400464d8aea1b9a28dc18301250846108851b1d66193466f87ab850e0e52326c2c5005e177c326884f100a20c43d547c38d0219e2326c3cd08ae44aa28dc2111d663b4c7668e950a361f0c2f690551dba123c32647c385963b7c31083cd109e20143e147d9a02a401444781e10796185c35b47c597aa1ae23e1d0cf0f83094c8ff47bf8ece1b923d5c7ab03c11ef6402883125911eae1078de305711e8641892ca8f3f08c402d479d894a41e496e84508c5300ac2f085df05e21d9c1c3820b0dca1424314879b863a1c1a3cbc76701b51d8e8f684528a370b2c1dd90190bba457c28d88a1109a201476f86b707961d8c6dc47818a92114a3bfc80303c11d8e30b85ed1db91d662b8857908a50d8610b8622808b12841b0842f0d460ca40229085063e18fa108c2111da51d2e0f390990e930c845f0462385ce07f46bf88d88423187c10845b98bbe188a208c4e3199508462088eb3042216e2311c4310c460edc2ce868a8b733aec1e28ee11d9a338c25285b920f211442fc845725ba0ca41e6802d1be2211c75282151fde3772208ceb30422187c208472d8f5622b2342c49d08ce1142208cebb082217b43428ee50e5a0d1a326c4150827413c1e544118c9a3b8420884131dbd1d1e126827103f5165e1e590e907e513de2f1800f2075104e27b884d082513de1dd8803119a4b6474a4413879a0b143104411877640642ee92bf11424174426859708260f2c27b8411058a146c35c8ced19d215ac4b7472d85963a6a38dc215189a07ec37ac25322491a160f39099064209c48114597a0ba21342cb421184221a1437a8eb08e0b138c74b46f58bda) (ReplayFast.packedGroup 6 0x2e5c16c82e105be3e147988387022e13cc6098e0e8cf339d42fb8e6081232b4c596806300c2024459885f5077a19e42ee882f101e210c5898b9705be1cfa421c5f5082a0f1404189750c82211c7f88c65091e41e42288573091a135459b88431d5d2cde47e86211dc52cc65698b2d012219e4417880f00c2018c3678b311e962e5c07782df1e6102465698b2d00c2018c59b85f50be23f847b18edd01de23f455d8f431fca02447d34b378d9e2cd60048eb3052a3d2a596ca9716592cc67b78abb1d652cb65698b2d0bea17c47f08459077a2c1c7904b2d8d9e3e042f68f8308b20ef477b8b0789c64122569c6cf01060ef473085f50be23a1c7428ad30cf217743208e8b156623f471c8af580ca397a569c0830d9e39842f88e85152f118456948ef89c61f6239fcf4501de3d92367cb07077a2bb446e88ef077a0b1458387bd22be2bb43c98ad300c21b3c2f9873f01de3abc7b2864110872acc7b4473f960e2bb41de879300c223bc16287bd15a61b3c2f9884303b2020c7958f45152e1cfc57a8f34965711642b349059dd203bc77748ef858a2c1c1de8aed0f7a23bc46e884d0f962c1c1de879301060ef40368061120923be57688431e423ba42f680ef11de3bba583cb071086020c72a8aed01de391c72f8ab91c722aec7368b25842e36e458fc7fd10023fbc80490c5170e4042583c2c501063a1458385ed1d0e18947234b158cf229ca589cfa915763b7a588c5a903812c3e3c98aec95e7123c6aa489f913e085c40390151b712b5603182551ffd210e4218b0f01c62bcc162810103b2020c1de800915aa1ef43c9915f00c6018436785f301e21cfc14a869c95e707640418e7515e639b2587c2c51086020c1de8b0715da1e4c03180610f7a24168af89051ec617bc7ab490583b22c3c2f785f31fc21cfc3208904961f0024586c2951d812c1e74285ef1ce91b3e7ab8ec10d9e2aec7c64af38be605ca036c2cb00d9210e5838aed058a04041de87cb109a1e4c031806100da2bcc7578abb10852bce5798b0880db138c07f806d07992c2674a8abb1e012c1e583867915d92c1e0418b0501062bb472f8ab9010638e455d8af11cd92c1616281d91c8e3a143de85ed119e3a1c39f8a471d152c06138914295ff11a46904afd80c23aa247cc25511f11cfe2f0916d066e051c2a892ed06b61cfa57dc45920952be612a90ce95ef1f1c4134ad988b2440a0cac195069e47ea0d3c2af034d2afe2ef8009157d23f62fa85e10aa245b419b845304c223f23c6c6410f1a1c8a08bc009000e0e1c3df81170a121c1c1d5831d10af015442b805a82e7177c0048172852b086c14684ad05292b3e16f8ac7901e20bc5cb4ac588b2018c2b34ac3855a42c255fc287049a07a41044ab7a02e0aea54bc5df00122aec753825510a22c624dbc767050e2eda4bac45909e923be55c8083077a1e4c0318e491c5a0b1441c8ab31c992376031879290a30b64875466ba27e2bb22e1c1d90bf11266030856682e70a1c906824d041205b6154826e81c71b5c810889e81230b7c320885081070244880846d08a6166c2fb85ef11ba0254561848f0be625d41de85df0012001c0b6814b00ca4b843c38c0b10b21ee42798c65081e0f843ac83b70a6e03c424c808300b6032c07180ad015e42c40cf827102461a34187837f23c105b604885ef220211b42fb8ac30be625d41de88ef02da3d2c7b282c50f7a20b412e915f1ea219042e182e11ed22a5c7b3416d91de02448808ac308da114c2cd85f70be625d42a583b7000e17bc46e8095010610ec1f085370a6a14ac26e816d0126094c169817702e603bc2f085df0cd6094416287bd16321a2446787f90dc6301c7a348ef812217bc880846d0bee17cc4ba8f811fc23d8c562882d15ea3e9a46ec3e911de26da40fc4e3103d19e620a905d109a2b3a0b5c2df056d038680e8db881b713ec088409181223624416816b01c2098c126828d1f1a17c412e8685216209c493d8321157e3efc1de80071e1219e4411809307d20ef48078cf10c820b847e18fc101b62eaa33ccac715163f0a0b5c47320aa0ebc13581e721324b342cd8681157e4ae42ab40e181223efc0488d89105a3e347b883bd1e120b2c0b58f5701c240f455b40e181223d5c7b883e9049a093c146832101c22ae4452416b958e2bd2048c09102d616c4048816b0cf2098c126828d24f60c8455f85f1000e208c04988dd1dba3a5430f8415103f0b1c40f48dd88ae17c41de88dd00ca2b64824841509c63c8246eceef1ec60b1c69a84f48cf302440b58f4b156e3e0c33c8ef690a30ef4357c6af22bd19e603283bd09c60b1c50587952092233c324c6490d7105ae0b58ef70cd617b446e8f8082d70974004800704c649ec454824d231a05dc966832f02d60a3416a907908ae22cc11a848f03da0c5c02d840f10a119ae56380ef077a357477b8f311f0e3e0c41682c70c8219ac7b745b1800e19e2048c091000e16c433cc47320aa09ac0f390990d0219e2576c2c515a9210e7958af11ea1170e16288428b6307640488ab7077a170c7918f6509c6019455c90490f1e200c22b87c90b61170e0ec8ab715ce170a121c6fd04852b9e161862589c618922e1ceef058a2b9a048cac7012213b407785c31b8e3d14791882d0596219c7d445c383b20b4c2e1882d15da2bd607783bd15e6)))) (q (q (ReplayFast.packedGroup 6 0x106c20e841f079a1adc81280fd01fe15b4185813508be21943ee4aab958a056215bc2b7161e2aac5bc82b70c8a0f145aa860f0c8a00245a78b94957f0bc42878abf0da52aae55582b7161f0eec5bb8f2100ca17c45878ef695572de415b8645078a2d545b0800907761e746658aab19f12de615b8f1695f712c414685d10236032215bc2b70c8a0f145aa8afa960f00245bc4ac585e2143c36984a3205a2afe105902902450ade15b8ac5157e3e7215bc3c50c8a2bec5aa8afb09c60b1c4a283bb058e052c07885e10bbe39fc131927b107209341908fd904e20adc16c82e11fae143c83a4afb958a2e941dd879314c61f660048d5d0f3919261dd8b0689030eec57d406d80da17d43ec80831f9a12043ec80830c923c4a036c0830fb201b47bb4bbd85be2ffa433c2630e9249ea3ecc06d10ce2ef41e287d91e2d2ef603688670bea00245de8bc79b8e1e747ea4bbd8902192616f83bb09c60b1c5f48b050c922b1a5a4c41f0acd2c2613882d920692c16163914a905b3de45b08eb28903120403683c5105a12040368abf10cd2aee5188097167905c60b88b48948f35743d54867801235743ce8f78905b3dbc7ce87d98bea2d52240c0831f2a020c0368abf1eed11e623c848084232d841088e3880db0b14433806c82e7138c812406d877605cc312806c82e70b1443387d902e6291c036caed0f961ef442782c503b20f141dd8009000e2c2433584e3081e03f4095812d161e01b44168abb1c2a45bc7364a4787762c3c03087bd109e291c78b8f5b1faa39fc27181e704d60f3422b92cc948f0eec5d28b0e8fb305cc3de88cf058a07641e280831f9a17b416984ed1e263f2c33584e30fb21adc413861105762fe41908663049d240609680fc905b240471c462580ca2c3a0b9c17307762c3c1628ba50c4905ce41682c510ce291c55d8172948f020c7ca41738c8a07640418eb719b605ca416c3bb01061ef458788cf00ca01847e2882d05be2c641298f5922da3c4c5238fd0905b020c5828e5f1e9a34e44164b0583b20f1432285f90c1e020c5828f951b3a20b25d3c41f240923ce20f88f2974b00243ce8b97894a026c83c451b88ae146a5caccfd0f392dee2a883ae96f335c43ce4b779e2e2d8474a41b3836601625bac55108a529ae10b8a6a96e71bd40ef4b7180c638da5b7c25304e242ea5b5c80f03f92da61dd845900c241225b3cb8700bd2d8e1ad873a96c3177c0048b56955701945554b5f80ca159a508c3bb20910a46258829123ba2d7450880c496bb12c414891dd018a014420441678fce059a5adc40f193905c6004821b051a12c40b880c896b3213457647498e92093245dd0791176114a5abc4a7134e49225aac009094a1e7422885cd0bae074c0eb877109192d4e83c8b4308a12d466188494969f177c0048173094a0ec46bd8b3a96930024258821b0ba20a34064837725cd2d0e22691b923f20cea5a0c25517012cfe2ef80090eb24a7c2744b3785be210e3c98ac68b7b3d2c0778f30810716f42fb808310852cd61568dd696630cd412847c18bc23482041c7c1010616f42f98fd48b7b16f40418fb2965b03bc79b488b90ca222a3e0c5bd01062cc457682c50c8a1f040ec8083166a2a2c55c8b371da62cb47ce4b3984a60c844994b3581063f4a596c21703c2086c40083212301214619091b68f832cb42de80830bbe2cd40718b3910a21f0458c48518012214259ccfa10be63e2a3dec2c50f792cb659a80e303b22cb259bcabb19be05ca596c083165a3e7259ac5bd01063f4c598c5ef1f652cb632280831b6a05ca3a0c81121060c243a04173905a05ca589cb130bea17c47f04b139f0617b47c04b0d9ec603bc7a14a8b9eb603bc79d4a538396073407d4975814e362c09a48d7851a42622dec0830b7a17d47bc8a5311ae1054335c4e30cd516f62de897494a716f404189750bda3f4a4bac0831fa920d67e985ed1fa91b3e1de904c8b7b1b3c2f88975010616f427182c7106a251474084150796213c3e6883101fe0aec0a98460928b11644a29024906b16f416384e30d9e0ef493d8321201e0aec4178649904e21344478649079916f636785f112ea020c2de8f19082a2a2a2dec6cf12ea052c1e28abf04c60934138927b064217c4322808307d20ef40038eff106a294c67885bd0b92190417082a71e3e3c745d5828d09652b165738f7895172b147224975961a1b3c2f88a8b01060ef472e8f5d082a25d4423884f109a3fc47f788310bba19047b08abf1e9e2e5c1f982d905c213cc1c38f5e961b1b3c54585f101063d7493d84150642207c7764a8b8d9e2a2c1e286450106121c27685f1077a3f4c73f8f17082a116427182c707922fd4425884d03d622842ee92d717912a2e3678083077a3c5c131927b22da0c845458fd895a7190478f48d781063c5a367c6cf1087020c7bc46cf858a020c312c6251e2d19e642684f4822f0c8410d409191ae0312041c6cf010600240488679022e018c03088430bee2c347ab484381061b3c0488679022e01840318b34822f024408b884281b7068406d41178bee17c47de85f51f7e020c1de80030f261e5442c8641157e3f0c7c68ab3158e0b6417082df1f823cdc1c3811709e6304c70c48438d9e02447b885ef0be61b3c7c08f8301060ef400187930f2a2164407882f0c8205cc7c38f6f1566) (ReplayFast.packedGroup 6 0x6c20e4c773039130761e19096844b00841124b5d8c0a2d72022c5cf00891e7e010879e91cb181c87541918bda0642461c01311c91b662ff86d88da71824369438b99b20e2a3b1c4730ec522ee461854f117516ee29d85ba8deb085437a82bd06420944127827104a632940fc443188624512461c8bb0a96230a60cc3c3001926de14391da8ed326dc3b44c13895241e2601c69317f349b43464bf584fe0b525f9c6630d191da614390eb04121da45db4bf1a3422eda5f7c2710f412f962528dac97c7098c8ff47ed857a1fb40ef4be18c0a2d5a5edc217211d2f6625290da97ab005415b419b804e066a5e4d17f07912aae2f88aaa978f1804118881c978301948b146f5842a20a44138fef202a07e437a8c4c8ceb08e400881f2826f099412786770cea11bc09b4b5780522d5a5d4c69f0c692c2e82e8ad686ab001c1aa414f98722c2c0a78b6c972b41e4398868a96f3094c33d4b7384ca45b25aac2df18fd2c4e32083bb0d5d2aae3008aaa8e4719043914b0786e60ce240cc461103128562ce88438d3e44e22dec5750aad0cbe134832f049d0d561d7847304da0d54191441d855e03aa10fcb130b7a197c16f821f01e20eec0b88ac70f262e945bc841d1ef2285439f45bd962616f410f865f16e61d261708aca8e7f1d2412746398d3e18e22dec65f00da03c410f8b5505c20eec0b8873f083a16f44218eb28e7f0b8439f88431dbd2856129826b17420b8c7708bdd1d11197e3028b13142a197c523cb071f39197e00490eb050e0b6432f824c942b01b40788a15148e01b40788a1501e21eac5a78dc696f300245e34b7789c6301a53fca7f17812dce0048dcd0f3a3f5a5b0c3bb11b928566b88fa9142a3dba5aacf851b9a28547f34abf842e2a2a34cc69920352a2e545901b0642093c128825304e2077c82c8da4951720a44138fef202a2dcc6d248afa05622bc8af47dd825a043a20ec06d1679087e3048abf083a0404545860900da2d547bc82c30fba3e7416f889f05723f4c41390151b72083c10a821f1c3d2d56078806d1faa2cf60038b3c969f09948ff4b3f84d645523f9c101006204b43f94b3d942a09941d383ad22312bb60328ed295170024683879d1e2d29ae03180651c71207e2ba86728cd7094c047441d8c121074369840f232a207c252866b1e2d107620e8f3a903f1824078806d001629ac07786d3081e17ac3548a8b15da0cac59e806d103e341c50a8ef6967b207c7914aed80da3e1c6e88a151fd12a2e03685bd0e7e34fc50a4a6b81e201b47a28f311a3e28560038265246520e61cf85cd074e18b619c862c8b53182400480ef0b5120b6168826503e92016237854b08a51ffe1078db88fb31ffc0ef451b8f32201453540f18c0a2afc28d87d901e20eec0b88fd71f3a3b4c17088428fb32c4c07887d9058601b41dd800b212e20e228dc0f1029601b428d87dd9b6a1eaa078c605157e03c23edc2e30fb903c630280f08dbf0b7c1718faa83471f6c6dc40f196262a2c08080f10fb20b0c322806d0016002400383bb1b6a068c0b88f9d01c60b7c7e98ba10572094c12a882722da09341278e7f202a3f64145827f0642430c1978db90c8240ac45982d5041e3f5c21986ff0c75068e36f81a28a371834005800915da146c41646df801243ac14387ab142a1b7c36e82090d1a2ea42054b138c0a2afc78b482d801212942068009105a28523e9c06503421f4c3c74a1580121eac50a90ea82cf01940d081670f1d210e03288428fa71f4c088485f90be1bea587cf3d01de3d72112d1cb04492bee17b8bb70dba17aa315c9a7094e18ac94c4aed894a1e7420685eb117a17142e990c8958b0b845f441c7883e08640e39209240922be3cc8698843f10cc10f88ae907320e47ec4abf801212945d284090b5e114210fc21f0c75089690b9057044a42f410581f305420dec95b82d4955735dc11381f324fe07c2529d2b70091218e6b692311cd51f6632283c50fb2218c78b404da0620132431c645078a218c3eccb550fb1218e0368f791b6a05c49188ed31cfe138c5b442b7a462098c4544171856e05c2026c2df229601340fe483585c22b1a28dc51b155646522d4cabf02b2146c8ca85a9205920b608e90ea8fbb3cb416f8f548f7b103c857424b84a6092a3d0c2df200504d628780f0823712b4146919f018901b6041806d02363c4a036c06d0106046c09a82119e7203bc7ac41358236020c09a82110c4b3f2c2f68fcc84232b9c10845b19eee17c47e541358b6204d4041811b1eee17d47e645b18b6208422e1c827111e301a108c08302363ddc27182c7128a084473d45b1878a183c32285c28a37465455f80bf02b1046e08d806d1516046c004851b01de34fc3ce451b80da10760048d1f0f390ade0048afa8423001c131927b06420aec41787cb109a03fc28d83cc8237046c15b83bb1e462ddc2f0800b0bbe42443128ef683530b1c1dd80de82370adc20e814b0bbe00241e284e3058e16c458981d90f7a2bb433582d3109e233c3e5840f079a1adc529902501fa03fc2058b3f01e212ec2b6845f0eee14a4108811b10c62cf40d4883e8b630adc09a82c709c6052c2f085df00160eec3d090910b6220b403287830f8e409473047a1856e04d41e28b551f05107641a81351ef217d47ea4135858e138c03687a115da19ac42788cf0f96)) (q (ReplayFast.packedGroup 6 0x2fa41638827111e2a1408e8c2f1b861bc46038ae901ea2a32542c1d303aa2a1254dc5d3075a074c1d385cd073e07546b88d071536373417a82e109d60b441638a8597da2a1407a8ade953707540eb8bcb043e36244618c9b1a0e35c40e886d30a1e10ac0918dc305b23374406900917d111560eb81d50026015402b843d08a92a3e35490908b5300bc0e881d50b52143c0904a6983a2075455d8a8f14d2042454d4abb957630240828b449577041c0818b64955b0b1c6824a8789f63732530cc99025a3412516ca2d1aa63612521c4fb181528ce3788d82945b354c6c68419192511561d681d707620754107824514861152515c107021229823f5cbd31456027c59747e583ae0744258915c8cbf075c0e98cfe8b5b17140e881d30b9a05ec0bc83370aa5002e01585d30b8a07440ea83c10016329c09082f10a210ed61de8d9685fb006c6c48db5010f0e9c1d883b48037094c22b81d703a2175c2e683c524c6006c04382fd01de326c6ae8d3f043e16b46ce91d1082e2d7c67142fd84a6021c17e8d5d07620eb411e81d7074e0b343f28c891a261fac67a8a2d0cbe0b0c01a8a1a8fcb341c64d866f825a257a32fc1d303aa08546268a5114ea200c42692ee8b5b35c410f8a3285fb357468f81f7078a174c1d683a70bae075468382cd1936197c6ce812d0586110c20b8a86810f002400382fd1ab9006e6c083c3078a175c2e6926304a6115c2e281d103a60e9c1d8839f03aa006c0438aad006605ec12487e5003e33c460c800f04de19bc33485ad0d1a17ac3998d768fcb0c841dd81d703a22aec002800f01822ecc55e8bb3075a0e9c1d8839f19a234c46888cf9196206840c287e495773fec55d8cd11a6201943248cf895770f142e983ad03ae07441d385cd157a13c416b8bb100ca33dc16584e315752ec666590cf09c62ec2556c01b04a6115c04d8abd15592ec661483cc957b0eec0eb81d50ace1e0c2079015176201722d6c3ad076218142fd85ac955b0f142eb85cd24c635722d6c23f14a9021e1e285d70b9a498c6ae83c50bae173493183a70762006c6c083c32212003c13786690cde00841298b3b089a00cc190824921121794104820d041e0b640ef8c6b1001006e6c083c50bae17349318253074e0ec400d809b089a021c137866f0cd22af41dd8457155a346495a8803176a31340ef820f1b4a369c2d692929b4f330c5c08ce69b4b334c5c08cb49a330eec0eb81d123a23ffc6d382c319f92ab61d681d703a20e9c1d8839f19622e0466891d1018600940638d5117de3442043cd810036113404d83c50bae1734931825308ae021c5568c9b0786003401783bb1aba40046268d70957b0eec55e4aad84d62ab404d82531a3236946d3c3bb22c5369641d8d569a33026c1dd8253157b34646464aad9936026c55e85510ace026c1dd84171b4e2ab46d74abd813636941438abc9b4b20ec6b44abd874e175c1d8839f04a22af46384d81878a1fce2eb85cd20fa120a00dc1d103a605ec1e285d70b9a498c1dd82530036021c31987f3191a321464580651a333ffc1658c8696330b8458c47f388ae07440e9817b078600343199079094a1fca5e0c2c519a11fce2478bc1091e49cc3f947398d521ce23f9c5d30b9a0f1427883ad074e0b3c6b48d571a0600ac16284e30fe634625e0c3bb24e6355c69c8bc119b5006e83c803304920f142eb85cd24c6094c1d383b104de19bc33484ad0035100e10e82191aa1006e00d9079091e0eec22b8d81080617ec6d28dd71702339c8288cda9baf327c8288c949b4b330c8288cba9b0300cc0e881d302f636041e185eb1b4a36ee399868c9b4b17141cf87550d1936061d3839f0c06307419c401b878a006c60c4a1399c6284c5c08c9a9aef1b743aa4d7388ae159a6aac3c31ff52f960178be49aa74aec64f84171b45353629f832100650bf60eb81d505f9351e427884b109a20c445085dd1a830aec38986b89a7700b490a46758be219d2182c2c9060a10ac9718c9c90a70c6c4294d358a6e050a696c57909d5349e2f7863a8b2f10542cb4d1b8a6e048a404c5371011345629792e29a1f0abc0764cf38be243ca5fbc52b0af60eda54ec37d024a06fa0a2c0f501f22a745fb8317028933c600f811e99db17d40f84ce98bee07c22c1c5830ead311e17982f70c16082252ec4db188d296e12d823303e129665ee8b6a839b183411241cb839a072c52c8a5b0e1a297231bc30d0c6d0bb614782ec974f337410c90d5174d33960b8800c902b17fc2f547f98ff2205266cc5710b3a0eda664c21520c607825fac28b17e932ce305860d0a2d329e015811e994b0994131926325a2121a64ec01924f9325e7d08f8b08b239aa61dc7591875323e301868e990300b43ce45b78ae216dc2754c7f9f1a31ee2718f0098f3204c2ab4c77862e047a638c6930d22316e2fd90b09623030458880c4840b009c1024c49874a4302623c2b301d1311613181ec988714e43804c3f811a133c05a9188975317b45d4477d8bda1a7c33b867306b61df261ec36f23220e1c18985ef0e0d30ee2958820836310640d84c398ae214ac2cc83b6986b47e423490b920f130ce85683e30a564862618c46d07c50cfe19f8178940f281c5754bcf901e115c5e74c2d9d2201847214b3d8bea2cf2148c6050521308e1de87928a4b1de42924773877a) (q (ReplayFast.packedGroup 6 0x3214648800b1912074c3b883ad03a2175c2e6839f0912118464582f303420b7c5a58b1d0c2a2d12078c1d703a61dc40ea878900ba0f04034800b03a2175c2e683b1025e003407885f703b607c422b825304ca42c4244846113ea27fc6448c85193e320c6438c8b034206145608aa90c2a2ad24ffc1d703a61dc400581d513fe33346738ca91996333c10c812d030a29424ffc1d703a61dc40ec800b13f232b46618abb195e086409681a1211927e60eb81d51702033448c890d0072241a4fac1d703a6324465a8cd3239e03344848da481e3075c0e9877103aa1e2402e81c713ea27fc5068a2513f2359c03680f103e209946bc4a25992601b407881f104ca32824fcc21913f1283666b806d01e207c41328cea93ff363403680f103e209946ea49f98f1222c24fac1d703a61dc465b806d01e207c41328cc49163075c0e881d5019a243450689f1020629620e3c1d703aa017400583ad074e0ec41cf8c891a26348c6568ccd116208644fc412f83ae07543c4805d00d2002c1d683a707620e7c00c8605081249b40e38c891a26348c68b812f1999071e2e985cd003213c40eb81d30ee2075402e89f5038e32446ba8cfd196a334c20f80cd09c628fa0e3c1d703aa01744ff8c8519ce332c20881c693ff174c2e6801909e2075c0e9877103aa01744ff812f1986342c066812d09c627f24ffc1d703a61dc46418c8700c2192422b845924d63282097c1d7083e086409789f9819a28824fac1d703aa324c66b8d8d1ace32dc68080cd043204b44f848b180160eb41d383b1073e3224691841f1a2d1e261d681d707620754122823f0046004402b4461866e1544019406983ae0744034801d11610fce16f82c50fbd01a63f2806887d70f0400585d30b8a17bc617912d0a29053600583ad03ae07441cf81d505be0bcc53b8b1d143a041401a8b9b07ee28ba08ec2df0e7d036601c89f880d301a4522800b1a3901a60348d9d08c2053406c84170d52471c6c440d988c236740a6841903ae07448e8800b0ba617141d683b1048a04741f980d91ac2144c20c878907d646fc3fe8db91a151e260eb81d50f11036651680d919391e26512803514f90fce00585d30b8a00dc01c851303ae07440ea89ef00160eb41cf89ff02120bcc4fa414d80d21aa40a6800b0ba6171417d851314d10bee0eb81d123a2002c1d6839f05e505362e985d70892471c22140699b3a075c0e891d10016174c2e2851900d2203c417814d05f60b7c1718d7c85f7045c15e414d83ae07448e8800b1a52344c34c81d703a2474451b406983ae07448e8846120ba0bec54383f507e6123c0618009146e0ef41d681d703a2074c1d881d5142e295c01a803714de29f411e87930ee2026c034814d0f1232ba543ca3709f60b7c6be4a37801634a41708d1285f741740eb81d123a20eb41cf800b05f62a1c0eb81d5146e2a4401a83f2950f002c5438d1e88c3002c64481d103ae474464883ad073e0bcc16f87e5192a0a3412880c70642123c230800b191213cc27d838719452b7e0eb81d111612b2665580cd19951e8e3d18782957b435c0fe4abb83ae074c655877119f12a6e00290ac951b0ef47fa81fa9513075c0e9800f01192a161d683b103ea07b42f8824494ab34e4474cd03030a32ea473c0650c91100e47384031ae904766b4811d1921239e10a82191ac11fae0eb81d10fd522e62f9867a905b174c2eb83e9088622e2405c8e71051068e16181a28f1307440e9817a8b530ef44744461857a1e24414445588d6210217acd050586356a08ec4191ae9037e1d681d703a60e9c2eb85cd003217dc0ed8771105a1222051c0af101607ea005c11d077a174c1d681d703a2074c1d385cd07620e7c0ea84eb05a2341c163800b014634fc3b88cc100c61e4c0c28461105e2b9442c8be909c60b646c4812307ca13cc5dc40a39a0e0b1c08e83bd03a2074c077817902f60c8404d80de8017341c16383a7075a0b442e685d309d6047417a800b1ae207440ea80a3003e29540778121023e13cc16c84550b51295608e82f5001635c42e685d309d60e9c1d682d11a0e0b1c051801f1aba0fa40eb81d103aa20e469f86a9150a083c52a8055238e001c08f82d90b512a160eb81d11b721ff44018fef15722a12051cd5d1512326a005c0a3001620e2544c3ad03a60ec40ea81f7042a08f456447ff842a1dfa3c8c79120210bc684b8838801707440ea800b05e2329c041929085eb04741f485d30b8a07440ea851105ea048c16c87ff01de075c0e88d3f1a0e2fa441791d11572338a0e4c6bd03912a160fd8b0119c528c68c8883885eb174c2e283ad03a20e7c0ea851105ea048a502d17b05751ffe2e985c5075a07441cf81d50a220bd4015812085fb10ac3b7411d875a075c0e881d3074e0ec40ea8d9d1536047416c8ca7000e03bc10f8d3f1a0e362446182d119360b1c8e88ce30ffe32fc459877105fa197a3ffc1d703a603340c28a04823b00b408e85a99b12174c1d681d703a60e9c2e681d509ce341c1688be9058e138c4178ae514622a2442683cd079601cc2078035197e326c0078056823b341c0ea8a9b0b5200b40e8811d024213cc6e6860d0ba60eb43818be91052209c469901511b2370c21585ef071218ec3ff8d5c9073171441c411d953616a46e6802d0ba60eb40e983a70b9a075427582d10e06) (ReplayFast.packedGroup 6 0x123c54c8ddd19a6473c0b044f18c8e362400d87471af912166c490af0c8d110e0088cf287130e240a68d890776030c3c9882f08861fcc20b8ca318d23232221c0c303260bc60ad85ed07860bc21c4c0c31a7e056c0c985ed07860e24178c5fd05e10e262eb85d3088605346c483bb0f0e3fbc0018859075a075c0e887030fe60e2420b8c911946310417384fb071e09c43e9848f018e32121b4cd8902b6191c23984570c9232aa0c9c6471b120eec22b8003109e13d46e140c382b6026c06186331765030e061809b02b6191c6c4801b00ce0b3c454912306d1030e04d815b0c8e362400d806300ca064c16788a90186321483c882d1971030e6c4815b0326191c00d80c28907362432384570cde05320c9c15b148a2eca0adcd0513ea120c04d8193193236242e685d70c8e12140aa85d309e2115c0a681d103aa138c096895f154a29b40ad8d30890717346c485d70c8e121424183bb08ae075c0e981e70ee20c84324879119f127d62eb85cd0c8e12141678d888fe736246b986468327191c2e985c503ae07440e985d70b9a12143f98193000e022a061c4ad01851ace59981031505191e3238d8882c305343c787e702c1191e3238db516ea114c22880690a7e123c671814d07761acc4b6cb6702cd05860d081611a9a22c2475c411079922c60d08dc48c8f05340e881d30c8e36244588321006605e404d8251043e09c46ce8c23101e0a1c1728d70916336243b487e381360eec3c9882f05761cfe1638d068dd317142e685530065191e0a685c503ae07441d385cd073e0ce4019853f0ab21144128848f04e2191c69b8d9506561f8c66b91d121a6359a323c39f074e0ce42e285cd00661564128809b050e0eec1388451091e2914323814d19a6017c699464797de05322b7c2711519149620a87728a471a0433b44f983ae074c27c42cf801e0b3c54440c383ae07440618005115113e604682cf803622a20aac1d303ae1dc2078c5d3075a1c1c058840f0016075c0e983a70bae17341d8839f03aa0bcc16787710dd203c40aa8d23195a34a451b86f115de28e46c1807100e632245e28c111186498a0aac6e9059e181405883c10ba6075c2eb81d502aa13cc07a83fd0bee112c0088055001a083c0368d8d0c4636420aac6e905be075c0e982cf00160eb41cf82f303a20e9c2eb85cd076207544588b4712da283c5328ab10a4623ac27c873f04ca42c43ab8b4b02aa15bc29286470d5d23ae0e981d103ae25b43b88cc700c22cda458c1d50ba60eb4383800b073e0bcc37482df11d606844fa86f11162350a4fac8b11a9123ae54a8105183d1ba600583ad073e0bcc2e987070162075c0e881d51a2635d40788d7d05c61bc44758a95169a305408283f7183d03c600583ad073e0bcc30283c1212e27d407842cf80160eb41cf82f30ba61c1c30283c103a20e9c0ea82cf0dd2344c6a882c513f21fe2374c3ad076208fc1d382cf00160e7c17985d30e0e181405881d703a21ba46918d11042e0b1458d8a1b170a027c51b8b8b07ee03c2374c3ad00160e7c17985d30e0e18141e086e913f303d44fac00b0ba617143df85148dd30eb41d382cf00160e7c17985d30e0e18140e881d50ff203c437488b188c236d2374c2df0ba60eb438382c503a2358c6988d610de206845a640f18d521ba206cc00b19a6333467380e319a102c606c85ff0162102c00484050b8a07440e985cd116203c40198179094a1552458c0d90bfe02c420580050ba61734097c4eb05f903c619b83ad0ba603642ff80f10e0602c420580050db20c1c1d385cd07620b4409785e10e6e18ec11e8a85194a1da62298db4825f0eb42e983c10bfe1c0c20286d9060e17142e683b10bd6424c6ed823d094a18fc2aa867d0f8103c600583ad01620c1c1cf82f3070d02c61e080d90bfe17341d380f50bc202c42f78069025e03c44588321066e1da467148b18ece1cea3b4c7690be235723b4d011105e428c69f414d8016347a097c00b0ba6171428a40d987820364183860d01ea00bc00583ad073e04bc17b86e10ed20a1c5f9824c825f43b406c40f58016174c2e290970a2903c61dd8d8881b3002c0eb81d50f12017406c80f11912324464f8c8d113e321a078c00b01b21e2407a8d1f0f12100c00583ad073e0bcc0788b2100160eb41cf82f308060f042e983a70bae0ec40978d751aa20b8c6be841f0d5218246b385eb0be61c1c16790b1058a2e443088b9281e3075c0ea80f0825f075c0e882df029a2c7450e809f173103d6201806900160eb40eb839f03aa334c66682f305be03c65178a1d006a29da06cc78900d2002c1d681d703a6175c2e6839f0ee203c4002814501ea036422b848d091217dc23081f11766094c179812f11623334673821905be26048d548b1801607444fc8cad198632bc10c81a105be2c72097ccb513f2334a06cc1db01b204bc6b38cb519a635e420f81c780c22caa06cc1d703aa330c6c68ce71baa033422c8a3d01b2288a097c1c703ae075410c812f083e288453c812d159104be10c8cd7116232da07ac3b10bae00140a290b103ae075402e8c9f025e03d40ed8c92828b099467640f583ae074c3b88c8300d2321400283ad074e49ac65080f504a60b440f640f588b20eec030800b0ba607545b490070ace1ec403f8c8701ea051430a8a7a825f01a40eb81d500ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xec41cf8287206a26e42fb8b4f15f503662ff906480d31824371401b80d213cc00d80c197b2017c00181d303ae075446184f300160eb40e885d707620e7c0028009005e05ec0bc82f301b209140aa81930bee05140f890b10492181400583ad073e00bc179800503aa000c0eb88c3076203641228155032617dc06083f9246d03662f785ff08560306202844d07c5006e02f801b001216b200dc05f03aa000c0eb88c309e60eb41d383b1185e006c0a382d1050e03c41228c9d01b1006e00184f3185e07540eb88c300160eb41d8839f0dd20304306828711ca26e417b8c030dba006a060c05f09e6000c1df814d00160eb40e883b1073e0754179824502aa064c00c800d02ee29c40848a9280d3075400181d7118613cc1d681d10762269c01480c1185e01a48e882fb0dd2091412481550326089e2fb8c5282c336d400181d303ae21540a681d51b3a230c4d38b971936338c0b08cbf019a089c0968d06844f05340eb81d5120e30020b0c2d91b6a36744d38b9719c6075400181d71186326c0e98855029a0b8c16f8cbf1b9a35c40668609229a083c683812d120e1e8c01d415f8006074c0eb885502b7338c0308cbe81eb20bc6e440df91f6091a06dc12d1935017e2e283a70b9a0e7c316805f1a7d030e2f990ac80bf01a402f40b18026355202fc00303a6075c06d8855016205340e88ce30342017c06f80c311d2250a061c0db0006074c0eb88550186338c02f80f501bf05341de84fb05c61f4a02fc00303a6075c06d88550186017c0588dab077a058206dc00301be005c0348cdf00be36f405883b51a7a01943c387d125c221642e285d70966017c2e9800b0a32365c0a681d703a2075406d84fb02be0b9c50b8aa1081e35b401a8c990042015a06fcd3d0006030c05883b500be05340ad87871fe201a406f8161998e33bc686818502c1037e0af840f01be0534058800b00be174c2e28519075a07441d3839f03aa0b5c17b82f50ff1056e06180b1076a01a407ac0b11a7229540b08cda8163000c0ad8019002e0e7c005805f075a0bdc2e283a70b9a02c419c80330ab2094412792ed094a4672058c003003200140ea81d711860efc1d683b10c0a02c41f583d9048e03d48a6819302a9056e00183a7073e056c0198339044e10ac0584227874e0e7c0ad80330672075400181d71186002c02f83ad05ee0ec411390ef000617dc1df85d7076207c40a28249216218146dd85ea844f18140ea800303ae230c1d683b1048e0e9c1cf8033067201a4005805f05ee453407880d882b717142e682270aa905560aa815a844f20e42e2800b0ba6017c28a822684630efc202908b08a1089e00183bf0bae0ec430284a5080a10ac8ce845121620f445ca85ea82ab05540a641938806327c64682171921056e0a681d103aa459a0aac1550212041c8464155829a07440ea8a7d02062c8a07dc14d03a20754359814d03a2075451540c380d22eca035c5df0ece1efc100868c80bf01ac1d885d70006017c2f985ef21620efc00585d30b8a173441c8555175630f4252851280d70e9c2e6800300be17cc3ab839f00661ce419c405f80060efc51840378c12145200dc0030bee0efc83f40038006362400384f9197e17342e984e91a0e191c00d8457075a074c1d382c705a229fc32484e300d62b92001c0031b1207440e9817b02f20c843f14003871200dc02f80030bfe174c1d682f10e062ea202fc0fb02b6191c01b84730006269c0618d890776017c6618ce702c20614685405f81f6056c323803708e6000c4d380c31b120eec22b8b4902aa103c02f819303ae075446f405f81f63624323845701862d240ad803708e6000c4d383bb00be064e6418c85239a058202fc155081e36240a680fb00060eec0eb81d500ba0044107878923720c1c24784f30326017c58487d28327191c0ad8003134e362422b8ccb19a236e4401884d11d5055632380c31ae6362207dccf71b12191c22b80c30c9100de06186471b12115c01b864919ed00de6c4815b0b9a175c323848d0036000c4d380c308ae159c20783bb0f0e1f44803907b209222a4002814d01f62d240aa8d0b199617fc0d08409006e123c01a80ac82ab056c4d38d89029a04b401b81a1082100de207814d03ae07440ea810d13de13cc01b840b060e42342ff878881f7191c22b80c31b12175c2e6848d059e192464340038186191c6c4801b0776115c2eb85cd0006123403382cf1152055407d882d2092138c64340fb9a0632542418d568007053469f80c302b6191c6c4801b077611cc00182310bea064c0f881ef00220afc64a8d0311d204b43c787c901f5064e118815b0c8e11cc0018cbb1a7e030c6c48457041e0da464a8b491b460bc411381931b550da66c4864700360eec2e981d70bae075422180110882015c00e8cdb11d20582118c0031a7e030c1d683b11aae0da41c782f1046208fa1c7c389018634fc00183691b12191c22b81d703aa017464a8b4905e2368a1c4c0c31b1216bc32343699b12056c323847308ae075c0ea8dab06d2083c1188d690ace08548e28c9486d3362465d81930463191c6c4801b23fd064e0a68d6916c20b9c5b540039a7e030c6c483bb03ae07540c98003109e0da41c482f1090a103c02e823103ae07540a680c31b120eec0018859109e1214207805d041e1e1c7f784f1071e) (ReplayFast.packedGroup 6 0xd2e1a5844091ff096c92f80f091e30a8c1d5839d05a923ae2d08484865317bc00986d918962c5c194852b0af2168421a80f2902b0f0440a44a38a1a128c20345c3858e170c6d048e985722bdc480405f877e10f40098c4b00be442246fc603141123262ef845120f2363c2b9868b03ca1dac39a8556830306040bd834f245d1fbe22c9206817302e43f748c3875e41542cd8473002e11542f98189106e14cc40980f280930c341288049049d22ee02d8d8707c922c6306914c91530abc072489b84ca0514127824d03ea48b415185d68d4b1d9c5d592510d4a363a444c4b3028d2156259824c876710641d98bb4907310645da80cd112600fa416c46b1e6d20868b68b6f028d202643b88fe8b5b450c2d680c882ff05ec2d5817e8ff30b8451947f38cda1cea3f5c02d08111f9682e884d179231923f1c55124691e7620a879c8f570b147bb479f8c8238923cec41f1c391e26378821d173d1da635b888f11311d861438bf111c91d4e24e8450822b103496d81148e7f0a94943410b82161e3a0e0c38503811ce60e281c3003e03bc60c46fb86962c1a2c5c31b04790dae2c5836b0d7e1d8461b86fa8e0f008c58b842d1a9d1c0e31b86ea87070e0c3aa40e185c20382376c5ef05fa40cc6848005063a309461746e9885a427c009850d09090dce30290c6859f0dcc16746dd86a203c206ed115226e037236dc31d01e11ace1a6866f866a03c232fc33906ea4262323c4390edd18e63d688268c6f0d6c907462d8b0e1c2a18fc31f0a7a42122d5c377038907062d581c08c4f0a2488d46218af2176626880f2806f135401b40dd898a03722ebc34b06ea03c20afc28704a2181c472837302bd0dee00c802f0c1a08248a68c9d19d20dec00145d3a33a17cc96f812f08a9132e57581470aa248fa224c3f9099611222e6c0050b8b11442dcc12f08a516be23681608b5b133c687456780c62bf22b1c8c91b9115862fd85ed0c71156629c84cb01e5150e0da811e8a833bc410c8ef88a4f085c6fc4519953a070a14fcf7109c63bda06ec29f01b901261bd804889f30614458400b824204a429b800a845b2cf460c4229845208b40784435899210d41f1415b8bde0f8c23b815a89eb14ac28844f18d0a152407940038006294a259c00317e912160018c328907000c5fb4479800630ea233c003104111860018c388883000c31b443180063202208c0031869100e001843087d7000c45d43b7800611e21dac00315550ec600187aa875b000c5a143a780062d4a1cfc00308cd0e5600185b8871f000c36d438d80061e721c4c00325b90da600192708627000c1c6427d800609f217dc00324410bd600191f885e7000c2b142f1800649ba16ac00323c10b3e00191de859b000c2b041d7800648e20eac0030a85074e001854083a3000c92b41ad8006149a0c9c00307290586001925282bf000c8c24049800601220adc003185505560019144829b000c85c412f800642d208ac0032195041e001888881f7000c2ec40f380060eda078c00305a901a600185710bbe0edc66c859b0dda01a420283130c4e1c1a06dc0030136114483c83cf18721012045c0030136022c06c409b88c6114204cc0030052101c045cc3920f1021e001846b106e00143ce405f978e1e7c08a8808806f0214155403381d2226c8d2400b86220522001c00303a6075c00588551b69006e01b8408801736d40a6801b00160ef43c9882f101e022c22b805f0006075c0e881d301320c840198179000e020c310824f04a6021c5098b55239635c204cc003011611ac00d845700be118400583bd0f2622dc41780031b8e3744320874520220aec32e8d5d057e094c0aa88f0803736d402f81d103a6006c29f817b000e32fc04584570016000c0eb81d508d636746e388c3035a326c06d8ce3019a241c3c38b8116821e941298d5d0076083c674408b8116026400d408b8016308c417808a813314fc3b4408b877a1cfc005814d05762ef419091b71ae1002e0e881d300be026c0bd800b0cbe00242298adf1979002e083805f03a2074c04d817b000e075c005808b02b5002e0af81d103a6017c04d817d049202640788003001617141d685d707620e7c2598cbd08fe098c85880fb16760bca04cc0f100be07440e9809b02f60024003817d0642000c00585c5075a075c1d385d70b9a0e7c0838a810116215423f825301e612cc19b826304921d4c16680fb05b20bdc62382bd238e083c41386dd202a2ab40ee8bcd0132334207dc1d1075a0e9c166800b0b8a174c0788513029a07543fc8bc1013203ec3f5410783a2074c02f809b02f6002456f40f18fca017c0e881d3013605ec00380030ba61734097805f03a2074c04d817b075a0e9c0838ba5197a098c166817d0492181407881d50006075c46180090762091c4dc819314ea297c4f880971781041e04d805f03a2074c0bd800703ae022c08341558bee000a083cba5197903ce02f83371b8103c60ea800303ae230c0a680f1025a298400181d703a621544d38c7c81e3075400181d71186074c64c8855134e320c0308c8481b7053406d8d068037058400d8d9c818320bc5f4401b89e6053400d8105020e0304078800b075a07440e9839f05e62ac40a683ad03a20e9c0ea8d0505a203cc3fc40c189e60302078c00318ce183401781d503ae230c1df800b075a)) (q (ReplayFast.packedGroup 6 0x6e2e785c10036284a54ac3150bad02160428d5e8ce30d6c33892ec82930c5c0a4497f991e0792100c30f0401225626a80e68f47440424f845c8a2714b428940c78bda36c201bc633251e12b410d828d235a093401b80c68f3b38747bb85f71f6216c43ce83bb0bea3f342f88895064225fc7ca82190ff23f3c7e28a951d9a1e8c73d801504ba098c342824d01d609c40478bcf03f52a567e68633251e12b429f86a50f1a3f4244ace1d1eee17dc7d885b10f3a0eec2fa8fcd0be22a544bf8fc51d9a3e543fc8fcf251e12b422b86a5079222547e84a959eee17dc7d885f51f9a16c43d1927b1cf525fe7bb85f71f6217d47e685b107163b343d18be31cf51e8e3ce81c68de71bcc54142298452414a3acc41f243d1b9690090b08cc709349018663055a2b0c342826e8daf3cc47a581671d65155632285f90ece17bc32286a511ee17242e084510c8a1f042f08555066e1cec5d1916c8da317bc47b85cf14f11a665ba855115fd160e3b383871a2a1b92281d2d308a611bc079445d80da410451e910105ef1d6429981dd895603ca0a1c2e10d31020e0d08065025a0bda036c06d152a17dc0418f7700120e340368a950bee3de209ac4a901e501063d1804080db01b40fb858280db160c0368b1f00da1b442c1406d8b0601b416f8acb026901b60368135952a17bc790406d82860b1454a85ef0bee01b404185df00120b4c36b81350816427c20783d107aa09047118215034636e45c68b8903ba25fc5c782e11006137c27087a50a06237401f8879097e219422e4135952a17bc0a1814b0dae04d454ec7491fc51b5e54a85ef01063f2a0a1ca950bde2c3454a85ef0bee020c52b86d710521f4416f8101152a177c0048a9d0256043c279840b213e10a40a14a9d80122a542f7838d05be0b143ef820f042a0d7c7104a4788d21e022c1ca5f148d0d761ae8582911716244458390953313342284a478106291c7ca4a91842e2a4254ac06d010600247d8838d1f652a4e1618ab71b712a468008db883bb20a43fe82bb07520772546c00907192a2641185c901d522be17088ae950f085c542d01f18410e8683c83a1235a40e2541c2c514f523663788bd111b11b8630484050dc2437a2bbc711088d0df61ea8c430d9a17aa08cc37d023108f62bb91ea830f194c0c342018546080411e4a81821e31b40ff4a7f8e8a1f1253ed09f085a29f4475840894fb062462c4a7b843a078245dc013117516b601285ac8617147c18540698bc201a253cc3bf18791a9630186a4841b181c10642d1861a0b4247fc26111fd02ce00a80b28133129c04c4a778052339253ac5e517291f6e08087da871f09741c7435786ae2f9a4d3c3bd203110d621a89a6859b004c166415fa41a057a278c54d09e10a4601382908a830c542a04131878604c23ebc5e30fad128e01684a2913717d444d41cd80220732116c313045910d62f7843494e317cc8174a6f8c0a34aa52dc5fb175128f600b8c30906f004452d422580220892397c02716b90b3e18782ce8e2312c451e435186a21cba310c5330c4110be2ba871085db181c1764395885e0e5213dc27b230d136626c8051083919ee1898b3d00190d5e00c85f7106e0d5c33d403d877604b401e4a69a1ae07ea4dcc5ff13712996509846094c313640734a5f8c0e0024472828723fe082450c82cf04a100e67f787d1021e00e40fe4a59848e0904187903492eb181427744e7a16e139c23048818a0a03ca273c52b2562139c23183e290eb0b7c17089748c5b220443a430b8aba18b2053c30b014d28c679a8fab09f63e522cfc2e11e8d0dde2cf837702ea070a4fdc01d019127ce2a690788a830aa485545278a4e28c42a049ef8ae6166407948c1918227ec4f780a913e5295e7bb8fcb1e26227c7ca4133943a386c10b8e10814f029c2948d8b02651f163e282ba94ab0b1412a8932859b10ec1f2853700ad074e0b0846308d20b340e9907885df12cc12842eb85de0bac0784a53858a1f148084a5188d617cc22a8a498a660f9a367c05d062e361a1aac3bb082a1b3c58585dc82630054098835521fa4a0a0eac5f503ce075484c4a45883242cc4fc4a3f851a093401b80c4947b00a46d64a258b82289251cc02f0c1a0822026c0190bee0132376c5ff085617bc31a86fd0a6a1bb20d8c3bd036128de127873d0afe2e8a519c6330e6e086a4dcc42b137118a631491909463085410e8f02945f3ba42718f36892b21ac24a4a2d98a22a9c01a8a4894570ab433390b0944b12a49284a23856208fa50ece0d1ee608647b545279c06149c6fb40e39f3a3f4c0718f3a942f0b1477b472f8e5e49da26dc4db0566316a0aac1550a9a451a1dac0190769284e2e085cf0a25233e1658c07042e45c44674a0fa04a1ae4506c7cd119d056e00b815a9413118c07949ff882a47624fcc3bd0bb9026e24d809a811b0234975808e93eb006417e49f1893e11424dcc5ef0816102421a89a78bde23aa01ec7a30079189e3138c0d069e06724afc20f19391f5e041800c86ff009445140b9899e02e217bc7870fa20432147c7d711b508361478bb706fe083215bc82b05750a96305822305d6081a059c263056e09342f1806d001a45b413388c501660a9445980eb0b924302136c5f520aa11cc1369283095a111c33b42d185ee0e6416844f980c213e2220c5cf2141) (ReplayFast.packedGroup 6 0xcfe19f92508107129404190788217181404581ad0b462892041d12b0082129430285730216153c041809b011606b40799251080a141419fc3830eaa1a3c1ce8d8e810744ac1d68f8d00823f0c085853f01062a341ca819f07fa0c8419f824e87fb0b7c15e882b20ce1c8a1cac4a50712008c70c83ad1f1a153c0808a8d0c0a2f84118832105be0af441487d11fde044466e84f31f7a100c2024231849e094414581c5067d042e252912b0712008c2b983ad0a7e0404020860517c222f44088557080a17042ce9121144a022c1ca86311eae3b042468fc31f1a38640d0919b21c23dc410a8969164e2ca438781668107129422884a51f7e026c302808b24a2020c2048bd90b4606b2041cfbf08d2022c7f084a501361814928802f004641e47d48e250b3a08640d680f3080a13cc28286231fcd0106252860517c22bac1c6802f005a008c83c8451102214fc2a6854914ea03cc2dd80410106036c1188f651dbe3c8c71281a1025a24b40854231a0aa11ac44a81971cea3c2470c8f571d8203340c2890909f1036e4168f44810712941c6845108ae00b45758be10c3e0eec02084a5071a41e429f802315d62f840418df11c16389470084f920aa37aa041c38d00460eec0208605094a41e42a4854d005a114453a80f30b76115c5758be11022036c017810b20aa0dcc44a8231010630743308baa84633c847778e95083e2d7a041c12d0d96020c3c48ee08107138c041410b8bf23d9476f8fe71e463ea403281a105ce04b4085408394da2a7c04f89fc80831814252838d20f215242a6802d08a229d407985bb08ae2bac5f08811004600bc32283fd0bf2020c2798405081e100c0d6823100823cac7528b5f1e6d010646080411d823aec6f887898f123b72460cf511c163d8c7ab878985ce2e9a020c1a100ca2d7c70c8f8d1f7a04b410c892d008108c67b38ee116be3f02041c4a5071a114483c85490a9a00b453a80f30c8a17e41fe86050b762bac5f08811004608c47138f671dc2020c7a345f98c0a1a943b385050dfa4292118c4a5071a114422b802d15d62f8411885f90c3f0f147958ea500ca28bc50845f984620ff4252838d20f215242a6802d08a229d4079845701b6008c57588ef0c0a2f847958ea51e6e381c045910125820f442fb8f43032e39542028f310de22d040c2852f12c5020e0d085f9010508c61fe8605094a0e3483c85490a9a00b42288a7501e616ec22b8aeb17c22044118802307761b2c17387890fba187c5ad87ce8f1337c43e98e0a8d9700bc6a288e71ea1187e096860505ce1f7454087cf04e2401434783cd0aee230430f423187fa1814252838d20f215242a6802d08a229d407985bb15d62f844088023005e08c40458f8d05ce3d5c7608e1903421f4c2fcc12d125908c61c6802f00460f0c30284a520f2191401684510a9a29d492887310bd615243ae86bb03ca17e42fb824101e608c4297825105f209c43658f6f1f4e385417187888d970b9c3658c408bf319142fc848c84630f0c30284a5071a41e4322802d08a2153453a92510e6217ac35d81e500461014118909b0bf349ec2fc43fd894a41e42a684510c0a2a0c1fe8405035a3c221fec4a5071a41e42a4854d005a114453a80f301b6008c01784f307fa141454a808b1e111b2e6bf86ca952b2a541f28f08952b149c7748f211e02188c7924a838c8a12941c690790a921534016845114ea03cc0178aeb0c0a2f841e18a83152a101427985051e4a3bbc77483bb1e023a5417387d2952b07641e286050806494439885f90bd52a0e252838d08a200b483c854d14ea19141e28549091a008c0598ef694eb18142e784d309a22eac28a840491eb085450e47f78432186a2ecc7eb21a214342ec40db8c0a12947fc80db0fed23be002838c86e712942f6918b10861a7c45888ef070629d41b948ef894a210c45885ed078641e4228908108061b3452d48b1894a167483c408b894a10ac2f7808b1536313a045c4a50115219637f823b03210886110822301e10a46148842b0e21204e2358a5125be0f9c40984ea8eef14dc09247758ef21dd43bb8c6e90a314ac68d481da15a34b41f146db85521b6a0ddd28f0c6612b42b99161019206ec2ab47fb858e285a3efc04b072d1d960328e308ea3177c346868f0b4e1d522f1c7650c3915ae13f8a948837319430d848f17050d0607884b3230d09e674385f3068217b474285e3058a106c3ef82171cce083c2ef821d04f2379220dc5e306820b1474385ed1d0a17cc20d8e67042e078422fc7fd10023fbc8049011170e07ea20dc2d90682178c74385ed1d0a17cc20d82c50bbe2a0c0f08de5041e207220dc8012012214480843418bc63a1c2f68e85058a0d04610882711de391a1a0c2d9155a3a1c2f68e850bc60d0410b85df041e0874736820b116200846f34341956e3a1c2f68e850bc62ad420d82c503c2200480490111142200c42683bb079a1adc35c83410ff61c4c2b5875111ea219422f4ab789c6391a55ac2c503c2200c42691d91c8d2ab674385ed1d0a2ab44ff8e46956313cc60d4aad96b2178e2f185df0bc23a1c8488e60955701b42f1801122112aa60368d58954f085c1738ae0954b0b0c9638ffe8e37200c407871a92df0f248bf896e8dbb003c60c43c7a0ba213456b83c686eb0dd436e4aa189aa27ba064c0250191))) (q (q (ReplayFast.packedGroup 6 0x33c2f9810d07c610ac0438fd3162e387c6db8db3084e118403a80a707761bdc3788fd70a1e142c79d80f30ab63c5c69a812d126e24d449e84b51115030e06785f3021a0f8c213846108560fec03a8b17010e029c32283b903ae0c140fc80f30ab615f478b8e7f1c3e3f4c11886f11fae143c5478f3b1a6a0d5c09682ab1256030c49a4231877627844e889cb12c6162425a845b030a21fc43041f9819e19141dd83bd0b0a142c2d18fd71cfe387c7e986f113c227444e5855f096a18f422d89a310c234944358925019a125a0ebc0cf0be604341f1842b081e2c5c04384dd077239fc7bc8e1f1e2e3f4c10e82cb1b721ff440187a50f9600fc902902502223cec88d8f5a821b01d400283d71b5a033a03ac5f3019e0fdc1ef810d0b9201d2099c12d120d01d605384ea80e301d40388073132901d64aa80751291044673f8e1f019a3b4a086c5f3019e0fdc1ef84dd03b6096442085a1091e2c5c04380a708c203cc241857d1cfe3de470f8f17059604345bc90ce821b001c00087fd10061ee43e58901204a3cec7ad817b0512067c76980cd0159021e043809b08c24b7a067c0a707760ef47d88fc50be611ac088810d1eb24b7c2a580f309d6033a088c599021f1684227410d82960ef47e283bb1f62074c4618f13032a39ec0c282d30f562532085c9b3122e01cc4a840cf819e0f7a06dc10f051e1b22061c073120d029e1de852d0a56036c2f983df08d63f1406d852b0a5a17cc1ef846b0186004c00382590a6214bc2df85c70a0e141478b8e1f1fae3cec0968939127e042c08685530de21ab47e980a7128104360cf893d03023d6c0cb81511255042e297853101b614b429580c30be60f7c2358f170a0e3cec0098e1f025a24fc1f28f790a0a3f5c279810d0f9e40543788db91fa6083c2ff863a81b70eec04b803d1f65029e3958814812f0eec1de8fb081174a642b99128808b00b425384a308c6101c28380f2808304cc50e88f5043a3e3a01ec4a520f2020c1e284a50c0a11442b9803d1ff213a201ec03d01b61294228857308ae0e3421883a701060f141dd80410c0a2f8402285c10b3216742a7848d080a1a4c052840f04e2022c1e4884f012e3a949708f2a812f0f244238fef109a008c1dd809716be1a742ee40979ea2382c10a82df03f1022e7598b5f1e95011602080db094a114401e857308ae0e340118431074e020c1dd86050aae100c20280451f5a3ea479a8d451c2a190404b8e6d07d614140458fab0d2a02947b78c690e8a1e1441340a58be22f5204bcb4117023dbc12985f103ad011630284a5007a114420184050082036c8cd860f0ae60e34011843101062f8404b8f491d4a381c7a280a505c2167c282839f01e62a843a28e5509a6011451680cd2242138c50086d5014e292a052c4310082020c7a480db16263d1204bc4a5007a114420180410ae6020c2ab80db07762f8404b869d0d81025e08587d50c0a129420284f301060eec16f81110f2618142528405071a008c2288431078a2f8405280970462123444a85cf09a628d4370851484630e340118431094a0e9c5f0868507d6097428280eb05f228d2085c4a508a210c45468be1105e0b7c15e8321046100f606d84a508a215cc22b838d004610c41d3808307760104546860517c2042c01e8e231f4e0b9441783730aae3b7422b82df057a0c84127825104a61fc45c0817901123a121b9c59d14490b960418be11dba1294302845108ae0eec42683c9081e10142cc82e500821294302808b09a60cfa172c505073e2f74742403d8c0a129404183a708620e34011845108ae042c06d83bb008200f47148e251c2a19041b9903105c90dce138868f09a62b0c126403d8106181425283a708620e34011845108ae042c06d8573078a107c912884710923fbc448906708de35145af8f5106e61a3c890875d075a00f473643ad97c210c42a787f1094a0e9c7d480411f5a1904228853f151a1c9419081790112093a1b9c4d31b1e0974246410b9e6a381c7a1841f244a211c7f7889108dd036e252845108ae0e340118431074e020c1e2860517c241541b9846502160e5406d8505080a103c1d68f351d4a381c72a8f430432033490d9224875b1814252845101060f141c6802306e61194085839501b61414202840f20aa115c5f083ad089637c424c8dea8897020c252845108ae0e341d38605244a211c7f78891089600f46a2846fa2d22e743fb444b91c639b201ed225108e1e9403080cd0eb200f410c8f00875b388c7428edd00c2033401e8f208307060c03d410b8b7e1664225840481b7129422883c30116198484080410d55022e02084a50c0a1a3c89088b10705020e25284510106129430283ad01b6101486884d11e6e41e404581ad0b3a494206dc3ad0106010447784a50c0a2f842188f491d4a3cdc06d809b011644040858f4324a239545f28dad0b46121479a80230bee41e444a8e070482193406682190e8a28a21d6c083094a1814322846f01b6434428385d8810712943028be1010641541b9912b08d63b0473a8fbd075a0cec5ec84051f1a008c2078e19019a086416f8abc875b020c89584a508ca0eb41fec9ef20f10eb65f08083225611ac76084a520aa39d41b98fbd0a5a14145f28dad1f823e3401182e71c3233740668219101e1ea401d812d1e110e56237846501e5) (ReplayFast.packedGroup 6 0x3f141dd8fb3026610b40488fd71fa601d47ea806b1fb24a343a286f113d21b9c2bd86eb0afe0e941d180de826702447eb8fd307763ecc03a8fd500d63f6494687450de227a4373857b0dd60f941d1828e820f3cec78b8853026502461de8fc50a0a142c287860900ea3f540358fd90e8a1e6c0838091005e10040118029048a3b4c1d282a3055e1bac4d289270142274a048c07500d60ef47e286090a1e142c282879b020e0eec7d98a6f01220a9c6c98a2281230ef47e283bb1f6629bc11885050f3601d47ea806b1fb21d1404889e513d215fc37589cb06b6194c4cd4091877a3f141dd8fb314de08c403a806b0c12143c28585050f36041c7ea8fd90e8a3cec7e98db71b661bdc0e2829107ee10b48438e1f048e137404842478ab60a5c2bf86eb11f6091a14bc3bb13ce276c4e989ab12821a5c2a0812d133a13943298871139a20fc1c4858913c50a461de8fc507763ecc53780751faa01ac7ec87451fa6083c6d682f31ef2078440088a10d72137414789e70c22270a147c57f0dd64b3c123c3a5048d07161de8fc5046201d47ea806b1fb21d1435881c5051e18444f3857b13ad0a3e4e1857b137507161de8fc50a1e3cec28583bb1f6610b48438e1f0123024449c84831281041e7ea8fd90e8a3cec7e983bb1f660ef47e2839b07560e8c187831b0dd626c44a089e9020625e40e280291af6279c30889c3085a387c048c12d1e2d01ae03a83bb077203b40488fb3051e00bc1488a6f054e0c9c083850f0d521d9c8c888df00d60d0c18e8296820f024403a80ed051e0a441dd8fb3005e29bc1538f17064e083c279860d06c20bcc7bc8db9100222843fe8891059608347e98fd51fae4a343788d990c32041c4d443619fa649445d584090eba3f5c20786c50de2178a193c0ed051e00bc30691f6854f42c415382b11471041e328810713350b961dd8fb3002e004c088429181da0a3c04883bb1f6600bc1da8f791e2e0b2c4dc8017189e017c250829101ce0b4c0888912851f0eec0488fb301da3e741728fd7064e0ca470f82e1051e1bd47bc428f81220eec7d980ed064e10ac2f7828f00ea27d40ed857917aa1222193c09105ca3f5c0768605051e3e741dd8fb300ea13cc7e9928d064e006417985f724a2168c242840f085a0d5e3fc8e1e864f3f4c37886051f3a0eec7d983b91ef20d8410b8f3b131a00b412080130dd201b400642e581da02441dd8fb30772143c3549191238e17dc071c0e31ef10a3e04880751faa03b414786a907763ecc1dc91910e2a12842fb8554851f173c2e083bb01223ecc0768515005a29ba144c28913ca270430a898c85130a244c1861113150a2630b8613137d026e49286ad124d02664bb86ad12f1024601e80ec808b026c0149129094e2d5c94c862b013216642a891010bbe011463180908463142c44040ed80ea0eec1de8fc51f9a3ec41188017003239ec7898f7704aa2be416588030fd20c9c144853f0aa23d640cb818502ca25344a4832101d90a261de83bb1f6201d47e683271f8a0a2469087c108a611e4354841103f2145a118c3bd07763ec47e2823103a63dda118c3bb077a3ec403a8fcd1f8a0a24000823110061ed41728e7b04aa0c9c14785170d521a646908f590b3229942898356864f0ef47e283bb148e3ec2147c3bd00ea3f341728e7b05120a3c52a83210e7a18dc92c428f864e01b41474327877a3f142a883bb1f62139c1f382f521590a3e1de8fc50aa23d642cc80751f9a08c43fe82e51cf6095440187b50f4a0eec7d883b9000217bc7e5828f2076387410e83270a5a0d5e1f0845706a73ff4789432787760ef47d88fc501e6033c4f883e11d9a103c90f4305886e03ca172c3bd1f8a0eec7d8910108da1e040a683e1051f14ac2754231877a3f141dd8fb10462440423685a108a61e040a683e107c6056c532846100da13dc7e584cf1c3a19ac5da4231877a01d41188fcc851301d41dd83bd0bb613cc3ae85a30ece3f147e68fb109ea3f3c28892a70a2e0f942e3852f1eee07e42f78fcb0de21b144e088d511a2225c80a828907c2115c23688f91cf50a261dd83bd1f62005c118ce7b15f23c4a0fcc3bd07763ec41f28f771f8a0ee40009041215a0f7c73d801308ae09547898e1d15f2200c3da8ffd17763d6476685510c4d075e003806d215903b61a980ec830706144a1417b877a1eaa095c3bb077a00f47d840eda5da0942048c09101da34941ce8dbe821b176c12a82170fb1033e2348a08814f085c0704087834225aa03ac0cf007a00e601c806787763eca01cc0cf014e0ef4279808700ce115c23d847f08ea27bc07985850a1616842d185a51fae143473f8f3b00720fec215842d0f163f4c6218e1f0de227444f0897700ea276431e855d134615146928885124a21b4069809f092d00e673f800123723e74173810d0012008c0148e1f01ce3b4c088890b034224647ad803902f61ebc0c1410da3723e741738d4b1fa61bc41b0862301b63de410782190256006402d8e1e81871f7478b407593c227ac38689e90cca1a2a033c0cf0be6019c1ef842b081e23ec58b80871c3e3f4c78b8f79043a36e43fe87a51122481430e8f3b0de2143c7eb40678186019c06785f3021a0f8c213846108560fec03a83b903ae07e4193928c83f3019c1dd83bd13c227444e58589096a0e4424a886083af)) (q (ReplayFast.packedGroup 6 0x6144a989610c2218544b18947059214f414b812081a70ef473d851d0776183c21c8f1303023d640cb818512b625744a9858709fe21e442e8423084200c426084c312c20a6c48440c1807a11ac1de8469019e3f341c280d3061219f434180c11f9617bc21c86350a6a1bf40fc87548183034c1848101007a1a24341867d012e1134235846901820e140a387550d7603dc1de8fd11b3e366c7e683b90dce1d144f189dd13ce17ac34b83db0616276a07bc6bb077a3f446cf8d9b1f9a1b34373874513c627744f489e70d2e184418589c30c42276a069c44d0c650306226863324f100d601e846d077a025c226846b08d2033c73d8d9f1f9a115c06984dd0a6614d429b8f1300b60b1c0608f59032e49e40e08119030a283c05f80b70202253c4a98963129624ac484874f06ce0a4c01a81a48183025c226803d08da11ac23480cf08ae034c02d80ef0c660c2202dc03d077a3c4c29b853309ba113404b80f70296084402d893b0ef624b43e581090181016e1de803d04220024003844d025a387402d80570c66069a07bc3bd1e2614dc73d8f59032e0614495895b12ba250c082815d1e72254442882c7129a373c1a540d380da001c1de8fcd0a3a123c32390ad1f96103c21d85590a76387478983bd1cf603dc0a58185032e034c4ac895b12ba24ac2ae8587025a151431684fe81ef0ef4108812d127624f449c893f0b0e15742a3888310ee1bc427e40d3877a39ec6cf8d9b1eb2065c0c2895912b62574495855d01ee161c09684ff10e620f4195869701a6131c15b40a38002033410c80a283e3248c48c8611124905fe0028c2e82f7033410a80a2829b102c2778009022705fc0df40978776020c04b846308d2030c0a682f520f103e606182f501f211a40a6907881f30a0c06183cf07a2318c296800300d601d407c850b0462033c2bf8e1f1fa63f647ea81070e8a263a083c21d04323de41bd8f9c81f3030c1fb82f520f203e406183f707f601ac03a9147067d03e606183f707f614b403a847d01e6168c92840c3800601d407c852b07b60f742bc80f311d6030c083846d050646e4118850d1fa63e747eb8f3b05ce044c1449047135e26b430a8980822709746c7410d803e016a06dc3bd1f96091c1448ac303e1030e07c85790a5603cc2d183db07ba23ac2308457000601ac03a84f3021a46e419485ff1a1208c42868d270d2a15dc37790790bb63f647ea8f9d1c3e3f5c79d82e701b61b240bd80c311aa1c34089410d877a041c2368fc4820f03e42bc83db07ba23ac230807520f2122207cc45700d601d41de83e50456041c086876f000a005c85f8c4f1cf23c442c0857f1eea3f247e382550e8a03e2086c10704560f9422b8075054646e416a8f791faa3f4c7ce8e7f021a095434a90bb04e248da16ac22b054646e408383e509e6005c23e90ad0462177c20487eb00463de47e98f9d1fae3cec48186228547041c141c3bd1f89041e236822b07ca115c0358075077a176c141876f000a313c7898fd11f9a3ddc73d8255020d0a0e236822b07ca115c14183fc848f0ef41234283800601d41de852f007a091e7e682a31eed08ae1f283bd0456091c01e8f76848f1684067852f048e11b422b800300ea0a0c01e82a3877a176c73d8fcb04aa0a2434a8ac30fb2264c30b899a850714bc00185fb024d091e03a83bd007a3f3207cc5db12ca276c07c887a84570ef47e283ff00ea3f540358fd907ca3de42d080030e8a08ac07986e70a5e049c4c789c313d2185c7e9422b88ae176c23e8e7f04aa21ec100c2cb1e2d041e3a28106838b0b541269203073a09ba0bdc921006a26f2061c0c31389043e32789988007024401e82470122074c08783bd00ea3f3412380911eee000c0b68a551cf505b6463846d002e4404229814d14ca0f82001c3bd1eee043c03a8fcd00d63f441078321049e0944129827103be1ff47f781fb1f2a32cc10182830e06000c3a2817b1355043e123809100d60ef4087816d04563f440e283bd1eee009408082f31eb208440da88a3016216b415182010b16047a179c20f077a3c4c1958a928457043c04882470a0e143425380cf08a105b608780250122091c03a81c502da1e8c451416d850a05b20e2c09103a6091a087c3bd038a043c1798f95005608aa179c3bd00ea091c04881d3055f39ec7e6820f1eee33ec3fe8fef03f609c40b6c24d240605b2115c1c5077a043c73d8ecd00ea3f3412382af00be0ed41158e1d11523ddc0668255121e09bc43e9203069a244c1008917056a2452157c07500d61d8214bc02b003e0902087c2470122043c015801f052e17bc2fb8240852f11b42e68a3c821f0244123801708da01ac1dc8c1921e201b451e84d9052e02340874297802e11b463c84528523005c60c428f802a3062123c3bb077a3ec40e2c03d0121060e92f8754813302644b9415b87720032099c3bd16a1026e04d891c820f0b2c43d40df8342060a061c035125102461dd8fb3077a3f1404883291c3e10ac38880c30a1e142c0ad81111152041a061c3bb1f660ef47e2809108560ca470f85ff041e13cc7eb80df0fd646e479d8f9d05ce377440787d50185037e1dd8fb3077a3f14048842b0e220ca406f84470c5e1a8c7eb820f086a19f417982e51e2e24a47bc89250d7e068a06fc3bb1f660ef47e280910bfe309c63a4091877a) (q (ReplayFast.packedGroup 6 0x3b4c01a8005005a008c01784471c3e3e7410c824d04a20ab401c8ac30d4e170426681db0b56090404b898680733f4c13883b9015219ec52c403584e202943028fd30d2a006c537803500721a8484f840b01d6387c20780a9041e2964057801925020442054ce1f04e2041c4869099022100d65378271014a18147e98ac31af60a9c15882b3044e229c7bc890304ba00d2052c605005212c42e88c5900ea3594858407b80360eec2f786c308560f8c0ed8005002e313c61780031a1228e414d808300cf387c7bc8f9d0962085401ac1111219006e1de85db08ae00d40338fc5018202dc00d842b185e03642ff800505fa15e403d8271049a12bc12980f30a6a1bb46938a5b0d2a083c7ea84890fb202947bc407b806a0ef47e2801b00ce0304617800505fa15e42ff842b09de3cec36c8e1f01b202dc25780f30a6e1bb478b8681025a24c200dc0c1006a0ef47e28067017600d47e9806700f611f405480ad00360904061c5f717a9006e060803500360ef47e280c300cd02b601a806708fa03041de8fc5003602b47ce80c3860e0cec25780fa815b00d41de8fc500ce387c083898b0c0a11f405b80c100363b4c12e80eb015a030c7bc80d312f642ec0448271013a1a3c1288969095e0ddc07d814c81a7097401a806708fe3f5400b801b04a61944459835d131d030e2fb90e08153019c03d847f016e0974858407b806a387c7e980c1077a3f14033801b112a0444056820f00f61a541588d8f0cd202bc207830701520902057c61b0e5a00fa056c035077a3f14061806680f7006c44a80c1006a044403380d3079e24741e983d1081e248c73f8e1f1fa63b4c6db8db3077a3f1422b8001041e00fc8d787a70f520a643d8907b115601ec30e8569068a036c19d848f025e02b405789210b1a0db40a88547110e1be42ea40db841e00d42078e1f0036044401f87a9101e000422b8e7f235e094c3a38f9c81a7006c44a80350222248c7e980c1077a3f140338307123207c430a890d04820c742fb801907ca091419e82a903e902de0608035077a3f1426480b6818300d41de8fc500ce006c00180c108ee134c26a8d09114e3f4c70f81110187041c48640c180ce03e421580c28177181484f4067806a019a05bc4d115c5006e00d8035077a12c47e240a99ade2f9a050c0191135006e1dd80351f660ef47e28029189e006c01a83bb1f660ef40548fc4803700d41de8fc50052006c8ca8fd707763ecc6278fd301420cec207842d06ae3e7200dc03507763ecc1de8fc5189e3f4c00d840f09a210b407c8e1f067610347ce86090ff23f5a00dc3bb006a3ecc1de8fc5189e101c00d80f8815329bc07c40a18052101a04bc0a90142242a03fc37720f1017e8d69078806b04ac1dd808308d611b41de8fcd1cf6034c02f83bd016e3c4c2a88fd10a7e11b473d846b1f9a115c00085db018222dc45a87b50e2e01fc03e80350eba1d1438f403588da0ef473d818f00be02dc2a780cf0a3a11ac2a8919b1fa2367c6cd8fcd08c600d406d809701be12e405d40df932e274c4e7870f055a26d41248c70812f00d404b89df13aa163c25c813281b7131406d874513d9036e28e83bd1b3e366c05d874513a503061de8fd10bb6290205dc593026502de1de805f0a7e11b473d8d9f1b3611ac7e68469006a025c22b80010bb63d6405b8fd10a9a033c28e80bb0fce40247898197030a3ff44ab895b02c61ed42c788b70cba196c25b874d077a21bc5f48877021213fa05dc001077a02ea05bc3bd1eb214fc73d8457000202dc05dc7b306a502de19583bd0fce0594789405fa0f200d6254803d07760ef401a8fb080b716044114035807a1134264809708ae0ef4236846b08d2033c7e68e7b006a017c7e5805b01823ddc05d8e1d002610ec06d801d016e056c29b81d681b7033c01e83bd012e1324226846d08d611a422b8fcd1cf6017c7e5803500b603047bb80bb1c3a10ec009825501b63e5410b82af048e25ec29e808500b9036e010820d0e71030628e85f700320b24060843b07ca036c29b8233016e03a439c82cd0732002400f819d022503061de80c11f99016e01e809709921134236846b019e0ef402f8fcb006a39ec7e6851d08ae016c70e80bb1eee0b24060c633077a387473d848f1d9a039c06680f71242247c49489250b1a0dc435e9073101213f205dc3bd04aa2ed440187b5177612b4766405b807a11342368469019e0ef473d80130876016c0ad801f003a037c79c405b80b6033a02fc03d08da11ac06784390182312c29a83bd00be3e542fd8d2704720aba05bc0b70176015a060c44d007a11b423583bd1cf63f3424784571c3a03040cf80f70c663b3207bc001077a033405687b70f5a01f4069c25304aa07447bb40c1819e10e404b844d007a11b4234805b01a60604060405b88d211b402d81d681830ef470e8f13025a040473d8f59032e06144ad8943125604240a08311129d00d601e846d077a025c2268469019e39ec01a80c101ee3ce478981811eb2065c0c2895b1286041408481a11256253c766831101620502091c1851e25037e7668f1303023d640cb80de82330ee41de8217043a3e545be8e1c81ef0ef473d810101a63f2c33e80f7077a103c21d853b1c3a0484091802500560b647668f95019a086455e40f7877a04040698fcb1cf63c4c0c08f59032e) (ReplayFast.packedGroup 6 0xe641ac80711eb2152c0008007002605e470e819f017e3b3406680f7124e193c491400187760ef401e8fb100360624079800100da29240334001891e014401e83bd008e39ec00583b9000200340bc80bd0fe21ce4766802b1c3a05ec7ca407180d200f41de8fcd00a2006c2288681005a0a8402383bb1f620584137835900e2048c73d4071803625544b0864f12c901a6028802d0542011c1dd83bd007a3ec400d835b00d205841374069807a0ef40348f5900360eec7d88047005a2f7c3a1825300a239ec03a80710e12114422981610492109493287291eee410c7898185219e0b2c4b389551212250c4ad8801141e12fc45085650a3e072435a407187760ef401e8fb100d2006c22984250b7901a600d83bb077a00f47d88047005a0d6c5ef80510542094c73d8d9f1b36002c0008b7500d219148ce866702c23c4c24792650d123ddc124810b00e23b342e98007002605e470e819f0702033491480ab01e2246c49189290ada06343db82ff097a0d9422d901510d2077c14e85d480e346742f980bf2386204a034c35b24ee114a016c03d077a011c73d8069005a2f7c01e83bd00a20eec7d8801b11723f3403880738d021142016c01b005901a60288047003649942284051849a0eec1de803d1f62006c02886c30016011c034891100360eec1de803d1f62011c0288e7b0d863874066928f1d9901a604b82aa80a3006c005899f007a0ef40238e7b07763ec40288fcd0be601a4538867708a22f7c4a580731222133c1558013102501a61dd83bd007a3ec400d816122e600f41de8f7700a23f347e5801b0016011c73d90bb1f2a4a3c7668a5d1222033470e802102bd014601e83bd008e39ec1dd8fb10016006c3228051134201a47bb825513222a6456140699ad6076a028c6450036002c4cf864f00d22692023c68507760ef401e8fb1002e006c0238b751fa202642a7854b118603cc7e686e700a21d1404385330a6a0f8c4e189e90bde44047e586810c22279a043c03d077a0eec7d880470132153c4618fcd00362dd47e8854b01e61d1402886e7002e0f8488090410c8e156429686890bbe17847e589e90dc61bc47e74051807a0ef47e68fd100161b9c3a289a4808f006c22983bb077a00f47d8801700364a3c2d7809b22023ddc7e6859b00a204bc03685ef18323f2c08c80870d02011c4c2898b0c9e194c4c7859512f5011e02382030481021e1de803d1d9a3d64005897d052e3ce40df808680a30eec1de803d1f6244042cd85af1eee006c94780170016019c1f183e10bde15c47e58557011a046402880b9083a25f2052ce151c46085c707408d802e023204ec49d026901c600d8071013a194432a89c8813b006c4e6865313cd00d62f98a7125be00d433b4097899e114203bc49f03b901c600d899d021e2652034c45306a20942029c45d114500e633b8673006b0d6c0ab402d80e2246c4848077121d002e1dd800b1f6604ac005c02d007200d400d800b11f64a3c13883bd1d9a38747bb805304a20934901832100d2005c62a8e7b04de3c4c06683ab05960b5c4894069803623ec1de8f771c3a0f9c2f786f31f95014e00d800b11f60ef47bb8e1d251e3b3404d8f13012e39ec16580cd05a6244a005c01b251e09c41de806900ea058422982510ba610bc1bb8005000e29c4005815f0d3e014a04dc0170ba5025e07384cf233901a6138801b077a01a470e816108a609447bb83210e6e1bcc38a8fca80d3137413883bd1f9a3f443a2801b077a05841288f770642294a033c00700da0f8a01ac067007200b401a801300360f8c03681db077a1b0c1dc8c192212007c029ca571e71014607683bd0026006c1f1806d03b63ddc96786c31f9603cc29a8f1318320dbc165801f00423f3c79c8aa71f2900d6009806900364a3c1de8ecd0d8610ec21b809700da17cc1ea8fcd01320dcc07985750a9615247e88745131e000c0288053008e1e6c28c8034812f004c00d928f0b8901a600d928f0bbe17141f1406780361b0c01c802d077a01a47e5860700ce3e52034c039005a09c4107905300361b0c1de8f951f96019e10b81611eed00e6141802d84e2006c03d802d0122019c21481db00d2025c01e83071ef200e448186050e2225d4346828913120c7c79d8309125e04144b4406988522c5c01192cf0bbe4a7a033c02d04e201ec04d806900ce01b41ec8271214e48da033c09b04e201ec01680690c0a006c04e8091007a387c2e88ed301523e7410c827304ea1a3c34683f9022a0294056857b11f62f0c5308066815b006c4c2898b131e19cc3278fd4814b3c5c2ad801b0772090426c9029003223ec5ea812f0afa0df405240a98036027470f802f041240d410782d91e2e068c7bc88fb09ba0b1c5f488e910523cec44888d302b223647eb40a59b6e006c73f81111236247c49189071242242449284bd0b0e06341f740698036027404881db060e0904144806907c60014302840a80d3006c18381db0bbe102c20284ef0e0200141f080e3093601a4229409d962e177c84f409b84e201ec048802d0006026c216835f06020a2204dc271005a025a04cc01b08a5025e0018a3900d601d403d8091007a006c7ea8f9d1c3e08644c589850c9e194c4c7897b06b61baa048c3bb01063f4a01cc091060e090201ac09b013a0262016c27100f6006c01e8fd3014a))))) (q (q (q (ReplayFast.packedGroup 6 0x75c3eb80bf1209090e5788f2a82fb07040008e5f03923aba05fd12d0e923d9a044c337028e45b405f808902f908fe5ba84710aa22dec57581af84ce0cdc92d8146834b2dd43f1808922d9002616c8188800f06bc0038009034906be0588037806e00940d741f981de2eb20e4c06102fd07065ba814722da19c426541af895a28fc94741a580da204c08d4189878646441c387bf0a5e13c4229847108cd05ee1e181a52321019e236806703ad058e03180651c5d044e2478524820f105c3f240a5819a29a2000c0010312029205bc417107645fc3b940a5800206bc0fc80a51d2a3b741618217162a07240f08ec10ffa005c06a817a814b07e400083c300ca06fc0e08fe31e420b0c05b810702c6094c12682710226464403680a483f3000409781f904563b020fcc001078608ac74a87491dc2232c89640a583ee085c05281d71e85062633f808d846207e2029c01708da44040c48453011a014a119d189189203aa0d2c797048613c2000c001034a08c47238b251d0908c62fd8aae829b0b840a641dd8c06160a000c001034a077471c81c11d0908ae032817e83bb069471c8065034a0f0c2f7912d015607c4401882f2596392a0d2c06302ff02ac41782c5034a4042000c001078608ac719806302fe07c47618ec70d5217f484981dd1d8908ae0008065045608c473b81651c8108c60918a731f7908ae0008e75000206fc7e083c30d5217f484981dd1f7d08a620b87e50e3506b671c84591dbd00060d78001162a06b47428f2101d21f241618172835b018c0328e3a821713ec0854001878606b435485fd212629ac055882f0002391c50b815d1e4506b653581ad03e23b820d6c0e90f9206b40df82c302e63a220d6c1bf1e49022e0558a6280b3180c0bd405780ae016409f88f1047d0116894854d0116129c94c8029008a06b42034225871e47541c34211858a02da05ac01708da171451e408d816a0232097c01708da440422985ef025e0f8a106c2df021d0826058806780d2019a101c0130ba5035606a85df0f76005c23685b9220103562ef87bb2082440406a82f683f31a1412e84ad0c66086c14690b112fe1a420dfc06503e106be0d78605037d07260e48ee0837f06fc0d741f1815620d20dfc5fb1f96085c30181bf1f9d0776162815c8393038474a41af835e00f41e181c900ca077460e8fcf05c20b140a641dd8c1e01b431282c5022202dc0ae8f391c3a39ec0ebc01f0db906be01e81ae82170b9c08541af835e0f0c0e081c99d9a2acc51985ea838301940bf41bf81c23c4a0d7c03d1f9505fe0558a7281c705fc07141a781be0b0c12b80e2834b0ea4083419f877e18a20cec3752475065e1988228831f02ac417418d85c605320c0c2c3020d05fe12b80de82f73fbc7f8876703fa07ec16c8271070e2bcc3494179802601b41df8d5882e3094c08340d78156035a04fc43d013d059e80280de80030004552416580022a420b1c0010efd05760008ad482b7000436b404d800201320acc0010f19054600084f8829b00045ff4141800225b209dc00115b504d60008790826700046a3412b80022372091c00117b904660008166822b000459b411380021e82088c0011779043e00086ae821700043e9410980022c12083c0011ffd041600092e081f700040d740f9800246aa07bc0010f0d03b6000878281d300043c740e78002457a071c0012031037e000889881b7000444e40d980021772069c00120bd03060008b80817b000480740bb8a5221d205cc013004629f205bc0010ffd02be2b087bd018d02b6190824a815700043c940a9800222ba04bc217012d028e08f92430249027e009810d0276207204dcdb91992026640082712012281204bc001177d02460008ad8810f10643fc407f800221144b8407b9b5243640f0407580021da2039c5f30da101c6247846e80d310ec182405180fe093a023c6fd087e18d2016d02703f9006e0009060801700043ca400395560892000c3bb00023ecc1de8fc500360ee4001801315522c5a001c047091e00040168ed307763ecc1de8fc50016006c70f8051000601a404880711f3a090405185f717aa39fa038c001077a01ae1d88fc480d305fc66a40518002387c1de8fc5008e0eec7d98051020e024403d86811a11014600083bd1f8a011c01683bb1f66002c4be868101720a1c684890d1f3a024417280510221011e00083bd1f8a181401683bb1f66002c00d87071c3e011c002802f19aa3e74048821900d2172421381db108210147bc82411faa01ac85d89850dce19544c7406980020ef47e2801b07763ecc0168047000a335404887071c3e00bc7ce82190c0a002c034824d0d1e25f41568a2b216249141204069801600041de8fc500360eec7d987071c3e00b4023800519aa02440178f9d22d2203c3d4821904fe03ac0288111007e2434207800315c50146000800b0036023c129826321763de2023c001077a3f1400d83bb1f661c1c70f86051da6002c6d690db14de313c03a806b0006024492881070b4625f44c3873f070624348ca809f061225a2016c3bb00023ecc1de8fc5077200a40b88a7709620a343888a6f11461f7c062400180360eec1de803d1f620144034800100e629c2000c02d00a2011c124803d077a3f3403482a11cf60eec7d8801b08a2114c0b0848f0b361a049328f7704de) (ReplayFast.packedGroup 6 0x4c42cd929a82bf057c1d88e7a82bf057c0308601050e47fc128825301560c84401882f0fd9057e1d881c51cfa057c0cf8de6838b0ec40af81c51e2a071403091ff04a6090c6fe41c580c2022a0b9cb77141a05ca0afc0210c0e0a1c4db815f143207120cfc287043a47fc12882530642090c5498c2c80e71d9c354860b077e1c540cf80730bd6231c50987c111ee110497440b580da02d20edca5f03b60ec47bb427d80c22bd20edc3b11f8a076c766822b1eb1065e3038287032e094213ac06308b22d220b3c167244909ce19080d684db105420b8e2084cf133c1cb42598d1228da0b1c1630ace395a12bcc230275019e00b847f04b209ac0339098834701840d1424b82b20ea407d424780c2308a10fc37f0259076e0d281c0839b127c1cb41b388a241e42a780ce835717cc94841a3819a455c07b41a1817a3bd203bc07713e505e60bc81e6830f018c0744071883201c20bcd05508e642641d7826b01c310bc3e1407180e2319205cc39508a101be002919d14a2112422a404f882e1f9406c4023843a107c5da9225007e186c0c3881b03550036190818e8007000c01183c11eb60034008804f085a17dc1f281db0af205e2027c00d0342087c7d9400d817206cc01183c11f663de410f9131001a39fc78b80e11fae013c7e986d90a1e3cec271806e809f085c44f81a3009e3cea070c2c305c203840538b03041e3f4c12a84330ac23f520d9c3b11f3905e644d8bd50912173c26a81b282bb09f412840b982f202e2056cbd70575000e00180b90006008c1e0806d0bee17cc7bc8fd5058a44c40ae8e7e8007008c1e08fb3043e000c0568c571ef102b6056824b1f3902b601181cd0e5e3de457680ac80073ecc10f80230782000c7ce824b1ef217d47ea9131048e39fc7698b6909c63c5a125c21f00460f040228fd9065644c40148e7f1da6048c45240038c0a092c0018f7884971cbc5768023015b23944db828705b2083c05580ac848f0f0410f90f8848b1b7c2cf8f34832f0cd41438196848702ac4018bb4847f462c1c1884282230b1c088422989c602420dfc32b037d08967a086411e7d04560308114841319047db42018e321b1a0fcc2d9031f063c15e41bf831e406a056c803105e077c05682bc82230b1477840f981f206fc08841dd829a37840dfc2bf12bd06c6132824c83430f045bf40ed8f5a03b205fc061017d00d6235803482fb1aa40ee417b86060daa09bc5e1026d05c62f98812808f17f40234131800a30fa06ac01701a902ee098826c810301b427b404583b20112025c303017500a630283c114ee12c4388828d00521a3c062824d09ae012c04082aa825b06d48fe92ae807704b401d416d8586035a04dc2150586026a027c2d90da6013c69d406f85be0b0c0888ba1057201bc6974151877e456a022c045051a086c12681438642094c0a0c2c51265046e0308e72808b00040228f5b028600040228f5b023605042f783bf000244b47eb414185c2299c170880d2012080415c411b82360004769411b800201147ad811b028245b4410826704a63ed47838ba105b20b847dc86a90bfa22243b385e8828720847e94141800201147ad811b02822ff45738fd48283000478b411b823600040228f5b058639fc030817122d9046e00081c91c89044e1df81f882171aa43b38b6300d104068c88f248173181405c40f3a3223f5a046c7991062050a039c3bf232229e42208072810712cc59880f080d31d9c354875f0e7615d43ab404580020112033c73f011d015e2f983de808b2bb40bf4033881e00fa004c5610db6296a003c06516e10006003867f011a00040038eb3047e3d2c03280091f0200f47bb80331ee211b48808781091e12a4022806700d10116003800100663dc401e8f77047e3d2c7598f3102da042c1128f848067000401e8f77000e00247c0823f1e963acc032803302261142019c001007a3ddc003823f1e963acc03280091f0210546b94009800e0024229853f08a2123c0008eb3047e3d2c0df81411f0a05ec79840098002001c11f8f4b1d6604bc7b8806508ae192477b4007800239840e08f4b00c6001c7c080091ee200cc0228f7700ae11443c0848f09560824034c1b11c1d015e019800100123dc4235811b00a7007401b4033800200247b880071f0207047a58e6100c607dc75980531eee02fc7078013010611442298781093a12a429f803301e601a402b8ef7003e054479840bf819a106410c928b01d9020e00080091ee2118c019846908d607047a5800700a63ddc75981f70026020c83c86a50a9a3e1406780690216015c044c01f1e61020e00080091ee2004c231803308d239840e08f4b000e014c7bb8eb300c60f0c0fb848f0952033c0348057003e3cc40d082df02162ebc7c282712322198c46f4053810600260008e61000e3e040e08f4b00c600f454b8f76800f000400382311d65001e00081c11e960f0c0038f710bde44b40df8f84800f00040e08f4b1cc20f0c1e281bf1f0a44b42f68f83053e1202000c0090112000405f8f570012014c0008009017e001c7ab40bf8002040405f8f5882030f0c58a8eef1ec61d247b3912d0bda2b9c7b240bf97c20022044c55116ea2bac04481c0801300040be823f017e3d5c0978f63042e2a2c54280091ecd02fe1e1803d1eb208a458a8e0b1ec6003c1218101003e)) (q (ReplayFast.packedGroup 6 0xb1c03f8fbf010a3f0c0448f5700c6035c0f883211f82042c127408996ea2bac2a8833704b2051a03fc5f504ca01fc1268061051a3b02042c13b0c82048c05e81171d8101c601482a703a205842348ba304a6115c2fb83c300e239ec16691911f9e0b842658be91eb20aac417407180520a9c0e8816108d22e8c12d8463216200642fb83c3010a137427084df215a103c038919118861dd426580770486077407c87730b52372c770849109261c2a03bc077006d01c601482a702c2115c0e88253003217dc0268071106a02a4043812b05360b2405a82b2810b00a4153816103a211a45d182c70bee0f0c2e18071055e46440c384cb1ecd01c60e8825302c2115c15380190bee0134076860301120214159803700e20b22042c161054e0224067846908ae074485b85370162021406140ed9fce03ec7f540c384b60984129860300e20b2402e823504fa03c2038c0bf0d3a01c2058c0370c66086c05881770b6d013674380fb1d15012e03180ed207d00a6014804b009a138c0ea8fd51f8a0b1c150800301663f62025c029009a138c163886724f60c8415d80ad105e1f2c426877b12e227fc025404d8052030c7d94029809a3ecc27182c7005203f613280fc814339e40018de8805301340508fb309c63f5473f8fc516d200a2050c04d1f66138c0508265058e03f6127832101e71f1415d8743105e23b492240a1809a3ecc2718fd51cfe0b1c03a8b6905720a7482d8ed280ff099403f82bf03de083c2b7824c80ff099496280d6809b02840268e7f1faa3f1403f8061005300a4769407f8bee0efc03f800a809b028473f8fd500320efc079806300c23d6c769911b1e76013482d829c81e717dc1df910b00ff0774079829c80eb0b1c27180df021201d442d807f0f8e105402580fc84670b1c53f409f813e08ca15ccf5b1faa3c5c15c8e7e846708cc15842299cbe3bbc7b2829b04510b367e880fb1f990b2671280fb1c5101c607380df01a61e644468070857b03641aa81071c050a863a28641102e037a0c3c2a1030d01c67f880708573138c4a242b789c61ae203bc07705670f9c856843b019d0ac611c84430cea10f43618c4b010a1b3a157d1911d110aae3da903e85533c245628fc0854f11ac0b042a3841e0afc0f7423fa0f2153c11f42a18f924092109c45118e2134c34841eb857e07ac109420984123eea14fce8b0c823a1a14ec6411fb10a6e7b486411ec9013e6f8804f1d9908be259822e805b0b7c0164267800e3d6a064c0c904ce450a117c22f049909f625986030eda09f459a868c8527039c527801a80d70a5c0358e3282bb1acc0ae4025836a009408f4289876e024a0eec0f71fde077203bc5bf00ed029610c8419014909f62598692848709f4121427ba316169c34d426f9fbe19047ee42579f8e19047e44233847210f400e88ba813f17dc11c809e845f094412d833301e1087e077821e83673dbc0c1c38b004100d675980351eee00f47bc412f8d521d9c8c887f3021502463208090821f06fc0c14035804200d47b7810580023de201ac0351ef20f0c0108f6f1ee23e1c08781791f061904073812f020a3d2c1f6820d1e6104be0278e0e821f3e1c7308061053e1fec091800b105e23346a040b58b7e12a40d940898c061dac51240359ef200847b78f87006a44040bc812f016a123c7c18f810c8229140878e0f05be022201ace6100c23e1c01a82571f05071600f8c18806b00847b78f79006a080c7c080bf1c1d06fe254869f0bda06442b085390ab20e5440f8502830741e450a823e82b71aac38a40358d3e00d20a1d18b0d3612a40c1411980ca06fa039ca0b051101ae0318eac804300840a18eb28043050c7bc811900d6050c0398607033e0a1c906802b004209441908f311c1e105c0d08f8502b60a4c1998e61045e071c13d8f8282b7056c7a5853f0b662d7a0d0c4fb1016372208cc06b028601cc08c819f00423e1c7c08e0f06aa02dc32080611f06463c7304073828601cc7b8411980d6050c0398f791ee204640d58f4a823301940cf8197050e00ac70782511e6220ec19085b50231058e8588b3a80e7071403941319efe19047bd407382c6019c0b180730262050c143825106423dfc7bd8641034101ce0b1823300d6050c1f4819f23ea0a1c039802b1eb6094455c8321105e3df46e48f2e8467005c236868516ea1e0411941638286058c7bc806b02860a6c0308e65033e09bc00290090ba6398c32089a682c7050c7bc829b028606ac0b1429b80d6308c417826f8c0e067c14380050ba648348ff825104de0c8447887e105790a66278845320f212a41cf429780ca018472d42938c0e0a1c906825d04a20ccc117c2eb045e03c2148c79f1c5106ae0d581af96f607020d5c1c116ea11c45758551035d01ce1df81ab00e50a2620b8859109e25ba119c233104a4622141c3c3211102d605a829084873abc0318e3880d70ec40358f7683b728ec128416f8056067a035c3b100d605bc74841c58042067a0afca7b112623ca035c15f00d505be161816e833f0a1c8ff88e5136e0b3c128416f850e47fc129917b1265050e14391ff028609420afc1db0762057c7e883b103b604c48c787030f563f343a28fb11e260b4c27684e317f504c61e1846d220202d45be8291033e114c098816f236d067e1e1846d220202d45be829108a6) (q (ReplayFast.packedGroup 6 0x20e2009c01302e1025e04b801b01b603ca04bc5fb0c0601ec07980d501f2025c7908e850586053403080c91db9025e2fd860300f603cc06a80f905c2006c00080a7012e2f6c793864104a63c8c12680fb8d0e467207ccfe31e4a3a2410b8165113e2a4c03080631e8e0c84770821f1ecd03ce3018fd70bf603b47e980a71e2d03b600d8f7881bf006c08240db819200d2069c4ad13f5033e7d486411f590326146821b018600dc256863303760074501407b8c0e01ec00d8f010c0e17ec301860500f602b400d8c7f1f2a3eac7d389ff1096228460240ad80363e3203dc0c9015a01ec27186030bf6033c7c285c31f01033e3028603019e17ec3018a9c819f0b2c27188cf068e3f3a03dc6050c0617ec7908ef71e4a3c4c10b8415142e01ea064c0ad0bf6180c0648ef31e162afc78640c9815a17ec3018f711f7a029c7e040ad8c0e3e343038f010c0e18147ca8c7f0c0617ec3038fab03663e9c37882cb117e27fa03fc01b0192006c63f807f1f263bec7c786f1058e02b203fc01b019e3d4c7818e6f00fe0b1c4a28fae819f10541e5884f10620aec1638f0081933d347c48f971f323bf473482c702e503161268691055a084a061c037251e12b4319828d11c22abc00e87350d22031433484da817f094491e9078817b094483c846b04b102d60e48e6a8167076408840a99cda091c75d40a59cce018475a409f9cd2018475b409181223aac0308e588123018c3b2407580ea3c12047c27f0339017602e8e4a810f00dc31984ad04360a3441b81e5042501d67208f0b1d1e02946fd404d857e035a021c1b5019100a6130815c8037006c01e80428037006c131801500520134126824f04e20c8408e829317aa01b413181d103aa3c247918ee90c82075c0598f26809b07540148f1b04c62f542fb927b049a0c84138804d0102098c014811d1dcd0136131801500520a4c56980b31e0d006e0148f13003617d40148f230036010c026806d00b200446aa80291c8e3a5408a8ee8809b006c02180290bee17c402682bd0c823c9c47e8eef1c8e3c8413a8e00803700a400d8f1280b300440e2404d9c8237ec78580bf006e3a3a00dc0430052006c0268011045a3c8a026c0290086006c02680751e450136014804d1e123c8c7008f21020e099410c880f0e8d006e021804d00b20214129801b010e0f0c01492671e12391c7928645106a2d840544087808601341e180291e123c8420a87e5232220d4792401b8052021c22b845108a6123c29f801b1e1e11647264087805203ec7934085906e0044126824f2456175c0fa40598086013401480591c8e1164784401b827619043a2815920ba036c06f80d3041a0c8463283f5112e419c4478fef04a2093c290871f04e2094c2c881ff0036196417082db056a1854280885f0d6901660148043009a021402c83c30052499c7928f091c02041c41a40599c8e3c247008f210fde021c10c884700b23c92042c029009a19143818f27027619043a280fb0496417406d80d3041a094c29f889720ce3fbc126824f226a41e4969865704e20c84246848f0d121de40ff801b0e42156c2e3858118ca0fd4170820f0b22148426081ef0e1605240e5405d9c0a030474d405b847219d421e809f06320c5c31f863b09b60172026c2a700523c8c153816108d207445d1825308ae0f0c01480fb1c8e3c9c2658eef00c6077408040439e2e00a6014803d008600a40268263049a0a3412e868517aa01b40bc805b03ae04747a2405b84c6074493d801501d622cc047823d08ae41e42478fcd1f7e49cc7124043809a00a45ea806d04c60934138927b064200540fb805b03ae010c259823503da0afc186816b10ce02f4122864103123d22021cbd500da0a3c93d8263002a21f41a781ed00861dc202dc029009a098c126828d04ba1a1493d832117aa01b40e88179002a076407588b3011e08f402d845720f2069424780bd0f3a190414892731f850136014803d009901de0e8825b04c2020c0b08469003217dc00f8139046a4aac08683cf00ed01c618d81ee809b00a4038804d00eb17c41e18dd90d3e04da026c0710052013427180751cf60b1c042407589c617c401483c300ea44b41638091030e02a2048ce8903e20224118824280eb138c01482c700ea0a7c0c3822900a61a740308b690246035c7f488cd0e260ada029c0530529013603885f100520f0c026912d012239d4154882f025602a2048c5f100520f0c896816103a2115c1298091009602a604482311ece090c0f840918be20f0c8968e89011208c412181dc809b0b1c0268e751f7e3f0c09d8641054204ac09180bd041a28bc7ab8ec106422cb4096404d805205840e8845704a6013402580a91eca02440ad40a982b6058422b81d104a603ec7b480918bfa07441308161045e02d411b86ff024e033a038c02900e23a141638091054e09940548fbc81233f840618fbd09c602440c38fe501123d8a061cfe102c20744234845704a62e8c02580fb1ec6132c7f240b184ca02a6127832100ff138c16380f2809b39d4026845702c101c6014807109c601fc73d82c701fa02167e68091128a3f440448f5880ff138c4ff84150b2e213c425884d08261f3441888a10b1e0b1c2e1813310322b3c563877b01fe0aec15b86b702a60b742948349065a140443b883280e300a40388e751f62) (ReplayFast.packedGroup 6 0xbc419083b104ae48343039057072617dc0f48209040e09b417581a104dd00460088013008f2f8c0c14013808e003406781790023021402f8047001a39b470a801300223e34024803d00fe3aec7ca8fa700c22a5a042c04700be0034067405f801a060c02cc393169e47fc143805304a2170425482f102c501565a781828023004411640538306181c8ff828704a20bc405f925f11fe0a943aa40478036012402c8641008e00d4006805500be022c029829e80bf006c02380550092016432080351d320724724405580be015400d804900b21904023803507860034791808b1e8a0fb414d80651dbd011e00d8049006a0214539804700be004c01e8b2502463a4458a8e8e810b003400d805f00fe011c0248035010a02f434084510cd2093c1909011018620ba05ec0850036003402f807f008e01240bc8059017a1144229868924ca00e406280e1049d031600d8049006a0b14129866d0282078c3898719100631cc526812301b902f600d8035017a093c12982c503c6200c061c1231db902f622b8013003600d41909011105e21340918ec30e0a0f32042c24d04a60944190801b0092050401a407f810a219403f825124060132042c14300fe08ec087407f851617b41a08269011e093a023c03d02f239ec03f8059003601240bc805f008e00d40068b151c723a1474480850232397a042c14305160cbc11f8341047606fa03fc17900be004c73a404782f2004c73a8179007a39ec0bc864104f2006c01a8b151d0a0b1434f8047156e05fc0998243079a201422b8077813a114202fc01b009200d4006805f14e60a446f88179024637aa02fc0590c82006c024805f0d0a0974075807700fe1e7c02c407f967e1d8a03bc1791c55017e00d80491be2016c0308dea80b7006c024810c80b300347148059003601240068035159a3d2400d8049006a003402c808b07863b8c03080651d160fb47b44059801a3c9a02ac01b00922bc401a405380c23b7a026c69b06f20d0411d804c80930124084404d83221bfc07e4049801a00dc029821b051a12b490180d3067206e402f401d95a63c6a006c01d0306007400683930052088c0cf803d032e0e2c5a7860723fe0a1c8fa80050056098c12882a5040e0bc418681f31192123c71382431c3a290c70340298726015200ec04d001a000400e8029078649ec03d811104360004044824f04c20944259828b04b600f40ca8e15002208d402c92270bd6012418b809110ae007c0de8a310a2e016c0b08463017a0ac417d925080b713b463f8aa3182e2db40a781031e51016693d8195000217842fb80590e8213b463f82f91462145c0a78c170fb63ca2014c00d00020074044804d00ee016c2ef85f70be238540008c7f09da02240619083064200f404282f91462145c03f8c1716da3cd412e8299020600a409f8aa2810b00441988767017e0924259823503da0c340be405b811201dc01e800107861c248c882f91462145c03d85eb1c2a1ccc39b8085106e092401480bf244e183c02d8319062e13b463f8c5f1546318460b8c5d0a5205ea03bc0c3064200f4000807b00b22f5460e8e15002201dc0428837003e01fc014823902724aaa02cc06d00b2385205fcbf90189024639987310e4e02fa026c10b001a093c190916d0002238401a8091001a000408588e1006a45b412780df001e38246fc8ded00ca013206fc10b22da00348f782990b8e4304049845711c2000408b8035049e0c8400e80df058a404416984ed0eae31fc4178bfb109a192c1e68f90822f00348f7916d022e005c23680930f02430208bc00d22da00044708035049e0c84048c0910269042e12980df801a000400e80010192022401a8f511d763c0403281808003006c000401d801a007433f81c10192032e01a8069812205fa026c32102d90076006822d00223852006c0cb0746003400e80df0036042c0088235028a3ae4026927b00d2006c00882351d720eac7358fa300c2045c64e82bf062e215c00f818d1e65045e00d8011046a05147c58c970c923bfa026c01b06420cdc7ad8065009a3e2c0d48efe809b08d40268c9c8217003406f801b1c25032e06f80cb24220bba065c0df066200a412d8854801b037c1c9800d00ab00a41b4400d81be0074111860723fe0a1c8fa820704c6094416c8267001900a6198866e803b0e2c06f801b11c20a3410d825304c6099412d8029028e0c84709801b0022007411a810b00da07cc15f831700aa032c4318f5b1dfe018c0c282bb0c7201e2085c01b02a243e424384ed18fe325c4e340df8216011406f4115a3e20d041ce8082822304bc127410d82fe00d2085c1831f390426470821b04a60c840a08f78820b21340574101807a3bf207fc67914e5031e91d91bb018d03f613d87550d3503ee163827281f30c9416082ba81ab018472740a784362ce447040978952153c83c40878492089c2b58be680f7181c04b807b014e06cc00c80d511363ea43028f950bbe2f5430185e501f2021c7ce40f9815203643208f9d140e3eb2079c1d102c2094c22b804a81ab181c04b8f510bbe029c0d98bd51cda01ec7ce81d102c2094c22b804b1e01029e04b86071f3a181c04b807b01aa39b42fd8fa70c0a3e540648ebb01e6029c1298255049a03ec7d440f39d7601847ca820318463ea440182550166078a053ce151206)))) (q (q (ReplayFast.packedGroup 6 0x174c24e854b000a02748cb805708c21dda00ec003004e008c129800704d6010410a8c4d0ffa3fbc0fd827104a20c8400e89f71c890076003802304be0cbc0138003008208541298c4d0ffa3fbc0fd827104a20ccc07882ff04d600c400e80e51002402438d87a9211e00440c18043007e103c00482410006085416982c51435010e1b380450006073c06880cd04ee0fc476d8ce101f2179a020c0110081009e00880270083009401a40278022060c0128eb90046001c13580b4804b008c003826b000600c4146804280470094008802700460934024828d0756000c018800702f2039401e8035049e0c840c1804d088a014c16182bb01162a4c417809f020e0102029c03104823a3471f8efb0a4e3c0c066841f144101368b68007065e012a011c24d22da009c024803d051a001c0bc8011006a09c4197800319921c6c16182c10046012e2f680c68047000c10a81fb100e223480a8031004601d2024c0070be611ac291919c804721343d480070c8a000c08380231e29009e008824d051a09c40248003004e00d2024c011049a093c190828d006a060c00380030062012473580671f163bfc16182bb152620bc107821d109a02bc7cf4049849a093c190828d0022060c75c803500c205b477f4027858a3322012c24d000e0cbc25940118022001c197822e80230044111802500363e72012c00700220c541918223061e0c6c01e8007054e009400d80ef00060c4c132811f049a093c028827106ee123c2298457004e399c0d18eb4804f000c9398f94804b03bc012401f861a31da00ed16124ea2faa008c0070bea03bc1898265036245b412781ef06420afc1868317237a150c08f8011169e006600385f500363ae406b806110c5004600382650d020142003c007003a0224008801902de007a00cc0190022060c00e802907460e4c0018031002a098c93d88b31512231200fc007003e1d4c008801f0992134c59d401f803a001c008818300520e6c00c81bd0006007c1d3845120f2115c2a4848d03a2094c02480070786004400e81830bee4a440148223193a0b440e8825303a600640018031004e38e4032804b00ba38f456e8e42809703a48048e89181e3952013c0110306001c0e882530032000c07980c11d29007e008819f0022060c00f85df091e006400e80070052088c001802f050e47fc03f8251040e094c39a832105b2114c22b80270093397c0608eae804f00440c185f70032009c0248065031d01260018e3524e638ca013c019000603040258e94803f00440c1801d0052007c00282870c0e017a00fc19f002100660088183003a001c01482230736000c018819b050a009c5ea8147040a0ba41d081cd162100460018007006200dc00e800701120042009c03d1f290046008801f1f1a01ec00e80070026012401a801903a217dc0b0825b04c211a4041804d046e07cc18c8d27024e055404e9078809b074413085f7033202440b0875b08c6494405f82fb010e48f2024c01100d1004e00380030062004a00fc01d000e02240018031006e00f40088f951d7601cc7a8401d8022001c0678017012e014a00bc287241a076c03f40118006004410a82c5199202640f04013806e1a1412e846d002e03ac0c540118036001c007c0030062003601b8034800f001c008800d012a003c8fa8607050e2f8c133825124060c8419a8221002500360068f9d000e00448fa838b050e2f8c1338251033e01fc190802b0ece02ac75180f51db1004e0fc82068023060c007cf9d001b001c00d80451ef1001e00680070006006c098801d001e09c41618cc8801f0034003801b02620074126825104a62b42006c183050e0ec412b819f23fe01fc128802b11fe1d74190822504460a94006856304dd0036143860703060e4c103911f24060bac11284fb04dd001e7d286411f41000e00680111fb2004400186411fa9000e00980111f3a016c008801b000e3d6c1978049006a0214006800300c2013404082d905be003c84c8251011a0ccc1a0400f81020b8416f82d9001a0044042801b009200d40038f5b065e000c030804d04e212cc04681e704d6003c0498fdb1e7a2c3c00f813919e204940db81690a120a22049c1e7064243148c0880c811b018474080a11ca629cc00f80ef022604e482e81251562046a040c00d0022021400d8049006a001c7ad832f00060184026874b150e3a02026c5ed009a12cc43280c704a609ac58c8e828007004400d80071eb60cbc0248085001a000c76a8081009b013412840818022006c02480031daa003476d80071eb60cbc04282710966219411d8ed903220b8404690230dde236c100400380360124008808500063b2c0038f5b065e00d410b8a8714e6146c1f982d905c241744568ea31db2007c07781130c063afc20a8c1b083613cc25981390249001e008801b009202140018035001a052c02d800700ca079c13590990cbe003c765811d07460d3c75180930102115c23f808f1d7e03fc76a40858022021400d8049006a37bc0e48011010a006c02480351bd2079c033826b0642385c6ff8a930fea083c10b882f020a3882042c0130022384a009c183169e0a1c3038183033e47fc002802b002601fc02f88fe80ff060c8ff828704a20bc43038bf906c5017e11182a5040e0b440f94013801a00440cf802b044a060c8ff828704a2) (ReplayFast.packedGroup 5 0x40038003006200dc74f817901a900760ec81830012001c0018031003a009401b81790116008c7364025803a022c16181d90306002400380030062029c75c806500c23d6c735832f17fa09ac0338f8b02be012c7cf402380c23aea00ec00303b2060c004800700623bfc01b81791d1a072471f40098002000c0048027042a00741f98ee6803b000c0138001000e00c438d802b020e008c016803702f2009400e402d8012000400180270e3600ac022802320ba001c8ce846b091e3194207841900ae1df4775402380460c840018027042a00b2015c003006200dc013801d007a002400381791859008e0138251049e09c41298022804f006c007801b1dea002600d8009006a000c01880371ef1009675080611ca1002604d80028003007c0008f9d000e00040048f5b004e006c012402780c62bb446b8e7e804b00747bc4023a382000a00fc055000d00060018031006e001c0bc8001006a0024121817e803b08440014001800600c401b80010012001c59e85f506260994126824f0516007400f8dd300a1007e08f812900463fca00ec00704ca17d400180310df607bc187808f254500060048007000600c401b8115073600940e18001167a17d418982650046007c923811e8003000c00e8031006e000400480070cfe032a012c54d1825008e18b8070803b00240038183005600a459e826505d2122c126828501450046015828105da03c4174860705da08841054009803a002400881aa8013010c004802304a6010422f81de8013008c12980030082010c0ef88030f6a1ff43d2800704d6007400881830c8a00f400480271ce2190c7cd8061019a2eec03c8861020e00fc25d856d08b5002600e80110046094c001818300820094003826b0086077c401803d0f6a00e4083800908ae11ac0268eb51cce018403e40098006008c12980410086077c401801d006200440c18025000e09ac3fe803d0072041c402809700920cbc019825106660d0409e8ff101de1144229848f02ea0ecc1fa8c6509e6103c090800900de3e3a01cceb7024639a2019c0110306009400e802304a60104003826b0086077c401803d006601342f9919d08d64b7c340803880670a2c0118249000e0cbc12980030082010c0ef87fd0f4a09ac012803104be0394008818300a60904019800880a7287c38e8713144e055c514404d800601340838eb7019a39a2026ceb5019a399a024c39500ed010e0018041003a00440c1821d042a083c04b8fa7000e17b434f8561220a06fc29c80b8804f008c12980030082077c3fe8fef1006007401e80250022060c0038ed11d7a041c0fe8ec905b203bc8ce846b25be)) (q (ReplayFast.packedGroup 4 0x460088182800300040d9400f801a036a005c1d900da17dc011819b1556002c007879d005e0a3c0358002801f008c00b80230016003c00f80290446066c00c88310bee308c14b81eb002a3112005c0231556066c2f8806d03b2002c01285b11dba388c01783a703260a3c247827103463a12012c02300162aac0cd85f50be23f8476e8e23082e071c5f18e848017002c0118aab03b200f43ce4023803600f47ca80250046006c20a800f18f60f1a012c01b0be23e9a011c5f70159001e5b98023000e06bc7ce4023a2da09940c14007a0b6001a000c001034d008600089f8803f0004073401d9d760184001401980422aac00080210be217dc03680191be23b0476e8167035a3b4c147802f009d00665a78020801f000406c400d858a0022005c00106a9002600080e2800f006c02280348007002c000c009000e0074006801f1eda17d45ea82651cd6000403088e11d710006001801d001a007c00480071eda17d45ea8e6b04ca238475c80cd00023ccc07b87a5049e0c8477f8019054600ea006c01f0012001c0018031001a009400780bb006e02940118f00801b001c0018031054e0032012c0250012001c7b58265049e03ec77d4025800600c40068003016e002408080238162001a00ec009000207640c1801d1e6605fc0ec81830012) (q (ReplayFast.packedGroup 3 0x3c00680ed0003000c00380010c0e067c023838b241a47fc03f8183050e0154008800504ce08bc0a3825100be0e6c15282f10ea249542e086e4800f3e74000c007002e39b4000846d02c200240d94001800e3c0400b8e6d00263ea4000800b036649ec00a8c7f064208cc7d6400b8002001c78080131f520764161800b035600647d64001800e3c0400b8e6d17aa000200cc70318fe13b416985ca8017001c7a8800b036603241158eba802f001c064801c8027001c0098007004203240bc80a8800f060c00b800700b1005e0c1800b050e094403f80170e660a0a004c00903b2060c0594007800e022200ac8fd0015) (ReplayFast.packedGroup 0 0x10036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34312 : (runProg 6 (evenMask 217) (s34312,get4 s34312 0) p34312).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h25 h37 h41 h50 h51 h57 h58 h69 h74 h85 h89 h105 h117 h119 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s34312 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3493,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z967,Z4749,Z967,Z967⟩,⟨Z1809,Z5657,Z1809,Z1809⟩,⟨(R u113 Z2605 113),(R (R (R Z6757 u41 41) u74 74) u105 105),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z285,Z3735,Z285,Z285⟩,⟨(R u119 Z1181 119),Z4971,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1970,Z5951,Z1970,Z1970⟩,⟨(R u119 Z2823 119),(R Z7010 u37 37),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z512,Z3884,Z512,Z512⟩,⟨(R u32 Z1419 32),Z5146,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2212 u41 41),(R Z6194 u74 74),(R Z2212 u41 41),(R Z2212 u41 41)⟩,⟨(R Z3099 u122 122),(R (R (R Z7220 u41 41) u74 74) u105 105),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R Z670 u69 69),Z4267,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1606 96),Z5338,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2389 112),Z6446,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7546 u41 41) u105 105),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3534,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1016,Z4789,Z1016,Z1016⟩,⟨Z1839,Z5696,Z1839,Z1839⟩,⟨Z2665,(R Z6857 u37 37),Z2665,Z2665⟩⟩,⟨⟨Z310,Z3773,Z310,Z310⟩,⟨(R u96 Z1229 96),Z5030,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u119 Z2009 119),Z6010,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 Z2870 119),Z7058,(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z560,Z4031,Z560,Z560⟩,⟨Z1466,Z5198,Z1466,Z1466⟩,⟨(R u48 Z2247 48),(R (R Z6268 u41 41) u105 105),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3127 u57 57),(R (R (R Z7272 u41 41) u74 74) u105 105),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z735,Z4407,Z735,Z735⟩,⟨(R u96 Z1647 96),Z5363,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2432 112),(R (R Z6576 u41 41) u105 105),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3339,(R Z7607 u37 37),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3619,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1038,Z4862,Z1038,Z1038⟩,⟨Z1865,Z5742,Z1865,Z1865⟩,⟨(R u49 Z2686 49),(R Z6907 u74 74),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R Z347 u69 69),Z3830,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u25 Z1312 25),Z5069,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨(R u48 Z2047 48),(R (R Z6076 u41 41) u105 105),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3009,(R (R Z7130 u41 41) u105 105),Z3009,Z3009⟩⟩,⟨⟨(R Z612 u74 74),Z4115,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1523 32),Z5242,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2305,(R (R Z6324 u41 41) u105 105),Z2305,Z2305⟩,⟨(R Z3157 u117 117),(R Z7376 u37 37),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z773,Z4579,Z773,Z773⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5436,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2474 112),(R Z6626 u37 37),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3395,(R (R Z7752 u41 41) u105 105),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3671,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u85 Z1126 85),Z4923,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1950,Z5842,Z1950,Z1950⟩,⟨Z2772,(R (R Z6952 u41 41) u105 105),Z2772,Z2772⟩⟩,⟨⟨Z380,Z3862,Z380,Z380⟩,⟨(R u25 Z1375 25),Z5116,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨(R u58 Z2155 58),(R Z6139 u37 37),(R u58 Z2155 58),(R u58 Z2155 58)⟩,⟨Z3044,(R (R Z7156 u41 41) u105 105),Z3044,Z3044⟩⟩,⟨⟨(R Z639 u9 9),Z4175,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1574 32),Z5266,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2351 48),Z6378,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3234,(R Z7467 u37 37),Z3234,Z3234⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4699,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1760,Z5548,Z1760,Z1760⟩,⟨(R u113 Z2508 113),Z6688,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3439,(R (R Z7818 u41 41) u105 105),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3500,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z985 u81 81),Z4758,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1814,Z5666,Z1814,Z1814⟩,⟨(R u113 Z2615 113),Z6780,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z293,Z3756,Z293,Z293⟩,⟨(R u85 Z1188 85),Z4984,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1974,Z5966,Z1974,Z1974⟩,⟨(R u119 Z2833 119),(R (R Z7020 u41 41) u105 105),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z531,Z3979,Z531,Z531⟩,⟨(R u32 Z1431 32),Z5167,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2225,(R (R (R Z6208 u41 41) u74 74) u105 105),Z2225,Z2225⟩,⟨Z3105,(R (R (R Z7250 u41 41) u74 74) u105 105),Z3105,Z3105⟩⟩,⟨⟨Z678,Z4291,Z678,Z678⟩,⟨(R u32 Z1628 32),Z5343,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2403 48),(R (R Z6542 u41 41) u105 105),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3320,Z7588,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3555,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1021,Z4797,Z1021,Z1021⟩,⟨Z1846,Z5706,Z1846,Z1846⟩,⟨Z2669,(R (R Z6868 u41 41) u105 105),Z2669,Z2669⟩⟩,⟨⟨Z320,Z3797,Z320,Z320⟩,⟨(R u96 Z1238 96),Z5057,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u119 Z2017 119),Z6030,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u113 Z2930 113),Z7068,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z564,Z4047,Z564,Z564⟩,⟨Z1482,Z5207,Z1482,Z1482⟩,⟨(R u48 Z2261 48),Z6286,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3134,Z7294,Z3134,Z3134⟩⟩,⟨⟨Z739,Z4459,Z739,Z739⟩,⟨(R u96 Z1651 96),Z5370,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2436 112),Z6584,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3357,(R (R Z7613 u41 41) u105 105),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z178,Z3635,Z178,Z178⟩,⟨(R u85 Z1070 85),Z4887,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1869,Z5746,Z1869,Z1869⟩,⟨Z2742,(R Z6912 u74 74),Z2742,Z2742⟩⟩,⟨⟨(R Z352 u69 69),Z3845,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1324,Z5075,Z1324,Z1324⟩,⟨(R u112 Z2058 112),Z6098,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7136,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z617 u74 74),Z4131,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1535 32),Z5253,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2329,Z6342,Z2329,Z2329⟩,⟨(R u58 Z3165 58),(R (R Z7382 u41 41) u105 105),(R u58 Z3165 58),(R u58 Z3165 58)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4607,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1735 u2 2) u50 50),Z5474,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u112 Z2478 112),(R (R Z6636 u41 41) u105 105),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3417,(R Z7775 u37 37),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z249,Z3679,Z249,Z249⟩,⟨(R u85 Z1130 85),Z4927,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1955,Z5857,Z1955,Z1955⟩,⟨Z2776,Z6962,Z2776,Z2776⟩⟩,⟨⟨Z403,Z3869,Z403,Z403⟩,⟨Z1394,Z5124,Z1394,Z1394⟩,⟨(R (R Z2184 u74 74) u105 105),Z6149,(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,⟨Z3049,(R (R (R Z7181 u41 41) u74 74) u105 105),Z3049,Z3049⟩⟩,⟨⟨Z647,Z4191,Z647,Z647⟩,⟨(R u32 Z1578 32),Z5280,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2361 48),Z6414,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u119 Z3252 119),(R (R Z7473 u41 41) u105 105),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z922,Z4723,Z922,Z922⟩,⟨Z1765,Z5581,Z1765,Z1765⟩,⟨(R u113 Z2518 113),(R Z6723 u37 37),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3447,(R (R Z7826 u41 41) u105 105),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3506,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z990,Z4773,Z990,Z990⟩,⟨Z1819,Z5677,Z1819,Z1819⟩,⟨Z2645,Z6808,Z2645,Z2645⟩⟩,⟨⟨(R Z297 u69 69),Z3761,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u119 Z1193 119),Z4996,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1984,Z5978,Z1984,Z1984⟩,⟨(R u119 (R Z2837 u117 117) 119),(R Z7044 u74 74),(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3995,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1445 96),Z5183,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2236 u105 105),Z6238,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3113,(R (R Z7257 u37 37) u74 74),Z3113,Z3113⟩⟩,⟨⟨Z697,Z4315,Z697,Z697⟩,⟨(R u32 Z1633 32),Z5348,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2407 48),Z6562,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3324,Z7592,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z141,Z3561,Z141,Z141⟩,⟨Z1025,Z4831,Z1025,Z1025⟩,⟨Z1852,Z5714,Z1852,Z1852⟩,⟨Z2673,Z6888,Z2673,Z2673⟩⟩,⟨⟨(R Z326 u3 3),Z3810,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1245 96),Z5061,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u119 Z2022 119),Z6046,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u58 Z2962 58),(R Z7087 u37 37),(R u58 Z2962 58),(R u58 Z2962 58)⟩⟩,⟨⟨Z586,Z4067,Z586,Z586⟩,⟨(R u85 Z1501 85),Z5224,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2275 112),Z6294,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3143,(R (R Z7313 u41 41) u105 105),Z3143,Z3143⟩⟩,⟨⟨Z748,Z4507,Z748,Z748⟩,⟨(R u96 Z1655 96),Z5381,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2458 48),Z6600,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3375,(R (R Z7734 u41 41) u105 105),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z186,Z3642,Z186,Z186⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4905,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1920 u69 69) u117 117),Z5772,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2749,Z6922,Z2749,Z2749⟩⟩,⟨⟨Z365,Z3850,Z365,Z365⟩,⟨(R (R (R Z1356 u74 74) u89 89) u122 122),Z5089,(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R (R Z1356 u74 74) u89 89) u122 122)⟩,⟨(R u112 Z2067 112),Z6114,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3029,Z7144,Z3029,Z3029⟩⟩,⟨⟨Z622,Z4147,Z622,Z622⟩,⟨(R u96 Z1549 96),Z5258,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2341,Z6350,Z2341,Z2341⟩,⟨Z3182,(R (R Z7416 u41 41) u105 105),Z3182,Z3182⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4639,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1750,Z5520,Z1750,Z1750⟩,⟨(R u112 Z2482 112),(R (R Z6650 u41 41) u105 105),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3424,(R (R Z7781 u41 41) u105 105),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z261,Z3708,Z261,Z261⟩,⟨Z1148,Z4932,Z1148,Z1148⟩,⟨Z1959,Z5870,Z1959,Z1959⟩,⟨Z2780,Z6970,Z2780,Z2780⟩⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),Z3875,(R (R (R Z455 u74 74) u89 89) u105 105),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,⟨Z1406,Z5138,Z1406,Z1406⟩,⟨(R (R Z2188 u74 74) u122 122),Z6164,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R u58 Z3054 58),(R Z7202 u74 74),(R u58 Z3054 58),(R u58 Z3054 58)⟩⟩,⟨⟨Z656,Z4212,Z656,Z656⟩,⟨(R u32 Z1582 32),Z5298,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2375 112),(R (R Z6422 u41 41) u105 105),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3264,(R (R Z7524 u41 41) u105 105),Z3264,Z3264⟩⟩,⟨⟨(R Z932 u81 81),Z4735,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5601,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u113 Z2552 113),(R (R Z6741 u41 41) u105 105),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3515,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z999,Z4779,Z999,Z999⟩,⟨Z1828,Z5692,Z1828,Z1828⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6841 u41 41) u105 105),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z303,Z3765,Z303,Z303⟩,⟨(R u32 Z1216 32),Z5014,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2002 u55 55),(R Z5998 u37 37),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R Z2864 u55 55),(R Z7048 u74 74),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z550,Z4011,Z550,Z550⟩,⟨(R u96 Z1452 96),Z5194,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2240,Z6258,Z2240,Z2240⟩,⟨Z3120,(R (R Z7266 u37 37) u74 74),Z3120,Z3120⟩⟩,⟨⟨(R Z720 u74 74),Z4355,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1643 96),Z5355,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2428 112),(R Z6572 u37 37),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3328,Z7603,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z161,Z3615,Z161,Z161⟩,⟨Z1031,Z4846,Z1031,Z1031⟩,⟨Z1858,Z5732,Z1858,Z1858⟩,⟨Z2677,(R (R Z6894 u41 41) u105 105),Z2677,Z2677⟩⟩,⟨⟨Z336,Z3823,Z336,Z336⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z5065,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨(R u48 Z2039 48),Z6064,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u58 (R (R Z2971 u50 50) u57 57) 58),(R Z7099 u37 37),(R u58 (R (R Z2971 u50 50) u57 57) 58),(R u58 (R (R Z2971 u50 50) u57 57) 58)⟩⟩,⟨⟨Z599,Z4095,Z599,Z599⟩,⟨(R Z1515 u89 89),Z5236,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2285 112),Z6314,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3152 u117 117),(R (R Z7363 u41 41) u105 105),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z767,Z4536,Z767,Z767⟩,⟨Z1659,Z5411,Z1659,Z1659⟩,⟨(R u48 Z2468 48),(R (R (R Z6604 u37 37) u41 41) u105 105),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3384,(R Z7746 u37 37),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z190,Z3651,Z190,Z190⟩,⟨Z1121,Z4916,Z1121,Z1121⟩,⟨Z1943,Z5785,Z1943,Z1943⟩,⟨(R Z2756 u50 50),Z6933,(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨Z375,Z3855,Z375,Z375⟩,⟨Z1360,Z5104,Z1360,Z1360⟩,⟨(R u112 Z2074 112),Z6132,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3034,(R Z7150 u37 37),Z3034,Z3034⟩⟩,⟨⟨Z632,Z4163,Z632,Z632⟩,⟨(R u96 Z1559 96),Z5262,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2345,Z6368,Z2345,Z2345⟩,⟨Z3208,(R (R Z7454 u41 41) u105 105),Z3208,Z3208⟩⟩,⟨⟨Z883,Z4663,Z883,Z883⟩,⟨Z1754,Z5537,Z1754,Z1754⟩,⟨(R u112 Z2487 112),Z6668,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3433,(R (R (R Z7802 u37 37) u41 41) u105 105),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3721,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R Z1173 u55 55),Z4942,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1966,Z5879,Z1966,Z1966⟩,⟨(R Z2784 u117 117),(R Z7001 u37 37),(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨Z478,Z3879,Z478,Z478⟩,⟨(R Z1410 u89 89),Z5142,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2208,(R Z6178 u74 74),Z2208,Z2208⟩,⟨(R u58 Z3067 58),(R Z7209 u74 74),(R u58 Z3067 58),(R u58 Z3067 58)⟩⟩,⟨⟨(R Z665 u69 69),Z4247,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1602 96),Z5305,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2385 112),Z6430,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z7539 u37 37) u41 41) u105 105),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4742,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1798,Z5634,Z1798,Z1798⟩,⟨(R Z2574 u122 122),(R Z6751 u74 74),(R Z2574 u122 122),(R Z2574 u122 122)⟩,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3495,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨Z968,Z4751,Z968,Z968⟩,⟨Z1810,Z5658,Z1810,Z1810⟩,⟨(R u119 (R u113 Z2612 113) 119),(R Z6758 u74 74),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨Z288,Z3737,Z288,Z288⟩,⟨(R u85 Z1185 85),Z4973,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1971,Z5954,Z1971,Z1971⟩,⟨(R u119 Z2830 119),(R Z7014 u37 37),(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨Z518,Z3885,Z518,Z518⟩,⟨(R u32 Z1420 32),Z5147,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2213 u41 41),(R Z6198 u74 74),(R Z2213 u41 41),(R Z2213 u41 41)⟩,⟨(R Z3101 u122 122),(R Z7221 u74 74),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z671,Z4275,Z671,Z671⟩,⟨(R u96 Z1607 96),Z5339,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2390 112),Z6448,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3317,(R (R Z7547 u41 41) u105 105),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3536,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1017,Z4790,Z1017,Z1017⟩,⟨Z1842,Z5700,Z1842,Z1842⟩,⟨Z2666,(R (R Z6863 u41 41) u105 105),Z2666,Z2666⟩⟩,⟨⟨Z314,Z3774,Z314,Z314⟩,⟨(R u96 Z1232 96),Z5036,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2014,Z6022,Z2014,Z2014⟩,⟨(R u119 Z2872 119),(R Z7060 u37 37),(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z561,Z4035,Z561,Z561⟩,⟨(R u25 Z1472 25),Z5202,(R u25 Z1472 25),(R u25 Z1472 25)⟩,⟨(R u48 Z2249 48),Z6270,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3130 u57 57),(R (R (R Z7273 u41 41) u74 74) u105 105),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z736,Z4411,Z736,Z736⟩,⟨(R u96 Z1648 96),Z5365,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2433 112),Z6578,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3351,(R Z7610 u37 37),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z173,Z3620,Z173,Z173⟩,⟨Z1039,Z4863,Z1039,Z1039⟩,⟨Z1866,Z5743,Z1866,Z1866⟩,⟨(R (R (R Z2705 u21 21) u37 37) u55 55),(R Z6908 u74 74),(R (R (R Z2705 u21 21) u37 37) u55 55),(R (R (R Z2705 u21 21) u37 37) u55 55)⟩⟩,⟨⟨(R Z348 u69 69),Z3831,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u25 Z1315 25),Z5070,(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨(R u48 Z2048 48),Z6078,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3018,Z7131,Z3018,Z3018⟩⟩,⟨⟨(R Z613 u74 74),Z4123,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1531 32),Z5247,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2311,Z6326,Z2311,Z2311⟩,⟨Z3158,(R (R Z7377 u41 41) u105 105),Z3158,Z3158⟩⟩,⟨⟨Z774,Z4583,Z774,Z774⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5448,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2475 112),(R (R Z6630 u41 41) u105 105),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3397,(R (R Z7753 u41 41) u105 105),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3672,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u85 Z1127 85),Z4924,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1951,Z5852,Z1951,Z1951⟩,⟨Z2773,Z6954,Z2773,Z2773⟩⟩,⟨⟨Z391,Z3863,Z391,Z391⟩,⟨(R u25 Z1376 25),Z5117,(R u25 Z1376 25),(R u25 Z1376 25)⟩,⟨(R u58 Z2156 58),(R (R Z6142 u41 41) u105 105),(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨Z3046,(R (R Z7157 u41 41) u105 105),Z3046,Z3046⟩⟩,⟨⟨(R Z640 u9 9),Z4179,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1575 32),Z5267,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2352 48),Z6394,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3235 u55 55),(R (R Z7468 u41 41) u105 105),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4703,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1761,Z5573,Z1761,Z1761⟩,⟨(R u113 Z2509 113),Z6712,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3443,(R (R Z7821 u41 41) u105 105),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3501,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z986 u81 81),Z4763,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1815,Z5668,Z1815,Z1815⟩,⟨(R u113 Z2616 113),(R (R Z6786 u41 41) u105 105),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z294 u69 69),Z3758,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z4985,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨Z1975,Z5970,Z1975,Z1975⟩,⟨(R u119 (R Z2834 u117 117) 119),(R (R Z7021 u41 41) u105 105),(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3983,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1432 32),Z5172,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2232,(R Z6210 u74 74),Z2232,Z2232⟩,⟨Z3107,(R Z7251 u74 74),Z3107,Z3107⟩⟩,⟨⟨Z679,Z4299,Z679,Z679⟩,⟨(R u32 Z1629 32),Z5344,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2404 48),(R (R Z6544 u41 41) u105 105),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3321,(R Z7589 u37 37),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3557,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1022,Z4814,Z1022,Z1022⟩,⟨Z1847,Z5707,Z1847,Z1847⟩,⟨Z2670,Z6869,Z2670,Z2670⟩⟩,⟨⟨(R Z321 u3 3),Z3799,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u96 Z1241 96),Z5058,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2018,(R Z6034 u74 74),Z2018,Z2018⟩,⟨(R (R (R Z2942 u89 89) u105 105) u122 122),Z7069,(R (R (R Z2942 u89 89) u105 105) u122 122),(R (R (R Z2942 u89 89) u105 105) u122 122)⟩⟩,⟨⟨Z565,Z4051,Z565,Z565⟩,⟨(R u25 Z1485 25),Z5211,(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨(R u112 Z2269 112),Z6288,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3137,(R (R Z7300 u41 41) u105 105),Z3137,Z3137⟩⟩,⟨⟨Z740,Z4463,Z740,Z740⟩,⟨(R u96 Z1652 96),Z5375,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2437 112),Z6594,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3359,(R (R Z7616 u41 41) u105 105),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z180,Z3637,Z180,Z180⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4901,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1870,Z5747,Z1870,Z1870⟩,⟨Z2743,(R Z6915 u74 74),Z2743,Z2743⟩⟩,⟨⟨Z353,Z3847,Z353,Z353⟩,⟨(R u58 Z1327 58),Z5077,(R u58 Z1327 58),(R u58 Z1327 58)⟩,⟨(R u112 Z2061 112),(R Z6102 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7137 u37 37),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z618,Z4135,Z618,Z618⟩,⟨(R u96 Z1546 96),Z5254,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2330,Z6344,Z2330,Z2330⟩,⟨Z3167,(R (R Z7404 u41 41) u105 105),Z3167,Z3167⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4611,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1736 u2 2) u50 50),Z5511,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2479 112),(R (R Z6645 u41 41) u105 105),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3418,(R (R Z7776 u41 41) u105 105),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z255,Z3680,Z255,Z255⟩,⟨(R u85 Z1131 85),Z4929,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1956,Z5867,Z1956,Z1956⟩,⟨Z2777,(R Z6963 u37 37),Z2777,Z2777⟩⟩,⟨⟨Z404,Z3870,Z404,Z404⟩,⟨Z1395,Z5127,Z1395,Z1395⟩,⟨(R (R (R Z2185 u74 74) u105 105) u122 122),Z6150,(R (R (R Z2185 u74 74) u105 105) u122 122),(R (R (R Z2185 u74 74) u105 105) u122 122)⟩,⟨Z3050,(R Z7182 u74 74),Z3050,Z3050⟩⟩,⟨⟨Z650,Z4199,Z650,Z650⟩,⟨(R u32 Z1579 32),Z5287,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2362 48),Z6416,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u119 Z3254 119),Z7491,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z927,Z4727,Z927,Z927⟩,⟨Z1770,Z5585,Z1770,Z1770⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R Z6724 u41 41) u105 105),(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,⟨Z3452,(R (R Z7832 u41 41) u105 105),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3510,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z991,Z4774,Z991,Z991⟩,⟨Z1820,Z5681,Z1820,Z1820⟩,⟨Z2646,(R Z6810 u37 37),Z2646,Z2646⟩⟩,⟨⟨(R Z298 u69 69),Z3762,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u32 Z1209 32),Z4997,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1995,Z5990,Z1995,Z1995⟩,⟨(R u119 (R Z2839 u117 117) 119),(R (R Z7045 u37 37) u74 74),(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨Z539,Z3999,Z539,Z539⟩,⟨(R u96 Z1446 96),Z5184,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2237 u105 105),Z6242,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3114,(R (R (R Z7258 u41 41) u74 74) u105 105),Z3114,Z3114⟩⟩,⟨⟨Z706,Z4331,Z706,Z706⟩,⟨(R u32 Z1636 32),Z5349,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2409 48),Z6564,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3325,Z7595,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z158,Z3593,Z158,Z158⟩,⟨Z1027,Z4839,Z1027,Z1027⟩,⟨Z1854,Z5720,Z1854,Z1854⟩,⟨Z2674,Z6891,Z2674,Z2674⟩⟩,⟨⟨Z332,Z3813,Z332,Z332⟩,⟨(R u96 Z1247 96),Z5062,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2025,Z6048,Z2025,Z2025⟩,⟨(R u58 Z2965 58),(R (R Z7088 u41 41) u105 105),(R u58 Z2965 58),(R u58 Z2965 58)⟩⟩,⟨⟨Z588,Z4083,Z588,Z588⟩,⟨(R u85 Z1506 85),Z5229,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2279 112),Z6298,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3144,(R Z7324 u37 37),Z3144,Z3144⟩⟩,⟨⟨Z749,Z4519,Z749,Z749⟩,⟨(R u96 Z1656 96),Z5395,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2461 48),(R (R (R Z6601 u37 37) u41 41) u105 105),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3376,(R (R (R Z7741 u37 37) u41 41) u105 105),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z187,Z3644,Z187,Z187⟩,⟨Z1095,Z4910,Z1095,Z1095⟩,⟨(R (R Z1922 u69 69) u117 117),Z5775,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2750,(R Z6924 u37 37),Z2750,Z2750⟩⟩,⟨⟨Z366,Z3852,Z366,Z366⟩,⟨(R (R (R Z1357 u74 74) u89 89) u122 122),Z5091,(R (R (R Z1357 u74 74) u89 89) u122 122),(R (R (R Z1357 u74 74) u89 89) u122 122)⟩,⟨(R u112 Z2070 112),Z6118,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3030,(R (R (R Z7145 u37 37) u41 41) u105 105),Z3030,Z3030⟩⟩,⟨⟨Z626,Z4151,Z626,Z626⟩,⟨(R u96 Z1556 96),Z5259,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2342 u105 105),Z6362,(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨(R Z3205 u122 122),Z7417,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4643,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1751,Z5524,Z1751,Z1751⟩,⟨(R u112 Z2483 112),(R (R Z6652 u41 41) u105 105),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3427,(R (R (R Z7797 u37 37) u41 41) u105 105),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z262,Z3716,Z262,Z262⟩,⟨Z1154,Z4935,Z1154,Z1154⟩,⟨Z1960,Z5871,Z1960,Z1960⟩,⟨(R Z2781 u117 117),(R Z6993 u37 37),(R Z2781 u117 117),(R Z2781 u117 117)⟩⟩,⟨⟨Z471,Z3876,Z471,Z471⟩,⟨(R Z1407 u89 89),Z5139,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2189,Z6166,Z2189,Z2189⟩,⟨(R u58 Z3055 58),(R Z7205 u74 74),(R u58 Z3055 58),(R u58 Z3055 58)⟩⟩,⟨⟨Z657,Z4227,Z657,Z657⟩,⟨(R u96 Z1599 96),Z5301,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2376 112),(R (R Z6424 u41 41) u105 105),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7525,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z933 u81 81),Z4737,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5603,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u113 Z2554 113),Z6743,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3528,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1001,Z4786,Z1001,Z1001⟩,⟨Z1830,Z5693,Z1830,Z1830⟩,⟨(R (R Z2651 u50 50) u51 51),Z6842,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z304,Z3767,Z304,Z304⟩,⟨(R u32 Z1218 32),Z5015,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2004,(R (R Z6002 u41 41) u105 105),Z2004,Z2004⟩,⟨(R Z2865 u55 55),(R Z7051 u74 74),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z551,Z4015,Z551,Z551⟩,⟨(R u96 Z1456 96),Z5195,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2241 u105 105),Z6260,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3121,(R (R Z7267 u37 37) u74 74),Z3121,Z3121⟩⟩,⟨⟨Z721,Z4359,Z721,Z721⟩,⟨(R u96 Z1644 96),Z5357,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2429 112),(R (R Z6573 u41 41) u105 105),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3333,Z7604,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3616,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1035,Z4854,Z1035,Z1035⟩,⟨Z1859,Z5733,Z1859,Z1859⟩,⟨Z2678,Z6895,Z2678,Z2678⟩⟩,⟨⟨Z344,Z3826,Z344,Z344⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z5066,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨(R u48 Z2041 48),Z6066,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2999,(R (R Z7100 u41 41) u105 105),Z2999,Z2999⟩⟩,⟨⟨Z600,Z4099,Z600,Z600⟩,⟨(R u32 Z1520 32),Z5237,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2286 112),Z6316,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3153 u117 117),(R (R (R Z7370 u37 37) u41 41) u105 105),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z768,Z4563,Z768,Z768⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5413,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2471 48),(R Z6606 u37 37),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3385,(R Z7747 u37 37),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z191,Z3654,Z191,Z191⟩,⟨(R u85 Z1122 85),Z4919,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z1945 u37 37),Z5787,(R Z1945 u37 37),(R Z1945 u37 37)⟩,⟨(R Z2757 u50 50),Z6936,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z377,Z3857,Z377,Z377⟩,⟨(R u25 Z1362 25),Z5105,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨(R u112 Z2076 112),Z6134,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3035,(R Z7151 u37 37),Z3035,Z3035⟩⟩,⟨⟨Z633,Z4167,Z633,Z633⟩,⟨(R u96 Z1560 96),Z5263,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2348,(R Z6370 u37 37),Z2348,Z2348⟩,⟨(R Z3210 u122 122),(R (R (R Z7461 u37 37) u41 41) u105 105),(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨Z894,Z4667,Z894,Z894⟩,⟨Z1755,Z5540,Z1755,Z1755⟩,⟨(R u49 Z2500 49),Z6672,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3434,(R Z7806 u37 37),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3722,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u85 Z1175 85),Z4943,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1967,Z5883,Z1967,Z1967⟩,⟨(R Z2785 u117 117),(R (R Z7002 u41 41) u105 105),(R Z2785 u117 117),(R Z2785 u117 117)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3880,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1411,Z5143,Z1411,Z1411⟩,⟨Z2209,(R Z6180 u74 74),Z2209,Z2209⟩,⟨Z3077,(R Z7217 u74 74),Z3077,Z3077⟩⟩,⟨⟨(R Z666 u69 69),Z4255,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1603 96),Z5306,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2386 112),Z6432,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7541 u37 37),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4743,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1799,Z5636,Z1799,Z1799⟩,⟨(R u119 (R u113 Z2602 113) 119),(R Z6754 u74 74),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3496,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z983 u81 81),Z4755,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1812,Z5660,Z1812,Z1812⟩,⟨(R u119 (R u113 Z2613 113) 119),(R Z6762 u74 74),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨Z289,Z3738,Z289,Z289⟩,⟨(R u85 Z1186 85),Z4979,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1972,Z5958,Z1972,Z1972⟩,⟨(R u119 Z2831 119),(R (R Z7016 u41 41) u105 105),(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨Z519,Z3886,Z519,Z519⟩,⟨(R u32 Z1425 32),Z5152,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2223,(R (R Z6202 u37 37) u74 74),Z2223,Z2223⟩,⟨Z3103,(R Z7248 u74 74),Z3103,Z3103⟩⟩,⟨⟨Z676,Z4279,Z676,Z676⟩,⟨(R u96 Z1608 96),Z5340,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2401,Z6534,Z2401,Z2401⟩,⟨Z3318,(R (R Z7550 u41 41) u105 105),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3542,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1018,Z4793,Z1018,Z1018⟩,⟨Z1844,Z5702,Z1844,Z1844⟩,⟨Z2667,(R (R Z6864 u41 41) u105 105),Z2667,Z2667⟩⟩,⟨⟨Z315,Z3793,Z315,Z315⟩,⟨(R u96 Z1235 96),Z5037,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u119 Z2015 119),Z6024,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 Z2876 119),(R (R Z7061 u41 41) u105 105),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z562,Z4039,Z562,Z562⟩,⟨(R u25 Z1473 25),Z5203,(R u25 Z1473 25),(R u25 Z1473 25)⟩,⟨(R u48 Z2255 48),Z6272,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3131 u57 57),(R (R (R Z7276 u41 41) u74 74) u105 105),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z737,Z4415,Z737,Z737⟩,⟨(R u96 Z1649 96),Z5368,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2434 112),Z6580,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3352,(R Z7611 u37 37),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z175,Z3632,Z175,Z175⟩,⟨Z1040,Z4866,Z1040,Z1040⟩,⟨Z1867,Z5744,Z1867,Z1867⟩,⟨Z2734,(R (R Z6909 u37 37) u74 74),Z2734,Z2734⟩⟩,⟨⟨(R Z349 u69 69),Z3832,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u58 (R u25 Z1316 25) 58),Z5071,(R u58 (R u25 Z1316 25) 58),(R u58 (R u25 Z1316 25) 58)⟩,⟨(R u48 Z2050 48),Z6082,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7132,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z614 u74 74),Z4124,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1533 32),Z5248,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R (R Z2316 u37 37) u41 41),Z6328,(R (R Z2316 u37 37) u41 41),(R (R Z2316 u37 37) u41 41)⟩,⟨(R u58 Z3163 58),(R (R Z7378 u41 41) u105 105),(R u58 Z3163 58),(R u58 Z3163 58)⟩⟩,⟨⟨Z775,Z4587,Z775,Z775⟩,⟨Z1712,Z5451,Z1712,Z1712⟩,⟨(R u112 Z2476 112),(R (R Z6632 u41 41) u105 105),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3399,(R (R (R Z7769 u37 37) u41 41) u105 105),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3675,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u85 Z1128 85),Z4925,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1953,Z5855,Z1953,Z1953⟩,⟨Z2774,Z6958,Z2774,Z2774⟩⟩,⟨⟨Z400,Z3866,Z400,Z400⟩,⟨Z1377,Z5120,Z1377,Z1377⟩,⟨(R Z2158 u41 41),(R (R Z6144 u41 41) u105 105),(R Z2158 u41 41),(R Z2158 u41 41)⟩,⟨Z3047,Z7161,Z3047,Z3047⟩⟩,⟨⟨(R Z643 u9 9),Z4183,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1576 32),Z5271,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2359 48),Z6396,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R Z3236 u55 55),(R (R Z7469 u41 41) u105 105),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z920,Z4711,Z920,Z920⟩,⟨Z1762,Z5574,Z1762,Z1762⟩,⟨(R u113 Z2512 113),Z6721,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3445,(R (R Z7822 u41 41) u105 105),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3503,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R Z988 u81 81),Z4768,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1817,Z5669,Z1817,Z1817⟩,⟨(R u113 Z2617 113),Z6796,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z295 u69 69),Z3759,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z4988,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨Z1976,Z5974,Z1976,Z1976⟩,⟨(R u119 (R Z2835 u117 117) 119),(R Z7040 u74 74),(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3987,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1440 96),Z5173,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2233,(R Z6226 u74 74),Z2233,Z2233⟩,⟨Z3108,(R Z7255 u74 74),Z3108,Z3108⟩⟩,⟨⟨Z688,Z4303,Z688,Z688⟩,⟨(R u32 Z1631 32),Z5345,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2405 48),Z6546,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3322,(R (R Z7590 u41 41) u105 105),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3559,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1023,Z4816,Z1023,Z1023⟩,⟨Z1848,Z5712,Z1848,Z1848⟩,⟨Z2671,(R Z6884 u74 74),Z2671,Z2671⟩⟩,⟨⟨(R Z322 u3 3),Z3800,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u96 Z1242 96),Z5059,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u119 Z2019 119),Z6038,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u58 Z2958 58),Z7072,(R u58 Z2958 58),(R u58 Z2958 58)⟩⟩,⟨⟨Z567,Z4055,Z567,Z567⟩,⟨(R Z1490 u21 21),Z5217,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2273 112),Z6290,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3138,Z7305,Z3138,Z3138⟩⟩,⟨⟨Z741,Z4475,Z741,Z741⟩,⟨(R u96 Z1653 96),Z5376,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2456 48),Z6596,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3372,(R (R Z7617 u41 41) u105 105),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z181,Z3639,Z181,Z181⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4903,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1899,Z5752,Z1899,Z1899⟩,⟨Z2744,(R Z6916 u74 74),Z2744,Z2744⟩⟩,⟨⟨Z354,Z3848,Z354,Z354⟩,⟨(R (R Z1354 u74 74) u89 89),Z5078,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u112 Z2064 112),Z6106,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3026,(R (R Z7138 u41 41) u105 105),Z3026,Z3026⟩⟩,⟨⟨Z620,Z4139,Z620,Z620⟩,⟨(R u96 Z1547 96),Z5255,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2335,Z6346,Z2335,Z2335⟩,⟨(R u58 Z3175 58),Z7414,(R u58 Z3175 58),(R u58 Z3175 58)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4615,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1737 u2 2) u50 50),Z5516,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2480 112),(R (R Z6646 u41 41) u105 105),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3420,(R (R Z7777 u41 41) u105 105),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z256,Z3684,Z256,Z256⟩,⟨Z1140,Z4930,Z1140,Z1140⟩,⟨Z1957,Z5868,Z1957,Z1957⟩,⟨Z2778,(R (R Z6964 u41 41) u105 105),Z2778,Z2778⟩⟩,⟨⟨Z405,Z3873,Z405,Z405⟩,⟨Z1403,Z5133,Z1403,Z1403⟩,⟨(R (R (R Z2186 u74 74) u105 105) u122 122),Z6151,(R (R (R Z2186 u74 74) u105 105) u122 122),(R (R (R Z2186 u74 74) u105 105) u122 122)⟩,⟨Z3051,(R (R Z7194 u37 37) u74 74),Z3051,Z3051⟩⟩,⟨⟨Z651,Z4207,Z651,Z651⟩,⟨(R u32 Z1580 32),Z5292,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2363 48),(R Z6418 u37 37),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u119 Z3255 119),(R Z7493 u37 37),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R Z930 u81 81),Z4731,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1786 u51 51),Z5591,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u113 Z2549 113),Z6735,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3512,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z992,Z4776,Z992,Z992⟩,⟨Z1821,Z5684,Z1821,Z1821⟩,⟨Z2647,(R (R Z6811 u41 41) u105 105),Z2647,Z2647⟩⟩,⟨⟨Z300,Z3763,Z300,Z300⟩,⟨(R u32 Z1210 32),Z4999,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z1998 u37 37) u55 55),Z5994,(R (R Z1998 u37 37) u55 55),(R (R Z1998 u37 37) u55 55)⟩,⟨Z2840,(R (R (R Z7046 u41 41) u74 74) u105 105),Z2840,Z2840⟩⟩,⟨⟨Z541,Z4003,Z541,Z541⟩,⟨(R u96 Z1450 96),Z5185,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2238 u105 105),Z6244,(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨Z3115,(R Z7259 u74 74),Z3115,Z3115⟩⟩,⟨⟨(R Z718 u74 74),Z4335,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u32 Z1640 32),Z5350,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2410 48),Z6566,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3326,(R (R Z7598 u41 41) u105 105),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z159,Z3613,Z159,Z159⟩,⟨Z1029,Z4841,Z1029,Z1029⟩,⟨Z1856,Z5727,Z1856,Z1856⟩,⟨Z2675,Z6892,Z2675,Z2675⟩⟩,⟨⟨Z333,Z3814,Z333,Z333⟩,⟨(R u25 Z1255 25),Z5063,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R u48 Z2032 48),Z6050,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u58 (R (R Z2968 u50 50) u57 57) 58),Z7097,(R u58 (R (R Z2968 u50 50) u57 57) 58),(R u58 (R (R Z2968 u50 50) u57 57) 58)⟩⟩,⟨⟨Z590,Z4087,Z590,Z590⟩,⟨(R u85 Z1507 85),Z5230,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2280 112),Z6300,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3147,(R (R Z7325 u41 41) u105 105),Z3147,Z3147⟩⟩,⟨⟨Z761,Z4523,Z761,Z761⟩,⟨(R u96 Z1657 96),Z5404,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2462 48),(R (R (R Z6602 u37 37) u41 41) u105 105),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3378,(R Z7742 u37 37),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z188,Z3645,Z188,Z188⟩,⟨Z1114,Z4911,Z1114,Z1114⟩,⟨(R (R Z1923 u69 69) u117 117),Z5776,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2754,(R (R Z6925 u41 41) u105 105),Z2754,Z2754⟩⟩,⟨⟨Z372,Z3853,Z372,Z372⟩,⟨(R (R (R Z1358 u74 74) u89 89) u122 122),Z5097,(R (R (R Z1358 u74 74) u89 89) u122 122),(R (R (R Z1358 u74 74) u89 89) u122 122)⟩,⟨(R u112 Z2071 112),Z6120,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3031,(R Z7146 u37 37),Z3031,Z3031⟩⟩,⟨⟨Z627,Z4155,Z627,Z627⟩,⟨(R u96 Z1557 96),Z5260,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2343 u105 105),Z6364,(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨(R Z3206 u122 122),Z7421,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4647,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1752,Z5526,Z1752,Z1752⟩,⟨(R u112 Z2484 112),Z6654,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3428,(R (R (R Z7798 u37 37) u41 41) u105 105),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z263,Z3718,Z263,Z263⟩,⟨Z1165,Z4939,Z1165,Z1165⟩,⟨Z1962,Z5872,Z1962,Z1962⟩,⟨(R Z2782 u117 117),(R (R Z6994 u41 41) u105 105),(R Z2782 u117 117),(R Z2782 u117 117)⟩⟩,⟨⟨Z472,Z3877,Z472,Z472⟩,⟨(R Z1408 u89 89),Z5140,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2197,(R Z6170 u74 74),Z2197,Z2197⟩,⟨(R u58 Z3056 58),(R (R Z7207 u37 37) u74 74),(R u58 Z3056 58),(R u58 Z3056 58)⟩⟩,⟨⟨Z660,Z4235,Z660,Z660⟩,⟨(R u96 Z1600 96),Z5303,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2377 112),Z6426,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7531 u37 37),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z934 u81 81),Z4739,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5618,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u113 Z2555 113),Z6747,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3531,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1005,Z4787,Z1005,Z1005⟩,⟨Z1832,Z5694,Z1832,Z1832⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6849 u41 41) u105 105),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z308,Z3769,Z308,Z308⟩,⟨(R u32 Z1219 32),Z5025,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u119 Z2006 119),(R (R Z6004 u41 41) u105 105),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2866,(R Z7052 u74 74),Z2866,Z2866⟩⟩,⟨⟨Z554,Z4023,Z554,Z554⟩,⟨(R u96 Z1457 96),Z5196,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2242,(R Z6262 u37 37),Z2242,Z2242⟩,⟨Z3125,(R (R Z7270 u37 37) u74 74),Z3125,Z3125⟩⟩,⟨⟨(R Z723 u74 74),Z4363,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1645 96),Z5359,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2430 112),(R (R Z6574 u41 41) u105 105),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3335,(R (R (R Z7605 u37 37) u41 41) u105 105),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3617,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1036,Z4859,Z1036,Z1036⟩,⟨Z1860,Z5738,Z1860,Z1860⟩,⟨Z2679,(R Z6901 u74 74),Z2679,Z2679⟩⟩,⟨⟨Z345,Z3827,Z345,Z345⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z5067,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨(R u48 Z2044 48),(R Z6070 u37 37),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3005,Z7106,Z3005,Z3005⟩⟩,⟨⟨Z601,Z4103,Z601,Z601⟩,⟨(R u32 Z1521 32),Z5240,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2287 112),(R Z6318 u37 37),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3155 u117 117),(R Z7371 u37 37),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z771,Z4571,Z771,Z771⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5414,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2472 112),(R Z6622 u37 37),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3392,(R (R Z7748 u41 41) u105 105),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z192,Z3656,Z192,Z192⟩,⟨(R u85 Z1124 85),Z4920,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z1946 u37 37),Z5838,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨(R Z2759 u50 50),(R Z6938 u37 37),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z378,Z3860,Z378,Z378⟩,⟨(R u25 Z1371 25),Z5110,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨Z2136,Z6136,Z2136,Z2136⟩,⟨Z3038,(R (R Z7152 u41 41) u105 105),Z3038,Z3038⟩⟩,⟨⟨Z634,Z4171,Z634,Z634⟩,⟨(R u96 Z1561 96),Z5264,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2349 48),(R (R Z6374 u41 41) u105 105),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3211,(R Z7462 u37 37),Z3211,Z3211⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4687,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1756,Z5541,Z1756,Z1756⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z6684,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,⟨Z3436,(R Z7810 u37 37),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3724,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u85 Z1177 85),Z4946,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1968,(R Z5887 u74 74),Z1968,Z1968⟩,⟨(R u119 Z2821 119),Z7003,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3881,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R Z1412 u89 89),Z5144,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R Z2210 u41 41),(R Z6182 u74 74),(R Z2210 u41 41),(R Z2210 u41 41)⟩,⟨Z3086,(R Z7218 u74 74),Z3086,Z3086⟩⟩,⟨⟨(R Z668 u69 69),Z4259,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1604 96),Z5335,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2387 112),Z6442,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7544 u37 37),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4744,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1800,Z5649,Z1800,Z1800⟩,⟨(R u113 Z2603 113),(R Z6755 u74 74),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3498,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z984 u81 81),Z4757,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1813,Z5661,Z1813,Z1813⟩,⟨(R u119 (R u113 Z2614 113) 119),(R (R Z6772 u41 41) u105 105),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨Z292,Z3741,Z292,Z292⟩,⟨(R u119 (R u85 Z1187 85) 119),Z4981,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨Z1973,(R Z5962 u74 74),Z1973,Z1973⟩,⟨(R u119 Z2832 119),(R (R Z7017 u41 41) u105 105),(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨Z522,Z3975,Z522,Z522⟩,⟨(R u32 Z1430 32),Z5160,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2224,(R (R (R Z6206 u41 41) u74 74) u105 105),Z2224,Z2224⟩,⟨(R Z3104 u122 122),(R (R Z7249 u37 37) u74 74),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z677,Z4283,Z677,Z677⟩,⟨(R u32 Z1627 32),Z5342,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2402 48),Z6536,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3319,(R (R Z7551 u41 41) u105 105),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3553,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1019,Z4794,Z1019,Z1019⟩,⟨Z1845,Z5705,Z1845,Z1845⟩,⟨Z2668,(R (R Z6867 u41 41) u105 105),Z2668,Z2668⟩⟩,⟨⟨Z316,Z3794,Z316,Z316⟩,⟨(R u96 Z1236 96),Z5040,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2016,Z6026,Z2016,Z2016⟩,⟨Z2892,Z7063,Z2892,Z2892⟩⟩,⟨⟨Z563,Z4043,Z563,Z563⟩,⟨Z1476,Z5206,Z1476,Z1476⟩,⟨(R u48 Z2260 48),Z6274,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3132,(R (R (R Z7277 u41 41) u74 74) u105 105),Z3132,Z3132⟩⟩,⟨⟨Z738,Z4431,Z738,Z738⟩,⟨(R u96 Z1650 96),Z5369,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2435 112),Z6582,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3353,(R (R Z7612 u41 41) u105 105),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z177,Z3633,Z177,Z177⟩,⟨Z1041,Z4867,Z1041,Z1041⟩,⟨Z1868,Z5745,Z1868,Z1868⟩,⟨Z2736,(R (R (R Z6910 u41 41) u74 74) u105 105),Z2736,Z2736⟩⟩,⟨⟨(R Z350 u69 69),Z3842,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u58 (R u25 Z1317 25) 58),Z5072,(R u58 (R u25 Z1317 25) 58),(R u58 (R u25 Z1317 25) 58)⟩,⟨Z2053,Z6094,Z2053,Z2053⟩,⟨(R (R Z3021 u51 51) u57 57),Z7135,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z616,Z4127,Z616,Z616⟩,⟨(R u32 Z1534 32),Z5252,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R (R Z2317 u37 37) u41 41),Z6330,(R (R Z2317 u37 37) u41 41),(R (R Z2317 u37 37) u41 41)⟩,⟨(R u58 Z3164 58),(R (R Z7381 u41 41) u105 105),(R u58 Z3164 58),(R u58 Z3164 58)⟩⟩,⟨⟨Z777,Z4596,Z777,Z777⟩,⟨(R Z1734 u2 2),Z5459,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u112 Z2477 112),(R (R Z6634 u41 41) u105 105),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3412,(R Z7771 u37 37),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z247,Z3677,Z247,Z247⟩,⟨(R u85 Z1129 85),Z4926,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1954,Z5856,Z1954,Z1954⟩,⟨Z2775,Z6961,Z2775,Z2775⟩⟩,⟨⟨Z401,Z3868,Z401,Z401⟩,⟨Z1380,Z5122,Z1380,Z1380⟩,⟨(R (R Z2183 u105 105) u122 122),Z6146,(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,⟨Z3048,(R (R Z7180 u37 37) u74 74),Z3048,Z3048⟩⟩,⟨⟨(R Z644 u9 9),Z4187,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1577 32),Z5272,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2360 48),Z6410,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u119 Z3248 119),(R (R Z7472 u41 41) u105 105),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z921,Z4715,Z921,Z921⟩,⟨Z1763,Z5576,Z1763,Z1763⟩,⟨(R u113 Z2513 113),Z6722,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3446,(R (R Z7825 u41 41) u105 105),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3505,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z989,Z4772,Z989,Z989⟩,⟨Z1818,Z5674,Z1818,Z1818⟩,⟨Z2628,(R (R Z6799 u41 41) u105 105),Z2628,Z2628⟩⟩,⟨⟨(R Z296 u69 69),Z3760,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u119 Z1192 119),Z4992,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1977,Z5976,Z1977,Z1977⟩,⟨(R u119 (R Z2836 u117 117) 119),(R Z7043 u74 74),(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3991,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1444 96),Z5178,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2235,(R Z6228 u74 74),Z2235,Z2235⟩,⟨Z3109,(R Z7256 u74 74),Z3109,Z3109⟩⟩,⟨⟨Z689,Z4307,Z689,Z689⟩,⟨(R u32 Z1632 32),Z5346,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2406 48),Z6548,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3323,Z7591,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3560,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1024,Z4828,Z1024,Z1024⟩,⟨Z1850,Z5713,Z1850,Z1850⟩,⟨Z2672,Z6887,Z2672,Z2672⟩⟩,⟨⟨(R Z323 u3 3),Z3801,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u96 Z1244 96),Z5060,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u119 Z2020 119),Z6042,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u58 Z2959 58),(R (R Z7075 u41 41) u105 105),(R u58 Z2959 58),(R u58 Z2959 58)⟩⟩,⟨⟨Z573,Z4059,Z573,Z573⟩,⟨(R u85 Z1500 85),Z5223,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2274 112),Z6292,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3141,(R Z7312 u37 37),Z3141,Z3141⟩⟩,⟨⟨Z747,Z4499,Z747,Z747⟩,⟨(R u96 Z1654 96),Z5380,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2457 48),Z6598,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3373,Z7618,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z182,Z3641,Z182,Z182⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4904,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1919 u69 69),Z5766,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2748,Z6919,Z2748,Z2748⟩⟩,⟨⟨Z359,Z3849,Z359,Z359⟩,⟨(R (R Z1355 u89 89) u122 122),Z5083,(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨(R u112 Z2065 112),Z6110,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3028,Z7140,Z3028,Z3028⟩⟩,⟨⟨Z621,Z4143,Z621,Z621⟩,⟨(R u96 Z1548 96),Z5256,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2336,Z6348,Z2336,Z2336⟩,⟨(R u58 Z3176 58),(R Z7415 u37 37),(R u58 Z3176 58),(R u58 Z3176 58)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4635,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1749,Z5519,Z1749,Z1749⟩,⟨(R u112 Z2481 112),(R (R Z6648 u41 41) u105 105),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3422,(R (R Z7780 u41 41) u105 105),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z257,Z3691,Z257,Z257⟩,⟨Z1147,Z4931,Z1147,Z1147⟩,⟨Z1958,Z5869,Z1958,Z1958⟩,⟨Z2779,Z6965,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z443 65),Z3874,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1404,Z5135,Z1404,Z1404⟩,⟨(R (R (R Z2187 u74 74) u105 105) u122 122),Z6162,(R (R (R Z2187 u74 74) u105 105) u122 122),(R (R (R Z2187 u74 74) u105 105) u122 122)⟩,⟨Z3052,(R (R (R Z7195 u41 41) u74 74) u105 105),Z3052,Z3052⟩⟩,⟨⟨Z654,Z4211,Z654,Z654⟩,⟨(R u32 Z1581 32),Z5293,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2364 48),(R Z6420 u37 37),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3260,(R (R Z7494 u41 41) u105 105),Z3260,Z3260⟩⟩,⟨⟨(R Z931 u81 81),Z4734,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1787 u3 3),Z5592,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u113 Z2551 113),(R Z6740 u37 37),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3514,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z993,Z4778,Z993,Z993⟩,⟨Z1822,Z5687,Z1822,Z1822⟩,⟨Z2648,(R Z6840 u37 37),Z2648,Z2648⟩⟩,⟨⟨Z302,Z3764,Z302,Z302⟩,⟨(R u32 Z1215 32),Z5007,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z1999 u37 37),Z5996,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2852,(R Z7047 u74 74),Z2852,Z2852⟩⟩,⟨⟨Z542,Z4007,Z542,Z542⟩,⟨(R u96 Z1451 96),Z5186,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2239 u105 105),Z6254,(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨Z3119,(R (R (R (R Z7265 u37 37) u41 41) u74 74) u105 105),Z3119,Z3119⟩⟩,⟨⟨(R Z719 u74 74),Z4339,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u32 Z1642 32),Z5353,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2411 48),(R Z6570 u37 37),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3327,Z7599,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z160,Z3614,Z160,Z160⟩,⟨Z1030,Z4843,Z1030,Z1030⟩,⟨Z1857,Z5729,Z1857,Z1857⟩,⟨Z2676,(R Z6893 u37 37),Z2676,Z2676⟩⟩,⟨⟨Z335,Z3816,Z335,Z335⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z5064,(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨(R u48 Z2038 48),Z6062,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u58 (R (R Z2970 u50 50) u57 57) 58),Z7098,(R u58 (R (R Z2970 u50 50) u57 57) 58),(R u58 (R (R Z2970 u50 50) u57 57) 58)⟩⟩,⟨⟨Z591,Z4091,Z591,Z591⟩,⟨(R u85 Z1512 85),Z5235,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2281 112),Z6310,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3150,(R (R Z7355 u41 41) u105 105),Z3150,Z3150⟩⟩,⟨⟨Z763,Z4535,Z763,Z763⟩,⟨(R u96 Z1658 96),Z5405,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2466 48),(R (R (R Z6603 u37 37) u41 41) u105 105),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3382,(R Z7743 u37 37),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z189,Z3649,Z189,Z189⟩,⟨(R Z1119 u21 21),Z4915,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1924,Z5784,Z1924,Z1924⟩,⟨(R Z2755 u50 50),Z6932,(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z374,Z3854,Z374,Z374⟩,⟨(R (R Z1359 u74 74) u122 122),Z5100,(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨(R u112 Z2073 112),Z6130,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3032,(R Z7147 u37 37),Z3032,Z3032⟩⟩,⟨⟨Z628,Z4159,Z628,Z628⟩,⟨(R u96 Z1558 96),Z5261,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2344 u105 105),Z6366,(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨(R Z3207 u122 122),(R (R Z7446 u41 41) u105 105),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4659,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1753,Z5529,Z1753,Z1753⟩,⟨(R u112 Z2485 112),Z6656,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3430,(R (R (R Z7801 u37 37) u41 41) u105 105),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z267,Z3719,Z267,Z267⟩,⟨(R (R Z1172 u21 21) u55 55),Z4940,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨Z1963,Z5875,Z1963,Z1963⟩,⟨(R Z2783 u117 117),Z6995,(R Z2783 u117 117),(R Z2783 u117 117)⟩⟩,⟨⟨Z475,Z3878,Z475,Z475⟩,⟨(R Z1409 u89 89),Z5141,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2206,(R Z6174 u74 74),Z2206,Z2206⟩,⟨(R u58 Z3066 58),(R (R (R Z7208 u41 41) u74 74) u105 105),(R u58 Z3066 58),(R u58 Z3066 58)⟩⟩,⟨⟨Z663,Z4243,Z663,Z663⟩,⟨(R u96 Z1601 96),Z5304,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2378 112),Z6428,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7532 u41 41) u105 105),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z936,Z4741,Z936,Z936⟩,⟨Z1796,Z5621,Z1796,Z1796⟩,⟨(R u113 Z2558 113),(R Z6750 u74 74),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3533,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1015,Z4788,Z1015,Z1015⟩,⟨Z1834,Z5695,Z1834,Z1834⟩,⟨Z2664,(R (R (R Z6856 u37 37) u41 41) u105 105),Z2664,Z2664⟩⟩,⟨⟨Z309,Z3771,Z309,Z309⟩,⟨(R u32 Z1221 32),Z5029,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2007,Z6006,Z2007,Z2007⟩,⟨(R u119 Z2867 119),Z7055,(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩,⟨⟨Z559,Z4027,Z559,Z559⟩,⟨(R u96 Z1458 96),Z5197,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2243 48),(R (R Z6266 u41 41) u105 105),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3126 u57 57),(R (R Z7271 u37 37) u74 74),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z724,Z4387,Z724,Z724⟩,⟨(R u96 Z1646 96),Z5360,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2431 112),(R (R Z6575 u41 41) u105 105),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3337,(R Z7606 u37 37),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3618,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1037,Z4861,Z1037,Z1037⟩,⟨Z1864,Z5741,Z1864,Z1864⟩,⟨Z2680,(R Z6904 u74 74),Z2680,Z2680⟩⟩,⟨⟨Z346,Z3829,Z346,Z346⟩,⟨Z1307,Z5068,Z1307,Z1307⟩,⟨(R u48 Z2045 48),(R (R Z6074 u41 41) u105 105),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3006,(R Z7129 u37 37),Z3006,Z3006⟩⟩,⟨⟨Z611,Z4111,Z611,Z611⟩,⟨(R u32 Z1522 32),Z5241,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2295,(R (R Z6322 u41 41) u105 105),Z2295,Z2295⟩,⟨(R Z3156 u117 117),(R Z7372 u37 37),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z772,Z4575,Z772,Z772⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5416,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2473 112),(R Z6624 u37 37),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3394,(R (R Z7749 u41 41) u105 105),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z193,Z3658,Z193,Z193⟩,⟨(R u85 Z1125 85),Z4921,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z1948 u37 37),Z5840,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2771,(R (R Z6939 u41 41) u105 105),Z2771,Z2771⟩⟩,⟨⟨Z379,Z3861,Z379,Z379⟩,⟨(R u25 Z1374 25),Z5115,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨(R u58 Z2152 58),(R Z6138 u37 37),(R u58 Z2152 58),(R u58 Z2152 58)⟩,⟨Z3041,(R (R Z7153 u41 41) u105 105),Z3041,Z3041⟩⟩,⟨⟨Z638,Z4172,Z638,Z638⟩,⟨(R u32 Z1573 32),Z5265,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2350 48),(R (R Z6376 u41 41) u105 105),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3232 u55 55),(R Z7466 u37 37),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4691,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1759,Z5547,Z1759,Z1759⟩,⟨(R u113 Z2506 113),Z6686,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3437,(R Z7817 u37 37),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3733,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u119 (R u85 Z1178 85) 119),Z4953,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨Z1969,Z5946,Z1969,Z1969⟩,⟨(R u119 Z2822 119),(R (R (R Z7009 u37 37) u41 41) u105 105),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3883,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1413,Z5145,Z1413,Z1413⟩,⟨(R Z2211 u41 41),(R Z6184 u74 74),(R Z2211 u41 41),(R Z2211 u41 41)⟩,⟨Z3087,(R (R Z7219 u37 37) u74 74),Z3087,Z3087⟩⟩,⟨⟨(R Z669 u69 69),Z4263,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1605 96),Z5336,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2388 112),Z6444,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7545 u37 37),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4745,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1808,Z5652,Z1808,Z1808⟩,⟨(R u113 Z2604 113),(R (R Z6756 u37 37) u74 74),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3491⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34312 ok34312)
