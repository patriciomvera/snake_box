import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s21813 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 9530515470) (lf 1204363) (lf 1204363)) (node (lf 1515577) (lf 8560199059796312801302) (lf 1515577) (lf 1515577)) (lf 1892515) (lf 3195235)) (node (node (lf 11879456911) (lf 9529622542) (lf 11879456911) (lf 11879456911)) (node (lf 8523341855) (lf 16375513124) (lf 8523341855) (lf 8523341855)) (lf 111225898279995991998988336) (lf 783715955561054232)) (node (node (lf 12617752716) (lf 82470754238484) (lf 12617752716) (lf 12617752716)) (node (lf 59928551710733) (lf 9076680881059448520742) (lf 59928551710733) (lf 59928551710733)) (lf 1144052860663447770) (lf 783720904101576748)) (node (node (lf 96768768655502) (lf 1126010965704917012) (lf 96768768655502) (lf 96768768655502)) (node (lf 12618104419557713690646) (lf 909835981346619442) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3440927) (lf 963880282359513160))) (node (node (node (lf 13423018128) (lf 639588120282644492) (lf 13423018128) (lf 13423018128)) (node (lf 12416524441) (lf 891797393312612378) (lf 12416524441) (lf 12416524441)) (lf 1621357445551554600) (lf 3539313)) (node (node (lf 47830836387863) (lf 747675606019506190) (lf 47830836387863) (lf 47830836387863)) (node (lf 1515697) (lf 107759522054180) (lf 1515697) (lf 1515697)) (lf 139104933028053) (lf 774708756574732316)) (node (node (lf 270365) (lf 134148203511828) (lf 270365) (lf 270365)) (node (lf 61028197556239) (lf 1125991174495911974) (lf 61028197556239) (lf 61028197556239)) (lf 139105000063164) (lf 900815593925050414)) (node (node (lf 11879702673) (lf 84672461881366) (lf 11879702673) (lf 11879702673)) (node (lf 5973385289) (lf 8707755023276515573828) (lf 5973385289) (lf 5973385289)) (lf 3309875) (lf 1117005968225271886))) (node (node (node (lf 42334217805837) (lf 747674506507878412) (lf 42334217805837) (lf 42334217805837)) (node (lf 137451705688218) (lf 108861986488346) (lf 137451705688218) (lf 137451705688218)) (lf 8255266891) (lf 3342715)) (node (node (lf 10330573028833030774806) (lf 9224119712466432475150) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 179226167279687) (lf 1126010965704917028) (lf 179226167279687) (lf 179226167279687)) (lf 140204444672183) (lf 774708756708950046)) (node (node (lf 1384489) (lf 15570108436) (lf 1384489) (lf 1384489)) (node (lf 5436416017) (lf 129755526299716) (lf 5436416017) (lf 5436416017)) (lf 1056889) (lf 954870335466537012)) (node (node (lf 33538661834789) (lf 91269531746326) (lf 33538661834789) (lf 33538661834789)) (lf 14698504347) (lf 3227975) (lf 1117024659922944112))) (node (node (node (lf 96216999387275) (lf 108861046964236) (lf 96216999387275) (lf 96216999387275)) (node (lf 12685058221) (lf 882796790993436708) (lf 12685058221) (lf 12685058221)) (lf 139104127393965) (lf 774708755769425936)) (node (node (lf 6862900449933387776138) (lf 891790798927478798) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 127556839325892) (lf 127554489745446) (lf 127556839325892) (lf 127556839325892)) (lf 136905641238713) (lf 1144003926154002462)) (node (node (lf 1417261) (lf 909834881834975252) (lf 1417261) (lf 1417261)) (node (lf 64327403610133) (lf 129756465823826) (lf 64327403610133) (lf 64327403610133)) (lf 3293463) (lf 1135007172595253302)) (node (node (lf 30239992635415) (lf 135249997512726) (lf 30239992635415) (lf 30239992635415)) (lf 1794263) (lf 3293523) (lf 9298113862040845713436)))) (node (node (node (node (lf 106663500726410) (lf 270356) (lf 106663500726410) (lf 106663500726410)) (node (lf 3825639465) (lf 9076707893861119770646) (lf 3825639465) (lf 3825639465)) (lf 16577798375) (lf 3342691)) (node (node (lf 14161207443) (lf 945833992576466958) (lf 14161207443) (lf 14161207443)) (node (lf 17114325179) (lf 108856349179940) (lf 17114325179) (lf 17114325179)) (lf 16175169768) (lf 878304192119652376)) (node (node (lf 10551816850933027127318) (lf 84664811470868) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 130305886871749) (lf 7748542329347709157414) (lf 130305886871749) (lf 130305886871749)) (lf 1144052309766652090) (lf 900814494413422636)) (node (node (lf 3288719405) (lf 1098993765584617492) (lf 3288719405) (lf 3288719405)) (node (lf 135804116164807) (lf 111058056986674) (lf 135804116164807) (lf 135804116164807)) (lf 3162407) (lf 1144024267454660680))) (node (node (node (lf 9597722763) (lf 9395404812) (lf 9597722763) (lf 9597722763)) (node (lf 1531963) (lf 1098962979258662938) (lf 1531963) (lf 1531963)) (lf 132506789159081) (lf 3211639)) (node (node (lf 1252047979033116695) (lf 909805195020763150) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1663171) (lf 909835981346619428) (lf 1663171) (lf 1663171)) (lf 138555110105268) (lf 837759151358033948)) (node (node (lf 29140078370853) (lf 91262820859924) (lf 29140078370853) (lf 29140078370853)) (node (lf 13893198023) (lf 13153894450) (lf 13893198023) (lf 13893198023)) (lf 14093889002893577470062) (lf 963865988708352046)) (node (node (lf 16174686381) (lf 9076491721079005593622) (lf 16174686381) (lf 16174686381)) (node (lf 8120901657) (lf 9224317900536851087428) (lf 8120901657) (lf 8120901657)) (lf 3359031) (lf 981901277938794580))) (node (node (node (lf 112711552868493) (lf 891789696731217932) (lf 112711552868493) (lf 112711552868493)) (node (lf 4094124061) (lf 129752707727386) (lf 4094124061) (lf 4094124061)) (lf 137454793089226) (lf 3473789)) (node (node (lf 1269787) (lf 115458251046926) (lf 1269787) (lf 1269787)) (node (lf 1035941177416278210) (lf 127550731649060) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 1144050661371723958) (lf 837759151492251678)) (node (node (lf 57728185999399) (lf 16509747220) (lf 57728185999399) (lf 57728185999399)) (node (lf 185823237144659) (lf 137452107808836) (lf 185823237144659) (lf 185823237144659)) (lf 3350935) (lf 1116991674574110772)) (node (node (lf 64324987412501) (lf 747680008897871894) (lf 64324987412501) (lf 64324987412501)) (lf 138003407855771) (lf 3424585) (lf 1144050655733727352))) (node (node (node (lf 113811198697611) (lf 134149814779916) (lf 113811198697611) (lf 113811198697611)) (node (lf 16980091053) (lf 91266847391780) (lf 16980091053) (lf 16980091053)) (lf 1135037413930401964) (lf 837759150552727568)) (node (node (lf 8043618171440365453450) (lf 1044913186258354190) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1486246157188956235) (lf 135251071254566) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 136905574121656) (lf 819747502097350696)) (node (node (lf 103365905588364) (lf 1107993268392067092) (lf 103365905588364) (lf 103365905588364)) (node (lf 134704470319301) (lf 137453047332946) (lf 134704470319301) (lf 134704470319301)) (lf 3424537) (lf 927843788759089210)) (node (node (lf 93696104730989123407757334) (lf 909809593067388950) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1761487) (lf 3424599) (lf 6862999530218191224862)))) (node (node (node (node (lf 303125) (lf 107756703219745) (lf 303125) (lf 303125)) (node (lf 8120639513) (lf 9076743922658138800150) (lf 8120639513) (lf 8120639513)) (lf 16577781927) (lf 3211631)) (node (node (lf 46731190542357) (lf 1107963581577723918) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226783) (lf 7382384676) (lf 12819226783) (lf 12819226783)) (lf 2007157) (lf 954852741401444376)) (node (node (lf 10671579287) (lf 91262015537172) (lf 10671579287) (lf 10671579287)) (node (lf 129756131049668) (lf 9002956955159259398182) (lf 129756131049668) (lf 129756131049668)) (lf 114852675792889672658288700) (lf 963864889196724268)) (node (node (lf 3288703017) (lf 129749754937364) (lf 3288703017) (lf 3288703017)) (node (lf 14430036119) (lf 1108013059601662002) (lf 14430036119) (lf 14430036119)) (lf 3309863) (lf 981896879892283468))) (node (node (node (lf 13624270987) (lf 1044912086343385100) (lf 13624270987) (lf 13624270987)) (node (lf 67623924949019) (lf 7453232287984164061210) (lf 67623924949019) (lf 67623924949019)) (lf 1080992019110232232) (lf 3342711)) (node (node (lf 118208171532435) (lf 1125977980355772430) (lf 118208171532435) (lf 118208171532435)) (node (lf 117111747322053) (lf 1098987168514752548) (lf 117111747322053) (lf 117111747322053)) (lf 69827109511255) (lf 954852741669879836)) (node (node (lf 1324087980348211239) (lf 1098969576328445972) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 113813011087502) (lf 15570108466) (lf 113813011087502) (lf 113813011087502)) (lf 14093889002893308969022) (lf 1135002774548742190)) (node (node (lf 8855234388183685070992) (lf 882787994900398102) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 50033349713947) (lf 1107993268392411204) (lf 50033349713947) (lf 50033349713947)) (lf 3375425) (lf 1144030864524427348))) (node (node (node (lf 918828891648401546) (lf 1125976880844144652) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8389107765) (lf 1107970178647736346) (lf 8389107765) (lf 8389107765)) (lf 62129722466349) (lf 3408255)) (node (node (lf 50031738740763) (lf 134149948997646) (lf 50031738740763) (lf 50031738740763)) (node (lf 48933166964805) (lf 137447141654564) (lf 48933166964805) (lf 48933166964805)) (lf 66528440393833) (lf 927831144039825438)) (node (node (lf 11879653543) (lf 111055640870932) (lf 11879653543) (lf 11879653543)) (node (lf 981902380739748034) (lf 137452242026566) (lf 981902380739748034) (lf 981902380739748034)) (lf 3547567) (lf 900819991971561526)) (node (node (lf 93091568025198314593222676) (lf 10066739222) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 6241869901) (lf 3293515) (lf 6346391615862070296604))) (node (node (node (lf 927837190414786698) (lf 1098955282677383180) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 4228341807) (lf 409636) (lf 4228341807) (lf 4228341807)) (lf 69826572574767) (lf 954852740864573456)) (node (node (lf 85835946946058649289785356) (lf 82465788182548) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 129206375243915) (lf 1044926379994791974) (lf 129206375243915) (lf 129206375243915)) (lf 68727731871803) (lf 927833893154439208)) (node (node (lf 1433647) (lf 1044943972181000212) (lf 1433647) (lf 1433647)) (node (lf 134154714497220) (lf 137454792163436) (lf 134154714497220) (lf 134154714497220)) (lf 3277083) (lf 1080966176089964602)) (node (node (lf 135802505322663) (lf 1107967979624480790) (lf 135802505322663) (lf 135802505322663)) (lf 1695903) (lf 3318163) (lf 8043600165833586163756)))) (node (node (node (node (lf 13490135185) (lf 639588115316588556) (lf 13490135185) (lf 13490135185)) (node (lf 16711622839) (lf 9076897045045469675542) (lf 16711622839) (lf 16711622839)) (lf 66528037642281) (lf 3441009)) (node (node (lf 46732801187861) (lf 675618012786769934) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564857) (lf 891820483057057828) (lf 1564857) (lf 1564857)) (lf 68727329169461) (lf 1134996726496591896)) (node (node (lf 10671546511) (lf 108856349065236) (lf 10671546511) (lf 10671546511)) (node (lf 1695823) (lf 1062940778907402278) (lf 1695823) (lf 1695823)) (lf 139105067245757) (lf 1144008874291871788)) (node (node (lf 7583703081) (lf 1108019656671526932) (lf 7583703081) (lf 7583703081)) (node (lf 5973401685) (lf 135247849963570) (lf 5973401685) (lf 5973401685)) (lf 3457327) (lf 954876381639639118))) (node (node (node (lf 24740957921293) (lf 1125976880844013580) (lf 24740957921293) (lf 24740957921293)) (node (lf 138001528610971) (lf 9076545766473557393434) (lf 138001528610971) (lf 138001528610971)) (lf 8255283307) (lf 3187075)) (node (node (lf 963870386017198226) (lf 7453232281387094294542) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1630279) (lf 1062960569982205988) (lf 1630279) (lf 1630279)) (lf 1684415537923153974) (lf 1116982328255512604)) (node (node (lf 100617059377319) (lf 13153894420) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436465169) (lf 108864805060676) (lf 5436465169) (lf 5436465169)) (lf 17114783935) (lf 900818892459933748)) (node (node (lf 168229171806259) (lf 1062931982679572502) (lf 168229171806259) (lf 168229171806259)) (node (lf 14698569931) (lf 9076861044835752968266) (lf 14698569931) (lf 14698569931)) (lf 3506497) (lf 1135024764781297750))) (node (node (node (lf 43432789811215) (lf 747674511339733004) (lf 43432789811215) (lf 43432789811215)) (node (lf 12685107381) (lf 9224254827052323602458) (lf 12685107381) (lf 12685107381)) (lf 139104127639757) (lf 3539327)) (node (node (lf 102815008792731) (lf 78072707956750) (lf 102815008792731) (lf 102815008792731)) (node (lf 128106595147973) (lf 107763280150566) (lf 128106595147973) (lf 128106595147973)) (lf 113643749955257345633878072) (lf 981874339568369694)) (node (node (lf 15637749927) (lf 134148203626516) (lf 15637749927) (lf 15637749927)) (node (lf 1744981) (lf 13556891722) (lf 1744981) (lf 1744981)) (lf 3457297) (lf 963870386754863158)) (node (node (lf 16376103093) (lf 115458787917846) (lf 16376103093) (lf 16376103093)) (lf 6241820701) (lf 3457359) (lf 6862999529118679597084))) (node (node (node (lf 82209907429036952849072140) (lf 9076689873965052117004) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4228309023) (lf 14093533220) (lf 4228309023) (lf 4228309023)) (lf 13503521126143666798638) (lf 734172511369134104)) (node (node (lf 103914386186381) (lf 882787994900283412) (lf 103914386186381) (lf 103914386186381)) (node (lf 8634058123378647646346) (lf 1125991174495420454) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 140204713140443) (lf 1080956280485314600)) (node (node (lf 97318524477583) (lf 1044946171204288532) (lf 97318524477583) (lf 97318524477583)) (node (lf 47834326425623) (lf 137455463252086) (lf 47834326425623) (lf 47834326425623)) (lf 3440925) (lf 918844286085726280)) (node (node (lf 1107989974287311014) (lf 9076680872263355498518) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 12987084339227268874272) (lf 3473761) (lf 8855401020266358947884))))) (node (node (node (node (node (lf 1335435) (lf 78073983025166) (lf 1335435) (lf 1335435)) (node (lf 3825655861) (lf 8707773012386257649686) (lf 3825655861) (lf 3825655861)) (lf 1925315) (lf 3228003)) (node (node (lf 11879456909) (lf 78068681179150) (lf 11879456909) (lf 11879456909)) (node (lf 12819325111) (lf 16509747236) (lf 12819325111) (lf 12819325111)) (lf 111225898279995991730552880) (lf 810737553325326360)) (node (node (lf 1302559) (lf 1098960780235292692) (lf 1302559) (lf 1302559)) (node (lf 59929625468997) (lf 7748524314949199642662) (lf 59929625468997) (lf 59929625468997)) (lf 1144052860663447738) (lf 810742501865848876)) (node (node (lf 855780697969049742) (lf 1044950569250865172) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14430134471) (lf 108859033698354) (lf 14430134471) (lf 14430134471)) (lf 3473695) (lf 1080973872671359048))) (node (node (node (lf 13423149200) (lf 9076437672385918910476) (lf 13423149200) (lf 13423149200)) (node (lf 16711622825) (lf 909811792090529818) (lf 16711622825) (lf 16711622825)) (lf 1621361843598065704) (lf 3178869)) (node (node (lf 47832447000599) (lf 9529753614) (lf 47832447000599) (lf 47832447000599)) (node (lf 104466222612656) (lf 1098986069003108388) (lf 104466222612656) (lf 104466222612656)) (lf 139104933028021) (lf 783715955829489692)) (node (node (lf 270361) (lf 135247849357332) (lf 270361) (lf 270361)) (node (lf 61028197523471) (lf 9076897053841562697766) (lf 61028197523471) (lf 61028197523471)) (lf 139104597409980) (lf 918829992434565166)) (node (node (lf 16174686383) (lf 693636809342795798) (lf 16174686383) (lf 16174686383)) (node (lf 8120901717) (lf 7748542345840383574084) (lf 8120901717) (lf 8120901717)) (lf 3326259) (lf 1135020366734786638))) (node (node (node (lf 112709673787531) (lf 9395535884) (lf 112709673787531) (lf 112709673787531)) (node (lf 1548349) (lf 111061009776666) (lf 1548349) (lf 1548349)) (lf 16846266603) (lf 3391869)) (node (node (lf 10330573028833030774804) (lf 9529868302) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 179226167328839) (lf 115456103563300) (lf 179226167328839) (lf 179226167328839)) (lf 136905775308983) (lf 783715955963707422)) (node (node (lf 26940786663461) (lf 15838576660) (lf 26940786663461) (lf 26940786663461)) (node (lf 7583965201) (lf 13154238532) (lf 7583965201) (lf 7583965201)) (lf 1056881) (lf 963869287243235380)) (node (node (lf 64325524299827) (lf 7305658333195195957270) (lf 64325524299827) (lf 64325524299827)) (lf 16846119067) (lf 3260743) (lf 1135039058432458864))) (node (node (node (lf 96217938927759) (lf 111060070252556) (lf 96217938927759) (lf 96217938927759)) (node (lf 12685058205) (lf 891803990382395428) (lf 12685058205) (lf 12685058205)) (lf 1135039063399416012) (lf 783715955024183312)) (node (node (lf 8043492070650799079562) (lf 909805197436993550) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1663051) (lf 129753513033766) (lf 1663051) (lf 1663051)) (lf 136905708437736) (lf 774711505823563816)) (node (node (lf 59926403915789) (lf 945863679390810132) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327672045589) (lf 14093762642) (lf 64327672045589) (lf 64327672045589)) (lf 3326231) (lf 1144014371850010678)) (node (node (lf 65424633258023) (lf 137449020801046) (lf 65424633258023) (lf 65424633258023)) (lf 1794255) (lf 3342675) (lf 6862963501421172195358)))) (node (node (node (node (lf 172045) (lf 135248588226580) (lf 172045) (lf 172045)) (node (lf 3825639449) (lf 9224281846451064619030) (lf 3825639449) (lf 3825639449)) (lf 15638257863) (lf 3178857)) (node (node (lf 14161240211) (lf 1044913185855012878) (lf 14161240211) (lf 14161240211)) (node (lf 12819292335) (lf 111055640870948) (lf 12819292335) (lf 12819292335)) (lf 16175169712) (lf 900809545872900120)) (node (node (lf 10551816850933027127310) (lf 10334978068) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 112713566560397) (lf 909818391576526886) (lf 112713566560397) (lf 112713566560397)) (lf 2072701) (lf 918828892922937388)) (node (node (lf 3288719401) (lf 1126015363751493652) (lf 3288719401) (lf 3288719401)) (node (lf 118211661586583) (lf 1107996566926999602) (lf 118211661586583) (lf 118211661586583)) (lf 3211559) (lf 927853684363739212))) (node (node (node (lf 10403029131) (lf 76969169551372) (lf 10403029131) (lf 10403029131)) (node (lf 33539064487963) (lf 1107970178647621658) (lf 33539064487963) (lf 33539064487963)) (lf 136904835670185) (lf 3252619)) (node (node (lf 100615582834835) (lf 78072707842062) (lf 100615582834835) (lf 100615582834835)) (node (lf 1728707) (lf 945864778902454308) (lf 1728707) (lf 1728707)) (lf 136355885252788) (lf 900809546141335580)) (node (node (lf 3557105701) (lf 882796790993436692) (lf 3557105701) (lf 3557105701)) (node (lf 113813078204559) (lf 13288128562) (lf 113813078204559) (lf 113813078204559)) (lf 115457138711704186634747966) (lf 981880387217866798)) (node (node (lf 11879653521) (lf 747680004066017302) (lf 11879653521) (lf 11879653521)) (node (lf 1794139) (lf 8707908145663846449220) (lf 1794139) (lf 1794139)) (lf 3391803) (lf 1080980469741125716))) (node (node (node (lf 112711552966797) (lf 1062926485121433612) (lf 112711552966797) (lf 112711552966797)) (node (lf 8389107771) (lf 10335666202) (lf 8389107771) (lf 8389107771)) (lf 1941613) (lf 3506557)) (node (node (lf 32437673631771) (lf 127552879132686) (lf 32437673631771) (lf 32437673631771)) (node (lf 1035945575462789314) (lf 1108015258624950308) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1117028512710705334) (lf 878304192522305566)) (node (node (lf 10920724719606218145828) (lf 16778215444) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 185823505580115) (lf 115462009143366) (lf 185823505580115) (lf 185823505580115)) (lf 3416479) (lf 1135006073083625524)) (node (node (lf 64324987297813) (lf 9002758787979561713686) (lf 64324987297813) (lf 64324987297813)) (lf 138003407790235) (lf 3195211) (lf 1144052854756982908))) (node (node (node (lf 113811198828687) (lf 137448349712396) (lf 113811198828687) (lf 113811198828687)) (node (lf 16980091037) (lf 1098969576328445988) (lf 16980091037) (lf 16980091037)) (lf 69826572574827) (lf 900809545336029200)) (node (node (lf 8043618172539877081226) (lf 1098956382189502478) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1486246157188972619) (lf 137450094542886) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 2056315) (lf 837761900606865448)) (node (node (lf 129754989985965) (lf 1126007667169984532) (lf 129754989985965) (lf 129754989985965)) (node (lf 134154714497220) (lf 15570157672) (lf 134154714497220) (lf 134154714497220)) (lf 3473689) (lf 954865386523361338)) (node (node (lf 101717107859607) (lf 945838390623223830) (lf 101717107859607) (lf 101717107859607)) (lf 2089175) (lf 3490135) (lf 8043591150937750011934)))) (node (node (node (node (lf 565269) (lf 107760797122596) (lf 565269) (lf 565269)) (node (lf 12416639157) (lf 1044917584304865302) (lf 12416639157) (lf 12416639157)) (lf 15503777959) (lf 3244399)) (node (node (lf 3556974613) (lf 5682272792713718054926) (lf 3556974613) (lf 3556974613)) (node (lf 17114325167) (lf 134148203626532) (lf 17114325167) (lf 17114325167)) (lf 68727597867093) (lf 963859940656201752)) (node (node (lf 105014032031887) (lf 294932) (lf 105014032031887) (lf 105014032031887)) (node (lf 112713499443340) (lf 9076743931454231822374) (lf 112713499443340) (lf 112713499443340)) (lf 114852675792889672121417788) (lf 981879287706239020)) (node (node (lf 3288702993) (lf 134148204118036) (lf 3288702993) (lf 3288702993)) (node (lf 16577650839) (lf 1126027458379579442) (lf 16577650839) (lf 16577650839)) (lf 3326247) (lf 1080976071694614604))) (node (node (node (lf 13624369291) (lf 76973196083212) (lf 13624369291) (lf 13624369291)) (node (lf 94905178124558541550665754) (lf 7748380193164053757978) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1117020816129196200) (lf 3408249)) (node (node (lf 118209782145171) (lf 91268994875406) (lf 118209782145171) (lf 118209782145171)) (node (lf 112163609419970) (lf 1126008766681628708) (lf 112163609419970) (lf 112163609419970)) (lf 69827109511223) (lf 963859940924637212)) (node (node (lf 161631296618535) (lf 1107976775717404692) (lf 161631296618535) (lf 161631296618535)) (node (lf 5436465229) (lf 15838576690) (lf 5436465229) (lf 5436465229)) (lf 17114816759) (lf 1144009973803499566)) (node (node (lf 32439284441139) (lf 891795194289356822) (lf 32439284441139) (lf 32439284441139)) (node (lf 67626072694811) (lf 8560199086184591867974) (lf 67626072694811) (lf 67626072694811)) (lf 3408193) (lf 981902377450422358))) (node (node (node (lf 918828892453707914) (lf 91268860657676) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 4094009373) (lf 1125984577425653786) (lf 4094009373) (lf 4094009373)) (lf 68726792233005) (lf 3441023)) (node (node (lf 1270064574955225115) (lf 137448483930126) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 57729259987013) (lf 1126034055449444388) (lf 57729259987013) (lf 57729259987013)) (lf 113643749955258445950943288) (lf 954852741804097566)) (node (node (lf 128104984289447) (lf 115454224252948) (lf 128104984289447) (lf 128104984289447)) (node (lf 963886882651390098) (lf 115462277578826) (lf 963886882651390098) (lf 963886882651390098)) (lf 3244303) (lf 918834390481076278)) (node (node (lf 12617973941) (lf 107762206408726) (lf 12617973941) (lf 12617973941)) (lf 8389369947) (lf 3391821) (lf 6641539521041959993372))) (node (node (node (lf 927837191354318991) (lf 1107962482066341900) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4228341791) (lf 13153894436) (lf 4228341791) (lf 4228341791)) (lf 62129856700463) (lf 963859940119330832)) (node (node (lf 85837127663781805736280084) (lf 747680004065902612) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8634058124478226456770) (lf 1062940778772709414) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 69827243499579) (lf 954855490918711336)) (node (node (lf 61026184060967) (lf 1098987168514752532) (lf 61026184060967) (lf 61026184060967)) (node (lf 16376307908) (lf 16375513198) (lf 16376307908) (lf 16376307908)) (lf 3293467) (lf 1116994973108994106)) (node (node (lf 135802505322647) (lf 7305793441184017317910) (lf 135802505322647) (lf 135802505322647)) (lf 2089119) (lf 3375457) (lf 8855256905078282829868)))) (node (node (node (node (lf 13490266257) (lf 6124958620587021942796) (lf 13490266257) (lf 13490266257)) (node (lf 12416622761) (lf 9224480004834669281302) (lf 12416622761) (lf 12416622761)) (lf 62129453998121) (lf 3457393)) (node (node (lf 5704687637) (lf 675618016813301774) (lf 5704687637) (lf 5704687637)) (node (lf 1564849) (lf 945863679390810148) (lf 1564849) (lf 1564849)) (lf 1675407239156768820) (lf 1144003925751349272)) (node (node (lf 12819095695) (lf 111055640756244) (lf 12819095695) (lf 12819095695)) (node (lf 61028331806795) (lf 9224434977634488516646) (lf 61028331806795) (lf 61028331806795)) (lf 139105067180221) (lf 810743601377476654)) (node (node (lf 7583703057) (lf 1126034055449444372) (lf 7583703057) (lf 7583703057)) (node (lf 5973401673) (lf 137447141654578) (lf 5973401673) (lf 5973401673)) (lf 3162419) (lf 963883580894396494))) (node (node (node (lf 42333143965709) (lf 675616912335618060) (lf 42333143965709) (lf 42333143965709)) (node (lf 104466222637210) (lf 9224119719063502241818) (lf 104466222637210) (lf 104466222637210)) (lf 7315742795) (lf 3219847)) (node (node (lf 963870386419851410) (lf 747675610851360782) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 47834058006599) (lf 111058056986660) (lf 47834058006599) (lf 47834058006599)) (lf 1684412239320891446) (lf 1134996726765027356)) (node (node (lf 1035923583082487970) (lf 13288128532) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 5436448841) (lf 111063828348996) (lf 5436448841) (lf 5436448841)) (lf 140204511772862) (lf 918833290969448500)) (node (node (lf 1482805) (lf 82470754353174) (lf 1482805) (lf 1482805)) (node (lf 16846119123) (lf 9224434997425697816650) (lf 16846119123) (lf 16846119123)) (lf 3522881) (lf 1144031964036055126))) (node (node (node (lf 43433863553039) (lf 9076545758776975998988) (lf 43433863553039) (lf 43433863553039)) (node (lf 12685107373) (lf 9224281848650087874586) (lf 12685107373) (lf 12685107373)) (lf 139104396091597) (lf 734172510832263184)) (node (node (lf 120407194837147) (lf 1098956382189010958) (lf 120407194837147) (lf 120407194837147)) (node (lf 13490512069) (lf 108862791794726) (lf 13490512069) (lf 13490512069)) (lf 136905775554793) (lf 1080953531370700830)) (node (node (lf 15637815465) (lf 135247849472020) (lf 15637815465) (lf 15637815465)) (node (lf 64327135158341) (lf 134153975529546) (lf 64327135158341) (lf 64327135158341)) (lf 3490065) (lf 981884785264377910)) (node (node (lf 1499191) (lf 127553416003606) (lf 1499191) (lf 1499191)) (lf 8389369933) (lf 3195219) (lf 8043591149838238384156))) (node (node (node (lf 10035389090458612408334) (lf 675618010907705358) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 8523341879) (lf 15570108452) (lf 8523341879) (lf 8523341879)) (lf 13503584176538449985582) (lf 734173610880778264)) (node (node (lf 10537353356) (lf 891795194289242132) (lf 10537353356) (lf 10537353356)) (node (lf 8634058124478159274122) (lf 7748515307749944885286) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 140204713140411) (lf 1116985077504344104)) (node (node (lf 105015105872015) (lf 1062960569982205972) (lf 105015105872015) (lf 105015105872015)) (node (lf 65426781003799) (lf 891820483057057842) (lf 65426781003799) (lf 65426781003799)) (lf 3490077) (lf 918844288233209928)) (node (node (lf 1107989974287310998) (lf 7453376400973216923670) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 2900074) (lf 3514795) (lf 8043618184630142189620))))) (node (node (node (node (node (lf 1335443) (lf 1098956383061966862) (lf 1335443) (lf 1335443)) (node (lf 3825655849) (lf 909809595483504662) (lf 3825655849) (lf 3825655849)) (lf 1925283) (lf 3260771)) (node (node (lf 96766755192972) (lf 882783596853755918) (lf 96766755192972) (lf 96766755192972)) (node (lf 12819325103) (lf 16778215460) (lf 12819325103) (lf 12819325103)) (lf 111225898279994892218925104) (lf 819744752580083736)) (node (node (lf 17044242358287) (lf 1107967979624251412) (lf 17044242358287) (lf 17044242358287)) (node (lf 100344827939109294114947140) (lf 9076689888258703278118) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1144052860663316666) (lf 819749701120606252)) (node (node (lf 104465350049934) (lf 1062964968028782612) (lf 104465350049934) (lf 104465350049934)) (node (lf 16577650899) (lf 1107994367903711282) (lf 16577650899) (lf 16577650899)) (lf 3490079) (lf 1117002669690388552))) (node (node (node (lf 13423149208) (lf 675616911396077580) (lf 13423149208) (lf 13423149208)) (node (lf 16711622809) (lf 945840589646364698) (lf 16711622809) (lf 16711622809)) (lf 136905372803273) (lf 3277173)) (node (node (lf 47832447049751) (lf 78068681310222) (lf 47832447049751) (lf 47832447049751)) (node (lf 1614019) (lf 1107993268392067108) (lf 1614019) (lf 1614019)) (lf 136905641074869) (lf 810737553593761820)) (node (node (lf 270353) (lf 137447141048340) (lf 270353) (lf 270353)) (node (lf 12322785372643846045710) (lf 9224471006431507546150) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 2089087) (lf 927837191689322542)) (node (node (lf 11879686313) (lf 7305604289999667413014) (lf 11879686313) (lf 11879686313)) (node (lf 5973385241) (lf 8707773037675025088580) (lf 5973385241) (lf 5973385241)) (lf 3391797) (lf 1144027565989544014))) (node (node (node (lf 95118293082253) (lf 76969169682444) (lf 95118293082253) (lf 95118293082253)) (node (lf 4094124085) (lf 115459056353306) (lf 4094124085) (lf 4094124085)) (lf 15906726091) (lf 3416479)) (node (node (lf 12416393367) (lf 107761669537806) (lf 12416393367) (lf 12416393367)) (node (lf 127008023060679) (lf 1098993765584617508) (lf 127008023060679) (lf 127008023060679)) (lf 140204310192311) (lf 810737553727979550)) (node (node (lf 57727112241189) (lf 901140) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728595) (lf 134153572876356) (lf 1728595) (lf 1728595)) (lf 3252619) (lf 981883685752750132)) (node (node (lf 29140480991253) (lf 7748380190965030502422) (lf 29140480991253) (lf 29140480991253)) (lf 138003407855819) (lf 3293511) (lf 1144046257687216240))) (node (node (node (lf 113811198713999) (lf 115458116829196) (lf 113811198713999) (lf 113811198713999)) (node (lf 16980091061) (lf 909818389160312868) (lf 16980091061) (lf 16980091061)) (lf 1135039063399415980) (lf 810737552788455440)) (node (node (lf 8043618172539944263826) (lf 945833994456023054) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 50033081294923) (lf 11140972582) (lf 50033081294923) (lf 50033081294923)) (lf 136905708437688) (lf 783718705078321192)) (node (node (lf 130304007577741) (lf 1044942872669356052) (lf 130304007577741) (lf 130304007577741)) (node (lf 64327135043605) (lf 134154512400466) (lf 64327135043605) (lf 64327135043605)) (lf 3375385) (lf 900822190994817082)) (node (node (lf 65424633258007) (lf 882787994900512790) (lf 65424633258007) (lf 65424633258007)) (lf 2089179) (lf 3391829) (lf 8043555122140730982430)))) (node (node (node (node (lf 303117) (lf 91268122460196) (lf 303117) (lf 303117)) (node (lf 8120639541) (lf 945838392502534166) (lf 8120639541) (lf 8120639541)) (lf 15638257831) (lf 3211625)) (node (node (lf 115459056910483) (lf 78072707710990) (lf 115459056910483) (lf 115459056910483)) (node (lf 12819292319) (lf 115454224252964) (lf 12819292319) (lf 12819292319)) (lf 16175136944) (lf 918823944382414872)) (node (node (lf 10551816850933027094542) (lf 909811792090447892) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 130305886871693) (lf 9076707902657212792870) (lf 130305886871693) (lf 130305886871693)) (lf 68727732084845) (lf 927836092177694764)) (node (node (lf 3288719377) (lf 1062977062656868372) (lf 3288719377) (lf 3288719377)) (node (lf 135804116164759) (lf 1108000964973576242) (lf 135804116164759) (lf 135804116164759)) (lf 3227943) (lf 954875282128011340))) (node (node (node (lf 13624254603) (lf 882782497342128140) (lf 13624254603) (lf 13624254603)) (node (lf 67624059232307) (lf 1125984577425539098) (lf 67624059232307) (lf 67624059232307)) (lf 1117024664621465800) (lf 3277175)) (node (node (lf 100615985504407) (lf 1098956382188896270) (lf 100615985504407) (lf 100615985504407)) (node (lf 1613893) (lf 1062958370958917668) (lf 1613893) (lf 1613893)) (lf 138554908508340) (lf 918823944650850332)) (node (node (lf 1368103) (lf 891803990382395412) (lf 1368103) (lf 1368103)) (node (lf 13893197967) (lf 13556596786) (lf 13893197967) (lf 13893197967)) (lf 14093889002893577470014) (lf 1080959579020197934)) (node (node (lf 16174686377) (lf 10066624534) (lf 16174686377) (lf 16174686377)) (node (lf 51133398212635) (lf 9076843027138708570180) (lf 51133398212635) (lf 51133398212635)) (lf 3506491) (lf 1117009266760155220))) (node (node (node (lf 774704907479523466) (lf 1098955282677268492) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 4094074925) (lf 135250265948186) (lf 4094074925) (lf 4094074925)) (lf 68727060930637) (lf 3359103)) (node (node (lf 50029859676187) (lf 129751902421006) (lf 50029859676187) (lf 50029859676187)) (node (lf 1035945575865442498) (lf 134148204118052) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 1144050110474928310) (lf 900809546275553310)) (node (node (lf 10920940896786848227366) (lf 107756703334420) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 185823505596499) (lf 129755660517446) (lf 185823505596499) (lf 185823505596499)) (lf 3449251) (lf 1144013272338382900)) (node (node (lf 93089501971846011145191444) (lf 9076545764274534137878) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1126020317460381850) (lf 3244363) (lf 8855211858086892765208))) (node (node (node (lf 783713206245908618) (lf 891789696731332620) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1564735) (lf 1107976775717404708) (lf 1564735) (lf 1564735)) (lf 62129856929839) (lf 918823943845543952)) (node (node (lf 1286173) (lf 1107963581578461198) (lf 1286173) (lf 1286173)) (node (lf 120410416455883) (lf 882796790993535014) (lf 120410416455883) (lf 120410416455883)) (lf 69827377979483) (lf 900812295390167080)) (node (node (lf 129754184654988) (lf 909835981346619412) (lf 129754184654988) (lf 129754184654988)) (node (lf 14295908548) (lf 137454523727976) (lf 14295908548) (lf 14295908548)) (lf 3490073) (lf 963872585778118714)) (node (node (lf 135802102669479) (lf 82470754467862) (lf 135802102669479) (lf 135802102669479)) (lf 1761439) (lf 3539287) (lf 6862999537914772619308)))) (node (node (node (node (lf 565285) (lf 1044942874347372612) (lf 565285) (lf 565285)) (node (lf 12416639145) (lf 1107967979624972310) (lf 12416639145) (lf 12416639145)) (lf 1908841) (lf 3285391)) (node (node (lf 5704458261) (lf 675618011847245838) (lf 5704458261) (lf 5704458261)) (node (lf 96718788214909369626001440) (lf 135247849472036) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 68727597867061) (lf 981874339165716504)) (node (node (lf 10671579279) (lf 3355738132) (lf 10671579279) (lf 10671579279)) (node (lf 129756131049612) (lf 9224317884044176670758) (lf 129756131049612) (lf 129756131049612)) (lf 114852675792886373586534460) (lf 1080958479508570156)) (node (node (lf 7583703085) (lf 135247849963540) (lf 7583703085) (lf 7583703085)) (node (lf 135804116066455) (lf 1108015258624950322) (lf 135804116066455) (lf 135804116066455)) (lf 3424553) (lf 1135019267223158860))) (node (node (node (lf 909811796654784651) (lf 1098955282677137420) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 11585104751533025091610) (lf 747682207921127450) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 1925227) (lf 3424633)) (node (node (lf 819742003801809042) (lf 747675606824828942) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 116561655931074) (lf 945866977925742628) (lf 116561655931074) (lf 116561655931074)) (lf 66528440148023) (lf 981874339434151964)) (node (node (lf 161631833489447) (lf 1125991174495322132) (lf 161631833489447) (lf 161631833489447)) (node (lf 5436465225) (lf 901170) (lf 5436465225) (lf 5436465225)) (lf 140204578889919) (lf 819754099167117364)) (node (node (lf 168228903354419) (lf 909809593067274262) (lf 168228903354419) (lf 168228903354419)) (node (lf 67626072629275) (lf 9076861042636729712710) (lf 67626072629275) (lf 67626072629275)) (lf 3440961) (lf 1080981569252753494))) (node (node (node (lf 1171471) (lf 747674507313201164) (lf 1171471) (lf 1171471)) (node (lf 8389107757) (lf 7453367395972985421850) (lf 8389107757) (lf 8389107757)) (lf 13429734148749316948012) (lf 3473791)) (node (node (lf 1270064576834273307) (lf 891790796242960398) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 57730333745223) (lf 1126035154961088548) (lf 57730333745223) (lf 57730333745223)) (lf 113643749955258445950812216) (lf 954870333990141982)) (node (node (lf 12416524455) (lf 129749620244500) (lf 12416524455) (lf 12416524455)) (node (lf 981901281160872082) (lf 127556905664586) (lf 981901281160872082) (lf 981901281160872082)) (lf 3375377) (lf 927841589735833654)) (node (node (lf 134153036562613) (lf 108861718052886) (lf 134153036562613) (lf 134153036562613)) (lf 6241820749) (lf 3457357) (lf 6862963500321660567580))) (node (node (node (lf 927837191354310794) (lf 882782500161093644) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8523341883) (lf 13288128548) (lf 8523341883) (lf 8523341883)) (lf 69826438324271) (lf 1134996725959720976)) (node (node (lf 85837127663781805736280076) (lf 10066509844) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8043708269824413548682) (lf 91266847490086) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 13946297033705294348346) (lf 963862690173468712)) (node (node (lf 61026049777679) (lf 1126008766681628692) (lf 61026049777679) (lf 61026049777679)) (node (lf 1761367) (lf 16509747310) (lf 1761367) (lf 1761367)) (lf 3375389) (lf 1135009371618508858)) (node (node (lf 135801968320663) (lf 7748515298953851863062) (lf 135801968320663) (lf 135801968320663)) (lf 1144034166482518174) (lf 3408225) (lf 9371765739143089799212)))) (node (node (node (node (lf 13490266265) (lf 78074720927756) (lf 13490266265) (lf 13490266265)) (node (lf 12416622745) (lf 10335059994) (lf 12416622745) (lf 12416622745)) (lf 66527500509225) (lf 3482023)) (node (node (lf 1237015) (lf 84671925010446) (lf 1237015) (lf 1237015)) (node (lf 1548473) (lf 1044942872669356068) (lf 1548473) (lf 1548473)) (lf 1675405039931916340) (lf 734173611149213724)) (node (node (lf 855771350710796430) (lf 115454224138260) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 61028197556295) (lf 1098969576329035814) (lf 61028197556295) (lf 61028197556295)) (lf 139104664527037) (lf 819750800632234030)) (node (node (lf 11879702701) (lf 1126035154961088532) (lf 11879702701) (lf 11879702701)) (node (lf 8120901719) (lf 1108019656671526962) (lf 8120901719) (lf 8120901719)) (lf 3195187) (lf 981897979403911246))) (node (node (node (lf 42334217707533) (lf 82472767504396) (lf 42334217707533) (lf 42334217707533)) (node (lf 137451705696443) (lf 10335174682) (lf 137451705696443) (lf 137451705696443)) (lf 8255299691) (lf 3244411)) (node (node (lf 1253401) (lf 9002758783581515202574) (lf 1253401) (lf 1253401)) (node (lf 1468220762757857351) (lf 1098989367538040868) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 1684415537855774774) (lf 1144003926019784732)) (node (node (lf 1035927981128999074) (lf 13556596756) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 7583965261) (lf 115461874925636) (lf 7583965261) (lf 7583965261)) (lf 1056895) (lf 927840490224205876)) (node (node (lf 31339638579237) (lf 1098960780235407382) (lf 31339638579237) (lf 31339638579237)) (node (lf 14698569883) (lf 1099005860212752488) (lf 14698569883) (lf 14698569883)) (lf 3547567) (lf 1080983768276009050))) (node (node (node (lf 43433863667727) (lf 9224119711366920847372) (lf 43433863667727) (lf 43433863667727)) (node (lf 12685107357) (lf 11140382756) (lf 12685107357) (lf 12685107357)) (lf 139104396091565) (lf 734173610343907344)) (node (node (lf 120409073885339) (lf 882783599672721422) (lf 120409073885339) (lf 120409073885339)) (node (lf 15638012103) (lf 111061815083046) (lf 15638012103) (lf 15638012103)) (lf 136905775554745) (lf 1116982328389730334)) (node (node (lf 15637881001) (lf 137447141163028) (lf 15637881001) (lf 15637881001)) (node (lf 46734814781461) (lf 135253487173706) (lf 46734814781461) (lf 46734814781461)) (lf 3211543) (lf 1080963977066709046)) (node (node (lf 31339772796967) (lf 10067230742) (lf 31339772796967) (lf 31339772796967)) (lf 6241755165) (lf 3227987) (lf 7822338307344378200092))) (node (node (node (lf 10035389090458612408332) (lf 78067741655054) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 4228243487) (lf 15838576676) (lf 4228243487) (lf 4228243487)) (lf 62129856946281) (lf 756694357796782104)) (node (node (lf 12617752730) (lf 945838390622994452) (lf 12617752730) (lf 12617752730)) (node (lf 1679437) (lf 882796793812254758) (lf 1679437) (lf 1679437)) (lf 139105067032763) (lf 1134999476013858856)) (node (node (lf 855780697969049742) (lf 1098989367538040852) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 65426780905495) (lf 909834881834975282) (lf 65426780905495) (lf 65426780905495)) (lf 3359007) (lf 927851485340483656)) (node (node (lf 1107986675685179542) (lf 891795196973989910) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 1925351) (lf 3539297) (lf 9298113888429124780108))))) (node (node (node (node (node (lf 1597587) (lf 91268122460180) (lf 1597587) (lf 1597587)) (node (lf 3825655833) (lf 9002920917566147346454) (lf 3825655833) (lf 3825655833)) (lf 128658297077922) (lf 3309923)) (node (node (lf 10403111059) (lf 909805195020632078) (lf 10403111059) (lf 10403111059)) (node (lf 12819325087) (lf 107756703334436) (lf 12819325087) (lf 12819325087)) (lf 132507057856689) (lf 837759151089598488)) (node (node (lf 10551681742394114621454) (lf 1125982378402168852) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 100344827939109294114897932) (lf 9224263840848648126502) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1135045110511911098) (lf 837764099630121004)) (node (node (lf 1450033) (lf 115456103563284) (lf 1450033) (lf 1450033)) (node (lf 14430134423) (lf 1126008766681628722) (lf 14430134423) (lf 14430134423)) (lf 3522847) (lf 1135017068199903304))) (node (node (node (lf 109962438312080) (lf 76968230027276) (lf 109962438312080) (lf 109962438312080)) (node (lf 9150418326558640242840) (lf 84669777608730) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 136905372803241) (lf 3309941)) (node (node (lf 1252047979033067543) (lf 882783596853886990) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1630403) (lf 1126007667169984548) (lf 1630403) (lf 1630403)) (lf 138555110105300) (lf 819744752848519196)) (node (node (lf 1368227) (lf 11140382740) (lf 1368227) (lf 1368227)) (node (lf 12322920481182758518798) (lf 9224480013630762303526) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 69827243729007) (lf 954858789453594670)) (node (node (lf 11879686289) (lf 7453178242589612261398) (lf 11879686289) (lf 11879686289)) (node (lf 5973286937) (lf 9224281871739832057924) (lf 5973286937) (lf 5973286937)) (lf 3424565) (lf 963886879429279828))) (node (node (node (lf 112710479126669) (lf 882782497342259212) (lf 112710479126669) (lf 112710479126669)) (node (lf 4094124077) (lf 127553684439066) (lf 4094124077) (lf 4094124077)) (lf 16846250187) (lf 3441021)) (node (node (lf 12349284502) (lf 111060204470286) (lf 12349284502) (lf 12349284502)) (node (lf 963883583378350274) (lf 1126015363751493668) (lf 963883583378350274) (lf 963883583378350274)) (lf 1144050661371723990) (lf 819744752982736926)) (node (node (lf 57727649128487) (lf 16375513108) (lf 57727649128487) (lf 57727649128487)) (node (lf 50033618231379) (lf 135253084520516) (lf 50033618231379) (lf 50033618231379)) (lf 3285391) (lf 1080962877555081268)) (node (node (lf 64324987412517) (lf 8707610882799672016918) (lf 64324987412517) (lf 64324987412517)) (lf 120410684874907) (lf 3342663) (lf 1135043456478969976))) (node (node (node (lf 113810124955787) (lf 9396142092) (lf 113810124955787) (lf 113810124955787)) (node (lf 12684992669) (lf 945847186716147748) (lf 12684992669) (lf 12684992669)) (lf 1080994218401956012) (lf 819744752043212816)) (node (node (lf 8043618172539944263818) (lf 9002956941965119864846) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1486246156383649867) (lf 134151559610406) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 136905708339384) (lf 810740302842593320)) (node (node (lf 130304812884109) (lf 107759522054164) (lf 130304812884109) (lf 130304812884109)) (node (lf 102762974726248130400518164) (lf 135254024044626) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3408153) (lf 918836589504331834)) (node (node (lf 65424633159703) (lf 891795194289471510) (lf 65424633159703) (lf 65424633159703)) (lf 1794207) (lf 3359063) (lf 6715425577628246376478)))) (node (node (node (node (lf 565261) (lf 294945) (lf 565261) (lf 565261)) (node (lf 3825541145) (lf 9002956946363166375958) (lf 3825541145) (lf 3825541145)) (lf 16577781959) (lf 3178861)) (node (node (lf 29139004497941) (lf 1098956382188765198) (lf 29139004497941) (lf 29139004497941)) (node (lf 17114325175) (lf 127550328553508) (lf 17114325175) (lf 17114325175)) (lf 132506990739632) (lf 927831143637172248)) (node (node (lf 87421577519247) (lf 945840589646282772) (lf 87421577519247) (lf 87421577519247)) (node (lf 130305886822541) (lf 9224281855247157641254) (lf 130305886822541) (lf 130305886822541)) (lf 114852675792889672658419804) (lf 954857689941966892)) (node (node (lf 7583703087) (lf 127550731649044) (lf 7583703087) (lf 7583703087)) (node (lf 16577650887) (lf 127550731649074) (lf 16577650887) (lf 16577650887)) (lf 3260711) (lf 963882481382768716))) (node (node (node (lf 10403045515) (lf 891789696731086860) (lf 10403045515) (lf 10403045515)) (node (lf 34638576115739) (lf 747682203894595610) (lf 34638576115739) (lf 34638576115739)) (lf 1117024664621465768) (lf 3309943)) (node (node (lf 118209782161559) (lf 1107963581577854990) (lf 118209782161559) (lf 118209782161559)) (node (lf 46734412161093) (lf 108859033698340) (lf 46734412161093) (lf 46734412161093)) (lf 2023543) (lf 927831143905607708)) (node (node (lf 30239724216359) (lf 945847186716147732) (lf 30239724216359) (lf 30239724216359)) (node (lf 13893165199) (lf 14093533234) (lf 13893165199) (lf 13893165199)) (lf 14093889002893577404478) (lf 1116988376039227438)) (node (node (lf 16174686353) (lf 82466727821334) (lf 16174686353) (lf 16174686353)) (node (lf 67626072694859) (lf 1098986069003452484) (lf 67626072694859) (lf 67626072694859)) (lf 3350935) (lf 1135023665269669972))) (node (node (node (lf 918820095555379338) (lf 1107962482066227212) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 4094074909) (lf 137449289236506) (lf 4094074909) (lf 4094074909)) (lf 68727060930605) (lf 3383707)) (node (node (lf 50031738724379) (lf 9530359822) (lf 50031738724379) (lf 50031738724379)) (node (lf 1646665) (lf 135247849963556) (lf 1646665) (lf 1646665)) (lf 2039929) (lf 918823944785068062)) (node (node (lf 10920940896786848227364) (lf 108856349179924) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 120410819158163) (lf 13288456262) (lf 120410819158163) (lf 120410819158163)) (lf 3482023) (lf 837769597188259894)) (node (node (lf 93091568025198314593337364) (lf 9224119716864478986262) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 6241869909) (lf 3260747) (lf 7896026202248525037592))) (node (node (node (lf 927828394321764490) (lf 909804095509250060) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4228341815) (lf 1125991174495322148) (lf 4228341815) (lf 4228341815)) (lf 69826572574799) (lf 927831143100301328)) (node (node (lf 15944730714125) (lf 1125977980356378638) (lf 15944730714125) (lf 15944730714125)) (node (lf 129207314784459) (lf 891803990382493734) (lf 129207314784459) (lf 129207314784459)) (lf 69827377979451) (lf 918826693899681832)) (node (node (lf 129754989961356) (lf 945864778902454292) (lf 129754989961356) (lf 129754989961356)) (node (lf 16376307922) (lf 15838593132) (lf 16376307922) (lf 16376307922)) (lf 3244315) (lf 981886984287633466)) (node (node (lf 105015642742935) (lf 1098960780235522070) (lf 105015642742935) (lf 105015642742935)) (lf 2089167) (lf 3440987) (lf 6863008545114027376684)))) (node (node (node (node (lf 11342651537) (lf 1062957271447273505) (lf 11342651537) (lf 11342651537)) (node (lf 12416639129) (lf 1125982378402889750) (lf 12416639129) (lf 12416639129)) (lf 66528037642313) (lf 3375473)) (node (node (lf 46732801155093) (lf 82472901722126) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564861) (lf 137447141163044) (lf 1564861) (lf 1564861)) (lf 66528305913909) (lf 1116982327987077144)) (node (node (lf 12819095707) (lf 107756703219732) (lf 12819095707) (lf 12819095707)) (node (lf 129756131000460) (lf 1044926380397887526) (lf 129756131000460) (lf 129756131000460)) (lf 139105067245805) (lf 1135001675037114412)) (node (node (lf 3288670225) (lf 137447141654548) (lf 3288670225) (lf 3288670225)) (node (lf 1108003719927611542) (lf 134148204118066) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3522857) (lf 1144026466477916236))) (node (node (node (lf 1155085) (lf 1107962482066096140) (lf 1155085) (lf 1155085)) (node (lf 138001394393243) (lf 9002758790178584969242) (lf 138001394393243) (lf 138001394393243)) (lf 7449976939) (lf 3449251)) (node (node (lf 963857191877664914) (lf 7305658328797149446158) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 116561924366530) (lf 1044946171204288548) (lf 116561924366530) (lf 116561924366530)) (lf 69826975031351) (lf 1080953531236483100)) (node (node (lf 161631833538599) (lf 409620) (lf 161631833538599) (lf 161631833538599)) (node (lf 7583965263) (lf 16509747250) (lf 7583965263) (lf 7583965263)) (lf 17114816703) (lf 837768497676632116)) (node (node (lf 168229171789875) (lf 1044917583901655062) (lf 168229171789875) (lf 168229171789875)) (node (lf 12765696388745191374874) (lf 1062960570116702282) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3473729) (lf 1117010366271782998))) (node (node (node (lf 25840603766799) (lf 7305658327697637818380) (lf 25840603766799) (lf 25840603766799)) (node (lf 8389107741) (lf 7748515301152875118618) (lf 8389107741) (lf 8389107741)) (lf 139104396091627) (lf 3506559)) (node (node (lf 1270064576834289691) (lf 909805195020877838) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12101532535098593321030) (lf 11140481062) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 113643749955258445145505848) (lf 963859941058854942)) (node (node (lf 128105521160359) (lf 7382384660) (lf 128105521160359) (lf 128105521160359)) (node (lf 981902380672499858) (lf 129755928952906) (lf 981902380672499858) (lf 981902380672499858)) (lf 3440913) (lf 954863187500105782)) (node (node (lf 16376070325) (lf 111060741341206) (lf 16376070325) (lf 16376070325)) (lf 8389369941) (lf 3359055) (lf 8043555121041219354652))) (node (node (node (lf 10035244966473436872716) (lf 9076680866765797359628) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 4228309039) (lf 13556596772) (lf 4228309039) (lf 4228309039)) (lf 69826438094895) (lf 1144003925214478352)) (node (node (lf 85837127663781805736230924) (lf 82466727706644) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8634004080183119200394) (lf 1098969576328544294) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 13946306040904549089338) (lf 981877088682983464)) (node (node (lf 11142328850567662002190) (lf 945866977925742612) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 65426781003847) (lf 16778215534) (lf 65426781003847) (lf 65426781003847)) (lf 3391773) (lf 1144016570873266234)) (node (node (lf 855785096552431766) (lf 9002893895968383074326) (lf 855785096552431766) (lf 855785096552431766)) (lf 1056861) (lf 3440993) (lf 8043618180232095678508)))) (node (node (node (node (lf 11275534480) (lf 639588116256112652) (lf 11275534480) (lf 11275534480)) (node (lf 16711622837) (lf 882790193923653658) (lf 16711622837) (lf 16711622837)) (lf 1621361844068098088) (lf 3506545)) (node (node (lf 30238650343447) (lf 693632415322816526) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548465) (lf 1062957271447273508) (lf 1548465) (lf 1548465)) (lf 1675407238955171892) (lf 756694358065217564)) (node (node (lf 270367) (lf 7382269972) (lf 270367) (lf 270367)) (node (lf 43435743043599) (lf 1107976775717994534) (lf 43435743043599) (lf 43435743043599)) (lf 139105000128700) (lf 837765199141748782)) (node (node (lf 11879702697) (lf 6125012669280108625942) (lf 11879702697) (lf 11879702697)) (node (lf 5973401625) (lf 1126035154961088562) (lf 5973401625) (lf 5973401625)) (lf 3277107) (lf 1080977171206242382))) (node (node (node (lf 5167620109) (lf 84671790792716) (lf 5167620109) (lf 5167620109)) (node (lf 137451571470490) (lf 107762474844186) (lf 137451571470490) (lf 137451571470490)) (lf 7449960523) (lf 3277179)) (node (node (lf 84628054252200188107210772) (lf 9076545759876487626766) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 179225630408775) (lf 1107996566926999588) (lf 179225630408775) (lf 179225630408775)) (lf 140204444672215) (lf 756694358199435294)) (node (node (lf 1035927981531652258) (lf 14093533204) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7583965257) (lf 127556503011396) (lf 7583965257) (lf 7583965257)) (lf 1056893) (lf 954862087988478004)) (node (node (lf 64325255864371) (lf 1107967979624366102) (lf 64325255864371) (lf 64325255864371)) (node (lf 16846119115) (lf 1126029657402884204) (lf 16846119115) (lf 16846119115)) (lf 3211591) (lf 1144034163059310682))) (node (node (node (lf 1216014783430770703) (lf 9395650572) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16980091067) (lf 91262820859940) (lf 16980091067) (lf 16980091067)) (lf 132507057627309) (lf 756694357259911184)) (node (node (lf 120409073901723) (lf 7748524301755060109326) (lf 120409073901723) (lf 120409073901723)) (node (lf 15638012101) (lf 115459861659686) (lf 15638012101) (lf 15638012101)) (lf 136905775456441) (lf 1134996726899245086)) (node (node (lf 1044936280432255142) (lf 891820483057057812) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 64327135158293) (lf 137452510462026) (lf 64327135158293) (lf 64327135158293)) (lf 3277079) (lf 1116992774085738550)) (node (node (lf 34638307680295) (lf 134150485868566) (lf 34638307680295) (lf 34638307680295)) (lf 8389369885) (lf 3277139) (lf 9298077833243826683932))) (node (node (node (lf 9731956877) (lf 747675606019375118) (lf 9731956877) (lf 9731956877)) (node (lf 8523341871) (lf 901156) (lf 8523341871) (lf 8523341871)) (lf 111225898279995991999184944) (lf 774708756306296856)) (node (node (lf 103364630364300) (lf 1044917583901540372) (lf 103364630364300) (lf 103364630364300)) (node (lf 59928551710789) (lf 9002893904764476096550) (lf 59928551710789) (lf 59928551710789)) (lf 140204578660539) (lf 1144006675268616232)) (node (node (lf 104465417232550) (lf 1107996566926999572) (lf 104465417232550) (lf 104465417232550)) (node (lf 12618104419557713788950) (lf 945863679390810162) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3408159) (lf 954873083104755784)) (node (node (lf 1107989974220062870) (lf 7748542320551616135190) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1892547) (lf 3162467) (lf 78073982910478))))))
set_option maxRecDepth 524288 in
private def p21813 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe9462645f187aa294a2f5c2150c6913662a084d889a7150426940f5824203d2079c12101e503c609080f081ef048407b452d8a7a14b2297c53d0a5d14a629e85288a5714f42954077824a01da26ac54109a901f6092807c80f3049403c447f8a8611fa242c5430909030e09180c2817f048c05f40c182460302288c53f0a21145629f85148a1f14fc28745138a7e144a240c543090116be2fd85ea8b0b17ec2c245a38b5e168a2b1c5af0ac515ce2f885728ac317c42b045d98c3a17622eac61d0ba9166630e85988bd318dc2f445c98c6e17222e9c6450ba516ae32285aa8c17185431246078c7618322fec6390c4517e631c860a87f7181c1fd43f98bfa0fe22fbc5f907f117d62fb83f88be717d41fc45b98be60fe214ac5b9052916de2db829499370a945e94107823e041a084c11f0211042e08f810a80f7049403d410d823e04325f6c43d17d9319e1288c6698c704946314c458a863112159c2a505650bde15482f6856f0a9415b435385560d4a1a8c2ab06a12f062a18bc085970a9c16542c7854e0b1a164c2a705910d56155835486af0aac1ab42f385520bca17dc2a905f504ee093813a85eb0aa417a42f985520be209ec127027904fe093813e98a30a9462845b5852a16d42cac6370b2932665458c978022254264aca8d0022254a649c3b105d5324616782be8b6316c414a45bd83c6162a2ddc2950b7a16ea620c14518f11816014807f00a11806043810f1881167e03f806e8b170fec30086050c7618542c5859f026a04ac0da4c73888210e45ab4bed886e2dc25e4c02f18e5184e1bb8c90830b0fec5e486128303060414d818485ff0bfc5f64c75887a31d25e8c43d06462f42648c3af181d323e1bc8bd0991b2f541754c8b979a16725f4c23117d132261be82c2990f0ecc1a64c8589a212ea316c6150c5918fe30a863e97bb10fc5ee4c83886e2fd2640c3ab0699304e60981368b831704161462b8c56184a63fc43d0a4e151231ec441076a0baa2a2c4f70a8a18f22e0c5c118fb10f4293862b0c2611ea603c377180e0d3263dc01b00dd31e6602813498ef07845f34c758a4e11ea639c10f00e931c62e5847b0c2318ec3084c6f982e04da304c60907f51fde06687f698db0ed42208bda98d7069c04244838a86120a057c0af18d3085c0634a53855e0cec183455987f2156408644f181a213c40d98a5298cf14fc1eb84990a29310e0458c42989b02441ec8c4c98cb187c2adc5fb0ab5318e0cd834300f13186204840698bf0a9c16d82b298bb2f2c1b6464b8c9615ee2fd857a97970b6c0124587854e02245e545518aa2161a62dc2db00450ad615382db056915de16d80208a97048407985770a96159c0614c4b805e312a626c123189931660438c4298af0a5406085b50ad318dc2b4464f8b6a0a522abc123018601f42b486370aad16a632785a88adb17ec2b64c55806200222acc57d0be5153e2a785588afb193c2be4c4d8186313407b46298c7618a2629c23117cd300e1a48c030369314616f82b2979f2f3c1fd4c278242309a627c2df06e517fe2ff83fa97d70fec5f582e6989b15dc32285668c37153c30d45978aa2165a625c087001131261588372988f00cc0044c4583360d0c24246438c8a190a621c02b0011310601780ea987f08f40754c3d980a04da61dc08b187300bc00444d7852a135c2a685b4859b0a9c1664c2f87f230bc1b34c3587f230d42964c3787f214c461ac64d0be5060e145819f0272060a619c25d17870a0c15140e785420a645e140e581ce000407245b38b660a52618c47d08f130b615282b497ff30b414a43f784060fda499c1e1126518d609c81f68abb2ffc2ae454d8a9a18d20e6c26f039930be2fa85e58c8a1792616c5b10c9b193c3264ac7958e0ec456041cd848a080c0d98295185a07322d2c6450b4930b62d286450b6515be315856e9857110c2344c29885613a21fbc24f07ed309e07b81d10af2169e31b85a6984b09840ea43f7836609bc1fb81cc9847110c2034c2187fa142260fc28304753036606855c983b10fc53f4617850e04722eec2a5080d154e2e685dc80bf017c2c6862b0aa514c629e85308ae319142bb454781ae15c42a385cf05d5179e32785e68baf185c32785d68c1f18e43074c1b980a04ca60cc60107f50fde2d285a70a9615342d98579052a0fdc07b455f8b1e18542af4c1398260afa2e2c5f10b89164e5ea82be8a9315242c94c178b260b0c2a485c6982b0e2c05d4bfb83c62fec5fb4c138b8a17c42c84c118b7e0b0a607c2c3069a16fe2df8c0d8c76176a2e6c62b0b9903be154830b056d035607780d4981706dc601834a8bc317c42f04c07980e0fea604c3fb0696301e30285df8c2a177a602c3fb0b1618ec3004c038bc217c42d04c0182ea04da5ffc63b0b392ff60f18be787f62f9c0dc4bfb826e2fe65e3859c97ef078c0dc4bf58c0a0fea5f9cbef17e32f9c1fd4bef838e06da5f6c43b17b52fae5e485cc97d307241fd81b717cf18145f2c6150b3d2f8e03f802900e12f8617e8bda97bf2f641754bdd87f60c7430382eb0ba317c42e84bdb85d22f662a285cc97af0b0c5eacbcd0b952f4e014800897a30fec1618bcf8c022f3631d85be8a8b1514301c60307f52f2e1c58356979318ac3014bc78c76162a5e2c31d05852f0e093817c97830cfc0cc841b0905) (ReplayFast.packedGroup 6 0x48c26b45b7823e30d2137c4370c0d081613785b683d308140f44db1833636c26d3c18f1b4d36161848d848c9709543254d9b8686366a6cbc4091b2d36562048d949afb0f7c6be4d75875235d22bac0310ae936260168d889aa3085c6a84d55888e35522f5c28b0bd5370e20982cc82df102c0b74dc188260b2a6dfc22509d136f611280c69b7733fc655c377195536e611080c69b6f004c43e4db58612317a6d9c29b054207da6d8c34300f231946cd4daf86fa0b026d6c62b0b1936ae0ce817c8b67048c10585b29b53063c24145b7848a080c2db4da788e6120a2d4c2a1053e074a0f4c27f073e028c25b812f018207a42d485649b4b024406183670bca159a62bc3a90422315a3edc0cb0fb5368e01682f89b430c3c62f4d29887a34a26cfc46b08f136761c483569b37066c240461583360d0c30a44bd8a4e12f26ccc445005a0c3417c4d9789b610b26cac4db085d364e1d78bda89af08441d484d68c67111c20344d98c661362668c5f5198317a41bf4aa3813e081c660810c8abb0ddc66842bd863a30b415b82cf05fa157415e49219546248261cc40107fe30e26c8c2d314c5098613081d29b1f09a40ce81689b1b110c28445078886145c2834d8b82da1c2a6c4c30b05e933c62238cf09b0f10dc2ff4d859ada346a2eec4090bb9360e13982350b5a042a648cc910565360621e8c1a88ab10dc22a4d7f86da12b22bac32b00dd03ce07981090afa15d26bec2570a2135ee10d8213027905be16e82c882db05b414f816e9a2710fc6894d7983360d0c2414d7780ae09f40864d75842213526b9c3b3069535c6018832b05ed2e26208840683df07bc09f4b8386f20d2246ac8d517060c841918b8097072e2418f8b829adf12544f748d78a4212b246ac8d911aa0c7446b4d6d87c60be26b5c3e1059935a6286849e9acf0d2c3138cb09acb088405a4d6387c635861f48356931f0ddc4c74d5f878a0d5a2dac5b502950bae19082ea9abb0c4c2334d5b84ba037407e4d59834a096c1514d57834612322e3c4130591158e05482c30ac6171a6aac3c505f11816014807f0c0a013c13380fc99db130c6764d5381120e341a94c29844630a2325c3df0082114c07a864b0a25354605680c69a9f06542404d1b8612346a120c401085d08fe18782b283b308fc14b824083af076414e81d68c4f17843134d4d86320afa6a5c30b18a1352619582fa9a8f0d7c6044c35850230d23f2c2810a5d181e60c860719a91f8e326852e8fa31f443f280cf0fc5351603f80209a870dec31a4c3183c206d20c2c185186135065f281b49a7f30146004d3d80660f1c17c4d3b805a002269cc02d06160bda69bc43b17d50b9e18f82e69a6b0bf41734d3386ee18d225dc1e5097534c60ba8c1a98b701fc62d4d2f86de30b2696c5fd0bfd04ce0a28132827304e40bf4d2b824e0022694c18518e9349e65582c29a4b171415f4d238df21bfc23886e498c71ccc237872c988b31146328c629a43134429384b9897218b45fa4d1f97e206d22c9c43f17d511ae23583fa88473064303842285cf164c1734d1d888a00b418682f69a37111417b4d19810a06ac012460f8346122a22ac47d0c1e115268bc28b1a2b085c0fc4d13863a0b9a688c1e30269343e143823a87930f2404583569133079c44c4d0d84761422685c1e50371310e1558c4298770aac61d4d0983c606d224dc4d10935341e1ad89309a0b06a42454d038c060fec2e685c519d5163e316858e99430ddc6504d0191ba004c4464cff86ee0b025ffcbff0a5d33f630183fb0b9a1784173834906320dd41634bd58762180c1fd85cd0bc22f5204dc60307f6173404d4cfb863a322267cc3ab06ae0dd45e24cf7802225ba04dc5c5013533d62838cf387ca140a678c5090a02097c2914cef82b20092676c21909c923fe04488fe99d70c7c04d4ce9802a00444b14ca38022260a0ffc35106ea328a0fec1ff053207f204dc09b057d339e0f28be699cb0da46164ce3886210b411184e499c30044497460f8c1e17fa66fc369056d3376206815703d604f266dc0f901c133662a9834a99af149425e4cd588fa1082669c40d02b204ea0a9c1530275257e00a895e99a30d7c1a4498f8762263a4afc01112bd333e0f28cbc999b0b7c6164ccb85ba0b2a664c01112552f3e5e78bc485b3102c16c42bd863a0af2663c2db0595331600989109987079c09b4cc18b0a0a522d6c5850b590b6616c82ca99432f3c6508cbf985a0d6431a4a63979e0b02311c62314c532f60e381b4997707e465cc217016d32de1678359185932d61a58cb385fa0d6415b4cb189a2127231ac63507f52f5e18f8bd705cd32be15982b7059e0d64656c2c1195716fc1a44239846e08e2654c1b5012e0d22653c1c9036908e611c82a2994b09ac08046338c66190c2884ca3985a328616782c0993f06ec2554c9d86ee0dec4d94c4d950e2456009891495470d6c1af891692432a8c1ae8920984f2a64009891897ab1874175837506320b32529c3b105920b2c18c8375131f0bac2a9861c8c8b00444c7463b84d2148a31cc2cf06320b22015c02b054a002231bc4d10977306431484ba8c6b17841a4455d97aa0b9a04dc2e7059e0bf41594095813602540da855d014d189618082e68c470044496461d87620d3230ac4810c3617da306c24f184d0fde09083f68bf7)) (q (ReplayFast.packedGroup 6 0x34e1d880d2901f098c0e94809901200444074a3b84fa042a51ac213178528ce28b8443145b33cc2834a25944a28b41d883b3174d28b65d483b51745289652c8a57075e2952511ca33145a28941d78a2294672b1c1da83b3156928c65908a35076a2c2a50bca17162a28cc1da8b08942f285c1d983af1461285e50b8a3a88bf117c682492f925e2bec57f835f125524be5888d07125d2c461b2835d16213afe12282090b613af60d780849b5f06d42ce8bcd1b5d3aee14581a305453ae61b483529ac30ff46b04eb7851a07e275ac3ef05f537f625484cb04c637f2759c213043212a2758c1d9047a0a1c071461d84b2074a2a9c61d0aa6315a757c3e11ba13ab61f585089d570f841aa4ea984622baa753c7390e7a0aec3a14ea5824e3a8e52e8ea18022249a671c40119c53a7e00a8ad890a700344294e9d81c20f9c0744e9b86160aca74ccb4302ea2b6274bc72d0e02113c3984e3f86b638fa719c17516692a8e13c8aa29c5f00b47174c3587b230d2303c5430c0d16de29e85b696af38cc5ab4b89824e2e226e5c4471b9538ce21d8e329c0f003c7034da7866e369a6c2c4451b090f2e01983ca9997102c6654395881e0e5274ac07f00453a4e10e81d49d230f0417d4e8f854e2f4a319c2a90c653a3612d823a9d17145c2804e898006101a5c5c40d17153a1e00989489d0b0fa42664b7f80622dfa741c12718ab0aa462a4e8186560b32615c517185536ee28b8464972b0b4c6dd43cb888e0f2a5c5c159027921ce5c58b951a3a21ca510c35d127526ce5108087136536de1678db69cff10cc73ec1ad091539ee1bb83489cf315f4086450b86b213d65f2863f036e142c27a4e7787622d7a5a8cb51087a2d3a607c379075e0c746074613863a184a73ac51708c52e6e21f84411735190621f8b3489ef190427b4e73887e2d8a738c21503f139be01280210356057a736c43f17a939ae28b84ac9cd30ca41664c0183c63002733c43f12892c6e575843d15c92c6658d843d16312efe5a9844116d12eee5af843d16b12ede5db8441087e2efa5dbcbbb087a2eda66cc3b119b2315a2f3c5e707012c3e00380051845285e1d88b0e9417282c220843d1409282e505843f142d39664ee843f1cb1390e00a8e429473079451c4e6583c207945894e63838e347a730c2311a15397e1f784c69cbb129c13281d2993f133c64f4a2b9456021c4df4e5b888e0bea72cc9d7010e290a72bca1d010e26b272ac42b09cd394e298810d0aa3154432c4e5189b6131a174c3b505d135a60e48d689c9f12b4253821f09cd393627384aa9c3708c45fe4a399352078451c450b8a16386a725c2311509386e0dd84ac91f723ec044896e8bfb0724558459b8b3617f465846158a8218524dece1b137907ae0f581549c932b7c04489c09c8f27740448b629c8b261c04489009c87004c4894e418392347a66ac013127d18e631c8cd49bc710dc6f14e3f86ca24fa71ec29d018d353621d8d4c9c77201c14a4e3987120b3206bc0d7037138de14d816a9c6b10fc1908bde9c6710fc5b74e3187663022717c32905f538b6145817c96ff0cac5bf4c05980a38ae0f08c009c5308c45a84b7f9ad60bea4f2c9e501122dfa713c01511f1211e00988469c4b06bc0d680229c4708642744e21802223e270fc9d1010e28f26f1c47d1bc5258600889609c3b2a6c04489b09c37021c5144a1f9362021c50f4e1991ea022449f4e1791f202244b1498391e6022449748ff91fe260a70ac8f5010e242a709c9d301122cf26a6c43716b124364bb808b12192f8e6a68be29c2317146db4e0f817a0b3c0124e0d801a00444154ddd801a3772423ce07108d382e00888289c0f00347034ddd802220b25c1c0151bb916fe6db85bf17053826421800f14e5381e00589169c0b06ac0424e039086002c4894c3186ba30c2700c1c5106937fe0e381c5128d30c61ad894697f330c45fc8df281af035c2b985a08ac70df40f285629bf337e45434915802a2452662c01519890f2e1e582fa9bfb084c0e94dfb802a37e6008894c9bef10e46294df5802229ca6f9c1451be524264788087121137ce0f081349be309242fd4def966610dc59a4a279376021c5134ded838a347a6f5c23108722fca320c5a30c8125b6008896c9bd300444bb4de780fe35146f2cdb90045378e23c8dad026537860d082a29bbf0de41614c1186f230445c14ddd802623c26dbc3790581221600a8884914f36dc4534885802222126edc2cf06ea37026ecc1a9035e01425e7c3e105f51fee21f8bce8fd7372446347e984b207523edc43b11991f6618880528fa71f643ed87d3019e1faa3edc0d10fb51f663ec87fb019a1fa26ebc25d01f937560f28d1e9ba7231c21f88ce9ba30fa417d4d6583d6359409e415582aa04f26e7c37306a5321621b83fa91b723640e388ea82cf321444781c511b505960b38165054532160e381cb1105315e1d882e8981b303405348e7802222322c7c14503ce04d42c78c849113222462b88e691130d6c4444dcd838e34226e5c3c51ac3358417d4c31838e30c21cac3950595372622088d29b8f0ebc2208c089b8b071c4684627837213dc0ed852509991276313849c91130d944444da5834605f262bc35b06ba223a551c12315450af621f82bc830b10dc0c24c35874a369230ac12318ad181e092861489af) (q (ReplayFast.packedGroup 6 0x3ce06680f284a73bec62e41d1880a14040e886fd0dee1afc27886ea83a3049c0978a170f7e1a540f487b2839f009420082010e6a1a0c373874b039e0b840e8871b025e094c166874307de07a43a642538e361d2c093840507d20f841f5873d0a021d143a6847709da2c820e8c12705420a640bf41cf8a7e1a0c0918735000a049c15882db06d21cec1cb83db01721d0c051839f018215a40e685f5025e0cf438d8d570e8d07364e189cd06ee2712007c2250446007c26e84e10922087c10c8201053a0a8414c84ad1d56073415b800f00fe039c129856d039e0fdc00f85790d0a074437445798af2169404b896903c625322d2c67d025e1a022bcc12714c224ac0e28aec8adb00dc2488005000603b41ec805302d6145c11e856d0132093c07b85fb0af21a1434385a7162115b63418df10e6d073e24881cf07ef1cd438d86e7074b04bc75241cf803e049c1fb86e90cfa1b9434f8123074a025c13b804501861b8c2b3856d049a06242d28295039e201c0f1880a87ef049c0e886850cf21a0409780450cfe04a4488835d14cd07460938123074a025c06185670ada16940e8824d0a9616cc0978929038224420e8c12703a204a42a5818b07ee16ce38280450d4d152e38080450d450fde09782771c75094e01b801f024e1d5c39f86f30d221e343938123031604bc13b82530d6201143878129049a20342da4253849e023c1ee80f7100e15c42d9400f89c208941118025003e086410f84dd039a0adc1708eab095a1244202840104020a741508299010a05a40808d71065e3a241668ef500c60f841f5823b0a120fdc2a5800f0e7e1c3c37982530f51152e35086a50d3e1ad4129c1291535003e1ec8253001e1a0c3e983a50122152a007c2530f8e1adc007860c8d6f0f6433e86eb0d7e1bdc1d280d10a950fde15b8f0f144a1d6c38987450f221dbc3d486b5032204a402087c707ed07360028025003e3aac2488201053a0a840e6808502d2040435b82ad05b63c3c1cb80b90ed61e9c3ab873f0e1e1a4435880a3011e04a4478476b800a02e43b58c350d4e1a8435286b302521f1c05188f08ed71a0c33f86930f8e04a44918c9d12391ade202840105c22dfc18941cd895a009400f849104020a7414c80370092011c03f80e71e2235ac22d8517047a0734379867d0dce1b8c34f824d0bf507363b5860d0d461a9c35086a50d6e19e4354818f02521f1c0e6460d87b2094c2fd860c84a70924129824f0fd91dae39387570e7e1c3c3d586910d621dac0c7808f025207362a1812303993c460028eab004a049c15682db1e1e0e5c05c8f110e4e1d5c39f86910f4e1ac4097808f1e253c4600280b9024e3c4435186a70d4a1acc33c812f0f8e3c4e05188f29e230f6461a860d8d0619fc3e381290c193c3e379867d186a1a7a1cbc3ed016a0e5a786c29d0446086411282a10532138c291851f0a6613341c783e907da0b840bf830f003e01d40424e89854e0b341f68e8900e939c60938e708aa304242a8852c9e17150c0cc85b09e13125c10684d49a2b0a0c68a4f07850a05fa2afc00500060764142855e9e0b049c0c049f993f226fa781c75905761d42780c19f02f93bfe00a8b4692932a0c00889489a2f001409380b71a2e02ea77ec9bf00222412755c0051d553bee002840107063be676882cc93f300544fc45738ae60fea3e3c099012e19e23d7c7c70f5e125c3a54e5d83ae087472e4ef7800a000c3b780cd0d9535ae1708d6b062138be72189168ddb1be437d84170dd935ae2028401065235ac7174ef5800a000c08a80e300ea03841e1828504be08f2779c77708ee1c7a54dc0050006288c75880e89243248454d8ac506ca2472027c00302da096c0274ef18022251a777c015127120ae0e5882a9b17112c0b183011b153bb60088936809f013c0d3816a9c7f2ca45a48231147d30c671f8b3d06be24e25a2cc3116893bae12d81689dd3000c00b804e88bb09a422e81a902d53ac600280031d613b9e093819d02fd3b9612d823b053605a2771ce2d0e5529265248a1c9cef39dc5b44ee194860ebc5224edf800a000c12c8eb089b3051426c4a49907e058c524403b807200ec3854edd880a05b423181a902d13b6e275823c92b3049c481893103c2256276cc19b00f53b5e661805f820a017a2afc0e304ba08f2054c1e1026e157c0544ed5887a34fa654c59d0bb632a2769c26b01f93b461f183569d9f0da47554c73875e2f7a5dbcc73176e10ec5af4ecd888e2dfa755ceab06a51dee3bc877b080d33be0188bcf058d31a60d4848c81572e2c67780ab18d1335e66b85089d9700c46c24073851601ca764c2db07160b1c1f185869d8f0a945c44ec588862e22761c38907912d5e6a68b569d830c7431e434f869e0ada71cc40f0712331a6f0c4090999189621d86249a0f0c84682c43f192533ce28b84a898d70c241594c47881e38e25e1c323058511ee191847a974f04f40cf813e9747110c67a415182a205e409d48b9856e0b8245bc8b911760c7445b4b15852e074a588c2030366073a585c21d018d2c26159836c95ff0aa462342d785760b5a201c2a908060a9418984688d13049c0fb46878d0e1a240044afb84ce05a2563c28b1bc12ad60d381688dab1b5436980088c8f191c2d381d08d971b24365800894b3011463540ff808e03fa52ac0470629) (ReplayFast.packedGroup 6 0x32246458d0a8ed73bec57f47539b320f8c68e442389a2108a38ac21303f20a5c0ea4713882604f2387c5c707d2370237ec2e100491bce14f82a103a91b5618f8d368d6f0fbc16646b5878a0d52358c1ad042a0a8a34cc299052e031c0808c5901f9175e02e84771ca50c9e19b84731b4e175c193468d8342021233ec30701ee23ca2abc1c5039228a21d3c4631b1e119a1a0c25f0545082e1a083a70416023c2ab46799af231941294429835a10a42464649884a139a30cc4a109d11836139810a8bf7116c24545f5896214b2103c4a109c9030610380c087470e8c78445b3868e33422b6c2b300463a6c11f8a548a2b089427244ef896e14b2271c4bf09c90eb62a1827508de13bc5ff425386863b62111ca75169a058c4304219870a0d5a0f4c3830112161c1f380b6829f05d4469406383ce0df4053400f801e086403183ef08020fa426684e3000a0f8c1ab82250aca0fc41298223043e007c01282df0ada10941b5814f0d0a1d6c3b187590e3a1d743ab81cf08e20d1c506414f880213340f4812f075a1c6c3998729039e145207bc1e51265018e07b814f04a6003c111821f04320894150801f09c612342b28127053a0a8414c806302fe02142d986830e7a1d1c38d8473025e272404f80a30d8a0fb43a145b3824e05fc2d985f5074a101439683f70e4a11bc0b580490e66118c299851e8beb3a940028003080a04bc278872d08de1ccc29983eb07ca0fcc11e82fb0e560d5c0758a228b6715ec5348a9103c226ea2bdc567028a2ef40e38b8e8acf159c58e40f7829e003c093821f04320a8414c87350eaa03dc2a5875d02fe1c742398b1d14d2159e0e38af481ef089410c86850eaa087c0a78253024e088c100829d05420a6400f854b0eba05fc38e80f7028a11cc53f406385420a64093817f00061004031807507e613322a5c2a10919053e1118225029e137e2128024829f159c11282190bf6137c129800f0446087c6718565082a080414e82a105320b740a7424f8332064438a414f824e05fc1d684f101ee04bc3968199066e093c0a785950c321214225852302d63a5a127c12f0e360fdc094816b02d2152c68e807f011e0c1c46a40f78e6a1d7438e81991b4e187c310857b0b2e053c094870502d2012401b85b30ea6093c04783dd01ed159e20a8253024e088c10c822504020a8414c85670eaa0094212875d033205342ca86191b4e05fc38e456789be094c00780050446086411282a10532009416f82dd0ace0e5c1b98eaa8b4b1c943cf84710f49159e093817f0ace00142d283e51b9e07a609381e88b4b000c03a8005024e101417d835706d624bc3cc87270daa017445b4567800a049c1f683f307ce0d5c0bf81e986d624bc34887b10e4e07a43d34565800a02d41f680b889e31d540978724875b1694342438f871e0b32031c12700060a8414c806284a7088c2b386f109e2003c27182250cfa048c10f86e704321ba40028003080a080401284250df2150c19b864901721bd4129839f09c2030425b85650ad21bfc2be85f507ca0fcc17d86f70d7e18341d682790211192637c86f10cfa1ba4002812707d60fb437f80b50d7e11bc04f89ed1392078c2704567843e088c373800f043208942b344f1843e088c3738225001e08642b3821f04461b9c10c86e9001e0014001829d0532192429983e507e6147c11e86f70d7e1bf437580eb09e119261128223004a1bc426f821f0dce19f410c86e9001e049c001840508021bfc266838f07260fb41f082e10d7e0bec37b809f0c1a0b943778f0d05621bf428086f309da025c483460d940e26d40e389e88bf7088c112801e80e31be432f86f1024e000c37f846f02fe1b94038805b11b622aa2dac1e30b4f279c1bb89ea8af3078c4e4456788020fbc742867d0dd200141f783f107d21bfc05a81cf0dea145625b84e193e226fc0e38a1882c30bf4001840502c204a401e845300a211a442544dd87d61402226c0cb13450fde37281290e010c1e0f081e31209094e37480a30de9073e0e78759013e1b5a0e8c005016a100416482b30d0a1a2c34686910d261a3c33d82af057602944f941cf8142028c36340f38d561acc15d86ae81cf025c04786b080c70fb40bf8074801f13742708491000a049c111821f04320894100829d0542007c012800f0942073c12982e1055a0ac41b48397017203cc0e883070f721a6437e80a3073e0734060812f0aca1cc42be80e700c6015436f833d84f20432183c01f053a0a8412883f7067a1a3434783db0666159c2268515060e1754324444d88961134229848f02d61f322b3c03702d2040433f80410cf10fde14e82a10f361e3c1ed833307ee145432485d5060e00dc0b481010e22010435943f7853a0a84225844d08a6123c0b587f8867b048c0938201053a0a84051839f039a03042b385690c860cf41ed83df0dde1ab409781010e4601fc073433d8a7e17d428a844b091e0cf43c583370f250cf6199833d0f3d074634287530ec21d643aa812307b60ccc29f8251073e17cc321851508961134229848f02d61fca079c0050006101414e829907c60fc41f7850105f208f407580fd0ada0744342871d0ea61a9c3b087590eb61b1c1ed8257011e09f405080f283a3001400180eb03a20fda2b6c06501cd0fde34086a30e621ca439586c304ae0f7c04780a304f2)))) (q (q (ReplayFast.packedGroup 6 0x114c00c828107c607440388209049e2c42181c00f080a10043bd86cf0e161e5412a8709092230a43f4852885ab100426384cd001e101428182830d12027428084af09d60c0c24882d507420cec38486ce86771244202816508d2000c1eb823b0192037402983db0ce20cec3bcc6c10dbe192c34e43d7859e096458484ac874310141dd850086070b3c15983730802131c00284cd001e101428182830d1202dc27482cf056614040b28469095e000c27585b7086204e43bc8c3300a60f5c00b877f06061e4c19f83a08eff2a84006887486070abc18187b104fe1c9a3bcc00f02b613a22dbc48b053e121e1e1823a88a71bfc3d8871910e21d3216ac401098e003c20285030a02133414181650d12027425787f305a90596746825b01ba3b740b2804e85ab124420082cf05960acc20285010a0613ac61584870e1216dc1cd87b90e22114c5d082d517551c263cb879505021f9432886570c8616146be81090d5a0324377c25d047516de19d8d5b07b5121e16782b30d821b7c36b86cf08a60e6c40b848686770cec08f85b70e321f2c22984868ce3100416782cb05a20e6c111871087b70f6c1ee86ba8a531b3c3cb86ef0e761c2c08f82810412064458843a18f1a1b3c1d08796819f3bdc06780cb0db10c0e19d82af0f4e19c436987ab0f620e6c0928aed0a521954181861b1b35181e3bc87090efe19ac35587810f060f641cc84510c0d209e72e84aa8ffb000c2028d6d06611f8609784731175121619b84848fbf0f8c1f789f2864f0aec19347dd850607e21d0c3a10b6d1abe0818375039e029434245f38d7a1a8c03b86ae8a972ad401144878a7e0cec1ed85f30c86143a130c517094e39ac10f8261090d141e1bd81e70eb1121e2438e6b0a2e110c3ee8502890f145c2538e6b07ca110c28b8465043e141c14482590546121c2a547dd894e096410f81d28ea3123414d823a83e30c746468bc483db07c40f682a28e8b05d476b44f789ee342a39cc84d0392071c41346fd998a1b8e6648a608273067c14581388d3f104c09d469b8782362232cc5170629193e28b8c2b18d2118a2fbc0011d9d175e56281c915190d961b2890313ee0d7450743658bae23f41b289f48be3194c2f483808baf0d7c1ad88f887af175c2f883d707b21f7a2f8c5d70fba0f7c3fe45d787aa0f6c1ee87e0804f17dc01382a7054a0b842eb848c8a9714cc2a584e68baf06bc0114595835e1232294c53d186d009e013851d84ca128a25fc45b06210a56328857f0a521b843998d770ced07463a6873d0d8a06b603b871a817b0fdc09486c10e321c3403bc27d0bad009e0138077017a003c002840109ce18641f784bf09820fcc16684890176116c6de88b903a101de0138077017b02f40d64091811e024439f4077804e17c414a8dbf1b7a0e4c03b4295804e06b6093800f029612340d7801e829706b40af4077880217c426684af001e128439c809d03e614740d781a300ee19943a1873f0e9a1a0c38d83991aa209fc3628d770bae160439e85e907c60dfc1a3874480ef14740d181ad035e061c04e845d000601dc38c86ff0e6619dc34d824d025208240928d5100da1b8413e8d7700ae15f43ff85b080ef14f428e81ad035e0a7c0c3809d03b6117403b83f70e021ca437287270cc61a041268399041204946a886c300460a0416782950c9e1a7c2d78595021a0e040a58059182501de29e851d035e0a7c0c3809d08ba000c13f86fd1aa22024036807704121a7c371824d02522c842dd85950cb2052c298817511451b8e3608d770cc11a7e104853d0afa161475f8657101614b476d870680ef06b40d7829f030e1b8c3a8865f0d7e160c02b854f00ee00dc01c81010d3d1476247851d05451d460d781ad0cbe35dc35f46fd800a100405b83f1091a122416681ad08b60adc37e4739824e36cc24645f1801e08943248988860f0c1c47b4457824e07f43c4877f0e721d443458781012e028c25b8904804f115c2468aff0bee17c41128026964314f413f864e962314f45ff4aff8be2152c32445f7835a1232112c22509cd17c6207848d091206bc0d6845b16222bfc25088b9004517561ea83a10bee17542f849899312123258ec175112d2c46244848d0542145c2744989835a009e0d7802692a730c45a28b64923b24744c481c712a521c60948920909b2134700887095ff0a7c28f4457880e115c24447e38a7a09d43f18ebe88b3116429044a3843e128c0ea4aed850214b254dc1af091528d61df831494530c742e285d1144b344c17e8c9081573a6c05580ee94470f8c1f38074940f05d40c249f388863a2a4f6c36906a927ae0188dca93d334b465845a98b52201a4f3c0010fb10e3e207838e937f022c499c3bd0431034e090811f01a524be2208c7283df05ec0f7492b83ca36ba491c3b3076a2d4a175c43f18e20baa0acc5c50ba233aa030c15900c10bae21f82ea91b700c46a44861854608e466d484b881e0e2477c480d87c60b32405c191049a0a52403c2591469191e24c8c670132191a3fccccb07d205ba3f9c4091ca11a3634689428fdb103c3cdc2db0f351f4e1858c5e8f9b0e443d4c329058d166e0e4859b1a111e6e16483e905951a360088a7c8157111c15883bf05f10186206813b054a0b7c62880ab004634ac03080430d191e461878c508f1f0a5c14f817c8f17) (q (ReplayFast.packedGroup 6 0xfa03bc03f00e2101403b825f032d01de0388401098e003c26684af000a000c2758077020e13f4141823b0d120a8c06480e3013a061c16a87330dfe09f435881ab02121f1433b858300ae0d0c2a78079006e3292083c03f080a065a03bc401007e131c20284cd024e003c03b809d03ee0a0c0cb40778802131c038803f0a3a003c26684af00061014275812100ee015403681830fe6009c083819787c614220c1c03f0006048420084c700e201dc03680550a3a003c26684af09d6148c0cb8183020f047c141823b054603240d382d5020e1d3439987c50e321614104827d0a86202a0cbc1af05460a0c0c1c3e31b19048601f80710802131c26684af080a13ac15c8efb07c61424141823b01920b543dd873304fa04242c085e907020e6407ac7b109420dba03bc401098e01c401f807706621ff408f803f0802131c038851d099a12bc0028003080a13ac1768509050608ec06480e305aa1d3439987c5041209f42a181090b0a202c38c8461009605b203bc401004e136c21285230596116c3fe403f87ea100426380710a3a13342578005000613ac27e803f04da0a6c145807500ee1b2c37086d10d8a1b0c29684770caa186c06e86bf031620243f140dd801e049c0af8415084e369c36d4077801e049c03b815f082a10ac213829501ba2bb432986550b92186c07a87250efa1e7c19f8da881eb0264394872107360cd416b40dd8f761e9439987890f8a01741934077823e147403b87770f4a1d3437f8733031601744008ebf0afa183406480cb1da61af203bc11f0a7a2bb4326807701321c6c372812103320644396845d0e01026602e8477119d01de3b4873d0de21c940c58ebe807f01c427e8401098e147400784cd095e049c2758689013a00fc04c811f01ba03d429e828115da195c3268585021a01540c085f303a209ac1518187024201dc3b48ebf0de1048638f8ebf0dc903d625780030eee1e943a686bd0dfe09cc122826b041203d422e8ebb0e6601d405e805d114503d63d2811f024e1f14785857d021a015402e81810e65037604c80710802131c00784cd000613ac06e87a50d7a09ac15186b1033e0a54399807501e3017446740dd880213340078689013a12bc16a828115da032432b8585021a01540c18ed30be5026620084c700e2147400784cd095e001400184eb0d961b8434e86d10d8a09d4135852d0546193404c86bf0d62067c0d58075052a1b0c32e805b119d02660c3853d04ea202475f403f800a100426684c7001e1a2405b809d00e213f4257800309d6037401f80f1013212bc09384eb05022bb406586570ed2161403b810d0e3e01540c040f189d612bc04e80dd000a02dc00182d501331b2c13a852d0caa153c36881270006007400c86bf0cba01bc19c8197030201ec02d86c2807f12bc03884fd08021334263800f0d12027427580dd000a000c07680e1059a1eec37087a5007e0e643d884a1189e186201fc4fd0eee032c13984eb0492100426684c7001e1a2404e81090afe16ac11985830c3617942b880990f2e0f7401f80f481331004263800f01e20a8c25181870e9a048424887f309420b843d882ad01320f641b34121801e13a42918415084a112c24287c481e313f43bb82490a3614641328a350e9a00dc2ab80f081bb03743dd86e10eee1e943c4827301960aec1cd8109070217a42c040dd848603743b281210d99090e36b876d0243032c16a40dd800a000c1cd80dd0d961b4413a82bb0be214b206ec39b05aa2bb406586530ed217a415d838080e31004263800f099a12bc20284eb0a0614041418689013a01c41f182cd0486037419d825702421e1c3dc86df0f460e6c15d85f115d9095e34e86b301e61aac576839b0be1037606e86ee8243100426384050a0614042668283000a003c34480b700e20f8c166833b07be095c09082430a7a027425784eb06060b541408aed0ca2195c32185851afa144c086849109d2032411d8e8d053e01542258127080238b42458e97086201dc02b80170cdd0c0e36b86d106061b3219dc00f07860efc11d8e8d04b20cec27482e1056212b219dc405084a119418882b11999090e20084050a02131c00284cd001e140c1418689016e01c41f182cd013a12bc3dd86e10f961e9408f853f078608ec746829f0486096412e87190e9a1af41ef83030f1200741dd86ff041204a419d86470f620ac41b587f305c10cee225844f0f8a1094247430387360aec19a81658bce16e2038c401099a131c00784050a060a0c344809d0a0212bc275816500e20a7c11d80c901ba0c0c3bc82d50e321af432587ca86071b3c3cb82d585021542038c071080a1004263800f0a061404266828302ca11a4093817f09160f8c14ac5a502c3318c23b84730f8901c61d08071056e0dbc15984eb0802131c2028503099a0a0c0078689013a14040b282d5060611a400280b7095e049c00184910fe612246ad801907b60f8c1e1806f0476060412182950c86144435d87170f8619d43d187310082114402d8db080e310042028503099a01c42d48d7e80e313ac20084c7080a140c2668283001e1a2404e850102ca0b541818469000a02dc257812709d20dac2db8487053e090c12c825d02fe0cec218801907c601c40e886c10dbe1afc0b0865c867710ac00b860680e3047c1b5800f09d212bc20084eb0862) (ReplayFast.packedGroup 6 0x34451c40f5899e049c0fe87590eda1ee40de8743095206cc24a80f4837b1b5c09381fd0eb2027c58586928377042405e876d0dae00fc0028003037613e410e81bd101e038422686b2837b1ee426781bd0e85087609381fd0eb21db436b8005000606cc3a1880f01c21acc065818a8377049c0fe87590eda1b5c00280030f6603ac06e80d10317267c0f189a882131b5c05e876d04e60a64150829d001e1edc084869303761d0c109821b039e1bd40c586150492091c359871102d2011400f418b824e062c0bf872883770424349800f0f6e150415082990dae02f43b68273024e09140dd81fd042a12bc37a817f0e52062c26b8415083212343da41bb83760424349800f0f6e02f43b6803f08021d640e784cb0366037427c87b9037b12a46b74109801e1edc05e876d007e049c2008217043a1d6426587430366037427c87b9095212544f780f595ee079c5ce40dd8eda1b5c002812700061ecc07580d114a2268c0f38a2e817f038c11d40bd817a00fc14484ff0f6613ec3dc83d3024e13ac75280bf01ba1edc07a87591b6607dc10a88070402085c37a874309521a4c1288a810752136207acea50802076c0f081e709962cda06ec00f0d1203360e780c19b7a1a4a05fcea5017a00fc27d87b9017e1d640f081e70a662cda05fc12703fa36cc26088070f6e12543a140bd8dae00fc14484ff0f6602fc27d87b907a600141ab8229000613ac4ec89d1135a268407180c1092202f2060c7b9024e10044ef80c10eb207f42608dfc8183277c4d689d11d4a10040ed827903c604244f089dd0afe132c26d8643099e276c287814508fa361c2fc841e817f0324066823b04ba1aca05ec1c717de1d0c2d087e90bc2003c1a484930f6d01c60f180f4807f01c405e87bb05020304108803f000a049c2758ea503c61d640fe809d016e085c06e81f90eda0a5c05f8743048a08d406480cb01fa1aca05fc127042e2c540fc40bd81820844038803f000a049c20284eb04fe07f404e8d17016e085c06e81f90a0614241368297053602f411982430a2a147428b816b05aa0b5c05f871f0e36091411a80c9019603f435140bf813a02fc39b8703048e08d406480cb01fa1a9205fc09d1d4a02fc0e08707046a032406580fd0d4102fe0de853d023e09340c480bf0b6205d473c42d794ea0ddc53c42d5813a1ddc38c874d049a08d406480cb01fa1af2121c0bd013a0b5c16a81d30486091411a80c901f908d608485ad04690b5616b80050006038416a80cb0d7a12c435c42d78eee12c43b942d594820ddc5224233807e001413f8127046607f213fc21101823a940f18071007e001420280bb0332065c00782d509ca081c25285030a021cd405e82d704fe0f240638dd70d5e1a14353808f11e90b5e1bb837b13a90b5600283530eae09fc1bb837b068e275405e875a84ff27641be86af00ef01dc5a540f581ea26aa13ec27d038a071c4b9427d8bfa246212bc91d0bae071448e42438e9a12c43a44233816e085c20280dd07761422108ceed14e108364d781d1802223da0ccc4b1096a1d8a0cbc7c9096e1d7a0c1c127113222d2090cc2d0621041e0f08ea4818300fc4a440bf837a07045884071807e049c27586d70dc201c40fe86c704f613bc3298569017e19ec0e7839f018102fe01f86e100e202fc36b812703fa1b1c25b8b0b0d8a278436b812703fa1b1c25b81e114da03d60e2867c817f1b5c09381fd0d8e12dc59b40bd88022032038c0710da61b8436b803f000a1014275809d1a2e02ec05b86c303b6085c13f80dd0a06142410383ab0dba12c41ce85f50ca615342f4837f166e0d2c2f185a3036a083426a81c7150501c637086d7007e0014093840506b20d4c05e80710a121b641a380bf03fa32e406e40bf8dae001409380bb0d8e12dc5c68b1303c2284205ec6e10dae00fc00284050a061b7c05e800f01ba02ec36384b7017e124424c87e90d8902fe1ac80bf0c3a12b206ec1270fb902f636f83590dae001409384a70dba124c25880bd017e345405d40bf973a049c59181fd1432078436340bd800a049c05b867b03fa073c50c4071800a0d641a986d707321b8401f8127000613ac27e86cb04ea01c436e84b10bea194c2a6856907461b1405e80b70cf607f40e78d75042228441af80be817b0d6472e40718dc200141ac83530dae00fc093851d0d8a01c425b86c703fa02dc11280bd165e29e40e2893e817b0ddc1ac8ccb199a288459c40718a3a1b14002800309fa1b2c1ac83530dae00fc03880bb0d8e06cc4f88b8d039e0de433d8b8500ef332c112407189d61b84002800309fa1b2c13a852d0caa186c28e86c5001e00fc09381fd03f2027468b80b7052e0a6c36185150a2e0f8c0b586d101ba11dc35f80bd14fd00fe20084af099a131c0078071007e01dc36b80f50da60f8c1cc840509d6142436c825f050608ec1e783470d1203241db809d198217ba07ac03f00e21004263800509420f8c1ab836e80ef00fc1f184af08021334263800f00e200fc03b800505161a240908107013a1014275850906ae097c11d80c905aa03d2090c28b0d12027420284eb07c6142412f823b158e3aec06482d50f8a0d0c33b410788021334263800f00ee0a2c344809d023e01c4257840509d6041c284825f04763aec06482d50f761efc3e28399079e150c2d9410787c6))) (q (ReplayFast.packedGroup 6 0xfac1d18f0508ba0a540258b6a848300fc00784e7043a089e1c980c6834b06a4020807f00920acc022803f080a10040d28431085a005c1f483e107d60e8c7828509052a1474027851706e606f60488226834b11741d1419b91aa033439240af8de2017435f404b848a1bb2020c03f07d2012c20a83a304d2117419d8127000601bc0c0839f076e0a5445d88d9015e01040b5863b054206946ca81f911da078c33386790eb902be19d8127000601bc0c0839f074611741db829511b222ac0258415035200dc225851711d6071c0eb823280970e8c134845d067600fc00281270006100402581a502be08540b58299001e088428b83e9016a01bc6d5839f015e06361f584c8815f0dd4093805907d60a5202cc8e9115622ec475889b0b1e23b2025c3a308ba00fc0cd804b0532010428b84e9184a0fa419d803f024e000c0378181076e0a541a3824080970e8c13481a9067600fc0028003080a0edc02c804b07c2038c68640599dce0e8c22e819b067e06a419d8023003e0edc14a800300da00dc01f840505ee0f842848e8d019202bc02c838f07060b6c1c8822506da2c2c255839b048101661e1818d0aaa15f402c87250da2015c51d4059800601b40938059116e06f447443c3800601b40938663078619ba0c6c18d06720d0c3cf43c38cce04bc02c88b6876f0fac01f433f87d200fa0cec7e50a561b7425986c683370e8c134845d035200dc32f819b033a0cfc0b5419b8df20d0c0cd833b0d7e13ac372805700f21554326857d076e13ec27c86eb0dee034451d43b79a461f9437f433f8746117419d86bf035200dc01f81270006112c19f86e503020fa4037433f8df2197c02b8db108e60fa4378424184820fa419f41a9835205b423083a3807e10141d0c3e109b906a620283a108ba06a47758cf4874305b419d803f000a000c202846304d205a414d83e107d6142411d8ca501c50e7e02c86d10cde015c392439d81e61c921cdc0591a010d1e02c88e9037a22ea19fc1270e7a06642bd8ac886770fb401f433586ba34ca16bc091128908ce3328c450e8d039e093881b103e078c411409181ce024435242279c86259a105c7550e3a11dc3b141cd8a36140a079c1751d49025e07987a10d1e125c04b894681e7235412b827d01e60e041af81c7123d03ce191831d02ce22a2048c0e701221a0a05cc4ab0171036e0938eb6809b052c012403f81b600fc00281270006101420083f107ce0fcc19f82cd05f60d5c280828704be08ec06c82a3022a04440c381f7099a25240cb84e50a3a128428b80bd1b7a039c0be8649035e11746168457009a0c440798233039a00ec105417d824e060414a894481b700fc200800f01b6085c26582d681b70a7401f834702fa00fc06d85170675036e0eb80db001e00fc19a82268703264c5cb8307838a2b32136c9530e7d036e1e4817d001e00fc10a821b070209b406d81970a2e0dbc05cc00501721004265839b060e1a5c34186910d0a125c0738958860f0c1c3af87350eae125c04b8998860f049c05189cd060e138404886a48737001405c87b70eb21e9c3a184970f8e25621c0c3f3007d0d9e6a2810082fb0a7401f817d068f343c19fc40507ce0fcc284433b87e609b2073c7c701ce1a420bec17d001e00fc19ac12708020fcc193c1110607131c0fe417d801e0a741508299007e049c202840109960fc41f383f30a12065c11d811502fa122c14a8acf0022265205ec1270e861cd405e80dc85db0efc17d42d787e60b560cb894884ff1ce4426882b108909b614e8299080a140c28080df047507360e6868e80830a5c71b403b808200ec3854251880a39d206dc40501b6036428441998f4210643cf41978332065c3db419983321eec259875884930a347384245848a1f0420d8784848b106420e8782839b1a4c34581cd0cfd00ee020803b0d41010612280390081091632d803d0d59090e33381b30cd108d6198879f0eba1dc43a381b311a9081637c86e90dd61b9c2a18204808319b401dc03b008219820c6c07d0336063439640f38d4203cc11141a3824e068c0bf42338ce61984337866b039b0aec111405980b21b0c02d865c80b3017402c86628297003c0938427029506f60a288aa814b1ba405286be81bb07344a4837b06fa2c0a05ec1e303ce169a01fc00501ba02ec05e803f024e000c2028401037a1adc1f7853307ca14dc75a81a100ea08d436387550e3a017445b82331292141c1be88de846b049c11a80a50da223540f081e51cca0de45824235824e07342da8efc84670fbc3aa86c7000614dc0d0871d00ea017458e889a8343049c001817f03020684037421d824e39ba0dec00507760d5a084c6af039e19ea06ec03f000a049c06e8217016e14cc0fe40f58d86028434040dd807e0a3c09380dc817b00fc0028127017a02ec05b828f042e037629981f8819b037475240c19bfe2a0205ec6d7007e100408480cd0a6a1a243ac84cb018202f206ece33118502f64e880cd021200fc29a86890eb202f43b686d703661d0c06e80cb101e1aca06ec0cd021200fc29a8689017a1db43ac81b30e86001400189a1101e0382066c12703fa1d6406e87b7019a03d40ddcea503c6278207ac0dd0f6e0834066c12703fa0332060c09f0181037609381fd0eb202f43b686d7007e001400181bb01ea13e43d980eb01ba) (q (ReplayFast.packedGroup 6 0x12e001833b02e20cfc03a80af007600fc20283e107d60e8c04b8dd1009605ac01f83eb00720f844f980970006122c14d8dd9020202fa025c03913e6000c19d817100ea0c4402582b1119e0a542458489054210940e984aa8097100461684a10866122402588ca81cf228c46388cd1b162072057c03b1d4a01f407981710072010419d803f07d20f841f5804913e602bc09781a501ce1b0402e870c81cf0e7c0738867025201640418806807700e4020833b007e0dd40018405080200ec0b883e907c20fac03a8dd113e62d5c73e8295119e0e7c00d82c916b22dbc5a7831f0f3e1c342288bd680fb03cc53f403b807e000c202803b077e374201dc33b00761b0c0208701007200fc27583e907c20fac39289f30e660a0473e872d052a065419b852f0caa153c30d8483082a01f46a784510e4501f60938097074600e432c803700fa198c0d5804702be0a6405f403b824e067c01d817e83230044423417782ee1ebc24987488313049c1428f0082ef12643d740bf867600fc0028003017d025e1d1825f009100e61d181890542049c14c817f0072085c10a829d007e0fac0bb8ced00820cec1ba8003080a100429181910332119c2468433059e0fa403a82f718a205bc1b98eab08a6080c02c80970e4e1b4c02e87988407066c680819d04ae09f404b8cac833b1cf423b871a8333049c0bf833b007e001400183e900ea021402380bf87c202fc0244191831200e410b8215003d062601f8039024e064414d81891b6506460c8803905460a0c024419383920c1a0c8c039007e049c14b868903130e4c0fc4177807e049c20286f304261c5440381d5098a09942814039807e0fa401c4161800a02d436287350e7e1a0c04f836481cf058c5b74039867600e40d0803b850a012201cc0410676000c03a803b0192039c0b081770e021b0c392871d0cc6047c13c83390326042c2c1857d0a9e01e401c86a30332067438d824d040616c44028803038e1ffa0bbc0e700760f2c19d804109d605dc114800300ea08844514177800601d44518189019a032400280e1032205dc0ce80b5020e225a0bbc7370d8a05dc381419d84c63a4a0b0c1610091064636387050e9e05de1238d8282c3000c19d807500760f2c07380c9045208dc0b08201001e06440bb8e9311460674110c8d1000601d40668dd317e50676001833b00ea066600280b50d861c74340809f112d0646001833b00ea039c4518161001e039c01d8003067601d402081890e021b0c38e81910e5e0fdc126854104422a8c34041899b8a03320bbc33b00821c6c39e86c50e6a1c0c3a4811f04f206242a08a3b0b0615f42cc85b104aa1d2c0bb84fb08ee1d320b0c0e700760324001833b00ea010409387e9047206ac0d781610332234445181c70e8e1cf439a87e10dcd066638086c30e3a1c6c372872d023e09e4101824d1e1615f40854161914a03341fb871a81cf00ec1e58003067601d4020803f073e069407380cd03361b0c392827907d60e8c024838f04be148c0c88241089606643f4823900b206bc101816103390666001833b00ea033401f839f07d61ccc36182790e4a0a84100800f010a06743978037064212cc43940e7867606940cc81b301cd066619d81a5007601040cc86c30e3e09e412281910482067410082030fd201620c8c0410e02061c0c8819504721b94396815d09190916392871f06460e8c19d839f09f60a540d7848d02de075c13e805884831c0412680e6833b0cec361811f007e13ac58883eb0e65066619d81a5007601040798277048206643608189033a0e9435f419d80820cec360839f007e13ac0d582390402003c110821b0dba19ec02c8541024609342d8864d033a0fac370419981e60cec0d2839f0076010402e870d048a1e7c1288239001e066400787a1000a006c00b815d0efa02d43478417013e284a0ccc12708021bc4217812f03322c5a128c0f3073e049c0d586f30de20164097812914d1091619d8005024e10040d7848d0472003c0ae84330de2006409780b50d1e027c4e4424184821b2201dc03b0091090602e876883530044440416b852a233a073c1d700b1012601f840507c23ab201dc16b00920cec020803f07d60e8c14a825f04761d4414c803b084a13940a583931b7a009201dc295041610042648dd7000601d40298ebd073e00ec073416b809200fc1f583a3052a097c22d85228093000c20282ed00920cec1d1800300ea1004164819b119e0e7c53f825f0a4608ec14c829b0fd201640b5823f010905ae0e38015175d016638d873d00ba1b12027c0c705ad0126024825f0745012601f833b008208ec14c829b0fd2000c03a8375080a03f402482fd07c231246e88eab009e0e7c00c82d6809f227c6e988e30aa62392024c00300ea014c042839f00762082020c33b007e0dd40028003080a06a40208049008a05ac1f483e107d60e8c28480e308ba09a4027823b183e094414c8285184a0a5400c801b00b20adc0de4059800a02d40018075080a0bdc093837306de2f2c62882190336252402c81a5034f078c0f289c8834b1b1c3aa805d0e3905ae0d480410092069c15981a50482091410e8025053a086c0b5834719e60dca1a3c245004a069410e8215048200fc002840107d20fac75582c909920e5a122c1a90082011402481a5048201fc01f8ee907d2) (ReplayFast.packedGroup 6 0x1b2c0938181019d040e01c81d90ede084400281270a5e14c427684af03c612cc3ba8a170ee6081c1aa40ff807207640028357047503f601c81d907ce1dbc1488214813300e40ec8005000603fc04c8103061a3c1407e87690d963bcc1f3876f16ee2d641da8a4a81fb03fc07e836a861b00141f983eb016d03f610880391d4a0c341188b5f11a6053c07e4103813203fc1088005020602dc1f083eb1e0a033c1b5811d04620c36521889d01e603f208ecea50072293c0a780d10e5503f61908724819f00e40ec87690e3e3bcc078409981fe00e40ec80050006047414880990d0e1da436580cf0ede0f843b680a11e0a1c7c02e8896819f0014001803903b20a443658769019e1c7c02e88d3113a0ed446340cf87560014001803903b20a4436581270f1e0c343a7809f019e08440028127134e039c449831f1b3a2692067c0cf01fa1aa204cc11d052203fc108803901320e74226830d1d4a07843aa86c701a2290c44e831f1df60f6a186c1270619113600283ab06ae0844226823109e622741f5873301e6292a226c39d04223a940f083ab052200e4002812716be234c52781a501a207f43688d9d063e0f6a1cec2110072268411889e2813304741488099112e0e741f0879d0db23c1402e872a873b225c01c812708020b341ed818113ba0c8c1ce4099823a0a441088039024e02641f08ea508b236cc71680f506d6053c0ba8427846222721b5c2110072292c1188b7681eb03d4394430d9b6638b204cc11d0522001409383570f3a1a5436c809f0eb636cc1f58e2d0f7e02643954291800a0f9c1f68356823b03fc01c8401079a3a940de826307da04741468291042a1a543ad87b301460c320dec039079a07640de823b8ede085601c82151dc2293a10ac923007239da0dec039079a08440de823116be2da44f188d30762041436c41bd9d4a00e41e68211024e291452789a1148622741d781e10f3a1b643ad805d1b663b8a07fcea501fe000c2028bcf000a0bec1f380b7042211641b540ff842a000c2028457179e001417d83e7016e100416683e505ee049c0fe8db3098e38b4007844d0d120a5414b88cf073e03fc042830b05c208ec0de436b8802000c2028bcf059a049c0c0830d807207644ee8b1d0e4a1c7c1ed8323112d0856001840508ae2f3c00282fb07ce02dc20083e505ee08440938025004206ac042830b008e0c340c08295119e3a9410a84cd034a11640f18a14842b00141f380b7024e07f410a821d0d1208ec14b81bd86d607540de430d8006101417b802105f600940d5808506160c345e7800507ce02dc20083e5024e122421384c703fa065c2318e431601118e00280b7024e07f410889f908b3073c0f081090f9d115e202800307720bea228cf030ea9113e0018a22889b10941708309091d0aee3dd82bb0f110abe3918727055e1c82217c7250e520aec390442d8e661cac279871e88470c3c302441f927e004453c441d898e388c266441b846206da20cc8c702ea2b7220bcadf02ea2322204c08918290f3e0168d8485f30ee417c83cf00020d5a1efc40f0d6e131a179c3df06520bca1efc38307fa39a2132c3bb06a1087e13284e7053a087c46b42658956099425343dd8a4e13da1edcb2b1c522902132c2650a410f661b4835087af393c22c829d04ca3932179c3b905e50ede04583b687a717dc75743cf87c20fa417943cb86d209821e4c3bb070e0d5a1e1cc850646349201fc3f3007d0ede01983c71ac10eb6412800d11e106460c88e071051032e3e880cb0fed072e0e585d6874b108c6ed863687470df46c8439b802220ba1cbc3b50a890d1e11d835680bf05d402f4341850a0d0219fc02f00e90cee1548d3a8673134425c433787e60f9407543318016210a175c2eb12310c461968d38860f2444005884085db390c53942eb8016212216bce4110f909ee008893e84f300444944277828a34c2134c0111315098e1f683f1059906166c38d1f0bf2076c09f813d02e2050431c818484af00444bf405f80be38aa12ac43b192509463088478849f00444b4424d85fa3362125c01112d5091e0088938848b3a64462424186b209844a9423b87ca1fca110ccd51679084e41f885f046221aa101c425004d07c60fa80ba8337104c3cd41998d6e13320cac24b0759062e198819a81cf039c0c540ab805a02aa0c6c43f03e105fe19082ea82ef0d7c2cd410d8882364a085c32b19dd039e04e8a3881930d640bb40af81161daa04bc281021901e613d84ee809706342654049810e02da020c4091b2e136c73f403f87da133201dc1c5115500e601c8041007630ac025833f00f2015419d8049007e2a6c1cf403f824e02ba01dc04b007600e401f8003080a10041f08dd107d60e8c4f984bf0912013e66682df094210ca025c33f00f20154025803b0072010419d803f024e000c20284eb07c20fac1d18dd113e6060437287010d861c94396839f052a1ccc12783370fca195430d8bc10902120c3908451082a1064391872f14aa006400784e70986186428e8565009d01e601f83e9067600fc001807907d6012404b8075017f0a140d04097824e06040b54079809600e419d803f000610141f083eb0746012404b8dd113e6183c24586c300ea1c94399829b030e06bc140823b0cc6032419c810b0b06153c03c80370cb2039a057c2851b49))))) (q (q (q (ReplayFast.packedGroup 6 0x8401282cb1c0a011c3fe406b80aa001400183e307e203aa032c05d05061a2202ec03905320a7411e40558072084402e81031d4a025c0b88055063201941ce81e100d60dd463780a880d701ac7528211020601941ce81e1012e015418c81710072001420082cb07b631bc1bc8ed1052101ae7528211020601941ce81e1012e017402a831902e200e416780c280cb025c02e805500d60c640b88ea5020600e40028065059e0fa405d81db0187304c054c32f07b5019602e8055012e0194035800507d202ec09c802280ab017402a80a902320a02054c09700aa0a2c06186890bd6085c01240559d4a040c01c840101860b241ed809702e2017402a821100061014067839d03c21d54228837507d60f84054876305f61d6c13984f301a2183452d8585063a195c29740cf9d4a017410880050006101408c80bb07260e1c1f08bcf1292078c06740c383763a9408180390186051408382df1c7e00540dd40c3812e0174001811b018617ac08c8c7a8187046c04b801d059e06ec0b88ea50206017402a82110aca0e740f081310d0a16242fc80fd0402003c10d875f0e6a0ea40e280c302ba006c2b581070cce153c129842081fb06ec081811b012e067c01c812702be0b7c07e411b8236025c081836b0342068c1f9811c8237025c752810300ba0154108829705320a6c145811b05260dac37486bf023a06cc0f081e303ba0cf424686e70b02105421281d50a9a1bec24884d2836b00444a5419d8022242a08ec6f90dfe11bc37841078206084401c8a4704622db204bc05d0006041c04b819d00ba113c196811c812f040c04b836b08e206d20ddc103042200e40b941b5833a017422783ef065a08543df419d8632025c081805d007200140dd83db1da20dd4161830d179a0fcc1b5819d08da30620cec2c30b8a025c2358732812f040c01c81b5033a06ec1ed8319012e1cb402e80051da20dd4161830d179a0fcc1b587c508ea30620ddc32f00b906760da8097033a01720dac05d0006041e0838074833b113c19682150f7905ce7258a1c823f06743a640f183c203c2067c2150eb5025e04b805d020600e4002812700061004083807500da0c341f7832f013206bc2468e5f07b6033c0fe80b7002e0064219410780ba040c10883ed02320fcc1f8836b073a0b94083409782060174108800f06d6025c08d811907e60fc4344839d020f041c105409782060dac0a5805d00aa084401c8005000601d40368319035e123421283ef061a0cb41978ed1089e3a941ed8291019e076c08f8359182204741388173101208543df86d90dee0d2c29e80970bc615f42d18ebf0369047e0818039040d040e1e8823b023e00e40ec81030eda01741088005024e0f343a784170eee12dc0dd83e702320d5c3b780e714360ecc50841bb80720764081823b079a1d3c1e8811f0422001405d81ba882f00e400183f30a760a4c03a43d18476040c02e800308020f3426683f30a72068403a43cd80ba0a0408c82e4864b0fbc2664305800a049c65d81fc847700e40ec8103000a0f8c1ab876f00ba0cb410a411f80720764081805d0422001404e8ea503c21d3c08f82e505020f8c768823a85cb049c0fe840107e60a34263800f03ed0a06001828100e9047e01c81d904223a940f0874f00ba000c202811f05f60f9c22782818516068208fc32d00b9040e108803903b20f3438f83e907da0684145874f020e3a9401c81d907d61ddc02e8055000a000c1f686cb012e161432b85830bb216042a6857f0ba60fa41e6871f03420a6c3b4810308de1dc4245844b091a1054145874f0a7a0a5c140811f07c21dbc10881e303ba14b427687750a3e17ec248876709a60ccc17283d10ee60c941828559084a0b443b24103807207641e6871f07d20fb40d0828b0e9e0a641f58777000a000c365828107c21dbc2028dd100ba01541088127020628c432b81e10b0a025a1e6c17100ba0fb4186c00307d201d215dc01513a50a461088039148a08c45b441cf839e042434940f1982e04d202ec0f100ba0a44782889d0072293c75281d9000610141f18eb5149605d421642918072076402e83e305221dbc04c821485233c140788ea500ba0f8c04c836b113a08540ba872a823b085439540f1842201741f180f104620472103cc2d1c8638fa08ec03911a6017409383f103020dac079811d0d8503c602e80f107c63a9401c81d9024e1dbc0c0871f040e0ecc0a78b76840f049c20b8b6281e3017404cc0051ac50176108803900ba026407841bd838a252a07fc1c51215026602e803901fe0f6c04c8211037a227418f8a42837b00e41188b5f063e234a07fc09908023bec16683ed072206f207ec0151c7d026604c805d042200e4078cf050e4a0dac079842711a50266202800305f60bdc02e80990072049c20083e1059a0ee41f283e707b6033c10b8f0506d60a54191845f01e203f42148425098e07e414d848b0bf6361471f836d1cba129c229888908ee1c9a07ec00305c2361424440f1857611dc21740cf8422001420084cd01760e7406781070eb1033e1bc837d16cd017601c81d90ed20174001840505f63c1438f800507ca0f9c77980f10d95017678280cf00720f941f083cd000a000c0ec80fd0d961da4108871f1de6017445187eb17e600544758eb911b9033e07f83eb00720764002800301fa) (q (ReplayFast.packedGroup 6 0x1ee0278027000a100425483f307da012c1ab8197009a0dbc05c404584ce011455a404f804e015401c80050006100402780e301d6157c02e825d101e08f425482890506132405a894900ae000c03a8127014a0334064810703c6016403e80f30acd013e1f083e500f5013609381fd000a015400180eb07da0b52013c04d004e0fcc1f2804e804f009c1f680ce804f009c2008091019e009c02a812708020fb419340cf809a013c013840107c2131c18282d4809f015401c80050006038c075826b04790136013804d009e03f406741078306079444b407b80aa049c2008049098e07f403d40fd80aa001400183e5051203aa067c29b05320a5c02a8005024e000c20080cf050603ac1f080490605033e02b8055000a049c00184010aca012c03d83e101d60d040e980751292029406680c90cfa078c0f289ab1392071408f40c980ae000c03a87350416069401d40a58e661cbc259871c8123012c16a407b832e10042648948809f045c02a404d80aa045c01c82970a420a6c14c802700ae01540028003009a031c02780e101d604041f083e5077a02ec1b6828b047e1e4403a8019091a016e1cf816a809f0a6402680c706b200e414b85210536015c02a800500060d04141828900ea02ec1ba838707c20e441b680e3020208fc3c882cf003212341cf829511ca32b4470404d80720a5c413851e804f009c007810709ce147406484a1014a00e4290804d01ba080c02a800500061004027805b003e042403d829b023603f404880ce80f7015401c8005000608f4151807b01c1042602a8039000a000c1f38117047a0a8c074807b8106040202dc00f09ce0b7420a804d01ba3aac225805700aa00e40938019021204741f683f301b6044408b823d0546060411a818703160a5423f89490c3e188430d80bd0ab6165c1218125068601ec1028209029a078c278805b0e390476084841501ba003c02b8039024e101408e831302360e9c14d818b073e08f40fc853b046a0a5433c82430cc9047608480dd001e015401c8005024e000c01b8dbd023a08f40fc80eb07c202ea08ec4150896015c093811d03020a540c5839f007608ca083c0c90942029401c8521004e013406e8eab0406003c02b8055024e0e3c26d88b905c20bf4230830f020e0064084818103620a8c08b8539073e0a5447788e5021a238a083c05700aa00e40028003003e040477a8085053608f474e404d801e015c02a8039000a049c00181070856057c1c782e1053622e4187823d02023a72013c039014a148406484a1001e015c02a8005024e000c616804d0252136c013812f002e057c084829b033e08f46de8111073e03ac1f282951a0104be06e8c2d080a04bc189854b08cd04be0078055000a36f408883930046020c05d81f3054504a602680c9094230b42008057059200e40528521089614740078055044a04a40118431035e117422d82a3022e04740978ebd02023bd2097c0dd0802015c1648127006e3a540c0818b025e04e6467813180ae016453f81c5128904be6168057023e04bc07987330e420abc391872707ee1c9429e881106661752097c8a3038a220208ec055000a000c08e4129844a105406e844b001e015c02a8005024e000c00b814b02b60424151811703020e7c0c5811b006e08cc01d8295023b0a2419b403b8076223208dc40502d2357206ec05700aa000c2028e90809b00e4052852101ba0404010804d01f9042602b80550006040e08a806e81fb1014023804508cd0376064800f01ba136c10e40dd8a3a03242508091000a029400780550006139c012815b0546045c067c0e307c20154093804903fa073c47a40a580aa001400180a48193015401c80050006147c052c26b04be3a72035c1110091015e1f4806b014a097402b403d8cca1c0c01e873a80af015c02a8005000604441f180e2814b015c02a8039000a044403580bb01330a0c11e406d819201b439f409785360a7c11e40778072096411e406d81921ebc24a87ac80af015c032806a80af0fa42008325014a015c1f483ef032e0fc404c806d06fa0dec03b810880db025c1f783e9014a065c007864900d60fc401c83e30abe139c04c806d00ae033c3ae87630e3a11c45068ccb06ee27f2067c06b07e200e41f1855f0132049c25b87330f7e04bc06e89cf138a2724194832f075e1062052c06b0152029205cc0550072037c06c8edf017102961f483f1019d01b604b83e900da1ba408383ef032e3bf41f8801d039d01b61f88057012e0fa41f7806d1dfa065c25b81070dfd01b60e7801d0149015e1f4805707de1eea02bc09707d21d6401c81270802149426683e301fa1bd402b8197001e19241f8806b0f6a157c394812f08e227240f28af480af025c1f480fd0dea0f8c2008525099a1d6401c81270006046c081806b07e2157c36b80190e5219cc036812f00ae22fa08dc7b300aa00e4002800301d23b7c758874304b6097c38887b9025213b456a40fd87c6025c1f484010a4a133407e8107032e00740814107801e3952081c7b30802149426687590072049c081876d09e62e7c59381e11435040e2008525099a015406c80ce81fb0154002800307e2038a067c1cf13c1030e0fe8dbd098d025e04b806b01530174063409780d60154002800307c60fc4071825d06ce0fa41f883e30006015400280e30802) (ReplayFast.packedGroup 6 0x8c093800f042e07e4263805500ae02b41fa83bd06de129426d8003000a0094070801f1e0a0b3406e818b080a009c151848d01f20a54232808510ce0c54098803b0079009620080170046049c007821703f2131c02b801f1e0a0b3406e818b00aa02b41fa83bd075608a4012880700920d641b784db091a0a54098803b18162392024c401002e008c2638057003e3c14166800f01ba062c0568027095a107401f804500b2011e098827d01e610ba022c0570802008c00f8f05002e0b3445181671d4e047c470403f80ae007c0118f05001e02b4212801900b5008e007821700aa00140938003051e07dc05683e501d6038c0128c32802f00fc0238017001e008c02283931b71011e00f8057007e003c1f583e107da00e40028055000603ac2af8017073e038c12e802500ba031c080838706da08fc245816a808b007c02b83e107da00e40028055000603ac2af8017073e012c4514017801e037400f83e107da00e40028055000603ac2af8057080210141f5803f0592062c02e80e304ba074c0128027010a011400b856d008e031c2348393070e122c1b682950262012c455403f801e0f841f68039000a015400180eb0abe015c01f8019073d00fe00f800f00920f841f6800500aa000c07588a3070e00fc02e80e304ba074c013804b06de0db425482df0449012e0028055001e0fb400183e101d60174071825d03a6015c1f580390abe007c01384ad0a2a059c036811f11d50126007800500aa0fb400183e1015203aa01fc00500aa003c1f6800307c203ac02e8226803f015c02a8039000a000c00f83ed07c20cfc2af80ea803f003c02b8055000a000c03d801f022a03ac19f83e5007e345c6de403f80ae100414084cc803f01ec0078055024e100400f84cb098e085c14781f707ca180200fc05700aa000c00f803f022601d201fc01f05160a4c16a401f80f6003c00f82d5042e036c182401f80aa00140018336801f01c403d81270096003c00f8071004a057c215802100ae05bc0a5804f00aa00140018405031200fc1f0808505f60fb41f5818b01c60a5412e80471866074c62885650192069c4a4806b09b62c241c08098807f007c0258127001e01c4012815f0856012402b8401059a012c00f814b00e20a0c01f404980e20094093804b001e007c010808500ae1004166814b080a06240af802700aa00e40028003047a01dc6ac825d08ca014c02480df05f60d5c0c58121009a136c08883f304920a544a481a702fa02f4342808f0d4d012602b8055000a000c02480e300ca0f940e7829513b9009601c8096803f007c012407b80ae015408a80bf067d00fe038805705120a1c1428295013e0fd200fc04b01ba01c4007802700ae007c03d84e709d20e3c01f82e10102028414b829b05120a140c5848d052a074c09c40a18072000c11e8077053e097412d84ad010a0ac402940818096003c03d84e7007e01c402b8055024e020203dc07100ae0154093816f05be01ec08a8081867e0204783407b8096109406e8071009e003c02b8039024e01ec11e8289050e0a0c14282950aca062c0e980c9034e252426d806b009a0e040b0409f81ba062c2b28057024e10041f088cf099a073c0d28579129101ee0138003080a0a7c12e825b010a11943ec40718096003c013805700aa00140018405080201c417d80eb013e045c08a83f307da00fc34482cd09ce0284012842500f502860258071001e001402a800301d600fc2738115022e03a4215815b00420a8c07c8084813f001402a800300e20444075407b80ae049c0c0818b052a25240d387550d0a1d843b1874f0dd21d7438e8123041e063c0ca407187ce000c03d804b07c20154024800f0d1200140708401004e03741f283bd099a13944a48071101e12b2038c0550092012c00786890802133402b81a1059a000c03a818b039e129405e812700e2032203dc055000600140708057052e01ec037807f020101ee1f283e100ae1004166812703020a6c14b8003000a0154070804b001e009c02b840500f60e7c52c8085008e074c17b84690316122c14a813080f70a6c467805700960a540a584df0919013e0258491009a013a01fc055080200fa035c055000a24ca01fc111022e1a2401f404f809e012c755806b00f624fa04cc1d700aa00e406c825d0132058203dc49103ae009c3a58eab0e7e0d6c03d850d00ae000c4a98943056e346c17e810d127901ee007803912d63334274406b809e244c0e38936809f124402581d7009a013c34880930e7d013e0258491009a3aac01381d7009e01ec1b1835f06c2072c0258eab001e1394013874b0a7e1a0c02584010aca01ac1f0807d87ca1332035c4af00ae1cf4007805500720014001806b07da138c07586c50e9a157c04f81ac80d7015c39e840500060bec25781230e86028c66889ff06362832027c49100960154676806b009d01ee39a876109321d5a026c00f000a01341b7821909c9013e248804b001e015c02a8005024e000c2008ced00ca07f40fb82cd09820a5c146828b01c203ac03a8101009a0d4c027818b019a03bc07a83650e4d013e02b849103ae07243628743023e1a0c05089dc809b01541de836e8097013c025804d024e07f420083ed07e6131a026c04f02220152025c04f00aa044402783e7009e01ec02a8401022e0fcc02580770099))) (q (ReplayFast.packedGroup 6 0x10541758aaf155a10fc05f8d471561025620f8e430296007c04a8919122e247c1bc80a2812b07840498379020d024e04a8c030692024c606414b803e29c2083c01f14e901d67218075011f007c5394075800e000400f80db0fda317c16d807500a628ac08381771bce26f419782c7062a0f840b74075803e00ae60e811e803f036c00f8011030e25e40c38011001a3bb403a801f0056328c155808f194600440068015011623fc4b2883103c21814187814a830f061c0a98eed00ea004470c8011002a2fe46f985910b8a24e44a3803d06d224ec1dd81fe82a701d413d408f80e220c203ac08f1dda054c00f81e100ea05140088e6718f101d632281e100e906c65ee8128811f054c0c3808f035f004470a408f80220ec472189391cce023a0d3c7ed166d068e1d8808e80fb103c02c404986f201f402440bf888602fa0c1c02f02f101d621f858a803f068c0798011001a005403a8eed02a6061c0c1801f16c5060e008800d10520c740c141a583c2162a0d1c0f30022003403a8153030e00ac0d18053010e069441441a3802205ac4a24075830e00ac03a8053010e068a03ac187005601d404481a381e61fe40068011034a20ba03ac1531dda068c03a8e43034e06b621f8b42834f04e459c41a585be379a0d1c7f919ed068618e8a24833f1904650419d802a259a0cbc01516f500e616e8038832b01c4416418f801a21ba01cc40b0071062e5198ee51b750626419805b12cd061e0158125802a003400880f0823b01c441e40f19272016c414404185be0102015c1a901b600ac008815b1282051408e89448057037c06d812500a600ac0458015002203c44b1890d0ff231443c8896f05fa1b544c240f1810e005400881870ff2056c49d831f11ea07841bc8ddf01e2170c0958d40830f25344a887f918a21e444a782fd0daa25520c1c01118a21e4417e8d3712850606006886282ff2f94641402b824a014c008800d01e600ac414417d854a041a0bcc2a5001105be1f589f282d70ec45ee414b8296263200fc34512ce20cc7228ccd0f2207841b48991003e264a0b4c31d1a09059e0088886824b0044092888082cb223c4458bf910f5058649c8ec91275049600881531dda049405c88f5128a017e190805e82bf30045ae415d86421d120a6c43b011d01d63fc8c51199a053417e835900ea10d466c41258352107c092815282b7004449e41538022036c49e414d876200346288ccd05fa0d6466c834b0876053443c8791176905362f185a30bb62f1c688812b1a11052e21d858a82730b742058a528263004449d412f802a2d0a092c125025300444a24127969e219c6d08b42824b0ec46838175064210fc2e585d102fe18446cf412386ba24f208fcc5f023e0ad2090c0151675047e1ac824c823b10fc698411b9b9a059200bc3c5088e00046aa82fb002e0fa41a841179c862ce2089c0df1c0504367218a1e8213004447a4107810e002207ac00d10d9036e06d80ab01e9036e06d82ec82030d64130892081fb0d6466640f99032002c43e40f59c06036e06f844701b603ce0088eee81d71e2c068856281d30c8c50340e38022250200bc309078a038c000801681c70f144f68d5f07d633c206fc00d1c15037622383bf11b5036e1858d3907c6368a06cc00d0735033e1848c50819b0f4c1ec40c9801a2192061c0151bb903060068866817f0c3c32740bd887e0202054c43f015102e604483c8816b07946f640ad82ea31d204dc31d087e026a054c31d07f62f7c2e28cf8814b0b3c69a40a3863a349c1ac82bc81430794731409f838a24aa04cc17902a5025e1bb87fa808b0e34022408f811e3022048c3af1b8e023e1ac8be1056d020e18e892e81030c74647407d859e32fa001c0030d3101ee0018e8e80ef000c319407580061772038c00317a501b60018c4280d7000c61d402b800600aa032c003189501760018c5880b7000c64d40098006002202cc003080d015e1c68089068d01560868cb31b8d014e0ce8a1c80770e0c01d405180060a94611404f98fa1632023c04704c1007e00f8be5197901361878cae8097000c61140499c223212023c3591a650116208808903ea01f41ab403f8006318201ec369056900ee40683d880730cbc164402780063152012c003067500860ba8d80803f10ec5fa4017862e0c541b484471d6a33c2007cde50041001600a8244800701540028017003e000c08880ba8007003c01283f31c7a000a012c0170802007c0078dbd0121008e0f181e11411000e02a8039000a000c07e83e5187d007e00b800f024e100401180c300ae1004011801f1e0a003c10b8017059a009c02a8005000602b41fa80dd077a062c012829705360a0c0f981d301c2040401d8295023e1234245879106da12b428a806d018100ee00780ad004a085c14b81d300ae007c7828401002e0b3406e818b026200f2012c057003e008c7828401002e0b3400780dd0316015405683f5077a085c0138005024e000c0fc84c7004a038401d880f095a1074666803f04da011c022403d803e239c451403b8006001400780ad00aa00940708401002e008c093821703f2131c02b801f1e0a0fd41de836f09b600ec52c8c6900b500ee007805500ae005c01180ad07ea0ef41b68003000a0094070801f1e0a00ec14f8101010601441cf82b11c4a05aa01dc401002e) (q (ReplayFast.packedGroup 6 0x58456b8b3701ae031c596864103ce013c49b8c790016050462d885e8077013c035813f01ae00f40638b7514962d6401d8b770386386a01dcb6b10120ab415c84eb00762dcc4a280750016049c5ab403b86d200ec0e98c2c807b035c063813f007a057406e80a302cd03760b189a08147057406e8b5516da291c11880a281bb05740f18ce718f205140b9403d827e035c00f803d1506013c06e81e302be275c4ef843f030d057e00f804f01ba057a09fc16115ca05844e080d702c2013c57481e5007a2b9c09f80dd030a2b720c3ce4111e904fe09f8aea82bf29dc21f815e830b10fc720892682cf29345bc81e118a505962228b7e82c705744eb89d113c2278c1188527072d057e0f286091a3e168c6ff8913194e2a020aec43f177504fe21e8ae115d2348457340af97f62d1a03ec2a7086a01f45ae404f81ae031c02780af02ce22a2057c0d7018e02bc0278a76815f035c05780c787060b6c3d440af81ae02bc71c804f04ad02be3fc804f01ae02bc764801f018e28145008a0b04ed031e00f8b59018e2d7a057c0af027e05741c1816502be29b20aec0d7009e38e455f413f815e035c09f838305e60c2c0af8306827f02bc06b804f1516299409f8ec90ff22adc209803b157a2b0454589b503ca2aec293843d067104fe20980d7009e1fe40288ab70076246c55c8abb157a072409f40af81ae02bc0ae838305e60c2c0af816302cb0ca41c74163801a216a0aec0af01ae013c71c8161161904fe21b8184815f035c09f80af07060bcc17e830b061205740af818702ca1fe4257816f02c50596006885882c7064c5f2816515e22154579816308a905960b289cf133e271c6f589ca8327320c58c8bf4830f0ee42c3416f86d2087a0b2c4af199e061c51b415f8652370a0aec0171abd04fe06b804f0277066c56e410d8452335a082c011130103de0e2841a81db004470c40c783ce3b52036c15f16b1017e2248058809f013c0638190809f017c02782e31d860e242078cc710960b3458783bb04ca0fbc0b7837301da12842828c1f04ba096c4f3405f81ae031c02f80d71d920ab403688f70022073a036c0d700be066c036805301ee004452f88a5152a057454840f79106256c4ab8929027e1d1202fc0d7018e013c06b805f1d921fe416d819b047e03dc0088895137626dc4dc810d135503de478801f11e5017e06b805f018f3b2416d800f1d92021604282a10356031c5e5405f809e035c764816103fa00f416d806d03ae08fc09d805300be07840f280f7002229b202fc05f0fb6041400f81b2820b21fc00888a080bf04143f38165003e017c0c9416582ca00440e48a6a82cb24440e3893082c3066c06b413b87e6098c1f38617184102865c180a081f33a1c0f940d79c86023a050ce211361023e1238a72809f0a9c027840f071238e442582cd00b20c6421a808b00a6023c6fc819904962a9a047c015002624540cc8924809f013c15c8ec91c8637d40b0404f809e225c027808f007a1fe40cd80a101ae01b40298dc901f2229445888ad17d221f207cc01102ca220a06bc7f9007a03e400881651c19028646088bf114222d445e84410141023e02788a7110a013e027820d135a00444838011120a00441d6806d00a608c41da8c7f1201013e04780d702762a4454b8a95064205d40278cc28277035c008895b1736079c3fc8c410375035e08381bf01ae301456840d783c2035c029806d1c05041e0e181a4811f041c5cd81f703fe297c5488a97152a104c047832100762a3c6948a9302e204ea0ffc1070022257408381f71c1a01b402983b5033638d457a41f79bf63132083c1f7020e06fc0ff8a6f15aa104c0f2803b15a6390449241ff9c060804567806d1c6a0ed4029410783ee00440ff899d05c60034008883905b608fc5db819b020d07fe008800d088207fc10082db00da014c0828231076a151c18c83210b8e2c7a100c1e501ae01b402941ff888220dc01e87f9056a0d6441a827f13d220c20fbc1f7037e07fc5538013124907fe704806d00a6041411883b501ae151c0f28321159d07de00a801112d6005422080c300da014c0828231076a035c2a381e506422ec206bc1050462035a0f9c24f15490756006887681af0ed406b41d3858a0992021c2a705b6317c2bb8009008634620e7c9af1d922a1a0c9c193123d072e2208b48838710fc2208b7683772e445c981bb171d06fe21f844115a106ee19081751a5106ce16b88ac827f220c19089568277104c09f813b03b605041d24199876a18f411885cf17ca18fc31341879646398459240ed881e0662065c0ed019505be1c483de82d3110c6dd414d88820ba20a5c4430c9d041e0f28d1f038a24d2051c3b507b902560f28df6811f0e0c16c407583c6347c5f3833918f2070c0df8275028e2c42015c02b003e036c53b402b803e244c721808f0016052c04a841f082a007c05181e302ee00ac0298087020e26ec41d89bd00ea02fc44a89b9021b0c84503410786f6024a051c00b0296025420f801f01460ec402980870fda2b3c515884f087e078416d8de71a7e22ba051c00b029a1fb462f884f061e2b2a04ac01f083e02540518919121205ac48f40a3803e107c04a80a31c86043454c816b1541028e05189b30136289a051c3b1029a028c53f8169063a172c2e78bcd0bbe0afc65b834a8147) (ReplayFast.packedGroup 6 0x1a408080490656171c2098e81011a02cc0588713003615d2034c04900860404024813f0656104c000816500d20f0417a807f062d04fe0cd804882770074568411f927a00440624049809203cc0248e43005a2a62084c0870211012608f8049018a056c08c809082730d646db8c2c823f06d4062409386f2024a05dc0d90189012606280f3023e03140808ecb062203bc05d843506b21a340da80491c622902024c435009238c452540498092302400883b31c2904b600680111071049e0088996823f037c062411b805a2aaa08cc1c31775040608080270085044600e8a7e82030404086c13114e9042e008897482033a0c085810100a600b45df8269002225dc4c38bd91d81042e0808e8300a600b408583b30362056a085cb5f02d62dda083c011001a20da081cb5d127a0cd459d4101805a00bc080817919d10406741802d005e0404081817902420054006801101420624607896a8207043c1c981f082033a0c016802f02f2048400a800d002203e40c4861312d503a61288c188133103404c40dd96de10e45bb40d580320312039c08900e5034e4f584470622005a00ec01d018a036c02140cf8612052a00ec02d003a033600c8a74803b29c40628043003a2a14176843d0fa615cc4898a79076608c406a8842803b007450e40c5805a29d200ec02d018a0b8c00e8a74818b00b406280cd14ea00cc06b40cd94ea0bb4056c2db015a1e6a062c043155100ce019817d0fa6003a056c3fd021502ae050837d01f1028e1da8bdc80eb0ee4066402d805a035a033cc011b5a028a016ca7f005a019a039c38d06ad019e04d8a76807b110c130814b03160ac4712848c805b29fc0168065005a111401e8a7900ce3b1c541406786ee0c2403a406381de0d646b9404186163a0c1a7832d1b1100b653e843714e20a944898e03061600b454080ab19be3a6c0778a8514f20b3c1ac85bf135a01747188a1c805b0c2c01684370392320c305804114f23554542850d00ce127a020cd4701a60eac54284471b4500f652e804114e229fc06d8073019e00f2020ca7d14e2297453f80db00e600f4542891301ba2a04074806300820312031ca7114ba29fc06d8073007a244c5428a7d01ba2a040748a7900c60104541406383c60ddc05684bd114618bc31886290b8a15842a48ca9058604dc031831902e22f244d640e986d203bc19840e581160f1c4f640dd8a1a07246418d1f0c1607840f1849f01a626b454183591aa629e201ec913007a1d4c198403d807a29e44898a7b01b62a1453e8bf501d2177c30588a301a62a0401380491cae392c1d9850b1ae5034e1af8d68807b244c06d8a85007a1114184807d1a7a2a045f48a1c807b244c53d80db150a29f45fa860b007a2a041b480ef1c0500f601e850d03923904541849f03c20d646a989ac818b244c50e8a8314f2036c1bb8a85190e176c5e6800b19fe210c1678e9a81770cb434d404185be010469740ad864605d42e040a3864602b2042c0011b0901f61848cde80eb31ac15b82cf06b232ac1604073950a10f453f406d924a002c428406786b203ba032c44506120be2001c2e30005010e0218b2d003b019c03282db185a0d64021801d00e6190470f8d43034d019e032879b05b60acc17e804300da30e459a8067118501ce0218019165d01b6021801d147901960fb8043800629dc0ad800380da035c00e807300a60a9c0328087025a0b6c02180c5000501ce03a806d01ae01cc21f80a31416041c0df4003872a021c153800280eb006420f406d81ae01b416d82b305fa30b41ac870f00ea33f2001c39102220b1c05d83e303f20a0c00180e480e70b6c1598c2d06b201ca007c2db010a003a039c2fd19f901b606b801903362b7a034c02f02050076034801d165901a60698073003a01a403687ed05b601f421a8bbb16ba2d5c06e87f9020101f616d8c2d06b218d41ba832f058d01b603987ed01a601cc3fc82db00d200740368435177601f45ab80dd02032d5449e817716b501b600e80d30c12152403688c681bb1f7c28b83a1058d034e039801d027501ce039801d167501ce009801d127901a600e801916a5007603480730039031e53e801f16e101ce0cd8073023e02de21f81c30147007c53f407380ea047a034c019165e007416d87ed0f360ff400c8b6300320acc17e806918da2da2034c0190e1e10fc56f82b305fa00645fa8bdb17d62f9431683ab16ce0c645fb81e3058e0dd408640678642164a00ec067003a2452033cb29003b390c00e806700d204e421f81cb15fa007c550406980ce00640348bd5081e1b8c1d880190572302430183fb17be2f6c1ea856f0bc20c6419980d3069a0dd41cc82c7059e02dc03980a3154a2ff41188101154d02de5fa8be5102a2a745d680111b9a30ba051c39900e62a7c4098aa1154a0fe41378bfd0292051c117822b0b7501ce1cc8c19178e17fc2fc8bf517ca00440a28df30842150c08d8c2e80d310fc0e58afd02a62a82033c4131cda2d0a027c00b10b900e62098bd4803b006453c8015167a0066027803907160224425801d1da20b1c08c81e90812031400c807303f1007601c8089054e002401c838b1b82370c044804f00ce01a405b801d0d3d01d621f8ae48073013c01c832f188d00f628681c9093500ee0f28d1f193e12ea01cc03b0072013a01dc03b13a2)))) (q (q (ReplayFast.packedGroup 6 0x37c1e7830b05660b3c008868d0786251202fcc6b0612033c1b788b880b30da4077405180a201a4721819b00fd01460988e430336091a026c01d123d00be01780479dda00b2020c00d005900be001802f005a013402080d7082201dc58780468083000c017841100ee0102026c125005901060ad802c805f00bc0168041009a0004045805300222514051893c809b06d4016404181ae0004016804101bd00be0178001055601c401680270232064400082ab00e2060c767805304622fcc0068868805f00b400082ab00e204b2001c00100320434001802d005e37ec008809b12ad00be000802f005a000c04580530112013400a801101f202840558967031a0c74075404d8002022c026842301360302026c2e3008f2d5c00883fb14522512017c02f00020aac038803d803202ea018c01503a900be0018001055601c401780c1005900be0548000800f00640984003800e000c02680008007000400183c501a600c2001c0031d9637ec0008e831d96000c22282ab005e0162018cd99032100be20680f9011200641a2802f16a200c421e8e4716862dac4a282d3013d00c60de8030805f022404583450c1200bc2d18047007a28fa018cb4913c62db4169892a800f00040038031009b006408f4031800200c40268447078a0cb417d404d80020064741804d1dda0142026c019018a022c0e3801b0c12168c008894b0836242a003c00700020064778802d1561001e0008019000e0134030805f192e000400c8007009a017c4b680010032001c026805f002a0004003804d0032017c044806f174a2ee44bd8a0306d230b40e282cf125501be0008019000e013402f808916ba353449e80b513ad01860308007009a00544b08ecf00010186003804d0002006402fc02d1551013600083c500620cb472d403d811200641a2802f008e00f4520404781ee08c46858e18807b291c1d189a0805f252c05a89e280372fb406e4007800600540008007003610340b78b3a8037001c00082ab00bd001e00083450062001c1db801b1c7e28fc5a08b2916922d0c5a3809518fe384c1d58d6080370ff403a40078002023c03082ab06d201641eb8cde80070354000c001000e006c00181f68037044400d800108263b340908007833600060238c95008e00bc08d8cf7000e006c00084111d8a01dc5b18b6116a632142e285d1002a068459e400180362d8c5b3804d16a639cc037800116ca071c6ea80ec80032d8400d8b0f081a005459e8001007901be5a98c850b8a33ec076404d888e33a418880c8807b02fc01e4001800202fc3ef8a33022a08dc0378ab50b2a05a2023c02f1c86001c00d804716562ca40408ec5009a2cdc0cf8b2c81032cd45958def01022cb40b58b2b1bde2cd40408b2d017a387a040ce431652001c2238b8919422cda026ce43010a2ca2023c0c5005e02c40988e43000e006c0238b4316760c7421f804d1d8a2d1c4c78a3f010e090460889d2809b390c59d843f063a2d040408603010e173412a8052808f006c061804d000e3b1402380111cce24f2023c60307f617342f0809916ba24f4023855d045228cc5ad404d80a602cc0438e5906f2013406f40c396ae180c1fd85cd0bc202cc04c815a8167025c0d740b181ae006c06284470622037a04ccc57076232d2023c60917e6168c0db81c512fe011c4be409786f20fec31a85c5027100be017811b19d200bc08d805b019100be017809700a2065c017809700a2016c07a4097805e01446fd802f012e026400d82a51d8a19040c18053076205ac6038b98813300bc0288e83002a2df402d818e812f00bc0288e831932025c0298099001a21b402d819681330ec45ee8b34812f00bc02880970306065a04bc02f00363a0c64c8b57166a2ccc18e8c85191e17444e886250206217a028c02d151100be017806912be016c06c404b92da2aa2017c01b005a025c061802f00a6026420880510762012a04cc053076202c404c8bdd16ea2dac5b981c71ace0d7c4a240998036014c058826106b2026402d803c81630ec4030804b97ba04ba017c0970036012c2088051018600b401780111c4e02f40ce402f88220544058802f021e040c00480b301c102c62088237047207b40aa404b8186025c016801b0096060c1208099813206b421f8b75172a2daa04ccd331dfd012e00d818319a605ec5c58101081a012c04c81fb1af609041b88dff0e81026604c840d088633740f780b104720a8c1f281cc8203145c221840d0132040409e8157047228b2080c5171d6608e45d140c3812e00b4741801b0186104402881208187025c0168e8316ba048400d80c300b6018401e8b5516b613440e38101093a39ea080c35f1279030e0c18120812f00b4741801b16ae025c061805302b60ec45ee8b6f05fe2f6c5a1830100b6219a061cb57030604841fd85e1018604bc040c0810575030e20881f5021e07c45d38375190202c204bce8316ae00b404b805301862d74699818100b6048c59d40c38762301c5ee8b74812f3a0c5ab802d0036060c08080c3020604bc040809713c1040e03883ff02a200bc08781eb03de2182061c183018504060c181028163043c058860081672bec65284028163359411c4069803a2aba024c01d1585006e00d841e807305fc07b401b9c86012409f80690036014c08c8039167501fe00e8aa08037) (q (ReplayFast.packedGroup 6 0x4e00e802b0026078405b403380920d14009809d007200cc046401d80920d14009809d00720234011801d009a05140198970807300e4015801303c20074721804b02022592025ce2f007300ac01c81c505d900e601c802a804701540258049009e1bf200ec0230092004c04b87f9003a01543114023803a015437e401d8046007404a404b8056004c0f0804b026a02b40a0801300920de401581e10b8a15841608e0f014d012e5e380b0803b0164011802b0026078420a80691c86007454c4023822200ac009804b01fa1fe449d80130046012202cc02b0092023c009402b8092004c01581f716621fe404b8b2a80ab016402440338066010a015c02b00920d140008ad6809f025c009402b8092390c009802b012e2ca2015c049068a00ac721804f00be2e1c5bd80551701017e021804f9c8629c4595807d16510126108804900320314030801303c201a4024806d0016018400f801300c6013c02f406d80c6018400f801303c2020c07682311335018e030801303c2012404580ff01c1018602480d500920064750802f0261013e11880ec8093325449f8013009e07840348048809f02040008ce08097078403440398026078407040138072012c03080870112013c0098a56809f01b401c804b00c2022472189e51c2e387400f81c500ea2ea201cc04b00c202245978039035e013a01cc04f00c6036c042804b00c2022449f8e4716c200e45b4404f80c20224027804b0235018e027804b00c20224031811a80db01b40258e4880c7018c025806d0022260a031c04b00c2021c04480531bd2007c02780110096018404488fb1316028c4c3404f8086018402580890fa60324024404b8096018c03680768097018c027804b00da01bc4294063809e012c03187d3022201fc05e87ed020d01fe0258063009e044403ec7d31c19018e021804a809f012c7218b2900860184721808701b638fc03f80bf0b4606dc0e28938809701f4027806d00c62b741d8810d1c86012c5ee8afc809701f4027806d00c6012a027c1111dda018c088801f00fa024c49e804f16bd024e0888e43048e02440864063821a00b406d807d1c86018c49c8b29009e2d22031c0db001a033c2ef80111296018c414407d80c2021c48580111cad004e009890e80db0184044800080c3390c4e9806d00c2010c4ea40758182106a036c06d00c2275a036c09b13b901a60e280e080c301840e8806902120232034c0db068a022c05f85a31342386407b89e280b30d14000404f818203da025c10315b900ee00082ab1d8a000a011c37901b1005e0878adc8017084466f82fd009e005c0058369003233347678c2d0112022c16780530076008c56e802f0095008e1ba8019004616745e68bc7058227ec5d98df31551008e11881b9070a008a01dc3b50075013e66f800b00ea039402c80fb00fa005c1ba836900320bbc1aa8ce501120b3c1c283eb07da000c0fe84eb03b20314706816d009e026405d8222809f05b452480e70fe21fbc27987f4802f0da41ec82b701a6005a01dc14d022a173a00bceb90116002c1b482b707b20064062805309d60bf41d58017029a2cb404f80eb019d005e2e781151dd9002e00b800b003200bc036401780d2002c1b48af90076013a005c069002e024c0288add00d2024c05583690032032c4968aef0076002a049c36904ca17dc04983ed07d2167a065c369185a0b3c66f82fd01ad005e1b486b500b2005a04cc0cb0fa21f5406887d680d301a400c809880d30064034806d82162aca034c06900da041409d406d80b201b2034c069063a049c09d40d385de01d2049cecf06d2005c1e580928077337c17e8ecf011217dc0778add01a600644e18b0704ca0dd41c2803b1609034e08c826506ea0fa41f6859f01a622ca08cc935002229ba08ac23101d5006e00d847a80d3006c034410f8036340a074c01b01d1040e00d81a28203006c620403b803600ea07cc01b02b103b600d8c7681d7006c27a40e18036347a06ec01b17e5036600d863481af006c17340d380362f5a067c01b17e9030e00d8602812f006c04b40838036398a02ec08300b9030600d8bf0817f006c3044071810601c205ec01b0b7902ee00d8a62816f006c63c40b58036306a059c01b1879020e04182ab054a0882041c2a70166031405a82a5054e007c00a8b391692020c5a140b3855202cc53b40b58556000415286fc81670a9415481208163006c60c400f8fa6003a056c01b07f502ae02880a91165027e1188b5e80bf00544b5400b8016215a00dc05f0036036c00f8a77016e017a00dc11900361d4c089405f80be0584017810c809f013c49a405f95ca2c6c21f843715ba2b8c6628ad91b6a01941848c5100bd02460898091016e340c01b8345055a0444008888101e2027c0f08e188123107c0548111016e024200ec01d0ff22b22054c01f0221029611681c1036d0246008809081430054016409f983231e45e68bc7028204dc74a8171059e2f8a04cc01f018901b6096806c812b390c49c400f85b602b43e6800e81270c5415b40918122252a047c1e1012500fe155803e806702b401940818002299a017c02f00a1000e0018050800300040284077803a29a2037c7d30085018600e89ba80a3014401681a900c2035a034c36919be0294616406180a201840088e671a0501860ad80f300a2) (ReplayFast.packedGroup 4 0xa400a800b004d005605e8030801b0aac012802d00560054008800d009500ae005801300d6009e006801f04260374434402580720114012807307562f740138adc804b04a401640178142005a00dc175064602b405f80c3016602d407485c50b4618ac0f181df03ba050c2a18bc3057e006c168837f0bda16bc2dd8657014a01e200bc02d005e00f401588b3006a005c0128852806b00bc37e802b807a00e4016802f003e00d4122803f1c7e02bc1c68057005500fe01e8035007201740c84035805a02f401f8035137e041a01fc0bd003e00943c88449007e00440568b5d01f2224201ac043017a314401a82f1007e041a01ec023022500e601c802f007a001c01c801900a221240098c26807b00dc01e403980723a8c0f08041019a0064026404180720104751404d80d224ea020c04d005900e64ee801913aa00bc4e080a913c600b415580bf0186152431580410072225c58e80671daa2f44099801b13c2076c1ba89db0a4a3782020c01900822752026c1e101c204ac05b400f801e060a025c00f0329012600780f08087003c0bc4039801e0472013c00f004d00ce007807a8057003c6e74009801e0022012c00f0049008e0078070803b02a40a7401380b6003e00980550dfa00740078042803b01540118adb0027004c00880330189))) (q (ReplayFast.packedGroup 3 0xc0008ea1003e00cc3fc8011129625044408145000b00844a240038006001c00b80468007001c0168005005e04a40048ea1028a002c05488d3003a000c1918de2801700840d440098046037a002c0e30059000e06380050006006408b4005805a00140018dfa800b002c001800d005e00240a280050169003600b8009007202741a28b6b10122cfc00d88ca801700bc74f8003801a04440018065000e005456b800b15ce2b7408780dd11663aa40078052802b001c0888eed00ca02440ad4007800e0442001c11100320144001802f0026011401c80f4801b044401d801f017200e413c400980d600b400682ab0012) (q (ReplayFast.packedGroup 1 0x230c0488d4b118d002e0798005000e043408780111a9624f2004c01301e50016008800300023a8407982ad006e007c4a58941028a00140248880800f) (ReplayFast.packedGroup 0 0x888113000603cc0008ea1000e0434002800b0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21813 : (runProg 6 (evenMask 217) (s21813,get4 s21813 0) p21813).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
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
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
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
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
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
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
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
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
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
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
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
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h67 h68 h74 h82 h85 h89 h110 h111 h114 h119 h121
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u68 Z141 68)
  have u32 := Z1625
  have u96 := Z1626
  have u47 := (R u111 Z2401 111)
  have u48 := Z2454
  have u112 := Z2455
  have u108 := (R u112 (R u111 Z2473 111) 112)
  have u104 := (R u112 (R u111 Z2474 111) 112)
  have u128 := (R u112 (R u111 Z2475 111) 112)
  have u80 := (R u112 (R u111 Z2476 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s21813 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6123 u21 21) u85 85),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1413,Z7371,Z1413,Z1413⟩,(R u113 Z2514 113),Z3767⟩,⟨⟨(R u68 Z385 68),(R (R (R Z7041 u21 21) u74 74) u85 85),(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R u32 Z1582 32),(R (R (R Z7509 u21 21) u82 82) u85 85),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2864,Z4066⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u110 110),(R (R Z7184 u74 74) u119 119),(R (R (R Z723 u74 74) u80 80) u110 110),(R (R (R Z723 u74 74) u80 80) u110 110)⟩,⟨Z1934,Z7595,Z1934,Z1934⟩,(R Z3152 u121 121),Z4314⟩,⟨⟨(R (R Z1197 u85 85) u119 119),(R Z7271 u74 74),(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R Z2214 u47 47),(R Z7697 u89 89),(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3463,Z4566⟩⟩,⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),(R Z6897 u119 119),(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨(R u96 Z1456 96),(R Z7402 u82 82),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R (R Z2651 u50 50) u51 51),Z3832⟩,⟨⟨Z519,(R Z7082 u82 82),Z519,Z519⟩,⟨(R u96 Z1652 96),(R (R Z7527 u82 82) u119 119),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2984,Z4130⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z7212 u74 74) u82 82),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1993,(R Z7629 u119 119),Z1993,Z1993⟩,(R (R Z3208 u110 110) u128 128),Z4382⟩,⟨⟨(R u96 Z1235 96),(R (R Z7295 u21 21) u85 85),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2253 48),Z7736,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3560,Z4638⟩⟩,⟨⟨⟨Z267,(R Z6946 u82 82),Z267,Z267⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R Z7425 u21 21) u85 85),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R u49 Z2698 49),Z3872⟩,⟨⟨(R Z590 u4 4),Z7106,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7545 u82 82),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z3032,Z4194⟩,⟨⟨Z989,(R (R (R Z7232 u21 21) u74 74) u85 85),Z989,Z989⟩,⟨(R u48 Z2048 48),(R (R Z7647 u21 21) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u48 (R u32 Z3283 32) 48),Z4444⟩,⟨⟨Z1312,(R (R Z7320 u21 21) u85 85),Z1312,Z1312⟩,(R u111 Z2336 111),Z3645,Z4710⟩⟩,⟨⟨⟨Z329,(R (R Z6973 u21 21) u85 85),Z329,Z329⟩,⟨(R u96 Z1556 96),(R Z7491 u82 82),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2780,Z3990⟩,⟨⟨Z665,(R Z7141 u119 119),Z665,Z665⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z7572 u21 21) u85 85),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,Z3093,Z4250⟩,⟨⟨Z1095,(R Z7249 u74 74),Z1095,Z1095⟩,⟨Z2152,(R (R Z7668 u21 21) u85 85),Z2152,Z2152⟩,Z3428,Z4506⟩,⟨⟨Z1374,(R (R Z7341 u21 21) u85 85),Z1374,Z1374⟩,(R u112 (R u111 Z2428 111) 112),Z3704,Z5176⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R Z6185 u21 21) u74 74) u85 85),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u32 Z1424 32),Z7375,(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u113 Z2603 113),Z3774⟩,⟨⟨(R u65 Z447 65),(R Z7046 u74 74),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1602 96),(R (R Z7513 u82 82) u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R (R (R Z2887 u104 104) u119 119) u128 128),Z4080⟩,⟨⟨(R Z747 u47 47),(R (R Z7188 u74 74) u82 82),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1956,Z7605,Z1956,Z1956⟩,(R Z3157 u121 121),Z4330⟩,⟨⟨(R u32 Z1203 32),(R Z7275 u74 74),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2229,(R (R Z7708 u89 89) u119 119),Z2229,Z2229⟩,Z3498,Z4586⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z6905 u21 21) u74 74) u85 85),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1466,(R Z7408 u82 82),Z1466,Z1466⟩,Z2673,Z3852⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z7087 u82 82),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7531 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z2994 u114 114) u121 121),Z4146⟩,⟨⟨Z894,(R (R Z7216 u74 74) u89 89),Z894,Z894⟩,⟨(R u111 Z2014 111),(R (R (R Z7633 u21 21) u85 85) u89 89),(R u111 Z2014 111),(R u111 Z2014 111)⟩,(R Z3232 u47 47),Z4398⟩,⟨⟨(R u96 Z1242 96),Z7305,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2261 48),Z7753,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3572,Z4654⟩⟩,⟨⟨⟨Z289,(R Z6950 u82 82),Z289,Z289⟩,⟨(R u32 Z1522 32),(R (R Z7429 u21 21) u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R (R Z2731 u85 85) u119 119),Z3877⟩,⟨⟨Z618,(R (R Z7111 u21 21) u85 85),Z618,Z618⟩,⟨(R Z1814 u67 67),(R (R Z7553 u82 82) u119 119),(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R Z3047 u121 121),Z4210⟩,⟨⟨Z998,(R (R (R Z7236 u21 21) u74 74) u85 85),Z998,Z998⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7651 u21 21) u85 85),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3328,Z4458⟩,⟨⟨Z1317,(R Z7328 u119 119),Z1317,Z1317⟩,Z2340,Z3654,Z4726⟩⟩,⟨⟨⟨Z342,(R (R Z6979 u21 21) u85 85),Z342,Z342⟩,⟨(R u96 Z1560 96),(R (R Z7497 u82 82) u119 119),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R Z2785 u114 114),Z4006⟩,⟨⟨Z669,(R Z7159 u119 119),Z669,Z669⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z7576 u21 21) u85 85),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,(R (R Z3104 u108 108) u128 128),Z4266⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z7255 u74 74),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2170,(R (R Z7672 u21 21) u85 85),Z2170,Z2170⟩,Z3434,Z4522⟩,⟨⟨Z1385,(R Z7345 u89 89),Z1385,Z1385⟩,(R u112 (R u111 Z2432 111) 112),Z3719,Z5236⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),(R Z6361 u82 82),(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨(R u32 Z1432 32),Z7381,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u113 Z2616 113),Z3820⟩,⟨⟨Z472,(R Z7051 u74 74),Z472,Z472⟩,⟨(R u96 Z1606 96),(R (R (R Z7518 u82 82) u89 89) u119 119),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2946,Z4094⟩,⟨⟨(R u111 Z763 111),(R (R Z7202 u74 74) u82 82),(R u111 Z763 111),(R u111 Z763 111)⟩,⟨(R (R Z1971 u104 104) u110 110),Z7615,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,Z3181,Z4346⟩,⟨⟨(R u32 Z1212 32),(R (R Z7283 u74 74) u119 119),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u111 Z2233 111),(R Z7721 u89 89),(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3505,Z4602⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6911 u74 74),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1485,Z7415,Z1485,Z1485⟩,(R Z2677 u114 114),Z3857⟩,⟨⟨Z551,(R Z7094 u82 82),Z551,Z551⟩,⟨Z1749,(R Z7536 u82 82),Z1749,Z1749⟩,Z3005,Z4162⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z7224 u74 74),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z2026 u104 104) u119 119),(R (R (R Z7637 u21 21) u85 85) u89 89),(R (R Z2026 u104 104) u119 119),(R (R Z2026 u104 104) u119 119)⟩,(R Z3236 u47 47),Z4414⟩,⟨⟨Z1250,(R Z7310 u82 82),Z1250,Z1250⟩,⟨Z2313,(R Z7764 u119 119),Z2313,Z2313⟩,Z3614,Z4670⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z6958 u82 82),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1532 32),(R Z7442 u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2750,Z3882⟩,⟨⟨Z634,(R (R Z7115 u21 21) u85 85),Z634,Z634⟩,⟨Z1820,(R (R Z7563 u82 82) u119 119),Z1820,Z1820⟩,Z3054,Z4222⟩,⟨⟨(R u68 Z1021 68),(R (R Z7240 u74 74) u89 89),(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R Z2130 u121 121),(R (R Z7659 u21 21) u85 85),(R Z2130 u121 121),(R Z2130 u121 121)⟩,Z3339,Z4474⟩,⟨⟨Z1333,(R (R (R Z7332 u21 21) u85 85) u89 89),Z1333,Z1333⟩,(R u48 Z2350 48),Z3668,Z5058⟩⟩,⟨⟨⟨(R Z349 u67 67),(R Z6989 u89 89),(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1574 32),(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2796,Z4022⟩,⟨⟨Z692,(R (R Z7174 u74 74) u82 82),Z692,Z692⟩,⟨Z1907,(R Z7582 u89 89),Z1907,Z1907⟩,Z3115,Z4282⟩,⟨⟨Z1148,(R Z7259 u74 74),Z1148,Z1148⟩,⟨(R (R Z2187 u74 74) u110 110),(R (R Z7681 u21 21) u85 85),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,Z3446,Z4538⟩,⟨⟨Z1404,(R Z7351 u89 89),Z1404,Z1404⟩,(R u112 (R u111 Z2436 111) 112),Z3756,Z5449⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),(R Z6887 u82 82),(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u96 Z1446 96),Z7395,(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2646,Z3828⟩,⟨⟨Z478,(R Z7057 u89 89),Z478,Z478⟩,⟨(R u96 Z1644 96),(R Z7522 u82 82),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2965,Z4114⟩,⟨⟨(R u111 Z768 111),(R (R Z7206 u74 74) u82 82),(R u111 Z768 111),(R u111 Z768 111)⟩,⟨Z1977,(R Z7623 u119 119),Z1977,Z1977⟩,Z3191,Z4366⟩,⟨⟨(R u32 Z1219 32),(R Z7290 u74 74),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2243 48),(R (R Z7728 u89 89) u119 119),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3540,Z4622⟩⟩,⟨⟨⟨Z261,(R Z6916 u74 74),Z261,Z261⟩,⟨Z1508,Z7421,Z1508,Z1508⟩,(R u49 Z2686 49),Z3866⟩,⟨⟨(R Z562 u67 67),Z7099,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1765,(R Z7541 u82 82),Z1765,Z1765⟩,(R (R Z3021 u51 51) u57 57),Z4178⟩,⟨⟨Z967,(R (R (R Z7228 u21 21) u74 74) u85 85),Z967,Z967⟩,⟨(R u48 Z2039 48),(R (R Z7643 u21 21) u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u111 Z3256 111),Z4430⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z7315 u82 82),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u111 Z2332 111),Z7810,(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3618,Z4686⟩⟩,⟨⟨⟨Z309,(R Z6967 u119 119),Z309,Z309⟩,⟨(R u96 Z1546 96),Z7452,(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2768,Z3886⟩,⟨⟨Z647,(R (R Z7124 u89 89) u119 119),Z647,Z647⟩,⟨Z1847,(R (R Z7568 u21 21) u85 85),Z1847,Z1847⟩,Z3078,Z4234⟩,⟨⟨(R u68 Z1025 68),(R (R Z7245 u74 74) u89 89),(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z2136,(R (R (R Z7663 u21 21) u85 85) u119 119),Z2136,Z2136⟩,Z3395,Z4490⟩,⟨⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R Z7336 u21 21) u85 85),(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,(R u48 Z2361 48),Z3684,Z5116⟩⟩,⟨⟨⟨Z377,Z7007,Z377,Z377⟩,⟨(R u32 Z1578 32),(R (R (R Z7505 u21 21) u82 82) u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R Z2810 u51 51),Z4050⟩,⟨⟨Z705,(R Z7178 u74 74),Z705,Z705⟩,⟨Z1922,(R Z7587 u89 89),Z1922,Z1922⟩,Z3134,Z4298⟩,⟨⟨Z1180,(R Z7266 u74 74),Z1180,Z1180⟩,⟨Z2204,(R (R Z7687 u21 21) u85 85),Z2204,Z2204⟩,Z3454,Z4554⟩,⟨⟨(R Z1408 u89 89),Z7360,(R Z1408 u89 89),(R Z1408 u89 89)⟩,(R u48 (R Z2471 u47 47) 48),Z3761,Z5495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),(R Z6127 u89 89),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u32 Z1414 32),Z7372,(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u113 Z2516 113),Z3769⟩,⟨⟨(R u68 Z391 68),(R (R Z7042 u74 74) u89 89),(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u96 Z1599 96),(R (R (R Z7510 u21 21) u82 82) u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2865,Z4070⟩,⟨⟨Z724,(R Z7185 u74 74),Z724,Z724⟩,⟨Z1941,Z7598,Z1941,Z1941⟩,(R Z3153 u121 121),Z4318⟩,⟨⟨(R Z1199 u119 119),(R Z7272 u74 74),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u111 Z2226 111),(R (R Z7701 u89 89) u119 119),(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3464,Z4574⟩⟩,⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z6899,(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨(R u96 Z1457 96),(R Z7403 u82 82),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R (R Z2652 u50 50) u51 51),Z3842⟩,⟨⟨Z522,(R (R (R Z7083 u21 21) u82 82) u85 85),Z522,Z522⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z7528 u82 82),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,Z2985,Z4134⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z7213 u74 74) u82 82),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1996,Z7630,Z1996,Z1996⟩,(R (R Z3210 u110 110) u128 128),Z4386⟩,⟨⟨(R u96 Z1236 96),(R Z7296 u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2254 48),Z7741,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3561,Z4642⟩⟩,⟨⟨⟨Z277,(R (R (R Z6947 u21 21) u82 82) u85 85),Z277,Z277⟩,⟨Z1519,(R (R Z7426 u21 21) u85 85),Z1519,Z1519⟩,(R u113 Z2712 113),Z3874⟩,⟨⟨(R Z591 u4 4),(R (R (R Z7107 u21 21) u85 85) u89 89),(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7548 u82 82) u119 119),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z3035,Z4198⟩,⟨⟨Z990,(R (R (R Z7233 u21 21) u74 74) u85 85),Z990,Z990⟩,⟨(R u48 Z2050 48),(R (R (R Z7648 u21 21) u85 85) u119 119),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u48 (R u32 Z3284 32) 48),Z4446⟩,⟨⟨Z1314,Z7323,Z1314,Z1314⟩,(R u111 Z2337 111),Z3647,Z4714⟩⟩,⟨⟨⟨Z334,(R (R Z6974 u21 21) u85 85),Z334,Z334⟩,⟨(R u96 Z1557 96),(R Z7492 u82 82),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R Z2781 u114 114),Z3994⟩,⟨⟨Z666,(R Z7148 u119 119),Z666,Z666⟩,⟨Z1871,(R (R Z7573 u21 21) u85 85),Z1871,Z1871⟩,(R (R Z3099 u108 108) u128 128),Z4254⟩,⟨⟨Z1114,(R Z7250 u74 74),Z1114,Z1114⟩,⟨Z2155,(R (R (R Z7669 u21 21) u85 85) u119 119),Z2155,Z2155⟩,Z3430,Z4510⟩,⟨⟨Z1375,(R (R Z7342 u21 21) u85 85),Z1375,Z1375⟩,(R u112 (R u111 Z2429 111) 112),Z3706,Z5211⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),(R Z6227 u74 74),(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨(R u32 Z1425 32),Z7376,(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u113 Z2604 113),Z3793⟩,⟨⟨(R u65 Z450 65),(R Z7047 u74 74),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1603 96),(R (R Z7514 u82 82) u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R (R (R Z2890 u104 104) u119 119) u128 128),Z4082⟩,⟨⟨(R Z748 u47 47),(R (R (R Z7190 u21 21) u74 74) u85 85),(R Z748 u47 47),(R Z748 u47 47)⟩,⟨Z1957,(R Z7608 u119 119),Z1957,Z1957⟩,Z3158,Z4334⟩,⟨⟨(R u32 Z1206 32),(R Z7277 u74 74),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2230,(R Z7710 u89 89),Z2230,Z2230⟩,Z3500,Z4590⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z6906 u74 74) u89 89),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1472,(R Z7409 u82 82),Z1472,Z1472⟩,Z2674,Z3854⟩,⟨⟨Z541,(R (R Z7091 u82 82) u119 119),Z541,Z541⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7532 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R Z2996 u114 114) u121 121),Z4150⟩,⟨⟨(R u2 Z897 2),(R Z7217 u74 74),(R u2 Z897 2),(R u2 Z897 2)⟩,⟨Z2016,(R (R (R Z7634 u21 21) u85 85) u89 89),Z2016,Z2016⟩,Z3233,Z4402⟩,⟨⟨(R u96 Z1244 96),(R Z7307 u82 82),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2295,Z7754,Z2295,Z2295⟩,Z3591,Z4658⟩⟩,⟨⟨⟨Z293,(R Z6954 u82 82),Z293,Z293⟩,⟨(R u32 Z1523 32),(R (R (R Z7430 u21 21) u85 85) u119 119),(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2734,Z3878⟩,⟨⟨Z621,(R (R Z7112 u21 21) u85 85),Z621,Z621⟩,⟨(R Z1815 u67 67),(R Z7559 u82 82),(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R Z3049 u121 121),Z4212⟩,⟨⟨(R Z1010 u4 4),(R (R (R Z7237 u21 21) u74 74) u85 85),(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7653 u21 21) u85 85),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3331,Z4462⟩,⟨⟨Z1327,Z7329,Z1327,Z1327⟩,Z2341,Z3663,Z4730⟩⟩,⟨⟨⟨Z346,(R (R Z6981 u21 21) u85 85),Z346,Z346⟩,⟨(R u96 Z1561 96),(R Z7498 u82 82),(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2789,Z4010⟩,⟨⟨Z670,(R Z7167 u119 119),Z670,Z670⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z7577 u21 21) u85 85),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,Z3105,Z4270⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R Z7256 u74 74),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R (R Z2183 u108 108) u110 110),(R (R (R Z7674 u21 21) u85 85) u119 119),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3436,Z4526⟩,⟨⟨Z1394,(R Z7346 u89 89),Z1394,Z1394⟩,(R u112 (R u111 Z2433 111) 112),Z3722,Z5242⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),(R Z6363 u82 82),(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R u96 Z1440 96),(R Z7384 u119 119),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u113 Z2617 113),Z3821⟩,⟨⟨(R u2 Z473 2),Z7053,(R u2 Z473 2),(R u2 Z473 2)⟩,⟨(R u96 Z1607 96),(R (R Z7519 u82 82) u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2958,Z4098⟩,⟨⟨Z764,(R (R (R (R Z7203 u21 21) u74 74) u82 82) u85 85),Z764,Z764⟩,⟨(R (R Z1972 u104 104) u110 110),Z7616,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,Z3182,Z4350⟩,⟨⟨(R u32 Z1215 32),(R (R Z7287 u74 74) u119 119),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u111 Z2234 111),(R Z7722 u89 89),(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3506,Z4606⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z6913 u74 74) u119 119),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1489,Z7416,Z1489,Z1489⟩,(R Z2678 u114 114),Z3859⟩,⟨⟨Z554,(R (R Z7095 u21 21) u85 85),Z554,Z554⟩,⟨(R (R Z1761 u66 66) u114 114),(R Z7538 u82 82),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,Z3006,Z4166⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z7225 u74 74),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2032 48),(R (R (R Z7638 u21 21) u85 85) u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u111 Z3249 111),Z4418⟩,⟨⟨Z1255,(R Z7311 u82 82),Z1255,Z1255⟩,⟨Z2314,Z7770,Z2314,Z2314⟩,Z3615,Z4674⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z6959 u21 21) u85 85),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1533 32),(R Z7443 u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2754,Z3883⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R (R Z7117 u21 21) u85 85),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1821,(R Z7565 u82 82),Z1821,Z1821⟩,Z3074,Z4226⟩,⟨⟨Z1022,(R (R Z7241 u74 74) u89 89),Z1022,Z1022⟩,⟨(R Z2133 u121 121),(R (R Z7660 u21 21) u85 85),(R Z2133 u121 121),(R Z2133 u121 121)⟩,Z3385,Z4478⟩,⟨⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R Z7333 u21 21) u85 85),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,(R u48 Z2351 48),Z3672,Z5060⟩⟩,⟨⟨⟨(R Z351 u67 67),(R Z6990 u89 89),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1575 32),(R (R (R Z7502 u21 21) u82 82) u85 85),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2797,Z4026⟩,⟨⟨Z694,(R Z7175 u74 74),Z694,Z694⟩,⟨Z1918,(R Z7583 u89 89),Z1918,Z1918⟩,Z3121,Z4286⟩,⟨⟨Z1155,(R Z7262 u74 74),Z1155,Z1155⟩,⟨(R (R (R Z2188 u74 74) u108 108) u110 110),(R (R (R Z7682 u21 21) u85 85) u119 119),(R (R (R Z2188 u74 74) u108 108) u110 110),(R (R (R Z2188 u74 74) u108 108) u110 110)⟩,Z3447,Z4542⟩,⟨⟨Z1405,Z7353,Z1405,Z1405⟩,(R u112 (R u111 Z2437 111) 112),Z3758,Z5450⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z6888,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u96 Z1450 96),Z7397,(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2647,Z3829⟩,⟨⟨(R u2 Z479 2),(R Z7064 u119 119),(R u2 Z479 2),(R u2 Z479 2)⟩,⟨(R u96 Z1645 96),(R Z7524 u82 82),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R (R Z2968 u50 50) u57 57),Z4118⟩,⟨⟨(R u111 Z770 111),(R (R Z7207 u74 74) u82 82),(R u111 Z770 111),(R u111 Z770 111)⟩,⟨Z1980,Z7626,Z1980,Z1980⟩,Z3193,Z4370⟩,⟨⟨(R u32 Z1221 32),(R Z7291 u74 74),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2247 48),(R (R Z7729 u89 89) u119 119),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3553,Z4626⟩⟩,⟨⟨⟨Z262,(R Z6918 u82 82),Z262,Z262⟩,⟨(R (R Z1513 u85 85) u89 89),Z7422,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R u49 Z2687 49),Z3868⟩,⟨⟨(R Z564 u67 67),(R Z7103 u119 119),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1770,(R (R Z7542 u82 82) u119 119),Z1770,Z1770⟩,(R (R Z3023 u51 51) u57 57),Z4182⟩,⟨⟨(R Z985 u67 67),(R (R (R Z7229 u21 21) u74 74) u85 85),(R Z985 u67 67),(R Z985 u67 67)⟩,⟨(R u48 Z2041 48),(R (R Z7644 u21 21) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R (R Z3259 u119 119) u128 128),Z4434⟩,⟨⟨Z1307,(R (R Z7316 u82 82) u119 119),Z1307,Z1307⟩,⟨(R u111 Z2333 111),Z7811,(R u111 Z2333 111),(R u111 Z2333 111)⟩,Z3619,Z4690⟩⟩,⟨⟨⟨Z310,Z6969,Z310,Z310⟩,⟨(R u96 Z1547 96),Z7467,(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2774,Z3978⟩,⟨⟨Z648,(R Z7125 u89 89),Z648,Z648⟩,⟨(R u68 Z1848 68),(R (R Z7569 u21 21) u85 85),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z3080,Z4238⟩,⟨⟨(R u68 Z1034 68),(R (R Z7246 u74 74) u89 89),(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z2144,(R (R Z7664 u21 21) u85 85),Z2144,Z2144⟩,Z3397,Z4494⟩,⟨⟨Z1360,(R (R Z7337 u21 21) u85 85),Z1360,Z1360⟩,(R u48 Z2362 48),Z3699,Z5122⟩⟩,⟨⟨⟨(R Z378 u4 4),(R Z7037 u74 74),(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u32 Z1579 32),(R (R (R Z7506 u21 21) u82 82) u85 85),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R Z2813 u51 51),Z4054⟩,⟨⟨(R (R (R Z719 u74 74) u80 80) u110 110),(R Z7179 u74 74),(R (R (R Z719 u74 74) u80 80) u110 110),(R (R (R Z719 u74 74) u80 80) u110 110)⟩,⟨Z1923,Z7590,Z1923,Z1923⟩,Z3135,Z4302⟩,⟨⟨Z1191,(R Z7267 u74 74),Z1191,Z1191⟩,⟨Z2205,(R Z7688 u89 89),Z2205,Z2205⟩,Z3456,Z4556⟩,⟨⟨(R Z1409 u89 89),Z7362,(R Z1409 u89 89),(R Z1409 u89 89)⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z3763,Z5603⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z6159,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 Z1418 32),(R Z7373 u119 119),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u113 Z2517 113),Z3771⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R Z7043 u74 74),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u96 Z1600 96),(R (R (R Z7511 u21 21) u82 82) u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2866,Z4074⟩,⟨⟨Z735,(R Z7186 u74 74),Z735,Z735⟩,⟨Z1945,Z7603,Z1945,Z1945⟩,(R Z3154 u121 121),Z4322⟩,⟨⟨(R (R Z1200 u85 85) u119 119),(R Z7273 u74 74),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u111 Z2227 111),(R Z7703 u89 89),(R u111 Z2227 111),(R u111 Z2227 111)⟩,Z3465,Z4578⟩⟩,⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),(R Z6901 u74 74),(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R u96 Z1458 96),(R Z7404 u82 82),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2671,Z3847⟩,⟨⟨Z531,(R (R Z7084 u82 82) u89 89),Z531,Z531⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7529 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2988,Z4138⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7214 u74 74) u82 82),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1999 u47 47),Z7631,(R Z1999 u47 47),(R Z1999 u47 47)⟩,Z3211,Z4390⟩,⟨⟨(R u96 Z1238 96),Z7298,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2255 48),Z7743,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3564,Z4646⟩⟩,⟨⟨⟨Z287,(R (R Z6948 u82 82) u89 89),Z287,Z287⟩,⟨(R u32 Z1520 32),(R (R Z7427 u21 21) u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u113 Z2713 113),Z3875⟩,⟨⟨(R u68 Z599 68),(R (R Z7108 u21 21) u85 85),(R u68 Z599 68),(R u68 Z599 68)⟩,⟨Z1799,(R Z7549 u82 82),Z1799,Z1799⟩,Z3044,Z4202⟩,⟨⟨Z993,(R (R (R (R Z7234 u21 21) u74 74) u85 85) u119 119),Z993,Z993⟩,⟨Z2083,(R (R Z7649 u21 21) u85 85),Z2083,Z2083⟩,Z3322,Z4450⟩,⟨⟨Z1315,Z7325,Z1315,Z1315⟩,Z2338,Z3649,Z4718⟩⟩,⟨⟨⟨Z336,(R (R Z6975 u21 21) u85 85),Z336,Z336⟩,⟨(R u96 Z1558 96),(R Z7493 u82 82),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R Z2782 u114 114),Z3998⟩,⟨⟨Z667,(R Z7154 u119 119),Z667,Z667⟩,⟨Z1873,(R (R (R Z7574 u21 21) u85 85) u119 119),Z1873,Z1873⟩,(R (R Z3101 u108 108) u128 128),Z4258⟩,⟨⟨Z1137,(R Z7251 u74 74),Z1137,Z1137⟩,⟨Z2156,(R (R Z7670 u21 21) u85 85),Z2156,Z2156⟩,Z3432,Z4514⟩,⟨⟨Z1376,(R Z7343 u89 89),Z1376,Z1376⟩,(R u112 (R u111 Z2430 111) 112),Z3708,Z5217⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),(R Z6351 u82 82),(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R u32 Z1426 32),(R Z7379 u119 119),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u113 Z2605 113),Z3794⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R (R Z7049 u74 74) u119 119),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1604 96),(R (R Z7515 u82 82) u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R (R (R Z2891 u104 104) u119 119) u128 128),Z4086⟩,⟨⟨(R Z749 u47 47),(R Z7194 u74 74),(R Z749 u47 47),(R Z749 u47 47)⟩,⟨Z1960,Z7610,Z1960,Z1960⟩,Z3163,Z4338⟩,⟨⟨(R u32 Z1209 32),(R Z7278 u74 74),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2231,(R Z7716 u89 89),Z2231,Z2231⟩,Z3501,Z4594⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6907 u74 74),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1473,(R Z7410 u82 82),Z1473,Z1473⟩,(R Z2675 u114 114),Z3855⟩,⟨⟨Z544,(R Z7092 u82 82),Z544,Z544⟩,⟨Z1712,(R Z7534 u82 82),Z1712,Z1712⟩,(R (R Z2997 u114 114) u121 121),Z4154⟩,⟨⟨Z936,(R Z7218 u74 74),Z936,Z936⟩,⟨(R u111 Z2018 111),(R (R (R Z7635 u21 21) u85 85) u89 89),(R u111 Z2018 111),(R u111 Z2018 111)⟩,(R Z3234 u47 47),Z4406⟩,⟨⟨(R u96 Z1245 96),(R (R (R Z7308 u21 21) u82 82) u85 85),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2304,Z7757,Z2304,Z2304⟩,Z3595,Z4662⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z6956 u82 82),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1530 32),(R (R Z7432 u21 21) u85 85),(R u32 Z1530 32),(R u32 Z1530 32)⟩,Z2748,Z3880⟩,⟨⟨Z622,(R (R Z7113 u21 21) u85 85),Z622,Z622⟩,⟨(R Z1817 u67 67),(R (R Z7561 u82 82) u119 119),(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R Z3051 u121 121),Z4214⟩,⟨⟨(R Z1014 u4 4),(R (R Z7238 u74 74) u89 89),(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7655 u21 21) u85 85),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3333,Z4466⟩,⟨⟨Z1328,Z7330,Z1328,Z1328⟩,(R Z2346 u110 110),Z3665,Z4962⟩⟩,⟨⟨⟨(R Z347 u67 67),(R Z6983 u89 89),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1572,(R Z7499 u82 82),Z1572,Z1572⟩,Z2791,Z4014⟩,⟨⟨Z671,(R Z7168 u119 119),Z671,Z671⟩,⟨Z1899,(R Z7578 u89 89),Z1899,Z1899⟩,Z3108,Z4274⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R Z7257 u74 74),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R (R (R Z2184 u74 74) u108 108) u110 110),(R (R Z7677 u21 21) u85 85),(R (R (R Z2184 u74 74) u108 108) u110 110),(R (R (R Z2184 u74 74) u108 108) u110 110)⟩,Z3437,Z4530⟩,⟨⟨Z1395,(R (R Z7349 u89 89) u119 119),Z1395,Z1395⟩,(R u112 (R u111 Z2434 111) 112),Z3724,Z5432⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z6547,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u96 Z1444 96),(R Z7393 u119 119),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2628,Z3823⟩,⟨⟨(R u2 Z474 2),(R Z7054 u82 82),(R u2 Z474 2),(R u2 Z474 2)⟩,⟨(R u32 Z1642 32),(R (R Z7520 u82 82) u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2959,Z4102⟩,⟨⟨(R u111 Z765 111),(R (R (R Z7204 u74 74) u82 82) u89 89),(R u111 Z765 111),(R u111 Z765 111)⟩,⟨(R (R Z1974 u104 104) u110 110),Z7617,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,Z3184,Z4354⟩,⟨⟨(R u32 Z1216 32),(R (R Z7288 u74 74) u119 119),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2235,(R Z7725 u89 89),Z2235,Z2235⟩,Z3510,Z4614⟩⟩,⟨⟨⟨(R Z244 u85 85),(R Z6914 u74 74),(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R Z1490 u21 21),(R Z7419 u119 119),(R Z1490 u21 21),(R Z1490 u21 21)⟩,Z2681,Z3860⟩,⟨⟨(R Z559 u67 67),(R Z7096 u89 89),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R (R Z1762 u66 66) u114 114),(R Z7539 u82 82),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,Z3009,Z4170⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z7226 u74 74),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2035 48),(R (R (R (R Z7639 u21 21) u85 85) u89 89) u119 119),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3250,Z4422⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z7312 u82 82),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2315,Z7789,Z2315,Z2315⟩,Z3616,Z4678⟩⟩,⟨⟨⟨Z300,(R Z6960 u89 89),Z300,Z300⟩,⟨(R u32 Z1534 32),Z7445,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R Z2757 u50 50),Z3884⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z7119 u89 89),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1826,(R Z7566 u82 82),Z1826,Z1826⟩,Z3075,Z4228⟩,⟨⟨(R u68 Z1023 68),(R (R Z7243 u74 74) u89 89),(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R Z2134 u121 121),(R (R Z7661 u21 21) u85 85),(R Z2134 u121 121),(R Z2134 u121 121)⟩,Z3392,Z4482⟩,⟨⟨(R (R Z1355 u82 82) u89 89),(R (R Z7334 u21 21) u85 85),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,(R u48 Z2359 48),Z3675,Z5091⟩⟩,⟨⟨⟨(R Z352 u67 67),(R Z6997 u119 119),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1576 32),(R (R (R Z7503 u21 21) u82 82) u85 85),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2802,Z4042⟩,⟨⟨Z695,(R (R (R Z7176 u21 21) u74 74) u85 85),Z695,Z695⟩,⟨Z1919,(R (R Z7584 u89 89) u119 119),Z1919,Z1919⟩,(R Z3130 u57 57),Z4290⟩,⟨⟨Z1167,(R Z7264 u74 74),Z1167,Z1167⟩,⟨Z2189,(R (R (R Z7683 u21 21) u85 85) u119 119),Z2189,Z2189⟩,Z3451,Z4546⟩,⟨⟨Z1406,Z7355,Z1406,Z1406⟩,(R u111 Z2453 111),Z3759,Z5453⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),(R (R Z6889 u21 21) u85 85),(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u96 Z1451 96),(R (R (R Z7399 u21 21) u82 82) u85 85),(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2648,Z3830⟩,⟨⟨Z512,(R (R Z7070 u21 21) u85 85),Z512,Z512⟩,⟨(R u96 Z1648 96),(R Z7525 u82 82),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R (R Z2970 u50 50) u57 57),Z4122⟩,⟨⟨(R Z771 u80 80),(R (R Z7208 u74 74) u82 82),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1989,(R Z7627 u119 119),Z1989,Z1989⟩,Z3202,Z4374⟩,⟨⟨(R u96 Z1229 96),(R Z7292 u74 74),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2248 48),(R Z7730 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3555,Z4630⟩⟩,⟨⟨⟨Z263,(R (R Z6920 u21 21) u85 85),Z263,Z263⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R (R Z7423 u21 21) u85 85) u89 89),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u49 Z2692 49),Z3869⟩,⟨⟨Z565,Z7104,Z565,Z565⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z7543 u82 82),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R (R Z3025 u51 51) u57 57),Z4186⟩,⟨⟨(R Z986 u67 67),(R (R (R Z7230 u21 21) u74 74) u85 85),(R Z986 u67 67),(R Z986 u67 67)⟩,⟨(R u48 Z2044 48),(R (R Z7645 u21 21) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u48 (R u32 Z3274 32) 48),Z4438⟩,⟨⟨Z1309,(R Z7317 u82 82),Z1309,Z1309⟩,⟨(R u111 Z2334 111),(R Z7837 u119 119),(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3620,Z4694⟩⟩,⟨⟨⟨Z320,Z6970,Z320,Z320⟩,⟨(R u96 Z1548 96),(R (R (R Z7489 u21 21) u82 82) u85 85),(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2775,Z3982⟩,⟨⟨Z654,(R Z7133 u119 119),Z654,Z654⟩,⟨(R u68 Z1854 68),(R (R Z7570 u21 21) u85 85),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z3082,Z4242⟩,⟨⟨(R u68 Z1035 68),(R (R Z7247 u74 74) u89 89),(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z2145,(R (R Z7665 u21 21) u85 85),Z2145,Z2145⟩,Z3424,Z4498⟩,⟨⟨Z1362,(R (R (R Z7339 u21 21) u85 85) u119 119),Z1362,Z1362⟩,(R u48 Z2363 48),Z3701,Z5158⟩⟩,⟨⟨⟨(R Z379 u4 4),(R (R Z7039 u74 74) u82 82),(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u32 Z1580 32),(R (R (R Z7507 u21 21) u82 82) u85 85),(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2841,Z4058⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u110 110),(R Z7181 u74 74),(R (R (R Z720 u74 74) u80 80) u110 110),(R (R (R Z720 u74 74) u80 80) u110 110)⟩,⟨Z1924,(R Z7593 u119 119),Z1924,Z1924⟩,Z3141,Z4306⟩,⟨⟨(R Z1195 u85 85),(R Z7269 u74 74),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2209,(R Z7689 u89 89),Z2209,Z2209⟩,Z3460,Z4558⟩,⟨⟨(R Z1410 u89 89),(R Z7366 u119 119),(R Z1410 u89 89),(R Z1410 u89 89)⟩,(R u113 Z2511 113),Z3764,Z5800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),(R Z6183 u74 74),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 Z1419 32),Z7374,(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R (R (R u113 Z2521 113) u114 114) u121 121),Z3773⟩,⟨⟨(R u65 Z443 65),(R Z7045 u74 74),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1601 96),(R (R Z7512 u82 82) u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2879,Z4078⟩,⟨⟨(R Z746 u47 47),(R Z7187 u74 74),(R Z746 u47 47),(R Z746 u47 47)⟩,⟨Z1950,Z7604,Z1950,Z1950⟩,(R Z3156 u121 121),Z4326⟩,⟨⟨Z1201,(R (R Z7274 u74 74) u119 119),Z1201,Z1201⟩,⟨(R u111 Z2228 111),(R Z7704 u89 89),(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3467,Z4582⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),(R (R Z6903 u74 74) u82 82),(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,⟨Z1463,(R (R Z7407 u82 82) u119 119),Z1463,Z1463⟩,Z2672,Z3848⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z7085 u82 82),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7530 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R Z2993 u114 114) u121 121),Z4142⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z7215 u21 21) u74 74) u85 85),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z2002 u47 47),Z7632,(R Z2002 u47 47),(R Z2002 u47 47)⟩,Z3222,Z4394⟩,⟨⟨(R u96 Z1241 96),Z7299,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2260 48),Z7747,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3566,Z4650⟩⟩,⟨⟨⟨Z288,(R Z6949 u82 82),Z288,Z288⟩,⟨(R u32 Z1521 32),(R (R Z7428 u21 21) u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u113 Z2724 113),Z3876⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R (R Z7110 u21 21) u85 85),(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R Z1813 u67 67),(R Z7551 u82 82),(R Z1813 u67 67),(R Z1813 u67 67)⟩,(R Z3046 u121 121),Z4206⟩,⟨⟨Z996,(R (R (R Z7235 u21 21) u74 74) u85 85),Z996,Z996⟩,⟨Z2084,(R (R Z7650 u21 21) u85 85),Z2084,Z2084⟩,Z3324,Z4454⟩,⟨⟨Z1316,Z7327,Z1316,Z1316⟩,Z2339,Z3651,Z4722⟩⟩,⟨⟨⟨Z341,(R (R (R Z6978 u21 21) u85 85) u119 119),Z341,Z341⟩,⟨(R u96 Z1559 96),(R Z7494 u82 82),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R Z2783 u114 114),Z4002⟩,⟨⟨Z668,Z7155,Z668,Z668⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z7575 u21 21) u85 85),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,(R (R Z3103 u108 108) u128 128),Z4262⟩,⟨⟨Z1141,(R (R Z7253 u74 74) u119 119),Z1141,Z1141⟩,⟨Z2162,(R (R Z7671 u21 21) u85 85),Z2162,Z2162⟩,Z3433,Z4518⟩,⟨⟨Z1380,(R Z7344 u89 89),Z1380,Z1380⟩,(R u112 (R u111 Z2431 111) 112),Z3716,Z5235⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),(R (R (R Z6353 u21 21) u82 82) u85 85),(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R u32 Z1430 32),Z7380,(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u113 Z2615 113),Z3810⟩,⟨⟨Z471,(R Z7050 u74 74),Z471,Z471⟩,⟨(R u96 Z1605 96),(R (R Z7516 u82 82) u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R (R Z2892 u104 104) u128 128),Z4090⟩,⟨⟨Z761,(R Z7195 u74 74),Z761,Z761⟩,⟨Z1969,Z7611,Z1969,Z1969⟩,Z3179,Z4342⟩,⟨⟨(R u32 Z1210 32),(R (R Z7279 u74 74) u119 119),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u111 Z2232 111),(R (R Z7719 u89 89) u119 119),(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3503,Z4598⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z6908 u74 74),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1478,(R Z7412 u89 89),Z1478,Z1478⟩,(R Z2676 u114 114),Z3856⟩,⟨⟨Z548,(R Z7093 u82 82),Z548,Z548⟩,⟨Z1723,(R (R Z7535 u82 82) u119 119),Z1723,Z1723⟩,Z2999,Z4158⟩,⟨⟨Z941,(R Z7220 u74 74),Z941,Z941⟩,⟨(R u111 Z2021 111),(R (R (R Z7636 u21 21) u85 85) u89 89),(R u111 Z2021 111),(R u111 Z2021 111)⟩,(R Z3235 u47 47),Z4410⟩,⟨⟨(R u96 Z1247 96),(R (R Z7309 u82 82) u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2312,(R Z7763 u119 119),Z2312,Z2312⟩,Z3613,Z4666⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z6957 u82 82),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1531 32),(R (R Z7433 u21 21) u85 85),(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2749,Z3881⟩,⟨⟨Z628,(R (R (R Z7114 u21 21) u85 85) u119 119),Z628,Z628⟩,⟨Z1818,(R (R Z7562 u82 82) u119 119),Z1818,Z1818⟩,Z3052,Z4218⟩,⟨⟨(R Z1015 u4 4),(R (R Z7239 u74 74) u89 89),(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z2116,(R (R (R Z7656 u21 21) u85 85) u119 119),Z2116,Z2116⟩,Z3335,Z4470⟩,⟨⟨Z1330,Z7331,Z1330,Z1330⟩,(R u48 Z2349 48),Z3666,Z4996⟩⟩,⟨⟨⟨(R Z348 u67 67),(R Z6984 u89 89),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1573 32),(R Z7500 u82 82),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2795,Z4018⟩,⟨⟨Z676,(R Z7169 u119 119),Z676,Z676⟩,⟨Z1905,(R Z7579 u89 89),Z1905,Z1905⟩,Z3109,Z4278⟩,⟨⟨(R (R Z1146 u82 82) u85 85),(R Z7258 u74 74),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R (R (R Z2185 u74 74) u108 108) u110 110),(R (R (R Z7678 u21 21) u85 85) u119 119),(R (R (R Z2185 u74 74) u108 108) u110 110),(R (R (R Z2185 u74 74) u108 108) u110 110)⟩,Z3445,Z4534⟩,⟨⟨Z1403,(R Z7350 u89 89),Z1403,Z1403⟩,(R u112 (R u111 Z2435 111) 112),Z3737,Z5443⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z6549,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u96 Z1445 96),(R Z7394 u119 119),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2645,Z3826⟩,⟨⟨Z475,(R (R Z7056 u21 21) u85 85),Z475,Z475⟩,⟨(R u96 Z1643 96),(R (R Z7521 u82 82) u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2962,Z4110⟩,⟨⟨(R u111 Z766 111),(R (R Z7205 u74 74) u82 82),(R u111 Z766 111),(R u111 Z766 111)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z7619 u119 119),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,Z3189,Z4362⟩,⟨⟨(R u32 Z1218 32),(R (R Z7289 u74 74) u119 119),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2239 u108 108),(R (R Z7727 u89 89) u119 119),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3515,Z4618⟩⟩,⟨⟨⟨Z247,(R Z6915 u74 74),Z247,Z247⟩,⟨Z1502,Z7420,Z1502,Z1502⟩,(R u49 Z2682 49),Z3861⟩,⟨⟨(R Z560 u67 67),Z7098,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R (R Z1763 u66 66) u114 114),(R Z7540 u82 82),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,Z3018,Z4174⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2038 48),(R (R (R Z7641 u21 21) u85 85) u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u111 Z3253 111),Z4426⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z7314 u82 82),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z2318 u47 47),(R Z7808 u119 119),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3617,Z4682⟩⟩,⟨⟨⟨Z308,Z6962,Z308,Z308⟩,⟨(R u32 Z1535 32),Z7446,(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2762,Z3885⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R Z7120 u89 89),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R Z1843 u4 4),(R (R (R Z7567 u21 21) u85 85) u89 89),(R Z1843 u4 4),(R Z1843 u4 4)⟩,Z3077,Z4230⟩,⟨⟨Z1024,(R (R (R Z7244 u74 74) u89 89) u119 119),Z1024,Z1024⟩,⟨(R Z2135 u121 121),(R (R Z7662 u21 21) u85 85),(R Z2135 u121 121),(R Z2135 u121 121)⟩,Z3394,Z4486⟩,⟨⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R Z7335 u21 21) u85 85),(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,(R u48 Z2360 48),Z3680,Z5097⟩⟩,⟨⟨⟨(R Z374 u4 4),Z6999,(R Z374 u4 4),(R Z374 u4 4)⟩,⟨(R u32 Z1577 32),(R (R (R Z7504 u21 21) u82 82) u85 85),(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2807,Z4046⟩,⟨⟨Z697,(R (R Z7177 u74 74) u89 89),Z697,Z697⟩,⟨Z1920,(R Z7585 u89 89),Z1920,Z1920⟩,(R Z3131 u57 57),Z4294⟩,⟨⟨(R Z1172 u21 21),(R Z7265 u74 74),(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2203,(R (R (R Z7684 u21 21) u85 85) u119 119),Z2203,Z2203⟩,Z3452,Z4550⟩,⟨⟨(R Z1407 u89 89),Z7359,(R Z1407 u89 89),(R Z1407 u89 89)⟩,(R u48 Z2463 48),Z3760,Z5459⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),(R Z6890 u89 89),(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨(R u96 Z1452 96),(R Z7401 u82 82),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R (R Z2650 u50 50) u51 51),Z3831⟩,⟨⟨Z518,(R Z7078 u119 119),Z518,Z518⟩,⟨(R u96 Z1649 96),(R Z7526 u82 82),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R (R Z2971 u50 50) u57 57),Z4126⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R (R Z7211 u74 74) u82 82) u119 119),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1990,(R Z7628 u119 119),Z1990,Z1990⟩,(R (R Z3207 u110 110) u128 128),Z4378⟩,⟨⟨(R u96 Z1232 96),Z7294,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2249 48),(R Z7732 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3559,Z4634⟩⟩,⟨⟨⟨(R u2 Z265 2),(R (R Z6934 u21 21) u85 85),(R u2 Z265 2),(R u2 Z265 2)⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z7424 u21 21) u85 85),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,(R u49 Z2693 49),Z3870⟩,⟨⟨Z588,Z7105,Z588,Z588⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7544 u82 82),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z3031,Z4190⟩,⟨⟨(R Z988 u67 67),(R (R (R Z7231 u21 21) u74 74) u85 85),(R Z988 u67 67),(R Z988 u67 67)⟩,⟨(R u48 Z2047 48),(R (R Z7646 u21 21) u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u48 (R u32 Z3280 32) 48),Z4442⟩,⟨⟨Z1311,(R Z7318 u82 82),Z1311,Z1311⟩,⟨(R u111 Z2335 111),(R Z7845 u119 119),(R u111 Z2335 111),(R u111 Z2335 111)⟩,Z3644,Z4706⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R (R (R Z6971 u21 21) u85 85) u89 89),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1549 96),(R (R Z7490 u82 82) u89 89),(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2776,Z3986⟩,⟨⟨Z660,Z7138,Z660,Z660⟩,⟨(R u68 Z1860 68),(R (R Z7571 u21 21) u85 85),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z3087,Z4246⟩,⟨⟨(R Z1037 u82 82),(R Z7248 u74 74),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z2146,(R (R Z7666 u21 21) u85 85),Z2146,Z2146⟩,Z3427,Z4502⟩,⟨⟨Z1371,(R (R Z7340 u21 21) u85 85),Z1371,Z1371⟩,(R u48 Z2364 48),Z3703,Z5163⟩⟩,⟨⟨⟨(R u68 Z380 68),(R Z7040 u74 74),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u32 Z1581 32),(R (R (R (R Z7508 u21 21) u82 82) u85 85) u119 119),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2862,Z4062⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R Z7182 u74 74),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1930,Z7594,Z1930,Z1930⟩,Z3147,Z4310⟩,⟨⟨(R (R Z1196 u85 85) u119 119),(R Z7270 u74 74),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R Z2212 u47 47),(R Z7690 u89 89),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3462,Z4562⟩,⟨⟨(R Z1412 u89 89),Z7370,(R Z1412 u89 89),(R Z1412 u89 89)⟩,(R u113 Z2513 113),Z3765,(R Z6115 u82 82)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21813 ok21813)
