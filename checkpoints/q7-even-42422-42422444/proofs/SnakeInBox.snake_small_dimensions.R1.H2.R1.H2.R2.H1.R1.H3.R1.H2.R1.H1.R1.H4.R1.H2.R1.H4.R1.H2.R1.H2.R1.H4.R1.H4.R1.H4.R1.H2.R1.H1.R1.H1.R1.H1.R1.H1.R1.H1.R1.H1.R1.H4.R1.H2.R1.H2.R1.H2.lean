import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s17045 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 1318932) (lf 286731) (lf 286731)) (lf 11585104751533025091610) (lf 1056857) (lf 3482023)) (node (node (lf 927837191354318991) (lf 675614712372822024) (lf 927837191354318991) (lf 927837191354318991)) (lf 179225630408775) (lf 68727597867093) (lf 7822176171160722800656)) (node (node (lf 981886983818403978) (lf 78073110364174) (lf 981886983818403978) (lf 981886983818403978)) (lf 16174948559) (lf 2105593) (lf 8043735265026314502172)) (node (node (lf 26941055082509) (lf 130852219371546) (lf 26941055082509) (lf 26941055082509)) (lf 14564368537) (lf 3326247) (lf 8043681238323460374586))) (node (node (node (lf 110512261177481) (lf 945844442769276954) (lf 110512261177481) (lf 110512261177481)) (lf 12685107373) (lf 9445732885817342951584) (lf 3219847)) (node (node (lf 29139004497941) (lf 639588114242846732) (lf 29139004497941) (lf 29139004497941)) (lf 119310502125705) (lf 17114783959) (lf 7822176175558769311768)) (node (node (lf 52228882915351) (lf 135249460641806) (lf 52228882915351) (lf 52228882915351)) (lf 14631485651) (lf 3547567) (lf 9371729702649489375262)) (node (node (lf 8781505959783715618958) (lf 1126008766681628708) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 16846119123) (lf 3547567) (lf 9372062992111659581512))) (node (node (node (lf 15944059559947) (lf 14093533217) (lf 15944059559947) (lf 15944059559947)) (lf 17114325179) (lf 16980517069) (lf 810734797835231262)) (node (node (lf 14429708439) (lf 675616917704327180) (lf 14429708439) (lf 14429708439)) (lf 1495245659191222284) (lf 140204713140443) (lf 7526983236581629083676)) (node (node (lf 270367) (lf 13288128532) (lf 270367) (lf 270367)) (lf 52232641470535) (lf 3277077) (lf 8855419026968287068190)) (node (node (lf 16174686353) (lf 14093713490) (lf 16174686353) (lf 16174686353)) (lf 14832853197) (lf 3457359) (lf 88519813005320))) (node (node (node (lf 7527046280383705464964) (lf 141300532576326) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 2105535) (lf 69826438094895) (lf 1144027563506122787)) (node (node (lf 32437673615371) (lf 135249326424076) (lf 32437673615371) (lf 32437673615371)) (lf 13893165199) (lf 2089087) (lf 7379481341585722294300)) (node (node (lf 161630893957154) (lf 10067181590) (lf 161630893957154) (lf 161630893957154)) (lf 9076798002144061472918) (lf 3440925) (lf 9371900844932887904296)) (node (lf 1107989974287171734) (lf 8523603999) (lf 3162467) (lf 76973598842892)))) (node (node (node (node (lf 9463472261) (lf 130852689133588) (lf 9463472261) (lf 9463472261)) (lf 16845856923) (lf 1827033) (lf 3277173)) (node (node (lf 44531361898509) (lf 84671522357256) (lf 44531361898509) (lf 44531361898509)) (lf 117661570236615) (lf 1675407239156768852) (lf 7822320286348798918672)) (node (node (lf 51129237069845) (lf 693632410356760590) (lf 51129237069845) (lf 51129237069845)) (lf 16174948553) (lf 3195139) (lf 9298140883638609985564)) (node (node (lf 11879686285) (lf 11140382756) (lf 11879686285) (lf 11879686285)) (lf 67626072694811) (lf 3440941) (lf 9150566947541339553850))) (node (node (node (lf 900812294652559497) (lf 1318948) (lf 900812294652559497) (lf 900812294652559497)) (lf 12685058205) (lf 66528037642281) (lf 3416479)) (node (node (lf 1243022086335823893) (lf 639588120685297676) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 118761216090248) (lf 140754200232120) (lf 7379508360984463310872)) (node (node (lf 34636696838159) (lf 1071934784425279502) (lf 34636696838159) (lf 34636696838159)) (lf 7852433491) (lf 3178765) (lf 7600896314765679738910)) (node (node (lf 3288703017) (lf 115459861659686) (lf 3288703017) (lf 3288703017)) (lf 9224371956933029675162) (lf 3293509) (lf 9372026966613175435342))) (node (node (node (lf 24740957921293) (lf 2105448) (lf 24740957921293) (lf 24740957921293)) (lf 12819226783) (lf 2072749) (lf 1144001175226703902)) (node (node (lf 84628054252200188107210772) (lf 84671790792716) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1695823) (lf 139654890217658) (lf 8855148809891132719132)) (node (node (lf 1319071) (lf 950292) (lf 1319071) (lf 1319071)) (lf 65426780905495) (lf 3227927) (lf 9372026940224896368670)) (node (node (lf 31339638464533) (lf 137453047332946) (lf 31339638464533) (lf 31339638464533)) (lf 16980353237) (lf 3293523) (lf 1157516372826439688))) (node (node (node (lf 17043571204107) (lf 115459526295634) (lf 17043571204107) (lf 17043571204107)) (lf 2105533) (lf 132507191861423) (lf 5829855753602429288464)) (node (node (lf 10404224882845128286218) (lf 891789699818504204) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 131406606491847) (lf 140204578824415) (lf 7527109337371195686940)) (node (node (lf 1384489) (lf 137449020801046) (lf 1384489) (lf 1384489)) (lf 5973401625) (lf 3408159) (lf 7600959373956556062766)) (node (lf 8120639513) (lf 14967070879) (lf 3309923) (lf 725164211931660302)))) (node (node (node (node (lf 40133852274697) (lf 10805755926) (lf 40133852274697) (lf 40133852274697)) (lf 4094124061) (lf 1810649) (lf 3211639)) (node (node (lf 82209907429036952849072136) (lf 108860778528776) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1646665) (lf 69827109511255) (lf 7379400274593406222360)) (node (node (lf 85837127663781805736280076) (lf 1071934784022020110) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1522266157846528083) (lf 3285391) (lf 7379454321087469649950)) (node (node (lf 61026049777679) (lf 13288128548) (lf 61026049777679) (lf 61026049777679)) (lf 121510733439131) (lf 3359023) (lf 7896134315027861192776))) (node (node (node (lf 1812062219) (lf 130852689133604) (lf 1812062219) (lf 1812062219)) (lf 4228341807) (lf 1621361844068098088) (lf 3539325)) (node (node (lf 1237015) (lf 891789696731086860) (lf 1237015) (lf 1237015)) (lf 14631420108) (lf 69827377979451) (lf 7822320290746845429784)) (node (node (lf 86441664369572614550765582) (lf 891795194289242132) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 6241820693) (lf 3408145) (lf 8855274911780210950174)) (node (node (lf 7583703057) (lf 135251071254566) (lf 7583703057) (lf 7583703057)) (lf 6241869853) (lf 3260743) (lf 9372062998708729348180))) (node (node (node (lf 9887652997286160605194) (lf 2105460) (lf 9887652997286160605194) (lf 9887652997286160605194)) (lf 516153) (lf 69826572574827) (lf 927837185984806947)) (node (node (lf 972878685320454294) (lf 91268860657676) (lf 972878685320454294) (lf 972878685320454294)) (lf 12322848423588720590862) (lf 139654822838458) (lf 6862945485923151052828)) (node (node (lf 303139) (lf 84672461881366) (lf 303139) (lf 303139)) (lf 135804116164807) (lf 3424537) (lf 7379535391378320605224)) (node (node (lf 1515671) (lf 16778215528) (lf 1515671) (lf 1515671)) (lf 6376087639) (lf 3318163) (lf 1157533965012746248))) (node (node (node (lf 43433863553039) (lf 141303753916520) (lf 43433863553039) (lf 43433863553039)) (lf 2105521) (lf 131957436039342) (lf 7379400270195359711248)) (node (node (lf 102814874558603) (lf 9076743917160580661260) (lf 102814874558603) (lf 102814874558603)) (lf 5436465225) (lf 9445881518900173848766) (lf 8855274910680699322396)) (node (node (lf 57727112224777) (lf 10335059994) (lf 57727112224777) (lf 57727112224777)) (lf 5973286937) (lf 3260709) (lf 9150539919346505515054)) (node (lf 2039993) (lf 17114587343) (lf 3260777) (lf 17248141326)))) (node (node (node (node (lf 84122371432581) (lf 10335035418) (lf 84122371432581) (lf 84122371432581)) (lf 8389107765) (lf 2105561) (lf 3309943)) (node (node (lf 114908697059465) (lf 9127755784) (lf 114908697059465) (lf 114908697059465)) (lf 4899528713) (lf 205617131085910) (lf 6862900447727854010392)) (node (node (lf 990895282853224588) (lf 115458251046926) (lf 990895282853224588) (lf 990895282853224588)) (lf 120410953392339) (lf 3350935) (lf 8043555122140730982430)) (node (node (lf 855780697969049742) (lf 950308) (lf 855780697969049742) (lf 855780697969049742)) (lf 138003676356819) (lf 3440961) (lf 8855392028460266979400))) (node (node (node (lf 10403045515) (lf 17248337958) (lf 10403045515) (lf 10403045515)) (lf 8523341871) (lf 199019792810091) (lf 3539327)) (node (node (lf 152837887819799) (lf 7305586270103599759372) (lf 152837887819799) (lf 152837887819799)) (lf 14631420042) (lf 69827243630683) (lf 6346391615862070296604)) (node (node (lf 8191210140627843104918) (lf 294932) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 14497259730) (lf 3522833) (lf 8043681222930297585694)) (node (node (lf 16174686383) (lf 130855172161606) (lf 16174686383) (lf 16174686383)) (lf 8389369933) (lf 3457357) (lf 9372081028500401651824))) (node (node (node (lf 112710479093893) (lf 16778535034) (lf 112710479093893) (lf 112710479093893)) (lf 96718788214909369626001440) (lf 69826572574767) (lf 1116994970222805027)) (node (node (lf 17044376608779) (lf 115458116829196) (lf 17044376608779) (lf 17044376608779)) (lf 14027448463) (lf 14020102025499227422780) (lf 6862963500321660567580)) (node (node (lf 1315079681179164706) (lf 747680008495218710) (lf 1315079681179164706) (lf 1315079681179164706)) (lf 9076798002144061571270) (lf 3244315) (lf 9150485872852442087464)) (node (node (lf 2023615) (lf 16509747316) (lf 2023615) (lf 2023615)) (lf 6376054863) (lf 3473761) (lf 725164211797442572))) (node (node (node (lf 113811198713999) (lf 76974940848136) (lf 113811198713999) (lf 113811198713999)) (lf 21743960136) (lf 13577380161131920359472) (lf 7526983229984559317008)) (node (node (lf 120409073868939) (lf 78067741655054) (lf 120409073868939) (lf 120409073868939)) (lf 5436416017) (lf 1056889) (lf 7527172387765978988572)) (node (node (lf 101166882300070) (lf 91269800181786) (lf 101166882300070) (lf 101166882300070)) (lf 16711885015) (lf 3211559) (lf 8043618184630142189620)) (node (lf 16711622825) (lf 778329) (lf 3457387) (lf 141297579147284))))) (node (node (node (node (node (lf 17314365450) (lf 2105364) (lf 17314365450) (lf 17314365450)) (lf 12685107355) (lf 1056849) (lf 3506545)) (node (node (lf 927837191354310794) (lf 9126969352) (lf 927837191354310794) (lf 927837191354310794)) (lf 179226167279687) (lf 68727597867061) (lf 7822203192758487072784)) (node (node (lf 981886983952621706) (lf 1107963581577723918) (lf 981886983952621706) (lf 981886983952621706)) (lf 14027448465) (lf 2105585) (lf 8043744272225569259548)) (node (node (lf 1351112876781576228) (lf 10335715354) (lf 1351112876781576228) (lf 1351112876781576228)) (lf 16711885001) (lf 3424553) (lf 8043699252721969889338))) (node (node (node (lf 756688309946753156) (lf 88521021653018) (lf 756688309946753156) (lf 756688309946753156)) (lf 12685107357) (lf 876579) (lf 3244411)) (node (node (lf 46731190542357) (lf 639588115316588556) (lf 46731190542357) (lf 46731190542357)) (lf 118761216090310) (lf 139654621749462) (lf 7379472332187444281368)) (node (node (lf 34636696870927) (lf 137448483930126) (lf 34636696870927) (lf 34636696870927)) (lf 1744981) (lf 3178761) (lf 7379508364282998194206)) (node (node (lf 1071961176664227982) (lf 115456506216484) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 14698569883) (lf 3178821) (lf 9372062994310682837068))) (node (node (node (lf 42332338626571) (lf 14094180434) (lf 42332338626571) (lf 42332338626571)) (lf 1564847) (lf 16980517037) (lf 927828389891694622)) (node (node (lf 117658348617879) (lf 9076473701182937939980) (lf 117658348617879) (lf 117658348617879)) (lf 1712333) (lf 139105067032763) (lf 7600770212876601507868)) (node (node (lf 270365) (lf 14093533204) (lf 270365) (lf 270365)) (lf 65426781003847) (lf 3326229) (lf 9150566932148176764958)) (node (node (lf 1532085) (lf 130855977467986) (lf 1532085) (lf 1532085)) (lf 16980353243) (lf 3162451) (lf 725164211529007112))) (node (node (node (lf 7527046286980976582794) (lf 1157555959406379078) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 1548473) (lf 13503584176538449985582) (lf 1144046255204073507)) (node (node (lf 50029859659787) (lf 137448349712396) (lf 50029859659787) (lf 50029859659787)) (lf 16040845519) (lf 69827243729007) (lf 8043564128240474112028)) (node (node (lf 161631296610338) (lf 130851950936086) (lf 161631296610338) (lf 161631296610338)) (lf 9076798001593970114710) (lf 3473693) (lf 9372026945722454507560)) (node (lf 8120639541) (lf 14967070935) (lf 3195235) (lf 141296640360460)))) (node (node (node (node (lf 9396355205) (lf 17247928340) (lf 9396355205) (lf 9396355205)) (lf 1126004373065261210) (lf 1827025) (lf 3309941)) (node (node (lf 44531361882121) (lf 9127100424) (lf 44531361882121) (lf 44531361882121)) (lf 13826064583) (lf 1675405039931916340) (lf 9372026932528314974224)) (node (node (lf 33537051025421) (lf 6125012664882062114830) (lf 33537051025421) (lf 33537051025421)) (lf 14027399313) (lf 3219847) (lf 9371927859933582409756)) (node (node (lf 12684992653) (lf 891803990382395428) (lf 12684992653) (lf 12684992653)) (lf 12765696389844770185298) (lf 3457325) (lf 9298140900131284402234))) (node (node (node (lf 1138699) (lf 2105380) (lf 1138699) (lf 1138699)) (lf 16980091061) (lf 62129453998121) (lf 3441021)) (node (node (lf 1243039678521868309) (lf 675616911396077580) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 14698537165) (lf 2056315) (lf 7379535382582227583000)) (node (node (lf 52228882882575) (lf 1107963581578510350) (lf 52228882882575) (lf 52228882882575)) (lf 5704933397) (lf 3244301) (lf 7822257243650597011486)) (node (node (lf 3288702993) (lf 11140923430) (lf 3288702993) (lf 3288702993)) (lf 6241869909) (lf 3342661) (lf 9372062995410194464846))) (node (node (node (lf 42333143965709) (lf 15973228654) (lf 42333143965709) (lf 42333143965709)) (lf 17114325167) (lf 16980222125) (lf 1116985074618007587)) (node (node (lf 84628054252200188107210760) (lf 693631316213841932) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 52232104501263) (lf 1144052860663316666) (lf 9150296715071022415900)) (node (node (lf 1319069) (lf 16509747220) (lf 1319069) (lf 1319069)) (lf 119311441748167) (lf 3277079) (lf 7379481348182792060968)) (node (node (lf 64324987297813) (lf 15972810856) (lf 64324987297813) (lf 64324987297813)) (lf 14832803997) (lf 3342675) (lf 9127075848))) (node (node (node (lf 25839664226315) (lf 141301337882706) (lf 25839664226315) (lf 25839664226315)) (lf 1515681) (lf 140203773255855) (lf 7379382255796850196496)) (node (node (lf 10404368998033204142090) (lf 9076689873965052117004) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 122609439662223) (lf 9445881521099734106334) (lf 7600896313666168111132)) (node (node (lf 22542605918217) (lf 945838392099880982) (lf 22542605918217) (lf 22542605918217)) (lf 5973385289) (lf 3490079) (lf 8855337970971087274030)) (node (lf 1515701) (lf 14967038159) (lf 3342691) (lf 88520215789582)))) (node (node (node (node (lf 40134926082057) (lf 1125988427595989014) (lf 40134926082057) (lf 40134926082057)) (lf 8389107771) (lf 2105565) (lf 3228023)) (node (node (lf 82209907429036952849055752) (lf 115457848393736) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 5436416071) (lf 1684415537923154006) (lf 8043483061248158040088)) (node (node (lf 85837127663781805736230924) (lf 78073110495246) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 185823237144659) (lf 3293443) (lf 8043537107742221467678)) (node (node (lf 11142328850567662002214) (lf 14093533220) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 16846135515) (lf 3359035) (lf 8855365006862502707272))) (node (node (node (lf 9597722763) (lf 11140382753) (lf 9597722763) (lf 9597722763)) (lf 4228341791) (lf 1621357445551554600) (lf 3359103)) (node (node (lf 47830836387863) (lf 945832893064839180) (lf 47830836387863) (lf 47830836387863)) (lf 119860593524874) (lf 68727732002907) (lf 9371846792941266337816)) (node (node (lf 87421577519247) (lf 945838390622994452) (lf 87421577519247) (lf 87421577519247)) (lf 7852433429) (lf 3440913) (lf 9150422816960100646942)) (node (node (lf 11879702701) (lf 137450094542886) (lf 11879702701) (lf 11879702701)) (lf 6241820749) (lf 3293511) (lf 9372026971011221946454))) (node (node (node (lf 9887797112474236461066) (lf 16510099574) (lf 9887797112474236461066) (lf 9887797112474236461066)) (lf 516145) (lf 62129856929871) (lf 1080959575597105187)) (node (node (lf 7969822190145161576584) (lf 7748380185467472363532) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 100949364644900102929432590) (lf 2072701) (lf 7379454319987958022172)) (node (node (lf 319523) (lf 10066624534) (lf 319523) (lf 319523)) (lf 118211661586583) (lf 3490073) (lf 8043618178033072422952)) (node (node (lf 2023609) (lf 15972860014) (lf 2023609) (lf 2023609)) (lf 6376087631) (lf 3375457) (lf 141296371826696))) (node (node (node (lf 43433863667727) (lf 141304022384744) (lf 43433863667727) (lf 43433863667727)) (lf 2105505) (lf 139654017433774) (lf 8043483056850111528976)) (node (node (lf 120409073885339) (lf 1071933684913651724) (lf 120409073885339) (lf 120409073885339)) (lf 5436465169) (lf 2105473) (lf 9150422815860589019164)) (node (node (lf 89462576903014139050622984) (lf 891797393312612378) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 8120901657) (lf 3309861) (lf 9150666020136072118318)) (node (lf 12416622761) (lf 14966972575) (lf 3309929) (lf 945844441963970574)))) (node (node (node (node (lf 92918464454789) (lf 10805788698) (lf 92918464454789) (lf 92918464454789)) (lf 4094009373) (lf 1777825) (lf 3342711)) (node (node (lf 7674638256168252850316) (lf 135249057988616) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 57729259986953) (lf 140204444672215) (lf 7379409281792660979736)) (node (node (lf 1302559) (lf 9530310670) (lf 1302559) (lf 1302559)) (lf 119861130461395) (lf 3416479) (lf 6862972508620426952734)) (node (node (lf 1071961176731410598) (lf 16509747236) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 122610245066907) (lf 3473729) (lf 9150539933640156676168))) (node (node (node (lf 1171595) (lf 141298385092646) (lf 1171595) (lf 1171595)) (lf 8523341855) (lf 2072817) (lf 1080943082922598416)) (node (node (lf 152837887868951) (lf 7748308127873434304524) (lf 152837887868951) (lf 152837887868951)) (lf 1679437) (lf 69827243630651) (lf 6420178592157042720796)) (node (node (lf 8191210140627843104910) (lf 115454224138260) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 14765695186) (lf 3178773) (lf 8043699237328807100446)) (node (node (lf 11879686313) (lf 13288505414) (lf 11879686313) (lf 11879686313)) (lf 6241755165) (lf 3490125) (lf 88520082333708))) (node (node (node (lf 112711552835717) (lf 17249026170) (lf 112711552835717) (lf 112711552835717)) (lf 1564861) (lf 62129856700463) (lf 1144024264971190307)) (node (node (lf 32437673631771) (lf 9396092940) (lf 32437673631771) (lf 32437673631771)) (lf 131405666967751) (lf 14020102025498824769596) (lf 8043555121041219354652)) (node (node (lf 1315079681447600162) (lf 747680009300525078) (lf 1315079681447600162) (lf 1315079681447600162)) (lf 8191327264458147414166) (lf 3277083) (lf 9298059825442386935848)) (node (node (lf 1368215) (lf 16778215540) (lf 1368215) (lf 1368215)) (lf 8523604055) (lf 3490145) (lf 1157509776025010188))) (node (node (node (lf 783713206245908618) (lf 7748263089678137262088) (lf 783713206245908618) (lf 783713206245908618)) (lf 21743960140) (lf 16175194321) (lf 8043492064049366286352)) (node (node (lf 837756402579759242) (lf 9529622542) (lf 837756402579759242) (lf 837756402579759242)) (lf 7583965201) (lf 1056881) (lf 8043681221830785957916)) (node (node (lf 828759099802173576) (lf 108861986488346) (lf 828759099802173576) (lf 828759099802173576)) (lf 14564384921) (lf 3227943) (lf 9371864822732938641460)) (node (lf 1531963) (lf 778321) (lf 3244399) (lf 10804822036))))) (node (node (node (node (node (lf 1138821) (lf 108862456250388) (lf 1138821) (lf 1138821)) (lf 16845873339) (lf 106390194915959185433296928) (lf 3539313)) (node (node (lf 1187857) (lf 1107960283042840584) (lf 1187857) (lf 1187857)) (lf 179226167328839) (lf 66528305913909) (lf 8043618164838932889616)) (node (node (lf 15944730714125) (lf 1125977980355641358) (lf 15944730714125) (lf 15944730714125)) (lf 14027432137) (lf 3162371) (lf 8855419025868775440412)) (node (node (lf 1351112876781576204) (lf 135250265948186) (lf 1351112876781576204) (lf 1351112876781576204)) (lf 1794139) (lf 3375405) (lf 8043735281518988918842))) (node (node (node (lf 900803498022609028) (lf 1157562553523453978) (lf 900803498022609028) (lf 900803498022609028)) (lf 16980091067) (lf 23757406242) (lf 3375485)) (node (node (lf 46732801155093) (lf 6124958620587021942796) (lf 46732801155093) (lf 46732801155093)) (lf 972891882211819656) (lf 66528440393833) (lf 7822203197156533583896)) (node (node (lf 52228882915343) (lf 945833994858676238) (lf 52228882915343) (lf 52228882915343)) (lf 5973385299) (lf 3211529) (lf 7379535385880762466334)) (node (node (lf 3288719405) (lf 130849266532388) (lf 3288719405) (lf 3288719405)) (lf 138003407855771) (lf 3195205) (lf 9372081008709192351820))) (node (node (node (lf 42333143932939) (lf 17248698450) (lf 42333143932939) (lf 42333143932939)) (lf 1564831) (lf 16174915757) (lf 1080950779503992862)) (node (node (lf 1253401) (lf 693631310845132812) (lf 1253401) (lf 1253401)) (lf 1810637) (lf 140204578660539) (lf 7895918118056491204636)) (node (node (lf 270361) (lf 851988) (lf 270361) (lf 270361)) (lf 47834326425623) (lf 3162391) (lf 9298140884738121613342)) (node (node (lf 1523892) (lf 14093811794) (lf 1523892) (lf 1523892)) (lf 14832853149) (lf 3195219) (lf 88519813136392))) (node (node (node (lf 7527046286980976582788) (lf 1157560357452955718) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 1548465) (lf 140203907735759) (lf 1144050653250650147)) (node (node (lf 50031738740763) (lf 7748524300655548481548) (lf 50031738740763) (lf 50031738740763)) (lf 14966972559) (lf 115457138711704186634616894) (lf 6862999529118679597084)) (node (node (lf 11745435815) (lf 10067279894) (lf 11745435815) (lf 11745435815)) (lf 5973401685) (lf 3490077) (lf 8043618180232095678508)) (node (lf 3825541145) (lf 14967070927) (lf 3228003) (lf 88520215658510)))) (node (node (node (node (lf 1122313) (lf 88520752660502) (lf 1122313) (lf 1122313)) (lf 1548349) (lf 2105567) (lf 3342709)) (node (node (lf 82208726765350394861289480) (lf 74773770305544) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 14362935495) (lf 1675407238955171892) (lf 5829873772398985314328)) (node (node (lf 51129237069837) (lf 84671925010446) (lf 51129237069837) (lf 51129237069837)) (lf 16174948497) (lf 3227907) (lf 9372026939125384740892)) (node (node (lf 103365905588364) (lf 1071947978161569828) (lf 103365905588364) (lf 103365905588364)) (lf 12765696389844770185242) (lf 3506477) (lf 9371927876426256826426))) (node (node (node (lf 1006739467) (lf 10805379108) (lf 1006739467) (lf 1006739467)) (lf 12684992669) (lf 66527500509225) (lf 3473789)) (node (node (lf 1243039680132481045) (lf 693631310173995020) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 13893214347) (lf 69827377979499) (lf 8043618169236979400728)) (node (node (lf 86441664234464075638292494) (lf 1125977980356427790) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 64327135158293) (lf 3244303) (lf 7896044219945569435678)) (node (node (lf 7583703085) (lf 130853024677926) (lf 7583703085) (lf 7583703085)) (lf 6241869901) (lf 3162439) (lf 9150666041026793046100))) (node (node (node (lf 42334217707533) (lf 17248927854) (lf 42334217707533) (lf 42334217707533)) (lf 17114325151) (lf 138554572898476) (lf 1144006672784883747)) (node (node (lf 84628054252200188107194376) (lf 9395535884) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 61028197523471) (lf 1144052860663316666) (lf 9297870667660967264284)) (node (node (lf 1319065) (lf 16778215444) (lf 1319065) (lf 1319065)) (lf 119311441748119) (lf 3326231) (lf 7822203205952626606120)) (node (node (lf 12617973941) (lf 950376) (lf 12617973941) (lf 12617973941)) (lf 14832738461) (lf 3359067) (lf 10805641224))) (node (node (node (lf 25840603766799) (lf 1157555960211685458) (lf 25840603766799) (lf 25840603766799)) (lf 2105529) (lf 139654084813006) (lf 5829873768000938803216)) (node (node (lf 10404369013426366930954) (lf 945832894541742092) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 8781650092566125265038) (lf 9445881521099733975230) (lf 7822257242551085383708)) (node (node (lf 57727112241189) (lf 1107967979624923158) (lf 57727112241189) (lf 57727112241189)) (lf 8120901717) (lf 3178789) (lf 9371846805035894243374)) (node (lf 1515689) (lf 17114587351) (lf 3178857) (lf 9529729038)))) (node (node (node (node (lf 1188989886728896521) (lf 88521021095962) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 4094074925) (lf 1810593) (lf 3252619)) (node (node (lf 79724190736521) (lf 9127657480) (lf 79724190736521) (lf 79724190736521)) (lf 5973286983) (lf 205617131094135) (lf 9297861658262689251352)) (node (node (lf 121506572230797) (lf 91268994875406) (lf 121506572230797) (lf 121506572230797)) (lf 185823505580115) (lf 3318163) (lf 6862963501421172195358)) (node (node (lf 97318524477583) (lf 852004) (lf 97318524477583) (lf 97318524477583)) (lf 14832853147) (lf 3350935) (lf 9371873840927309676616))) (node (node (node (lf 10403029131) (lf 11141390374) (lf 10403029131) (lf 10403029131)) (lf 8523341883) (lf 1621361843598065704) (lf 3383707)) (node (node (lf 152834129723415) (lf 76973598736396) (lf 152834129723415) (lf 152834129723415)) (lf 13826097290) (lf 68727732002875) (lf 9372026936926361485336)) (node (node (lf 122606218076303) (lf 1107967979624251412) (lf 122606218076303) (lf 122606218076303)) (lf 120960776315090) (lf 3457297) (lf 9297996769550045495326)) (node (node (lf 11879702697) (lf 115462009143366) (lf 11879702697) (lf 11879702697)) (lf 8389369941) (lf 3342663) (lf 9372026973210245202010))) (node (node (node (lf 86321394720901) (lf 17248993398) (lf 86321394720901) (lf 86321394720901)) (lf 499769) (lf 62129856929839) (lf 1116988373152940067)) (node (node (lf 972878685320454280) (lf 747674511742386188) (lf 972878685320454280) (lf 972878685320454280)) (lf 14027448519) (lf 68727732084829) (lf 7822176177757792567324)) (node (node (lf 29140078370853) (lf 891795194289356822) (lf 29140078370853) (lf 29140078370853)) (lf 122609976533143) (lf 3522841) (lf 7822320299542938452008)) (node (node (lf 1564839) (lf 135255903092846) (lf 1564839) (lf 1564839)) (lf 8523604059) (lf 3408225) (lf 1071945231127920648))) (node (node (node (lf 9961593105864873598986) (lf 141303217029230) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 9445588753034933305504) (lf 1974385) (lf 6346391609265000529936)) (node (node (lf 102815008776331) (lf 1107962482066882572) (lf 102815008776331) (lf 102815008776331)) (lf 7583965261) (lf 1056895) (lf 9297996768450533867548)) (node (node (lf 97318121824393) (lf 84669374955546) (lf 97318121824393) (lf 97318121824393)) (lf 14564384981) (lf 3326245) (lf 9298276001523035996206)) (node (lf 12416622745) (lf 17114587295) (lf 3342697) (lf 88520216444942)))) (node (node (node (node (lf 110510650499205) (lf 10335821850) (lf 110510650499205) (lf 110510650499205)) (lf 8389107757) (lf 2105553) (lf 3449251)) (node (node (lf 7674638256168252850312) (lf 137448081276936) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7047028745) (lf 17114800375) (lf 8043492068447412797464)) (node (node (lf 17044242358287) (lf 130851414065166) (lf 17044242358287) (lf 17044242358287)) (lf 14363033811) (lf 3482023) (lf 7822203200455068467230)) (node (node (lf 1071953480082833550) (lf 16778215460) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 16846151899) (lf 3506497) (lf 9372026963314640552008))) (node (node (node (lf 1269899) (lf 13288874054) (lf 1269899) (lf 1269899)) (lf 1564859) (lf 1974477) (lf 711652306357305368)) (node (node (lf 10671562903) (lf 675616916899020812) (lf 10671562903) (lf 10671562903)) (lf 5436448781) (lf 69827243499579) (lf 6862900449926877265948)) (node (node (lf 8191210140627843072142) (lf 7784923156) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 14765719765) (lf 3195157) (lf 8043708244528061857822)) (node (node (lf 11879653521) (lf 135253218738246) (lf 11879653521) (lf 11879653521)) (lf 8389369885) (lf 3539277) (lf 88521021857818))) (node (node (node (lf 6346382602072256233604) (lf 945864784204152902) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 1564849) (lf 69826438324303) (lf 1080977167783411747)) (node (node (lf 50029859676187) (lf 130851279847436) (lf 50029859676187) (lf 50029859676187)) (lf 14966972615) (lf 16980598973) (lf 9297933718055750565916)) (node (node (lf 1368103) (lf 108861718052886) (lf 1368103) (lf 1368103)) (lf 9076798002144061571222) (lf 3375389) (lf 9371846801737359360040)) (node (node (lf 2023591) (lf 137455463252086) (lf 2023591) (lf 2023591)) (lf 6376054815) (lf 3514795) (lf 9395511308))) (node (node (node (lf 927828394321764490) (lf 630578722407284744) (lf 927828394321764490) (lf 927828394321764490)) (lf 1630279) (lf 16175194289) (lf 6420223621556246741008)) (node (node (lf 981871590655615114) (lf 945833992576466958) (lf 981871590655615114) (lf 981871590655615114)) (lf 14027448525) (lf 2105599) (lf 8043699236229295472668)) (node (node (lf 101166882300040) (lf 115459056353306) (lf 101166882300040) (lf 101166882300040)) (lf 14564368585) (lf 3260711) (lf 8855392017465150701620)) (node (lf 67624059232283) (lf 761945) (lf 3285391) (lf 91270269943828))))) (node (node (node (node (node (lf 1130628) (lf 10805379092) (lf 1130628) (lf 1130628)) (lf 16845889723) (lf 1827037) (lf 3178869)) (node (node (lf 9346855575561) (lf 82472499068936) (lf 9346855575561) (lf 9346855575561)) (lf 118211393167559) (lf 68727329169461) (lf 7527172381168909221904)) (node (node (lf 33537051025429) (lf 82472901722126) (lf 33537051025429) (lf 33537051025429)) (lf 14027432081) (lf 3187075) (lf 9150566931048665137180)) (node (node (lf 11068316686594672459788) (lf 137449289236506) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 52232909905947) (lf 3391789) (lf 8855419042361449857082))) (node (node (node (lf 900812294115631236) (lf 141298384551972) (lf 900812294115631236) (lf 900812294115631236)) (lf 12685058221) (lf 66528037642313) (lf 3391869)) (node (node (lf 46732801187861) (lf 78074720927756) (lf 46732801187861) (lf 46732801187861)) (lf 972891882211819656) (lf 1153058410315055288) (lf 9371729699350954491928)) (node (node (lf 52231030431771) (lf 1125977980356329486) (lf 52231030431771) (lf 52231030431771)) (lf 6241820755) (lf 3326217) (lf 7527109338470707314718)) (node (node (lf 3288719377) (lf 108862791794726) (lf 3288719377) (lf 3288719377)) (lf 16846119067) (lf 3260741) (lf 9150666037728258162766))) (node (node (node (lf 42334217674763) (lf 1319016) (lf 42334217674763) (lf 42334217674763)) (lf 2089151) (lf 2072781) (lf 1116979577059827742)) (node (node (lf 13745439023113) (lf 6125012663782550487052) (lf 13745439023113) (lf 13745439023113)) (lf 1679501) (lf 139654890217690) (lf 8043492070646436053020)) (node (node (lf 270353) (lf 15972810772) (lf 270353) (lf 270353)) (lf 65426781003799) (lf 3211543) (lf 9371927861033094037534)) (node (node (lf 1482805) (lf 135254024044626) (lf 1482805) (lf 1482805)) (lf 14832804045) (lf 3277139) (lf 141296371269640))) (node (node (node (lf 1171471) (lf 1157562556476244038) (lf 1171471) (lf 1171471)) (lf 1548449) (lf 140203907735727) (lf 5756068777307456864272)) (node (node (lf 50031738707979) (lf 891789699013197836) (lf 50031738707979) (lf 50031738707979)) (lf 16040714383) (lf 115457138711704186097745982) (lf 7379535384781250838556)) (node (node (lf 11678318759) (lf 135249997512726) (lf 11678318759) (lf 11678318759)) (lf 8120901719) (lf 3359007) (lf 7379508373079091216430)) (node (lf 8120639529) (lf 17114587355) (lf 3260771) (lf 725162012908371982)))) (node (node (node (node (lf 22541666230281) (lf 10066599958) (lf 22541666230281) (lf 22541666230281)) (lf 4094124077) (lf 1826977) (lf 3162487)) (node (node (lf 82209907429036952849072140) (lf 91268592222216) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 14362984647) (lf 2023543) (lf 6862891440528599253016)) (node (node (lf 85837127663781805736280084) (lf 9529753614) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1728595) (lf 3260675) (lf 6862945487022662680606)) (node (node (lf 1433647) (lf 1125991174495322148) (lf 1433647) (lf 1433647)) (lf 14832853203) (lf 3522861) (lf 9372026955618059157562))) (node (node (node (lf 1812045835) (lf 17247830052) (lf 1812045835) (lf 1812045835)) (lf 16980091037) (lf 1621361844068098120) (lf 3506557)) (node (node (lf 1243039680132513813) (lf 747674506507747340) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 14698520715) (lf 69827377979483) (lf 7527172385566955733016)) (node (node (lf 86441664369572614550798350) (lf 10066509844) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 7852466261) (lf 3375377) (lf 8043618172535514284062)) (node (node (lf 3288670225) (lf 11141021734) (lf 3288670225) (lf 3288670225)) (lf 8389369947) (lf 3211591) (lf 9372026969911710318676))) (node (node (node (lf 42334217805837) (lf 1319028) (lf 42334217805837) (lf 42334217805837)) (lf 516157) (lf 1957999) (lf 1116987273641295907)) (node (node (lf 119307280507017) (lf 76972793561100) (lf 119307280507017) (lf 119307280507017)) (lf 61029271330831) (lf 138555311210682) (lf 9371657643955939688476)) (node (node (lf 1319057) (lf 1108016358136594452) (lf 1319057) (lf 1319057)) (lf 122609976631495) (lf 3408153) (lf 7379508369780556333096)) (node (node (lf 1515687) (lf 16509747304) (lf 1515687) (lf 1515687)) (lf 16980353181) (lf 3391835) (lf 891801246032773128))) (node (node (node (lf 43432789811215) (lf 17247928424) (lf 43432789811215) (lf 43432789811215)) (lf 1450145) (lf 139654084812974) (lf 6862891436130552741904)) (node (node (lf 10404369013426501148682) (lf 945832895347048460) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 5436465229) (lf 9445881521099197104318) (lf 8043618171436002656284)) (node (node (lf 57727112241161) (lf 747682203089272858) (lf 57727112241161) (lf 57727112241161)) (lf 5973385241) (lf 3195173) (lf 9150512897748741242926)) (node (lf 1515673) (lf 14967038111) (lf 3211625) (lf 10805690382)))) (node (node (node (node (lf 1188989886728962057) (lf 747686059164614682) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 4094074909) (lf 1777873) (lf 3277175)) (node (node (lf 97316511015053) (lf 130851011411976) (lf 97316511015053) (lf 97316511015053)) (lf 7047028807) (lf 205616728432726) (lf 9371648634557661675544)) (node (node (lf 990895282853224602) (lf 108861181181966) (lf 990895282853224602) (lf 990895282853224602)) (lf 185823505596499) (lf 3326211) (lf 7527046288075924013086)) (node (node (lf 131403384938639) (lf 15972810788) (lf 131403384938639) (lf 131403384938639)) (lf 14967070931) (lf 3408193) (lf 7896161336625625464904))) (node (node (node (lf 1155211) (lf 11141128230) (lf 1155211) (lf 1155211)) (lf 4228243487) (lf 8255299691) (lf 3473791)) (node (node (lf 1252047977422454807) (lf 1107962482066096140) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 14631403658) (lf 68727731871803) (lf 6198817663272125448220)) (node (node (lf 7010483411371519295630) (lf 10334978068) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 120960776315090) (lf 3490065) (lf 9371783745845017919518)) (node (node (lf 11879702673) (lf 13288407110) (lf 11879702673) (lf 11879702673)) (lf 6241820701) (lf 3391821) (lf 9372063014101892137072))) (node (node (node (lf 112709673787525) (lf 16778215457) (lf 112709673787525) (lf 112709673787525)) (lf 499761) (lf 69826572574799) (lf 1144009971319816227)) (node (node (lf 1269787) (lf 108861046964236) (lf 1269787) (lf 1269787)) (lf 16040730831) (lf 114852675792889672658288700) (lf 8043537106642709839900)) (node (node (lf 1315075283132653602) (lf 91269531746326) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 135804116066455) (lf 3162395) (lf 8855337967672552390696)) (node (node (lf 1564823) (lf 137454926381166) (lf 1564823) (lf 1564823)) (lf 6376087583) (lf 3440993) (lf 141296639574028))) (node (node (node (lf 113810124972175) (lf 1157560360137310318) (lf 113810124972175) (lf 113810124972175)) (lf 21743894600) (lf 13577380161132323012656) (lf 6862900443329807499280)) (node (node (lf 120409073901723) (lf 1125976880844800012) (lf 120409073901723) (lf 120409073901723)) (lf 5436448785) (lf 1056893) (lf 9371783744745506291740)) (node (node (lf 828759099802173576) (lf 1071941381091786778) (lf 828759099802173576) (lf 828759099802173576)) (lf 14564384969) (lf 3162407) (lf 9372062977818008420398)) (node (lf 16711622837) (lf 778333) (lf 3391851) (lf 88521021014036)))) (node (node (node (node (lf 110511187435657) (lf 891801247240732698) (lf 110511187435657) (lf 110511187435657)) (lf 8389107741) (lf 1712289) (lf 3187075)) (node (node (lf 7674638256168252833928) (lf 945830695518486536) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 114912455614601) (lf 16712130775) (lf 6420223625954293252120)) (node (node (lf 34636696870935) (lf 9530408974) (lf 34636696870935) (lf 34636696870935)) (lf 14631469267) (lf 3514795) (lf 8043564129339985739806)) (node (node (lf 1071961176731410574) (lf 945864778902454308) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 14967070875) (lf 3522881) (lf 9298276015816687157320))) (node (node (node (lf 1155085) (lf 17248600134) (lf 1155085) (lf 1155085)) (lf 12819325103) (lf 1974445) (lf 1116976278524944408)) (node (node (lf 14429659287) (lf 8781325796003048243212) (lf 14429659287) (lf 14429659287)) (lf 6241755149) (lf 13946306040904549089338) (lf 7379409283991684235292)) (node (node (lf 1318945) (lf 11140382740) (lf 1318945) (lf 1318945)) (lf 1761367) (lf 3227925) (lf 8043744273325080887326)) (node (node (lf 16174686377) (lf 137452242026566) (lf 16174686377) (lf 16174686377)) (lf 14832853205) (lf 3359055) (lf 725157614459142152))) (node (node (node (lf 7526974222789667537028) (lf 1157540566243360838) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 1564833) (lf 69826438324271) (lf 1117005965339246627)) (node (node (lf 50031738724379) (lf 9396191244) (lf 50031738724379) (lf 50031738724379)) (lf 16040714439) (lf 1153060609606779068) (lf 6862972507520915324956)) (node (node (lf 1324083581899038754) (lf 115458787917846) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 9076770979996205891734) (lf 3391773) (lf 9150539916047970631720)) (node (lf 2023575) (lf 6375989279) (lf 3539297) (lf 10805673996))) (node (node (node (lf 927837190414786698) (lf 639585916293333000) (lf 927837190414786698) (lf 927837190414786698)) (lf 47834058006599) (lf 1153054011731607728) (lf 7379454313390888255504)) (node (node (lf 981886983952629915) (lf 1071934784021889038) (lf 981886983952629915) (lf 981886983952629915)) (lf 14027448521) (lf 2105597) (lf 8043708243428550230044)) (node (node (lf 1417261) (lf 10335617050) (lf 1417261) (lf 1417261)) (lf 16711885013) (lf 3309863) (lf 9372026952319524274228)) (node (lf 67624193450011) (lf 761937) (lf 3457393) (lf 270356))))))
set_option maxRecDepth 524288 in
private def p17045 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x10820f7c3c909bd04660a5811883c7087c26c40bf817e07bc0f142f186ee0fac17f84208227050c10d8049022509ce0f48373080a14d406441e7806e0aca0f1c37b01a104b62c08160821f028c1db855081ab177429b40d383620bec04740bd86a6030a045c5dd0ac90086010870b0dee0394367402180421cdc06e878c8113285423c402181be036c3a3401f8a0613f4209827304d2035400f81190e19007e04480b109fe13f428187b9043e0ef428087b7083209cc136801f01ae022c00680210f5e078c1b6814303d2028c0668a33021d022e28184fd011600843d7408b89fa140428187b704e20984134826d011202c406986b503d20dcc20e827301aa027c34581430832028c096851b0a9e02f4066402189fa140c00f80210f6a0e8c20c8413066d008604480b109fa140c20c840d04e609841c2802107a60f5c1e887a90e921ecc09e82e106b6280c18f4021803e035c04480b10a0613f420c841304e609b406880210d6a028c5024021811202c406a850309fa1064139826d01a21f5c01086b4803f022405880d50a0613fc27e840d04e6098409c8749003e1ed406e83d70fb60bc435a802101421dfc045882503861332045c4ff09fa140c3dc84b703861e3a010c4fd0a02140c3db81e906e613fc3dc821f077a050c06a84f3083a09cc138810f0abe146c2a785d5019a1014006808b1469007e04480b109fa140c20c827304da078c27e8503003e00843d780a30ff1007e27e850304c2103404480b104e604e43a482690242036c3c781e70f5e0bc435a80a3003e12ac10542f1811202c451e41e789fa140c04480b104e61064136802103c7034435a402189fa140c130840d011202c413981390e92106420980b30f660c6419a401f89fe13f428187b9043e0ef40a180d50a021edc279841d04e609c4240836d09ae189c317851b0a3e153c2ea8565080a28dc15e877b05561ea417982f10d161e7404f8021003e00343b186b503ce0332044c50309fa13fc3dc85010f6e087c044851b0c4e0ef42798a4109b504b627e85030c4e13fc3dc821f077a14043db84f30902136a05ec01105521e72044c4fd0a060224518877e8113153c27e85030a021edc0f186b501120d9c3d980bf1479022627e85030a021edc27f87b9090603543f1827304da13f428185010f6e153c0f186b50832202c0688105011202fc3d940898baa15a427f84fd0a061ee41de814301aa13cc20e827304e202f43a483dd080a04b4033808901361a2a405c4fd0a02140c3db84ff0f72120c40541e383c6050c1b980a10191290e0a283bd014228da520c41908261204502c33d0f5d15460a28a048a7318742a840d589fa140c06a86b509fe1ee428087b70832104c13682690a7116662cc82588a730cf40e687af0a721dfa51fc145019a024c299c5510c3a14ca06ac0d5006e001a06ac41904e609b400480d4947b09cc136841901a1154e2ee8552947720fc14b8848947300ec0034a37843e044a10cc4830431175e20285358aa218742eb451d8a3a14d22b3c6350acd28160668a330225184631086108fa31f4414e8a04946b027c3454a058532218229cc4831409148629085388f4b27ac21247a3806a001a010c41d04e609c4010809e8bc31784212477b90a2140427e87a309fe1dec3d24a338abe18a42a7477b890628c43bd45ff8a3a17fa518c26d04d207323e8c7d1052e1f4a517c009000d28b601e800694570a0c13c8a2993f616b2513c1b105f611e210cc21909b5289631486268ba315cc2d4c5d10b5115562908554944709dc2d1c4250b46288630f85e0943f00e408145af826603f2291c61f0a4516062c085af050528761a9828e8dbb00e4003421d843a084c10786dc843b1b6410e86f494370c1415240f181e2001a08bc14b022d165e2cb8258943314842ef45878c52161a2edc51f0bb610122ddc5dd0b7518ce31a86328a8f18842a345598c2a1562069c14d01a6106413a41bb844e06ec13a4137829204da41cc835107209d2401c801100609d2069c14d01a5164e31a8592942f18a42af4a1584b217fc300859a8c47185431145bf8c6a16fa2f1c5e30849152e2fe854a8fe306443f8451182ba140c27e827104c21444236846f05ce06622d9c5d10b65284e4ff85768a3314642c045af8a3216d2285c50b0b5e0a12287c50f0005284628184fd08d9278e1428761862e179e2d786210b89144627f84fd0a22131a2e3c27b0a0f168c28385058a0a000a288c3a10a2221322bac5190ae91446422841308320cd40ae826104e2066c1c284fd04da05e442889e3065214443b0845f0e9914460a984250bce14442e3831506522142507c9fb0b8527d600189f502b514ee30f853a82c7054c0b145c98ba21722505ca0b0849283621283151417179c504c5fd0b8d15e621285790c42178a0b1c19102c5281e0b68160940b02944054a038832104c19e40af820a02ba500c5e7084927fe30f856c8a53187c294450d8c2a14324fec50d000527ee30f85a293f3140427e8351094527b64f685788a2b10942f485138a2a144c00149f782a610942f485150a26054c00149f58ada187c28249f38066001a4f8c28513df16bc4f6c50b0a13142400149eb8bc627a631085ae93cf0d4c19045e58c2a17924f2c6210af1278e424816d105527860a9816293bf09c4136816502f1) (q (ReplayFast.packedGroup 6 0xa5c2a7886b0f8e0f763148284803f106420e82a31476284420c8413081a216c2b4833506b2007c436853507b9007e206841906b2007c29b879084e3009c0ee82618a0613f4138826103360664173846c87bb0ca43cb42698622140c27f8269089a0aec4158a3b086109a6188827104d206341b682c9107e28ec1ee445f894a124a188c851004e117c20e8419081a09c4130819f00760b84145828f056a0ae414882a9067e0aec1c282770b4e28241888845143a086409c8007003a01f222fc50309fa0b7c236443182a2288a136c2bb04ed009e4288531109a10c4138826d04d20984013843710aa216c28881dd1071009e01384311056054428084fd084a172442a89f90946211419f85a0886314c4426850109fe13f420c8413086210dc42d8849098e0e842528335108a0ca43d8845f0ee110c64158151004e178450085d90abe121c42484a5099a0b843b9816702d2125422c8430890f2124247850109fa129426687770eda13fc28087751056140c27e84190826131c1d082ab066a11343b8817f090e14b23e8c19102bd1f26018851286230ca4188451b8b4609e2032c0650869133626685030a0213f428d47c790d60ca44374793865221123b9c27104da09a413087f110711db642d84e310a91dae2b7875d93ca05821eec82b02a20f723adc5270b6918de2ff8636899b1334281850109fa1dcc22b87768eb3219c14b887286db00dc16382b4804f009c20c841d054614c44268a3b0a0613f41b684cd0ed6115c3b64757852e16da33fca290501009e01382c9147620fc2dbc2810f2616b2241c2971445009e206841d0a620bb401d850309fe10641388269057611340c682a3090616dc3ab81671056009c33f4757812a059c33f87c7104e05bc417467f8cfe1f4c0b687c88cff05ac0b8883a8a63140c27e846e8907106420e82a30a0613fc15d844d0a0213f4138826900760b9c0c685b70a6202543e88a310e961d743ac875b0eae1d3c22c848310e914c601f8419083a0a8c03385310fa2009e00480268b6f09c41368a2f02f914c628184ff0eae1d6c33f82f50772034c16085b70a6127ae23584f088631294218493d810601f443bc1b7013d21c61a1828490c70a441464825944a165a405c34706251fe619f87e386460c7218dc33f06460c6a3edc13901051f5e11381b304e91ee625284348f6f0ca424647b5870203422bec55f0af91ece1a182828f5f0c4c032c291067e0a32031c065000a018a3d5c57502ad1ea626784c9048e0d6a3d3c5d102ad1e9614b82768f47063c4f0479d82de05823cac385067e0c823c9c9fb04ed1e3e28382768f1b16cc142477f8b660a0a3bdc0fd02960454210476f865a0c4a3b4c1e90b3d1d8e0b581568adb15b430c47498f4a0a0a386c385062d1c2e14b82828def0a6c14146cf894a122a345c56d084918d614186298bce0c4a310c0c70172152c28743cf840a0712117c3cf045e046230fc4e908d9185614c82828c130d0c1a389548c0f0cac49e460182d2055a2fec33f05920a3a2fcc16902cd17de2e485728bdf065c0b345dd831e1a2a24bc611092d168619483128b2b08240e2456d8b920c4a27aca0f04f50dbe23b85ff0ba50d9e17c836684e70514139410f86de043a10cc03d0ad9078e27b81e283e713e410c41bb83e606ea088c1430221139627a84e489cf13d4273408d828e02320abc15102ad05660a881588127051c049408f828e023a23cc4fb08f103360a280cc8193051406440cb828a032a26cc4f709b111de27d84768b1f16842c7456b8bba15aa001c595000515362ca854c8a8716542a145278b2a149a21cc6010871170630085c08b7318042dc458b8c02162a2eac6290ba9173e31485ce8b6f18a42db45cd8c6a17322f6c5fd0c11156e2fe855a8a8317f42a0452b8c2a14aa2f4c6210bdd149631085248bbf187c30345d98c3e17b221cc5f9087117562fb8438884b17a421244058bbe10122e9c5d9080916762ea84048b37174c20242598b3a096228bc59b04b1000e28b8002825f05040974091828e02420b0c15302c1057e0a9815e82630504098435b89fa0d6a0f7c4ff03dd034e0a380d28d6b13ec513461d86fa286a04fc14f013d02760a7809c8137053c04d413d829204f209cc149027111fe281847e81a3053406844a98a0212a2278c4fd09e1129e28084a68277052409d44ef89fa13ba276c4fd09d913ae27e84ea89bf13fc26f40bf829a02fa2c1c61d0b051a2e23a82c908e1167e12c84051432167a313c2590b42167a2fdc13300f90186019809500c117960998a1e8b23054c50344db8072136a0d1c4250bca17ea0cec19d04ba068a231c43708c5114e31a8590825b054c096401f88ba114c00f461780121e8a296c1510a5917ae1a4828480eb00c403a4581894a125a2b6c3a3057115a627f84fd0742131a2b2c285092e16c42afc5fd0c2d056e0a8815a8a6b14d443b45378a6e21522a7c86110e20d0c4354537908a0d0c41f453590c60d0c436452d82b61094510856c86db140c27e836c8a3f27942d2451b8f561dbc22c87a68a1b282c18b44f38af20582231c4e308c5136e099808289af17ac21244cd88c2116c00f448180de01c438f43dd884a27ac140436d8ed21e5422c879280eb047403a80030a1a14b21b3c0110356012451f435b87ce13c218cc3050782) (ReplayFast.packedGroup 6 0x142e00285ae8a0f0cac13c85a7141204ba218c3f509d90a961d1832083430bf431b83210e2a0c7a097c32b062904462a0857080d700244f940698a161712020c041070a04bc2ae806900560b9c164814f029209bc12f807b0336076c035404180d209f42ae82ab0836053c0a5841f0056141c02f8009008101ae4f18345102101061528111008101a60348507005601aa034c02b00d201ae27f883c80d31574034806b05be20f2035c55d055600ac0a5814f00be0024135826f00d605f40b3406b84de097c0cf406984d6099c137825f107a20e42ae82ab0cba0b7c097850704de097c0d0830f083609ac0a7814b082a00ac031805f02fe00240bb8337086201a43f287fb0f8205ac3b18a130fa101a60a7814d00d21fac3e2819106561d34352800f0d0501a60a7806906561a04341816b03221efa034c32b02960534034816b0daa1a842b3804480d3052401587bf00d601a438e4567829a00ac350874d002201aa218c30f0836105419b814f029a20c440487d502d60cac34086a1002210c22aec02b00860db428340418082016a283c7df005a1fba021c14f029201f2020c14f0296010c34380410df113fe0a78149076f0b8403e412f876e1fbc20d814f0296107c01588430746206c01787df058e017c32e8009025d0ede018881b0746210a100c03f0836107c097c2a5025e016a05ec149029a02f2097c83d02230a643e6405b8836053c0a58415029a016c338866b1002028c19e868881b314e42cc405b900220a43ef80090f9a05340a486d30d36052c34887df0a0e03640348005025e03ec37082790b4a16ac2928543002e02b40d7821702aa1a8c02d86af07760bdc08884ff011d04be0a681490da61a6c0a586910fbe141c06c8069083610540978201067a1ac2100c14d0da6052c3708690825f05340a4869b02961a44355823304221aa419183b706560444410855d063a159c2c9812f04020f8425586f50d651aa613c85ab0a8602b40e381c48a0f05340a4869b02961a4400286a901f61aac06d88150eea141c38846a9829a052c34887750d52141e05385068d53053435447118eea14144ff814f02961e3c0ad82bb02fe018a370c0a70d53070c354406b829e05240c7806b00f61efa369c0050fbe0024369800f0f991b4e388826b029609bc02286d302ee05940a581490d7e053c03d86e100da1efc06381db0fcd1c46135814f0292052c13787c5001e1c4435f86d302ee059403d87510dc11c460a487c5018e2034007826b029e09bc05087110e9e1c8c0bb816500f61d9c3a8c06d0fd51c460a4826b029609bc0ed81c302ee03ec3a8871101b62052422c9fb13fe09e40528158808b028c050852c8087053c0a58043008a19c2264c2050991116e181845a907f0ccc41dc29d094a09e43308434905f0e2418b4533878a04621b1c1e906e6032c299809086bf0d8c204835e82f707b40da816502f50fa6122858502760fa4190482b87120c52413c37d06ea0a3240bc3130ffb283c13c47f1894213c2330c5a90be5197601d82e10569195e17382b4802b148c00a4653868a0c4a328c1eb003d16de1bb835c88c30a642db445b836e01e404d445988b6116432984610cb9116622c84570ca113161f384c509d9116e330866308b6195a3cfc24b0f3d1f5e12384ec8fa70a2c147879187c61e421e6c3cd02311f1e1e581188a6314c436747b1853a09da3d6c37506c11e9e04380148f430c2423f43f187e213ba293c5270b551e7e1f889ea8f37031c00b4737894a1cdc21a4799852e09e23cbc3a106411e4e2af85f08f230ddc18c477b844603cc08b4585848a03041f7813c88a7114c2c24777866609e23bac15110511dce40b81050ff91db63b6827a8ee30aec13d476d941e0c523afc169052200a23acc34513c50c061808469037211fa3aac29708660a0439bc5b30be51c662a685b48e2b0dd4116c3eb084102561d082b680c300cc04a800900c2017c11681168dfb00ec15b41f183e212a21bcc379094d07e60fc84a88b0f161c0c246f587da091c25084ec804f05bc21a802702c118de1e083c7063d007e00f87d68bf7007c3bd4319803e0c62178c01f05e106ee00f81ba8843007c2104275803e09d2283c50704f1168e15d857985920ad2231c4630e8915a606e86f48a9f00b4289453784f614d62d4860a8a631724305452d84f217440ac451185c20ae2286c23b09cd13ce279827a8a071bf439d80db0f05140635c871901be1c5227fc51d0ac513f60a8851489e705442d144cd82a613ca0afc16f02bd12b601c85fa88c71e2c06d870880c3002403041a38346118a249c32904f1121e2d4827888631e9c13c40838076020a215c1530af2058a20ec3470a19106601e83a3056d104e2578736881b015c04f4335864609e2188c48f09c909c60b6815e84d3072c0ac40278a3217d200fc50109fe13f420e841910a20c441518271003e09a451d884910aa12943cf84ad0f41007e1388419083a0c441518413081a007c01388730ad20cd41ac854f0f8e1e5a013c0270ad2216a130c63708ed009e00f80270622098420c841d0546140c2808413066a10ac3cd8799085205943aa442b8f26214200fc271004e0c4442885030a02106420987590ad20cd400f886110be219419484a50f5a10ac4ef875e803f2144188827104d2007c3ac85690592))) (q (q (ReplayFast.packedGroup 6 0x84c27b808b0d8e08cc0a68693029e19cc09f806f093a1a6c0f485170a3a1704048800d00221bec30e827d05a1023623184d5109d01d60a580450dde118c10984f7011605243638233029a1a4c139813f011a12c401080750dfe0f7c34e849d0d3501d6255840f04be05240a5827308c6011437784b1004213bc227841b04d601d425481fc811b052c02286ef042613dc0a486c7046605343498273083609ac09f84d90c4a18c4319862703d21a6c24e802107c21b52045c14b008a1bbc0a486c704660534349814f0ce609cc20d813f08060ffc17b82fb05e6140c38286ff088a1104231821d00ea136431880a30c4d01d6139840f0292052c12f84ab0962008423284ee808b09cc3ba814f0292022c34480db0cf60364085804504a207fc11886d30d360dcc08684630d22078c315862d0c6214e428e8113019a049c065810505e601d4046411384e6022c06d8149029e19ec34480d90216011411881130e3d0436139808b0d12036c06c810b008a1b4c34d8149029608c438f814f0cf60844086870505f6047c280844b0e76012c1dd81f10c0616ec16041f1829e052433d82fb04de097c23c86af0852113c389818782ca066a08fc2fb009206142c680d50126044e006800f02f61c4a086c149029e19ec0a5844108861cec031804b0fbd042e0a7814904e6022c06d867b029613ec27b87050e8a1104221873b00c6012c3dd40d9829e0524139808b01b619ec207814b04be06ac0d381b10a021c7c382844301b204262338107899e13ba06cc14f029209cc04580db0cf606c4382814b0356140422184630996104c42c4045829209cc04580db04221a2409f814b04ce105402283f906d20dcc39f869b09361bcc01086270dc212ac26f8686808b0524139808b01b61a240a5804503d21a6c24e802101a6118c348868703c6189431980d907b61cfc24f86b281b3139424786b281a7099c20a808f89a2137a022c14f029209cc04580db0cf60844344841b027e107c28b86270b2e09642c585b90bfe18c450b855306e21ce408380d9011e01142cf8109023e0332022c2730116036c0a48739029e19ec108841f04de0fdc06984770e0a11fc022846309b2104c232846709021cf2022c14f029209cc04580db0cf60844344814b088614040248187008a044a069c3f700ce0524139808b01b6053c33d840f0296107c12f844f059e1cf417682870e7e0f6c01084ef099e111c39d804b0581023e09f808b0422165c08386270c62145c2ff851d029e052413980db0cf6103c0a5825f01a6023c1fb804900961404281844b088a118c38284d90d5e12ac209844f09dd041e0a7814904e6022c06d867b0422052c17b82fb0a061c1422285010092161a069c5170b3e1474086808e8193119c23f408b829a1ab420d808b014707a40f8869a811710540a686ad0836022c051810a8117053c34280d30eca06ac083814d0d5a09cc09f80c908020ff41b981130d36022c35582588193053c34280d30eca01240d5814d0d5a106c20f83670f0203241ff8a3f023f003415440c9829e1a140a686ad01a61d9402481ab020e05243978273083604fc08985510ac2022c00785390ea603240fc811f0d3613e412c42178836105419e41f7883609ac254410b867a1e12069c44908c60ef40a7868501a61e1c222878305ee012c08585b90581042e0a786850892118c0698787088a1e0c025814d0d5a09ac1338563148607343bc40d389ee053c342814d0d5a05243978273083609ac09f80d309521a6a083c27304aa095c10d810b042e041c10f87650ef21e2c22187870e3a053c34282fb029a1ab420d8a3f06e607dc34d471d829e1a140a686ad04d609bc006800f02fa1d4a044c1b105f60222382c14902961c1406d87408d3709cc34d878888c709cc0a4814b08c51c56057853b0a091a6e0a4814b0d351c4601b82b68e13111c267470786a20c8237cc2e705711abe0d8847686df06c417d836e8d3b0dcc3b4450d89c6126225bc037058e0ada0f7c1ef063d104e20984b709621d1a209c4130e5d09ce0a4814b01fe206a093c5550a421aba091c3e10a19034e0d8837303d2087c0698127024a048412c80d50aa61a72069c21f077a0bec0d8837303d2167c2028123023e1484069810504e51aae0a4872f029608ec35543718aa603541b886b08de7106c0a481e503f21c4a370c41b04d618e436ac4e5091e129a24dc41b04d6126c25346d38292052c11a86ab893a008206cc1e5035e003c12c80d901aa1aaa359c41b04d6129a24ec41b04d6127425346b180220be4357c0cd0d57041404940d9801e06bc06c80cc8d53003415346a58292052c07280df096e1b32351c14f029219dc0d887308d4305240a5873301ba1bca2b4c149029615a234cc14f029219dc17d82f30e621194394468f8292052c0a6868f01ba1a6234ec0d3020a03220fec14f027e052c0a686ef0e121c1c33986930e0a07f40ff84f703d206c417d86270c0a11da34dc70701b61d0a348c0db077a1d12344c1490296053434e80db0d251a1e0a4814b097a12c423146838292052c25785698ad21cd2340c5990b6a0a02338c8270841029e053827a8c0f0ca4303420384060712335c2970e9117a606083ef027107de0fb84a88b5f00c4001459982a6000a2c9c28d05fe0a3a2b3c2b705fa0ae22aec5e90add) (ReplayFast.packedGroup 6 0xebc1d686cd088e1b02046c631029204fc0a5840509b201d4366408b8296053c0a4866d027e022c20282f705f61b0422286c8811705240a5808c8113019c1398045001e037c0a4814d0296039434681e9029e19b427c813f01161404044808d875e0eb4366844b0d810226139814b0292011400780e5027e019c27c80df029e19b40a6868d03d2022c280808908921b32045c20f0356189a044c06704e6011400780df029205340a580e50d1a07a41b9814f0cda13e409f821309b2189c31781b10356176c364850105ee1114360406d80ce09cc022800f01be05240a6814b01ca1a340f48373029e19b427c813f097a0f5411a806d0d9a0ebc10984d90c5e18c42ed862705ee0bec0d586c10d921114280406d801e08d402283d5097a019c13980df029205340a580e50d1a07a40a7866d09f2106c09f841f00da0eb4360844108961b2428081b1041e022431384270c721afc27384e508ae124415186c3050e1b12036c273008a003c06f80e500ea08d41ea84bd00ce05240a6814b0d1a0dcc07384f9027e01b435f859b0c66173427384e5091e1244362808b061e0e2a045c14902961dd420d840f06b20a1c361845d0a2901d60a5814f029219b417b82fb0d821104364406d801e08d402283d5097a1384033827301be05240a6814b01ca1a340f48373029e19b427c841b081e04fc133801105f2166c20286330aaa1394065848f092202c4362835d09a207ba007c273008a003c03a80dd02960eac10b86ec801f053c0a5804504e601d406e866f01161bc417d81b107ae038c033868f03d20dcc27c8775027e003c1b784050da21484036808d0dbe115428a406d80da0242046c00d02f5022e0a7814b008a09cc03a80dd0cde0f5c033868f03d20dcc27c840f029204fc12f808f011610142ed85210c5e028c36c81ab01261ba4220808d0ad2087425584af0b3e008411b84ef08ce1b7a051c08f029609ac13384430ad207cc0e686e48127053c0a5866f0836107c0d5804d0126003400882a90dcd0236047814b088a110410e84d90ad1022e022827300ea03740a5814f0cde019c34781e909f2052417b82f30dd21bac22286d9011606ac010823b01460232047c14b075e0eb42b484410dd1003e00781af00da10142908090811b053c0a5866f027e0ffc17b86e9088a110410e85690c4e18c426c407580ce09cc022868f03d2106c0a781490296105433b86bd011a1c3c00780cd011e0bdc17d87270e621114280821b0092043c03a40cd82920234387814f0cee019c0228273081e097c06682f705f61a64393873109de110426740cd8d1e05240a78677001e06bc0a586bd076207a41b984f9027e049c302840507a61ca4064808b0e61032621486b4811b05240a7867704e6052c20f826f011a1a8c0d581a70a021c6c222872705ee0324047408d808a05240a586bd0762053c33b806704e61a3c0f484f9027e023401080a3011e0bdc17d82f30e4e1cc4394844508820c0428085690e36086c26c82391049023e13980450292052c01080a307aa1af41d880670d1e0dcc27c813f04ce10542ed862f03c6023c2b440a384ce105425584df0d050236022814902961af41d8806704e61a3c0f4837309f202340a4814b0d7a053c33b841b027e107c13780a30e6211fc045844f0d32119c394859b080a1c6c2df85210aaa049c03882d30d62003413e82a70e49028e135813f04de0bec2028127001a05f2046c14904e601143478067081e097c1fd83d307a21ca4396808b0e621fc40a4814b0d7a053c33b81e906e6106c20f844f05be1abc301860506e2049c35487248117107c137846508fd019e139804500ce037c0a480dd03ee1cca03ac33d0e55019e0228273083609ac254814902961a8407286ca808b0114033827302961bbc0a7867303621c140d5843f0db501b608e81250bae032a033c14b008a01d4045806702921b1c0a7867300da1b8c03786ff01a609bc12f846b033d022e03a8267082a022c25584de811705340a580450d26053c339808b001e1b5c006826b04de05f2045c41b04d6023406c814b029e0114339808b0122035403a86ef02921b1c119814d0d2604fc27c81e9014502360a5814f008a19cc04580910a5e18cc37781490d8e08cc0a6869304e6123c046869b06c602cc090870309ca1284010408d811a01d2051c259041e112436d408d893a034a03ac08b02960114377827302921b1c0708233029e19cc231807507ee0ee404680a30042033408580910a5e036c3198310821705340a58693029e19cc3ba80110f1d036e0a580450dde118c10984f702921b1c119814d0d26106c135813f01aa09640f480d9894e1a6a066c0a3099605240a5827300ea02340228463076a1c04363814f0ce6106c207841f082a019c08e806f10261bfc06682ed017a0cda066c04502960524363814f0ce601bc37f806d0dc609cc051802100ea023404586ef089e11a409182610e09028e0a5814904e6118c03a83b90a060114363814f0ce6103c12f80a30dfe033403686e308d61c2427740cd808a052c05186ff08c601d41da8701029209cc1dc850307ee1bbc10984f701161b1c119814d0d26053c339813f093a1a6c0f4851704b214742b580910262003400880b30df61c0c143861c8147052c022846300ea0ed4380814904e60ee428183f70dde)) (q (ReplayFast.packedGroup 6 0xad21fbc32b05c219741edc2b905760e141ed43f185420a221f0c9ed02c50f7e195894687b713d409740b9818e02e21ebc9b3086e26b21eac43711390f4e4e4843713850e5616a82dd08420b141ca82b683f30ca40fc43d1886e25a21e3c4f1098d0efe018811d077e143a077c031023a03bc28743bf8a9602ea1deca010abe14320b9c58302e509660a98258877709a42ba83ba876f05440b683b687770cac1b943b9853a1e3a19ac291066902b606380ac876f27b43e843b5874e0ada0d1c43703450ec62bf8160875f054449c40ef8ab603ba1d5c56d0b010e2e2e4861881bf023406f43738b9616ac0fc4371868e1a2a1b7c27b01920c5206fc65d05c20a2c06f828e86d30cb418a43678b72174a054c143028a02a204dc29701350d8e4f7809a86770ca41998942859f0474167433987e604e219bc33305f50c46016890886070ca432942fb805e05440e5871485ef00bc00142f3852e0812136c09b049e16b41c289fb04da0ada16dc32b065222d2169c3290f310b460178512859f0d2405d4273874e0ae2130c76b02b10966018851484af0aec2bc828084ab0a5c2da85ab0502168c3d24253838e0562128c5b50b9604c2127c3450ec2026a126c16703da05f2084c171021104460e5832d022109262fb8268822302b4088826884830a643bb423b85320816194820484730a641958204846f0a6414042358532048a0ecc4a303b20fc2119c32b128108b61958171018e0a740368527002d08961a2828480d30d140348652843f0ca410ec32b1291086e16481228427092409c42118656083e14b820584f228a404dc34505050086010809a83ff0aec27941fd8b5217240fcc7af04f107de01b8a2e83d714d42454021804207aa0c5c29d031507ae0f581cc831705c4296405d8296053c02e4021858e0994114818b004107ce32982990ff9043614b851a8137043404d41f185b611ec23684c1089907be2da828283d3088c08b40db8bf2056206cc4c303d1026e06c809b058e036a0f1c34b104e0c7206dc037012a10640e280db03c507a611284de83c707140ea820a83570ae42b3822c833f101c204833c831311b421d84c682171bd41028274820f062c0c482748137036404d8919123e243c0858151020e067c2d585a70b5215d450485ed084a05641898315091a122c0b4833f070a134c2598167051e0c040ee877d0f3e10a42638926833f09ec13c82bb05220a34145833f033e170c189419f93fe177c0ac815b091a05a40bf84d302ce043e180844c8137026c48c40e393fe27ec2ef815904f210b4245409b8136245a070c2bb033d026e01b80d9013603760ed890681b3036407080e301ba043c0f181ab066624a421b81e88357032c0d541e382a20c8c0f189291402157c18e833f06a224ac28681e9819624b20f1c15106460ccc47f8a010abe0c7419f8351120614340658904821f032c08781ab066624a421b892c835723fc21b8904821f054419184250b660c7419f836d05920a1448b40e381c6244a070c1ab01b200dc48780e1123a10dc1638095124503860708151006e109427985a9057609e438882b505220e3c1cb82d5021e1fd40f1410f922a038401b84f305760ad416a8711072e0e3c0a884d70aea246c0b6810f04d20d2c3f2842083c710841a5828c81c3038448b41b1853209e20d7c3430d1506ae48a890f123212dc1c283150b8a27942c8891a834f0efc1e382b682f70c741df867081bb0374051892481bb0ca406e40d982f603620d0c2df051d067e1c28710830f0b7c15c87d3056905ee08680e082630a14164870d0571049e0b68297022609e2070c36d059203840914125852e048e33f827882430a64515411f874202540d082b8821f054421285a9021d044e3ae85a4821f218c13c410d91f60ccc48f410b8676104419c410982b2121421a40e781ce1232083c1cb11f5039e2f6857081cb05b414b852c81c70ccc47c40e1852e246a04dc3450135037e3c882b881bb0ccc47e40db84ca08841118021806e0ad4010806281b3245c06ac2df06d9034e15a82b905760e143b640cd8b9620aa065c3a1096d03261c282bb056d028e194832b12010276194809b862617142e189e913f609ec2d18284806b00d42fd409382a2144a048c03b076d023e12285e8811b00ec27f408b849a10c2044c241098901d619487b3068618a2036c29d04f1019e1d982c0808b0d24141402186060274517809a801f103c0a4814b04be09cc022800f01be0394036802100ea019c1fb83fb07a61b0c04486cd0426136431685ff020e052c0a781490cda113c23286af0d9102260a4814b04e6011400780e501be053c33684470d8211242808063009a1f7a03ac267082a12ac26f86a480cf05240a5827300da00840338045001e037c0a680e50d1a0dcc0a7866d09f2103c09f825f0112093c11886bb011e01d436684d90c5e176c17d81090d9101d603384f904e6011400780df01ca05240a6814b0d1a0dcc044824f04621aec047808d0b1e094c0a7866d027e09bc12f80750ba617fc04886c10126140422186c906de03240454093809a0612048c0750292052c22080910d91023e0a4814b011d02460a5814f029219b4137825f019211dc045c6b7089e061a044c149029609cc0338045001e037c0a680e50d1a0dcc27c808901161404107808d011f) (ReplayFast.packedGroup 6 0xdfe00185ca804b053c0a68023004a05a4148812c83df000c0f74379807203f21b8c34910a50d8e14080030b6904e6135826704de097c0c8883880b7106c20f82a90272016a05ac14f029a042c0d4829113fe18040144001800202d21adc0010a9d06be00081ae85ef000417b431980020ef2168c00105a10bd600083b885e300041b842eb80021072167c001077d0b060008482846300044fa420d80021f22101c0010b5d07a6000836283cb000433541e3800214520ddc0011419068e00081a2836f000431041ad800214220d4c0010a09069600089fc8327000428741838002135a0bac001140105ce00085e082a7000421241518002178a001c0010005051e00089f0828b0b3414240ef800203ba0a1c299021505061378267058e063209cc7cd053a211a09bc2bb021700043c740ff80f60b9c0cd40f9829e05340124035801e106c207814904ce107c12f803481ef000428940f58002171a074c26b04ce09bc12f883d0f9a204411c8802806b00d4105400182a600040a88988800305444ca81dd02a2266c00081db12a60d1c4cc83af00020cb41d540d1851a0a2c1f5835c8003054c0a880011311030614b8a2a8143116c014408987ce0c82037c321063e0dd41f58360803f076c4b340018182073c00081dd094e0de41bf831c800307740608001039e007c13281cc803f05444cd899513321294068863f0002073c037864b03ca1dd40a8815302ce07540ed801f04ea254c327820d03520ebc0c180c702e61622037c151133626540378999094a113c00081cf0eea054c0ea81c302ca09d40dd86590caa083432781a50462060c229819280df05444cb8001133626540e7877503aa070c07b806f011209d405084e3133a0e8426840a18cca196c213842d0cc606fc326408982a2265c4cd822b1332129433284e30f522672037c151132a000403781d501ee076c0e1899b039e1dd404482750f4208ac113844d0c6e0bc4190831d07ca0df418c408985fe05444a98775011203a40ca888b02ce05a407a8991050e0bac0bd8320811305444cb808901f22672044c4d1074a0282037c15103b6075407b81c3132e266c0e787750112138c4ce87a909a208ac21d83a50732266413a8459027212940ca81b708ee197c037890e8113054404440e982ea06540b340a182a225c44a980e9121d00060a880011322076c4cd80a1132903e6271808981121992050c15112a6071411e80df121e02844b880e9826e047404486468143078c3ba8395043100060a881db12a6266c4ca834900021594044c4a5133100060a881db12a6266c1a481c503f603443ba84230592000404489970076047c15c899d070a138c28684bf0c46184a044c1c5047a073c3ba81970bde11cc2388089037e042c1904001859205444a981c5047a07ec000890f043225c409b811d059e18f432085490ab203a405083ae81ef13c41ad83ed064103d61a4829b050616b4291879b075d03460e780f303b60342079c37b07020c72060c151132502fe1ba83c9084102de11584de815316742e7838c8033006442080a906561ffa05ac54f076102a6054880f03b620cc05a87ff02a6101c2a080070056143a05ac019108200143ff84070a860dba054c01910821ffc05a85450a7602661958406803300640e387ff028a050c0a080a90a7a151c04c80f3063a0c7c19f80bf072202dc07a880f01821a32079c099074603ca07ac2290c2e0462079c0990ffe00640e380a90a7a151c0e1814502820c8419f80b7101e185c06080f181fe08a43e340998ffe00640e380a90a7e15640a281430282206407880eb070a0c8418f808f017e1a34114846a8033050c0a081c503f6006440c80f101d2155c29d809903d20f1416040f1805e00c43ee806b0fd902663ff801901e2023c04c40f18ffe05140a181410d1a02fc04cc31d0646101a00cc1c50b2a215c078809901f203dc00c8006813305140a1813f028e0504190831f0dea02fc1ba86670d1a06b42c283ef0792026421040f18ffe071410180f1101e05140a080f306420c7c19f8323016e151429d840681e3185c07880f50032046429982c187960c7a07ac1330182115c1904019828a050c0a381410d1a006433640f1828a050c0a0800701e203d407c868d017e0c820d6c14502861a4c34a84af0d2d06160b682970eae1d5414081230b5a0ecc4ff8159042a1a0402382f5035a0b042de858f0309115e07b83e8835707540ed8138834f069c0d5406f80de115c31d44778c92190c22b864486bf0d7c1ae837705150ce603d833900fd0c36186847e88d70f2c08b42438a4605ac42280168373090c0dc827485d30ba430f410d82a204320d5c375035511a6145835887c3054c01683e088cf0b844c844658056034a231c2e701a5117602c83cc88ab0a64127444b807a25c21cac03d07290ed601e83b484e700f41394449807a25e2222c02d123d110e018891a88830f8c2db443f853a05c43d344318062245a214c031122908ee4cc823b11150dbe2e585ab06dd104e170828e81bf00ec06f43dd86860f741ed42578b66095a1eec2c907b910462e585ab06520dba136c29704d9101e0a18145015502d60a08145016910161a1831288070e1425b440185ce0f6a1ffc9bf086e26e21fec3ed09d50fee19986ce87f312e424c43bd886e0ef21edc32b07b6)))) (q (q (ReplayFast.packedGroup 6 0x19625280650b010bd60b7875c85d30f143bd40438816010a045c1dd011509ae182826a83db0f040f640d98786036204cc0991081005e14d816f002e1bda0a6c14d078d0ab61f583ed08e50aae1f583ed08d907060e0830c850b0b3421b83af05090aa63bf8152854f0e84158412b86a20b74095828c854700ec052427b8b5217240fc41f583ea1ed212bc2970582095c0a9424184821744134421380fa084c03f4275926224d41a1893284df05ac0b6889484d70074206426784521172132c7a514521c2a130c2970eed097e14b805e84b705b4130424b87aa225a123c03b014d08c614b81870e15089616c82b4803300643e5422386ee0c72029c52900a5046609f85e50446046204cc7ff065602642a085a704f6064c01582bb013214ec2e1832b062a087e1c282b6842f0d5c0d04129852e04a210ac29703dd06360d9836d0319081e01d8510840310dc0a941ed87ca0bf404641cd86fe0c4a0ccc25b04ca06620e4c3ef0549040e08180fd04460f320e1c1c30f51005e3ad801683730c8c10d846c834f0a740b881590aba10d20c3c33f0fc609e20c0c5b30b520a042d18276804f1e74013857f090a121a06ac3a301aa0c820bfc7f90b0105ee1a9805a81ab0e8c01e80d480b7016c190417987420c7a0b9c32101ab035418f414f837e07b4039408b87ea022c2ca81aa829b081c12384d08297092c276414985be0ac416282c3087a0a3c14582e906ee02320a0c355051d04fe28586dc82770ebc3d94137805e0c42095c38305fe0232094c3af0501047e1018920823b091409d410b8c0e268c199893a820f0cec10f89c481ff10dc21540f982de20ea076c03103c500060008650817f000405f40e9800206e206ac001034d02d60008394814f000408f40a58002061a04ac001020d0236000842080e7000413a405d86a20c841a8805b80020a3c1f2859302f5013e17b88cc809718642f984a5009611442178291051a013619f85808097129430c8494809300ec37c4043807204d449e404184f600d64fd817280270ebc1124001800205240a58013007a03f41558041057600d401fc179051500d600980f901ae000415d810b01ea00d41958869052e09aa01ac807052e2012009c013052201cc01f8035051a0cfc16781cd0069004e0008013026d00fe00082c70fb201cc01a808d0fd21ef400982bb029e052409f814b029a000c07b85ab0ae6010c3e1803f005205a440a87f704ee09ec0ac80b506d60cc410a81c9014a029c0c0868d0cce04ac09482f90b3d010e00082bb00260bd44114035806a20f201fc01300020aec0bc40358026000415d80030b561e944234023852e042a009c81b00621fbc015801301fe00040a0805d011a0802009c02f0fbd003e15d80f48003008c009807300020474007826f04ce00fc0c6400180020ed440d402380020ed440d802300761fba011c013005e000404a82b50592008c3f9808d10ba000c2da8281052e21a2011c1cd00e6008c1a2883c80470adc1c28013005e0e62009c7df006e0eac011805a801f012c0a781490296003c36080490cf1003e0a781490296013c026866c8003003c00080d7029e052c133825f0fbe082c0318035038a05fc0208829038e08c2000c00f000205240a5881b01f200f43ef884301fa03fc074804101aa004a007c0730292052c00780f9007a210c07e83850082004c15a82df042e20f2009c859109610dc0f1400f801e023402182c9002601040768073107a051c0ee837082ef00ec32b40ed801e05dc40d802f034a1564009838501da0a8c3b940438076010a151c2d10afe003c3d1803b029e052403d400f903605dc039826704be082c3f7800f070a03ba143c3470731012e0a7814902961c5c35c804b0ce909ae42e80f9103d004e133825f001e004c105417783f605dc0e24217868a0e620e6c08d0fdd03fe00480ff004505e6148810a82ef09ac13381cc81f305240a580f88273000c2d540ff8282017207cc3a3007a03f2039c001102101c601883890731017e1958816804b080c2da4023829e052c004805e802705240a58378802305ac1c0400183b600940008149029a030c038802b004603e412f82b1067e09bc0cc801300221fba009c41b083e0a1c1534011906a0b2400882df002601cc0b0857f0b660a1441e401184de09ac0bb814f029a04e43e680730e9619f4008869e81f300040388023056205240a680050186106c20f80f9050e0a8a05ec5b10abe1602011c071029a00140ed826b029e09bc05e81790045004e00987ce817b01c4156800103be05240a680c30836103c20f8415067a0aa418f846880e300040a4814d0186077c20d840f057201c416f8359042e0c7a039c16b02de20b2038c001001e097c1338149029603f410582b703be103c2788447098d00960a7814904de097c01d807b00fa0b9c0ed819a8003053c0a4826f04be076c07f87ef07720efc1c680bd107a01040008013829e05240a680f703de051c2bf89e102c201cc03887cd002619a2000c3bf071a0ee405e883d0082009400487df029e0534000875f03dd0efe0ed8834871b05240a6838c877b03dc2bf43b9829a05241dc41398272212a1dcc0c3067e01041c2839910850ebe4f481508757053c0a582c700bd0e661bf831681ff00ec07f807c87230664239438d867e030a1c0c75d0359) (q (ReplayFast.packedGroup 6 0x10c44db824382da0e0211fc00b000d089601883b682b300c407a414d805e235a049c159029a26d406f8919006206441128037145e08fc13880930afd08fe018889f044f05ac1de87d0844b06444e082710afe0d6c46c414d889e089405fc797069e0e843838179029a02fc22382d5054d0896053802b048e245c1db89b6844726d401f89c282b3056401f89c301be00fc0bd8797067e2474167896282b3088c4da80cb11ae0564168857282b305b40ac89bb03962502111c9b7007e272a096c16d053604b2110c299046e090c2d64217875e08da104c345050907f614b828283e307f40a941d982da07620f5c329130507961a1839883b3044c3d2418f82ce063c0d185fd0631005e1a2801683a70d0c14d87370ded06de24986610f7101d614c8074836705ac26640458692011438c80b8802f031c00b415f875e1852036c06d0a3e057a0d3c3230181047608e80c2833708fc0cd41a19326254c4f3899083330b64172418d86fa088a04fc2b5056e0b5c0714057837a0c1c02b801b013d04ae09581d882ff117c25281b6829700fc4da41498426027c43b825d0fb504261f183eb056103c601d822481d30d1c0e5832d0a621dba05ac3db127d029648c820312f900fe16f803f01e206841f181090342029416f82a301d2085c05a847d03b6075c0a440e986be1bd423681d301d20ab2084c0a501e206841f182df05160ddc15186f508e606640ee81db06b902d605282df08e211b405a814a81e303c4084414989da0e42078c2df051e0a2c1a580f101c5042616f803f85720ac401582bb007d03c620580a505be0c24238846d051e0d440a540e3872e0be2046c2c505860232068c9e10afa1262052c2df051606841bb80a502920e741578393011a0c240f88471031a089c1e740b585be0aac14740a180622292032c16d09990136167879501dd009e1a481e48003233446f806711b60004013806502da01740848065009a15ba032c1dd00ba234a026c9e50b21009e0ee827b0afe1644468400191b60004013816d009a23d446a81db11820d1c16d880b102e17142168496809b236c013816d0002019c470832904f6129430586190916072c45781db0b020d1c45540278002236c03388df004e0eec45b402784f617cc30c80648003013446d806711de23c400080f111e2009c050828d067e04242b786110b01028647884a5052210d42fa85750211009e47884a5004e183c2c0833f051a0a444598333039607ac3bb402782d205b4469816703b627ec013828d052202d2013c9fb004e0d7406883eb052209dc15d82b0804f10241bd837701420d7a000c8f102fe234c0ed8001051a0344145833f06f6160430789ff004e21ec084816901c5042613488b2804f17644ff829d02e2042441d400191e2009c0bf88d303b611040bf88d3094a0004078c87b02e220fc4594001851e0f9414881cf03aa0a8404681ed078603c40b481670602113400081b3038a0884039417f82da05fc0ac85710bda0fec459417f839622ca078c4350be616a405ac7771165009e47884a5016a076c469802710f60a7c16a828a804f0a7401381a6816b105c205835d0b25013646d8067049e02d418f804d02e20d3c1a582f905aa0a2c14f8878809b02d418f838f00ce093c1a7834b011a0b54033824f069e0d2c04688db11c20cfc0bd828b05220a7c1858309009a03c40bf88c0809b129402681b78f2610d20bfc87d041200ac0db88b481e303c43eb846d02fe23dc18c88f282ff12940bf8434816b02d447040e38142059a05ac067049e236c133833f06960c8c02686190c1e16a4071827903960a4414580df02f622ac45082cf016a22b2133c26700cd082646088cb04260822127c05b00cd062e14e80270315083e1948347039903c61d280f083731374264406780ce06e410788ed11ce2734194835500d20c0c16485cb08ca000a107c2ef0372019c12788ef03b6230416d820e849f0bbc12781b900ce0d940ee88f086cb0a5c10281db03ba230a177c24f00ce0774475424f8372019c12788e503b623a445c84a506520d1c40584970b89093e0dc8067052e093c03a81db06ca22ea127c29711de076c1a188c104ca07a4127821f857600ac10f41b991be0bbc470806706ce0d540ed88b9052e06e4141c5b30b52061c14141b9852e076c25285f30c32054c21784750b02125419f84e108a20c740dc88be86cf236c46b8365869202f605e870a85df0774033c06711a105fe2f985f10b52157c0bf827880cf236c033859111d205b42bb89ff04d222c2033c8db0b2215dc2ec89ff0afe16a428c816d052e056413c8433086a13ec24287e100cd0a062d0838b0b01019e2d585b5052e0a0414187a504f20f64177806707660d941b3426781aa232c0bd805b01be230419f8209859e22a2080c005041216541da83a704ce0402117c34302a6172441740f1841208bc01c80f0845f08241d284cf045e04021acc03d014d0d5e1a1825081770d1405d40f1863e0c840e2858501e10d560ed88bc865f0cbc14a827886a713dc27c8488867b0cac1b741618a320582026c04d00b50cee191877085fb097417e4331858e05da188c2cd0bd50c361e781cf00e50c1614b836285ff159c15b82c501190b96172808c85fb06f419c42ad88e60ab4250835e849309241b4416f82de1f4217cc38f0119) (ReplayFast.packedGroup 6 0xa5c0958909118a0b3409b8304825704c408f4129825621fc1668128822f05444ba808d053222340fb8159119d023615487f9006901de01d8199011a0ad2031c03b02e60e3c1b682c703320d3407981d70186074403b809500c6045c17482290389054601d825682930564466413d919a00bc08f412b85ea054208fc1a903de27ec0c3407d8072016c256828f00fa04d41af41018652047a02dc17b00b502fe0ca80b38362059a02dc05b0076016c1708219056a081c1b682c3072e038c0a4834b07e1022601688c880db00b4468405d8976125202dc05b00da0174490406d80b6022401f806d1239022601f80bf1245016e080808900b60e8c383899a80b7040402d8089016503464a981df133502ce4cd870700a20e3c4cd897106a204ac101822a811309f401f80d10202016c09e808902f6254a044c051091e02240aa8437016504f6080805b00a22672068c3e9048a07241d189e7027902ce058815d0322138c0b180d10af60cfc3118321063a0e1425f81fb038a07d40ce86a701661c8202dc10100b606844c7803f131a08042d481b512de0e8c20c833b063d06d608081a100b6263c01f82431319040608081b501aa00fc02e89d5139e08944c241b58202016c0d081b507461c1c4d841b5936225e41a8870704060e3c2d5812b036904060d0805b0202068402d81f903c200fc10580ff1395082e01f816d099a10dc0bd896283f305ec4ab41e182f625a2044c3fd011213aa080c0b1091e00fc0f081f901fe04044e541f9807e0f5c0c1820312f20e8c20c831f05760c8c02041e1891e02c44e889b30203096c0e381c5047a078413180d50415016e0d081dd03b6016c0fc810112cd07e606a898480b7016c19f81db007e07e406a810100b60cfc13e8289063207aa144c0d5130d09ce21b892284df10dc27e4243886e03b201ac03504f108ae2d581b480db01b418c41a38322068a0fcc9690632258a0e1c89706322272039c1cf03aa04fc039822b038506d618e8335051104ae01f812a836306d417e41a1807e02fa09fc1d50619014e02981a8823304fc1e5811882b30bdc0c1411f80060dca030c0610b66047a093c299000607bc2d5833f0fc606c208fc1270ff21c2a080c2cf00db0cfc02d40618afe1642028c06d019601b4123806100da014422580a680c30184028813100da0564487406180da0e8402880610642243c0d0833f059d01b602880611325005600a81a880a301b4080806d048e0144030897c80db01b4065806100a2099c4be406d84ce0144030806d12fa2324486802d03f101b6028806112fa07ac4bd844f017d016636e8059027d0186133806112e2018408f824304de018408f806d048700dc05781f7111107ae4bd803f130101b64bd890d007e07ac4c081f703222224036897e823f047c121829b076a0aec13982c90eae265208fc243023e0a6c2338272853701841218970823f090c030844b061e243c466802d023d090e121829b0203040436e429b8536018449b897f0656049a14dc24304df00ec030897b05c20f6c49b424384ce0184464824304cf00f4133424384860184486802d000616ac0f58279052e25fa133c101000d090e0308243007a25ec01e803f1302243401583b712fd090e003806102020c3c083890d11920dbc10dc02d000506962f3812e8317034c14c821a80c30c3c030416f8b460d8a0aac991007e265a098c02f0062228a08fc00302160dba062c5c90b660d0c098409385320602030c09300c20144062806b007626544458297030215fc3ce40c5823e024e03080df01890186028890f02aa024c0288031006e01840fb888a82ab014448780930062014407b857f1322265401f81f7132e05bc44540938126047e02888cd132a0bdc14b85ab021609e2062c0511321024e028899100a200fc48788cd07c2265a033c037000e002444940618532050c2d1868080a301440338061006e02bc0fb80cb1125019e028806100ce024c01b80ab00d6031411c8211112903160358037018a02bc0ef8886818b02bc44d409380ce014401b806100d602bc441406780a200dc030809300ce0d1419582110886051c2d180f480cf0d1401b806704a1024e0308051018a055401b832b023e024c01881ad0eba05b40ef8960823f047c1b7415580c20144062815503be24ba0aac037015e28bc44240c5806e0d5c0558067840623ea028c05100c209f403340ab86560f72028c18b048e014405540af82d60a640c083b08157250c08382fb13890146028802f04cd014601785990b560144121894480a3041401781930a8206942958381065605a413c80af01560a440aa80c500a20214014426784de0e02090c79702f20cfc1918120849f0aec16480f50636051a113c349059d062e0c5814d00c207e412189c083f30e8418f832306420cfc0a381f901e905663cb8179067e0c8c0a3815903f30b2415d82a6831701840a6838102da09f40c58067139a0bec4a2418b86522732049c1df120d01860498061031607dc06f8037007e008401880030822226448f822713a5062e04980610316037c0a682428317037c0a680030b56064c50481f9139905360178031114d035e195800306dd01861278093029a12dc163839301ae01844dd89b711220ca40c5414d849e0534049425d86fe0c520a6c14d0076000c20889ba849f))) (q (q (ReplayFast.packedGroup 6 0x96021814f04ce076c4b3802512a1010e133804313aa05344c04043868a04c4018810d01f9009e0ee80271242076c4838347123e0a0448d4027804e02ec02180fa8177009c021801f004e010c05d814f018a16a42498291051a0cfc0ed831912d1053e0ed89628177076c4b24043808602ec0a781f71136252c11689ce8177275405cc26f13b9010e05d834702c600b402181330386251c19580b90a9a0dca021c04304f60316062820113a1010e03980431291058e107816313ae06b43088287068e0fe40f1416381ee08044ed40e9868e0b3a013c02704ce03a4085c1db12a103a607d81db01d22592013c267021600ac018810d130a22241a38937004e0cf2085c267021626f44c280e913b1042e0c98a0904ce0d1c405832b059e24da012c0250215057e44b889d0412221a0acc07f1301053e01688e0829b0d0c16740ed81da25ea09fc5ab0b6a08c2081c03d03ee040a09ac273123904ce0fb88dc825300c44be410d83ee043208fc14d121904360a68088820300b4098408791c610dc46e4015853a05c40168087002903a6018810081b700b408040c58096054a059c05502a9024e01688d881170f444b1408193ba10dc4ea407393b610dc4e9401d81be0072013c54d0171007600e8073004e065c2f781dd03b60754062816909c226d44e389c112be271414b834902fd009e039801d138227140ee89c7136a009c133803b12fa020444981f711b2041c17d894281030a5c04981710be61ee2039c073021a26ec4db81dd137a076c4ae80e9128101ce086801d03aa077403981970bde076c062808113b2273c1798966810313842f781690686126430789ff04a613840cb85ef027e022c0de8081059202ca062c46f0372053a059c34309321e3430c407383ba01cc4ec81db12ce0d1401d809c80e70074086803b018a07742b980b301b6065403940b3816604fa06dc1c701b502ce01d8267032a076c059410d932207744cd834313320a044ca40978266025a07fc29902de050a07ec889130a01d44c1405780ae28e202cc7b1136d009e02c899e803b007401340ad839602b201cc055132d007600e8038817f076c4a9402783ba009c05f89b51472015c1ff89bf12f626f41c482eb01f7076c4ae40bf9472015c05f89c3017e00ec4e089c9052e03ea05fca3900ae02fc4ea83431396097c4a340bf9472015c02c80fd017e10dc4ee40fd868604341a1802701fa08bc07f40fd868603364bf825f126d02fe4a580fd139d009e0ed802712ba26d40ee89bd1472015c05dc3ff04660bc2013c1db1472015c01d80bb07a602fc0ee89c1004e271a05fc25712d502ee0ed8a3900ae02ec4b189cb0422251a05dc1dd03b628e402b8059007602fc0fb80cd068a02ec086c43701ff253412f89d0819b0f440ee80cd126a25b407ec32b021903361a1896104be24ba05fc00b06da12dc16483850eb20f443ac80bf065606ea05dc34502ea004c2a58a0905920c5c1c282b30206046c05d40bf910209d40af405780760b9c0cb805702ed02461348942811f0f440a9407f886e261a02bc07f00ae059a02ac05500b6113c08f4055889e01540288989089e047c06f808f1326076c0ee8953121e0b3c1a3899a811f113c02a826712e101f610180cc80ab264c03e8055133a243c07f898880fb04a408f405583b607740a889391336254c021c32b05e100e60ee8a3908260b8401d828b06ee076c047835d017e02441f1826b056500760ee80390dba104c170828b00fa0ddc00e81db06ba0e7c09a804300aa03f209dc21b119904ae02d899082530b84147828b067e0a4449c805f1325047e02c8990822f04a426d40fb83020802041c0310261016602c899680c70a5c0464059810601641238797014e243c19f802b026101660a88059133a09f4031899b03ba045a031c95306920c6202cc99d03be266c02c890f059a076c0d1898880b3020c0a88a3900b225c409580630015016651c805901f5046618f87ad064104561d1831f06420dd41b083eb043103ee1d18119063d01661d1850b00b2045415281e7069a0662041c997132603ec041895304fa03441a281dd03ee266c46689390656194c0e685c5005e18444b8850d04ce267207dc99303be020c0fb88cd03b62624028815112720cac07d811e82630b340a340fb83ee266c1a183130b8a27a4308810b121e04cc04b81311339025e01e83b5074e040a041c9971326020c11d89528107222c4c9808312e203ec04b88cc81f7222c14c82f70b56124c4cc4097927212dc1b6838505920562041c88b1326099c0a8808311160a640ee813b1335020e10b82c9059a243c36e800b0dba04cc01e8083095a015404b819b01f505660d28236827b0c1c0f684ac82630d0c286411f82b225c2085c2cd10e1034609880d1131601444d0843702a903460988163023e264c4ca899902160a5c31a82050686034208fc995052e03544b8811f027a00c4198890e82c726240aec05102a3267421b89968263045c0988149889e0552098c131022d04de01d8400826326544c48131121e05dc15d82c0826309642258256825707dc0a44117822e26544c88939052e00d61958034825321dc2564117822e264c4c8899507460c8419f81a7063d045e4c889931312045c094891112ee00c409889a482532654095812882630a5c08f412b83ee) (ReplayFast.packedGroup 6 0xb601683ff03ee037c04380db0269014e4a38437129900b601f8099089e0ca4044891700fa07ac01e8411000600b40fb88d68053072c12482690966039a002c005003a003c1238005003a003c02b803b00b6092c1ff81dd00520ad415d81db011601341328349010101364e5843713a100a600e800f007605cc1c7839700ee03cc0c680d5000e06ac014801b00f2059a014c07b02ca00a2011c297139500160028019111e008c4d4803f134e013448a8837089e014c01580370892234410185ab001201f407a827904ba10e415f82bd052a0e1c2e9405383ee01b406b893e804700fc4d3804d122a008c15d841912f2080c09f89aa804707dc01f89a7009a245403680231355013601d817700920b9c15d804d13520e8c1cb893f12f20cc4468810500d225e40178213010a014a034c049074625e419888d1005e24fc082839701060e140bb82bb007e269c1a680cf0186046c075855713f61e944d5404d807602d2002c88f135a0f5c00289a900b60d641d089a712f212dc468802f00d2013448a40699352016c4d383a101350136080833f0f2d002619489ae800b0c3c4d68107000a28e448a8009134e0b34091829713550026187810706e628b44bc8a3904062452002c30f020e0014004836f11a2013410d8914809b24fc00283db0592002446883d7061e041c1b7804d134e01a417b8957012e25e204dc03b0dfa093c15c409980a226fa049c093121600b44634093805e0282048c16104a9023e089827681130ca401d8462810700ec03b838f05fd01fe46b802f12f501060dd8041043e078a038c04101c206ea010c31f033e0082037c0931231017e471802d1245017622288de804b0b9c0bb8049004a045a026c03b07ed012e4a0803f128d010e4b4882b12a100e6194829705a6048c2d582c908ca1662013c02f13ed007e00f811e804b105c09e402180b6046200fc0310111007600e800e802702cc13e80d1001f003c4878013001e264c00f800f0255007e00780bf001e077400f80d51336089c4b8401f801e264c009c1dd001e243c007899b061e003c05f801f068600840078025002600f430b813b04a1004e1a1800f0025009600f800f0475007e0078149003d0086007801f004e00fc0ed860904ce25cc1678954803f003c01c401392e201c44ce400f83ba004c007805b03b60452007c00f01ba003c009801f12420d24010891b023e085200fc05b122d003e0ee801301aa01340218013001e007c012833f06420e5c19f831d0646076c4b3804b12ca2584164827f094a0a0c2f9842f08ea1f5c2364025803e013400981db12ce076c012896103fa1862026c043003e004c026833f06920c74190898513ba0c8c1c2820301de083430681fb038a071c4ec848d096a054a026c01f059e26144bf80bd1305010e0098043001d012e0928960804b076c4b2858112c1003e007801f002600941ac83a30642076c4b1833f028a16cc0474025801e076c4b1800f003e004c0ed802512a2090c4b4402582f21e5c191833f03b603044b0400f83ba004c06a800f003e27544c282cd00620c144e7400f803e004c00780d50692009414282cf130100961a489870106275a00fc01300b6076c4ae8013003e004c012804b01aa016c4df897b0062080c30d89b7137612940f1805d0099012e247804383b6016c1d0811900de13a40c440258026010c012801f00250096025801300b60ffc24780b1004a0e8c01e831f00de0c8c0ff82b28097004c02181dd001f02c402d83a1014e05e43cb811900560c8c00781088087016c07d401f80b6007a012c05b07fe03b200fc1dd1379004e00980250026010c009801f02960d244e280bd1381007e0098919003e004c021c1db12bd007e009801f004a012c4e183110b66010a025c267138602942da8310803f004c00f8025138a270c4da83d31392060c0c7857502d20242021c2011391007e009801f004b07744e3401f8026099c4e28129136a270c052818301ee012c4e04013802602ec0098025003e017c03f8343008601c404e803d0215017e02f807f83b607744b3405f80860d0c03880cd007a02ac4a4404383b625a200fc013068a007c18185cb00fe000a00fc013003e00ac13689cc803f000c2e5821d0ca5004e009803f122e004c01f80fb03ba00fc4de803f01d225ec01e801f005a235c0fb889113760ca42088543015a2502012c01303b6009402f804280ff00ac04e40438086241a02fc1dd004f076c1338099004e25444b382030686172c2d08964804f099c2558345004e261440e805f005602744c1405f868a073414381ef028e0c9c1928293059602a2013c203029a16d404d89ce804b00fc48b803f04ce07740ed89bd12f62574018801f868e08cc0e64013804a009c00981dd026a248405181ae8027077401280270026007c4ea8981068600f403f802d0266225c14c805f128d01fe1a1800304a1007e101803100fe172c0f2812f129d004e0138025002602e401680c50686007a062c2cd050a278c20188e28173009c0128131068602e2009c0b10026031401689d50266057c03a89d2818b000c2e583df0ca501fe1c489d680270d141668131005600c40098345016209f44f1838505720adc2b382bb05da11841f9810302bd004e166807f002500960ee8027004a02ee06e804392360a5c136802b03d1)) (q (ReplayFast.packedGroup 6 0x2c00488d9138205b41c080df001a076412a80470f550026004800f065600d2007c007001e019a004c009001f001c00e802d0017003c005893e801f001c4d4400d9282001c4da800b865600c2004c1f71105001e003801f001d001e005805b000e26ac00989ae800f0034003803703b600bc01380090046157c4e8803912c1003600781dd001a273a007c007001600244d5400b801600360048006801726540168895001607dc46d400b81aa00344bf400780b6001c06a8016800f016c0038991005a2244035800b005203544bd400781aa009400d800f03b600cc00381dd00420b1c1b681cf03aa0e3c04a803d089a043c0e08338807b00dc05b80d90389001e0ee803703b6003c03580330bde065c0e78007004205f41cd81bf0fae11ba00dc0d500b6005e03f8004800f17bc0cb800703aa06c419c801b0499000e00b806f000500e61a4850c806f001401580a68027269c00985a904c224fa000c00100c900d6000807080630004020402f80020232016c001036500a60008258804f00040ba402580b6269a00cc0010069005e0008182802b00040f840138002054a008c00109e603240dd400d8002009a005c00b001e2452005c05b122e004c030891a80130004031400583c6000600a8019003e00340088001005600240024001802a000414c80190022007c006800b000607a42d5895b05a62562008c019003e00fc00689a70032007c00689a90002048400c801f001a00040088015002e049c4d440158032007c01f8014802f005c0008019003e004414c81e8802f006400b801f80ae003a00cc00d0016000400c83d70116007402d81dd07fe0a6402980450101006600c801d048e003a00cc00d04ce000400c89a900b6091c0658093024e269a00cc00d00020064015803b006e06b4009891511a2149421f89aa803300341338979002e0004006800903e60dbc06989a700060b842144017801a002c4ab4015801a269a008c00d07ae00fc0058957134e00544bc801700da2454173804904320e1400889a8802f00341b682c7096e0b2420c83850eb226a200ac00d005e10a419888d080230034005800112ae11544d3400d801a006400a88fb1282005c01d8010801b0054005892f003e000400b816b002a03540068936803f005400c8941002e00044a18345025a251200cc051002a00fc02940179272005600a815d002a005c009805500020cc4024817702aa233415d8143047200bc4c983a312e1005e0058952802b0054005801700a200040b5895f12d200644b24017802a00040b58051002e0f4c01f89b50482271200bc001018e05ac088805100e60004063816b022200fc4dd8017139900661968028802b035402d800102d601441c0802b002200b41ff4011815e0002006c0310701002e005803b001e002c01d8013001a002c01b802512f2234449f8337135d0036005803b00260004015801080170054005800d056e009400e8385056a0b240bb803f089e00040098019007200c409481eb003e24da01cc0011232245c47d801f8532141a00cc04d0032000406b82211369006600080ff0095003600a800b02ee027c1a682b505c60094079811c8017000400682c70032002c51c4019802a0b1c012801f057600040a1803f027201640004015802a00e41ff805b07a600940ac8019026a00c4001841100e500e600080150032003c0a880af07ad006600a80250002006402d83ff053200e415d82c704ee16ac0ac82f7010d00e600a80010032016c1ff82b5056e03c416480e3046a0d343f14019802a0094000803d05760b1400e83d702a205ac00c83ff040e00e41d440198032000201ec01507a6000415a865d05920ffc11a832900e500e616e8140802b00e401d800f007200ec009800100a200dc01d88d1122a00544d54039807200f4021404d809a0002021c0a7003a12dc1c28025008501364bc89a7085203fa021c051135225e4083842904b900f602880a7003a0db417089a9134e041c00240398002003411f402584ce00940a881db07ae03541e9804d000205ac0398001053a06dc0ef8080804b00f400080250026003c06a8043007226ac4d489af02e2074c0ef89b08073000401c89cd138201d40ef89ce808700fc00089a7136a26ec4db832901f2077c4de402580020034198802480330a6404740058316000600280510002016c00280d5008600640098991132a25c4198804f027d00660008019112a273406a897f03ee236c19b8944803300040028043089e035402d801902da0a5c09f82830aea14642f9815704e210cc2ee81848087013402d83ff00c2054201cc16d012100b622789b7003307ac0b6838100fe00c419889168003001400089c9128610dc1118993138a041c0e580e5138100060008151002604dc49c4001800a000444c8019007a00ec4a4832b1306276c03e891e80332524195836f00e604dc0fb805d0b31000600c80050002092c01f8891000a00e444a4001805a01a4044804303ee01e4015805f013a0d0c03b802b082215d4194815b00f61db4023800080f70ca41c284b3056e1edc15d853680f301a4021844f0652166412e80f50b9616ac30683ad0b421014249832f06a60d04149859d00ee1edc25985d480ef072c0ef894a808700e41948077005600f42cc85cb0606010a03bc09d068a2582034c0390099) (ReplayFast.packedGroup 1 0xc000899512720cac00c8015052e0032001c007132600060028007003a002c00180011289000e001832b00560042001c0070012000c003803b003a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17045 : (runProg 6 (evenMask 217) (s17045,get4 s17045 0) p17045).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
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
  intro h2 h3 h9 h21 h34 h50 h51 h57 h67 h73 h74 h85 h89 h91 h98 h101 h115 h118 h121
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u27 := (R u91 Z1360 91)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u118 (R u113 (R u101 Z2713 101) 113) 118)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u114 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117) u121 121)
  have u116 := (R u118 (R u114 (R u113 Z2549 113) 114) 118)
  have u122 := (R u118 (R u114 (R u113 Z2553 113) 114) 118)
  have u82 := (R u118 (R u114 (R u113 Z2555 113) 114) 118)
  have good : Claims4 f s17045 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z6186 u21 21) u74 74) u85 85),(R u1 Z13 1),(R u1 Z13 1)⟩,(R Z1489 u25 25),(R u48 Z2466 48),Z3830⟩,⟨⟨(R Z351 u67 67),(R Z6748 u74 74),(R Z351 u67 67),(R Z351 u67 67)⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),Z2958,Z4792⟩,⟨⟨(R Z669 u73 73),(R (R Z7050 u74 74) u122 122),(R Z669 u73 73),(R Z669 u73 73)⟩,(R u112 Z2064 112),(R u112 (R u96 Z3309 96) 112),Z5173⟩,⟨⟨Z1107,(R (R Z7430 u21 21) u85 85),Z1107,Z1107⟩,(R u112 Z2281 112),Z3506,Z5712⟩⟩,⟨⟨⟨Z186,Z6322,Z186,Z186⟩,(R u96 Z1547 96),(R u112 Z2487 112),Z3868⟩,⟨⟨Z471,(R Z6884 u74 74),Z471,Z471⟩,Z1853,(R u91 Z3044 91),Z4945⟩,⟨⟨Z737,(R (R Z7116 u21 21) u85 85),Z737,Z737⟩,(R (R (R Z2135 u73 73) u97 97) u121 121),Z3339,Z5234⟩,⟨⟨Z1199,(R Z7538 u82 82),Z1199,Z1199⟩,(R u101 Z2338 101),Z3620,Z5787⟩⟩,⟨⟨⟨Z249,(R (R Z6465 u21 21) u85 85),Z249,Z249⟩,(R u96 Z1602 96),(R u118 Z2774 118),Z4201⟩,⟨⟨(R u91 Z557 91),(R Z6929 u122 122),(R u91 Z557 91),(R u91 Z557 91)⟩,(R (R Z1948 u37 37) u54 54),Z3134,Z5064⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R (R Z7229 u21 21) u74 74) u85 85),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2200,Z3417,Z5303⟩,⟨⟨(R u96 Z1247 96),(R (R (R Z7667 u21 21) u85 85) u116 116),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u112 Z2376 112),Z3684,(R Z5962 u74 74)⟩⟩,⟨⟨⟨Z296,(R Z6580 u116 116),Z296,Z296⟩,(R u96 Z1647 96),Z2807,Z4645⟩,⟨⟨Z632,(R (R Z6980 u21 21) u85 85),Z632,Z632⟩,(R u101 Z2016 101),Z3211,Z5105⟩,⟨⟨(R (R (R Z960 u3 3) u27 27) u51 51),(R (R (R Z7337 u21 21) u85 85) u116 116),(R (R (R Z960 u3 3) u27 27) u51 51),(R (R (R Z960 u3 3) u27 27) u51 51)⟩,Z2240,Z3454,Z5402⟩,⟨(R u91 Z1411 91),(R u48 Z2411 48),Z3765,(R Z6089 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z6218 u74 74),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u89 Z1511 89),(R u112 Z2473 112),Z3847⟩,⟨⟨Z357,(R (R Z6781 u21 21) u85 85),Z357,Z357⟩,(R (R Z1812 u97 97) u115 115),(R (R Z2967 u50 50) u57 57),Z4861⟩,⟨⟨Z678,(R Z7068 u82 82),Z678,Z678⟩,(R u112 Z2073 112),Z3319,Z5185⟩,⟨⟨(R u118 Z1137 118),(R (R (R Z7489 u21 21) u82 82) u85 85),(R u118 Z1137 118),(R u118 Z1137 118)⟩,Z2314,Z3530,Z5744⟩⟩,⟨⟨⟨(R Z192 u67 67),(R (R (R Z6354 u21 21) u82 82) u85 85),(R Z192 u67 67),(R Z192 u67 67)⟩,(R u96 Z1557 96),Z2646,Z3875⟩,⟨⟨(R (R Z480 u2 2) u9 9),(R Z6898 u122 122),(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,(R (R Z1870 u98 98) u116 116),(R (R Z3104 u116 116) u122 122),Z4981⟩,⟨⟨Z741,(R Z7167 u122 122),Z741,Z741⟩,(R u34 Z2144 34),Z3372,Z5260⟩,⟨⟨(R u32 Z1212 32),(R (R Z7571 u21 21) u85 85),(R u32 Z1212 32),(R u32 Z1212 32)⟩,Z2344,Z3639,Z5834⟩⟩,⟨⟨⟨Z261,(R (R (R Z6472 u21 21) u85 85) u116 116),Z261,Z261⟩,(R u96 Z1606 96),(R u118 (R u114 Z2778 114) 118),Z4249⟩,⟨⟨Z588,(R (R Z6934 u21 21) u85 85),Z588,Z588⟩,Z1977,(R (R Z3153 u117 117) u121 121),Z5069⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R (R (R Z7235 u21 21) u74 74) u85 85) u122 122),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z2209,Z3425,Z5309⟩,⟨⟨Z1321,(R (R Z7672 u21 21) u85 85),Z1321,Z1321⟩,(R u112 Z2386 112),Z3704,Z5980⟩⟩,⟨⟨⟨Z302,(R Z6630 u116 116),Z302,Z302⟩,(R u96 Z1651 96),Z2823,Z4734⟩,⟨⟨(R Z639 u9 9),(R Z7006 u122 122),(R Z639 u9 9),(R Z639 u9 9)⟩,Z2020,Z3251,Z5139⟩,⟨⟨Z989,(R (R Z7342 u21 21) u85 85),Z989,Z989⟩,(R u48 Z2249 48),Z3462,Z5543⟩,⟨(R u32 Z1432 32),(R u112 Z2431 112),Z3773,Z6110⟩⟩⟩,⟨⟨⟨⟨Z159,(R (R Z6246 u21 21) u85 85),Z159,Z159⟩,(R u32 Z1522 32),(R u112 Z2477 112),Z3852⟩,⟨⟨Z378,(R (R Z6820 u21 21) u85 85),Z378,Z378⟩,Z1818,Z3005,Z4911⟩,⟨⟨Z695,(R Z7091 u82 82),Z695,Z695⟩,(R (R Z2105 u9 9) u33 33),Z3324,Z5198⟩,⟨⟨Z1167,(R (R (R Z7503 u21 21) u82 82) u85 85),Z1167,Z1167⟩,Z2328,Z3536,Z5762⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z6386 u82 82),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u32 Z1574 32),(R (R Z2650 u50 50) u51 51),Z3879⟩,⟨⟨Z512,(R Z6908 u74 74),Z512,Z512⟩,(R (R u101 (R Z1918 u97 97) 101) u117 117),Z3109,Z5014⟩,⟨⟨Z749,(R Z7179 u74 74),Z749,Z749⟩,(R u34 Z2154 34),Z3393,Z5264⟩,⟨⟨(R u32 Z1221 32),(R (R Z7576 u21 21) u85 85),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2352 48),Z3647,Z5851⟩⟩,⟨⟨⟨(R Z268 u2 2),(R (R (R Z6484 u21 21) u85 85) u122 122),(R Z268 u2 2),(R Z268 u2 2)⟩,(R u32 Z1628 32),Z2789,Z4389⟩,⟨⟨(R Z614 u74 74),(R (R Z6959 u21 21) u85 85),(R Z614 u74 74),(R Z614 u74 74)⟩,(R Z1999 u37 37),(R (R Z3157 u117 117) u121 121),Z5077⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7295 u21 21) u85 85),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2229,Z3434,Z5363⟩,⟨⟨(R u91 (R u89 Z1389 89) 91),(R (R (R Z7677 u21 21) u85 85) u116 116),(R u91 (R u89 Z1389 89) 91),(R u91 (R u89 Z1389 89) 91)⟩,(R u48 Z2402 48),Z3756,Z5996⟩⟩,⟨⟨⟨Z310,(R Z6668 u116 116),Z310,Z310⟩,(R u96 Z1656 96),(R (R Z2836 u115 115) u117 117),Z4758⟩,⟨⟨Z652,Z7020,Z652,Z652⟩,(R u48 Z2035 48),Z3262,Z5144⟩,⟨⟨Z1005,(R (R (R Z7399 u21 21) u82 82) u85 85),Z1005,Z1005⟩,(R u48 Z2260 48),Z3493,Z5569⟩,⟨(R u96 (R u91 Z1446 91) 96),(R u112 Z2435 112),Z3797,(R (R Z6124 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨Z178,(R (R Z6301 u21 21) u85 85),Z178,Z178⟩,(R u32 Z1532 32),(R u112 Z2482 112),Z3856⟩,⟨⟨Z386,(R (R (R Z6826 u21 21) u85 85) u122 122),Z386,Z386⟩,(R u34 Z1822 34),(R (R (R Z3025 u27 27) u51 51) u57 57),Z4926⟩,⟨⟨(R Z723 u74 74),(R (R Z7111 u21 21) u85 85),(R Z723 u74 74),(R Z723 u74 74)⟩,Z2110,Z3328,Z5217⟩,⟨⟨(R Z1195 u85 85),(R (R (R (R Z7509 u21 21) u82 82) u85 85) u122 122),(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2333,Z3616,Z5770⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z6404 u21 21) u85 85),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u32 Z1581 32),(R (R (R Z2705 u21 21) u37 37) u54 54),Z3886⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u27 27),Z6923,(R (R (R Z536 u3 3) u9 9) u27 27),(R (R (R Z536 u3 3) u9 9) u27 27)⟩,(R (R u101 (R Z1923 u97 97) 101) u117 117),Z3119,Z5058⟩,⟨⟨Z773,(R (R (R (R Z7203 u21 21) u74 74) u82 82) u85 85),Z773,Z773⟩,(R (R (R Z2186 u74 74) u98 98) u122 122),Z3399,Z5272⟩,⟨⟨(R u96 Z1236 96),(R (R Z7656 u21 21) u85 85),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2362 48),Z3675,Z5871⟩⟩,⟨⟨⟨Z291,(R (R Z6490 u21 21) u85 85),Z291,Z291⟩,(R u32 Z1642 32),Z2796,Z4541⟩,⟨⟨Z620,(R (R Z6975 u21 21) u85 85),Z620,Z620⟩,(R u101 Z2007 101),(R Z3182 u54 54),Z5091⟩,⟨⟨(R (R Z907 u2 2) u50 50),(R Z7326 u116 116),(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,Z2236,Z3445,Z5379⟩,⟨⟨(R u91 (R u89 Z1399 89) 91),(R (R (R Z7685 u21 21) u85 85) u122 122),(R u91 (R u89 Z1399 89) 91),(R u91 (R u89 Z1399 89) 91)⟩,(R u48 Z2406 48),Z3761,Z6042⟩⟩,⟨⟨⟨Z336,(R (R Z6719 u21 21) u85 85),Z336,Z336⟩,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R Z2866 u54 54),Z4775⟩,⟨⟨Z664,(R (R Z7039 u74 74) u82 82),Z664,Z664⟩,(R u48 Z2048 48),(R u48 (R u32 Z3283 32) 48),Z5148⟩,⟨⟨(R (R Z1037 u82 82) u116 116),(R (R Z7411 u21 21) u85 85),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,(R u112 Z2274 112),Z3500,Z5603⟩,⟨(R u96 Z1457 96),(R u48 Z2457 48),Z3806,(R Z6176 u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R (R Z6188 u21 21) u74 74) u85 85),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,(R u89 Z1498 89),(R u48 Z2468 48),Z3831⟩,⟨⟨(R Z352 u67 67),(R (R (R Z6752 u21 21) u74 74) u85 85),(R Z352 u67 67),(R Z352 u67 67)⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),Z2959,Z4819⟩,⟨⟨(R Z670 u73 73),(R Z7051 u74 74),(R Z670 u73 73),(R Z670 u73 73)⟩,(R u112 Z2065 112),(R u112 (R u96 Z3310 96) 112),Z5178⟩,⟨⟨(R (R Z1117 u21 21) u54 54),(R (R (R Z7431 u21 21) u85 85) u122 122),(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,(R u112 Z2285 112),Z3510,Z5720⟩⟩,⟨⟨⟨(R Z188 u67 67),(R Z6326 u116 116),(R Z188 u67 67),(R Z188 u67 67)⟩,(R u96 Z1548 96),(R u49 Z2501 49),Z3869⟩,⟨⟨Z472,(R Z6887 u82 82),Z472,Z472⟩,(R (R Z1865 u98 98) u116 116),(R (R Z3046 u115 115) u121 121),Z4956⟩,⟨⟨Z738,(R (R Z7117 u21 21) u85 85),Z738,Z738⟩,Z2136,Z3351,Z5237⟩,⟨⟨(R Z1200 u85 85),(R (R Z7549 u82 82) u122 122),(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u101 Z2339 101),Z3632,Z5815⟩⟩,⟨⟨⟨Z251,(R (R Z6466 u21 21) u85 85),Z251,Z251⟩,(R u96 (R u91 Z1603 91) 96),(R u118 Z2775 118),Z4221⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z6930,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,(R u118 (R u101 Z1953 101) 118),Z3141,Z5065⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R (R Z7231 u21 21) u74 74) u85 85),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2203,Z3420,Z5304⟩,⟨⟨(R u91 (R u89 Z1281 89) 91),(R (R Z7669 u21 21) u85 85),(R u91 (R u89 Z1281 89) 91),(R u91 (R u89 Z1281 89) 91)⟩,(R u112 Z2377 112),Z3697,Z5970⟩⟩,⟨⟨⟨Z297,Z6588,Z297,Z297⟩,(R u96 Z1648 96),(R Z2813 u51 51),Z4717⟩,⟨⟨Z633,(R (R Z6981 u21 21) u85 85),Z633,Z633⟩,(R u101 Z2017 101),Z3222,Z5110⟩,⟨⟨(R (R (R Z962 u3 3) u27 27) u51 51),(R (R Z7339 u21 21) u85 85),(R (R (R Z962 u3 3) u27 27) u51 51),(R (R (R Z962 u3 3) u27 27) u51 51)⟩,Z2241,Z3455,Z5414⟩,⟨(R u32 Z1426 32),(R u112 Z2428 112),Z3767,(R Z6092 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),(R (R Z6224 u74 74) u122 122),(R (R (R Z87 u74 74) u82 82) u98 98),(R (R (R Z87 u74 74) u82 82) u98 98)⟩,(R Z1516 u85 85),(R u112 Z2474 112),Z3848⟩,⟨⟨Z366,(R (R (R Z6794 u21 21) u82 82) u85 85),Z366,Z366⟩,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z2970 u50 50) u57 57),Z4900⟩,⟨⟨Z679,Z7069,Z679,Z679⟩,(R u112 Z2074 112),Z3320,Z5186⟩,⟨⟨(R u118 Z1141 118),(R Z7492 u82 82),(R u118 Z1141 118),(R u118 Z1141 118)⟩,(R Z2316 u37 37),Z3531,Z5745⟩⟩,⟨⟨⟨Z194,(R (R (R Z6356 u21 21) u82 82) u85 85),Z194,Z194⟩,(R u96 Z1558 96),Z2647,Z3876⟩,⟨⟨(R (R Z481 u2 2) u9 9),(R Z6901 u74 74),(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,(R u101 Z1899 101),Z3105,Z5002⟩,⟨⟨Z742,(R Z7170 u122 122),Z742,Z742⟩,(R u34 Z2145 34),Z3375,Z5261⟩,⟨⟨(R u32 Z1215 32),(R (R (R Z7572 u21 21) u85 85) u116 116),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u48 Z2349 48),Z3641,Z5836⟩⟩,⟨⟨⟨Z262,(R (R Z6478 u21 21) u85 85),Z262,Z262⟩,(R u96 Z1607 96),(R u118 Z2780 118),Z4301⟩,⟨⟨Z590,(R Z6943 u122 122),Z590,Z590⟩,Z1995,(R Z3154 u121 121),Z5070⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R (R Z7236 u21 21) u74 74) u85 85),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z2217,Z3427,Z5330⟩,⟨⟨Z1327,(R (R (R Z7674 u21 21) u85 85) u116 116),Z1327,Z1327⟩,(R u112 Z2387 112),Z3706,(R (R Z5981 u21 21) u85 85)⟩⟩,⟨⟨⟨Z303,(R Z6632 u116 116),Z303,Z303⟩,(R u96 Z1653 96),Z2833,Z4741⟩,⟨⟨(R Z640 u9 9),Z7007,(R Z640 u9 9),(R Z640 u9 9)⟩,Z2021,Z3258,Z5140⟩,⟨⟨Z992,(R Z7377 u116 116),Z992,Z992⟩,(R u48 Z2253 48),Z3465,Z5547⟩,⟨(R u96 (R u91 Z1440 91) 96),(R u112 Z2432 112),Z3774,(R Z6114 u82 82)⟩⟩⟩,⟨⟨⟨⟨Z161,Z6290,Z161,Z161⟩,(R u32 Z1523 32),(R u112 Z2479 112),Z3853⟩,⟨⟨Z379,(R (R Z6822 u21 21) u85 85),Z379,Z379⟩,(R u34 Z1819 34),(R (R Z3020 u51 51) u57 57),Z4916⟩,⟨⟨Z697,(R (R Z7092 u82 82) u122 122),Z697,Z697⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3325,Z5203⟩,⟨⟨(R Z1170 u21 21),(R (R (R Z7505 u21 21) u82 82) u85 85),(R Z1170 u21 21),(R Z1170 u21 21)⟩,(R u101 Z2329 101),Z3589,Z5764⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z6401 u21 21) u85 85),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u32 Z1575 32),(R (R Z2651 u50 50) u51 51),Z3880⟩,⟨⟨Z519,(R Z6910 u74 74),Z519,Z519⟩,(R u101 (R Z1919 u97 97) 101),Z3113,Z5020⟩,⟨⟨Z761,(R Z7181 u74 74),Z761,Z761⟩,(R u34 Z2156 34),Z3394,Z5265⟩,⟨⟨(R u96 Z1229 96),(R (R Z7577 u21 21) u85 85),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u48 Z2359 48),Z3649,Z5859⟩⟩,⟨⟨⟨(R Z269 u2 2),(R (R Z6486 u21 21) u85 85),(R Z269 u2 2),(R Z269 u2 2)⟩,(R u32 Z1629 32),Z2790,Z4405⟩,⟨⟨Z616,Z6964,Z616,Z616⟩,Z2002,Z3158,Z5078⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z7308 u21 21) u82 82) u85 85),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2230,Z3437,Z5368⟩,⟨⟨(R u91 (R u89 Z1390 89) 91),(R (R (R Z7682 u21 21) u85 85) u122 122),(R u91 (R u89 Z1390 89) 91),(R u91 (R u89 Z1390 89) 91)⟩,(R u48 Z2403 48),Z3758,(R Z6008 u116 116)⟩⟩,⟨⟨⟨Z320,(R Z6672 u116 116),Z320,Z320⟩,(R u96 Z1657 96),(R (R Z2839 u115 115) u117 117),Z4763⟩,⟨⟨Z654,(R Z7031 u122 122),Z654,Z654⟩,(R u48 Z2039 48),Z3264,Z5145⟩,⟨⟨Z1010,(R Z7402 u82 82),Z1010,Z1010⟩,(R u48 Z2261 48),Z3495,Z5581⟩,⟨(R u96 Z1450 96),(R u112 Z2436 112),Z3799,Z6142⟩⟩⟩,⟨⟨⟨⟨Z179,(R (R Z6302 u21 21) u85 85),Z179,Z179⟩,(R u32 Z1533 32),(R u112 Z2483 112),Z3857⟩,⟨⟨Z403,(R (R Z6827 u21 21) u85 85),Z403,Z403⟩,Z1828,Z3031,Z4927⟩,⟨⟨Z724,(R (R (R Z7112 u21 21) u85 85) u116 116),Z724,Z724⟩,(R (R Z2130 u97 97) u121 121),Z3331,Z5224⟩,⟨⟨(R Z1196 u85 85),(R (R (R Z7510 u21 21) u82 82) u85 85),(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2334,Z3617,Z5771⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R Z6428 u116 116),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,(R u32 Z1582 32),(R u118 (R u114 Z2771 114) 118),Z4033⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u27 27),Z6925,(R (R (R Z538 u3 3) u9 9) u27 27),(R (R (R Z538 u3 3) u9 9) u27 27)⟩,Z1924,Z3120,Z5059⟩,⟨⟨Z774,(R (R Z7208 u74 74) u82 82),Z774,Z774⟩,(R (R (R Z2187 u74 74) u98 98) u122 122),Z3412,Z5280⟩,⟨⟨(R u96 Z1238 96),(R (R (R Z7657 u21 21) u85 85) u122 122),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2363 48),Z3677,Z5879⟩⟩,⟨⟨⟨Z292,(R (R Z6492 u21 21) u85 85),Z292,Z292⟩,(R u96 Z1643 96),Z2797,Z4585⟩,⟨⟨Z621,(R (R (R Z6976 u21 21) u85 85) u116 116),Z621,Z621⟩,Z2009,(R Z3184 u54 54),Z5097⟩,⟨⟨(R (R Z908 u2 2) u50 50),(R Z7329 u122 122),(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,Z2237,Z3446,Z5380⟩,⟨⟨(R u91 (R u89 Z1400 89) 91),(R (R (R Z7686 u21 21) u85 85) u122 122),(R u91 (R u89 Z1400 89) 91),(R u91 (R u89 Z1400 89) 91)⟩,(R u48 Z2407 48),Z3762,Z6044⟩⟩,⟨⟨⟨(R Z347 u67 67),Z6724,(R Z347 u67 67),(R Z347 u67 67)⟩,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R u118 Z2869 118),Z4779⟩,⟨⟨(R Z665 u73 73),(R (R (R Z7041 u21 21) u74 74) u85 85),(R Z665 u73 73),(R Z665 u73 73)⟩,(R u48 Z2050 48),(R u48 (R u32 Z3284 32) 48),Z5152⟩,⟨⟨(R Z1040 u116 116),(R (R Z7425 u21 21) u85 85),(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u112 Z2275 112),Z3501,Z5624⟩,⟨Z1466,(R u48 Z2458 48),Z3821,(R (R Z6178 u74 74) u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z6198 u74 74),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u89 Z1499 89),(R u48 Z2471 48),Z3832⟩,⟨⟨Z353,(R Z6762 u74 74),Z353,Z353⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),Z2962,Z4854⟩,⟨⟨Z676,(R Z7052 u74 74),Z676,Z676⟩,(R u112 Z2067 112),Z3317,Z5183⟩,⟨⟨(R (R Z1119 u21 21) u54 54),(R (R Z7432 u21 21) u85 85),(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,Z2295,Z3527,Z5733⟩⟩,⟨⟨⟨(R Z189 u67 67),Z6348,(R Z189 u67 67),(R Z189 u67 67)⟩,(R u96 Z1549 96),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z3873⟩,⟨⟨Z475,Z6888,Z475,Z475⟩,(R Z1866 u98 98),Z3054,Z4972⟩,⟨⟨Z739,(R Z7155 u122 122),Z739,Z739⟩,(R u34 Z2138 34),Z3352,Z5258⟩,⟨⟨(R u32 Z1203 32),(R (R Z7553 u82 82) u116 116),(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2340,Z3633,Z5816⟩⟩,⟨⟨⟨Z256,(R (R Z6468 u21 21) u85 85),Z256,Z256⟩,(R u96 (R u91 Z1604 91) 96),(R u118 Z2776 118),Z4237⟩,⟨⟨Z565,(R Z6932 u82 82),Z565,Z565⟩,(R u118 (R u101 Z1958 101) 118),Z3147,Z5067⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R (R (R Z7232 u21 21) u74 74) u85 85) u116 116),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z2204,Z3422,Z5305⟩,⟨⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R (R Z7670 u21 21) u85 85) u122 122),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,(R u112 Z2378 112),Z3699,(R Z5974 u82 82)⟩⟩,⟨⟨⟨Z299,Z6596,Z299,Z299⟩,(R u96 Z1649 96),Z2821,Z4725⟩,⟨⟨Z634,Z7002,Z634,Z634⟩,(R u101 Z2018 101),Z3234,Z5116⟩,⟨⟨(R u91 Z967 91),(R (R (R Z7340 u21 21) u85 85) u122 122),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u48 Z2243 48),Z3456,Z5459⟩,⟨(R u32 Z1430 32),(R u112 Z2429 112),Z3769,(R Z6102 u74 74)⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z6238 u82 82),Z141,Z141⟩,Z1519,(R u112 Z2475 112),Z3849⟩,⟨⟨Z374,(R (R Z6800 u82 82) u116 116),Z374,Z374⟩,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z2971 u50 50) u57 57),Z4904⟩,⟨⟨Z680,(R (R Z7070 u21 21) u85 85),Z680,Z680⟩,(R u112 Z2076 112),Z3321,Z5189⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z7497 u82 82),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,(R Z2319 u37 37),Z3533,Z5746⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z6378 u82 82) u116 116),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u96 Z1559 96),Z2648,Z3877⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R Z6902 u74 74),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,(R u101 Z1901 101),Z3107,Z5007⟩,⟨⟨Z746,(R Z7171 u122 122),Z746,Z746⟩,Z2146,Z3385,Z5262⟩,⟨⟨(R u32 Z1216 32),(R (R Z7574 u21 21) u85 85),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u48 Z2350 48),Z3642,Z5847⟩⟩,⟨⟨⟨Z263,(R (R Z6480 u21 21) u85 85),Z263,Z263⟩,(R u96 Z1608 96),(R u118 (R Z2784 u117 117) 118),Z4309⟩,⟨⟨Z591,(R (R (R Z6947 u21 21) u82 82) u85 85),Z591,Z591⟩,Z1996,(R Z3155 u117 117),Z5071⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R (R Z7237 u21 21) u74 74) u85 85),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z2219,Z3430,Z5333⟩,⟨⟨(R (R (R Z1359 u74 74) u82 82) u122 122),(R (R (R (R Z7675 u21 21) u85 85) u116 116) u122 122),(R (R (R Z1359 u74 74) u82 82) u122 122),(R (R (R Z1359 u74 74) u82 82) u122 122)⟩,(R u112 Z2389 112),Z3733,(R (R Z5982 u21 21) u85 85)⟩⟩,⟨⟨⟨Z308,Z6640,Z308,Z308⟩,(R u96 Z1654 96),(R (R Z2834 u115 115) u117 117),Z4751⟩,⟨⟨(R Z643 u9 9),(R Z7016 u116 116),(R Z643 u9 9),(R Z643 u9 9)⟩,Z2028,Z3260,Z5141⟩,⟨⟨Z993,(R Z7386 u116 116),Z993,Z993⟩,(R u48 Z2254 48),Z3488,Z5550⟩,⟨(R u96 (R u91 Z1444 91) 96),(R u112 Z2433 112),Z3793,(R (R Z6121 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z6294 u82 82),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R u32 Z1530 32),(R u112 Z2480 112),Z3854⟩,⟨⟨Z380,(R (R (R Z6823 u21 21) u85 85) u116 116),Z380,Z380⟩,(R u34 Z1820 34),(R (R (R Z3021 u27 27) u51 51) u57 57),Z4919⟩,⟨⟨Z706,(R (R Z7095 u21 21) u85 85),Z706,Z706⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3326,Z5211⟩,⟨⟨Z1180,(R (R (R (R Z7506 u21 21) u82 82) u85 85) u116 116),Z1180,Z1180⟩,(R u101 Z2330 101),Z3613,Z5767⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z6402 u21 21) u85 85),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u32 Z1576 32),(R (R Z2652 u50 50) u51 51),Z3881⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u27 27),(R (R Z6914 u74 74) u122 122),(R (R (R Z533 u3 3) u9 9) u27 27),(R (R (R Z533 u3 3) u9 9) u27 27)⟩,(R (R u101 (R Z1920 u97 97) 101) u117 117),Z3114,Z5053⟩,⟨⟨Z765,(R Z7186 u74 74),Z765,Z765⟩,(R (R Z2183 u98 98) u122 122),Z3395,Z5266⟩,⟨⟨(R u96 Z1232 96),(R (R Z7653 u21 21) u85 85),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u48 Z2360 48),Z3651,Z5865⟩⟩,⟨⟨⟨Z284,(R (R Z6488 u21 21) u85 85),Z284,Z284⟩,(R u32 Z1632 32),Z2791,Z4409⟩,⟨⟨(R Z617 u74 74),(R Z6968 u122 122),(R Z617 u74 74),(R Z617 u74 74)⟩,(R u101 Z2004 101),Z3164,Z5081⟩,⟨⟨Z894,(R Z7311 u82 82),Z894,Z894⟩,Z2233,Z3439,Z5375⟩,⟨⟨(R u91 (R u89 Z1397 89) 91),(R (R Z7683 u21 21) u85 85),(R u91 (R u89 Z1397 89) 91),(R u91 (R u89 Z1397 89) 91)⟩,(R u48 Z2404 48),Z3759,Z6014⟩⟩,⟨⟨⟨(R Z326 u3 3),(R Z6692 u122 122),(R Z326 u3 3),(R Z326 u3 3)⟩,(R u96 Z1658 96),Z2840,Z4769⟩,⟨⟨Z658,(R Z7034 u122 122),Z658,Z658⟩,(R u48 Z2044 48),(R u48 (R u32 Z3274 32) 48),Z5146⟩,⟨⟨Z1021,(R (R Z7405 u82 82) u116 116),Z1021,Z1021⟩,(R u112 Z2269 112),Z3496,Z5584⟩,⟨(R u96 Z1451 96),(R u112 Z2437 112),Z3800,(R Z6158 u122 122)⟩⟩⟩,⟨⟨⟨⟨Z180,(R (R Z6303 u21 21) u85 85),Z180,Z180⟩,(R u32 Z1534 32),(R u112 Z2484 112),Z3861⟩,⟨⟨Z404,(R (R Z6828 u21 21) u85 85),Z404,Z404⟩,(R u34 Z1834 34),(R u91 Z3032 91),Z4932⟩,⟨⟨Z735,(R (R Z7114 u21 21) u85 85),Z735,Z735⟩,(R (R (R Z2133 u73 73) u97 97) u121 121),Z3335,Z5228⟩,⟨⟨(R Z1197 u85 85),(R (R (R Z7511 u21 21) u82 82) u85 85),(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u101 Z2335 101),Z3618,Z5785⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z6458 u21 21) u85 85),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,(R u96 (R u91 Z1599 91) 96),(R u118 (R u114 Z2772 114) 118),Z4053⟩,⟨⟨(R u91 Z544 91),(R Z6926 u116 116),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u34 Z1937 34),Z3121,Z5062⟩,⟨⟨Z775,(R (R (R Z7212 u74 74) u82 82) u122 122),Z775,Z775⟩,(R (R (R Z2188 u74 74) u98 98) u122 122),Z3413,Z5287⟩,⟨⟨(R u96 Z1244 96),(R (R Z7658 u21 21) u85 85),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2364 48),Z3679,Z5895⟩⟩,⟨⟨⟨Z294,Z6574,Z294,Z294⟩,(R u96 Z1645 96),Z2801,Z4633⟩,⟨⟨Z622,(R (R Z6978 u21 21) u85 85),Z622,Z622⟩,(R u101 Z2014 101),(R u118 Z3193 118),Z5100⟩,⟨⟨Z936,(R (R Z7334 u21 21) u85 85),Z936,Z936⟩,Z2238,Z3451,Z5381⟩,⟨⟨(R u91 (R u89 Z1401 89) 91),(R (R Z7687 u21 21) u85 85),(R u91 (R u89 Z1401 89) 91),(R u91 (R u89 Z1401 89) 91)⟩,(R u48 Z2408 48),Z3763,(R (R Z6053 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z348 u67 67),(R Z6728 u122 122),(R Z348 u67 67),(R Z348 u67 67)⟩,Z1765,(R u118 Z2870 118),Z4785⟩,⟨⟨(R Z666 u73 73),(R Z7046 u74 74),(R Z666 u73 73),(R Z666 u73 73)⟩,(R u112 Z2058 112),(R u112 (R u96 Z3300 96) 112),Z5160⟩,⟨⟨(R (R Z1041 u82 82) u116 116),(R (R Z7427 u21 21) u85 85),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,(R u112 Z2279 112),Z3503,Z5634⟩,⟨Z1476,(R u48 Z2461 48),Z3823,(R Z6182 u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),(R (R Z6210 u74 74) u116 116),(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97)⟩,(R u89 Z1505 89),(R u112 Z2472 112),Z3842⟩,⟨⟨Z354,(R (R Z6767 u21 21) u85 85),Z354,Z354⟩,Z1796,Z2965,Z4859⟩,⟨⟨Z677,(R (R Z7056 u21 21) u85 85),Z677,Z677⟩,(R u112 Z2071 112),Z3318,Z5184⟩,⟨⟨(R Z1121 u54 54),(R (R Z7433 u21 21) u85 85),(R Z1121 u54 54),(R Z1121 u54 54)⟩,Z2308,Z3528,Z5743⟩⟩,⟨⟨⟨(R Z190 u67 67),(R Z6352 u82 82),(R Z190 u67 67),(R Z190 u67 67)⟩,(R u96 Z1556 96),Z2645,Z3874⟩,⟨⟨Z478,(R (R Z6889 u21 21) u85 85),Z478,Z478⟩,(R Z1869 u116 116),(R Z3101 u122 122),Z4978⟩,⟨⟨Z740,(R Z7162 u116 116),Z740,Z740⟩,(R u34 Z2141 34),Z3359,Z5259⟩,⟨⟨(R u32 Z1209 32),(R (R Z7569 u21 21) u85 85),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u101 Z2341 101),Z3637,Z5832⟩⟩,⟨⟨⟨Z257,(R (R (R Z6470 u21 21) u85 85) u116 116),Z257,Z257⟩,(R u96 (R u91 Z1605 91) 96),(R u118 (R u114 Z2777 114) 118),Z4241⟩,⟨⟨Z567,Z6933,Z567,Z567⟩,(R u118 (R u101 Z1960 101) 118),(R (R Z3152 u117 117) u121 121),Z5068⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R (R Z7234 u21 21) u74 74) u85 85),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2205,Z3424,Z5306⟩,⟨⟨Z1307,(R (R Z7671 u21 21) u85 85),Z1307,Z1307⟩,(R u112 Z2385 112),Z3703,(R Z5976 u82 82)⟩⟩,⟨⟨⟨Z300,Z6600,Z300,Z300⟩,(R u96 Z1650 96),Z2822,Z4733⟩,⟨⟨Z638,(R Z7003 u116 116),Z638,Z638⟩,(R u101 Z2019 101),Z3235,Z5138⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R Z7341 u21 21) u85 85),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,(R u48 Z2248 48),Z3460,Z5511⟩,⟨(R u32 Z1431 32),(R u112 Z2430 112),Z3771,Z6106⟩⟩⟩,⟨⟨⟨⟨Z158,(R (R Z6245 u21 21) u85 85),Z158,Z158⟩,(R u32 Z1521 32),(R u112 Z2476 112),Z3850⟩,⟨⟨Z377,(R (R Z6806 u21 21) u85 85),Z377,Z377⟩,(R (R (R Z1817 u67 67) u97 97) u115 115),Z2999,Z4910⟩,⟨⟨Z694,(R (R (R Z7083 u21 21) u82 82) u85 85),Z694,Z694⟩,Z2083,Z3323,Z5197⟩,⟨⟨Z1148,(R Z7500 u82 82),Z1148,Z1148⟩,(R u101 Z2326 101),Z3534,Z5749⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z6380 u82 82) u116 116),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u96 Z1561 96),(R (R Z2649 u50 50) u51 51),Z3878⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R Z6904 u74 74),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,(R u101 Z1906 101),Z3108,Z5012⟩,⟨⟨Z748,(R (R (R Z7176 u21 21) u74 74) u85 85),Z748,Z748⟩,(R u34 Z2150 34),Z3392,Z5263⟩,⟨⟨(R u32 Z1218 32),(R (R (R Z7575 u21 21) u85 85) u122 122),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u48 Z2351 48),Z3644,Z5849⟩⟩,⟨⟨⟨Z267,(R (R (R Z6482 u21 21) u85 85) u122 122),Z267,Z267⟩,(R u32 Z1627 32),Z2787,Z4357⟩,⟨⟨Z600,(R (R Z6953 u82 82) u116 116),Z600,Z600⟩,Z1997,(R (R Z3156 u117 117) u121 121),Z5072⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z7288 u74 74),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z2226,Z3433,Z5342⟩,⟨⟨(R u91 (R u89 Z1388 89) 91),(R (R (R Z7676 u21 21) u85 85) u116 116),(R u91 (R u89 Z1388 89) 91),(R u91 (R u89 Z1388 89) 91)⟩,(R u112 Z2390 112),Z3735,Z5994⟩⟩,⟨⟨⟨Z309,(R (R Z6664 u116 116) u122 122),Z309,Z309⟩,(R u96 Z1655 96),(R (R Z2835 u115 115) u117 117),Z4757⟩,⟨⟨(R Z644 u9 9),(R Z7019 u122 122),(R Z644 u9 9),(R Z644 u9 9)⟩,(R u48 Z2032 48),Z3261,Z5143⟩,⟨⟨Z999,(R Z7398 u82 82),Z999,Z999⟩,(R u48 Z2255 48),Z3489,Z5563⟩,⟨(R u96 (R u91 Z1445 91) 96),(R u112 Z2434 112),Z3794,(R (R Z6122 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z6298,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,(R u32 Z1531 32),(R u112 Z2481 112),Z3855⟩,⟨⟨Z382,(R (R Z6825 u21 21) u85 85),Z382,Z382⟩,(R u34 Z1821 34),(R (R (R Z3023 u27 27) u51 51) u57 57),Z4920⟩,⟨⟨(R Z720 u74 74),(R (R Z7109 u21 21) u85 85),(R Z720 u74 74),(R Z720 u74 74)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3327,Z5213⟩,⟨⟨Z1193,(R (R (R Z7508 u21 21) u82 82) u85 85),Z1193,Z1193⟩,(R u101 Z2332 101),Z3615,Z5768⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z6403 u21 21) u85 85),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,(R u32 Z1580 32),(R u49 Z2692 49),Z3884⟩,⟨⟨(R (R Z535 u9 9) u27 27),(R Z6915 u74 74),(R (R Z535 u9 9) u27 27),(R (R Z535 u9 9) u27 27)⟩,(R (R u101 (R Z1922 u97 97) 101) u117 117),Z3115,Z5057⟩,⟨⟨Z771,(R (R (R Z7190 u21 21) u74 74) u85 85),Z771,Z771⟩,(R (R Z2184 u74 74) u98 98),Z3397,Z5267⟩,⟨⟨(R u96 Z1235 96),(R (R (R Z7654 u21 21) u85 85) u116 116),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u48 Z2361 48),Z3672,Z5870⟩⟩,⟨⟨⟨Z286,(R (R Z6489 u21 21) u85 85),Z286,Z286⟩,(R u32 Z1633 32),Z2795,Z4417⟩,⟨⟨Z618,(R (R Z6973 u21 21) u85 85),Z618,Z618⟩,(R u101 Z2006 101),Z3181,Z5083⟩,⟨⟨(R (R Z906 u2 2) u50 50),(R (R Z7320 u21 21) u85 85),(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,Z2235,Z3441,Z5378⟩,⟨⟨(R u91 (R u89 Z1398 89) 91),(R (R Z7684 u21 21) u85 85),(R u91 (R u89 Z1398 89) 91),(R u91 (R u89 Z1398 89) 91)⟩,(R u48 Z2405 48),Z3760,(R Z6036 u74 74)⟩⟩,⟨⟨⟨Z335,Z6696,Z335,Z335⟩,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R Z2864 u54 54),Z4773⟩,⟨⟨Z660,(R Z7035 u122 122),Z660,Z660⟩,(R u48 Z2045 48),(R u48 (R u32 Z3280 32) 48),Z5147⟩,⟨⟨(R Z1036 u82 82),(R Z7407 u82 82),(R Z1036 u82 82),(R Z1036 u82 82)⟩,(R u112 Z2273 112),Z3498,Z5585⟩,⟨(R u96 Z1452 96),(R u48 Z2456 48),Z3803,(R Z6174 u74 74)⟩⟩⟩,⟨⟨⟨⟨Z185,Z6314,Z185,Z185⟩,(R u32 Z1535 32),(R u112 Z2485 112),Z3866⟩,⟨⟨Z405,(R Z6863 u116 116),Z405,Z405⟩,Z1851,(R u91 Z3035 91),Z4938⟩,⟨⟨Z736,(R (R (R Z7115 u21 21) u85 85) u122 122),Z736,Z736⟩,(R (R (R Z2134 u73 73) u97 97) u121 121),Z3337,Z5230⟩,⟨⟨(R Z1198 u85 85),(R Z7532 u82 82),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u101 Z2336 101),Z3619,Z5786⟩⟩,⟨⟨⟨Z247,(R (R Z6460 u21 21) u85 85),Z247,Z247⟩,(R u96 Z1600 96),(R u118 (R u114 Z2773 114) 118),Z4109⟩,⟨⟨(R u91 Z548 91),Z6928,(R u91 Z548 91),(R u91 Z548 91)⟩,(R u34 Z1942 34),(R Z3131 u57 57),Z5063⟩,⟨⟨Z777,(R (R (R Z7215 u21 21) u74 74) u85 85),Z777,Z777⟩,Z2189,Z3415,Z5298⟩,⟨⟨(R u96 Z1245 96),(R (R Z7659 u21 21) u85 85),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u112 Z2375 112),Z3680,Z5958⟩⟩,⟨⟨⟨Z295,Z6576,Z295,Z295⟩,(R u96 Z1646 96),Z2802,Z4637⟩,⟨⟨Z628,(R (R (R Z6979 u21 21) u85 85) u122 122),Z628,Z628⟩,(R u101 Z2015 101),(R Z3207 u122 122),Z5104⟩,⟨⟨(R (R Z959 u3 3) u51 51),(R (R Z7336 u21 21) u85 85),(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,Z2239,Z3452,Z5400⟩,⟨(R u91 (R u89 Z1402 89) 91),(R u48 Z2410 48),Z3764,(R (R Z6054 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z349 u67 67),(R Z6734 u82 82),(R Z349 u67 67),(R Z349 u67 67)⟩,Z1770,(R Z2891 u116 116),Z4789⟩,⟨⟨(R Z667 u73 73),(R Z7049 u74 74),(R Z667 u73 73),(R Z667 u73 73)⟩,(R u112 Z2061 112),(R u112 (R u96 Z3306 96) 112),Z5167⟩,⟨⟨Z1095,(R (R (R Z7428 u21 21) u85 85) u116 116),Z1095,Z1095⟩,(R u112 Z2280 112),Z3505,Z5649⟩,⟨Z1482,(R u48 Z2462 48),Z3829,(R (R (R Z6185 u21 21) u74 74) u85 85)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17045 ok17045)
