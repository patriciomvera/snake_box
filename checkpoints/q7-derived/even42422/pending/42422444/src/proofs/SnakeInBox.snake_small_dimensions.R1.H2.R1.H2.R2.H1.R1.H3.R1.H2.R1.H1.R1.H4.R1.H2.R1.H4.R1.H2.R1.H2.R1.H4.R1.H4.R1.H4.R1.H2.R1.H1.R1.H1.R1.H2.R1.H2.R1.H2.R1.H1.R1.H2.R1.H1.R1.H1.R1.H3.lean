import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s28831 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 918833290969448500) (lf 90117) (lf 90117)) (node (lf 130853696299150) (lf 9127116808) (lf 130853696299150) (lf 130853696299150)) (node (lf 14430134423) (lf 1108019656671526962) (lf 14430134423) (lf 14430134423)) (lf 3211559)) (node (node (lf 25840603750411) (lf 1135023665269669972) (lf 25840603750411) (lf 25840603750411)) (node (lf 3825655833) (lf 82472901722126) (lf 3825655833) (lf 3825655833)) (lf 1621361844068098088) (lf 3424599)) (node (node (lf 84628054252200188107210760) (lf 9298113862040845713436) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819325087) (lf 891795194289471510) (lf 12819325087) (lf 12819325087)) (lf 69827109511255) (lf 900809545336029200)) (node (node (lf 1315079681179164676) (lf 108856349081633) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 128106595147913) (lf 1107975676205875236) (lf 128106595147913) (lf 128106595147913)) (lf 17114783935) (lf 954870333990141982))) (node (node (node (lf 9740205143287027277828) (lf 927841589735833654) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 11879686313) (lf 108860778528776) (lf 11879686313) (lf 11879686313)) (node (lf 5973286937) (lf 15973531718) (lf 5973286937) (lf 5973286937)) (lf 3195187)) (node (node (lf 783713206245908618) (lf 1144052854756982908) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16711622809) (lf 9529769998) (lf 16711622809) (lf 16711622809)) (lf 16913399980) (lf 3342697)) (node (node (lf 10404369013426501148682) (lf 7527109338470707314718) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1564861) (lf 134150485868566) (lf 1564861) (lf 1564861)) (lf 1144050661371822294) (lf 783715955561054232)) (node (node (lf 26940786663433) (lf 16375513121) (lf 26940786663433) (lf 26940786663433)) (node (lf 183623811194894) (lf 9076843009546522525732) (lf 183623811194894) (lf 183623811194894)) (lf 3350935) (lf 878304193193394216))) (node (node (node (lf 1812062219) (lf 1135009371618508858) (lf 1812062219) (lf 1812062219)) (node (lf 64324987412517) (lf 1071934786035105804) (lf 64324987412517) (lf 64324987412517)) (node (lf 8389369941) (lf 16779116648) (lf 8389369941) (lf 8389369941)) (lf 3547567)) (node (node (lf 96766755192972) (lf 7379409277394614468624) (lf 96766755192972) (lf 96766755192972)) (node (lf 4094124077) (lf 135249460641806) (lf 4094124077) (lf 4094124077)) (lf 16175194345) (lf 3342711)) (node (node (lf 10478164998020239958028) (lf 74769341095944) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1459212463588810756) (lf 90170288537626) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 136905574121656) (lf 774708756574732316)) (node (node (lf 1044931881915941000) (lf 639585917232857096) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 7583965201) (lf 1107994367903711270) (lf 7583965201) (lf 7583965201)) (lf 3440913) (lf 837764099630121004))) (node (node (node (lf 112709673787531) (lf 963882483530252364) (lf 112709673787531) (lf 112709673787531)) (node (lf 65424633258007) (lf 108861046964236) (lf 65424633258007) (lf 65424633258007)) (lf 761945) (lf 3457357)) (node (node (lf 47832447049751) (lf 7895981166252251250712) (lf 47832447049751) (lf 47832447049751)) (node (lf 12684992669) (lf 1125984579304505366) (lf 12684992669) (lf 12684992669)) (lf 68727329169461) (lf 3408255)) (node (node (lf 10671579279) (lf 130851414220814) (lf 10671579279) (lf 10671579279)) (node (lf 1646665) (lf 135250265948186) (lf 1646665) (lf 1646665)) (lf 14020102025498824769596) (lf 756694358199435294)) (node (node (lf 11068316686594672459788) (lf 693629112761401352) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 12544308438262711230532) (lf 13153894450) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 3277083) (lf 900827139535339566)))) (node (node (node (node (lf 13020446858) (lf 954870335466537012) (lf 13020446858) (lf 13020446858)) (node (lf 3288719401) (lf 1107960283042988040) (lf 3288719401) (lf 3288719401)) (node (lf 16577650887) (lf 9002902928456405270596) (lf 16577650887) (lf 16577650887)) (lf 3326247)) (node (node (lf 9961448981879765196810) (lf 1080981569252753494) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 3825541145) (lf 1125984578767634446) (lf 3825541145) (lf 3825541145)) (lf 136905372803241) (lf 3539291)) (node (node (lf 101715094462601) (lf 7379472335485979164702) (lf 101715094462601) (lf 101715094462601)) (node (lf 17114325175) (lf 1098960780235522070) (lf 17114325175) (lf 17114325175)) (lf 1684415537923154006) (lf 1080953530431176720)) (node (node (lf 94569275629730) (lf 15972220961) (lf 94569275629730) (lf 94569275629730)) (node (lf 1044945627757707400) (lf 8560181053094384680996) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1056893) (lf 1080953531370700830))) (node (node (node (lf 110511187435657) (lf 963877534855512118) (lf 110511187435657) (lf 110511187435657)) (node (lf 16174686377) (lf 127552476479496) (lf 16174686377) (lf 16174686377)) (node (lf 1558296054712647706) (lf 1071972173323321414) (lf 1558296054712647706) (lf 1558296054712647706)) (lf 3326259)) (node (node (lf 927837191354310794) (lf 6346364587667236257808) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 33539064487963) (lf 891790796242960398) (lf 33539064487963) (lf 33539064487963)) (lf 140203907735727) (lf 3457393)) (node (node (lf 102814874558603) (lf 8043681228427855724584) (lf 102814874558603) (lf 102814874558603)) (node (lf 1548465) (lf 1071972170102095894) (lf 1548465) (lf 1548465)) (lf 2039929) (lf 837759151089598488)) (node (node (lf 57727649128457) (lf 2048033) (lf 57727649128457) (lf 57727649128457)) (node (lf 131405532684431) (lf 115454224252966) (lf 131405532684431) (lf 131405532684431)) (lf 3514795) (lf 918841537642201128))) (node (node (node (lf 10403029131) (lf 927851485340483656) (lf 10403029131) (lf 10403029131)) (node (lf 12416622757) (lf 84671790792716) (lf 12416622757) (lf 12416622757)) (node (lf 8389369885) (lf 135256305746036) (lf 8389369885) (lf 8389369885)) (lf 3293509)) (node (node (lf 14295474329) (lf 8855148803294062952464) (lf 14295474329) (lf 14295474329)) (node (lf 4094074909) (lf 1071984264193310734) (lf 4094074909) (lf 4094074909)) (lf 132507124957360) (lf 3506553)) (node (node (lf 12684861581) (lf 882782497342234636) (lf 12684861581) (lf 12684861581)) (node (lf 112163609419970) (lf 1107970178647638042) (lf 112163609419970) (lf 112163609419970)) (lf 139105067032763) (lf 878301993364799516)) (node (node (lf 385069) (lf 9002650693891923230728) (lf 385069) (lf 385069)) (node (lf 185823237144659) (lf 16375513126) (lf 185823237144659) (lf 185823237144659)) (lf 3227927) (lf 918841537910636588))) (node (node (node (lf 112710479126669) (lf 954876383787122766) (lf 112710479126669) (lf 112710479126669)) (node (lf 93696104730989123407757334) (lf 15973056524) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 663585) (lf 3440975)) (node (node (lf 10256777044239291973655) (lf 7896134288639582126104) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 4228341815) (lf 90170020102166) (lf 4228341815) (lf 4228341815)) (lf 1675407238955171892) (lf 3539327)) (node (node (lf 855771350710796430) (lf 1107967979624341526) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 40136939708425) (lf 1126034057596928026) (lf 40136939708425) (lf 40136939708425)) (lf 139105000128700) (lf 783715955963707422)) (node (node (lf 11611185293) (lf 738665108229881864) (lf 11611185293) (lf 11611185293)) (node (lf 16443416773) (lf 1044943972181000242) (lf 16443416773) (lf 16443416773)) (lf 3490077) (lf 927848737299611694)))) (node (node (node (node (lf 2483134469) (lf 1116991674574110772) (lf 2483134469) (lf 2483134469)) (node (lf 7583703085) (lf 9127215112) (lf 7583703085) (lf 7583703085)) (node (lf 1108003719927611542) (lf 15973515332) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3457321)) (node (node (lf 96216999387275) (lf 1144031964036055126) (lf 96216999387275) (lf 96216999387275)) (node (lf 12416639145) (lf 7748371179367729233934) (lf 12416639145) (lf 12416639145)) (lf 136355549880488) (lf 3440993)) (node (node (lf 32437673631771) (lf 7379481342685233922078) (lf 32437673631771) (lf 32437673631771)) (node (lf 516145) (lf 9076680872263355498518) (lf 516145) (lf 516145)) (lf 140204444672243) (lf 734172511369134104)) (node (node (lf 1324087980348211239) (lf 13153894433) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 44535388872717) (lf 115459727441956) (lf 44535388872717) (lf 44535388872717)) (lf 3187075) (lf 1144003926154002462))) (node (node (node (lf 109961364504713) (lf 1135007172595253302) (lf 109961364504713) (lf 109961364504713)) (node (lf 1378133375436881971) (lf 16778330120) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 16846119067) (lf 127557442535506) (lf 16846119067) (lf 16846119067)) (lf 3522871)) (node (node (lf 82209907429036952849072140) (lf 7895891089861657165840) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 138001394393243) (lf 1071964472983715854) (lf 138001394393243) (lf 138001394393243)) (lf 131957436039342) (lf 3178869)) (node (node (lf 120409073901723) (lf 9372062974519473537064) (lf 120409073901723) (lf 120409073901723)) (node (lf 1630403) (lf 9076843001849941131286) (lf 1630403) (lf 1630403)) (lf 136905775554793) (lf 927831143637172248)) (node (node (lf 128104984289445) (lf 6051162634893771505672) (lf 128104984289445) (lf 128104984289445)) (node (lf 5436465225) (lf 135247849472038) (lf 5436465225) (lf 5436465225)) (lf 3211529) (lf 963862690173468712))) (node (node (node (lf 42334217674763) (lf 963880284506996808) (lf 42334217674763) (lf 42334217674763)) (node (lf 16443154597) (lf 9076536751577721241612) (lf 16443154597) (lf 16443154597)) (node (lf 1794207) (lf 1099009166532313192) (lf 1794207) (lf 1794207)) (lf 3260743)) (node (node (lf 14228357272) (lf 6420169582758764707864) (lf 14228357272) (lf 14228357272)) (node (lf 8389107741) (lf 137454926544910) (lf 8389107741) (lf 8389107741)) (lf 16846348531) (lf 3391869)) (node (node (lf 10551681742394114621454) (lf 693632410155433998) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 47834058006599) (lf 137449288646682) (lf 47834058006599) (lf 47834058006599)) (lf 1144052860663316666) (lf 927831143905607708)) (node (node (lf 483375) (lf 675614714251886600) (lf 483375) (lf 483375)) (node (lf 981902380739748034) (lf 1108000964973576230) (lf 981902380739748034) (lf 981902380739748034)) (lf 3375385) (lf 954870334929666092))) (node (node (node (lf 918820095555379338) (lf 1135020366734786638) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 135252682408119) (lf 8560235083095773691916) (lf 135252682408119) (lf 135252682408119)) (lf 1597603) (lf 3227987)) (node (node (lf 118209782161559) (lf 7379409283991684235292) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228309039) (lf 882787994900414486) (lf 4228309039) (lf 4228309039)) (lf 136905641074869) (lf 734173610343907344)) (node (node (lf 270353) (lf 10335821850) (lf 270353) (lf 270353)) (node (lf 57729259970569) (lf 11006165028) (lf 57729259970569) (lf 57729259970569)) (lf 140204578889967) (lf 837759151492251678)) (node (node (lf 3288719399) (lf 90169080578056) (lf 3288719399) (lf 3288719399)) (node (lf 65426781003847) (lf 15570108466) (lf 65426781003847) (lf 65426781003847)) (lf 3473695) (lf 1080959579020197934)))) (node (node (node (node (lf 22541666230281) (lf 900819991971561526) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879702701) (lf 1107960283043086344) (lf 11879702701) (lf 11879702701)) (node (lf 5973401625) (lf 1071984267817189444) (lf 5973401625) (lf 5973401625)) (lf 3309867)) (node (node (lf 113811198713999) (lf 1135039060579942512) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416622745) (lf 9076536752677232869390) (lf 12416622745) (lf 12416622745)) (lf 16980517037) (lf 3539297)) (node (node (lf 50031738740763) (lf 7896017198347805163550) (lf 50031738740763) (lf 50031738740763)) (node (lf 466993) (lf 9076689879462610255894) (lf 466993) (lf 466993)) (lf 140204444672183) (lf 756694357796782104)) (node (node (lf 1384489) (lf 14093918290) (lf 1384489) (lf 1384489)) (node (lf 13758931085) (lf 135250937036836) (lf 13758931085) (lf 13758931085)) (lf 3260675) (lf 878300894658461736))) (node (node (node (lf 1138699) (lf 927843788759089210) (lf 1138699) (lf 1138699)) (node (lf 1482805) (lf 1126027459319103496) (lf 1482805) (lf 1482805)) (node (lf 6241869901) (lf 16778936402) (lf 6241869901) (lf 6241869901)) (lf 3440961)) (node (node (lf 97316511015049) (lf 6346391609265000529936) (lf 97316511015049) (lf 97316511015049)) (node (lf 137451571470490) (lf 115458251046926) (lf 137451571470490) (lf 137451571470490)) (lf 1657395039200673840) (lf 3211639)) (node (node (lf 981886983952621706) (lf 9150548930943806783542) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 46734143692805) (lf 137454926610454) (lf 46734143692805) (lf 46734143692805)) (lf 136905708437736) (lf 1134996726496591896)) (node (node (lf 128104984289417) (lf 1125976881783472136) (lf 128104984289417) (lf 128104984289417)) (node (lf 7583965261) (lf 1107993268392067110) (lf 7583965261) (lf 7583965261)) (lf 3244303) (lf 1134999476013858856))) (node (node (node (lf 42334217805837) (lf 1135017070347386952) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339772698647) (lf 9395650572) (lf 31339772698647) (lf 31339772698647)) (node (lf 2089167) (lf 137455464202358) (lf 2089167) (lf 2089167)) (lf 3457353)) (node (node (lf 1237015) (lf 6641539518842936737816) (lf 1237015) (lf 1237015)) (node (lf 16980091067) (lf 693636808537489430) (lf 16980091067) (lf 16980091067)) (lf 2007157) (lf 3506557)) (node (node (lf 87421577519247) (lf 9529729038) (lf 87421577519247) (lf 87421577519247)) (node (lf 118211393167559) (lf 115459056353306) (lf 118211393167559) (lf 118211393167559)) (lf 1711438235534524508) (lf 963877533110681628)) (node (node (lf 1417261) (lf 1071939183813246984) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 16779165734) (lf 1744981) (lf 1744981)) (lf 3490073) (lf 810743601377476654))) (node (node (node (lf 1171471) (lf 963886881576763476) (lf 1171471) (lf 1171471)) (node (lf 135252682399894) (lf 1108016359613054988) (lf 135252682399894) (lf 135252682399894)) (lf 66528037642281) (lf 3375445)) (node (node (lf 117659959279767) (lf 9150296715071022415900) (lf 117659959279767) (lf 117659959279767)) (node (lf 8523341871) (lf 1044917583901671446) (lf 8523341871) (lf 8523341871)) (lf 1117027414004367540) (lf 783715955024183312)) (node (node (lf 24741763391493) (lf 11006148641) (lf 24741763391493) (lf 24741763391493)) (node (lf 99135754527527676485877768) (lf 11006263332) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 140204578824383) (lf 918823944785068062)) (node (node (lf 131403519221903) (lf 1125990075923202056) (lf 131403519221903) (lf 131403519221903)) (node (lf 12618104419557713788950) (lf 2048050) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3195173) (lf 819754099167117364))))) (node (node (node (node (node (lf 17314168836) (lf 918841538447507508) (lf 17314168836) (lf 17314168836)) (node (lf 130854635823246) (lf 1044909887320277000) (lf 130854635823246) (lf 130854635823246)) (node (lf 135804116164807) (lf 137455463219250) (lf 135804116164807) (lf 135804116164807)) (lf 3227943)) (node (node (lf 43432789794827) (lf 1135023667417153620) (lf 43432789794827) (lf 43432789794827)) (node (lf 8120639543) (lf 1071939184215900174) (lf 8120639543) (lf 8120639543)) (lf 1621357445551554600) (lf 3473751)) (node (node (lf 10330573028833030774792) (lf 6346436652957855711262) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 17114325179) (lf 10066739222) (lf 17114325179) (lf 17114325179)) (lf 69827109511223) (lf 918823943845543952)) (node (node (lf 1315079681447600132) (lf 311329) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 128106595131529) (lf 107763145932836) (lf 128106595131529) (lf 128106595131529)) (lf 17114718399) (lf 963859941058854942))) (node (node (node (lf 9740205152083120300036) (lf 954863187500105782) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 11879686289) (lf 9076689871766028861448) (lf 11879686289) (lf 11879686289)) (node (lf 8120901657) (lf 134153707094086) (lf 8120901657) (lf 8120901657)) (lf 3227955)) (node (node (lf 927828394321764490) (lf 1144052856904466556) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 9150418326558640242840) (lf 1044913185855160334) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 16107798700) (lf 3285391)) (node (node (lf 87421711769739) (lf 7822257243650597011486) (lf 87421711769739) (lf 87421711769739)) (node (lf 1564857) (lf 135249997512726) (lf 1564857) (lf 1564857)) (lf 1144050661371822262) (lf 878297595049787416)) (node (node (lf 57728185999399) (lf 16375619700) (lf 57728185999399) (lf 57728185999399)) (node (lf 1504246261309030414) (lf 1108016361223667748) (lf 1504246261309030414) (lf 1504246261309030414)) (lf 3416479) (lf 900812295390167080))) (node (node (node (lf 122891) (lf 1144016570873266234) (lf 122891) (lf 122891)) (node (lf 11363464596172608782372) (lf 82472767504396) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 6241820701) (lf 16376512628) (lf 6241820701) (lf 6241820701)) (lf 3178821)) (node (node (lf 96766755192968) (lf 7526983229984559317008) (lf 96766755192968) (lf 96766755192968)) (node (lf 4094124061) (lf 16778379278) (lf 4094124061) (lf 4094124061)) (lf 16175194289) (lf 3424633)) (node (node (lf 10537361549) (lf 1044909887320236040) (lf 10537361549) (lf 10537361549)) (node (lf 1459212463857246212) (lf 9076536759274302636058) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 140204713140467) (lf 783715955829489692)) (node (node (lf 1044936279962452104) (lf 7305550239107557474312) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1728595) (lf 14093533222) (lf 1728595) (lf 1728595)) (lf 3457297) (lf 900814494413422636))) (node (node (node (lf 95118293049483) (lf 1135019267223158860) (lf 95118293049483) (lf 95118293049483)) (node (lf 34638307581975) (lf 9076689873965052117004) (lf 34638307581975) (lf 34638307581975)) (lf 761889) (lf 3490125)) (node (node (lf 1252030385236410391) (lf 7600842268271616311320) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 16980091053) (lf 738672804811276310) (lf 16980091053) (lf 16980091053)) (lf 1675407239156768852) (lf 3441023)) (node (node (lf 12819095707) (lf 738672804677034006) (lf 12819095707) (lf 12819095707)) (node (lf 44535120453701) (lf 16778477594) (lf 44535120453701) (lf 44535120453701)) (lf 16980599029) (lf 878294296917508126)) (node (node (lf 11879686309) (lf 84671522357256) (lf 11879686309) (lf 11879686309)) (node (lf 134704470319301) (lf 1044942872669356082) (lf 134704470319301) (lf 134704470319301)) (lf 3293467) (lf 918829992434565166)))) (node (node (node (node (lf 872488965) (lf 963869287243235380) (lf 872488965) (lf 872488965)) (node (lf 7583703087) (lf 137448080588808) (lf 7583703087) (lf 7583703087)) (node (lf 14430036119) (lf 9076689904751377694788) (lf 14430036119) (lf 14430036119)) (lf 3375401)) (node (node (lf 9961593105863934074890) (lf 1117010366271782998) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 8120639529) (lf 738668406764765198) (lf 8120639529) (lf 8120639529)) (lf 132506789159081) (lf 3318163)) (node (node (lf 12416393353) (lf 7527046288075924013086) (lf 12416393353) (lf 12416393353)) (node (lf 12819226783) (lf 1107967979624480790) (lf 12819226783) (lf 12819226783)) (lf 1684415537923153974) (lf 1134996725959720976)) (node (node (lf 98967322140834) (lf 409633) (lf 98967322140834) (lf 98967322140834)) (node (lf 127556839325832) (lf 1071965573971755044) (lf 127556839325832) (lf 127556839325832)) (lf 1056889) (lf 1116982328389730334))) (node (node (node (lf 110512261177481) (lf 981884785264377910) (lf 110512261177481) (lf 110512261177481)) (node (lf 16174686353) (lf 15973023752) (lf 16174686353) (lf 16174686353)) (node (lf 190221686366234) (lf 1071984267951407174) (lf 190221686366234) (lf 190221686366234)) (lf 3391797)) (node (node (lf 1187857) (lf 6420151563962208682000) (lf 1187857) (lf 1187857)) (node (lf 4228341811) (lf 9529868302) (lf 4228341811) (lf 4228341811)) (lf 132507191861423) (lf 3482023)) (node (node (lf 120407060603019) (lf 7822338313941447966760) (lf 120407060603019) (lf 120407060603019)) (node (lf 1515697) (lf 9076743922658138800150) (lf 1515697) (lf 1515697)) (lf 66528440393833) (lf 878304192119652376)) (node (node (lf 89464347826477860678582280) (lf 2048129) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 16040714383) (lf 127550328553510) (lf 16040714383) (lf 16040714383)) (lf 3547567) (lf 927833893154439208))) (node (node (node (lf 10403045515) (lf 954873083104755784) (lf 10403045515) (lf 10403045515)) (node (lf 12685058213) (lf 1125984578633416716) (lf 12685058213) (lf 12685058213)) (node (lf 1794263) (lf 16779214964) (lf 1794263) (lf 1794263)) (lf 3342661)) (node (node (lf 14295670937) (lf 9297870661063897497616) (lf 14295670937) (lf 14295670937)) (node (lf 8389107765) (lf 1126027459721756686) (lf 8389107765) (lf 8389107765)) (lf 16577896691) (lf 3187075)) (node (node (lf 103364630364300) (lf 9395511308) (lf 103364630364300) (lf 103364630364300)) (node (lf 116561655931074) (lf 10335174682) (lf 116561655931074) (lf 116561655931074)) (lf 140204578660539) (lf 900809546141335580)) (node (node (lf 3959791627) (lf 1125977981295116296) (lf 3959791627) (lf 3959791627)) (node (lf 185823505580115) (lf 16509747238) (lf 185823505580115) (lf 185823505580115)) (lf 3277079) (lf 927836092177694764))) (node (node (node (lf 112711552868493) (lf 963883580894396494) (lf 112711552868493) (lf 112711552868493)) (node (lf 135802102669463) (lf 134149814779916) (lf 135802102669463) (lf 135802102669463)) (lf 12987084339227268874272) (lf 3457359)) (node (node (lf 1252047979033116695) (lf 6198817663272125448220) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4228341807) (lf 1071946881334280214) (lf 4228341807) (lf 4228341807)) (lf 139104933028083) (lf 734170311808974864)) (node (node (lf 270367) (lf 1107967980363235350) (lf 270367) (lf 270367)) (node (lf 44535120453641) (lf 1126035157108572186) (lf 44535120453641) (lf 44535120453641)) (lf 2089087) (lf 810737553727979550)) (node (node (lf 12684992653) (lf 738665109035188232) (lf 12684992653) (lf 12684992653)) (node (lf 134154714497220) (lf 130855171833906) (lf 134154714497220) (lf 134154714497220)) (lf 3359007) (lf 954858789453594670)))) (node (node (node (node (lf 4630618117) (lf 1135006073083625524) (lf 4630618117) (lf 4630618117)) (node (lf 3288670225) (lf 945830694041829384) (lf 3288670225) (lf 3288670225)) (node (lf 5973401685) (lf 134153572876356) (lf 5973401685) (lf 5973401685)) (lf 3506473)) (node (node (lf 113809185431691) (lf 1144034163059310682) (lf 113809185431691) (lf 113809185431691)) (node (lf 12416639129) (lf 8560027918612425900046) (lf 12416639129) (lf 12416639129)) (lf 131957033337000) (lf 3473761)) (node (node (lf 50029859676187) (lf 7527055295275178770462) (lf 50029859676187) (lf 50029859676187)) (node (lf 516129) (lf 108861718052886) (lf 516129) (lf 516129)) (lf 136905775538391) (lf 878287699444989976)) (node (node (lf 161631296618535) (lf 13154394180) (lf 161631296618535) (lf 161631296618535)) (node (lf 51132458639373) (lf 127554355527716) (lf 51132458639373) (lf 51132458639373)) (lf 3195139) (lf 783718705078321192))) (node (node (node (lf 109962438246537) (lf 1144014371850010678) (lf 109962438246537) (lf 109962438246537)) (node (lf 168228903354419) (lf 1071984263790657544) (lf 168228903354419) (lf 168228903354419)) (node (lf 138003407855771) (lf 15973630034) (lf 138003407855771) (lf 138003407855771)) (lf 3350935)) (node (node (lf 82209907429036952849072136) (lf 5829873768000938803216) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 138001528610971) (lf 108861181181966) (lf 138001528610971) (lf 138001528610971)) (lf 1144046262788145326) (lf 3277173)) (node (node (lf 837756402579759242) (lf 7896026217641687826484) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1728707) (lf 1126027460258627606) (lf 1728707) (lf 1728707)) (lf 136905775554745) (lf 954852741401444376)) (node (node (lf 101716168319113) (lf 630578717172793352) (lf 101716168319113) (lf 101716168319113)) (node (lf 7583965263) (lf 13153894438) (lf 7583965263) (lf 7583965263)) (lf 3293449) (lf 981877088682983464))) (node (node (node (lf 24740957921293) (lf 1080973872671359048) (lf 24740957921293) (lf 24740957921293)) (node (lf 1098981675520925860) (lf 882782497342275596) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1761487) (lf 1108016365787070568) (lf 1761487) (lf 1761487)) (lf 3293511)) (node (node (lf 116560313417880) (lf 6862891440528599253016) (lf 116560313417880) (lf 116560313417880)) (node (lf 12685107381) (lf 9076897040647423164430) (lf 12685107381) (lf 12685107381)) (lf 16577880275) (lf 3416479)) (node (node (lf 10551816850933027127318) (lf 738668406630522894) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 179225630408775) (lf 107762474844186) (lf 179225630408775) (lf 179225630408775)) (lf 1135045111048782010) (lf 927848736091652124)) (node (node (lf 385035) (lf 7305586267904576503816) (lf 385035) (lf 385035)) (node (lf 1089988771796639938) (lf 130857453813798) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 3408153) (lf 963864889196724268))) (node (node (node (lf 918828891648401546) (lf 1135020368882270286) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1107989974287310998) (lf 1071972169431007244) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 16241934498) (lf 3277139)) (node (node (lf 100066162573463) (lf 7600770212876601507868) (lf 100066162573463) (lf 100066162573463)) (node (lf 4228309023) (lf 891795194289373206) (lf 4228309023) (lf 4228309023)) (lf 139104664330421) (lf 878288798419763216)) (node (node (lf 1351843) (lf 90162503909409) (lf 1351843) (lf 1351843)) (node (lf 57729796874249) (lf 130852889870372) (lf 57729796874249) (lf 57729796874249)) (lf 17114816759) (lf 878304192522305566)) (node (node (lf 3288719375) (lf 8560027915313891016712) (lf 3288719375) (lf 3288719375)) (node (lf 47834326425623) (lf 1949746) (lf 47834326425623) (lf 47834326425623)) (lf 3490079) (lf 1116988376039227438)))) (node (node (node (node (lf 40133852274697) (lf 900827140072210486) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879702697) (lf 107761266884616) (lf 11879702697) (lf 11879702697)) (node (lf 5973385289) (lf 1126027463345635396) (lf 5973385289) (lf 5973385289)) (lf 3391789)) (node (node (lf 96217938911371) (lf 1144046257687216240) (lf 96217938911371) (lf 96217938911371)) (node (lf 16711622837) (lf 1125990076325855246) (lf 16711622837) (lf 16711622837)) (lf 16174915757) (lf 3178857)) (node (node (lf 50031738707979) (lf 7379517371482252951582) (lf 50031738707979) (lf 50031738707979)) (node (lf 466977) (lf 115458787917846) (lf 466977) (lf 466977)) (lf 136905775308983) (lf 878294296514854936)) (node (node (lf 26940786663461) (lf 15570108449) (lf 26940786663461) (lf 26940786663461)) (node (lf 13758922892) (lf 16778559524) (lf 13758922892) (lf 13758922892)) (lf 3293443) (lf 819747502097350696))) (node (node (node (lf 1006739467) (lf 963872585778118714) (lf 1006739467) (lf 1006739467)) (node (lf 31339638579237) (lf 1099009160089862152) (lf 31339638579237) (lf 31339638579237)) (node (lf 8389369947) (lf 15973810280) (lf 8389369947) (lf 8389369947)) (lf 3473729)) (node (node (lf 97316510998665) (lf 6420178585559972954128) (lf 97316510998665) (lf 97316510998665)) (node (lf 137451705688218) (lf 127552879132686) (lf 137451705688218) (lf 137451705688218)) (lf 1657395039200477232) (lf 3252619)) (node (node (lf 1286173) (lf 9298122893429356281928) (lf 1286173) (lf 1286173)) (node (lf 46734412128261) (lf 9076897045045469675542) (lf 46734412128261) (lf 46734412128261)) (lf 1121531563521933496) (lf 1144003925751349272)) (node (node (lf 128105521160329) (lf 5534662808028219293704) (lf 128105521160329) (lf 128105521160329)) (node (lf 5436448785) (lf 13288128550) (lf 5436448785) (lf 5436448785)) (lf 3260687) (lf 1144006675268616232))) (node (node (node (lf 80999653353768227677749252) (lf 1144024267454660680) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34638307680295) (lf 1107962482066341900) (lf 34638307680295) (lf 34638307680295)) (node (lf 1695903) (lf 1126035163148370036) (lf 1695903) (lf 1695903)) (lf 3490121)) (node (node (lf 30238650343447) (lf 6862900447727854010392) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685058221) (lf 693636809342795798) (lf 12685058221) (lf 12685058221)) (lf 68727597867093) (lf 3539325)) (node (node (lf 105014032031895) (lf 9530515470) (lf 105014032031895) (lf 105014032031895)) (node (lf 113263121064130) (lf 127553684439066) (lf 113263121064130) (lf 113263121064130)) (lf 1711438235534524476) (lf 1080953531236483100)) (node (node (lf 3288703013) (lf 9002686722688942260232) (lf 3288703013) (lf 3288703013)) (node (lf 64327135158341) (lf 1108019656671526950) (lf 64327135158341) (lf 64327135158341)) (lf 3522841) (lf 819750800632234030))) (node (node (node (lf 25840603766799) (lf 981901277938794580) (lf 25840603766799) (lf 25840603766799)) (node (lf 1515577) (lf 9076897039547911536652) (lf 1515577) (lf 1515577)) (lf 62129453998121) (lf 3391829)) (node (node (lf 1253401) (lf 9371657643955939688476) (lf 1253401) (lf 1253401)) (node (lf 8523341855) (lf 130851950346262) (lf 8523341855) (lf 8523341855)) (lf 1135041812513849524) (lf 810737552788455440)) (node (node (lf 29139809902597) (lf 945846087204503585) (lf 29139809902597) (lf 29139809902597)) (node (lf 99135754527527676485861384) (lf 945846087204618276) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 17114816703) (lf 918841536971112478)) (node (node (lf 131404458745999) (lf 74770146443272) (lf 131404458745999) (lf 131404458745999)) (node (lf 12618104419557713690646) (lf 1108000964973576242) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3260709) (lf 837768497676632116))))) (node (node (node (node (node (lf 1335435) (lf 927840490224205876) (lf 1335435) (lf 1335435)) (node (lf 1450033) (lf 130851010822152) (lf 1450033) (lf 1450033)) (node (lf 118211661586583) (lf 108864805060676) (lf 118211661586583) (lf 118211661586583)) (lf 3260711)) (node (node (lf 43433863536651) (lf 1144030864524427348) (lf 43433863536651) (lf 43433863536651)) (node (lf 3825639465) (lf 9076473702282449567758) (lf 3825639465) (lf 3825639465)) (lf 1621361843598065704) (lf 3391835)) (node (node (lf 10268893321) (lf 6641584558137745408030) (lf 10268893321) (lf 10268893321)) (node (lf 12819292335) (lf 945838390623223830) (lf 12819292335) (lf 12819292335)) (lf 66528440148023) (lf 927831143100301328)) (node (node (lf 99517413531813) (lf 1056806) (lf 99517413531813) (lf 99517413531813)) (node (lf 127556839325892) (lf 8560172045895129923620) (lf 127556839325892) (lf 127556839325892)) (lf 1148555360443678910) (lf 963877533244899358))) (node (node (node (lf 9740205152083657170948) (lf 954870335600754742) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 16174686381) (lf 1126008767621152776) (lf 16174686381) (lf 16174686381)) (node (lf 1794139) (lf 135253218738246) (lf 1794139) (lf 1794139)) (lf 3277107)) (node (node (lf 927837190414786698) (lf 5756068777307456864272) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1531963) (lf 130851413475342) (lf 1531963) (lf 1531963)) (lf 16913105068) (lf 3375473)) (node (node (lf 102815008792731) (lf 9150422816960100646942) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564849) (lf 16778444822) (lf 1564849) (lf 1564849)) (lf 1117028513516011702) (lf 810737553325326360)) (node (node (lf 57727112241161) (lf 16509747233) (lf 57727112241161) (lf 57727112241161)) (node (lf 16040714439) (lf 108856349179942) (lf 16040714439) (lf 16040714439)) (lf 3449251) (lf 900827139132686376))) (node (node (node (lf 221195) (lf 918844286085726280) (lf 221195) (lf 221195)) (node (lf 11363716799950966136882) (lf 1071939184081682444) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8389369933) (lf 16510730358) (lf 8389369933) (lf 8389369933)) (lf 3195205)) (node (node (lf 96766755176584) (lf 7822131135164449013776) (lf 96766755176584) (lf 96766755176584)) (node (lf 8389107771) (lf 1071972169565224974) (lf 8389107771) (lf 8389107771)) (lf 132507192074417) (lf 3449251)) (node (node (lf 12684861595) (lf 639588115115261964) (lf 12684861595) (lf 12684861595)) (node (lf 117111747322053) (lf 84665751093274) (lf 117111747322053) (lf 117111747322053)) (lf 140204713140443) (lf 878297595318222876)) (node (node (lf 1044936280432255112) (lf 78074452492296) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 50033618231379) (lf 15570108454) (lf 50033618231379) (lf 50033618231379)) (lf 3490065) (lf 900827139401121836))) (node (node (node (lf 112710479093899) (lf 1135019269370642508) (lf 112710479093899) (lf 112710479093899)) (node (lf 65424633159703) (lf 115458116829196) (lf 65424633159703) (lf 65424633159703)) (lf 729169) (lf 3359055)) (node (node (lf 1252047977422454807) (lf 6715425574329711493144) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16980091037) (lf 738672805616582678) (lf 16980091037) (lf 16980091037)) (lf 1675407239156768820) (lf 3473791)) (node (node (lf 10671546511) (lf 882787994900373526) (lf 10671546511) (lf 10671546511)) (node (lf 48933166964805) (lf 1126027460527063066) (lf 48933166964805) (lf 48933166964805)) (lf 16980598973) (lf 774708756708950046)) (node (node (lf 11879686285) (lf 8559982879317617229832) (lf 11879686285) (lf 11879686285)) (node (lf 14295916741) (lf 13288128562) (lf 14295916741) (lf 14295916741)) (lf 3375389) (lf 918841538044854318)))) (node (node (node (node (lf 2483101701) (lf 981883685752750132) (lf 2483101701) (lf 2483101701)) (node (lf 3288703017) (lf 882780298319118344) (lf 3288703017) (lf 3288703017)) (node (lf 16577650839) (lf 115461874925636) (lf 16577650839) (lf 16577650839)) (lf 3408169)) (node (node (lf 9961593105864873598986) (lf 1135024764781297750) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8120639513) (lf 738668407570071566) (lf 8120639513) (lf 8120639513)) (lf 136904835670185) (lf 3375457)) (node (node (lf 101165338640520) (lf 7822194193255813709854) (lf 101165338640520) (lf 101165338640520)) (node (lf 17114325167) (lf 7305793441184017317910) (lf 17114325167) (lf 17114325167)) (lf 1684412239320891446) (lf 1135014318145765392)) (node (node (lf 98967590576290) (lf 1056818) (lf 98967590576290) (lf 98967590576290)) (node (lf 127556839309448) (lf 9076689887159191650340) (lf 127556839309448) (lf 127556839309448)) (lf 1056881) (lf 1134996726899245086))) (node (node (node (lf 110512261243017) (lf 1080963977066709046) (lf 110512261243017) (lf 110512261243017)) (node (lf 8855234388183685070992) (lf 134149546344456) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16846119123) (lf 1108016363505369158) (lf 16846119123) (lf 16846119123)) (lf 3424565)) (node (node (lf 9346855575561) (lf 6862873421732043227152) (lf 9346855575561) (lf 9346855575561)) (node (lf 34638576115739) (lf 130851413573646) (lf 34638576115739) (lf 34638576115739)) (lf 139654084813006) (lf 3506545)) (node (node (lf 120409073885339) (lf 8043699242826365239336) (lf 120409073885339) (lf 120409073885339)) (node (lf 104466222612656) (lf 1126015365630541846) (lf 104466222612656) (lf 104466222612656)) (lf 113643749955258445950812216) (lf 900809545872900120)) (node (node (lf 89464347826477860678565896) (lf 137454523580449) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 130855776862350) (lf 15972319270) (lf 130855776862350) (lf 130855776862350)) (lf 3383707) (lf 954855490918711336))) (node (node (node (lf 84671925944459) (lf 954873085252239432) (lf 84671925944459) (lf 84671925944459)) (node (lf 134702859460773) (lf 7231862344203410636812) (lf 134702859460773) (lf 134702859460773)) (node (lf 1794255) (lf 16779231350) (lf 1794255) (lf 1794255)) (lf 3162439)) (node (node (lf 14295670941) (lf 5829873772398985314328) (lf 14295670941) (lf 14295670941)) (node (lf 4094009373) (lf 1099009160492515342) (lf 4094009373) (lf 4094009373)) (lf 16846332147) (lf 3219847)) (node (node (lf 1302559) (lf 9396297740) (lf 1302559) (lf 1302559)) (node (lf 116561924366530) (lf 1098962979258777626) (lf 116561924366530) (lf 116561924366530)) (lf 1144052860663513306) (lf 918823944650850332)) (node (node (lf 483373) (lf 6051207670890045292552) (lf 483373) (lf 483373)) (node (lf 185823505596499) (lf 2048038) (lf 185823505596499) (lf 185823505596499)) (lf 3293463) (lf 927848737165393964))) (node (node (node (lf 112711552966797) (lf 1080977171206242382) (lf 112711552966797) (lf 112711552966797)) (node (lf 135802505322647) (lf 135249326424076) (lf 135802505322647) (lf 135802505322647)) (lf 1990851) (lf 3162451)) (node (node (lf 100615985504407) (lf 6346391615862070296604) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228341791) (lf 9076536757075279380502) (lf 4228341791) (lf 4228341791)) (lf 139104933028053) (lf 878285499884830736)) (node (node (lf 270365) (lf 738675003700289562) (lf 270365) (lf 270365)) (node (lf 57730333745223) (lf 90163309232164) (lf 57730333745223) (lf 57730333745223)) (lf 210015311880254) (lf 878300893987373086)) (node (node (lf 846773498580074636) (lf 7231862342004387381256) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1761367) (lf 1107994367903711282) (lf 1761367) (lf 1761367)) (lf 3408159) (lf 963865988708352046)))) (node (node (node (node (lf 4630814725) (lf 1144013272338382900) (lf 4630814725) (lf 4630814725)) (node (lf 7583703081) (lf 1044909887320375304) (lf 7583703081) (lf 7583703081)) (node (lf 5973401673) (lf 135253084520516) (lf 5973401673) (lf 5973401673)) (lf 3522857)) (node (node (lf 96217938927759) (lf 1117024659922944112) (lf 96217938927759) (lf 96217938927759)) (node (lf 16711622839) (lf 1071946880797409294) (lf 16711622839) (lf 16711622839)) (lf 136355079848104) (lf 3490145)) (node (node (lf 32437673615371) (lf 7822203200455068467230) (lf 32437673615371) (lf 32437673615371)) (node (lf 1056831) (lf 8560181045397803286550) (lf 1056831) (lf 1056831)) (lf 136905775538359) (lf 734173610880778264)) (node (node (lf 161631833489447) (lf 1107993268392067105) (lf 161631833489447) (lf 161631833489447)) (node (lf 1495245659191222284) (lf 15973253156) (lf 1495245659191222284) (lf 1495245659191222284)) (lf 3219847) (lf 878297596123529256))) (node (node (node (lf 109962438312073) (lf 900822190994817082) (lf 109962438312073) (lf 109962438312073)) (node (lf 168229171789875) (lf 9003056017858387312648) (lf 168229171789875) (lf 168229171789875)) (node (lf 137453652033690) (lf 134154512400466) (lf 137453652033690) (lf 137453652033690)) (lf 3375425)) (node (node (lf 82209907429036952849055752) (lf 7895909104260166680592) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 104466222637210) (lf 7748524301755060109326) (lf 104466222637210) (lf 104466222637210)) (lf 139654017433774) (lf 3309941)) (node (node (lf 981871590655615114) (lf 7896107282434980642868) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1613893) (lf 1099009161029386262) (lf 1613893) (lf 1613893)) (lf 136905775456441) (lf 963859940656201752)) (node (node (lf 128105521160357) (lf 7231754255613330292744) (lf 128105521160357) (lf 128105521160357)) (node (lf 5436465169) (lf 1044942872669356070) (lf 5436465169) (lf 5436465169)) (lf 3178765) (lf 1080956280485314600))) (node (node (node (lf 42333143965709) (lf 1117002669690388552) (lf 42333143965709) (lf 42333143965709)) (node (lf 1499191) (lf 9395552268) (lf 1499191) (lf 1499191)) (node (lf 2089175) (lf 1126035162343063656) (lf 2089175) (lf 2089175)) (lf 3342663)) (node (node (lf 14228553880) (lf 6346391613663047041048) (lf 14228553880) (lf 14228553880)) (node (lf 12685107373) (lf 1126034056791621646) (lf 12685107373) (lf 12685107373)) (lf 16846315731) (lf 3441021)) (node (node (lf 10551816850933027127310) (lf 882783596853862414) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 179226167279687) (lf 108861986488346) (lf 179226167279687) (lf 179226167279687)) (lf 1144052310303523002) (lf 954852741669879836)) (node (node (lf 483339) (lf 82472499068936) (lf 483339) (lf 483339)) (node (lf 1089990970819895490) (lf 134156391448614) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 3424537) (lf 963877534184423468))) (node (node (node (lf 918828892453707914) (lf 1144027565989544014) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 135252279746710) (lf 9076842996352382992396) (lf 135252279746710) (lf 135252279746710)) (lf 1908841) (lf 3293523)) (node (node (lf 117658348617879) (lf 7895918118056491204636) (lf 117658348617879) (lf 117658348617879)) (node (lf 8523341879) (lf 10066640918) (lf 8523341879) (lf 8523341879)) (lf 1135043461982863572) (lf 756694357259911184)) (node (node (lf 1351717) (lf 90163309215777) (lf 1351717) (lf 1351717)) (node (lf 57730333745161) (lf 1107975676205776932) (lf 57730333745161) (lf 57730333745161)) (lf 140204578889919) (lf 900809546275553310)) (node (node (lf 4228243495) (lf 1071946880394756104) (lf 4228243495) (lf 4228243495)) (node (lf 65426781003799) (lf 16375513138) (lf 65426781003799) (lf 65426781003799)) (lf 3522847) (lf 1135002774548742190)))) (node (node (node (node (lf 40134926016521) (lf 918834390481076278) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879702673) (lf 8560172030501967134728) (lf 11879702673) (lf 11879702673)) (node (lf 8120901717) (lf 115462009143366) (lf 8120901717) (lf 8120901717)) (lf 3506477)) (node (node (lf 113810124955787) (lf 1135043456478969976) (lf 113810124955787) (lf 113810124955787)) (node (lf 12416524441) (lf 78068681326606) (lf 12416524441) (lf 12416524441)) (lf 16980222125) (lf 3211625)) (node (node (lf 10404224882845128286218) (lf 7896026205547059920926) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 401441) (lf 127553416003606) (lf 401441) (lf 401441)) (lf 135805995245751) (lf 774708756306296856)) (node (node (lf 22542605918217) (lf 15570313320) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 9076743930354720194596) (lf 1695823) (lf 1695823)) (lf 3318163) (lf 878301994170105896))) (node (node (node (lf 1812045835) (lf 1080966176089964602) (lf 1812045835) (lf 1812045835)) (node (lf 33538661834789) (lf 1126035155900612616) (lf 33538661834789) (lf 33538661834789)) (node (lf 6241869853) (lf 134155988795496) (lf 6241869853) (lf 6241869853)) (lf 3506497)) (node (node (lf 792713258540826760) (lf 6641539514444890226704) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1548349) (lf 15973072910) (lf 1548349) (lf 1548349)) (lf 13577380161131920359472) (lf 3277175)) (node (node (lf 10478164998020239958042) (lf 9298113888429124780108) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1459212463857270853) (lf 1126035156840136726) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 136905708437688) (lf 734173611149213724)) (node (node (lf 828759099802157192) (lf 6051171642093026263048) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 7583965257) (lf 945864778902454310) (lf 7583965257) (lf 7583965257)) (lf 3293455) (lf 783720904101576748))) (node (node (node (lf 86321394720907) (lf 1144024269602144328) (lf 86321394720907) (lf 86321394720907)) (node (lf 30239992635415) (lf 107761535320076) (lf 30239992635415) (lf 30239992635415)) (lf 2089119) (lf 3539273)) (node (node (lf 47830836387863) (lf 7600770210677578252312) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685058205) (lf 84672461881366) (lf 12685058205) (lf 12685058205)) (lf 68727597867061) (lf 3359103)) (node (node (lf 10671579287) (lf 1044913185855119374) (lf 10671579287) (lf 10671579287)) (node (lf 117661167575234) (lf 15973171226) (lf 117661167575234) (lf 117661167575234)) (lf 14020102025498824769596) (lf 1080971123422527516)) (node (node (lf 4094009381) (lf 9076473698983914684424) (lf 4094009381) (lf 4094009381)) (node (lf 12544308438262711230546) (lf 137455463219238) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 3195163) (lf 837765199141748782))) (node (node (node (lf 43432789811215) (lf 1080980469741125716) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825655861) (lf 675618011981463566) (lf 3825655861) (lf 3825655861)) (lf 66527500509225) (lf 3424597)) (node (node (lf 10330428900450345598984) (lf 7822338307344378200092) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12819325111) (lf 1098960780235423766) (lf 12819325111) (lf 12819325111)) (lf 1135043461982617780) (lf 819744752043212816)) (node (node (lf 29140078338053) (lf 1107975676205760545) (lf 29140078338053) (lf 29140078338053)) (node (lf 128106595147973) (lf 1044925280483164196) (lf 128106595147973) (lf 128106595147973)) (lf 17114783983) (lf 927831144039825438)) (node (node (lf 104465417232526) (lf 882780298319020040) (lf 104465417232526) (lf 104465417232526)) (node (lf 14430134471) (lf 130857453813810) (lf 14430134471) (lf 14430134471)) (lf 3309861) (lf 900818892459933748))))) (node (node (node (node (node (lf 1597579) (lf 954862087988478004) (lf 1597579) (lf 1597579)) (node (lf 3288719405) (lf 1098953083654029320) (lf 3288719405) (lf 3288719405)) (node (lf 135804116164759) (lf 8560181070686570725444) (lf 135804116164759) (lf 135804116164759)) (lf 3309863)) (node (node (lf 43433863667727) (lf 981902377450422358) (lf 43433863667727) (lf 43433863667727)) (node (lf 8120639541) (lf 693632410490978318) (lf 8120639541) (lf 8120639541)) (lf 136905372803273) (lf 3440987)) (node (node (lf 12416393367) (lf 6641602572536254922782) (lf 12416393367) (lf 12416393367)) (node (lf 12819292319) (lf 130851950444566) (lf 12819292319) (lf 12819292319)) (lf 69826975031351) (lf 963859940119330832)) (node (node (lf 810742502202319010) (lf 127550328455201) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 110514207752328) (lf 108862657576996) (lf 110514207752328) (lf 110514207752328)) (lf 1056895) (lf 981874339568369694))) (node (node (node (lf 92919001391241) (lf 963870386754863158) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879653521) (lf 115457848393736) (lf 11879653521) (lf 11879653521)) (node (lf 51133398278171) (lf 16778838086) (lf 51133398278171) (lf 51133398278171)) (lf 3309875)) (node (node (lf 927837191354318991) (lf 5829855753602429288464) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4094124083) (lf 1098956382188912654) (lf 4094124083) (lf 4094124083)) (lf 140203907735759) (lf 3441009)) (node (node (lf 120407194837147) (lf 7896107270340352737310) (lf 120407194837147) (lf 120407194837147)) (node (lf 1548473) (lf 8560235088593331830806) (lf 1548473) (lf 1548473)) (lf 1144050111280234678) (lf 819744752580083736)) (node (node (lf 57727112224777) (lf 16509837430) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893165199) (lf 409638) (lf 13893165199) (lf 13893165199)) (lf 3482023) (lf 918826693899681832))) (node (node (node (lf 9597722763) (lf 918844288233209928) (lf 9597722763) (lf 9597722763)) (node (lf 11363716799950966136868) (lf 9076473701182937939980) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 6241755165) (lf 2048238) (lf 6241755165) (lf 6241755165)) (lf 3260741)) (node (node (lf 12147990681) (lf 8043492064049366286352) (lf 12147990681) (lf 12147990681)) (node (lf 4094074925) (lf 9076743918260092289038) (lf 4094074925) (lf 4094074925)) (lf 16175145137) (lf 3473785)) (node (node (lf 103914386186381) (lf 675616912134291468) (lf 103914386186381) (lf 103914386186381)) (node (lf 954875284611965122) (lf 10335076378) (lf 954875284611965122) (lf 954875284611965122)) (lf 140204713140411) (lf 819744752848519196)) (node (node (lf 3959808045) (lf 1071934785766670344) (lf 3959808045) (lf 3959808045)) (node (lf 1522266157846528083) (lf 1949734) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 3211543) (lf 918828892922937388))) (node (node (node (lf 95118293082253) (lf 1144026466477916236) (lf 95118293082253) (lf 95118293082253)) (node (lf 93696104730989123407855654) (lf 127552744914956) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 729121) (lf 3408207)) (node (node (lf 1252047979033067543) (lf 7896017195049270280216) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1564735) (lf 7305649325995941199894) (lf 1564735) (lf 1564735)) (lf 1675405039931916340) (lf 3506559)) (node (node (lf 12819095695) (lf 10066599958) (lf 12819095695) (lf 12819095695)) (node (lf 57729259987013) (lf 137454926643226) (lf 57729259987013) (lf 57729259987013)) (lf 16980549821) (lf 878296495940796446)) (node (node (lf 12684992677) (lf 1125984578364981256) (lf 12684992677) (lf 12684992677)) (node (lf 16443416787) (lf 945864778902454322) (lf 16443416787) (lf 16443416787)) (lf 3391773) (lf 927837191689322542)))) (node (node (node (node (lf 4630585349) (lf 1080962877555081268) (lf 4630585349) (lf 4630585349)) (node (lf 3288702993) (lf 891787497708077064) (lf 3288702993) (lf 3288702993)) (node (lf 135804116066455) (lf 127556503011396) (lf 135804116066455) (lf 135804116066455)) (lf 3424553)) (node (node (lf 87420906365067) (lf 1135024766928781398) (lf 87420906365067) (lf 87420906365067)) (node (lf 12416639157) (lf 90169483231246) (lf 12416639157) (lf 12416639157)) (lf 136355549880520) (lf 3408225)) (node (node (lf 1269787) (lf 8855211861385427648542) (lf 1269787) (lf 1269787)) (node (lf 17114325151) (lf 107762206408726) (lf 17114325151) (lf 17114325151)) (lf 1684415537855774774) (lf 1144003925214478352)) (node (node (lf 30239724216359) (lf 135247849472033) (lf 30239724216359) (lf 30239724216359)) (node (lf 1679437) (lf 1126008769500200996) (lf 1679437) (lf 1679437)) (lf 3162371) (lf 1135014319085289502))) (node (node (node (lf 92369178460297) (lf 1116992774085738550) (lf 92369178460297) (lf 92369178460297)) (node (lf 32439284441139) (lf 135249057988616) (lf 32439284441139) (lf 32439284441139)) (node (lf 14698569883) (lf 1126035160061362246) (lf 14698569883) (lf 14698569883)) (lf 3359031)) (node (node (lf 82208726765350394861289480) (lf 7600743184681767469072) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 3959840795) (lf 107761669537806) (lf 3959840795) (lf 3959840795)) (lf 139654084812974) (lf 3539313)) (node (node (lf 102815008776331) (lf 8043735271623384268840) (lf 102815008776331) (lf 102815008776331)) (node (lf 1614019) (lf 1071984264730181654) (lf 1614019) (lf 1614019)) (lf 113643749955258445145505848) (lf 918823944382414872)) (node (node (lf 97318121808009) (lf 137454523785320) (lf 97318121808009) (lf 97318121808009)) (node (lf 5436465229) (lf 134148203626534) (lf 5436465229) (lf 5436465229)) (lf 3178761) (lf 954870334661230632))) (node (node (node (lf 1155085) (lf 963880282359513160) (lf 1155085) (lf 1155085)) (node (lf 16443220149) (lf 90169349013516) (lf 16443220149) (lf 16443220149)) (node (lf 2089179) (lf 1108016364310675538) (lf 2089179) (lf 2089179)) (lf 3211591)) (node (node (lf 12080873624) (lf 6346382606463792283672) (lf 12080873624) (lf 12080873624)) (node (lf 8389107757) (lf 1108016359747272718) (lf 8389107757) (lf 8389107757)) (lf 16443662547) (lf 3375485)) (node (node (lf 17044242358287) (lf 675618011645919246) (lf 17044242358287) (lf 17044242358287)) (node (lf 1630279) (lf 1107970178647736346) (lf 1630279) (lf 1630279)) (lf 1144052860663513274) (lf 918841536836894748)) (node (node (lf 368651) (lf 675614713446580232) (lf 368651) (lf 368651)) (node (lf 133605092925651) (lf 130855977238566) (lf 133605092925651) (lf 133605092925651)) (lf 3326231) (lf 954857689941966892))) (node (node (node (lf 774704907479523466) (lf 1117005968225271886) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 104465954168982) (lf 16778362892) (lf 104465954168982) (lf 104465954168982)) (lf 1990819) (lf 3195219)) (node (node (lf 118208171548823) (lf 6420178592157042720796) (lf 118208171548823) (lf 118208171548823)) (node (lf 8523341883) (lf 82466727837718) (lf 8523341883) (lf 8523341883)) (lf 139104933028021) (lf 734172510832263184)) (node (node (lf 270361) (lf 10335035418) (lf 270361) (lf 270361)) (node (lf 57729259986953) (lf 882795691481808932) (lf 57729259986953) (lf 57729259986953)) (lf 1720445434923499582) (lf 819744752982736926)) (node (node (lf 1433647) (lf 7305649318299359805448) (lf 1433647) (lf 1433647)) (node (lf 48934106587207) (lf 14093533234) (lf 48934106587207) (lf 48934106587207)) (lf 3440927) (lf 963877534318641198)))) (node (node (node (node (lf 1122313) (lf 837769597188259894) (lf 1122313) (lf 1122313)) (node (lf 7583703057) (lf 130851010920456) (lf 7583703057) (lf 7583703057)) (node (lf 8120901719) (lf 16778821700) (lf 8120901719) (lf 8120901719)) (lf 3244331)) (node (node (lf 113810124972175) (lf 1135039058432458864) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416622761) (lf 9002749776382260445198) (lf 12416622761) (lf 12416622761)) (lf 16980517069) (lf 3514795)) (node (node (lf 50029859659787) (lf 6715425577628246376478) (lf 50029859659787) (lf 50029859659787)) (node (lf 499745) (lf 1071965573032230934) (lf 499745) (lf 499745)) (lf 140204444672215) (lf 878288798956634136)) (node (node (lf 161631833538599) (lf 14093533217) (lf 161631833538599) (lf 161631833538599)) (node (lf 12249052440094493409292) (lf 134151425392676) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 3227907) (lf 810740302842593320))) (node (node (node (lf 900812294652559497) (lf 900827140340645946) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 168229171806259) (lf 9076842994153359736840) (lf 168229171806259) (lf 168229171806259)) (node (lf 6241869909) (lf 135254024044626) (lf 6241869909) (lf 6241869909)) (lf 3408193)) (node (node (lf 79724190736521) (lf 6198817656675055681552) (lf 79724190736521) (lf 79724190736521)) (node (lf 137451705696443) (lf 1126008768023805966) (lf 137451705696443) (lf 137451705696443)) (lf 1974385) (lf 3342709)) (node (node (lf 981886983818403978) (lf 7896107283534492270646) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 46734412161093) (lf 1108016360284143638) (lf 46734412161093) (lf 46734412161093)) (lf 136905641238713) (lf 1080953530968047640)) (node (node (lf 128104447385737) (lf 76974940848136) (lf 128104447385737) (lf 128104447385737)) (node (lf 5436448841) (lf 130855037599782) (lf 5436448841) (lf 5436448841)) (lf 3211535) (lf 1116985077504344104))) (node (node (node (lf 42334217707533) (lf 1135017068199903304) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339772796967) (lf 1107962482066243596) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761439) (lf 1108019664724607092) (lf 1761439) (lf 1761439)) (lf 3424585)) (node (node (lf 14228553884) (lf 6420178589958019465240) (lf 14228553884) (lf 14228553884)) (node (lf 12685107357) (lf 1126035156303265806) (lf 12685107357) (lf 12685107357)) (lf 1126035163149394130) (lf 3473789)) (node (node (lf 10551816850933027094542) (lf 891790796242821134) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 179226167328839) (lf 1126008768829112346) (lf 179226167328839) (lf 179226167328839)) (lf 2072701) (lf 963859940924637212)) (node (node (lf 1342104577880981514) (lf 8559964864919107715080) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 1089990970954113218) (lf 135255903092774) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 3473689) (lf 1144008874291871788))) (node (node (node (lf 918828892453732493) (lf 963886879429279828) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1107989974287310998) (lf 1126027459587538956) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 66528037642313) (lf 3342675)) (node (node (lf 117659959230615) (lf 8855148809891132719132) (lf 117659959230615) (lf 117659959230615)) (node (lf 4228243487) (lf 945838390623125526) (lf 4228243487) (lf 4228243487)) (lf 1135043461982863540) (lf 774708755769425936)) (node (node (lf 29140078370853) (lf 882795691481792545) (lf 29140078370853) (lf 29140078370853)) (node (lf 99135164195684672269221896) (lf 891802890870865956) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 17114816751) (lf 900827138461597726)) (node (node (lf 3154436111) (lf 9076536749378697986056) (lf 3154436111) (lf 3154436111)) (node (lf 65426780905495) (lf 16509747250) (lf 65426780905495) (lf 65426780905495)) (lf 3178789) (lf 1144009973803499566)))) (node (node (node (node (lf 40134926082057) (lf 918841538581725238) (lf 40134926082057) (lf 40134926082057)) (node (lf 16174686383) (lf 1126007668109508616) (lf 16174686383) (lf 16174686383)) (node (lf 5973385241) (lf 127556637229126) (lf 5973385241) (lf 5973385241)) (lf 3162419)) (node (node (lf 113811198828687) (lf 1144050655733727352) (lf 113811198828687) (lf 113811198828687)) (node (lf 16711622825) (lf 882783596853903374) (lf 16711622825) (lf 16711622825)) (lf 16913400012) (lf 3309929)) (node (node (lf 10404369013426366930954) (lf 7379535385880762466334) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 96718788214909369626001440) (lf 15973138454) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 140204310192311) (lf 878296495538143256)) (node (node (lf 57727112241189) (lf 1949729) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535523106831) (lf 1071984265669705764) (lf 44535523106831) (lf 44535523106831)) (lf 3326211) (lf 837761900606865448))) (node (node (node (lf 106507) (lf 1116994973108994106) (lf 106507) (lf 106507)) (node (lf 64325524299827) (lf 78074720927756) (lf 64325524299827) (lf 64325524299827)) (node (lf 6241820749) (lf 135255500439656) (lf 6241820749) (lf 6241820749)) (lf 3522881)) (node (node (lf 79724123619464) (lf 6862900443329807499280) (lf 79724123619464) (lf 79724123619464)) (node (lf 4094124085) (lf 134149948997646) (lf 4094124085) (lf 4094124085)) (lf 13577380161131920359472) (lf 3309943)) (node (node (lf 85837127663781805736280076) (lf 738665108095639560) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1459208065542299652) (lf 738675004639838234) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 136905708339384) (lf 878288799225069596)) (node (node (lf 1044936280432255140) (lf 639585916427550728) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 5436416017) (lf 130855171833894) (lf 5436416017) (lf 5436416017)) (lf 3375377) (lf 819749701120606252))) (node (node (node (lf 95117487743115) (lf 963882481382768716) (lf 95117487743115) (lf 95117487743115)) (node (lf 65424633258023) (lf 1126007668377944076) (lf 65424633258023) (lf 65424633258023)) (lf 1144034166482518174) (lf 3391821)) (node (node (lf 47832447000599) (lf 7895918115857467949080) (lf 47832447000599) (lf 47832447000599)) (node (lf 16980091061) (lf 9076491721079005593622) (lf 16980091061) (lf 16980091061)) (lf 66528305913909) (lf 3383707)) (node (node (lf 105014032031887) (lf 130851413434382) (lf 105014032031887) (lf 105014032031887)) (node (lf 117661570228418) (lf 134150754304026) (lf 117661570228418) (lf 117661570228418)) (lf 1711438235534327868) (lf 1144003926019784732)) (node (node (lf 3020201997) (lf 1125982379341692936) (lf 3020201997) (lf 3020201997)) (node (lf 12544308438262509879364) (lf 891820483057057842) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3244315) (lf 900815593925050414))) (node (node (node (lf 43433863553039) (lf 1117009266760155220) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825655849) (lf 675618012786769934) (lf 3825655849) (lf 3825655849)) (lf 1621361844068098120) (lf 3359063)) (node (node (lf 10330573028833030774806) (lf 9298077833243826683932) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12819325103) (lf 1107967979624382486) (lf 12819325103) (lf 12819325103)) (lf 2023543) (lf 837759150552727568)) (node (node (lf 1315075283132653572) (lf 107756703236129) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 110514274869385) (lf 130852889968676) (lf 110514274869385) (lf 110514274869385)) (lf 140204310388927) (lf 954852741804097566)) (node (node (lf 130854635831471) (lf 891787497707978760) (lf 130854635831471) (lf 130854635831471)) (node (lf 16577650899) (lf 135255903092786) (lf 16577650899) (lf 16577650899)) (lf 3162407) (lf 900827139937992756))))))
set_option maxRecDepth 524288 in
private def p28831 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aca2f0c6a30bc11a4e366869c8b631b342d846918d961ac2347c6cb0d3511ae349846a8d1b1a44235463d8d1e11aa31dc68d08d50c7e31e831e8b3f18ec18f40038b3e000a2c9c5930005353e1978c6482a305ac0a8415382d6054a0aac16b02a902ce0b880b282af05ac0ab4d438596353a691c1711a8534662c68d1886930cbc1a443d386660f4a1e8c33307a131762c68c5c868f0cbc1a3435d86620d721adc33106b50f5619983d487af0ccc1eb418982e606220c3c173030d06360b9818c99b30cbc691469985c23362307c6c50c1d18fe18f846b0d3218fa6bec143026d17de2fb85fe8c6b18d418f4641863e190431f4d7b82b2028a1afc33106bd35e60ac8d0c86bf0ea41af4d61816e0282101c04b1ac108061008325040535de63185f89aeb0334099451d81e6147407a4d7384aa0fb46a345bd8d1616f26b8c52b0a191a0e33586ab0d0535be3108c7a9adb143432886bd8d461af22fbc6cb0bee05fa6b5cc5f0c8935a60cb859b8006166c3034d6787e6358a6b2c15901f1358e1ab864f8006193c36685929ac305640544d47993e065a2edc10306f2351c2ed4d5f844603026aec22b018512f62c684bc9ab7082c25d44f389e615a26acc2d10abd355e23180dd1aa2054c6aac5eb0ba1354e243848900650e5e19b83b7072d34de2358d3702ad2d4608c822f16a10dde20d833706ed0d3624e834c9aa3106406e80fe9a9f162422084e10ac131ce0018c7302393536267833307ce0f522e1c46b0b8603fa6a5c60903293526690834085170a2c0d64d478c8219726a2c6ad0b8b1a5c2e24d43842e0f0405845a985a205b422485a88abb05b42ae4d4186620dfc1a44d3f82e600222aec44905a2157269ec6d90bd31a5c2f44d3b899611ca630c37f006917d619884cf18c116ae2d585f49a730dfc01845a58daa169469c455d8aba04f269cc67d07b933fe1688449028305b40a046118d56184236fc2130169175636285d48c7318e418f463199fe0c7a05ac16f016917062ea86c50b8118be2d586308bcf1b7c31745a99a7215762f485a90db2157209fc16d0226179c09f45d98d2e176225fc20b097d34e616881409a6f17ac34645c38baa1b1434845a78b4e170a69ac6a50bd71b7c2f54d159a2a19f2699c099095d34c6197834c9a5f188435cc6cd0d7134b61e48c85046534ae33983c88b331664001462d8c5a0912694c10501ed34961978d24831705cc0c54d27819a13d2692c3e90699348e1c183489a2f345c0c04d219a2e05fa354c5a70d51197e02f80088cb31aac32c46158b5618521acc35901f1168e2d1865f072902d605a85c10b4a17540814d1f86aa34761a08d1b98e2193268cc217078212fa368c6d30da1328e65181949a2f17f4324c68b0c9118b63168d158d8a1b52689c5ab0bb5344601680d49a1f06140df4d0d809604e2685c2b7027134261e68673800619cc3518598993b008c2ff85af8d9616ba304c609193a0d52683c25d190534162028cfc9a07012c0044d01863e14bc67fc6c30c7133f6198835e99f704a4004412b825600220f0c2c103c1335e2358cd707c118ae2d1862b048d33e6182821b03f91b7636e86df0d9d33de16b8cf585fa0cb2679c3e901a933c6182826e99df0cac676c32303f933ae03f807d11ad33a6266847299cf0d141c34ce580920022471c3450735237646e807b11c518de31b831e86970cbc1a54cd399a60c7a671c17303793386198800899bf01240374cdd89a2148234cc5ab0d3124c62c3858b12611b0e2d286c28bcf11ac2f386d30d1d090e174824299b71c5438b800899b301b40a54cd78d1e19ee369867a8d2b16a434a846a8b5b11ac34685ad0dba15ba5cecb8d07e62e720f0c43f03c11876032800883c307841cb861d0cc71a5c3314cd5838e0472669c6350d771b7c36e45c78d9a171a121c2bf04fa08bc18f86bb04853346369862a999f05cc65c46bb8c561b4c31b45df8d76177a666c48d0a81332e11082db030a07b2664c6c50c59331e2688472998b0b6c1294cc3852e033a660c2db04420cb265fc345071932f617e82b4997704340674c95879a32542e34cb9865e0022300cc950c0132de1978a5c8c07180c2dcc6bb0b7132d62b885268adf161c2b74cb38da6179a658c58d097a0c7c35486ab0c7519fe36f867e995f1a94332c6df0cc932b6268817319570cbc2394ca984a2063230dc31f0c6e168c30d81e0994f18142e5c6a30b95329664d83528ca71a2c32945978b2e000a651cc770bfd31ce63985de994318642cec0030b3716742cd45a18b42182264fc60906ae32762d086548b2b165432783568bbb17742dbc6cd0b6d320e64181969937194c345860699330f3464bc64f192b1b3433746438686164632185910b1f163c0014c93802a060a648cc710cd9319e0018c670305323e12f83f1190d323611a8c85079519d6345867499171a8c3394c8986fa123a643c3cd046e321633a868b0c4d320e30085950c4208da118c231032e320662f862098ff08cc63ec6210b2a18040ca4c7b84be08da63cc61f18ef1b2c2fb4c75848208d22dac6cb0b691896351862498e71aec2cb4c718d96190a637c2af046d31b602380b7014931ae0c08c698006319e2fb86cb0b1d3196023800898c71b3432746178d76185a630c40507ad317e366860098bb0ef410a847b0979) (ReplayFast.packedGroup 6 0x321a791c3f304ba321a790c3610332125278fc361006131e60008c7904693c7629884f68bcb04f40a985eb0bc93c6e07f86398baa18e278cc2fb02a93c5e16885609e2b381c11b4f1386e214ac1a084fd09093c460f4818c9e1f0e041ad4f0d9abe00ba785c28f03153c260038227043602922e0c28d084604042e080b29e0f0a342964f0583ce078c1964c9187921a7e648834089fb192434f434d869a13f2781c067019d3c061f983c89dff050c0994efd871a0d7277dc3d901a93be612481869def13745844ef5843a02640604ef386ce0cfa778c44b19f93bbe149826e9ddb063414b81889dd709245f4c1b303152f8e5f4836917c53ba620780f69dcf15042914ee585360352771c52b1dc33b2c2424edf889a114c1eb4edd8736128a28ac5151cc93b6e1488ed09db3116c22e84b49daf02ac0524ed184420b5419643439da20d0a76ac67707913b4e02180029da332441e54def833a064c6f785fe89e70b7c24b84f31a613b3e25082df0ad112ae255821f09913b361b3848306a63b2e329869e9d9303ac1ab85cf0ca93b1e2b885209d8b317c63183550a0a06526a4c0151a9139b612e8e6c9a6734cc25645158a2a11ca761c51b1c013b0620384d307a5333614f8ccc9d7f08ac0624ebd834a121474181949d7705240674eb9881e33f275bc39906913ad62608d8b061a12b26c5c4c1096116de03a80710446030a15dc4c1094502362db85c7011a362c07542b985720c8415d491d829e098448e4eb38076167268bc0151a2e0d02758c19903153abe17d85ac9d5b0bec2b64c6187b6318231fc2fb0c7d3aae09682b49d5302dc0184ea78bd204f2752c1a503253a8e12e82329bb337646c64ea1880a0f5a74fc3eb01a93a7663b81809d37005419f4e9987b60d0274bc62504653a560248d589d27050c06b4ca1802a3282748c14302693a3e1f383d29d1b13fc2b74551997a1542745c25f1a8d3a2600a83429d0f067c0c94d21802a3482742cc9107913a0e2d086a09d0318a463a4e2d833238b273fcdad06ad142629585089cfb39dc0f64e7b839217f40bf4e798082167273bc17308e539d668c8d451a45383e70784849ce7043406a4e71802a05fa352c6a51cdf1aec2b64e6d8b360652735c00b0b3939a61d0866b0dc9399e68d83529ccb0a5429f4e6382960b7406a4e6185ae052a72fc4d508660f5272ec64f06a5396e1b084929cb30c1472bc29304e1395605480a31ca708740624e5187e20d5a31bc6d10c6d393e24684f89c9b097c0ca4e4b86020ad2724c2650329391e1ec83d29c8b10cc6f54a7f84ca29fa721c2b50aa939063128e3f84c208da71ec33319c938ee1998d029c730b6c10c832c9c6f08e47184e358a561212654c1731951064612f81909c670f6c2744e3184be08ca272c52b09c938be1ed84e69c5b08e40c54e2b84be38a60ca8e238332388a713c1b70315389635e86049c47379c0c54e21820a035270fc19904aa065270ec1050061377e1fa8dde9c370fc41aa4e1999a615b270bc29703893856124818a9c2706dc1c084929c230f24707c36107da0d72706c3ed06ad382e1f6850e9c130e0c1a54e078c4a1662702c5531c07113c2a74e01852a14f2690cd21067d37666ec85fc9bff0dfc1ae4279904e09d613c832304e937f61578c7a9bf706940ca4df986fa0d226fbc25f13a137d6249848f1be70a7c29e4df1837614f26f7cc771b1937b61f183d29bd713541eb4de98b220cfa6f3c239046537962b5850e9bc714f42484de184c237226efc26501d537761bf834a9bb70df41ad4d8d833a36326ecc00d0b39375e0fb8dd584ca065a6e9c5c701d537462f9831e99e333c435f4dcf83ee065a6e6c66b08d5372e1be835c9b9309041194dc784e2371614980f49b870d841ec834a9b83143423e81949b7f0d9c1aa4dbd8a1a14242c382f50d2b1a542b64dbb816e00ca6dcc105006936de1b783549b6b08e46d9c52b09cd36c61a48d3106c20f646d7c3551b5b325c1e44dab8b9616626d4c105005d369e007859c9b4b167431382329b4705640504da187b20f226cfc6a90979367615882b30659366e2bb84ac9b33139c6cbc6910c3d365611c82349b2708e427c4d9186d20d526c7c1a71b1b00340bf4d8b87da0e7467e4d8983de12dc2584d87848236161198c7998f2060a6c1c01102fd36060248cb89aff0cc446e4d7d87b60f226adc10501a11a5634a86e69ab3050c03a4d51866205cc6724cf18cea0f22675c5931983318c1aa4c61879232441a148dd82e633a2369c0491af91b361988ce48d9715ac28446c58d5211aa359c02901851ac628783cd0ad610942aa45db820a318221ec4210bb5078610881e0827f10f409f46ab852233c2351cceb11b91a762c68d5a869b0cbc1a64377876e0dda34bc16f1aa10e5e21f83968d1716246ac44bf8b1a12fa32dc297198114be2c5852e827b05b409e456d8b0e15b2057c171015d14b62c5852c8ab716242ad40b182e202c225cc58d0971040e0b7810281ff05bc07f40fd82de03f2080c16f020115862c485608ab316242ac455f8b12157a25dc58d097518ce34b865a8be71a5c2f940038c66000a314c6330c51173e31985ce8bc71a2c2f145cd8d1617322d9c68b0b6519ae355866a8cc31aac33046818d8a1a0233ec6c50cf9195e36286568d0b1b4c342469b8d46)) (q (ReplayFast.packedGroup 6 0x19dc62f862920e238c283bc367033e352a83ac25d1c5141ce27584a0a0e308e41178eb09f430fc47d08c7a81c705ac0b780e2a0df130472d506d8332124a835c3f1079141a62948522a0cf09447138a24a0cb194c33a8fad06723c02831c16501454186265853109e93c961308f24a0bf06dc2f3505d8ac6127a7cbc3f51f2d3fc67f8859ca0b71304249505983aa074c6414be989ee2fa429f4e5b8332396a82bcf110bce415611c819918fd3fc61fa8ff0a0a70a441384ff18b9a19d47f85051808a413e1578f14a09b00d40188227037d412e1fa82610b3234242e5862501d6046471f504984c20fd469650479c0e38fa821c2af208541162b184faa087097c7f94d13851a344a81bc3f50792097481b5041807e28fa81fc041157104860a78120a07b3ce481e502587b6409281ec3db1ff13fde1ed8ff68cff19fc1fd503b8c6214b281cc261203940d612e826117a13fc67f88dde9fff01040a790350b313e0e020814f1ffe16626eacdd507ea3e0a689c1031a261ba281bc66f0cee317c31481951c5a38c26c9c5291b2540d62e580ea99e30f6c6784fb5801e3ed2819c3f51f4238fa818c4cb204d40be246853ea05b2e4c1c089f0a05715bc814c1570b5716ac37450278a6213e2812cf371ff1408e2988520a0430fb41af501f87523c3a758ceb10329407656f825d1691406e12e8d689b67187c3488db2a033103c1af501784ba369278ac25d1e2937a600783711bd140561ec8340a02700547bc4e9d83323a7274dc38f1d35404620483a719f9403e0fb8e86a01b0974637500b881240261d28cfc9a7b34f4345500387b6400a069c23902760f1406980fb01c9401e01f8a48a00b181c0ca50039da63fe2800c0b700e13ffe2f0812098db0ea46364cf187ea09846788d709ffb19d435f4ffb860a07f27fcc6770c963fde70883409feb0abc6834ff383ee320a7f8c11707993fbe115822900653fb614a854098c30fcc63046658c7619941d04feb8cc211aa7f4cdd3046d3f9e0758119046d3f960e682349fc70d9c7d6464f8c9e3eb27f0c0150026293a6b6cd6d1eb53f7e008803f03be319a706c39d1c193f762b885549fb7067c0bf45f7833e17dc7434fd987b63c0264bcfad192e3c026d6c3f307b636b47d64fd7818200ba7e0c2411f813a8e7518c811df1341e0fb8d069fab03ec0714fd38bfe0d9c295868f09093f4612e8fcb833a328c0c0491d87ee247277cc19f1f95321664283cc9ba7374c31041b383663be27e7c571095d3f360cc8e4c9f9709740ca4fc99d0a3a227e3c25f1a9532661f98c991f593f161b389f29f872df40d28b6c9a4300bc1b081991a41321e3378c870b8e04540754fc18bfa060a7dfc3db1a913ebe1b483db1f5d3ef61b483529ccf0d9c7338f629f770da47c54fb9843a0cb27dbc3f306ad16561f985951e013ed62c88f669f67155c2a64fb18ce63c027d7c3411a363eb61f983549f57050c0684fa987da3e027d3c225045601ca7c4c3c9071e3e227d2c25305ba03427d1c2d304a51a7e780800f06d21a7a31fc16b0c7d3e8664283c89f3f0da468b4f9d86d237a2499c5710a99245e325834091cb24cc48b80dd11c9246602282af11cf381c11a48d991b2246406d88e691b3038406f88d89d2f09045664d97843a030a0f5c1811d2e17ea0f2c1eb03ca0cb2274cd9709d13e6e2b885229f33067c7cbc265032a38967128d709f2b09047184f93889e12b27c8c0151e6d0f1e7c483c69f1f035407d80249f1b0d0468d8e1a9f17399c1a04f898cda31c47444f6b86ce3daa7c3c5291d8d3e1663b861f18e93e0e30083c89f030e041ae4f7f8b8e039a751c2411d453df66b583409ef70e3c74a4f79808a0abc7038c749eef0fb412a85290a493dd61578c749ee70e3c7444f7186d2067468b4f6f843e07f276ac3f31e6e3b5231fc5870c7d250e0b789429e27003c78946c58b1a1b12680c16f1a01177602285dc9d5f05ac757443d82de10f20f0c3b903c1167e174859e84d309fc1344ded899e37b27a4c2171e9105fe008817e9e170a44785455d8b1215727abc4231ead3c5e2248f1683870fa41a541c183860cac0e04f0788463c1a65ac4d119693b1e2688ec69edb0a842a04ec59d8a12127b5c3db1ed3386c1f88dac9ecf003c1b883409ecb13042484f6386ce3a6a7b0c325065609ba7afc43f07293d261e080b11a8a3d227aec32503d93d6e1fb83549eb308640fe45e783d206222cfc2bf04fa167a134c2f90832037c283818f020209a42f385d09eaf0a342974f55881e0d727a9c4d508e53d4621d85588d8b0f043628d188b47168c31e4f4f8ab639bc3674f4d892e12b27a5c4c1095d3d2610b84ba9e8f06dc0c44f458a62123a7a1c53109213a2e1f88e8a9a030a342118d009e83176407f468b88921a2a79fc68d1e7b1a041fc49878b4e167a4a1c0db050237440ab417f83be05fa478c16d02e205ac459802911e125064c38943033e25024c3c19d034e261a2eec16d02e205ac0e681c9023a1774044497d931e09044be4f3b806a030a79cc04100053cde02280029e6b053c0714f3385c63cc610c81ec9e5f13342b1855289e707a47888399094613cc2524f2d87ca34c2338c6230ce208d41e5823907b2035a795c3db1b653b6e17e818d1db6062a794c37d092516562ca866e9e4f15c42564f2587ea) (ReplayFast.packedGroup 6 0x11470341a1820a3c32072c1f70086002c056859d0b2e039430386190b72373c0c981d70112095c12d81a1055e0a9c18f85f302a5144e19881731f02173c2898472a0970f9c82584cf08960f4a7e3c14b019d23961f88fc691b323644724121808204825c5caeb17460fdc5c55067853203ca832c2bf20c918be31786e8a0cb0a1431a5055820a03d2827c22b0181412e26783d4a08b0c14819c21f065940b626684fb09ea0a6c29f4d9b874a366a813c4c10946127c1718568a04b0dbc72e500d81ee03d47f8c30704e13fa615c82b7060204d2748c0051d213f9e22a85549fc7112c1ea4fd587b63242778c7fd100a0d444054eaf8266114409b4bcf83ee2f3a6e9c251031535566aa815499e3097482c80e492870bcc4a146c582e21b1264cc5871d5d16a62c485a898e70ecc25f4c6f83ee2a52636c29904a519460fb80432035193e0738c7304650aa61ec8e92823703ec77d40e59e2a074480d40d384a20352046c0e5011a0fcc08d801301a60d9c7f18dad1932419432886270b963f9c12e8a5517920944788411b811a046c08b8dd31789039604683f301a60d9c64c8fe30ca2172c3128fe704ba195464b83d916e20054072864e81a70234154811b1789023663780d3011a3bc463683311e2239dc1288bc919e22f342688bca9f530cc463240d39de20ab4636408d82362f147788c6d02e631bc19880d30002046c12e8009008e0abc11b86211576053c0fb808c9de331b4069801314aa043c637833101a605cc004804d00260974778835f07da0abc11b8a6f0c4e237433a8d7d14d53bc6069801314d131b6069800f002a27c4069801518de004c5278b7104ba3fd41578c83172a2a3c0f78c6c9dab063482a818898df2eec0698015170e0ab4511c01314c1034e637811b01a6420c8288bcb07ea098467882af209e40cc5e684cd1da9034e51180411e72166433b8625213641441578237046a2f1c12a8cb507da034c1e44a238662426c2688ef11cee288a778d09b20a22a842688f79209e158c5e3857107523bc42a64f7f85aa0ad276ac3d920f53a6e22984b49bcf158c2a64da79bf635ac7b34c8786c23a6a069c0410b26171c1ec814f01a608e41178c869a3b015c0114c879faa0352069c0410b3218942e583d9029e034a511d05116e1173e0db838109290ab612e9056823711d451182a90236321c156800f08ea0aa42e781b71412420483c4c958c4e379a156c00f002a2dd484082ad06ca325a643c11b08ea288c1548d1d008a3b54157859d07b20f6c3138bdb046a2f7411c8b8f899a4112154c2a9022d046e51184750236003c1548b8f140206dc2e7c18b04720abc2e74b8f88ea0aa400a8b708c1b05cc69d45cf846a419431342a9801e00541f9825d20ca181c3138197032a08dc119820905520a140d686130c1a176466882471fb236b433783651efd046e5118b8f0996011476a82af0b3a0f643138d95204d045e1f9825d0b9e321c08d81171fd1173e12e83f30b32342483f8f1481cb046c08b85cf0c5208d40728c73847203ec06a4b8f9446413c1ed8ed481a73e0c63980d304692e361ed8a6380063fe2511cda701b209d45318b8d002600540078a23171e0984198800f002a11d48068ce911ba0abc819902d067220625c7c331002a2e6446e8c4c9447036413a83c30822288c1fa82611052209c6748b8e971b369c83e8b8c822b0fd47f8904b0c4e38fc08a811b19293e460f7839d1b15377e6348d8c98df41445dd4a639b4e3e441ed8a631bbe003c83c8fa90cee18a4637901384ba2f2a7d4c3db07923ea45174ddf9f220f6c6d39079171b41445e54a639f220f6c6d38ddf00260054007907914472e3451181b714c5377e7c883db1b4e41e48288bc0822b377c08a904a9f23369c8098f91002631245e48261172e415c5355013802a3e4683e905117b52e3e8338b8e9b4f369c8098f910662409400790a9214e0f641ed90a1214942a6198909f16e1429e157833104ba08dc313867507920fb47c0909f13e142965cb909f82e6331a812cf9109a240948278f371ff20f64813905104a22dc284cc0391a7d3e4600a8f911ff20f641ed90a1209f01148278bc8a027404c5c38bbb055e414484c800f14c2417c51050139b4e404c6118563213e0f648304f7787b6090427383c91eee08ca851c5311d8d42862b19060a13f14c426885631e3a08e484f82550ae6148a84fc0150466361431381d90c923dcc252509d88a6149a6d3cc47184e369c625900d213741445e6500d802a003c5cd8a3104a2389a6d3c3db1b4e189c8068bcc9b4f19d41e483ed1f020d7c5188ac30082369a84cc013007a3c5278ec4cb1e39425e2b184a4a12b097c6e750938982123a848c5630941423e1ce8e7ea11b0d9c70d908b8ca219543128e2b8b4238aa838c3f120e1396e6318c5f06a6396c0c9508987b636ba843c3250569324600a8c90a10b07642524f7f82063dfa841d051178942061f982611a3a0ce48328c991f5a189c3288e3f20ff172c08c80ea9ba70d9c022864e9a3b0fcc130904b190e046c08b8dd31c7d321e1f98c870799344e1b38d1d1fc50ab6780866f0d72171c1f9903304c20ab4287850d01ce344c2b6507b8ac641ea83ec045209541ee27d84f5047214a41198d2f9a5e143283cc2af2065298e53185e7171941c67d083c90cde))) (q (q (ReplayFast.packedGroup 6 0x1ca044c3070111023e0fb898080e70174039816d02de1c440b888a50e26002404788cf0446017c060408f82de05b402e87110e2605ac4668073001205c4452808f01820ca410e88d1038e234c0978cbc811f05b40b7805d0e221c4c0398ce512b217744b7407382da05bc02e8171114a05ac466808f0e221c4c004405d80e60c1c02e812905ba0a3c19681cb0296048c34e82231b56061c18b41cb830e01cc16e816f02e236ac183828f065a16ec33181e08253061c02e8073060e118c09481cb1f8e056413741cb8252072c0c3807302de05c416b837b0dda1bac0f0809b00110dee0e5818706f601ca094c1cb030e01740b7817102520ca416b8ffb01820782094c07308c6072c0c3805d060e05bc2598fc7065a048c0488129043a16ee10d802e88c7072c0c3805d00e60cac1488fd708c612ce0928e6088c700bc1bdc095011e0c5e0b7814883c322ac45481c71159072e0c3805d00e60c1c170866306563c2c0f6418780e605f6183817c80bb01cc183805d02fb0a4c044c0ed04dd01760b7817100ba02dc02386ed0dd6002202ec073011236ac02e8067017605bc7fd8149812204a609480090e3a071c39041298e3e071c39140918e521cac004408980e60c1c0b7817120f200bc454829119f222ac0e388ad19ee1174114845b0966267a039c089028601ca044c073011205ac0b787170e2a33ec039808902d605bc0488171114e1c5c38a80c102563432048c17102d605bc04488a70446087446a88d7038e236c039816b02de022438b871519f502261498105039601cc0448143028a0784071817d05261a7401480c902d633dc3b680910272113405480c081130c5c23180c702d605c445e81291196032446284e1063602240ba81868113031c0b58171117a04a446580c9118a138437986f1020a01cc0a28143029233ec04488b9044207b20a4c46306360c5c0b8816b116e052445c8177030f0e542b0414985260dea094c0c7020a01cc0a28143052605c40b58129030e22e40a4802d03160dee0f681cb864a09ba0a4c17102d604a40c388b901922314063810500e605140a1846908ce005c46081cb0696062c841804b0d56127445d81491185072e0f682250442127446488b718ba230c23d86ad066e18cc1bd418782e205ac09486f30de201cc67d808983b205c4064816b118a031c45e86f30de20414039816f04aa22fc0e381cb11761aac45b818702ee258c841812b0096231c4a980890b76172c07483ed078a0f444bd41298192031c039814502860a4c0b58027005218740c3817d0d3a1d8c09480910ed91d8e1498029020a1dcc3b1813912070bf41374763886215a40e1839a812305ac094834b0ec60e6c048469d860a3ee20bec029004e03240a1846908ce05ac00b817d0096413c4818909121a243c23d869d06f618cc3568c5c8d3b0cd419b839b1215187611181e103d9038e11181ec8123187419b869c80e7024403980e302fb05ac06385b921060b841118067004e062c0f64073812205bc0b58073018e336a039c09100e605f405b908282fb024407180c9210600a40be877383b205ac0138029030e0d1c3b187670ee60cdc3bc877b00111dce3c0877f00111d9e3ba87770011038e048816b02de336a048c07302de05c40b5804701c61d9c453809111ae071c73088da8edb247c0e389108ecf01cc1498047020a09bc190814a8ec725240ef89768d3b248c0e389148c3b244c0e38920872b1b54664824681c701cc023817102d6038c1ca88b881c701cc02380e3072b0b840a541e1804e031c0c540e382de05ac46a802701c505f61cd80c90695038e0b5816f11aa00e412a80e3020a259a071c16b12060e54071818912f1038e0b5816f11aa05ec063890680e705ac12a9081213601cc0138029020a031c06481870c3a00e402e80e3121224340be834712160cdc4a4896512ee00441ca417da0f60ca406040e382d6038c0ef894702fa24140bc839482fb05f41ca40e382da05c40b5896d12a6258c0f080e28c3b426c8408073004e031c0c380c9020a00a40b582550b72187419787810ec61ddc3b6817712da258c4bb804506720e5230ec16b2136420403985b9004e031c0c38105052600243b587611ec205dc67b896d12ea0abc19d45b98eca1d9c004433b8ee21dcc004407380e605c40b5909b1172420412a8105018e0cec67c88bb038e398445f433b82d605c445e88b902de05b445b818702ee25b44a98963008a3cd40f0c5c90b72177c66a808880e705c40b586f30de201cc30e88c280e705ac0b880730d3a22fa0a4c33712aa07dc4bf4073a1360e3c0398039009e05c40b588b921020a4c12a81c7117633e445b8105018e03240a488bd030e231482281771192258c0f0833b0729426e170907d0296018c841c17102d61bcc3788008a10305bc0b8816b114e41f40b8816b02de229c46a869d11b6071c46b8305043a07f283fc2d7056941f60338d5ea0f701a40a55079805e0a44331500582ee2e6a786c1af03113b3675990048cc70b8419682210cc5399e11181889b57049434ec2d71979198e111802e872b36ac0714051833e00541b38e671d9a0d4c7c58655087e16840c98e5d00a20ee41ca86630d5a1a72701c2f702a933d61478cf49b83130c76745cf8ac6380c79745978d72317c63183f104be370470d42a79bfa) (ReplayFast.packedGroup 6 0x1e8c427897715ce06744e942698e961d5c1a88750839714cc29b829f05360a54150803512ea13b413481cb07d20e12255c09919dd072e01a802f002e0c9c195832312f6033c09d84ab0f261f6c39087f50b120b2c4bf8cfd08b60e9c060876912ce0bcc10681ca92ff001422984570152030483e8069094912ae09d846f000a25fc229844b08ae11542a680a9056e030409c84ab130305cc4c0497f827611bc0b98cfd089a116c22c83a70182153483e80691d2a0adc4bf89818f3640144b6497f88de1534255c4ab0f661d845a8879e8957063c5e64269806a00bc00b827b0ff21c943cb881309560e144bd87d9031e25fc67e880b08b209a440a497f88de114c2258455096a15345ec497b82e60c9c1958cef016e07b44bcc8e3094912ae2c4872502de1fe400b834506fe0f8c4008965088a03dc40580df083204042ea89770d1a063c1d783b90fb22014255880e92ef2bcc57f83f115ed25d61508ee492e71c640c7872092db1efc033874692cf1ef4033874292cb115c079841085570aac15785ab8b56054a4b1c58d042a18d226fc4df050e14b24aec2fd1cad23ae00282b905fe23aa4abcf6f095916ae2d5856e92ab209c1a8881892a711bc7a6854c92a3114c1ad494f873234c24a4c0f51cb203e2461c46f1185251e4688cfc928b06740068710928305cc00b801b00321ff43cb893f891a070249bc89d1102137c40949338f6a1edc23b87a2924f0884671492385b20ada48fc1730442247a490c173123f0b540f6491b853a001403a80710442009c6714915800a3fa2489c3af0741244610c81fe921f0b547ae82b4921b00141698fe886ef0d441bb47cf8f8e0cdc3e7490b8eaa0cdc3a64909805a338a02ac05300aa1f1a483c173093e08940f64905856e024247dc3af023923e669e813c91ef280c51b825f142923d623a817300ba25044b981a5127d23ce10b80b291e30f9446148ef889a33f202fc1050342017c0174063820a033c03182e11f8d23b60ac80f491d704d416b82b691b700fc52a48d7832e329c07548d5946a27cc1208a1491a713447ee48d1889a0f5a467c4cf119b0f8c46148cb86663d4a32fc33102e63d1c0db865f11930e0401948c7864e0a5c7e348c59e9606fa19ec3670679230e7f183d2908f327c0c94845908a211c23948c185a60cb245fc1a51e2522f60078fba9177003c7d748b987da35c245acde50aa922ce0c483490936124a456c04b02c23952454c305014d229611c818c8ee71bf40c786f88edb0f64780476383ee1c42321c38f0c851cae0d287108e530044633472389a2149238fc0230b5e163a38bcc9d032918fe163863e8e270fb467546098c12065a388c59b03251bce0058eb28d9300540c046c782ae17cc3738eac8d4b330431046038116180c0c94669801a0674635465987b63e7a31ccc75001a381a319cf410d911876002800708e5184e2b1854e8c1704d415a45dd87da34b22e4c37d069516ee2dd893701ba246a2ddc0df01b6249a297c3311ced146e2958ebc8a2b135473b44b389a224ca253c1ef03ad11a60fb819288cf0a7c231c22103890dee1b784851d960d521bcc1af1cce00da18dc3671a3d0c5e0c58ed1031909de6988384848b089c06241e1830a13ea0e5c16b01b60a0431c80fc830f09f41178244825315bc36e8560823b10e4047c0e90c790176094805c80e70d441bc405d82da01740b5807302e222cc01388eb011e1cf4478873f08d2061c334811d03c213fc18b81cb04ed0c5e39e873f00f20e8c13b431386a20e8a0f0c16b02da0174047817111661cf439f81e104ef09dc47941e1830e19a4371805d02da05ac03981711166009c475808f11e201e4234846706360c4c00b81e10d8e14bc47c856f074623ec28c81ca83c319641bc81e106a215bc47a851f11f5061e0b5816d00ba005c039808f11e205c4459802711d611a4233831b0d86195c18b88f3030e078447d84ff0a3223e423e852e862f05b40b5873d0e7e05c445982778126002208ec73d0e7e04720c3c6570d8601740b6816b00e605c4459802711d6023c4788079052611a4233831b0626005c0f084ff0ade1b9433583a306a223d40c3851b0a5e23e20f0c1cb06f211d423e8e6511f1072e1a888f501e209d2047c07300ba05b40b8816b002e023c09488b311e2009c82788eb11ee11ec0e588f301823bd411188ef11da078430786a718b9078618e831b035606b40fb81df1289072e23d816b02da11a423381cb11f6317418482930d5a18cc1bc835111ea03c428f8276839711ec097417d843e3fea097c469063a0c4c35284bc81d31a14215408f811e116c039805d02da05c40b588b30e7e23c439e802711d603a408ec47508fa145447c40e982da01740b5807302e222cc01380bb005223c4047801701d23fec47781f712ba416c4af40e982da05ac475846908ce0c7418d81ab0c16184c30786bb0c661a9c1bc834f075a05b40b588eb0626317447b84a70239023e047816d02d601740398171025e05f447a80f1017603a20c3c47508fa23e428d853e823b15b447d40e982d605b439f873d19ca05c4097816f04aa3fec477818712a2253c02280e90b92177c08e81c70cbe23b20c3c1f7130504be45984571169023e1f68cfd00e601740b6817102d604a445988f111e602ec1a88957011e3fec477412982fa)) (q (ReplayFast.packedGroup 6 0x281e2378173105a27ac67e80f71112037c0e585071136113c1eb8977033a097c5724941802e006c08e829b052a0a8419587251282007c37d87fd018627a423a8a07090e203a503c8050e4a1fe425b8215076627ac07b880b01be281c3ec84b11413063c57d4a0780f202543b584bd05e627de69a815693d70014195832308aa115c25681ff015127a629c9011071526fe37d8805000a1f64052818f00fe26fa4f2c72100321be24ebcbd3034e2dca406c80d13f527360ac80f281fb175407e480d940e09044f445d193ea275c50b401b853e20344f2811d0a72006c150871905361e5c14a817304f60cac2e88487139a03dc4cf89da939b1c643cd817308aa115c25680f30ec2036c5838afb04be072a2e8c7190f3600d43d189cd0842115422b81030f761d844dd85d105ea036c79d85eb00f2055a406c29b053e1e5c08e8295054220324f2c29b053e1e5c14a879b000a0c9c19189e50ae6113c22e82b70f661d843cf813916a12796150829f05361e5c38c82950f36047423781730a4e103422b876101b6276e5908ae904822c0a4ebc241147527461208a2c93771bd401787ab0e321e6c00280f30ec2028c06d807d1375273638c817301ee267c47bc9cd13a209044ed401b85360a7c3cb82a10e320a543cd811d08de05cc40688f7003633f407b87b1133e072c28387bb089e0f5c4bb897f84be25ee58083f11609006e08e88f70a720a7c150829505361e5c40687190f36115c22a80f30ec21eec06d82f300361e8c24384ad166e2c1c4b3c25f15f5006e3b0801706c2006c24986f51aba01e436348f785420a5414f811d05361e5c40680170e321e6c19584ff0a6a23dc204851708ae0e2c3dd87610f460bd406d801b0dea030c03c902a91ef1eac2378cfd0a4e1ec41c5857314061e8a406c46f08b2427438c879b02e6116422d84530f7603cc4ba87b10dbf141c0e5cb0b15da090459d411d88de0a7c14a82a1064e0c8c299811d0dbe15ac0e5879b0e32113422d84530f660f5c079876112ea1ec42838b0b16560aac1e2879f0f5a0adc276854c8e731bd429bc01b0f45072e08e81cb0a6614dc14f829505420cac39c47c184c20974504473988b6114c07987390e4e1c5439a80e10ba51ce6229845b12ea174c397801913e61bf41c583a701851cbe0b9872f13ad174e0b985d311ee1cbe4e6819f139d174e0b985bb0ba62b8c0d38af88ba706742e946df823a072c2998537053e0a5415086df08de1164226845b08a61cec41980f307ae25d4448872f071625dc42d801f030e097c4ee472f88b61e441958323074a0e9c0ff80c30fee1c3c0c7807b003226fa36fc4590f75174e0d2825f174116ee7e1819d034e2eaa08ec17305360a84193832b141e04743758731076a16ec39785d30e3a07b403680ce8d1b007439645d38542047450787310dd60ed42dd872f053e1c6414d8725052a1c9c0e585330a6e11bc0b981770ba613ec65f835b0e5a00744fb8b768ba70a8414d85d28b770a8414f871905361c9414a872709b216ec2e9c4ed01a916ee375821302e205cc13d832706561ce42c482cb088a16ec38e81ed009e158436b86db0b4e190405882f100f233bc39045bb871e421208ec11d039614dc14d82a101aa0fa41c6418782e6061a08ec1c30239091e0cf89fd06ce27fa121c9ef1f8a27b20c3cc5d13d504761ad816f141e072c299853709b205cc14f829b052a0a8413d832706560c8c06a80cf07ce13b40c3843d023a20643fe884910ae1c042c483b50426090c41a82b5028604940f680f30822091a121cca70485047621e80cf06b611bc210880d023a16ec0a5804f0ba6154c34686ff10720ed436f468d94160abc58a819f13c9174e237844b089e114407b89750a9e277a2ddc46f02e6050c0f687c10862154a08ec0cf06b605cc15a810f0286049409681ed073603cc2dd811d082225d44bd418782de1e6c3cb87ab0f461ee437a842107621624165801b0206174c2ea8cd10d1a061c21d879f1d561eca21ec019003e1c02123c35b12ce091c3fe8ef10879091e1ad8173048e20643e1884f0e0205dc06f80191399091e210801f0206174c668843d12fe05dc1638246887b007c0b989ef13fe067c21e496786b6259a507c1cb0a6614dc14f829b052a0a84193832b0646035406783e909da0e341ad8a15141d259e3cb87a3133e25ec4b34a15871a11bc062814300ce0ad470287c0941f033c39387250e3200141ad872d101a08bc062809102860ad2506c4550a9920365bb8b7d18b904760b788050ffa0ec4210880d1026162408e88008f830adc3e087f90f2e1ff400f8b1518ba282c0cf825f146d1f063e0879b0f461e7c1178b7d141a283c1b38a1496fb2f8c1b7837117bd2dde0b989eb16ee0dbc5be47c182e633043e08817106a05dc00f89eb13ef27dc12f89e8998305cc66089f3003e08bc3e181771f85330658a81770f7e329e1178c5d93f6067c50a4b1582e627e2573c11115b528d63c981770f79280e1a88c2693e71e6c00f8818933f1e6c06f87b092ff1f2c1a887d292f705cc4bf83510f5625ec3e5497f82e61ec43e9897b803e05dc4e645bb882225d44b385ba92eb25d441380db0f051cce079835b06921c9c396872f0e661cd43988715066e0d440708b0c92eb037406f876e92cf2c3458a837113a516ee20881730b76) (ReplayFast.packedGroup 6 0x25d438a80e10e69061e0b98187035a0064392873b0dbe1cd20d6c1730e1e1c1c36f86fa830f005c0b9832b0956030c1d38187033a063c57687f70a0e1fb20c3c17312ee2b8c5778afd0482202a0a4c01708de149c0b9832b0e4e209c4ba80190dfa030c69983a712ee0674575413f823a0a5405a845908de114c2938539089a0f5c150898108b60a7c14d813f006a0e0c74f413f82e604fc353880d11b2273a09fc1730e4e1fe44ba88f681fb10f434686ea816b0ba405a801b01fa061c09f811d02e60a6c14a82a113022414397835b04ba20344ff87251de2036c22b876a81fb04fc05a82e9003604740b9829f05360a541508327065600bc29c84ff035a12dc264857d096a33bc04a8079016e07b42e8827b01fa183c0b780db0291183e39d871d0e2a161c17a856f058e08340b58cd281fb01e44c0817304f603f438e8a3702ee2b9207ec16f01fa05263c887650b0e0bd40a440fd85e6055c07e85ee8ba31c9440a876b05ea15bc06d9028835b26041958323084207fc0d687250fb2063c57d80db01be1dac22b880a835b10840b9814116e62dfc12e8aea828305040cf8c5104822ff20a0c14117a904fe05a82e9003604740b9829f05360a5415087270ff205bc09f880d005e14e40d6842117aa2dcc0a0c241175904fe15082950e4e05bc410829b0ff202d4174801b023a05cc14f827b064e0cac191813f005e14e40d6842103fe1f6c0a0819f18de0cac191842103fe11bc00289eb0152117429344218afa12b20d6c4ff02e609ec193832b099215f425a883319de02542c380b70ede07b417d87bf029315bc163820d19a504fe14a882105361fe405a82e9003604740b988d5033e24141ad881913de090c1a883490ba227e4413844b08aa254a05ac2e900360a7c14d8295054209ec19584750a6a02d44c08149027e121c01a80c50d4e1c9c3fc88190842033c081813b0bae25b43088177041a06b209fc14905420a544c080b50a6a0ba400d811d053e0a6c307813f0d4f1dcc6fb89dc827f0cac05a82a1052a0a6c14f811d00360ba429a81490c1e030c062847504f60c9c39387f9104220b40a08095027d183e6fa847508de09ec193832b06460e0c30784ad08aa26f2307c1ff12e605040c787f1042a0ecc353860f03591a9e0c787d902e628d478181ec828305cc3fc882d0fb6085463986ad0d5e17a430a81ad02ee1efc0f6806b009e25b440e82c9088e05020a4c47505d2006c08e8173053e0a6c14a82a104f605243fc8821101a00d4243882d042a0ecc0d5860f8c1e1a9c25e4149816a14d4174811d053e0a6c14a82a1064e0cac1918943006a0e0c24389bf0292112c4f580c1019e3a4483d806709450526237814903fe12b44dec44f137905264df8981000a02a425880c113923a7c21682b7019e019c0a4897515f505260028148939311bc4de49c1810e2a824dfc46f08ae11444dec3d71d3d2606079845701ed250e06189fb0f82273c0b280f2816b14d4174801b023a00140b9829f05360a54150802f016a27ec40687f9137e1f046779063139d02d6150829f005e14d4174846f000a0a541938323016a028c4c0845708ba05940b08451090e33f415a855513be1dcc41088191406209a3b9c7c104ca286205ac01b052a33bc3b98295003633bc4b982a1053e2504017847505d204740b9829b04f60c9c19583b51286121c05a87f90fb601fc4e489bd0482270205ac21302e626fc0c787df0842040c05a85d7009e18440f68a350359250e258894292e720840c787e6928705cc4a185d10ff1250e0b985d1137d25064b9872685d3006c08e829f052a0a8400b82e912821c9c39886eb003a1cb44828487130233bc4b98942930300141958323014a028c0ff845d0959250e67784b113ca01fc552494185d2250400b801b023a0a541508019087a1bf44828535090e250c22a845713d612b407986f119de036c50489e49287006437e846f000a05cc67e80f70e0e037c0e585070e1e113c22e83d7014625dc677818f13c9241629c8841871616ee2048cfc85d30cac00b80c31282006c0028173053e0a54150827b064e0c8c4f484b710821c9c39883b3128602a438a81ff02d612b4174857712090ba610a822f05d20afc2dd84751961250e22e8a1690830cac00b80c313d2006c062894108de05cc1938323027e11740b08451056a15545e6819d173504fe25b89eb003608542c68079009e0474002829f052a09ec193832b064602a40ff84ad0aee113c2be8569056e14e423a884112862084413876f105626041d98419027d250e0b7858d000a250c3be833b07660ba46584841857e0b2c42049e98656005c06180791282006c08e800502e60a7c14a82a1064e0c8c50385390b7627a427f8a37003e27cc429822f0992283c41a84b510b60ad404a82f50ade043c50a8766946f01e4002832706461c9c39b822f141e024439d8a17056a0bd42b78715021e285637385f31e31281e19580170186001414f829505420c9c1918a070e4e1cdc5078a17142a02a250bc46f02c2114404a82b512e615545e64a078a6a0cac00b80c31282006c08e829f052a0a8400f8a07090e27cc50b80df01b6213c22b8774942f0d6c2378005142e02a43ef845702ca11440c7884f07ae25da50bc32b0646285626081fe941f0014195832308ba02a4505c4a903fd)))) (q (q (q (ReplayFast.packedGroup 6 0xe6475b81e90916128a2d7c1b7070622ca131c14319bd096600681a506de0fcc7d68d4b0c9a098c12c85af18ee1a3c0118d8f0302120c1078d23058e261a2d1c33309a611ca2afc6e30d020fea299c66b0bad13be283899485431b742af41ad835a0a84220844311fd0a860d688fd089224f20d6c43f088a111c4804167800e0eac0b381fb0151017615082d900ba0cbc0d6833306620e142d184c309de14cc019862b01a9007600e801f0dd918ae330860f081a035c15c812501f209b415b453385420b6427785330a7e0c8c15b45338456132415082d909de15a402e846d0a6615f45b782fd05fe3a6c29344ef8ac61e62150c79900ba0cbc24b833309860a842b18c1b0f3201742b1862b09dd1e6602e832f0666130c0d68f6d01a9130e27683ea8543168c277805d035a12643cc82a10f3a1502150c2a1052a130a3cec56300ba06b427785a309321e640c68b9a8f331e643ce817710120cdc401479d8fa20cdc3e447998f5e0cdc3d444c383160cbc1988a37126a130c3cc471b8ae615dc29f832b099118ae1978331182e0d9c61344ef80ba0cc41978385035a1ffc41b862b103608bc2778331065e0e143ff818b0f4a12643e2817716f118ae02e8331065e0e140d687ff106e0afc14a8e650a82146442e82ef00ba06b43ff85a30f4a0a1428c885d09b213fc24c87c50ade05dc31586e08b4706b4277c2290932168a261c32f066224d4121871b065e0cc45be801f0f4208bc3ce41ad853613bc2a0405d925e05cc02e808985be34e202ec92f003611bc29f86eb01aa035c4dd805d08ae0224293405d803614fc37580d7137603542a084d9035a402c261838500ba201c40a87fd0ed6161c0b5846b092e2002261c4971a61017600d853f201626ec17286eb0a820e144228453092e11bc29384d902e6006c5c284990ac6130c5b7826d0c1e01743e787bb0f5a1e8c3d3892b8b0e11aa422c4ff02e62e1424c846f096a125c2b190450a4e112c3e788449097161c0b5846a8f9f05cc60b8b9b02ee1f3c3e148458f761eb43d187ab12561d843d3841b075e32620d6c0d713760b9427f8173170a1264237800509920c94102821f0456125c2b18d311f4e0adc0a58139089a112c67e852704ee09bc06c8701035a1eec3d58761137a1e4a380c815100a1dac4de87d8835b00cc67e846f02e60a145c489350f86216c4258701108a1f7c2c382f903592e2651a81770eca1f5c3e589bd85ee26f24ddc2e5000a15cc2be844f08ba160415b84c9092e04e47d3814a8e7303ec39c89ba970b08a40df4b6f8ace0cb21cbc3b10b0e0e5a49ac93504860dc41b48b88926b27b45c281a516dd20362c38e188cc30a8429f45a3853e06340df446b876e10fc40641ad82e210fc1dd8057072e11ac2098935058e06b2235c057077605c42d14397887e106c2358661072d275e69e89d7140934f60ce819f146524be69e8cc7125d34f64978473099615a41938540932b0bd42b7492f88e613ac29c492d8b0e0bbc7379064925724ac21c843f125d24ae4968437125516b62c382f50a0e26542d64d39853613bc1294d3585f615ba696c4551a3d346e7798d1b1b7d347e2668de68807134c201446784a232a46e9846709f1343629284550a4533ee0a180ce99eb13544784ced83321c4266dc10501e5335e217818692a325446ff417d9e4e05f425a4cd586622882669c13f061604ca668c24b06593326009800f136d330629583f704c235b265fc1b1031132c602290068807100c4a34caf8502037c07f4ca785fe3b42651c0291b2d32261698cf4872b13841ca8d4298df3e042298f0e98bb0f6c00a8fd504820d047fc86470c521a6c119850509cd193e2e586250c9d3146198847297fb0e6466c4be386420ca40fe4bdf9b96114c6ed4bd58132365a5d5c2410022077c6c24ba1843633b40de4b7f851e09c4190825293ef27dc0c94b7784be37ea5a8c40b19f92c5614e81c4960f006c135852486f30d140828d3906f20184060840b160d2be634c832f1a7e0634032c06515f12c1e0b2905495f30b740a54aef86ba41541c64ae5848a028251dc105146f0e1401a4a1988020f4a50bcfa501a9283e0cf825f19461b22504c3710a37097c28d4a0786520cac1294a03820a034406a81450246094c14780f293ff0f9472f49f99cc603424fbc07f004527be22c8cfc93d700f4005859893d312d467e856b1c1527962f5815293bb08a4148832c93930b9406b49bf80520432189c3b1062526f6043902a93630a740de462f98e6021c17b89f687470ecc6398caf0745099e2b7862f04cd254e17981569287127c79984a2920b32246f98f2891ef0b6419644ab9a32351425548f3800e35ea46cc29f065923562678e8e891708a424584c8901b106c19b8cd68ee7121c29f471d85ca41ea375c4ed0a811b7e373856c8d1b0bb40aa461b8a0215ba26fc4ed0a79107620e84de8c230f1479f460f854204322e8c2a10a7912ee283856e87730ee425d45a58b1a0bbc70c44ab878223ca080c0dd020110f62d2856085d31234666853f099613ea0d6c1770c35061e26983ff07ad05262a081c1038a0884654413f85a60bfc196411d898212b205ac00f002626c200dc29f05360a54150846f023a006c05a844d08b61164229898107ae149c29c813f030e1c9c4f984870291061e2378527030e) (ReplayFast.packedGroup 6 0xdc24d8185000a241c1ad803300e2031c07e80f303c2091c4618410848f03cc0028173049e00dc24d83470ac641843978a3304861d9c40c80db0e59090e123824283c303cc0cc80330cfa1cca0c2c4cd003a11ca01bc4cd003a11cc2b1849f099a13d40f0801d20c215645c7824f0b4e0c7423a82db0536136400282671c0a10f46c58185014a11ac01b88710e1620c43fa807f031e2a920c2c17300d6038a01bc1850dae1aa401b87051a3221b201bc1850dae1aa436a85d5076600dc10a8338806f1d6c444870910fa05b41da803687671a640638d9d024a081419c873711121e24144869686730ecc25e41859ea2061478b887b06721d522d3c4750ac6127c14d84cd09b2196c2398ccb009e01ac036857b0a9e10f431785a90e861bbc3a885a70eb518be43888970e161fd42d3c07f1ce9156622684591a3d0c7613381e108ea0074266856309b211cc3d587b10f721eb43da83b3006e061418e8d9f0dad0e8e1a883a28a2f05ac0b888b688d73814232c2fd04e110f617f8e3883c3158c0f0902c867304b434c41e1971e13342b184f50536093c19c82db065a15d42a78d1f0896078219cc24f064a13342b185730a9e347c2188f7e806f104c01b427f80f62b220a6c14d07da25d4070872684e71d7c3a189bd0ea106162208558806f1624220843c803b2e3c12782db099a158c27a8331065e061400e83851c0a00dc1f681e1064a3dfa0f0c29b099a0cb46448303067100de1278185006e0c047bf4037803a13342b18b8f09ea093c0c282db09b20ad465e83031a3e00dc34c80d104ce149c330401d899a158c5c784f50536093c16d84d920c2078424d82250912121c196827303da0c3c181830119120bfc68f801d006f112c13f401d806e0fb407c801c806f1e043c7877b0eee106c19b85a6803b00743f087a510ba206c283818f01c22bfa00ec16b003a220c451892b10c9007620a816b009e16a423287e50e9e1ea440f80c700ce00740c780e1006e273a232c589076e111421ec63d07bf1b442ac427f8f0a2184447887910a205ac13f430f899a173a13fc58908d509ce1288b8e83c313342b1824f065e127c13981e10bce0e6a139c563093e133427a832f049e2e3c14d83df099a158c27a849f171e0a6c1278267030a1a6423a82db09b20c940f6804f00d609fc2bd844d08a2153c64482ff04e616a44418899111e1c3420984430d8909ce39f875d0e8a1d4c3ac874901c218ba0c2cb8f049e0b6c266856309ea0a6c139849f087a119416d865b030a0c3a232c4cd0ac613d45c7829b049e0b6c139849f087a374c19783df061f001c1928303061e07b40368132887b0cbc2b184cd0a9e0acc1efc1e5073509ce2b184cd044a3674196857b0a9d093e127846508a2347a127c4cd0ac613d41338b8f05360f7c12789030a9e0c2428c827287bf1f2407c4267889634b2127cb8f099a158c27a829b049e10f41ef8266887b158c266843d089e153c22680070152028c10e813e887b001c68f8f2f08b20b4c18180a91f72028a1efc3330662104422585171a3d099e2b184a1099a13d45c7829b07be131c13f843104cd0f7e38d83398a4e14fa133c24f06660cbc19885630942133427a8b8f0536136483084c1090e131c1d6827f084a113c2a782a5087a099c57a87c5168e3e0c0a787770f021e3c3c284150672169a133c44f0a9e0a94212833104ce2fcc7928f23185909fe68f8f2f0af62302133c425089e153c152827e849f158c25084cd09ea2e3c14d824f08ca153c68f82a505a610941ef90610982122424384c708e611341a587c9027e3674196800506b6114422582e7015203e435180c704ce09fc62285df87ea0994413427f96262c8c6478b0284cf03e43e28b4715ea04840a785df0ede1e0c3c887610ce209fc28382668f8b2a1c54e8a7d011a2a7a351c005015200d479d867d128217a4550467d92ea1ce407e89d88bd31a8c45788a7010e22aa2d3c44107c234542ac43df88ca347c5c78563099a153c16984a108620f7a232c563099a13d45c7844f0ac6128414d8464849f158c25084cd09ea2e3c14d824f1a3e1196797830305a61f32127c4cd049e0fb41e9856309422e3c227854f05a610c415a844d197a0f7c1808cfd0a4e047407c8c3716520fdc61443df856a11343e882ff0969093e2b184a1099a13d45c7829b049e1f3c3e28b8f049e425c2b184a1099a13d422583df10ee11ca1efc44b08a210c4226846508c2133426c841b083e1f542ac86d50dae1b6433e85a70bd20f7c19a839b009e33fc3ff80c720f6238446f88e9116201f410780b08fff1d5c23947d5853624ec4468cc70ee51f165c7824f0f891f4684384c88f8b158c25084cd09ea2e3c14d87c50f9f347c2bd87cd8e36131c19647c58ac6133426c844b08e621dc44687cf0fa510f63e288510faa223c43c82cf0882106c21e47c58f8a10543e6835118511f3643988690f9e1f323e2c84d10b21f1420987cf859e110421e47c98ac613343e48431089e153c1698cbc8f930a6c68f87af86121e862b982708c673d5c211863289d313a411a46dd8706382471381b70db91e761578799848213a463a47238c9219d47fb46ed89a60f5a03bceb707323c440f485e704ee00ac06680768dbb032c01b464d84a2035a315c2251e85175e29890230e4615d4137448b8bce)) (q (ReplayFast.packedGroup 6 0xcec23783d907a61e0c039829b01f21dbc1178b0b17f625d41f9871517da0c763308f810c1d0a6e03981e584ea03d4097c5630ba101ce23784ff0a4e337400d81e500e604bc3c1829b0efe1134209846f0aaa1e1c16c82fd056a10dc1e2826f021e10a406c8f3d0d0d0a6e03981e519ba006c2378527000a11342aa82d905fa0ad41378135019203d2097c073089a13fc237852719ba006c0f2807305360c1413780f506720c7406c80050aaa0b6415a810f026a093c0974339860a09bc06c846f089a155416c82b50d3a4114087824f11360f04387431d88de149c66e801b05360c1413780d902d6079427f831d0aaa0b6415a9045021e093c44888931136104c21b858d0c210c762268072853701cc0f2846f05360b640b6429b83ca337400d846f0a4e13fc002829b0a920bf415a826f021e04d406c80f5049e224c3fb82f702a617b4342842b086e04ba14dc07308de05b62268554825f0324442407380e6117a057c19d154901ce0b98cdd03ca0224237852709fe00142a4812f05ce0c84192826d060a12d4054807306761e443be876b0ed215bc37286a9015e1d84104892d12be07dc4c440af803605cc0df8475091231cc3c44073896a006c0b980af19c606fc00b8475091a12240b68d350dc61b9437386570d5217cc03987e7109221b41de84be80e70a6c3f687df082a0ec4039429b853631cc41e416d912221d43fb885b1136021c1d140af82d612d40b9808902da22444218875102a1eec3fb82bf050a0824043896120ca190418f85eb0cba17143468157021e044406e875f0e76052c30780c9009e005c44280af0e1e00a438e885b06ee219a0b6c16b02e6161c69a86e70d7617cc0b682db010e0a6c54a8aa5155a1fec3cf823d033608ec31a42db8fb21e4c18e8215041a1fc424c87bc8537021c34682af155905b641c88050f561f9c1049064825f07942a4817319ba022400d846f0a4e13fc13780d902da04bc0b5829b05b6161c17d8d350dce1aec2f9815700f205f410082730e020b941968205063a26f441c90650f550c763ee90650f250b6e42188150ebe1eec17682bf05ca0a1418e8499208a0b6a18ec87502d63c9c44d89630bd6055c03c808704021fda14dc12f03ca337400d829b10861d7c172832d0442086c16dc7d7038e1fda14dc46f0a4e006c13780d909fe05cc17d8d350dca1b9c35485f302ae01e467c827305ca0cb44ee9055040a089c0e0847509721c2403e886c825f05cc66e81e50112006c237852709fe001419d87910e7a1dac17782e50ade0cb435d812f0ec2088410d8765038e1da2097c2050b0e0bbc832817111ea04bc378822b0f1109a60b9893e82db11bc2938cdd003609bc07a80d903ca15240b9808909fe001409d816d04d20a6c2c382db06720cec177856f0d760c7406b433989fe0bec69a81110dce20e42f989bd02ae1f7403c817d04010c7600d84ed0dd6032c66684870ed61d843c4821520c90b6e27f80d904d233f4002824f06760b0c177856f0dc232cc82a813d088e110c3bc8ce70efd0a6e27f81e50a9211bc2938cdd003609bc06c826919fa1e44421887505da0b0c088829b08c2179214dc54910860444176846f0a4e337400d826f01b2054c2f685f10d5219ec66e801b08de159419682050536136481184ed070a221419a844307c10a6e00d854108ea121c19c889a84d309a44488791108621d442d82ed02220d4420a815307f61a042f7426985b609a441a829b0ee90b6e3c1883b053704441274269800a1054134833b0efa0bbc1a8855f0add09a620a824f1a6a044437188390d020d441fd41e599ba006c237852709fe153c2a682fd04de03640f2844d19fa0b6c150831d04d20a6c42b888d0f1a21c420a83510abe34d2134c73d0eae09a43a58d35082a157a150c12d20fd0a6e66e846f0a9e153429382fd003609bc0f2844d19fa0c7422482d102da0b6c2c380d909fe0a6c1508d3485371e0c3be829b0ee90c7600d846f08620ad47bf82d3063a15041c2834509f50c7624384a085b711bc2a68cdd0a4e006c2a782fd04de03d40f2844d19fa036427f88910f22228443a816b0b1210c415a8f7f06520af416982d70fae20543af84490536216c484842d0f760a140bb8395110a0d141f5902307090a6e20a8351076219fc31d424f85f616aa0f2ccdd003611bc2a7852705fa0794252424782e63e8a121c41b082a21da0f2c2d503ca241a0d6c20d101906162c6858b112900de0b98935006e069c0ce8bb4806f05cc1218a1c803b13342b18b8f09ea0a6c12782db006e0894196830f0606347c2268037171e093c11284cd0ac613d414d801d05b60cb41878c890602091c0c281c30606347c0f0849b09b211cc25a8e7d0992013c0339061035a112c18e874b0eaa1d443af87470eae242c1d8841b0b590c760b685a91102215c4388863072e2282123cb8f049e0b6c266856309ea0a6c01b8225065a0c3c18181e1090e12d42644185899a158c5c7824f05b613d414d8037044a0cb40f08185063a007418783030936343c28b8473048e39f218ecb8f049e0b6c266856309ea0a6c01b8225065a00741878303093612246748e7d0a2e091e3d387ab0f5a1e8c3dd804f072d078618682ff0a9d06161278037171e0b6c266856309ea0a6c112832d030a15e425a41858332158c5c7824f05b6) (ReplayFast.packedGroup 6 0x2e940fb8beb051a2aa20cdc11f00e611bc0cd82b3129203e407a87ed052611942a78555107623bc0e387d3068e2faa159c89108de05cc13a88270a060aac44588ef003614fc2a684df1f02022473942ab960209945d2427989b213b427880c9111a202c3ab827d059618b478b41dd94fe2a720cdc19b00e6252458180730336252413a8827023e09945d3419b8336224408f80ff00e6077417d8a9d1d5a1b9c2f9815701b2099413c41dd80e603fc08f819b0fda0d3c237808710d60eb4226855503ba224413a88270a06222c00d8f4b0a7d093e2f986de8337066c43583ab17e5076e14b8246833701cc08f8891000a0e7405480a31292087413a88270a06222c00d853d0a7e11bc2b1811d03c207fa08fc11f00e62fda09ec0c90e8d047e07f8073027a076c12781dd054a11bc1e98275033620cc41188271a6a1b9c2f9811f1e320aac1f983c5105623bc7f98bc085573fcc5e8411f84ea20cc69a86e10da2209c0cd8823054a11bc1e9814f023e2f445638c83189e0a6e0f7828d875612d208fc045054a0f1411b882b0c4e15242f188310d16047a127c07304aa03e48098b2283b703fc03981db04aa03e4127901d16460a1e07082af1075093e03980ff03b6095407c80050266093c41d80e11645093e1178b2301b6038439a80c71015076e237854f0aae04f4039817303b62e6412782330c3e1a442b18c49175638cc536894f1829093e0398173173204f4120801d1891076e23783d3186d04f607f807308de04f40ed854f049e20cc4138d350dc61b9c37486bb0d8617cc40b82ab029a032c3fc82bf05f6161c0b582af1e3201e4143827b053a33bc32081f305b50a1e06587f9000a05cc26f80c9105e04cc20b828716860904296424f88de076c2aa84250a9e04f41ec80ff00e609d406c894901ea0a4c13884df05ce093c14682af10861f740fb902a851b155c0b98b750f3a158c5ed424f82d605cc127815311221fdc421889f0bde17ac2c584170d861a041fc83cb0cee18a411982bf050e18d429681f104822dd20edc07303b6077619c80f883b70a9409e80ff02d601cc13a8833104e161c17d8d350dce1ba42f9819b029a032c3fc81db1e323fcc0ee423b819204d20eec07902e62dd45a4823b047a0acc320820503e607f43ed41db827a01cc13a80ff104e053406587f902e6076c5ba824117b60f9c1f48bd1011a2ee20edc0ff029e01cc13a883305f605ac0228c8303de07c413a82371e2a188462f8195000a05cc142817b101a2a6415e82c9058e02843df896d01c5066e13a88331a6a1b9c2f982fb15fe093c0ab810f00f207dc0f287da827b03fc0b5807302e6095417980f9027a22440708aff12d62bb412b828d0536043c17c87d703b60b3c0ee81cb0c6a0c7c40a85eb0bb2066c0fb8156859f05cc57681db12d613642b188a1059e18dc2ad42f995fe00140b982d51efe0c8c19282ff03da1fdc0c781f70f762a146b08ce285370a9444883d915be054c72285ed0bde2cac36886c305f213641bb84ed0536227a1bbc46f0a9a22840968f170ebd0be60b98aed08de2cec0e58c8d0f3210947d9428d800a210c11782af05f2205209ec3d908de05cc69a86e10dc632cc361813d15fe2bb4127828d04ae0aac2a7883b0aae1e7459d84ed107e0a6e20b852c827b0f640b980db01c2097439a8b750196202c120823d17b60f9c1f480c9206a2ee43ab808d1f92111c09e428d854a34d437385f30dc61754374858705e605ac0b98aff15da093c0ab8257021e011403c81f7033607943ec81cb047a19041f481db162232840eb41e585fe2f8c15a419b85a6032c15a82ff0fda1a5c39040ff80e61e0c3c881e504ea1dbc17a84bb0dc6175407f8715083232ba07fc0730f2203fc3bf81e506ee0e543c182750ede0bd425d86e90a0e161c0b980cb0ed6066c12e829b16ea2f0412088ef1a3e0a320cdc2750ede09f40b9896915fe2bb411e864103e2076c0cd87690eca1d8414e8ca685371e0c13a876f0a0e05cc12e83f316ea0a6c12083e705190e563c182750ede141c5fb43778f061e4403981e504ea1dbc17a84bb0dd2141c07f877f0b0e11bc00281730a9e0cec1bb89750e2a032c3b582bf04fa08bc4c78bb11702190410281db03361d943b084991362009c3c482170de10dde002833b04ea1dbc585822f055e1dac17ccd7515bd079607f877f0f22161c3c1807308de001406c894901f203d43b4825505260be4232854f0aaa0cec26f84250f16140420b861b0dc61ba4361868107f207940e38bff0eca0d1e24c84ae83cb05cc1e586770c5208cc14382bf0a5a25f4120864103e22dd207fc7910f0601cc23783d907a6079407f85550f0e0f1414d827506733714232429b8f0603e43b7850717f62f4412e8b2a83cb1e443c1807308de153c3c681e50036119407c876f05ea141c25d86e10dc61b442ea829b09b21384123876a853711943b7878d08260f64237828d09f63c5c39e80c7195e1c520f2c78d07b21e0c23784f50f16136c28081e5051a257407c428d98022f6c13a8b3b04ba1dba0f2c0f50e2a09d44ba8b3a81ff1e0c209879100e600142a4833b05de07943c585010c361b8c36185d5083a1dac14d80f50e2a09d44ba828d01fd0a6e16f81730532158c12941e58f221e0c039829b0a0e07943b7429b82e602243b580050a92))) (q (q (ReplayFast.packedGroup 6 0x1cc0a9829301ea15cc13a41538f5e01ca088c073022203e407a830905261e82097c173025e06940d38a8a825f05cc549819d1545044e55681f71759044603985730336044c41d8073000a05cc13a882702a6222c0978545022207c4117880b055e07cc09982dd04a6033400e41f18226054c4458073025e15145818111907622341628275104e1e0c23780db0e6a174426c81f104f221dc27d8441018e15843ab86d902223a9a0f8c78304ea209c06d87351076001412e8261045e0a1c5a4880b018e04ca097c275104e20ec3c18005110e04e409782830429054e13a88270336044c41d878300e600140f881530a8a221c09c812f0507046481c41538a5209d4413883b08de2234141880b09ee08bc26e8152850722343c18275104e036c39a8529107611bc00280cb050621dc27a81330eae136c0889039169907c6294819b022620ec3c18073000a08542a282b303e20a0c0998ae70ead07c6446852908de07c440542b384ea209c41d8783000a08bc405828302661d5c08881f2850711bc0b982dd1a4e094a10ac275104e20ec3c18005110e04e4097811903e72b6412f8ade83371e0c089883b05da05ac039846f02e60c8c195832704f6006c445819b0e6a07cc405828f052e209c4ba85250f62085414182c305820b143ab87d3111a07b40338499005e12442e94215841208543f68a0b11110a0e211858b1e3507ce0cd87350036222c2c5832b06461e0c089883b05da01cc15f81f304ea0a4427f85710f6207fc3f682091a0211d423c84c9111107ce11c819b0e6a006c4458113107601cc237882712ea1494117812f0a8a22340f8c4f71ded066e00d888b022620ec039846f05260a644138525101608bc0978545111a13dc26e8b0902a72ebc1328c00825f20ec3c18005110e04e408c8b4f15b609945a2411380e6151c446812f022607c44ba87350336006c14c8152833704bc0398547111a044c0f889750e6a1364123880b09ba222c2b985d0822704bc3c180730606152c44381130a8e223421d81f31116006c137882712ea0bcc39a828310160b2c13e819a8507001416980c70c1507ce097878300e60c0c2a588870226151c446843b0566209c4ba82f305061cd417b819b05960b4440580c70ead066e2c4816b0ac21b3c36d85eb0c820554102807903e6066a17bc58902d60a6414e880b0f620b2c2b086cf0db617ac32081550412083403c87ed1eb21f4a159c547111a1624181816b04ea3d84137829109fe15c464481ff04f60a4c3d8880b0fda1cd416582f7041218c478342ab818e032427d41f184ea3d8428c8c8902a7222c26e880a8227043c08982b505ae1d5a097c0730f06054c413812f1605054e2a3888d08de09d47b085190ae23224445880b09ee137459a412f85e609542a588870a8e0c0c0b9811f025e095c0a981f11016072c2b88b3504822baa0f8c46f02e6091c00d8299052e149444587350f622bb40cf863282a7223421d84d903e2202c16982b5021e054c1ef85ec83e31364446858902d611bc11c82cb09ee158400d86cf0db617ac3208157040a07c403c819b865a2f8c3f6412f95fe15c457d411f84be2bd207fc3d9003901ce237817300e603fc0b5811f025e066c44882ab04ea209c12f82610a06222c00d82b3101602242a7854d054a091c21284f107a62bdc64282348567224413a88270a0609840b9825f15c611bc11c824115fa235457b85630a9a223427d842511de0f641f483cd15e62bc433783c719221ae4222836306ca36f2155c0ff0336224417d812f00e6036407c80f505261194155883a833704bc08f80ff00e6066c13a82cf05920acc17c82fb0a0e0b6c26c831f0a9213b4415882308260f1421b8e6f0cf20f7218fc275059e0b2417c8507063e0b6c41884d905960bec7a7431f8a0e0bec16782c9003605cc3fc8247011213c426c883110460c7c370856c863f11041ef42f984ea0b3c164801b08de05cc419825f04c20be440a8247011213c42a683d311de25da17cc17315c6006c237823904822bf446a89770a7e0c744778dcb01aa130c2a642b3823e01cc0cd8275059e0b2423782b30a9d0b6e00d853c8567006c2b1853c833701cc23780f901ea0a4c232854f0ac6066a155c2af049e054a0cdc07301f203d41498271064a0b9c232894901b204bc08f80ff02d605cc2e88b7f067241540de82ab0b0e140441f87f30f6e0abc0cd42ab82d6210c3fb889f0f760abc2c5819b84122794832412f823e03fc0b5807302e6066c15583f10566252407c80f5052611941388325025e0b6c5bf831f20aa0be219cc8150a02204217ccba902e62dec0de8a1305f206743dd431f80e603fc08f819b05560acc07c817305b62dfc07a829304e211bc232816b12920c940978e4507a6415406481bd063e2db459f82f9108604443af431f974e05ac17c88430ebe1eec088819d13c10be6280883f0fe61edc40881f112590b6e039811f03360aac15980f501f20a4c232846f0c2504be237812f0a9d0ace1f883f704ea2c1416782c90036235429e42ab8336047c07f807308de0acc13a82ab059e0b2400d88ef1bce14f2167c5010a0a20ca164c89f0a0e20ba155c27516020aac1fa814d10662f9c280882f20961742159c19b023e01cc237894901f203d414984650a9e155447782b30fee140409787f28567) (ReplayFast.packedGroup 6 0x89400280a917e62af40b98b9505b20ad41918247057e01b63ec8805010e1daa02cc3d300a611bc002817300b201b4111806b00ce07cc229844b08aa08942aa813509320b8c15a905d06460bfc66280a9018600a4067434984be098457d42178ede208404387da83e7016403680670886105c10b81f3198600d210bc05900da019c03583490886105c23880b700a6246c2298225042e126425883b9187511c60298173003614fc1ff82250986022406b441780b201b4221806702e611ec249848f004e105c11244438886014c237847112220bfc186844b0aa911c6221806d17aa085c238847b89320892238c06d00a611546994217842e0802221c06d0446110c061446b80aa1eac043876088870f4c0298429800a114c05443bd85da27121dcc3bd1265085e2378f5903c215e424c84ac80db0f4c0298005044a1264036821707660ee47ac84531d69085e0298453042d0afe1208c42842f0f4c00280a302830804058c2ed157901b6112849900b2013c1e9805308de00140b9806d044206fc148832300360a7414b856308a603cc0518f5909620bb405885230a8e0e547a48428816312c41f6817315922a545528acd15063e64567406d844a126402981730162085c03683230ac61504662845307a6014c00281730146080415f814080db0894171805907a6014c23780050776110c036844b026a390a221c05907760014029846f00e2112c2aa81431efd10a637d83a317e50eee22a8052842f089424c83d3000a085c1d98f59077312c422c84ae87670eac0514217844a1264029857908a612b208ccead0ade1e2c281876e8163089424c8059009e0f4c0b985170dea1ed410b80b10432158c24e87a707723d2435480791eb233bc7fd82ff198a0dda058c7b50782085c1e987610f2601ec05885bf0d7617ac1d985470a8a1e7c3d981191c050ece75687ba854311bc2a682a10a9d050624884530281016602c849d044b014c237844b1419016602c8499044a248423785530896014a02cc17307a6014c1f6847108de001424f905d12860b8c1d98e7d01420c94195822108a6112c22a84b10aaa09fc15a8361021e04d41dd80590192230c69883f905db0bb43be870500f61f9a1fccacd15622a547ea8ac480b312c401780591d8606121ddc6f50f4e0eec1fc418581e600140508173059606140578a94830b0bb42f4877d01b6208202cc02f030a124402a8058857f0bb415f8ac8828305cc40283dd02822e7a057c0af138d0fe63b087ab0f261eec75680871cd101560b9805484ff124c2a08493006605cc13f83bd13ae2e7a13fc493000a02843b086f50f2624cc13f43d388ae014a1d9c17305c6038a02cc0590f550e5e18581fe85f31eac498805885470ad416b82d3019d071e04480d4814b00141118219014901ce12e82f880df205c3ed81c70f7d014e151807308de05cc22d845108ba11ec2a6830105b20ad4092832d02ba09bc29380530592110c29e405380a612b46224053800a08ac24c806f14da125c02942a380e611bc191832b00360a8c1498525072e11740b082c903fa3b646224397864e0e5c03942a3864e01cc15183979c9611ea07ec0fd0dea14dc38c42a380e60a8c2b1845d08510a8e1d98e4500360cac191807308de00140b982a3051e149407b8397019a0fac22e8161068a0b240fe8b231db20f4c2db8bfd18ae2ffc5eb8ba31d46314a1e9c32b064e05cc0f680c100a629e21cbc07301a211741fc42a3872e006c039846b05450ece1d9815d00e50ece039845d00360e5c24a803506560c8c039846f085214841fc856304ea0b240b081fd1e763b6423e83b307a511f60b98499092e098c0298a4714ea294452d8a7b1d46295a1cbc073052e0e5c22e807288f711bc228845d0aa911ae237845d08c30574224c52104e9111e40587f9088b04440a94443811213b406b4429864e0c8c237854f0a9a04c415a441d82e631b21cbc3f9019d01564eb839716e606945cf405380a601543e344178112033a1fcc46f024e04942aa43e185ca033a1efc2c918890f76437847910d90b3e1838e5685930b3c164888a87a703dc247846f0a421edc38c8933059e267c59842cf859e22442818826878f0c1c82943bd877a225423d8854877b11e423e8852876703f41cbc17313ea34f450240598f6e1bd438c87a70f66108c1cb40198032170202ac05300aa1d02029c3b300a601621d9c6ef00ae1d321d1c6fd045e1bfa1cbc17111f50e56416883d101e08bc5f943778f6a1e6c3cf87970b1a167a02cc70300ab015402c86f686cb05cc113802703790d8e22488f8868f11bc583431f922610e46e642f997da0fcc5fd42f78fb603843b442ed85da1da403f86f085db021c03e86f8859705cc57d8aeb033a2762161c7390e310b0600d817309122e1215fcaa1033e2a52159c79b01c21d82143caff03ee2a1213cc3690f45066e00a8cf082a725dc0a983f507ee2ef20a9c2b3186d044612f826512f501ce0a980f9022201cc002819b13de11642b9857b0aee085405482870ede20843ed8087154209e456085df07ee2ad2143c28717e60974130903505670fcc5e0428792ee0a0e4bf8b2284f31164410876f000a15ec2bb82150fb602a40438a82842b00140ff8201043a028a0f9c173209907c60c98c810469066e2168dea829b05344ba871482a7)) (q (ReplayFast.packedGroup 6 0x14048883b102e1f7406f81f71505174e01582b9000a172c19d85d30bab2b0c0a78b248ba700ac2e085a715c2341c54445cb8b4e00ac1578b628b8300ac5e645bf80562b422dbc95510410cde3f187eb066e1f7a2d6c4b517e516ae1a883408b5331a47ed45a780562fe2240d069090116960f482ba8b3f14847f685268b1b0b940a5457b979e2b122b9c35d068a10bc1e84567889a157a2b2d0431829157e1f283d08a2f099428b455b8332374a2aac02b19d1154e01588ca848b03141228ebf0656378a2a6c437011d0f8e1f1801c885b1354216840107ad076e22e81da8a97134c478454786fe070a284c3d90c9d120e7528d89090511fe35c86930a56142423f856b096e12b22a2c5450022002c4f64545949a00344da4483834a120a29bccbf065914b60ce86c888e300342384423844223620d4c4230d8617547ab81a90205147e7d68dc31e01145e0a781f711ad140e5bc8b411722023457445018d7217e2270cce1007213843398ff689c300e42c844df8c9219d4708824c898b0f6c1fa8d2a830306046bb8db686f7069c1bd44bd832e0e7425e443f8c5237f2209cd7d1ffa35c21d7c64b0caa0d9c1a983551ec609341d78f5f087e104c7f544c38d7222e225fc1cf1b1912f60f7820289770d847aa448f98c636fa23ec369211111ee1f68d6481d7053c1f980ea88ef00ac663447183be377a221c2ff11ed10763ca87930011009e14e80270219105e14b813e80d701ac6af43e1809602a2042c0491dfd020e02187628103020446b80eb1d92172c04285988103020432a8357010e020c6b440818b42000c040819687bb1174227813887a7115c1ddc45b19f90ee629583f504c234bc6f0431f83aa073c63c431584be0c52090c2af02410c5663e8dc885b7097c16d42f98bba3e02179cab103ee2eda178c02b066233a2171c52b1c1e35c216fc40f1d72116c82a42db801a3f2a166c4c50921084610881b503620cb2163c48700b906060d3800d03010b161928cd2857f0b142d24129858a04a2089c11302310ad617d902a80ef2ff403b42a3801e3e720a4c29f029105561ec815485430dfc4a8410188320402133c2fb02ad094e2659022816b005405a424d802a0d02112c3a906b5084612685671e39079664e819283c301145ad41db88ae149a0d6c30b060a03ca078ce09070613b424a40e9818e032427c40af85fe3dba029c45308aa12d2015c02b04ce014a034c56303c101660b5816f0e2900ae03483bb00b200ac029845303e6103425a82c10d5603c2034c0af077601a402c802b07a6014c0b982db057e114c225822503e612d411482ff03fa130424b81bf01d20ad2034c32100d10556108893709b62042057c059057e076c06783bb000a0f4c015805300b20a741b283b308de05cc225854d026a0b6415a81e5064a231202cc05902e6281c01583d300a6114c2258455044a0afc05781f3096a022409f841d05fe07f424b82a301d301e408780e90ef2219c50a8eac80b300ac02c83d300a6114c2258455044a0afc05781f3096a0bfc10f811d092e0cb415a81fd00ba09ec087807901d206b440040e981d2094c0aa85f10be619ac373856d122621d2074c77d0f0e10e448980e90ccd094e0b5831505f60bcc43a889f112620cc1d7831f0526108c39d41ad8ef21f1c43387a702d60b1c17d81ac8423138449b41f388a6115425641bb8f7e05dc3fc40f188de3e6a05ec5711dcd02be11282d9057d01a617282a08057014c01581bb08aa03c4191829303e603c4195832303fe0c9c029805907a60014057806908a602a415f80c11ab20ad2034c1ff07a6014c002845301520304034844b0c160afa057c0f106560c8c0ff802b05260a4402981bb1d8601641e9802f015e125c2488453000a02840b982ed00aa02f454a8acd04821e5a057c3d301e20cac19181ff000a02840158291052600bc193805308aa3b0c22982ed08960afc15a810f05f202bc08c40f180a600ac22a80f1064a3d84206827081e300ac078832d05fa0afa078c02b0376014c190826f01e20f84015832100a609bc07881bb03e70a8406741bb80a611bc0b98a07051e2dfc64482530a3e0b7c2a7402b80a6114c1e9802b042a0bfc15f402b800a0f4c054802b1579044e74b8112823305cc54a40bd82e62a340898a350fb100ae5f983d3042e0bb40f98005015205cc01582a5045e04cc0368a0705ba10741298143052e3f5c05e402b87a6085c17681f3000a02a402c802b0ed21f7417982b10376084408c827b04fa091c03642118f7a0b1c16681db00d906ee02c87bd040a08341088d9d0f261fc46ae81bb09910b363de82ed000a02a40b982cd058e1d0c0368a07083a030c0a18fd682330f4c3b4816b00a6203422a87f680570f4c10b81f300b20bc4171802b0eca081c08c8761031e2f1a08cc05907a61d941768053044e367413d801b053a0a5c3c5871500da162c0b782c70c6a1aec08c84550f2100ae1e9821705da07cc00280a900b2021c3e583b910da105c6ce801b07ba030c00d886f0056009c0dd884901e61cc423b80db165d0f763d58491031e0f745e9441785da05cc1138a070f5601b40c7817716e50ee61e98d5d045613246ce801b037612543d58029031e03cc39880db15f50b8e171877083e707cc15f42e3810e20e215fc05308de112c7f341f387a6) (ReplayFast.packedGroup 6 0x149c413802b18062f7412e8b3c80b3026410981f5123e11642378453059e149c02c829d06ca0d7400c802b000a05cc226845b01de04d447582d7018e032405082b7064a06fc7a5820f0486099c37e882b0ede1f6c411807b078a2b12133c1530a0e01cc59b424382a620cc3c887f702220384143420f909e1c1c413889110ee202c44387d30f060efc121827d086e083c31f41f58032113422d8e90827b04f44114099859e026422c846f08a6149c02c835d0032001430786610ba200cc24984d911aa070c7f7844d08b63a4409a80c101920eac1cd8c450202054c08888191066208c40e884b0edd0406427889110ee1e0c425885e8133016404c8097812e043204cc49500b2006401580050066113422d8213026a0b5c15b80c902860c941a580c112420eac1cd84c90945016622c8213012a05cc02c80970132089c0de845308de149c22d828302023aa448f8b2305920b0429e81c31db90406109809508a6116c141802b089a23ac237852700b20d741d684af058204ba04cc09700b200ac018826719c5025e048821280b30b3c229827b05ea025c1418059013201e401a835d0032043c0b981f5020206a4077801f02a625040888281083225ac58c8b0b15da096c0ce87a30ec20dac6ab8d36803f1ec439a801f109d040614189cf020225020fac46f0ba504064e78019021e055c3cd87db104e1dbc14481f51aaa040217ac27b006a114c01580fd05ea058400c427b806a09ec07e845300560b3c22d82f58506277a167c09504250a6e04a852684f700ac0618267864a0ca415b821380320014226845b027106a64f9872682af1a9c4fd86a70f82273a04ac903012300ac1918327056d021e0158c4c80fb0a7448440198b96055c00c857d010e0064237852708ae00ac15c8843010e006440b82f509fe01f403c85a7000a0cec2b786e70be6170412e8952810f006427f815700fa01e401582b9000a084c1888319012a20fc13d845508ae210c19d80870fba15bc0fd86e30dce17cc13380d904de1aac149879f0352024204ac01900560ae428c8095108509ee00c815708de14a42be8520847f0d44189868307f5084e01582b90032084c421857d02ad084e00c84ff02ae01f403c85a700560ae423780050ad6161c04387dd03f6025441f852108ae0cec0b582fb0ade1b8c37386bb0d8617cc13380d904de09ec149828f0c6a02443fd823f1e0d02560ab807d00560ae404387dd03f6006427f8079000a006c13780d902ca0ad419d40878ad6055c14d807c8033055c1d38ed9074e055c03e85a700560ae4237801901b209d440b845708a2097441d835f07ae054a00cc02b05720e9c03e809f1072025437f83b500f2001404382cf1fe20f1c048801b0f3e20fc1098018810f00ac15c881700560ae41d3845d108601f422b8165010e20ea1d3c5a700560ae4237800506760e9c4218429061a115422789ef1076093c4a483d7102e054c070825f164510a6002815700fa0eac05443a7800a00ac15c833b00fa01e417d83a70852205c13a80d90d8d10a6002802b05720cec17d807d00f2169c13086c6874f001401582b906760bec03e80790b4e15bc37385f304ce036413a881704ba2f720abc58102ae0e9c01582b9085220ec03e858b102e161442185070b72059459e45b9805610a40ab858b074e03e459c45858056001422e8585061a02a22c0c157085201f423780050b16149c22e8581042a02a22c5c07d0ada05942dc4157885211bc0ab858b0ba71164293458b80560ae4214883b02ae205c22c88430a0e3112173c173174508f62c58241047a40ea0abc45b074e00ac15c842900fa01e4002833b02ae116442182fb04ce17cc3738e8d049f371c13a415780560ae4002833b074e01f403c82e70612055c1278842874f00ac15c8429107601f42d3846f01b2170412e88170b7215b446883a7184e0fcc61945b984ea11bc22e83070a42006c137456d800a02a41828214885300ac15c84290fba114c22b8215060a205c22a8843000a0cec17d807d00f2169c2b68bd90dce09742f98266885301f40f78457085111e623788cc850725d40a6873482d3327c0ca412f85922c8a03ec02b16c601f42e0800500560ae42d382af08b60cec22985d501f209547f98ac281df11bc76f407d8b9601f206fc0050fa61efc07085b8810f141c591407d825e115406f802b057220e400280ef0676210c04382fb040212b42b686e70be6174c06c8cef00560ae4133807d0dfe328c6ae83651b7104be002802b057203bc19d85d301f204bc2ee8086825f05a401582b9107220ec67e8c2706a220d406f80ef0ba603e414980050676146441f828304022f8c6518ffb208a33e437f82cd107a1e7c03e812f08f212aa141c16900560ae42e087dd0afa17a20b4c0df01de174c07c8293000a00ac15c833b129209c4184808681df00ac15c85a708de17642e080ef07a6115c0b4883b060e205c0ed825d050503be01582b901be1174421846f01de03b441d8527102e141c62640df80560ae406f85e30bca12d42ef87dd17b217a60fb8abc8bcb08040d689568bbf037c2f184b50bbd178e22e845501e9177e2d3802b055e2d9a2eec20117c633bc82284ac810f00ac15c88390fba12d40438abc8bb311bc228845707ad037e2e9845708ba05a4183830b096a172c2e0802b0572))))) (q (q (q (q (ReplayFast.packedGroup 6 0xac002817300da06ac09c88eb056e02a41928303030d06ae04480e909b2006c29e80dd02e201b4093801919f60164237800502e6112c22780f50a4e3d8413783050152061e2d680c104820bb45484127803211bc0934171819a091c03d40dd99ae0062036c08909b2006c29e8019019e0514036846f01ba049e0ae816304de076a06ec725003200ac00281390ed6112c40580f501ba2cb2036c059003200ac0028125025a0adc4758187060602a403684b5158903a626c8089003605cc50b40e39016137404b40a582e60b8403380e28113006404480e9024e112c22780a481e3016400c80bf1ca60f82074c01901d2001409c845d01e105061cd8907094904f61cd84a481e300640748005027211bc09e80f108ae148209ec01901d20014097c15d027103c6074808784ea0064002813908ae021a074c0190112050c0a28059005611bc0028173024a04b415b88eb064a0c0c17e80a9096a07b429180f3025d022600c802b019e01ec070890d0606058c22580a480f700640028eae806f01ec01b845d089e022201bc03708ae03a201bc46f006e03c429180878592021a09dcb19178209745f640f181d200dc00c846f08ae1182074c02b000a006403d80f102660b942b48089006e11bc22580e9014903c60158922811300640158005026a04e417282b680f700dc02c801908de00140b9832106460c9403d8089020203c40f680a5089604e422182fd015212d44c08d0d025f0304176811902222b040ee8261150504463df81df1481029623780f50a4209d40524101803200142278303027103c600c846f000a03c417e8139089603d422440f180320294059c44b1d2102962378d0d13020a0c097408982c6006203dc01902c600dc04483250646016400c846f000a0324099813508860bf403d408980560c842b483250646016400c846f000a13e406382c5026604d4644807b8606112c29282c9096a311202ec019000a031c09981351912040201bc059003200ac0b9801b011204ec276813d014a14fc01b8e9301aa22b405f860f02ba017475a820100f5017600c815d005600140884037806e006c052853f02e6022409d84ed027a017416380f101aa006c29f8381002e11d402e88c300b20064015802902aa050422b845d1fe205740b184ad056e0cb41008395040a2fcc25c8c450d5a1abc35484470b8a18541d18171078202cc1bb82850356097c4b9807f0fb5050623a801b00b200ac0b98213073607d44a1832509622fcc17682b704e20e5425583a30df5044615b82710272040622580f8814b05cc044813b09da04f4015803700ba0b1c00d8059003216ec2988421071609dc24e80d500520554100822d065a058c03dc2ed15a101766888268806f04f409d84ed02e6022400d80190696071c03d853100ba00dc0df822109463a4c1cd403780b210841a5835b003205cc109839b03ea250c25180a501c600cc307803702ba11ac094407b838e04ec27688c3069601641ad813d09b205cc044801b003219840a0820f0066124c82d822b0932125c196816300f6084c827856d020a1044088810081bf10440b98b2301be2e740ef8a6c8223054c0b98b8b04860444622424383761e6a109ce93003101ee00c800500f5083e3308019058206e474981f582e607b476e4141827613b40e38661069605cc044801b00b200643078e93115a02fc0a082c1124e3b720a0c059003222b40ae905b0281071e09d84ed02e6071a0e5c05906b6055c2db89d282ab016400c8005029b0584051413d827613b40b98089139104ee00c802b000a15a417282d91d5d0166229821302760b5c02c8019000a057422681348277016400c802b02ba084c07c82fd056d04a617980550252271c1b887a2806f0d2c00287df083a0cdc01b409982aa0264403412980aa28cc60c8279185503be1928329056d038601582d3056d02660aa893709ba21fa04bc02b18b501f640587fb100e1f6419c881510260554175844102510166167845308de174c02c407b86060f7202cc07b01320164229802b000a1164164844d08b603bc109801b0ee623ac257807d07ea053417b810d005202842bd407d80b21164229807b0592006c3b9821308b600ac22688eb095e14fc077807d01320b2c5948f8107e22c5a03dc07d01320164229802b00f6006c3b980ef089a116c22c821311d612bc59c802b000a006409a82d7056e0c940a680c7063a0b9c7488073124206ea03dc4530056116c03d8283167901ee109802b000a116c00c844d026a0b5c15b832511d601ec04c846f02e6031c74880c909f2248404b82f703961f6204bc07d0132114c0b98b23031e038406f8b7502ee1daa03dc09900b200640158005012e113422d80ef042607d4415813511d61dbc014813b0fb6028437e813d00f60f145634097812e07d6229845b05062c8a03ec05908a601f43cd81f508b20b24107845b04260a0c048802d021901f622d807c80e701cc0a9420f80562cf203ec09900b2114c00c802b000a113422c8213026a0b5c15b832500fa2c8c164850703ea1eea03ec28300fa0aca04cc45301321164448409980b2114c413802b08de15ac293844d041e1ec404c82c900361dcc22d821311d61fb4257818f15f609845d6409988a60262107c46f00b2114c2b5852703ea0b2404c41f5803640ba04cc46f0ad6) (ReplayFast.packedGroup 6 0x6c22b844b07c223ac09c401b803e016400c800519fa006c0b0815507c200a410e88ad004e35944a483470d3a0174042814301ae0b546738074804f006408680910109006e00f8037003211bc0028031004e006c03d816102aa04e41b2844f00aa0aac2e8405580b200641f080a500f211bc27f8527060a1a7413782bd05ba0364036858900fe022402a8775056a216a013c031003e006423780270a4a1484149830904de113c6bc402780b200640028073004e057c054402780e60c14186802680e700c400f806f004e0a4c7f8824e804f0b24013406f803200141ee4027806e00646b2806f003e11bc013888b00e6032c27a887709b6025a039c88b08de13dc071402780323594018805919fa007c002817300f605840aa8b23014a031c09c8027085e0acc03981bb173901be02c8cfd10e2223442b883101722272018c05919fa00dc2378031016602c403780a3012a21c444688571062227429280b986a2141409d40b380b200640028161015102c601a805905fe0e5c10a40a380320584015805908de00c403780950a4a02c425a82ff056e0b5416b8035012204fc1648cfd003e00640878005014623ac1b2810d085e36ec06f888b0eae202c26e855c8163016400c802b08ba113c47583e080df00c402c8019005611bc0ac8203129223ac2278520806300d40488079006e016400c810f005603a40b082c107c20bfc10a84a9027e0adc15e82d50062025423280d909fe01b42c4807f011201543fe877510b61e8c03787c28113016400c810f10ea1df440287ab00de1f2a03fc019021e1e0c448880b0fa61ec4037c16b02a20bec142820d1ba101b602c887110ae223402ac415047d00c600f805908de149c08e8660803f0224037801f058203a40b980890036007c0378035037a06fc24680310032015422580c108ae3a4202ac01f0112006c0b9806f006a06fc246805500de0bf405f405580de00d40b980890036007c0de8031018200ac15b80e11d7500d601580ee803f01b401a805906b601bc044801b00aa119429f89810926007c0578d5d01fa055c41086fd0fb601fc4e189c700a616da00fc06f0112006c02a8465130201b401a805906b60064015816107c223ac225842f0506072c591801f088a06a202ac06f0112006c02c8019005611bc093805507c203a417f88eb042a12a422580f505350156044801b024e01b401a806f00b201540578d5d01fa0ef202ac0890036049c036806f00b200ac249842101b601b401a806f00b20c9417e80c300aa0b0a036c06f00da022400d8059005602c4059848701d202e429881270842080408f82d7056e0c9406182ed1599047e044801b00de091c06740e980b20064015800502c2028c1f082ff11d608542278d32817302e4044806f003611944c080b1070e14f423c8411005602fc06dc2b701c20b5c06740bf80de0164181830105fe12d405f845e8173022405880b3090e01bc02c80190056001467e85bb0816115c22581f304ea23ac09a80a905ae0adc19280c305da061454187610f36036c38c40b380360164420853e81630224037801b006e016400c846f005e02c429f85410b76049c1c280b901d20c9418182fd018202cc29340e9805611bc00282b701c20ca416b82d509f603041a280748173022400d80b10a7e049c2a0806f006e016400c846f07c202dc05c813f124225e427d40b1811201bc02c80190056121c058816107c202e417f88eb1f2607fa058c089090e01bc02c8019005602c415b832506060c0417e82ff018212b474880bf97e6260402c846f089616fc2938283042e259c62240b1806e0b54250406f8112006c01b8019000a02c409c806f01d2058c0b0845d024e09bc29f811f006a121c05f411f811202c4037801b0032001409c81270a7e05840b18137091a06e4018832d028e0302074c019000a02c4097406f8032001405881390112006c07482c119c6249c10d815d00b212c40028bf3003204e47b08127188a0d2403740e980320014058813900b2022400d8037005605740b1816108ba115c093826f19fa02fc3b98d5d01fa055c2db8a24817f016425682010b5a31141a48727106220cc40b879b105a1f6c0b7828904160afa058c4510112112c00d8059003211bc002813301ea02c413780bf089e149c25a84ad0582087c3b98035065a03a40a388ac817f016400280b1042a02a4044844b003203d400d826f050604cc01b846f089e149c29e853f164604b427d82dd1f56047c70480bf05da2a0a08fc0590b5a00dc1cd8907023e01ba096c019000a04cc01b8085028a0fa40a040b18032022422580050266016400d846f0162028c1f080a5060a0c34293853d0a7e04b41f480370032021409e412d806e016400c8fab115a382409e40b1889e0c9422580f500b202c41828201095a03a604482c1003611bc29382830ee63cec01a80fd039502c61928005003204cc02c80b105da050c06040b180b212d42df406d8112006c02c801908de001426c80e90a7a05c467d812700da04e4225844f01ea149c7b0826f060a02a425a80c1016101b626c802b00da022400d80e90a7a049c00c8171019e051467d805907b20014152812d056e23ac19283030152117c25a85ad01820fb417683c902323a0433b406d8112006c07484d90a7a049c00c8171019e051467d80dd00b2)) (q (ReplayFast.packedGroup 6 0xfd4132841280e700140438b53168200545ad8b47033e01cc1b0802519c200e42628add00f738746dc807b0167089c14881be80f7102c69440739d3213f471a402596a62d1c05c8b4b00f601cc5af808707b6278c007809916aa22ec1b48daf15ba3a641f686450c96191c2d88c5f0c521a6c059802504aa38a2059c4d116c50096292852901ee139c07d82390316066401240998662021c1ed8ff92132000a039c07b010e2d2c05c8b5313c6003c5a384cb00e62d6c0648b55018e369c689825515ba06941b8800f010e3d9c6d7864507da16c401280fb01ed01ce2658087001e14c403980c916aa0da46d783ed0a4a09541a086450c96317c3148e2880e70f64039407b810e2d2c05c89e316a62d1c5a0819d00f62d7c1ed82410cb200dc68b8b5509762b7203dcb5316822d1c4f18b4b0172003c03d8b5b038202640598dfa8133278c5a9807b16b60dc4265819d010e13fc1e1896f04aa097412d825715ba032c5aa838901b60f6404c83ed078a24a421a8cb516b9036e1b8819d1ee23d9c0368c911a9219141f782070d2608f424240cb881e3bf203dc9e3033a003c03d81eb047240c41ec80c916aa06546b580a28193132c02c407b8a62132c043825504ba149456e83ed081e2d541b4807b192208e41ec903081732d4c4f18b47010e2d845a5825f01722d7c1ed80bf16aa003c043905914c502e65a389e3018602e2063c3d908cd030e2668b62817302e402c8b54817302e45a0808706d2156c47240bf87e211f205cc00f033a2d2c12f8e4d0167181c82c859c8163134c04a40af9a52415418382710492018c0d940a588a24152051c369049902661bd8d930301025e1f28a18812b0014239409187b236d2044c1cf1b49021e0028b5911962d8a03ecc6318be0d54790819480f736446bb852c80e70944818406f91de17d2036cf671ad63a9202ec40511de3a8202cc00518a1015600a8cf115b900de0068fd0806b0eec82a403380c60632018c4d10ac614c47a285cf1e3a12542638c8905a60a5c2918575065900ae849811d0a521b2a013d08907da167a00fc39d0905006e0028d3a803306541b38f7c800b00640138035000a057407c40058062006c00f8059021600141008be3005611741859033095900ae00d800517c6080400f8035004e00dc02c846f00ba149c25680af00f6031c06484fb0ba200ca002c03500b2009c67e801b003211bc0028055005604d4227842f0a4e01b40a9886b0fda27043c1406d806a11bc013801f000a015400c802b026a113c2938059096a01b42e884d90b5a043c039855d00b21d1c39e825f04ba09ca015c031003e015403d810b006a01640138cfd0032043c015846f026211740938ed907ae24542d682bd00da174426c806f02a601f40398087087615742b087470d9e1aec277408780b2009c67e846f07ae054c01a882b00ff097c12e8b2280e700d400d8037106201cc3fa407d806a006c41987f700e7097c12e828680df009c01b8019021e22342ae875680db00d401383de80ab00c400f810b006e006423780c7028a032427d8055024a117409384510ba2021a02ac05900ba12d402a405d803200ac0028101089e342a02ac03708de13ec0138035003e149c2e883de806b00c4013801f006e00642378005052600d402a8275012a09bc19083070266021406380c909f6167c704805c80ab007c0828030806b007c1498019000a0c2413780ed089e04e409a803519ed00c6013801f08de00c402a860f0a4214941848eee80ab00c402c8027003600640158005068e015409380f9010a04e4078844f0bba0bb425a8ad080bb00dc0a04055806a01540138031068e007c09380f900ba33dc06b4055804e00c41a3805919fa006c00f8037003200ac237800507b2032c064812701ba01ec09a80f9054a00d4212844f05fa3fec06184b50b5a148415b82ed05aa046402a8ce70949015600f8173136200c402c802719fa006c02a8a35022614c40e1812880ab01640138cfd00363bc46468ab48063009c00f8019006201540ae80f905261194064807a80ab0324086809100f500c600f8031021a11bc01b801f0062183c27a8275004e024414c806f0067026416480968063009c237801b003e00dc02c8019000a05cc0ae894901f20a4c232824f010a01ec1ee8321064a03c40f68031018e12d44d882ed09ea026403e8a97022628d2018c01f006e11bc2e880c709f5009e00f803700b20064015846f000a05cc22b844b08aa04e409a8091006a23ac25a80c7004e00c403684fb006626c4086827f081a14f424a84c88067009c036834b0062006422b8005089604e40488135006a33dc2378173006606fc02a8d0d1aa63a444908edc80db007c22584570032001411d405580b2009c1ad844b08ae00640028139006a024409a8cf708de0f5466d84108063006c22584570032001409c80351d220302013c01f0896115c0158019000a04e447580350036016401386b305d9009e00f801b0896115c0158019000a04e4475805908aa12d45f98027012204d4063803519ee00dc23781191d220324490811109f6174404c8aa704be2b4a013c3610032007c22b8005089604e40488135018e016422a802b11d612d401a8cf707da006c01b846f02e60ffc2068d0d019204344df84fb05da3db41c183f88037016400c802b000a) (ReplayFast.packedGroup 6 0x163c638859d0c4e082c10bcdfd042b3de4624420b97c23fdc5fa403180821674018832f041500c6020858f18e216743138c0517ca08541b08dfd1ef230940188c22842b3a6412680ff1845082652c89b7033a11dc104411584262b0455581151502038455f8241062a19a40cc85db1389084e2688110841f0cbc2aa8477120a13045f98c451f2a310a106ca11145a3e54517420b8c4e11dc6128be51f2a31ec61182a5061d08267268a6c840f00746114205801602b41b781a50e3d080e00881ea83ff067442341f584ba0fcc6a341eb807e077c75981f70c0e18640cb81d7045e319a0eec6072129008e8128ea500460e740f78ed683b73e1c2424187855e061a0e5c0110b2616c40ce83691bb2347415141c78ca619d401741bd8cee1954017c02f20d506ee00a819d1f7a0da44fb41b387b641aa0d5c3ed07b20c6a0d4c0030b261a84762418f855e05fc0ef8187846e063c0eb40f784be03da0c1cf85030506161208728830309046334173833e020a0b8c25f175505be1f3801c82d70fc468441638982128202ec4d500b9057e1ce83610055055e62f8c630ae206540c9825503de32d470684b4800b001465c4155800a168a095c0050255054e0028fa882a300146324147800a38f20a2c0051c7505060028d80827f0014681413d800a1b3209dc00519c904de0028ce0826300146a7412f9a3e04b622582528253103469441278bfa39c2028c0510bed02ce059807c824b424c6f9905a823f10142b38d048233416c6f8909282270ff46f64111800a32aa080c1d901fb416c64382ba81f710141ae8d2907190026002800881ef065c0ca81ef03323d2c7b2856b0a52142a037c40500dd03c600e856307b23e2424f40ef899a00742e783d9054a3e82076c3ed1a5103a60f789e881c70cc484f40e187d2007206fc36120b5037669585090b31036e7828ecf031903561288ca907d20d32069c3991b61032e1f88d90818f38047b240bb84a2070c0168cf2804b15f47a54019800a009400c832f198e2d8a04cc3f304ba352a032c005065e041400483e91a62356c03280d4806f090401b408786fa3d5203dc005065e34ea012c019168e021c5b0802500f62d2c01a8b551bba0f6404c903715b90266012801900f6021c5a38b61169600d45aa80051a8237741978379001101ee0128b6100322d1c0438b41169601ec56e809916b60ee477c8b5f0c0e151c0e1865316aa0d8470d4099810e0e0c70483d9209209040e18b5e80f72d845a38b4b010e009400c807b16b601845aa85970192188471b407b96c22d1c5a58087004a00647048c6f07b2031c5aa40739dc6386a030c37f00f501560308e1c804b021c5b08b47003225bc4b889e3004a01545af8b4b04be00d45aa807316b62ddc28d852b0c0e17fc302836106e60dd433a86910c4a1af41a58c7b0a160f6417783cb09c610ec34a4035a11600d2044c3f106de3b8c6db407397be006202ac019168e278c5a5825f1daa01545ad8b770c0a18947188239031608840e2829d19e5015600c8b47010e01540cc8e4d0c0e194c01a8bdf16a9015600c8b47010e062c11c8e310c42318c01a8b5506fa17242788494806b41c4017cdc31c3500964f18b41001a2d1c0ce8b6100322d2c72686070c0a16cc3128e31047209045af83e903860d847c74019968e009401a8019010e2d4c4b78971005e2d6c02a8b4b00e62d541b3808916be36b48448add07da0fbc0828d2904da09ac04c8239019e198c0c6409987b60d9c11986210c4e318c324867506a60cf447d83ca8113374c0cc81951a9617fc1f6868f16c612142948ec716b901ce19882df15ba18345af809900260ab45244055805e2d6c04382551696097456e81051a523ba41f68b5506ce36bc84483d901a62d7a017c175002e021c23a8e27036e144c5a5823904a22d545af83db005e08cc31086270c3e317c33a8691032a065c1e58e3309ce082421d842b05161854344402f810e095412e8add1a5236e41f68361211100665a98b4100aa2d5400c8b5f002a00bc5a58241011100be12a801916be00540438b4b0482097456e8d2907da42246be83610cda3a746dc4019810e2d2c00a80cb011208e40178b5b033e41dc00c83f307b2388456e402f810e2d2c00a80cb011208e4298903107b200bc56e83f300e500be78e810500fa033c136826b05ca163419680bb037200ba065cb4b04aa097456e807d99b6115c694407380fa19bc780405596a62d2c002808700aa2d7c00a8ce100720b7c56e90170b26000c11c8c5f1ff23be41ec903116b50156002801509c2021a01ac02516a62d1c0438b611696015401a8b5500e62d7c05cc3db20e101ce5b08087168e2d4c0128055006a2d541f88b4b04be0f0c1288073019234fc13a8411105100d60028b611696097c04383310012024c5ad80cb16be02e42098add07da00d2065c005066200240398b608187097c6d2859d0472181c7e6818a812706dc787865f1c262324049904e80e7097c04382511952374c031819915ba39241fa86070c0a19d46d0864e80ab2d845a38b4b04be00945a98087168201540618b5f07b6090417c807280ab2d4c00a8b61168e2d2c12f8087004a2d54044823900aa032606381051df502260448d84818f0fc48358daf0cde0d8462f8fcd1b7102ce70e80b31b71030e06180588173))) (q (q (ReplayFast.packedGroup 6 0x17fc329868f02f60e740fa860306a62c3c05583611c3905ee2b884d11e4e05f425b8480805f00dc0068011010200c40dd81ff005e05ec67a8bfd144d05ee67a8a64805f0cbc00681f708ee093c0178bfd145d00be0bd802f2129093e008894d1296087453641ff806e0054018801903fe08fe11f8147181908fe008801514b907fe04081bb006e004400a8031003207dc4c8899314ba3044260821d182a15c4793812f073a304c72d862118ea0a940ff421d82f6097c1f88e8b20d60f3430481cb873e106c2a641bb806e0034008821d030300dc008801500620064602813d14b9021e12f859720b2164a01bc03703960604040823f065e021c23b8ac0810f097c82c81ba806f00dc0c081cb04262b0201bc181039600dc0408abb033e0c540708abe806f06040e58081049e2acc6378ac1138a021c03d8a81006e2afa127c1cb030202041278c6f06fa27140ce831503862afa127cab3039706040408031039600620f5c25f1c4a42520e5c043065e07ac2ce8607212a084c09d8a6c8357010c0cbc59b2129060601880190102065c55781811566072c55d819f06ce093c0d58ab8849f23945608abd02ae17e42c981cf1ce1072e0e5823f8aa62ae20e5c95b12b2066c54081cb147e08bc4e2819d06d2239455e8ac102ae17e425f8592845f050c0828d5b19f60f6411c808f0bfa189c11d41cb83362a0401f8fdf039608e412089c501922afc56085631e3906060c0813d147d075e6788a8083030cc401f81df0aaa060455f41ab9c8a06ac72f41978102065c0fb80430b3a181c84a8e87182a303c2688059180a1c446088199047e416a0cbc0430b3a189c30c86070bfa07dc2348197047605dc11781d684773f9464941ff88621b4a047c6490cea3a2412683c9079610e420a83b7011d05ce6dc8e1f1a51020601880190102093c008814114b102060408aab02e62fc2063c01d0ac6238c24f4069899a01a2040c553155609dc5f7804317e6130404080c7160502060408d6704ca0e747938bf6818f07dc26081ff04aa373c3038649018e0cbc5f0823b1f9e09b467c8f5901f908ee12a8dcf0c0a1af4303865303ee2fdc1f88279060a0a02063c4770aaa09ec67c80c683ff13040ff846d04fe15c411d852684ff2fdc1f8828104fe0c2c75a828388a603e213fc4c11eb207f4848827e8503362c22987ee83ff11dc2aa8bf707e209ec13f81fd06163ad466d839d03fe284213fc21b065609f629e82cc84f715dc7a5427984aa0fc47288e1b0a1e14341ce83610ad614a425684b5092a2f8c4ee408187e6020213bcbf317ca13046cd410198ce31ac3258100805f326c017427389aa0da4006800319d6192c1f68e47014509a61fb8f9884cf135430e425b8aaa312212bc4771829037e1f6905480ab0d8438940318aa6015455c8055006200344e280550062037c0b58011065e28fc069847707e22b020b5c015155d037e02a8031002a043c5598257155d02ce29882531ae6148a02ac0550062003451380b300aa0abc7f9825504ba01f458d40b380aa2fba032c01518190156018816b001a015482182af1fe6095412e806500fa02ca032c21316450156018816b00aa0192059c213145d01961098bf680ab00c406f816b001a043c1f8851714220cbc0088a59160601940048bf5016633641c1805481672fc4059819f06c201ca0b5c24f001a005450d816b055e3fcc12a825d02522c3a127c01517c105ee33b86290cde317c726817b1c6108ae52c8a6714d63a8c52140df8062003400a822b049e084c06f424f97c2286c0b582df1fea2c3a115c015180a084c12740df806208ac00a810f03ee05ac127800d0022005406f8e870c0a189412b80e10419095e197837f00123adc026424f984a410c5f2422b801a004400a816b043b08746fc8c6f073226da10eca6117fa28820b5c56517c1037e5338c1f181e28a41bf8eb68063037c55c803101be087481f8bef054e30dc2c98c33047e130483681568203066408040df8062037c0b58abb008a067c10fc59d1cf61c420b5caab02d62b0402284d102222abc001859d0cee1adc3138f77157e173c2b1821e82d70fc44ad8959008a05ac6b18ceb1a56109c1d8841b0cc906ee1f880031a56195433b83d9003a2afc1ed802f155d037e01880df045606ea123c07b1475090e5f88bf3033e055a115ce790c4e186430380410b26090c123822b02ad091e0b98c3a8487403c5f841bb9cf2189c30381bb03ee085c7438bf0837713342e7801d054a06ea06fc0df006108fe1b08e5d19d60e741f68f27090e3b1a11ecbf7005e06ce5fb8bf503662f820ddcf390cee0f6483580410b2616c432a8e790c4e181c5fb8117046e0f24591825507da0fa46948c15037628ba115c187055e05dc11a40df9e72195473c86270c32181c02081f70106373c0cc82550456037c11684c1196a08ee2298f26845b2fcc7bc8c4281bf085c5f980df17ed08ae26685cf054a075c0ec8177212208d42608bf2843f0a946ca8f1c8417158c62140df87e2037c1aa40318062082a10ec1731861082e60e8331022b15545f78f79186900c60188ab3066201142aa84771556045455f8ac1155e0f6c7ca84df0c4d00c6018820b0082167430381f71d0e2fc47bc820f85e230f2105c173183d00c6020859d0c4e00c4107833108ee155402085991916) (ReplayFast.packedGroup 6 0x1e60178037044a40641b08c3f18ba083a018c0ab002201e4018802f026a03bc19780e102a229ac134811681df00bc1978151001a004453089b706fe0894077413580220cbc01b802f0203054453340ab80f200dc017833517e2014405540818072001203cc031006e00bc03c8be1131626345f8801500a22964032825907e60d9c68d8a11026a0e3c04040ff82a6299a018c031006e00bc5f8813114b202860088051807e16a2018c031069e00dc0178b0317e22f840cf801506ce03fc52c8047026a01440e0810080a30564023801502a202dc47980a1073a07bc0284135806e2fc40cf8019008a164c0d4824317ed03fe5f081df1f7e352407f8bf482130fc470d835706c20e747548dbb02123c240df412d802a004408ac1b9180900c60188213006200dc0178bf717ca2fc4098819f14b205fc2fc8bf306be0ea411282f107da0d8423f8bf4821703c45148c3b06fe0892080c3890f4a002207bc33108ed03be610815314d1031e612815314d901c611c8f2a806f00dc017814500e102fe3b6864e80e300bc01b8071010b012c0024071805e00dc0388011002a031c52e4071805e00dc03880bf010a0326064821c810b286c0258a2701ee066c4ea815901de00fc18f89b7047209040a180851d2628b409a82a507b215247d08f1d145d03be2ce85fd0c4e28ac07789d1047503de5108cd514560d7c112855507da0d847ea8a2c817f2f840388bef1422067407b836902022fd474c80bf17e604b4322410186d2158c00e83d91ee2093411c86451e3a318c0658bf681ef28440178be502a62964078c03f08e103260e981cf1bdd02060258143200101562ce860702b2015470f8cda80e300dc017804b001203c40388be1010232dc063c143009610c40b08134810300fc001859d0b261b043038c1101ee130460a8f271f9e0e740f78e5a80e303c401780370096020406380c914ca050c05b826300e207641c78179020a066c58d40c9807e3f7c1208100818f00dc0cd80c9018e0c7c120810b063e08e40cd905904aa097c08a410b821e042a08ac56302e23c7467d81051645031e0cd810f0b3a17f4313823b04720904063810b964229ac4d089a3045d03260cd8037005e00fc7ef859d047217f40bf819900aa031c4ed405582b236e402a9054818f03bc2b18b1f1e3a0324622408180960024236813717de031c52c8143016e098c03881d9071e05e4082810b16060fcc630808117ea05ac2eb8d9d08961b4a063c03f0006167432585fd018e2fca078c02f006e012c09b8c05183a2f940788a61028602dc0388cdf071e07640bc810503362c4a078c04b026e2f940ef8c21009604dc0cd8b130982056482a8cdb07da09540788d871845019652c815317c900de08a8037005e019426a88f1005e045400a8011006e0194199815114b90196008806502ef0cbc0a88a64822b05dc67a8177065e00dc08a80188417007484b83d90c8507fe1538c4483770fb46c841778aa605da0c3c045043a289a0bcc0b71a423aa20bbc019006e30340228bef1ef2040661a8c3301df130402740d380060402027c01d0ac60f64321849e806f013c0068011002a00dc00c802f037603bc19782af02ee26dc23b80d307e228ba0bbc32f1c1205441ec8fa1022f11dc53640ef802a00440dd8001055e30440778c1318ea188431184c118be1ae430b80f7182a055c7e78179094d03be077822c809f013c19780370032038423b82a70429013e01b8019009e045c02282af054e3de42ce85930c32189c11a8239041608740ff821702ae05dc0c341ff841a07fc116c12f182908766ec81c912890836517812f8ae204ba0c7c045031d07fe26685631e3a07fc591420b845a082c78e8c4482e301f4521404f806e00640179051009e05c410683310aaa3de45909019054e3122106c045144237642608f7903b24244611417198420cc42aa822c809f006401b9051005e013c602901f02e1013e00c803720a20abc0178171203e2c4c260804f14c2054423681ff18460f6c63a879d0c4e155c3248f73093d07fe26085cf01e2424416a83ed197a34a2027c019055e013c0ef81ff1846060e120818283ff13342e7890f212105c6610838102a629a41988b1f0aaa3d546218171188900de01780370367005400880aa806f006401781ff006e0cbc02280030cee19540708477047904b60ab8bf6806f2fcc5f080450b3a17f4001864b018e29640a8846d036600dc1068bf70ae204b20d9cbe10006192c33b859317ea06cc74c906f02ad083601b8bf711a615c429884b305b232f429140c7809e077c6c1819920b613041b080c71d322fd20ffc02f03fe00c60178be117ca0cc45f9855506be08940188bf483ff2f941be822517e506ee0dd8c05026229820ddcbdf0373054c52e417b87ea27520b5c1b90c5502ae5f0813114b10206581827517ee10441328829001100de1f880ff1a5500c61f683611fa900be0188019006e00bc040814102d502060178037002228fa017c03700620064055802f028200444ff8a64805f02ac1978037010200c400c81f7005e050423b824e805f02ac0178037006200640a0817a8303084c106417b801a0044030ca61136e151c030822a815700dc00a8031003208fc0178037001a00540008081006206040fb89911326286c6078c11043a067c7438c150c0e)) (q (ReplayFast.packedGroup 6 0x43c1a780af02fa066c11280c706be0d8400983ed1d0a3a620cdcac1009a051c0fb85e7047206640f8417d821e37f4310862718be19d46be83ed1c9a0d7c0cc85e7009902be046810f163e30ec0578c44826b00cc0c081b3013605dc5cd8b9502fa03dc3138b990cea1c8c8218d7d204204d204dc3310336026c07b860d1895026e04d8d7f188e313412f90431bfa2b0c31083a90d7227a40fd81b99dd63c14654409b866200240bb808d1642310c624825f208637f455f862107521ae44f481fb01363bac1388cda8337066c02c41b382ee00cc0c0808d000a2c940d982df189906ce0028c47208637f4561861f203e054c63b8c411fb629ba0c0c331182e00146088b8308ee35fc0498c151826303c12f90431bfa2abc31084c306bd00ce0bb810f06622ecc0468181055e025457a819107b62f345b884d101262f2c0048bc50a5600cc0d4cd990469066e5cd84cd172d06060bb818103230cc40c7c095179a13345e441879732024c61f4181802a1c8c3138f7482fb043c02085031bfa05f2057c0af04be0fb4209417d85be2e620bbc04117de05dc5e1817d1722024c6188041066230e41578d7f08ee30d461b904318f62ae4310822507520d7c1b083ed08fd05f60208bc302f3001461c4177808230ca0a7c6291c55051e788804c806708e4019411f809a0022085c8a904e103be0028b828083010407783fd06bd03be0778c4682030d0423f864481f7011400c405d8ad21282020c04100ba2b0a020c1010082047c07d8b24820303ec2018147189903ee67a8041808205dc2a9810b1649010607f8553008203ec049810114622fe402181f7001e406a07fc553179903ee02e80ff00ba051c27f8b2501f601020a3c14700ba053c5fc8331008239dc132900907da0f3c32786051bad053e6238bf3028e410c00c83fd1c89051e02e8bcc82271b046b8405d89aa14bc020c05d0082051c07fc4031899010608980ff0081044e00c84ff0082051c5fc82b9055e047c08983d3164a312c5ef814f0a7231042958924828f33d402041018aa6305a037c00517f10106020855317f10106020805d8aa62b0a020c04100de2ba402e8b9a80df01040a38101179a2c9403784050482100c6268a0f05b631047c08a30828f01740b5406f964a01bc6254101961e017460b4041808205dc0bc8b9b1706397c1ec81471da6192c1a083610201051e0a3817082f305e40be417f827a05c20bcc1790ca105f6020840302f22f340be814714da3f7c12082f1189105f672283ed0866098426a8331001200e42ce90470d7e0a9445a4041808204862a98b9a808300640bc8403024201042ce86271ffe37241f689470aa6133c6254121808216642f0826102423de42128d4d189105e600a80ef182d05de2a98c4682e33f8452e8011170505be5508005151d05ae574800515e905865b88015176504d65578015151d049609289fd0016294a096c12d143e004c4dc412d8016003c52f4127899e0f9c2334125801e004c4d941178316118c0c640fb880a03ec5778f0b1fe10456260890482170e94682410999a20632080c3a506b503fe79683fd0ae5017e02f818881e3076445240ef84ce04da049c33101260022074c57102f902fe01d82048177070c09240b5853a231a055c00101fd025e1688362810f02ec6e94061816a151202ac21b082d00160ba800480a30a7c174403780a60d7a018c1a51f2d00be1cc8eb71a620d841ec8f68800b00bc01b8031000a005400880ab09aa0ccc02881511486025c52e4051866603640a8822b119e2972002c005006200dc0178c31028a00c401b80051862015400c8f7902de30f2002c005066600bc09f802f000a0ccc0a8819f1962087a002c031010e30740308b1b033e00bc0028a27020a02fc606836700a205644768cdb07da09546a54051806200bc0438c1d017e30344cb899900323cdc02883ae817f0cd402880aa800b00c40438c1d005e067c01b801706de07040c38019009600141c487a5027d021e017803100c201540a98a65033e3f6c2fc8c3318be1ae404383a904be03a40c84087963630dc619815720323072030ccf100ab00bc0d98055010e0ccc030802e80ab014402a40ab82ee3032043c03117dd01860a88a5880ab00dc5f84031810e00bc01b8055065e0044080803100c2054409f801908ee29b42cb86211bf9021e043819f01fe087a043c05500620cbc01b802f000a040401c804b0b3a00642fe86190c4e063a030c055006e00bc0438011001a0cbc0a88060810f0154017813100aa021c055832f01fe03bc7ed80f10bf628841788625030102ae1978037005e054400b805100c1021e02a8037005e307c098810b14cd015602a8031006e00bc096800d002200546078a5d1436021c587825d07e63be430386050cea02fa043c34f020a0e147544055806233c402a8031005e02ac0cf80ff021204540438593182a055c608410981fe067c388859d0392049a07fc1cf03a617da077c59d0c0e0822055c055006200dc0178c0f14ce26744cd8b1d01fe03240808a2901560784022822e815700dc60f80c9145200bc2ce85930bfa189c631823b187604241208c3f187a055c0cc824680f3012c09b405580a200c401b8c0f00aa066c58e4055806e00c40ef803f1bb228a461d802f00f2307c2ce85fd0c32189c02a818f0031) (ReplayFast.packedGroup 6 0xf6400c80db069e325c017838b17f22b0c6268b25055e01447f940db973600946258bf9184e310475181f116490096623802517be2e6c26083ab095a15f405d836107062fe46268c2701b628c2012c025188d01765fc8147158500961978095098200941f481851c12017422c8f4b17c62e847b284eb1e62128202ec4c11d6a362c7ac8ba102bd0096260832f012a083c26b802517c63cc402e4121973631040508a6e81b7067447240d59e0a07ec2bf828c80a30954094401f80a213cc1978c27188e2fe4620812114de025406a813f00c6006411c82af046a188400f810502ca147206ac32f158602fc5188009020a01340ae851c80c706341978009027e018c0b740518b5e02cc02884f3065e309c6238bf9187228c408884c1006a081c62680db007e002c75a839d045901461f48ca90386374c692825101aa12740284197801633b20c3c1fb0b0612ba078c00b0429034e0c38bdf09e6006c06980f1188e0d7c02c840909ad03c606f8bf9158628c407881a5032e29ba078cb3314ee28e44d689af04ba002c07280f11b4902be00580ae832f002c041418783e2311a0bcc3ab1b1505de0b284c103e60eac07c8eb504e105be0c580b5022d034e6548dd301a6088458a416b94c21bcc510401f8d26317c6318c271882007c51841358c0e189c83a4121989a30e4613803517f101ae66c8f4700d61b7208ac00b03c10046008817681d302cc18b40df80864102069c25119e502ce0da8e1480f70054069403b9d6a3d646c540278076009c0b7403b9536009e5b88027170e00ec1788b9a8077009c5c38b9b00762e0c0218b79003627c4007819701ee2e6201dcb95173601ec527803b04262de400d8b9902ee065a03dcb9b172e2de400d82131d6e27c45cc811506c2146c5c9402782422e445b88b791736009c266807b1732097c84a8ff30c0e181415286750d7a061a03dcb9b004e07dc2668b950ae201ec5c985310166148c1ce80e880f72e545cd802700f62e0c2b8812106ce04d400789f102f2347c64b8daf08a2037c0b5415fa0e63d92013c12117222dc45bc8b9b02be07dc0218b9717060f6c0138b9920d6180484a4027972a15c45cb83db004e13047a5811d17c60e742ca8e7f1cb605ac1f685931d8e32d4007853519f21a746d489f0804f2e542b884d1172e2e4c1b3802682bf04845c88b7116f22e6c5ca8b9704262e641f8909503d616840af8b9281d70fcc32985cd0cea3edc7d680eb0792072c1e6422f8cea147a116c593098239741b08e5b212607bc2888f4a8457113c08e422586de146a10fc3f70d4a38fa0afc6550d82057a09acb91026a0d9c10ec1790681047e197811e8437158c259421787e60fc45914215800606f2107c399204d08362c880a282bf0fc4728815f1c3508261ce811c840f29b423b8a6e840b164474c420394620da460b41e1807607820f8c3a516a102f626880bc83c302b438f41c184262e620dfc3c917ea0f6c5f0417782ee27c2099c159026506ce19980088023004400689b683370f641ed8206831f304c6078c1507e235c20c3c3f10d6106161cc8d2483031134456417f86d23d6a0bec1a5010505e61ec83db003a2e5a0bbc00b149d058612a847a818f101c3764089807e293a032c00b00c901c60d2808880df07bc304401f86de007c1a9406586de33aa019c39b0575006e150801b17f2006c0198019066200240258aab027629645f0801300822fbc2aa900317e9006e150806500660064198806f0012012c01c813b0036024c0ba816100e22aec5338013032e061c0718c4080e30cc4004804b007204ec03880c702ee004c0bc80f7158505e676980830cee192c0cc80f71fee374c625417781c629ba063c33114da004c00186770c9631342aa8ff7189101c61988009009600e409d804104be01c40098cf1015e2b0c540810511ba2afc74f8723192901c612f804b147e42540a786050d421b043128071018d05860198019066201bc004804b0036024c6078aaf02c2305484f8c1682c30cc412f8c17212a053c2aa86050d421b04609862500e3388c17140658082006c019801900de0cc4004804b157207dc0498c310072303409d8a650026406c58d8c3901c615547758c37186a07ac1f68aef1fe234a200dc06f00660064198813b14aa2ecc004804b1542019400d8af5020a01c45e5840f02ba4152038c331027629545d9801301262f14020816100e22f220b0c4d90321006e0098331001200e406e8ed3179619dc3258ff7003504d6769864a80df0a840374101830a2f22037c161170600cc00c806f026a05fc08083311da619dc3258b9b0aaa3fdc5cb4161806600640378331027605840028331027e2b0a0b0c005028f080c5374135808205e45c8401b80362f22080c079151d01be032803300322ecc0b08b71066204ec52a81df00de063a038c7231d3e1ad403840dd84c20fd406e40c794d60bc4537406f8e463f02032c041178500ce1508033174e0194198806f16f2427c5fc406582ee00cc5fb8be1021e0cc41a78ba700de2de4049800917e22fe45f98d7f17ea0f6c0638065044a0ea41af801306c20fb408040c7955601340a381f70bce08e40cc8f2b0326168435b40af9d9a38b46d2409b84aa03b2019c1770066060404681b3013604d405780f705be2c92057c3310012024c0bb83db055e)))) (q (q (q (ReplayFast.packedGroup 6 0x336c1f6847d1455018e00c80fb1e6e081433b83691afa03b4515405d80223042018c4d11cee3b54782826d07d6209200fc011075a30840188477003e304401681ab1889007e55c8ac1157e007c8384031840230446198abd03ee010c62187e907b600b400186770c9616ac6be402d801e004c515905f14d1007e55c83db155d004600f8553002200c400f800516f10046018801f000a009c197802d027e006400d8005004e054c00882a7038100b6018802d003e00de0028b86806300dc00f808700ba006c03180e317e62fbc0f88bf717ea2c0c5f88031142101965fb8bef16062aac0fb8dd480c72f7c02ec037005a2f9201bc05d17be006c07c805d00c60cbc09f8bdf0036019400c8dfd0c42317c157825f054e320c0f7806b006e28aa035cb770016299a031c05d00c6006c07c806504be0174040801f0036018c043806b00de27145158a2d144e07ac0f8817a80df007c0438b77034a181c2ce800b14d229ac5328f9703e2290a035cabb145202bc533406580ba006c06a806b00ba03540f88c4480c72f7c02ec05d00de019402e807101aa007c0438eeb0a7600b4612825f183a308c60f852b00c6104413a8b1307ea24e2031c32f027e018c039824b029501c603280d5005a309412f90591442298460f8b770016166a02ec05d01aa019400f8087005a309460e825f1dd6308c5598c1f03d6410c1f683f51daa00645898f0502b6415202ec0d500ca00b407c805c80cb00b400f807100ca3082038c0d70b5e0354016805d984a2acc0b581dc805f097c057402d803e0014016802f16f100b6016805d00df011c038405d805e2fbc01680d5005e017400f808717ee2fd410b8b0304ca2fcc0e380650d7e35c45f8405d805a0354017832f027e03ec197802d027e007c0438bf717ea017403786b50b5e04140318bf1012227e2017c32f005a05440174071929e0e640f48f11019a01d2017c01f065e15540168085005d01ae5178b2314da00d60058cf0805f007c002802f003200d45c88b99087e06f2032c5770756047201ac213003d00be06a802d003200bc5328c33186a30dc12f82a71bfa3b54005862103ce01c451386b90296034c6b8807307ee2c6a017c019055e03ec06a802d003e00d46228a6d189201ac069802f145e019403f8b23046e18843138c63045d019603181050472092c4fc83d9191a13a42bb8165084a155c2a88cda805f39ac0328627042e00bc11a406b816616bc0bc84c100d628ba039c0631ab608e41ec8db3046501c6059817903f63c12035c1ef0a7a065c248402f8472018a016c0770282007c0028027010e00bc555806b003e00140138087005e00b41a78bf117ee2fd45f780710a560fc45088eeb0a7601cc20882751606099449c4073820a029c0cc81af00e6030478f406b803e00140138087005e007c002802700d602cc016808714222964056800b03ee14f45f980bb1eca0d8405fc19903c9021e26680f1010d00be00f8005004e00b401780d0814f06840c4402f805a00bc03b801f000a009c06980bf1dd6029c61b8c3503d60fb41fb80f51635029e00f8005004e00bc05f8035134e269462280db164601fc05340db803e00140138eeb069e041406d839d01d600140138ed51e0a15e40d684b4817f034c05f8c37186a089451340bf806a02fa07ac10501ea34a40ad827081b701dc00f8005004e0d3c08280db01d709544b28d2881b704147758ed51e0a06840ad819901ea0fb40b440a79b9e03ac303402f803e00b40178ab9000a029c013402f805a007c0028027016600bc05d84c106c214f42bb8491023a06641ce8ca508d100be016801f000a00bc013408787d2021c2334077803e0014013811f069e01dc00f8005004e047c06d80f9873207a42f38eed094608a40e240f187d2070c6e982511c9d036e00f811f000a009c06bc48b0732169206accad003d034e6188035187d02fe5178c3f017e29b2068cab9014f00d4560406f97de284452c80f117ed01760e38bf6805f30cc01a8c44805b007c0028cad004d00a67828536803f00a4279801f07ca0d2c020802d0716007c2a5802f005a233c1228085014d00b60148eeb003e3cb41f2834b005e051457c80d1005a0624782849b030e311a017c01f07ca01041a5802f003e0f9402e402980de04c4014801f07ca0104069838b0695034e014801f00de233c197854b048a04fc053c3e513f2034c0868165080203e42b3810a80532e6c00f83e506960cbc0378151028a27e401488f109a6006446780d508a6115c05340d5803e0f941a5832f00de05440a289f9005223c42698019119e157c2b38451014f029c0f78c4b17f23134120825f055e08c2069c32713f2052c14c80d680df01bc00f83e506960104017c38b003e00bc623406f803e0f944a7805d823e10bc1e88401003e23c4269827507ca38240208bf9184e007c1f2834b06c2233c02e8b251876310c6608c4480bb01fc00f83e506960d84028855f085e114400c8ac3189a2474592405187da01bc029402f898207cc2af844d045500966c584591e95007e6238c39004a034c613801f09e62fe401a8c4d14de2c9467883f304ba002c6d88ed51462126c0f181e71dd60cb406a857f158612b40fb839d03e9009661c8025005e04c4090402f973600bc0c2805c805f311c5cd805d004a3adc4a7814106c2) (ReplayFast.packedGroup 6 0x322c0df8bf717ea14147174025803e00bc012806517ca2fcc034804d010101a65f8836717ea42246d683ed07e22c0c5fb8cb504d60342032c06f17e5009600f802f004a2f945558bf103ee2fcc0328dd301020664035406597e20d9c0088bf507b636b4844806d16060fc4508808517ed015629e8f64804b007c01780b317ca2fcc012807106160c140348eb517ea01541ce83db00ca22f466d8a10809b11dc2688ca91ba609442b181e709ee059c2114035870a36ea017c01f00222f8200fc02f003e013401a8153157230dc8218d5100310136017801f066200d4048804d14ca30dc09f8013054e0062026c01f005e2ae400d802f003e00d402182f101220cc45328c37144e30d461981f7212a02b45048e770c0e30c42de80b30982022c02e8208806b038c00f402f803e006c017803500220134049815301c601d4007807e8127006c0268cc901c601fc09b804b003202341538b2280ff02640d581d6809b2c3c50d8cf100160ab452e4035806a024c02680f700fe011409e801880ff01fc0598075001e16746d286070472062c65d81990286393400c808d164501d615689d4809b00d400882ad161d00d60498011006a332407b8075026e012c00c808d009a290a03ac07f01be16746d2860704723ac201ac093161e297401a8a1a805f007c03a802e813330fc5178ac1001e05f203ac1530036354400c801100ea03dc04c809d84be415a04cc331145e2b04007903d04b501d61988aaf2086095a017c02f003e01d400d8cc90662002401c8011013204fc00c809d054e30fc5178371040a0204624409d9d72103c04e8aee8133006c664859d0c0e038c04c8abb138a2ddc5604099a12a020c61f81a5145d01d6017801f0662002401c801114ba006c6078a1b034a002c041859d155e181c5bb8c1120323052017c01f01260cc40048039002200bc03a8331199215545c68a6a80eb004c1988009007203dc026804b0b1e16646388c8b1fee155462481ab157d0136009804d003201bc0ff405180a23fe2017c0e314ba024c1988009007201d40258a1b182a00bc55740758032024c50d8c1500160a9a035c4d100ed018e05a81c48063003c395401f8062307400f8075010200c4008806b0132301c6048c0b161a097c1fa806280d7007c03a8081006201ac60f8c23184a282412f8a2108263bac08283ed201901d60188c1d09a200c400f80751952374c1288563003a079c27b83d9084605242ba8d1f0a9e10941528edb06020f2c66d8677089618a465a823704ba2c5a03ac031002201d4602809996260ab45118cf080eb007c0188075183e00440cd8c2108ee02140578cd4810b3bac04280bd049609b47828f0d065901d6018806b80223012028c00b000500c600f8031010201d40488c3106ce0144035408783a21822035cb1b186e330461a4051812230c41b38c33186e30d40438c37044a289c082825f06ce299400982a7003201ac02888ec80d72ae40539095033201aa048c011181901d600f80310102024403a809906ce423410b9089189101d600f8081013242341b38c4900ea0f6c84481e907da3b5412a8d29145e02be0078f6700da192c0e9800280eb29b403a8c48813330f405c8c3e8123007c01880810022305412f814f0d82063a043c5e703323934035ce831c69018e0a781128063007c2688091006232a46e982510ac600740f481e709ee0f6421181490aea347c2a78425054a3b6c1808cdb089632d461983cb1e4619dc0398a448063024400f8063006209246188087018201aa043cc3101a230ca018c0630122134400f818b1e220664043809900ee00c45944099964e02bc53840638122007c04c82390492018c05d80c1019a0ab458f40c189a215c403b80bd033209bc7b08c8903120c142a784991f9d02ee05d82ad1639018e060836701a203340f485e71daa0954621908907da34a40e28a2b044e003c131806281a3134403b80bd033209b47828188819b310c03a8a68818303340cc81891e0a09b406040cd98fe0954060c0bd1875026604884d1003e062c7888199010e02ec1b3807701322cd403a8a4481772c7453380af802633c2043c18b003e0044043409189a200440488ca91ba609442b181e709ee108c2ba8d1f0a9e3b6c2258cb51821024600f8011181e30340488239015e2c3c12e83f318fe08cc0d281a30c42318c2e38c5f1f5a3edc0738dcf06da0ec40818533074102be1248011017606640c48f0504da02ba05dc239002231fc12a80af817a3042048c011181a007c0c5809103322c3c12e81950c0e173433a83f301ce046c78040918316021e0428117053a3a7a042c1051d3d02062668dd304a2158c27b8be9029101de1b3857100ee095465a852307da14a47708dbe80ef06546a585ff07da1a3c0ed407586ce0f6c009891700e700fc0098002803f007c6e98ca904a21334008856303d213dc244839b20b9007e00f80b30022015429e8f65212606dc1c3405589a215c408e8f4b00aa05b2038cf05197e07f2037c0b3005a15e47828189031a06c4668405d8af2150c78284a0805b00b47a5405581660bfc0748055087a0622016c0b303f607e47828108803f308400f805d005a30ca035cb29055a00c6678801314e500b662180b91889007e00f805d186602cc0088c4307b600b46788b1f0062095403181591aca)) (q (ReplayFast.packedGroup 6 0x260048013002a001401589f10aa62e4400d83d9003a2e5c70483db1705006e0028013172a154c5c8801b0122009c2608075173215c423b8f271f9e34cc003809f076500ae0048015000a004c0158091003627c2015c009002a004c0028b7900120054002801313e201fc0028013172a022c013802f173200d4153801900ca05140158b90806b097c1b38013004e3f8402381b31722024c1f88086805f0cd40028013172a0d3c045802709a201dc0cc802f006a3f82017c00500260cd404584d1172a05545c8807703320d3c01380350057022c1b38013000a293c0358073040a192c0178b96802b00ac0048069002a412c625401580262e6c00a8041184e014c001803b007e3102029c04301f60514561403f8d42067c1b38e3502aa313201dcc4700f609045fc402b8012004c6238a31173630e40088c17002a00ac537803f03be006c61380730142167432a864b188217f46c1819920b60d8470d8e99189a01b4625402b8056006c613402b80262e6c0088c17002a311c01580030b3a164c32585fd0c0e00ec620819f1d0e0724738403b802a13040298ac303ee020c72d8199073a00ec07e4053816e011c1d983ab08ba0472015cc47008603ec0328ac280132f1c5e68a0101fe00245008bc3179a13440888bb3009a00ac0298bcd09a204445d9804d00560f2400d866f091e2eea029cbc309a204445d9804d0ae228045e2801b023a423c5dd404d87b20f6c042402b979a13440888bb307da32d412a857100362eec1f98af5174e09b476382950a5200ac5e28253179201345b880150482361c0e681a8809b3c147a3402b89a215c465a826d00363b1c294811108ea00ac5b881b90b3d00ae5d98bbb06ce11d412686450d2612140cc8a3a80132f0c5e5800907e20262004cbcb1786002407082f1003a158c5d98bbb07b23da41b08367178a058c82d81d9033206dc2ac8b7100561404738400997962f0c5e48071009a2f1404d8bb3065e01f41e483d9129e002408289f91406012c0ae805f19b6415467c805280fb2f2c33786b91ae2095403e409b97923dac04cc01b177501365e48bcb1786006c04c8bbb17660f6c026811880e32f245e58bc315ea026c00d809917762ecc7ec8dad07b601c204dcaf517922f2c5e2852b00362e9c13a841104c214e449c409987060462049c5971add02460098b868117004c0028b92806f00dc6134085803a2f22040c371022901fe0088b8280eb0fc48358f6900e339fc3378361073a1ae4015406d800619542608f451e860d840cc83531f221c42035c013011200fc0558a668047164c62f8022803f318c00f81611b21019602480b707560532011c5930b620dbc0d2802280c70ccc28a4055836209f2026c3611ed100c606b80f8805f405400e402d80960ac41708132804b362c75a8071065607f200fcc6318be12f47de40138022007c60b80310026007c01282ad1649009600f802d002600bc1998151027601345618c4d20860062009c02d0082007c613802f1dd600b400f8c4702aa29bc626801304be0a9c6788019164a051403180a71586312c01281991b9e3f4c620404d818e101c052402f8062007c0088c17005e00b4020801f184e00b40aa801f164a04d43298a3102fe3132017c02f005a0ccc00f801102a204fc623804d00aa305c0aa8c4d19920a9c0354055805a0ccc09f815100b205540bb404d995201340f3814a805f01940178031803e2fe2017c02d00aa049c017801f00d600c45658ad5139605545048ad6806307dc021904300da00c40aa8a3c80db0ccc0588c5480d72d945b489e702aa28245b54055805a412c017802d0082007c02a815516ae2adc8218c2e80ab02cc016801f0022055402a809d18990156096805515120a9c56b405583ee0154821808300d6316202aca4b13ce2d9c0568369017e0152035c19900a900be035801f158628c4021802f188101ae0168333027600b4031806b003e2fe40168041003e309c059802d003e33245618a3106d20554626825f00aa066438b80ad14dd01ae00f8c4680c70ccc6a6812b0099016612480b5031501460218fb4805b014465481e900a232a41288dd3033200b4032801f14de2fe4009803f1cda020c5928ac300c6012c02c81591db60b5415b82ff19b62b92031c22100c604140f38fc6805b01441288e270022007c65481d9182e33246e98a6f17f226ac4d48a31007e03940618ac3188e3134108857f0059014600f8c3900ca014400f8c4b0bce0664788823903d22fe41ed82ad164a311c7678dc10982385c620801b184e0d9c63f809b1b5d014600f8bf9003e312c032806b003e30e400f8a6f07b6007c009803f184e006c0288a3080d7007c6258065003e30e400f8a6f07b6007c0088013007e01cc67885930cee192c62f8d7d06822c941f6836102e6080a034c011182d016602c8d7880cb004400f8c1680b305642259055030101361f3864c805f07dc018401f8aa6007a012c4c1036e378a00fc025003e2fba012c025005e007c07182f1009a2fcc5fb8bf500ca01bc1ed88bf17e1013607182f1155601340218065001e038c178801117e62fdc00c8bf500b213141ed8b03117e35445f880b3098200cc02e853d1e0a12bc08e909302b60c141ac404d80220134032c01b1421013600780450b32164c62f80831b9e06640c582390d36) (ReplayFast.packedGroup 5 0x2eec005803d042a11dc5e5402b802207c45e340219a620084014c011179900861978cf5004211dc00880070012005c00c8029178600c45e58a55001600f410a81f1177500a60038019065e155400883d900122dc45e48ba7001a1e741578557210a060a010c011178d007e00480ad06d2164c00182a3022a16c43258391072600841a0841f0512170a003c00700aa009c0258137000e01540138029173600b40298009028a02445c8802b043207b40a08b83001e007c1b48645043900ae02a80071736009c00480170052014c048804b02b202a46d1802b073a088c033814102662e0c6ce800f06d23e2c01782a880ab014c004819d005207646c685f918be064c00685fd03a61672015c04b0056088c6d14053800e2dc4003802500520764087803b009201465e3898513062f34004801d01c20f645d9808f0bfa363c5e2805105e22eea028c0e1176600741ec8009001a0da46488f8d07da428c5e54049801200345e4801504820754633403b807e2f32014c03b179a00a401fc553178500a6014800700762dc45e6810f007e236c52a81df00920384080404994aa077c0048985178e260c5d9804d011e17f46c78033178900fe004800700762dc40068bc7179a3a541c78399027a2ecc5dd8369009a0a8c7c6834303aa073c5e584250436005201dc007001200ec002802700f22e1c0088b83001e0da400f86450b260cfc7bd80888077002400380c9173500e60418ac2806b03240044029800e00965fc8b79000a2e9a003c013179a001c01a802503c63c146ce8038804b004c0128bcd000e00d40c681890362367412580290073056c2188138804b001c6678013004a2a845e680631786002401c8bc517662f2c0268f670c8a318c0658079177500e60098025154205645e6800701b2002400b80e3213e0e2427f8bcd00122f145d98371178e1d9c2b882b510b900960098bcd00c62f0c0038009199e2f145d9804d00a1001e01a80130012005c0038039009601245508bcd174e009408b823904a2427c52a800b11ce0734004800b0b1e16d400186b7015a043c02d809717922f142728bca804b004c5e680070aaa004c5e6800708ee00240258049007200d40128a69188a00ec0058cf517be2f0c10a8bbe804b004c5e68477004a130404a805500ba12bc0fe8ffb06160a0a01dc009002e04946088c4500122f34001865500762f0c0208e4503762efa01dc0030caa00240658bbf009a3fe201ac0351e16092408380cf024603ca01ac0131c2a066414b8291036a0a744e68aa11e22004c0048a55178a333c0408bb2805f0a3c833402b818a368a00dc01102e100565d381831791))) (q (q (ReplayFast.packedGroup 4 0x6c0ec8023004200ca012c01b03b2008c0108a5503be00cc00f401b8036007c0128bcd004200245d98bc506e2069c6c78d490bf20f640268693003a2f0c5e48ec11c6a2f2a012c0070036007c00480fb1bb1007e011800701f600840048017005e007c00980190116018401381a5004a0a9c5cc85932032055c5c3401f8046001c004801716e2016408b8ba70472002400b80210046049400389190031006e011800701f600840048017098200a4017855300362dc40928bc3176601bc0268aa1003e3b4c7fc8bba803700bc003802301f60024009801b00562e440278b97040a2e341b48b86805f2e6c0098bcc805305d401580070032002400680fb004a37645e68553055e2f0c00a802f05e200b200fc009002e0084011812501b229544c18985003e2a82011c029001200ac00780228057008460b80ef1765008e003801900520024022802b005a008c5b88bcd005e09cc5e1402f801201341064023801200a4015802d06d2001c00c8045006a2e6c0138b9502a2011c1998b91040a33ac0118b9707e2022c0978b98805b00dc5dd402b805201040a9802700562f0c5509003032100ae0048005033a00e2014c021000e00240098f1104722e9c00c8bb3001e2462010c029085a00445e1800700320044014802b00420e64197800914aa) (ReplayFast.packedGroup 3 0x2400b869f1f62006e5d9800b0062295200ac01101fd001e0088009179a2dc400680030c96004c178801d000e00b41ec8bc301460f8c5d94013802200240248bc9039a18e2003c009001a00440708051176607641054001802200040038b71008a07540e7803b00a20052003c011000a002400b8ba715ea236c02181d500623c445508bb30472054c11a80070c420da410f8c631f5a2f2c0aa8bc2802300d4009800500122ba40088b83001e33c45bc40079776004c0164005800e311c5e3800500262e52003c01b004e007c0118025000a29bc6208009033a001c00980170042018407d802b06e237a402b871e804f)) (q (ReplayFast.packedGroup 2 0xfa40518bb2800b00440038019055e2f3401f8009000a004457a8017011a002c5d98bbb0062038c52a8bcb1c8227aa003c00500222bd45e68009002e043c00380151786002c5dd80e317960374007801a801700140088af50012005c1f9801f07b201345d98031069629541b0800b19d5007e002801115ea) (ReplayFast.packedGroup 0 0x801100122e9c5e6800516e20034009800305e20074325802d07b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28831 : (runProg 6 (evenMask 217) (s28831,get4 s28831 0) p28831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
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
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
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
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6669 := (m.poolC false [51, 60] [15] 0 0 (by decide))
  have Z6671 := (m.poolC false [51, 60] [63] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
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
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h53 h57 h66 h67 h73 h74 h83 h85 h89 h101 h111 h114 h115 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u47 := (R u111 Z2401 111)
  have u48 := Z2454
  have u112 := Z2455
  have u110 := (R u112 (R u111 Z2472 111) 112)
  have u108 := (R u112 (R u111 Z2473 111) 112)
  have u104 := (R u112 (R u111 Z2474 111) 112)
  have u128 := (R u112 (R u111 Z2475 111) 112)
  have u80 := (R u112 (R u111 Z2476 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u53 (R u49 Z2500 49) 53)
  have u17 := (R u53 (R u49 Z2501 49) 53)
  have u117 := (R u53 Z2681 53)
  have u54 := (R u53 (R u49 (R u21 Z2688 21) 49) 53)
  have u55 := (R u53 (R u49 (R u21 Z2694 21) 49) 53)
  have u61 := (R u53 (R u49 (R u21 Z2699 21) 49) 53)
  have u37 := (R u53 (R u49 (R u21 Z2700 21) 49) 53)
  have good : Claims4 f s28831 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4434,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1197 u83 83) u85 85),(R (R (R Z6810 u37 37) u83 83) u101 101),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u111 Z2228 111),(R Z7730 u89 89),(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3500⟩,⟨⟨Z314,Z4666,Z314,Z314⟩,⟨(R u32 Z1419 32),(R (R Z7060 u37 37) u101 101),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R (R Z2650 u50 50) u51 51),Z3719⟩,⟨⟨Z590,Z5176,Z590,Z590⟩,⟨(R u96 Z1601 96),(R Z7344 u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z3005,Z4010⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R Z6413 u83 83),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1854,(R Z7520 u89 89),Z1854,Z1854⟩,(R u111 Z3256 111),Z4228⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4482,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u96 Z1238 96),(R (R Z6848 u37 37) u101 101),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2260 48),(R (R (R Z7772 u37 37) u55 55) u101 101),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3555⟩,⟨⟨(R Z347 u67 67),Z4730,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1458 96),(R (R (R Z7099 u37 37) u83 83) u101 101),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u118 (R (R Z2782 u114 114) u117 117) 118),Z3800⟩,⟨⟨(R Z644 u9 9),Z5259,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1643 96),(R (R Z7374 u37 37) u101 101),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R Z3046 u115 115),Z4066⟩,⟨⟨Z995,(R (R Z6617 u37 37) u101 101),Z995,Z995⟩,⟨(R (R (R Z2001 u37 37) u47 47) u55 55),Z7555,(R (R (R Z2001 u37 37) u47 47) u55 55),(R (R (R Z2001 u37 37) u47 47) u55 55)⟩,Z3328,Z4272⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4546,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1316,(R Z6897 u55 55),Z1316,Z1316⟩,⟨(R u48 Z2360 48),(R (R (R Z7807 u37 37) u61 61) u101 101),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3620⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4774,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u32 Z1521 32),(R (R Z7150 u37 37) u101 101),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u118 Z2867 118),Z3857⟩,⟨⟨(R Z697 u10 10),(R Z5977 u83 83),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R Z7403 u37 37) u101 101),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,(R (R Z3104 u108 108) u128 128),Z4130⟩,⟨⟨(R Z1038 u83 83),(R Z6737 u89 89),(R Z1038 u83 83),(R Z1038 u83 83)⟩,⟨(R u48 Z2050 48),(R Z7603 u83 83),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3394,Z4326⟩⟩,⟨⟨⟨Z277,Z4600,Z277,Z277⟩,⟨Z1376,(R (R Z7001 u37 37) u101 101),Z1376,Z1376⟩,(R u48 Z2461 48),Z3675⟩,⟨⟨Z531,Z4960,Z531,Z531⟩,⟨(R u96 Z1559 96),(R Z7306 u61 61),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2965,Z3882⟩,⟨⟨(R u111 Z765 111),(R Z6155 u55 55),(R u111 Z765 111),(R u111 Z765 111)⟩,⟨Z1818,(R (R Z7466 u37 37) u101 101),Z1818,Z1818⟩,(R Z3184 u54 54),Z4190⟩,⟨⟨(R Z1121 u54 54),(R Z6782 u89 89),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R Z2162 u10 10),(R (R (R Z7689 u37 37) u89 89) u101 101),(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3446,Z4384⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z4444,(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨(R u32 Z1206 32),(R Z6816 u83 83),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u111 Z2232 111),Z7738,(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3506⟩,⟨⟨(R Z321 u3 3),Z4678,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u32 Z1430 32),(R Z7081 u61 61),(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2672,Z3741⟩,⟨⟨Z599,Z5212,Z599,Z599⟩,⟨(R u96 Z1605 96),(R Z7350 u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R (R Z3020 u51 51) u57 57),Z4034⟩,⟨⟨(R (R Z932 u66 66) u114 114),(R (R Z6433 u55 55) u83 83),(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R Z1867 u104 104),Z7533,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u48 (R u32 Z3280 32) 48),Z4238⟩⟩,⟨⟨⟨Z185,Z4492,Z185,Z185⟩,⟨(R u96 Z1245 96),(R (R Z6857 u37 37) u101 101),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2318 u47 47) u61 61),(R Z7778 u55 55),(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,Z3561⟩,⟨⟨(R Z352 u67 67),Z4736,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1472,(R Z7119 u89 89),Z1472,Z1472⟩,Z2822,Z3829⟩,⟨⟨Z652,Z5377,Z652,Z652⟩,⟨(R u96 Z1649 96),(R Z7379 u55 55),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z3052,Z4078⟩,⟨⟨Z1008,(R (R (R Z6625 u37 37) u61 61) u101 101),Z1008,Z1008⟩,⟨Z2022,(R (R Z7581 u83 83) u89 89),Z2022,Z2022⟩,Z3337,Z4280⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4558,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u74 Z1347 74),(R (R Z6938 u37 37) u101 101),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u48 Z2364 48),(R (R Z7815 u37 37) u101 101),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3639⟩,⟨⟨(R u74 Z498 74),Z4780,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1531 32),(R Z7159 u55 55),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R (R Z2891 u104 104) u128 128),Z3863⟩,⟨⟨(R u74 Z714 74),Z6061,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R (R Z1761 u66 66) u114 114),(R Z7421 u83 83),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,Z3141,Z4144⟩,⟨⟨(R u53 (R u21 Z1046 21) 53),Z6745,(R u53 (R u21 Z1046 21) 53),(R u53 (R u21 Z1046 21) 53)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z7609 u37 37) u83 83) u101 101),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3425,Z4336⟩⟩,⟨⟨⟨Z288,Z4624,Z288,Z288⟩,⟨Z1385,(R (R (R Z7012 u37 37) u55 55) u101 101),Z1385,Z1385⟩,(R u48 Z2469 48),Z3683⟩,⟨⟨(R Z537 u3 3),Z5030,(R Z537 u3 3),(R Z537 u3 3)⟩,⟨(R u32 Z1573 32),(R (R Z7312 u37 37) u101 101),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R (R Z2971 u50 50) u57 57),Z3886⟩,⟨⟨(R Z771 u80 80),Z6285,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1822,(R Z7487 u61 61),Z1822,Z1822⟩,(R (R Z3207 u110 110) u128 128),Z4198⟩,⟨⟨(R u118 Z1140 118),(R Z6793 u83 83),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u74 Z2182 74),(R Z7699 u89 89),(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3456,Z4392⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4458,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 Z1216 32),(R (R (R Z6831 u37 37) u89 89) u101 101),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2239 u108 108),(R (R (R Z7744 u37 37) u55 55) u101 101),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3512⟩,⟨⟨Z329,Z4690,Z329,Z329⟩,⟨(R u96 Z1444 96),Z7088,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R (R Z2676 u114 114) u115 115),Z3760⟩,⟨⟨Z621,Z5225,Z621,Z621⟩,⟨(R u32 Z1629 32),Z7360,(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z3026,Z4050⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R (R Z6537 u37 37) u101 101),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1937,(R (R Z7539 u37 37) u101 101),Z1937,Z1937⟩,Z3318,Z4250⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4506,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R Z1275 u9 9) u17 17),(R (R (R Z6862 u37 37) u61 61) u101 101),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u111 Z2337 111),(R (R Z7797 u37 37) u101 101),(R u111 Z2337 111),(R u111 Z2337 111)⟩,Z3579⟩,⟨⟨Z377,Z4745,Z377,Z377⟩,⟨Z1502,(R Z7133 u55 55),Z1502,Z1502⟩,(R (R Z2836 u115 115) u117 117),Z3842⟩,⟨⟨Z660,Z5416,Z660,Z660⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7386,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z3080,Z4090⟩,⟨⟨Z1028,Z6717,Z1028,Z1028⟩,⟨(R u48 Z2035 48),(R (R Z7586 u83 83) u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3352,Z4290⟩⟩,⟨⟨⟨Z257,Z4568,Z257,Z257⟩,⟨(R u74 Z1353 74),Z6957,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 (R u111 Z2431 111) 112),(R Z7837 u55 55),(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩,Z3647⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4907,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1535 32),(R (R Z7169 u55 55) u61 61),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u113 Z2930 113),Z3874⟩,⟨⟨(R Z746 u47 47),Z6109,(R Z746 u47 47),(R Z746 u47 47)⟩,⟨Z1770,(R (R Z7443 u61 61) u89 89),Z1770,Z1770⟩,(R Z3155 u117 117),Z4158⟩,⟨⟨(R u53 (R u21 Z1057 21) 53),(R Z6768 u89 89),(R u53 (R u21 Z1057 21) 53),(R u53 (R u21 Z1057 21) 53)⟩,⟨(R Z2131 u73 73),(R Z7616 u83 83),(R Z2131 u73 73),(R Z2131 u73 73)⟩,Z3432,Z4344⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4642,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R (R Z1408 u83 83) u89 89),Z7016,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,(R u113 Z2520 113),Z3701⟩,⟨⟨Z548,Z5063,Z548,Z548⟩,⟨(R u32 Z1577 32),(R Z7322 u83 83),(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2988,Z3982⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6319 u37 37) u101 101),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1834,(R (R (R Z7493 u37 37) u83 83) u101 101),Z1834,Z1834⟩,Z3248,Z4210⟩,⟨⟨(R u21 Z1149 21),(R (R Z6798 u37 37) u101 101),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2203,(R (R (R Z7706 u37 37) u89 89) u101 101),Z2203,Z2203⟩,Z3464,Z4406⟩⟩⟩,⟨⟨⟨⟨Z158,Z4474,Z158,Z158⟩,⟨(R u96 Z1229 96),(R Z6837 u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2249 48),(R Z7755 u55 55),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3524⟩,⟨⟨Z336,Z4716,Z336,Z336⟩,⟨(R u96 Z1451 96),Z7093,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u118 Z2775 118),Z3764⟩,⟨⟨Z634,Z5241,Z634,Z634⟩,⟨(R u32 Z1636 32),Z7368,(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z3032,Z4058⟩,⟨⟨Z989,(R (R Z6603 u37 37) u101 101),Z989,Z989⟩,⟨(R u118 Z1969 118),(R (R Z7544 u37 37) u101 101),(R u118 Z1969 118),(R u118 Z1969 118)⟩,Z3323,Z4264⟩⟩,⟨⟨⟨Z194,Z4522,Z194,Z194⟩,⟨Z1307,(R Z6873 u61 61),Z1307,Z1307⟩,⟨(R u48 Z2350 48),(R (R (R Z7802 u37 37) u61 61) u101 101),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3616⟩,⟨⟨Z385,Z4769,Z385,Z385⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z7145 u37 37) u101 101),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,(R (R Z2862 u54 54) u55 55),Z3852⟩,⟨⟨(R Z670 u73 73),Z5695,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1727,(R (R Z7394 u55 55) u61 61),Z1727,Z1727⟩,(R (R Z3099 u108 108) u128 128),Z4114⟩,⟨⟨Z1034,(R Z6730 u61 61),Z1034,Z1034⟩,⟨(R u48 Z2044 48),(R Z7595 u83 83),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3385,Z4306⟩⟩,⟨⟨⟨Z267,Z4584,Z267,Z267⟩,⟨Z1368,(R (R (R Z6984 u37 37) u89 89) u101 101),Z1368,Z1368⟩,⟨(R u112 (R u111 Z2435 111) 112),(R (R Z7851 u55 55) u61 61),(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,Z3656⟩,⟨⟨Z512,Z4924,Z512,Z512⟩,⟨(R u96 Z1549 96),(R Z7294 u83 83),(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2946,Z3878⟩,⟨⟨Z761,(R (R Z6137 u37 37) u101 101),Z761,Z761⟩,⟨Z1796,(R (R Z7461 u37 37) u101 101),Z1796,Z1796⟩,(R (R Z3179 u54 54) u61 61),Z4168⟩,⟨⟨Z1095,(R Z6775 u55 55),Z1095,Z1095⟩,⟨Z2136,(R (R (R Z7629 u55 55) u61 61) u83 83),Z2136,Z2136⟩,Z3437,Z4370⟩⟩,⟨⟨⟨Z300,Z4652,Z300,Z300⟩,⟨(R (R Z1412 u83 83) u89 89),(R Z7032 u55 55),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,Z2646,Z3707⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5070,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1581 32),(R Z7326 u83 83),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R Z2996 u114 114),Z3994⟩,⟨⟨Z895,(R (R Z6369 u37 37) u101 101),Z895,Z895⟩,⟨Z1843,(R (R (R Z7514 u37 37) u89 89) u101 101),Z1843,Z1843⟩,Z3252,Z4218⟩,⟨⟨Z1184,(R Z6805 u61 61),Z1184,Z1184⟩,⟨(R Z2212 u47 47),(R (R (R (R Z7711 u37 37) u61 61) u89 89) u101 101),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3489,Z4422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),Z4436,(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33)⟩,⟨(R (R Z1200 u83 83) u85 85),(R Z6812 u83 83),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2229,(R (R Z7732 u61 61) u89 89),Z2229,Z2229⟩,Z3501⟩,⟨⟨Z315,Z4668,Z315,Z315⟩,⟨(R u32 Z1420 32),(R Z7064 u55 55),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R (R Z2651 u50 50) u51 51),Z3721⟩,⟨⟨(R Z591 u10 10),Z5193,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1602 96),(R (R (R Z7345 u37 37) u89 89) u101 101),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z3006,Z4014⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R (R (R Z6417 u37 37) u83 83) u101 101),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1860,(R (R Z7523 u37 37) u101 101),Z1860,Z1860⟩,(R u111 Z3257 111),Z4230⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4486,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u96 Z1241 96),Z6854,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2261 48),(R (R Z7773 u37 37) u101 101),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3557⟩,⟨⟨(R Z348 u67 67),Z4732,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1463,(R Z7101 u83 83),Z1463,Z1463⟩,(R u118 (R (R Z2783 u114 114) u117 117) 118),Z3823⟩,⟨⟨Z646,Z5261,Z646,Z646⟩,⟨(R u96 Z1644 96),(R (R Z7375 u37 37) u101 101),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R Z3047 u115 115),Z4068⟩,⟨⟨Z998,(R (R Z6619 u37 37) u101 101),Z998,Z998⟩,⟨(R (R Z2002 u47 47) u55 55),(R Z7562 u55 55),(R (R Z2002 u47 47) u55 55),(R (R Z2002 u47 47) u55 55)⟩,Z3331,Z4274⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4550,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R Z1328 u10 10),(R (R Z6924 u37 37) u101 101),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u48 Z2361 48),(R (R (R Z7812 u37 37) u55 55) u101 101),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3632⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4775,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u32 Z1522 32),(R (R (R Z7151 u37 37) u61 61) u101 101),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u118 Z2870 118),Z3860⟩,⟨⟨(R u74 Z702 74),Z6005,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R (R Z1737 u33 33) u50 50),Z7409,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,Z3132,Z4134⟩,⟨⟨(R Z1039 u83 83),Z6739,(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨Z2083,(R (R (R Z7605 u37 37) u83 83) u101 101),Z2083,Z2083⟩,Z3395,Z4330⟩⟩,⟨⟨⟨Z281,Z4614,Z281,Z281⟩,⟨Z1377,Z7007,Z1377,Z1377⟩,(R u48 Z2464 48),Z3677⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4971,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1560 96),(R Z7307 u83 83),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R (R Z2967 u50 50) u57 57),Z3883⟩,⟨⟨(R u111 Z766 111),Z6237,(R u111 Z766 111),(R u111 Z766 111)⟩,⟨Z1819,(R (R (R Z7467 u37 37) u61 61) u101 101),Z1819,Z1819⟩,(R u118 Z3189 118),Z4192⟩,⟨⟨(R u118 Z1134 118),(R (R Z6785 u37 37) u101 101),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2170,(R Z7691 u89 89),Z2170,Z2170⟩,Z3447,Z4386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4446,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z1210 32),(R (R Z6817 u61 61) u83 83),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u111 Z2233 111),Z7739,(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3508⟩,⟨⟨(R Z323 u3 3),Z4682,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1431 32),(R Z7082 u83 83),(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2673,Z3756⟩,⟨⟨(R u74 Z605 74),Z5213,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1606 96),(R Z7351 u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R (R Z3021 u51 51) u57 57),Z4042⟩,⟨⟨(R (R Z933 u66 66) u114 114),(R (R (R Z6501 u37 37) u89 89) u101 101),(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z7535 u55 55),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R u48 (R u32 Z3283 32) 48),Z4242⟩⟩,⟨⟨⟨Z186,Z4494,Z186,Z186⟩,⟨(R u96 Z1247 96),(R (R (R Z6859 u37 37) u55 55) u101 101),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R Z2319 u37 37) u47 47) u61 61),(R Z7783 u55 55),(R (R (R Z2319 u37 37) u47 47) u61 61),(R (R (R Z2319 u37 37) u47 47) u61 61)⟩,Z3564⟩,⟨⟨Z353,Z4737,Z353,Z353⟩,⟨(R u21 Z1477 21),(R (R (R Z7120 u37 37) u89 89) u101 101),(R u21 Z1477 21),(R u21 Z1477 21)⟩,Z2823,Z3830⟩,⟨⟨Z653,Z5383,Z653,Z653⟩,⟨(R u96 Z1652 96),Z7381,(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z3054,Z4080⟩,⟨⟨Z1014,(R (R (R Z6627 u37 37) u61 61) u101 101),Z1014,Z1014⟩,⟨(R u111 Z2023 111),(R (R Z7582 u83 83) u89 89),(R u111 Z2023 111),(R u111 Z2023 111)⟩,Z3339,Z4282⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4562,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u74 Z1350 74),(R Z6945 u61 61),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 (R u111 Z2428 111) 112),(R (R (R Z7816 u37 37) u61 61) u101 101),(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,Z3641⟩,⟨⟨(R u74 Z501 74),Z4782,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1532 32),(R Z7162 u61 61),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u113 Z2921 113),Z3866⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R (R Z6069 u37 37) u101 101),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R (R Z1762 u66 66) u114 114),(R (R (R Z7436 u37 37) u89 89) u101 101),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,Z3147,Z4150⟩,⟨⟨(R u21 Z1050 21),(R Z6747 u61 61),(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z7610 u37 37) u83 83) u101 101),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3427,Z4338⟩⟩,⟨⟨⟨Z289,Z4626,Z289,Z289⟩,⟨Z1396,(R (R Z7013 u37 37) u101 101),Z1396,Z1396⟩,(R u48 (R Z2471 u47 47) 48),Z3684⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5057,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1574 32),(R Z7316 u55 55),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2973,Z3974⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6287,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1825,(R Z7488 u61 61),Z1825,Z1825⟩,Z3211,Z4202⟩,⟨⟨(R u118 Z1141 118),(R Z6795 u89 89),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R (R Z2183 u108 108) u110 110),(R (R Z7701 u55 55) u89 89),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3460,Z4394⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4462,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u32 Z1218 32),(R Z6832 u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2243 48),(R (R Z7745 u37 37) u101 101),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3514⟩,⟨⟨Z330,Z4706,Z330,Z330⟩,⟨(R u96 Z1445 96),Z7089,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R (R Z2677 u114 114) u115 115),Z3761⟩,⟨⟨Z622,Z5226,Z622,Z622⟩,⟨(R u32 Z1630 32),(R (R Z7362 u37 37) u101 101),(R u32 Z1630 32),(R u32 Z1630 32)⟩,Z3028,Z4052⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R Z6539 u37 37) u101 101),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1942,(R (R Z7540 u37 37) u101 101),Z1942,Z1942⟩,Z3319,Z4258⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4510,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6870 u55 55),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2340,(R (R (R Z7799 u37 37) u55 55) u101 101),Z2340,Z2340⟩,Z3613⟩,⟨⟨Z378,Z4751,Z378,Z378⟩,⟨Z1508,(R (R Z7137 u37 37) u101 101),Z1508,Z1508⟩,(R Z2837 u117 117),Z3847⟩,⟨⟨(R Z665 u73 73),Z5592,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7387 u61 61),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z3082,Z4094⟩,⟨⟨Z1029,(R Z6718 u83 83),Z1029,Z1029⟩,⟨(R u48 Z2038 48),(R (R (R Z7589 u37 37) u83 83) u101 101),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3357,Z4294⟩⟩,⟨⟨⟨Z261,Z4574,Z261,Z261⟩,⟨(R Z1355 u89 89),(R Z6961 u83 83),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 (R u111 Z2432 111) 112),(R Z7838 u55 55),(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,Z3649⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4910,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1546 96),Z7170,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u113 Z2933 113),Z3875⟩,⟨⟨(R Z747 u47 47),Z6113,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z7445 u37 37) u101 101),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R Z3156 u117 117),Z4160⟩,⟨⟨(R u53 (R u21 Z1058 21) 53),Z6770,(R u53 (R u21 Z1058 21) 53),(R u53 (R u21 Z1058 21) 53)⟩,⟨(R Z2133 u73 73),(R (R Z7619 u55 55) u83 83),(R Z2133 u73 73),(R Z2133 u73 73)⟩,Z3433,Z4346⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4644,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R Z1409 u89 89),(R Z7018 u55 55),(R Z1409 u89 89),(R Z1409 u89 89)⟩,(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),Z3703⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5065,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1578 32),(R Z7323 u83 83),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2991,Z3984⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6349 u83 83),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1837,(R (R Z7497 u55 55) u83 83),Z1837,Z1837⟩,(R u111 Z3249 111),Z4212⟩,⟨⟨(R u21 Z1151 21),Z6800,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2204,(R (R (R (R Z7708 u37 37) u55 55) u89 89) u101 101),Z2204,Z2204⟩,Z3465,Z4410⟩⟩⟩,⟨⟨⟨⟨Z159,Z4476,Z159,Z159⟩,⟨(R u96 Z1232 96),(R (R Z6840 u37 37) u101 101),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2253 48),(R Z7758 u61 61),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3528⟩,⟨⟨Z340,Z4718,Z340,Z340⟩,⟨(R u96 Z1452 96),(R Z7094 u61 61),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u118 Z2776 118),Z3793⟩,⟨⟨Z638,Z5248,Z638,Z638⟩,⟨(R u32 Z1637 32),(R (R Z7370 u37 37) u101 101),(R u32 Z1637 32),(R u32 Z1637 32)⟩,Z3035,Z4060⟩,⟨⟨Z990,(R (R Z6605 u37 37) u101 101),Z990,Z990⟩,⟨(R (R (R Z1972 u101 101) u104 104) u110 110),(R (R (R Z7545 u37 37) u61 61) u101 101),(R (R (R Z1972 u101 101) u104 104) u110 110),(R (R (R Z1972 u101 101) u104 104) u110 110)⟩,Z3325,Z4266⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4530,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1309,(R Z6878 u55 55),Z1309,Z1309⟩,⟨(R u48 Z2351 48),(R (R (R Z7804 u37 37) u55 55) u101 101),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3617⟩,⟨⟨Z391,Z4770,Z391,Z391⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R Z7146 u37 37) u101 101),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R (R Z2864 u54 54) u55 55),Z3854⟩,⟨⟨Z671,Z5777,Z671,Z671⟩,⟨Z1730,Z7395,Z1730,Z1730⟩,(R Z3100 u128 128),Z4118⟩,⟨⟨Z1035,Z6732,Z1035,Z1035⟩,⟨(R u48 Z2045 48),(R (R (R Z7597 u37 37) u83 83) u101 101),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3386,Z4310⟩⟩,⟨⟨⟨Z268,Z4586,Z268,Z268⟩,⟨Z1371,(R Z6990 u89 89),Z1371,Z1371⟩,⟨(R u112 (R u111 Z2436 111) 112),(R Z7852 u61 61),(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,Z3658⟩,⟨⟨Z518,Z4926,Z518,Z518⟩,⟨(R u96 Z1556 96),(R Z7296 u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2958,Z3879⟩,⟨⟨Z762,(R (R Z6139 u37 37) u101 101),Z762,Z762⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R Z7462 u37 37) u101 101),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R (R Z3180 u54 54) u61 61),Z4174⟩,⟨⟨(R u21 Z1096 21),Z6776,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z2144,(R Z7630 u83 83),Z2144,Z2144⟩,Z3439,Z4374⟩⟩,⟨⟨⟨Z308,Z4654,Z308,Z308⟩,⟨Z1413,Z7034,Z1413,Z1413⟩,Z2647,Z3708⟩,⟨⟨Z565,Z5072,Z565,Z565⟩,⟨(R u32 Z1582 32),(R (R Z7328 u55 55) u83 83),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R Z2997 u114 114),Z3998⟩,⟨⟨Z897,Z6373,Z897,Z897⟩,⟨Z1844,(R Z7515 u89 89),Z1844,Z1844⟩,(R u111 Z3253 111),Z4220⟩,⟨⟨Z1194,(R (R Z6807 u83 83) u89 89),Z1194,Z1194⟩,⟨(R Z2214 u47 47),(R Z7716 u89 89),(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3493,Z4426⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4438,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1201,(R (R Z6814 u55 55) u83 83),Z1201,Z1201⟩,⟨Z2230,(R (R Z7733 u37 37) u101 101),Z2230,Z2230⟩,Z3503⟩,⟨⟨Z316,Z4670,Z316,Z316⟩,⟨(R u32 Z1424 32),Z7066,(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R (R Z2652 u50 50) u51 51),Z3735⟩,⟨⟨(R u74 Z593 74),Z5195,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1603 96),(R Z7346 u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z3009,Z4018⟩,⟨⟨Z920,(R (R (R Z6419 u37 37) u83 83) u101 101),Z920,Z920⟩,⟨(R (R Z1865 u104 104) u108 108),Z7525,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,(R Z3259 u128 128),Z4232⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4488,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u96 Z1242 96),(R Z6855 u61 61),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2295,(R (R Z7774 u37 37) u101 101),Z2295,Z2295⟩,Z3559⟩,⟨⟨(R Z349 u67 67),Z4733,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1466,(R (R Z7103 u55 55) u83 83),Z1466,Z1466⟩,(R u118 (R (R Z2785 u114 114) u117 117) 118),Z3826⟩,⟨⟨Z647,Z5265,Z647,Z647⟩,⟨(R u96 Z1645 96),(R (R (R Z7376 u37 37) u61 61) u101 101),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R Z3049 u115 115),Z4070⟩,⟨⟨Z999,(R (R Z6621 u37 37) u101 101),Z999,Z999⟩,⟨(R u111 Z2020 111),(R (R Z7579 u83 83) u89 89),(R u111 Z2020 111),(R u111 Z2020 111)⟩,Z3333,Z4276⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4554,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R Z1330 u10 10),(R Z6928 u55 55),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2362 48),(R (R (R Z7813 u37 37) u55 55) u101 101),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3633⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4777,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u32 Z1523 32),(R Z7154 u55 55),(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2873,Z3861⟩,⟨⟨(R u74 Z703 74),Z6029,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1749,(R (R Z7412 u83 83) u89 89),Z1749,Z1749⟩,Z3134,Z4136⟩,⟨⟨(R Z1040 u83 83),(R (R Z6740 u37 37) u101 101),(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨Z2084,(R (R (R Z7606 u37 37) u83 83) u101 101),Z2084,Z2084⟩,Z3397,Z4332⟩⟩,⟨⟨⟨Z282,Z4616,Z282,Z282⟩,⟨Z1380,(R (R Z7009 u37 37) u101 101),Z1380,Z1380⟩,(R u48 Z2465 48),Z3680⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4979,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1561 96),(R Z7309 u89 89),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R (R Z2968 u50 50) u57 57),Z3884⟩,⟨⟨(R u111 Z768 111),Z6253,(R u111 Z768 111),(R u111 Z768 111)⟩,⟨Z1820,(R Z7478 u61 61),Z1820,Z1820⟩,(R u118 Z3193 118),Z4194⟩,⟨⟨(R u118 Z1137 118),Z6787,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u74 Z2171 74),(R (R (R Z7697 u37 37) u89 89) u101 101),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3451,Z4388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4450,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u32 Z1212 32),(R Z6829 u89 89),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u111 Z2234 111),(R (R Z7741 u37 37) u101 101),(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3509⟩,⟨⟨(R Z326 u3 3),Z4686,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1432 32),(R Z7084 u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2674,Z3758⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5215,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u96 Z1607 96),Z7353,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R (R Z3023 u51 51) u57 57),Z4044⟩,⟨⟨(R (R Z934 u66 66) u114 114),(R (R (R Z6503 u37 37) u89 89) u101 101),(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R (R Z1870 u104 104) u108 108),Z7537,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,(R u48 (R u32 Z3284 32) 48),Z4246⟩⟩,⟨⟨⟨Z187,Z4498,Z187,Z187⟩,⟨Z1250,(R (R Z6860 u37 37) u101 101),Z1250,Z1250⟩,⟨(R u111 Z2333 111),(R Z7792 u55 55),(R u111 Z2333 111),(R u111 Z2333 111)⟩,Z3566⟩,⟨⟨Z354,Z4740,Z354,Z354⟩,⟨Z1478,(R (R Z7124 u55 55) u89 89),Z1478,Z1478⟩,(R (R Z2834 u115 115) u117 117),Z3831⟩,⟨⟨Z654,Z5385,Z654,Z654⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z7382 u61 61),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,Z3075,Z4082⟩,⟨⟨Z1015,(R Z6669 u61 61),Z1015,Z1015⟩,⟨(R (R Z2026 u101 101) u104 104),(R (R (R Z7584 u55 55) u83 83) u89 89),(R (R Z2026 u101 101) u104 104),(R (R Z2026 u101 101) u104 104)⟩,Z3341,Z4286⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z4564,(R (R Z244 u85 85) u101 101),(R (R Z244 u85 85) u101 101)⟩,⟨Z1351,Z6949,Z1351,Z1351⟩,⟨(R u112 (R u111 Z2429 111) 112),(R (R (R Z7817 u37 37) u61 61) u101 101),(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,Z3642⟩,⟨⟨(R u74 Z504 74),Z4904,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1533 32),(R Z7167 u55 55),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u113 Z2924 113),Z3868⟩,⟨⟨Z724,(R (R Z6071 u37 37) u101 101),Z724,Z724⟩,⟨(R (R Z1763 u66 66) u114 114),(R Z7441 u89 89),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,(R Z3152 u117 117),Z4154⟩,⟨⟨(R u53 (R u21 Z1051 21) 53),Z6765,(R u53 (R u21 Z1051 21) 53),(R u53 (R u21 Z1051 21) 53)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R (R Z7611 u37 37) u61 61) u83 83) u101 101),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3428,Z4340⟩⟩,⟨⟨⟨Z293,Z4634,Z293,Z293⟩,⟨Z1405,(R (R Z7014 u37 37) u101 101),Z1405,Z1405⟩,(R u113 Z2518 113),Z3697⟩,⟨⟨Z544,Z5058,Z544,Z544⟩,⟨(R u32 Z1575 32),Z7318,(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2984,Z3976⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6293,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1826,(R (R Z7490 u83 83) u89 89),Z1826,Z1826⟩,(R (R (R Z3235 u47 47) u55 55) u61 61),Z4204⟩,⟨⟨(R Z1142 u85 85),Z6796,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2189,(R Z7703 u89 89),Z2189,Z2189⟩,Z3462,Z4398⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4466,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u32 Z1219 32),(R Z6833 u89 89),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2247 48),(R (R Z7746 u37 37) u101 101),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3515⟩,⟨⟨Z334,Z4710,Z334,Z334⟩,⟨(R u96 Z1446 96),(R Z7091 u55 55),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R (R Z2678 u114 114) u115 115),Z3762⟩,⟨⟨Z632,Z5228,Z632,Z632⟩,⟨(R u32 Z1631 32),Z7364,(R u32 Z1631 32),(R u32 Z1631 32)⟩,Z3029,Z4054⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6561,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1948 u37 37) u54 54),(R (R (R Z7542 u37 37) u55 55) u101 101),(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,Z3320,Z4260⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4514,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6871,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2346 u101 101) u110 110),(R (R Z7800 u37 37) u101 101),(R (R Z2346 u101 101) u110 110),(R (R Z2346 u101 101) u110 110)⟩,Z3614⟩,⟨⟨Z379,Z4762,Z379,Z379⟩,⟨(R (R Z1513 u85 85) u89 89),Z7138,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R (R Z2839 u115 115) u117 117),Z3848⟩,⟨⟨(R Z666 u73 73),Z5611,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1712,(R Z7392 u55 55),Z1712,Z1712⟩,Z3087,Z4098⟩,⟨⟨Z1030,Z6721,Z1030,Z1030⟩,⟨(R u48 Z2039 48),(R Z7591 u83 83),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3372,Z4298⟩⟩,⟨⟨⟨Z262,Z4578,Z262,Z262⟩,⟨Z1360,(R (R (R Z6963 u37 37) u83 83) u101 101),Z1360,Z1360⟩,⟨(R u112 (R u111 Z2433 111) 112),(R Z7842 u61 61),(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,Z3651⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4922,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1547 96),(R Z7171 u61 61),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u113 Z2936 113),Z3876⟩,⟨⟨(R Z748 u47 47),Z6129,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7453 u37 37) u101 101),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R Z3157 u117 117),Z4162⟩,⟨⟨(R u53 (R u21 Z1062 21) 53),(R (R Z6771 u37 37) u101 101),(R u53 (R u21 Z1062 21) 53),(R u53 (R u21 Z1062 21) 53)⟩,⟨(R Z2134 u73 73),(R (R Z7627 u55 55) u83 83),(R Z2134 u73 73),(R Z2134 u73 73)⟩,Z3434,Z4348⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4646,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R (R Z1410 u83 83) u89 89),Z7025,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,Z2628,Z3704⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5067,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1579 32),(R (R (R Z7324 u37 37) u83 83) u101 101),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R Z2993 u114 114),Z3986⟩,⟨⟨Z883,(R Z6357 u89 89),Z883,Z883⟩,⟨Z1838,(R Z7499 u83 83),Z1838,Z1838⟩,Z3250,Z4214⟩,⟨⟨(R u21 Z1159 21),(R Z6802 u55 55),(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2205,(R (R (R Z7709 u37 37) u89 89) u101 101),Z2205,Z2205⟩,Z3467,Z4414⟩⟩⟩,⟨⟨⟨⟨Z160,Z4478,Z160,Z160⟩,⟨(R u96 Z1235 96),Z6842,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2254 48),(R (R Z7769 u37 37) u101 101),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3533⟩,⟨⟨Z341,Z4722,Z341,Z341⟩,⟨(R u96 Z1456 96),(R (R Z7096 u83 83) u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u118 Z2780 118),Z3794⟩,⟨⟨(R Z639 u9 9),Z5252,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1639 32),(R (R Z7371 u37 37) u101 101),(R u32 Z1639 32),(R u32 Z1639 32)⟩,Z3041,Z4062⟩,⟨⟨Z992,(R (R Z6607 u37 37) u101 101),Z992,Z992⟩,⟨Z1977,Z7550,Z1977,Z1977⟩,Z3326,Z4268⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4538,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1312,(R Z6883 u61 61),Z1312,Z1312⟩,⟨(R u48 Z2352 48),(R (R Z7805 u37 37) u101 101),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3618⟩,⟨⟨(R Z400 u80 80),Z4771,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1519,(R (R (R Z7148 u37 37) u55 55) u101 101),Z1519,Z1519⟩,(R Z2865 u55 55),Z3855⟩,⟨⟨(R Z694 u10 10),Z5800,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z7397 u61 61),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R (R Z3101 u108 108) u128 128),Z4122⟩,⟨⟨(R Z1036 u83 83),Z6734,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R u48 Z2047 48),(R Z7598 u83 83),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3388,Z4314⟩⟩,⟨⟨⟨Z275,Z4588,Z275,Z275⟩,⟨Z1374,(R (R Z6993 u37 37) u101 101),Z1374,Z1374⟩,(R u112 (R u111 Z2437 111) 112),Z3660⟩,⟨⟨Z519,Z4929,Z519,Z519⟩,⟨(R u96 Z1557 96),(R (R Z7299 u37 37) u101 101),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2959,Z3880⟩,⟨⟨(R u111 Z763 111),Z6145,(R u111 Z763 111),(R u111 Z763 111)⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R (R Z7464 u37 37) u55 55) u101 101),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R Z3181 u61 61),Z4176⟩,⟨⟨(R u21 Z1100 21),Z6777,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z2159 u10 10),(R (R Z7632 u61 61) u83 83),(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3443,Z4378⟩⟩,⟨⟨⟨Z309,Z4658,Z309,Z309⟩,⟨(R u32 Z1414 32),(R Z7055 u83 83),(R u32 Z1414 32),(R u32 Z1414 32)⟩,Z2648,Z3710⟩,⟨⟨(R Z586 u10 10),Z5158,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u96 Z1599 96),(R Z7329 u83 83),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R Z2998 u114 114),Z4002⟩,⟨⟨Z900,Z6393,Z900,Z900⟩,⟨Z1847,(R Z7516 u89 89),Z1847,Z1847⟩,(R u111 Z3254 111),Z4222⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z6808 u83 83),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u111 Z2226 111),(R (R Z7719 u55 55) u89 89),(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3495,Z4430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4442,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u32 Z1203 32),(R Z6815 u83 83),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2231,Z7735,Z2231,Z2231⟩,Z3505⟩,⟨⟨Z320,Z4674,Z320,Z320⟩,⟨(R u32 Z1426 32),(R Z7069 u83 83),(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2671,Z3737⟩,⟨⟨(R u74 Z594 74),Z5209,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1604 96),(R (R Z7349 u55 55) u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z3018,Z4026⟩,⟨⟨(R Z931 u114 114),(R Z6425 u83 83),(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z7531 u37 37) u101 101),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R u48 (R u32 Z3274 32) 48),Z4234⟩⟩,⟨⟨⟨Z184,Z4490,Z184,Z184⟩,⟨(R u96 Z1244 96),(R (R Z6856 u37 37) u101 101),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2302,(R (R (R Z7775 u37 37) u61 61) u101 101),Z2302,Z2302⟩,Z3560⟩,⟨⟨(R Z351 u67 67),Z4734,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u21 Z1471 21),(R Z7104 u83 83),(R u21 Z1471 21),(R u21 Z1471 21)⟩,Z2821,Z3828⟩,⟨⟨Z648,Z5271,Z648,Z648⟩,⟨(R u96 Z1648 96),Z7377,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R Z3051 u115 115),Z4074⟩,⟨⟨Z1005,(R (R Z6623 u37 37) u101 101),Z1005,Z1005⟩,⟨(R u111 Z2021 111),(R (R (R (R Z7580 u37 37) u83 83) u89 89) u101 101),(R u111 Z2021 111),(R u111 Z2021 111)⟩,Z3335,Z4278⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4556,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1333 u10 10),Z6930,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2363 48),(R (R (R (R Z7814 u37 37) u55 55) u61 61) u101 101),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3637⟩,⟨⟨(R u74 Z497 74),Z4779,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1530 32),Z7156,(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u118 Z2879 118),Z3862⟩,⟨⟨Z705,Z6037,Z705,Z705⟩,⟨(R Z1759 u114 114),(R (R (R Z7415 u37 37) u83 83) u101 101),(R Z1759 u114 114),(R Z1759 u114 114)⟩,Z3135,Z4142⟩,⟨⟨(R u21 Z1044 21),(R Z6744 u55 55),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R (R (R Z7608 u37 37) u55 55) u83 83) u101 101),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3424,Z4334⟩⟩,⟨⟨⟨Z287,Z4618,Z287,Z287⟩,⟨Z1382,(R (R Z7010 u37 37) u101 101),Z1382,Z1382⟩,(R u48 Z2467 48),Z3682⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4985,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1572,Z7311,Z1572,Z1572⟩,(R (R Z2970 u50 50) u57 57),Z3885⟩,⟨⟨(R u111 Z770 111),(R (R Z6261 u37 37) u101 101),(R u111 Z770 111),(R u111 Z770 111)⟩,⟨Z1821,(R (R Z7485 u55 55) u61 61),Z1821,Z1821⟩,(R u118 Z3202 118),Z4196⟩,⟨⟨(R u118 Z1139 118),(R Z6792 u61 61),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u74 Z2172 74),(R Z7698 u89 89),(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3452,Z4390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4454,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u32 Z1215 32),(R Z6830 u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2235,(R (R Z7742 u37 37) u101 101),Z2235,Z2235⟩,Z3510⟩,⟨⟨Z328,Z4688,Z328,Z328⟩,⟨(R u96 Z1440 96),(R (R Z7087 u37 37) u101 101),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R (R Z2675 u114 114) u115 115),Z3759⟩,⟨⟨Z618,Z5218,Z618,Z618⟩,⟨(R u96 Z1608 96),(R (R Z7354 u37 37) u101 101),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R (R Z3025 u51 51) u57 57),Z4046⟩,⟨⟨Z941,(R Z6525 u89 89),Z941,Z941⟩,⟨Z1924,(R Z7538 u61 61),Z1924,Z1924⟩,Z3317,Z4248⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4502,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1255,(R (R Z6861 u37 37) u101 101),Z1255,Z1255⟩,⟨(R u111 Z2334 111),(R Z7796 u61 61),(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3572⟩,⟨⟨Z374,Z4743,Z374,Z374⟩,⟨(R u21 Z1483 21),(R (R Z7129 u37 37) u101 101),(R u21 Z1483 21),(R u21 Z1483 21)⟩,(R (R Z2835 u115 115) u117 117),Z3832⟩,⟨⟨Z658,Z5398,Z658,Z658⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7384 u55 55),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z3077,Z4086⟩,⟨⟨Z1027,(R Z6671 u61 61),Z1027,Z1027⟩,⟨(R u48 Z2032 48),(R (R Z7585 u83 83) u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3351,Z4288⟩⟩,⟨⟨⟨Z247,Z4566,Z247,Z247⟩,⟨(R u74 Z1352 74),(R (R Z6951 u37 37) u101 101),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u112 (R u111 Z2430 111) 112),(R Z7828 u55 55),(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,Z3644⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4906,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1534 32),(R Z7168 u55 55),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u113 Z2927 113),Z3873⟩,⟨⟨Z735,Z6105,Z735,Z735⟩,⟨Z1765,(R Z7442 u89 89),Z1765,Z1765⟩,(R Z3153 u117 117),Z4156⟩,⟨⟨(R u53 (R u21 Z1052 21) 53),(R Z6766 u83 83),(R u53 (R u21 Z1052 21) 53),(R u53 (R u21 Z1052 21) 53)⟩,⟨Z2112,(R (R Z7614 u55 55) u83 83),Z2112,Z2112⟩,Z3430,Z4342⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4638,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R (R Z1407 u83 83) u89 89),(R (R (R Z7015 u37 37) u61 61) u101 101),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,(R u113 Z2519 113),Z3699⟩,⟨⟨Z545,Z5059,Z545,Z545⟩,⟨(R u32 Z1576 32),(R (R Z7321 u83 83) u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2985,Z3978⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6317 u37 37) u101 101),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1828,(R Z7491 u83 83),Z1828,Z1828⟩,(R (R Z3236 u47 47) u55 55),Z4206⟩,⟨⟨Z1148,Z6797,Z1148,Z1148⟩,⟨Z2191,(R (R (R Z7705 u37 37) u89 89) u101 101),Z2191,Z2191⟩,Z3463,Z4400⟩⟩⟩,⟨⟨⟨⟨Z141,Z4470,Z141,Z141⟩,⟨(R u32 Z1221 32),(R (R Z6835 u55 55) u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2248 48),(R (R (R Z7747 u37 37) u61 61) u101 101),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3521⟩,⟨⟨Z335,Z4714,Z335,Z335⟩,⟨(R u96 Z1450 96),Z7092,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u118 Z2774 118),Z3763⟩,⟨⟨Z633,Z5235,Z633,Z633⟩,⟨(R u32 Z1634 32),(R Z7366 u55 55),(R u32 Z1634 32),(R u32 Z1634 32)⟩,Z3031,Z4056⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z6601 u37 37) u101 101),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1950 u54 54),(R (R Z7543 u37 37) u101 101),(R Z1950 u54 54),(R Z1950 u54 54)⟩,Z3321,Z4262⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4516,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6872,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2349 48),(R (R Z7801 u37 37) u101 101),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3615⟩,⟨⟨Z380,Z4768,Z380,Z380⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z7144 u61 61),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,Z2840,Z3849⟩,⟨⟨(R Z669 u73 73),Z5666,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1723,(R Z7393 u55 55),Z1723,Z1723⟩,Z3093,Z4106⟩,⟨⟨Z1031,(R (R Z6723 u37 37) u101 101),Z1031,Z1031⟩,⟨(R u48 Z2041 48),(R (R Z7593 u55 55) u83 83),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3384,Z4302⟩⟩,⟨⟨⟨Z263,Z4582,Z263,Z263⟩,⟨Z1362,(R Z6969 u83 83),Z1362,Z1362⟩,⟨(R u112 (R u111 Z2434 111) 112),(R Z7849 u55 55),(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,Z3654⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4923,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1548 96),(R Z7172 u61 61),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R Z2942 u89 89),Z3877⟩,⟨⟨(R Z749 u47 47),Z6133,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7460 u61 61),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z3158,Z4166⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z6773,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R Z2135 u73 73),(R (R Z7628 u55 55) u83 83),(R Z2135 u73 73),(R Z2135 u73 73)⟩,Z3436,Z4366⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4650,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R Z1411 u83 83),(R Z7026 u61 61),(R Z1411 u83 83),(R Z1411 u83 83)⟩,Z2645,Z3706⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5069,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1580 32),(R Z7325 u83 83),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R Z2994 u114 114),Z3990⟩,⟨⟨Z894,Z6361,Z894,Z894⟩,⟨Z1840,(R Z7513 u89 89),Z1840,Z1840⟩,(R u111 Z3251 111),Z4216⟩,⟨⟨(R u21 Z1160 21),Z6804,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2209,(R (R (R Z7710 u37 37) u89 89) u101 101),Z2209,Z2209⟩,Z3488,Z4418⟩⟩⟩,⟨⟨⟨⟨Z161,Z4480,Z161,Z161⟩,⟨(R u96 Z1236 96),(R Z6847 u61 61),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2255 48),(R (R Z7770 u37 37) u101 101),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3553⟩,⟨⟨Z346,Z4726,Z346,Z346⟩,⟨(R u96 Z1457 96),(R Z7097 u83 83),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u118 (R (R Z2781 u114 114) u117 117) 118),Z3799⟩,⟨⟨(R Z643 u9 9),Z5258,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1642 32),(R (R (R Z7373 u37 37) u55 55) u101 101),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z3044,Z4064⟩,⟨⟨Z993,(R (R (R Z6613 u37 37) u55 55) u101 101),Z993,Z993⟩,⟨Z1984,(R Z7553 u55 55),Z1984,Z1984⟩,Z3327,Z4270⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4542,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1314,(R (R Z6893 u37 37) u101 101),Z1314,Z1314⟩,⟨(R u48 Z2359 48),(R (R Z7806 u37 37) u101 101),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3619⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4773,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u32 Z1520 32),(R (R Z7149 u37 37) u101 101),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R Z2866 u54 54),Z3856⟩,⟨⟨Z695,Z5973,Z695,Z695⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z7400 u89 89),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,(R (R Z3103 u108 108) u128 128),Z4124⟩,⟨⟨(R Z1037 u83 83),(R Z6735 u83 83),(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨(R u48 Z2048 48),(R (R Z7601 u55 55) u83 83),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3392,Z4322⟩⟩,⟨⟨⟨Z276,Z4598,Z276,Z276⟩,⟨Z1375,(R Z7000 u61 61),Z1375,Z1375⟩,(R u111 Z2453 111),Z3672⟩,⟨⟨Z522,Z4931,Z522,Z522⟩,⟨(R u96 Z1558 96),Z7305,(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2962,Z3881⟩,⟨⟨Z764,(R Z6153 u55 55),Z764,Z764⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R Z7465 u37 37) u101 101),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,(R (R Z3182 u54 54) u61 61),Z4186⟩,⟨⟨(R u21 Z1101 21),(R Z6778 u61 61),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R Z2161 u10 10),(R Z7688 u89 89),(R Z2161 u10 10),(R Z2161 u10 10)⟩,Z3445,Z4382⟩⟩,⟨⟨⟨Z310,Z4662,Z310,Z310⟩,⟨(R u32 Z1418 32),(R Z7057 u89 89),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R (R Z2649 u50 50) u51 51),Z3716⟩,⟨⟨(R Z588 u10 10),Z5163,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1600 96),(R Z7330 u83 83),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2999,Z4006⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R Z6409 u83 83),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1848,(R (R Z7518 u55 55) u89 89),Z1848,Z1848⟩,Z3255,Z4226⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R Z6809 u83 83),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u111 Z2227 111),(R (R Z7728 u55 55) u89 89),(R u111 Z2227 111),(R u111 Z2227 111)⟩,Z3498,Z4432⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28831 ok28831)
